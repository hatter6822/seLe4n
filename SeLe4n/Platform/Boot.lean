-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.Builder
import SeLe4n.Model.Object.Unshare
import SeLe4n.Model.FreezeProofs
import SeLe4n.Kernel.API
-- WS-SM SM5.E: idle-thread identities (`idleThreadId` etc.) moved upstream so
-- the per-core dispatcher can reference them; the boot installers below consume
-- them.  Explicit import (also reachable transitively via `Kernel.API`).
import SeLe4n.Kernel.Scheduler.IdleThread
-- v0.35.68: the production boot's idle install IS the kernel model's idle store —
-- `storeIdleThread` below runs `storeIdleThreadOnCore` on the intermediate
-- state's `state`, so the module holding that operation sits upstream of here.
import SeLe4n.Kernel.Scheduler.Operations.IdleStore
import SeLe4n.Kernel.Scheduler.Operations.InitialThreadStart
-- WS-RC R3 (DEEP-BOOT-01): boot-VSpaceRoot threading reaches into the
-- canonical RPi5 boot root + boot-safety predicate so that
-- `bootSafeObjectCheck` can admit a well-formed boot VSpaceRoot.
-- `Platform.Contract` provides the lightweight `BootVSpaceRootEntry`
-- structure so platform bindings (RPi5, sim) can expose the optional
-- canonical boot VSpaceRoot from the typeclass.
import SeLe4n.Platform.Contract
import SeLe4n.Platform.Boot.MemoryCoverage
import SeLe4n.Platform.Boot.RegionMapReservation
import SeLe4n.Platform.DeviceTree
import SeLe4n.Platform.RPi5.VSpaceBoot

/-!
# Q3-C: Boot Sequence — IntermediateState from Platform Configuration

The boot sequence constructs an `IntermediateState` from a `PlatformConfig`,
starting from `mkEmptyIntermediateState` and applying builder operations.

## Determinism

`bootFromPlatform` is a pure function: the same `PlatformConfig` always
yields the same `IntermediateState`. This is required for reproducible booting
and is guaranteed by the deterministic semantics of all builder operations.

## AN7-F (PLT-L batch) — semantic and hygiene notes

* **Last-wins semantics on duplicates** — `bootFromPlatform` uses
  `foldObjects` with `HashMap.insert` semantics, so duplicate
  ObjIds in the config see the LAST entry retained.  This is
  intentional (matches seL4's reference C kernel) but can cause silent
  data loss if the config is malformed.  Production callers MUST use
  `bootFromPlatformChecked`, which validates `PlatformConfig.wellFormed`
  (O(n) duplicate detection via `natKeysNoDup`) and returns `.error` on
  any duplicate.
* **Datasheet reference freshness** — BCM2712 constants in
  `SeLe4n/Platform/RPi5/Board.lean` are snapshotted from publicly-available
  Raspberry Pi Ltd documentation as of the v0.30.x release cut.  The
  datasheet-reference marker in `Board.lean` records the last verification
  date.  Annual re-verification is logged in the CHANGELOG.
* **`Main.lean` no-op** — the smoke trace harness does NOT exercise the
  boot path; adding `bootFromPlatform`-related probes there is not
  expected and no such probe is present.
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (bootCoreId)
open SeLe4n.Model.Builder
open SeLe4n.Kernel.RobinHood
open SeLe4n.Kernel

/-- Q3-C: An initial object entry for platform boot: an ObjId and the kernel
object to store, along with proof obligations that CNodes have valid slots
and VSpaceRoots have valid mappings. -/
structure ObjectEntry where
  id : SeLe4n.ObjId
  obj : KernelObject
  hSlots : ∀ cn, obj = KernelObject.cnode cn → cn.slotsUnique
  hMappings : ∀ vs, obj = KernelObject.vspaceRoot vs → vs.mappings.invExt

/-- **WS-RC R3 (DEEP-BOOT-01)**: Boot VSpaceRoot entry alias.

    The structure itself lives in `Platform.Contract` so platform
    bindings can expose it without pulling in the heavier
    `Platform.Boot` dependency.  This `abbrev` re-exports the type
    under the boot pipeline's namespace so existing call sites
    (`PlatformConfig.bootVSpaceRoot`, `installBootVSpaceRoot`,
    `bootFromPlatformChecked_admits_bootVSpace`) keep their existing
    naming. -/
abbrev BootVSpaceRootEntry := SeLe4n.Platform.BootVSpaceRootEntry

/-- Q3-C: Platform boot configuration — IRQ table and initial objects.

This is the minimal configuration needed to construct a valid
`IntermediateState` during boot. Platform-specific details (memory layout,
device tree, etc.) are handled by `PlatformBinding` instances. Machine
hardware parameters (PA width, register width, etc.) are configured
separately via `applyMachineConfig` after boot.

AH2-E: `machineConfig` field added so `bootFromPlatform` can automatically
apply machine configuration without requiring a separate manual call.
Defaults to `defaultMachineConfig` for backward compatibility.

WS-RC R3 (DEEP-BOOT-01): `bootVSpaceRoot` field added so platform
bindings (RPi5 in particular) can thread the canonical, W^X-compliant
boot VSpaceRoot through the boot pipeline.  Defaults to `none` to
preserve backward compatibility for empty/sim configs that exercise the
hardware-free trace harness. -/
structure PlatformConfig where
  initialObjects : List ObjectEntry
  machineConfig : MachineConfig := defaultMachineConfig
  bootVSpaceRoot : Option BootVSpaceRootEntry := none
  /-- **WS-BP BP7.11**: the configured threads the boot **starts** — marks
      `.Ready` and places on its home core's run queue, after the idle store
      (`Platform.Boot.startInitialThreads`, `Kernel.startInitialThreadOnCore`).
      Every configured thread is installed `.Inactive` (`bootSafeTcbCheck`); a
      thread named here is the one the first scheduling point of its core may
      dispatch.  A name that is not a stored, inactive, unqueued thread with a
      positive time slice and no inherited boost refuses the boot.  Empty by
      default, so every configuration that predates the field boots exactly as
      it did.  A platform binding supplies its own
      (`Platform.FFI.bindPlatformConfig`: the labeling's two separation
      witnesses), as it supplies the boot VSpace root. -/
  initialThreads : List SeLe4n.ThreadId := []
  /-- **WS-ZA ZA5.5**: the service interfaces the boot **installs** in the
      interface registry (`foldInterfaces`), the specifications a
      `.serviceRegister` names by id.  No syscall adds an interface, so a
      service can be registered only against one the configuration installs;
      before this field the boot left the registry empty and every
      registration was refused.  Ids are distinct and none is the reserved
      sentinel (`bootInterfacesWellFormed`).  Empty by default. -/
  initialInterfaces : List InterfaceSpec := []
  /-- **WS-SX SX5.1**: the root server's reservation, from which the boot builds
      the root task's IPC buffer (`Boot.installRootServer`).  `none` by default,
      so every configuration that predates the field boots exactly as it did. -/
  rootServer : Option RootServerReservation := none
  /-- **WS-SX SX53.1 (D87): the object-id range of each label**, as
      `(base, size)`: the ids `[base, base + size)`.  A retype takes its
      objects' ids from the range its untyped's own id lies in
      (`Kernel.windowObjId`), so a range's size is its label's quota of objects
      and no caller names an id.  The boot's last stage builds each range's pool
      of free ids (`Boot.bootIdPools`, in `linkBootCapabilities`): every id of
      it that no boot object holds and that is no idle thread's, no interrupt
      node's and not the sentinel.  Empty by default: a configuration with no
      range admits no retype. -/
  objIdRanges : List (Nat × Nat) := []
  /-- **WS-SX SX53.1 (D87): the memory of each label**, by the index of its
      id range in `objIdRanges`: the physical extents `(base, size)` its
      boot untypeds may cover.  A boot untyped's label is the range its id
      lies in, and the boot refuses one whose region is not inside an extent
      of that label, or two labels whose extents meet
      (`bootUntypedsLabelled`), so the RAM a confined deployment hands out is
      split between its labels.  Empty by default. -/
  memoryPartitions : List (List (Nat × Nat)) := []

-- V7-I: O(n) duplicate detection via HashSet accumulation.
-- Replaces the O(n²) per-element `List.any` scan with a single-pass fold.
-- Note: `Std.HashSet` is opaque to Lean's kernel; for non-empty lists, proofs
-- about these functions may require `native_decide`.  For empty-list base
-- cases the `go` function reduces without touching HashSet, so `decide`
-- suffices.  See `listAllDistinct` below for a fully transparent alternative.
-- AF3-E: `natKeysNoDup` uses opaque `Std.HashSet` for O(n) runtime
-- checking. The transparent O(n²) alternative `listAllDistinct` (below)
-- is usable by `decide` but too slow for large key sets. Boot-time
-- callers use `natKeysNoDup` for runtime speed; proofs requiring
-- kernel-evaluable noDup should use `listAllDistinct`.
private def natKeysNoDup (keys : List Nat) : Bool :=
  let rec go : List Nat → Std.HashSet Nat → Bool
    | [], _ => true
    | k :: rest, seen =>
      if seen.contains k then false
      else go rest (seen.insert k)
  go keys {}

/-- X2-F: Transparent O(n²) duplicate detection for kernel-evaluable proofs.
    Checks that no element appears later in the list. Unlike `natKeysNoDup`
    (which uses opaque `Std.HashSet`), this function is fully transparent to
    Lean's kernel, enabling `decide` instead of `native_decide` in proofs.
    O(n²) is acceptable for boot-time lists (typically ≤100 entries). -/
private def listAllDistinct [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && listAllDistinct xs

/-- X2-F: Transparent variant of `objectIdsUnique` for kernel-evaluable proofs. -/
def objectIdsUniqueTransparent (objs : List ObjectEntry) : Bool :=
  listAllDistinct (objs.map (·.id.toNat))

-- U6-F (U-M13): Duplicate object ID detection.
-- `createObject` uses `ObjectStore.insert` (last-wins, losing earlier objects).
-- `objectIdsUnique` detects duplicates to prevent silent data loss.
-- V7-I: O(n) via HashSet, replacing O(n²) naive scan.

def objectIdsUnique (objs : List ObjectEntry) : Bool :=
  natKeysNoDup (objs.map (·.id.toNat))

/-- **WS-BP BP3.3**: the hash-set scan answers exactly what the transparent
    scan answers, from any starting set — the scan is `listAllDistinct` of the
    keys, and none of them already seen. -/
private theorem natKeysNoDup_go_eq (keys : List Nat) (seen : Std.HashSet Nat) :
    natKeysNoDup.go keys seen =
      (listAllDistinct keys && keys.all (fun k => !seen.contains k)) := by
  induction keys generalizing seen with
  | nil => rfl
  | cons k rest ih =>
      simp only [natKeysNoDup.go, listAllDistinct, List.all_cons]
      by_cases h : seen.contains k
      · simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, ih, Std.HashSet.contains_insert]
        cases hr : rest.contains k <;> simp_all
        all_goals grind

/-- **WS-BP BP3.3**: the boot's O(n) duplicate check is the transparent O(n²)
    one.  `natKeysNoDup` is what the boot *runs*; `listAllDistinct` is what a
    kernel-evaluated proof can reduce, since `Std.HashSet` is opaque to it.  The
    equation is what lets a concrete configuration's `wellFormed` be decided by
    evaluation rather than asserted. -/
private theorem natKeysNoDup_eq_listAllDistinct (keys : List Nat) :
    natKeysNoDup keys = listAllDistinct keys := by
  rw [natKeysNoDup, natKeysNoDup_go_eq]
  simp

/-- **WS-BP BP3.3**: `objectIdsUnique` is its transparent variant. -/
theorem objectIdsUnique_eq_transparent (objs : List ObjectEntry) :
    objectIdsUnique objs = objectIdsUniqueTransparent objs :=
  natKeysNoDup_eq_listAllDistinct _

/-- **WS-SX SX53.2 part 8: the pool object an entry configures**, as the pair
    `(k, id)` of the table slot it is made for and its id; `none` for every
    other object.  seL4's boot creates the initial thread's ASID pool object
    and writes it into the ASID table (`create_it_asid_pool`,
    `write_it_asid_pool`); here each configured pool object is installed with
    the other objects and the boot's table names it in its slot
    (`bootInitial`). -/
def bootEntryPool? (entry : ObjectEntry) : Option (Nat × SeLe4n.ObjId) :=
  match entry.obj with
  | .asidPool p => some (p.slot, entry.id)
  | _ => none

/-- **WS-SX SX53.2 part 8: the boot's pool objects**, `(slot, id)`, in order. -/
def bootPoolPairs (objs : List ObjectEntry) : List (Nat × SeLe4n.ObjId) :=
  objs.filterMap bootEntryPool?

/-- One configured object's binding in the array of slot `k`'s pool: a VSpace
    root of a valid ASID of slot `k` writes its id into its ASID's entry
    (seL4's boot writes the initial thread's address space into its pool,
    `write_it_asid_pool`); every other object binds nothing. -/
def bootEntryBind (k : Nat) (e : AsidPoolEntries) (entry : ObjectEntry) : AsidPoolEntries :=
  match entry.obj with
  | .vspaceRoot r =>
      if r.asid ≠ SeLe4n.ASID.invalid ∧ r.asid.poolSlot = k then
        e.write r.asid (asidEntryWord entry.id)
      else e
  | _ => e

/-- **WS-SX SX53.2 part 8: the bindings of the boot's pool of slot `k`**: a
    fresh array (`AsidPoolTable.freshPool`) with each configured address space
    of a valid ASID of slot `k` written into its ASID's entry. -/
def bootPoolEntries (objs : List ObjectEntry) (k : Nat) : AsidPoolEntries :=
  objs.foldl (bootEntryBind k) (AsidPoolTable.freshPool asidPoolSize)

/-- **The configured pool object of slot `k` at `id`** over the objects
    `objs`: it binds exactly `objs`' address spaces of slot `k`
    (`bootPoolEntries`). -/
def bootAsidPoolEntry (objs : List ObjectEntry) (k : Nat) (id : SeLe4n.ObjId) : ObjectEntry :=
  { id := id, obj := .asidPool { slot := k, entries := bootPoolEntries objs k }
    hSlots := fun _ h => nomatch h
    hMappings := fun _ h => nomatch h }

/-- **WS-SX SX53.2 part 8: a configuration's objects with its boot pools**:
    `objs` followed by a pool object for each `(k, id)` of `pools`, each
    binding `objs`' address spaces of its slot.  A deployment configures its
    boot pools this way (`bindPlatformConfig`), so the pool check
    (`bootPoolsBound`) holds of its objects by construction
    (`bootPoolsBound_withBootAsidPools`). -/
def withBootAsidPools (objs : List ObjectEntry) (pools : List (Nat × SeLe4n.ObjId)) :
    List ObjectEntry :=
  objs ++ pools.map fun p => bootAsidPoolEntry objs p.1 p.2

/-- **WS-BP BP3.5**: the ASID an entry registers — its root's, if it is a
    VSpace root.  One definition for the two places that ask: the boot's ASID
    gate (`bootVSpaceAsids`) and the proof that the table the boot builds is
    consistent with its roots, so the list the gate checks is the list the
    proof consumes. -/
def bootEntryAsid? (entry : ObjectEntry) : Option SeLe4n.ASID :=
  match entry.obj with
  | .vspaceRoot vsr => some vsr.asid
  | _ => none

/-- **WS-BP BP3.2**: install one configured object — `Builder.createObject`.
    The one step `foldObjects` takes per entry and the whole of
    `installBootVSpaceRoot`, so every object the boot installs is installed the
    way the kernel stores one.  WS-SX SX53.2 part 8: an install binds no ASID:
    the boot's address spaces are bound in its pool objects, which are
    configured objects themselves (`bootPoolEntries`). -/
def createBootObject (ist : IntermediateState) (entry : ObjectEntry) : IntermediateState :=
  -- WS-ZA: an initial object is a constant of the boot image, shared until
  -- something writes it; `unshare` (the identity) gives it its own cells here,
  -- so the first syscall that writes it in place does not copy it.
  createObject ist entry.id entry.obj.unshare entry.hSlots entry.hMappings

/-- Q3-C: Fold initial objects into the builder state.

    **U6-F (U-M13) — Duplicate object ID semantics**: `createObject` uses
    `ObjectStore.insert` which implements last-wins on duplicate keys. If the same
    ObjId appears multiple times in `objs`, only the final object is retained
    and earlier objects are silently lost. Use `objectIdsUnique` to validate
    before folding to prevent silent object loss.

    **WS-BP BP3.2**: each entry is installed by `createBootObject`, so a
    configured VSpace root has its ASID registered as the runtime store would
    register it. -/
def foldObjects (objs : List ObjectEntry) (ist : IntermediateState)
    : IntermediateState :=
  objs.foldl createBootObject ist

/-- **WS-ZA ZA5.5**: install the configured service interfaces, each under its
    own id (`registerInterface`).  It writes the interface registry and nothing
    else (`foldInterfaces_state`). -/
def foldInterfaces (ifaces : List InterfaceSpec) (ist : IntermediateState)
    : IntermediateState :=
  ifaces.foldl registerInterface ist

/-- The interface fold writes the interface registry and nothing else. -/
theorem foldInterfaces_state (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state =
      { ist.state with interfaceRegistry := (foldInterfaces ifaces ist).state.interfaceRegistry } := by
  induction ifaces generalizing ist with
  | nil => rfl
  | cons spec rest ih =>
    simp only [foldInterfaces, List.foldl] at ih ⊢
    rw [ih (registerInterface ist spec)]
    rfl

/-- The fields the interface fold leaves alone. -/
theorem foldInterfaces_scheduler (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.scheduler = ist.state.scheduler :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_objects (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.objects = ist.state.objects :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_asidPools (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.asidPools = ist.state.asidPools :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_irqSignalLines (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.irqSignalLines = ist.state.irqSignalLines :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_cdt (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.cdt = ist.state.cdt :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_tlb (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.tlb = ist.state.tlb :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_tlbShootdown (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.tlbShootdown = ist.state.tlbShootdown :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_perCoreTlb (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.perCoreTlb = ist.state.perCoreTlb :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_perCoreICache (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.perCoreICache = ist.state.perCoreICache :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_pendingIcacheMaintenance (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.pendingIcacheMaintenance = ist.state.pendingIcacheMaintenance :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_declassificationAuditLog (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.declassificationAuditLog = ist.state.declassificationAuditLog :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_declassificationAuditEpoch (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.declassificationAuditEpoch = ist.state.declassificationAuditEpoch :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_declassificationRefusals (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.declassificationRefusals = ist.state.declassificationRefusals :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_declassificationTaint (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.declassificationTaint = ist.state.declassificationTaint :=
  by rw [foldInterfaces_state]; rfl

theorem foldInterfaces_machine (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.machine = ist.state.machine :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_objectIndex (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.objectIndex = ist.state.objectIndex :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_objectIndexSet (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.objectIndexSet = ist.state.objectIndexSet :=
  by rw [foldInterfaces_state]

theorem foldInterfaces_lifecycle (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.lifecycle = ist.state.lifecycle :=
  by rw [foldInterfaces_state]

/-- The interface registry the fold leaves: each configured interface inserted
    in order. -/
theorem foldInterfaces_interfaceRegistry (ifaces : List InterfaceSpec) (ist : IntermediateState) :
    (foldInterfaces ifaces ist).state.interfaceRegistry =
      ifaces.foldl (fun r spec => r.insert spec) ist.state.interfaceRegistry := by
  induction ifaces generalizing ist with
  | nil => rfl
  | cons spec rest ih =>
    simp only [foldInterfaces, List.foldl] at ih ⊢
    exact ih (registerInterface ist spec)

-- ============================================================================
-- X2-D: Post-boot machine configuration
-- (AH2-E/F: Moved before bootFromPlatform so it can be called during boot)
-- ============================================================================

/-- X2-D: Apply platform-specific machine configuration to a booted state.
    Sets `physicalAddressWidth` from the platform's `MachineConfig`, ensuring
    runtime PA bounds checks use the correct hardware limit.

    This is a pure machine-state update: it modifies only `state.machine` and
    preserves all kernel-object, scheduler, capability, and CDT state. All
    IntermediateState invariant witnesses carry forward because they do not
    depend on `MachineState` fields.

    AG3-B (P-04): Copies all `MachineConfig` fields to machine state:
    `physicalAddressWidth`, `registerWidth`, `virtualAddressWidth`,
    `pageSize`, `maxASID`, `memoryMap`, `registerCount`. Invariant
    witnesses thread through unchanged because none depend on machine
    metadata fields. -/
def applyMachineConfig (ist : IntermediateState) (config : MachineConfig) :
    IntermediateState where
  state := { ist.state with
    machine := { ist.state.machine with
      physicalAddressWidth := config.physicalAddressWidth
      registerWidth := config.registerWidth
      virtualAddressWidth := config.virtualAddressWidth
      pageSize := config.pageSize
      maxASID := config.maxASID
      memoryMap := config.memoryMap
      registerCount := config.registerCount
      -- PR #889 review round 20: the declared PE count travels with the rest
      -- of the machine description, so the live affinity check can read it.
      declaredCoreCount := config.declaredCoreCount
      -- WS-ZA ZA6.32: the board's interrupt lines, which the interrupt entry
      -- and the acknowledge refuse a line outside of.
      interruptLineCount := config.interruptLineCount } }
  hAllTables := ist.hAllTables
  hPerObjectSlots := ist.hPerObjectSlots
  hPerObjectMappings := ist.hPerObjectMappings
  hLifecycleConsistent := ist.hLifecycleConsistent.of_frame rfl rfl (fun _ => rfl)
      ist.hLifecycleConsistent.types

/-- AK9-F (P-M05): Gated variant of `applyMachineConfig` that validates the
    supplied `MachineConfig` BEFORE applying. Rejects configs that would
    produce an inconsistent runtime state:

    1. `MachineConfig.wellFormed` (Machine.lean) — positive region sizes,
       pairwise non-overlap, page size a positive power of two, positive
       widths, regions fitting within the PA space.
    2. `config.physicalAddressWidth ≤ 52` (ARMv8 LPA maximum).
    3. `config.pageSize` a positive power of two (subsumed by `wellFormed`
       but explicit gate makes the invariant readable at call sites).

    Returns `.error` with a descriptive message on failure. Successful
    calls agree with `applyMachineConfig` (same state construction). -/
def applyMachineConfigChecked (ist : IntermediateState) (config : MachineConfig) :
    Except String IntermediateState :=
  if !config.wellFormed then
    .error "applyMachineConfig: MachineConfig fails well-formedness (AK9-F / P-M05)"
  else if !(config.physicalAddressWidth ≤ 52) then
    .error s!"applyMachineConfig: physicalAddressWidth {config.physicalAddressWidth} > 52 (ARMv8 LPA max) (AK9-F / P-M05)"
  else
    .ok (applyMachineConfig ist config)

/-- AK9-F: Successful `applyMachineConfigChecked` agrees with unchecked. -/
theorem applyMachineConfigChecked_eq_applyMachineConfig
    (ist : IntermediateState) (config : MachineConfig)
    (hWf : config.wellFormed = true)
    (hPa : config.physicalAddressWidth ≤ 52) :
    applyMachineConfigChecked ist config = .ok (applyMachineConfig ist config) := by
  simp [applyMachineConfigChecked, hWf, hPa]

/-- X2-D: `applyMachineConfig` preserves the scheduler state unchanged. -/
theorem applyMachineConfig_scheduler_eq (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.scheduler = ist.state.scheduler := rfl

/-- X2-D: `applyMachineConfig` preserves the object store unchanged. -/
theorem applyMachineConfig_objects_eq (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.objects = ist.state.objects := rfl

/-- X2-D: `applyMachineConfig` sets `physicalAddressWidth` from config. -/
theorem applyMachineConfig_physicalAddressWidth (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.machine.physicalAddressWidth =
    config.physicalAddressWidth := rfl

/-- **PR #889 review round 20**: `applyMachineConfig` sets `declaredCoreCount`
    from config — the first link in the chain that carries a binding's PE count
    into the live state the affinity transition reads. -/
theorem applyMachineConfig_declaredCoreCount (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.machine.declaredCoreCount =
    config.declaredCoreCount := rfl

/-- WS-ZA ZA6.32: `applyMachineConfig` sets the board's interrupt-line count. -/
theorem applyMachineConfig_interruptLineCount (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.machine.interruptLineCount =
    config.interruptLineCount := rfl

/-- AG3-B: `applyMachineConfig` sets `registerWidth` from config. -/
theorem applyMachineConfig_registerWidth (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.machine.registerWidth =
    config.registerWidth := rfl

/-- AG3-B: `applyMachineConfig` sets `virtualAddressWidth` from config. -/
theorem applyMachineConfig_virtualAddressWidth (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.machine.virtualAddressWidth =
    config.virtualAddressWidth := rfl

/-- AG3-B: `applyMachineConfig` sets `pageSize` from config. -/
theorem applyMachineConfig_pageSize (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.machine.pageSize =
    config.pageSize := rfl

/-- AG3-B: `applyMachineConfig` sets `maxASID` from config. -/
theorem applyMachineConfig_maxASID (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.machine.maxASID =
    config.maxASID := rfl

/-- AG3-B: `applyMachineConfig` sets `memoryMap` from config. -/
theorem applyMachineConfig_memoryMap (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.machine.memoryMap =
    config.memoryMap := rfl

/-- AG3-B: `applyMachineConfig` sets `registerCount` from config. -/
theorem applyMachineConfig_registerCount (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.machine.registerCount =
    config.registerCount := rfl

/-- AH2-F: `applyMachineConfig` preserves CDT. -/
theorem applyMachineConfig_cdt_eq (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.cdt = ist.state.cdt := rfl

/-- AH2-F: `applyMachineConfig` preserves interfaceRegistry. -/
theorem applyMachineConfig_interfaceRegistry_eq (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.interfaceRegistry = ist.state.interfaceRegistry := rfl

/-- AH2-F: `applyMachineConfig` preserves the ASID pool table. -/
theorem applyMachineConfig_asidPools_eq (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.asidPools = ist.state.asidPools := rfl

/-- AH2-F: `applyMachineConfig` preserves TLB state. -/
theorem applyMachineConfig_tlb_eq (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.tlb = ist.state.tlb := rfl

/-- WS-SM SM7.B: `applyMachineConfig` preserves TLB-shootdown state. -/
theorem applyMachineConfig_tlbShootdown_eq (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.tlbShootdown = ist.state.tlbShootdown := rfl

/-- WS-SM SM7.C: `applyMachineConfig` preserves the per-core TLB views. -/
theorem applyMachineConfig_perCoreTlb_eq (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.perCoreTlb = ist.state.perCoreTlb := rfl

/-- WS-SM SM7.D: `applyMachineConfig` preserves the per-core instruction
caches. -/
theorem applyMachineConfig_perCoreICache_eq (ist : IntermediateState)
    (config : MachineConfig) :
    (applyMachineConfig ist config).state.perCoreICache = ist.state.perCoreICache := rfl

/-- WS-SM SM7.D.1: `applyMachineConfig` preserves the instruction-cache
emission ledger. -/
theorem applyMachineConfig_pendingIcacheMaintenance_eq (ist : IntermediateState)
    (config : MachineConfig) :
    (applyMachineConfig ist config).state.pendingIcacheMaintenance =
      ist.state.pendingIcacheMaintenance := rfl

/-- WS-SM SM8.C.8: `applyMachineConfig` preserves the declassification audit
trail — boot configures hardware, it never declassifies. -/
theorem applyMachineConfig_declassificationAuditLog_eq (ist : IntermediateState)
    (config : MachineConfig) :
    (applyMachineConfig ist config).state.declassificationAuditLog =
      ist.state.declassificationAuditLog := rfl

/-- WS-SM SM9.A.1a: `applyMachineConfig` preserves the declassification audit
epoch — boot drains nothing, so no timestamp offset moves. -/
theorem applyMachineConfig_declassificationAuditEpoch_eq (ist : IntermediateState)
    (config : MachineConfig) :
    (applyMachineConfig ist config).state.declassificationAuditEpoch =
      ist.state.declassificationAuditEpoch := rfl

/-- WS-SM SM9.B.7: `applyMachineConfig` preserves the declassification refusal
ledger — boot issues no syscalls, so nothing is refused. -/
theorem applyMachineConfig_declassificationRefusals_eq (ist : IntermediateState)
    (config : MachineConfig) :
    (applyMachineConfig ist config).state.declassificationRefusals =
      ist.state.declassificationRefusals := rfl

/-- WS-SM SM9.D.5: `applyMachineConfig` preserves the declassification taint
side table — boot performs no declassification and moves no message, so no
object acquires provenance. -/
theorem applyMachineConfig_declassificationTaint_eq (ist : IntermediateState)
    (config : MachineConfig) :
    (applyMachineConfig ist config).state.declassificationTaint =
      ist.state.declassificationTaint := rfl

/-- AH2-F: `applyMachineConfig` preserves lifecycle metadata. -/
theorem applyMachineConfig_lifecycle_eq (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.lifecycle = ist.state.lifecycle := rfl

/-- AH2-F: `applyMachineConfig` preserves machine state (only modifies config fields). -/
theorem applyMachineConfig_machine_fields (ist : IntermediateState) (config : MachineConfig) :
    (applyMachineConfig ist config).state.machine.regs = ist.state.machine.regs ∧
    (applyMachineConfig ist config).state.machine.memory = ist.state.machine.memory ∧
    (applyMachineConfig ist config).state.machine.timer = ist.state.machine.timer ∧
    (applyMachineConfig ist config).state.machine.systemRegisters = ist.state.machine.systemRegisters ∧
    (applyMachineConfig ist config).state.machine.interruptsEnabled = ist.state.machine.interruptsEnabled :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- AK9-G (P-M06): Interrupts Re-Enable Mirror (HAL Phase 3)
-- ============================================================================

/-- AK9-G (P-M06): Lean model mirror of the Rust HAL Phase-3 interrupt
    re-enable step. The HAL boot sequence
    (`sele4n-hal/src/boot.rs::rust_boot_main`) re-enables IRQs AFTER the
    GIC-400 distributor / CPU interface / timer are fully programmed. The
    Lean model's `MachineState.interruptsEnabled` default is `false` (per
    AJ3-E), matching the ARM64 reset state — so without this step the Lean
    trace would stay at `interruptsEnabled = false` indefinitely, diverging
    from the post-boot hardware state.

    This operation ONLY flips the `interruptsEnabled` flag; all other
    machine-state and IntermediateState fields are preserved. It is a pure
    function (no Kernel monad), intended to be composed in the boot
    pipeline after GIC + timer setup in the full hardware path.

    AI6-C (M-17) context: A full HAL-parity boot sequence additionally
    issues TLB/ASID maintenance — recorded here as a post-1.0 hardening
    candidate; registered in `docs/REGISTERED_DEBT.md`
    (Registered debt index, C.1). This step (AK9-G)
    closes the smaller, isolable divergence identified by P-M06. -/
def bootEnableInterruptsOp (ist : IntermediateState) : IntermediateState where
  state := { ist.state with
    machine := enableInterrupts ist.state.machine }
  hAllTables := ist.hAllTables
  hPerObjectSlots := ist.hPerObjectSlots
  hPerObjectMappings := ist.hPerObjectMappings
  hLifecycleConsistent := ist.hLifecycleConsistent.of_frame rfl rfl (fun _ => rfl)
      ist.hLifecycleConsistent.types

/-- AK9-G: After `bootEnableInterruptsOp`, the machine reports IRQs enabled. -/
theorem bootEnableInterruptsOp_interruptsEnabled (ist : IntermediateState) :
    (bootEnableInterruptsOp ist).state.machine.interruptsEnabled = true := rfl

/-- AK9-G: `bootEnableInterruptsOp` only modifies `interruptsEnabled`. -/
theorem bootEnableInterruptsOp_machine_frame (ist : IntermediateState) :
    (bootEnableInterruptsOp ist).state.machine.regs = ist.state.machine.regs ∧
    (bootEnableInterruptsOp ist).state.machine.memory = ist.state.machine.memory ∧
    (bootEnableInterruptsOp ist).state.machine.timer = ist.state.machine.timer ∧
    (bootEnableInterruptsOp ist).state.machine.systemRegisters =
      ist.state.machine.systemRegisters :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- AK9-G: `bootEnableInterruptsOp` preserves non-machine state. -/
theorem bootEnableInterruptsOp_objects_eq (ist : IntermediateState) :
    (bootEnableInterruptsOp ist).state.objects = ist.state.objects := rfl

/-- AK9-G: `bootEnableInterruptsOp` preserves scheduler. -/
theorem bootEnableInterruptsOp_scheduler_eq (ist : IntermediateState) :
    (bootEnableInterruptsOp ist).state.scheduler = ist.state.scheduler := rfl

/-- AK9-G: `bootEnableInterruptsOp` preserves the lifecycle metadata. -/
theorem bootEnableInterruptsOp_lifecycle_eq (ist : IntermediateState) :
    (bootEnableInterruptsOp ist).state.lifecycle = ist.state.lifecycle := rfl

/-- AK9-G: `bootEnableInterruptsOp` preserves the IRQ handler table. -/
theorem bootEnableInterruptsOp_irqSignalLines_eq (ist : IntermediateState) :
    (bootEnableInterruptsOp ist).state.irqSignalLines = ist.state.irqSignalLines := rfl

/-- AK9-G: `bootEnableInterruptsOp` preserves the ASID pool table. -/
theorem bootEnableInterruptsOp_asidPools_eq (ist : IntermediateState) :
    (bootEnableInterruptsOp ist).state.asidPools = ist.state.asidPools := rfl

/-- AK9-G: `bootEnableInterruptsOp` preserves the TLB shadow. -/
theorem bootEnableInterruptsOp_tlb_eq (ist : IntermediateState) :
    (bootEnableInterruptsOp ist).state.tlb = ist.state.tlb := rfl

/-- AK9-G: `bootEnableInterruptsOp` preserves machine.physicalAddressWidth. -/
theorem bootEnableInterruptsOp_physicalAddressWidth_eq (ist : IntermediateState) :
    (bootEnableInterruptsOp ist).state.machine.physicalAddressWidth =
      ist.state.machine.physicalAddressWidth := rfl

/-- **PR #889 review round 20**: `bootEnableInterruptsOp` preserves the declared
    PE count — it writes `interruptsEnabled` and nothing else. -/
theorem bootEnableInterruptsOp_declaredCoreCount_eq (ist : IntermediateState) :
    (bootEnableInterruptsOp ist).state.machine.declaredCoreCount =
      ist.state.machine.declaredCoreCount := rfl

/-- WS-ZA ZA6.32: `bootEnableInterruptsOp` preserves the board's interrupt-line
    count. -/
theorem bootEnableInterruptsOp_interruptLineCount_eq (ist : IntermediateState) :
    (bootEnableInterruptsOp ist).state.machine.interruptLineCount =
      ist.state.machine.interruptLineCount := rfl

/-- AK9-G: `bootEnableInterruptsOp` preserves machine.memoryMap. -/
theorem bootEnableInterruptsOp_memoryMap_eq (ist : IntermediateState) :
    (bootEnableInterruptsOp ist).state.machine.memoryMap =
      ist.state.machine.memoryMap := rfl

-- ============================================================================
-- WS-RC R3 (DEEP-BOOT-01) — installBootVSpaceRoot builder operation
-- ============================================================================

/-- **WS-RC R3 (DEEP-BOOT-01)**: Install a boot VSpaceRoot into the
    builder state.

    Composes `Builder.createObject` (object-store insertion + lifecycle
    metadata bookkeeping + objectIndex maintenance), through
    `createBootObject`.  The root is the kernel's own (`ASID.invalid`), bound
    in no pool: it is recorded as the kernel's global address space.

    **Precondition** — `vsr.mappings.invExt` (Robin Hood load-factor +
    key-uniqueness invariants on the page-mapping table).  This is
    guaranteed by every well-formed boot root because boot roots are
    constructed via sequential `RHTable.insert` operations starting
    from `RHTable.empty`, which preserve `invExt` at every step.

    The four `IntermediateState` invariant witnesses carry over from
    `createBootObject`. -/
def installBootVSpaceRoot (ist : IntermediateState)
    (id : SeLe4n.ObjId) (vsr : VSpaceRoot)
    (hMappings : vsr.mappings.invExt)
    : IntermediateState :=
  let created := createBootObject ist
    { id := id, obj := KernelObject.vspaceRoot vsr
      hSlots := fun _ hEq => by cases hEq
      hMappings := fun vs hEq => by cases hEq; exact hMappings }
  -- WS-SX SX53.2 part 3: the kernel's own address space is a global of its
  -- own (seL4's `armKSGlobalUserVSpace`), not an ASID-table binding.
  { state := { created.state with globalVSpaceRoot := some id }
    hAllTables := created.hAllTables
    hPerObjectSlots := created.hPerObjectSlots
    hPerObjectMappings := created.hPerObjectMappings
    hLifecycleConsistent := created.hLifecycleConsistent.of_frame rfl rfl (fun _ => rfl)
      created.hLifecycleConsistent.types }

/-- **WS-RC R3**: `installBootVSpaceRoot` registers `vsr` in the object
    store at `id`.  Witnesses the post-state object-store entry for
    downstream lookup proofs (e.g., the `bootFromPlatformChecked`
    regression test in `TwoPhaseArchSuite`). -/
theorem installBootVSpaceRoot_objects_lookup
    (ist : IntermediateState) (id : SeLe4n.ObjId) (vsr : VSpaceRoot)
    (hMappings : vsr.mappings.invExt) :
    (installBootVSpaceRoot ist id vsr hMappings).state.objects[id]? =
      some (KernelObject.vspaceRoot vsr) := by
  -- After `createObject`, the object store has `id ↦ KernelObject.vspaceRoot vsr`.
  -- The pool entry is no part of `objects`, so the post-state
  -- objects table is `ist.state.objects.insert id (KernelObject.vspaceRoot vsr)`.
  show (ist.state.objects.insert id (KernelObject.vspaceRoot vsr))[id]? =
    some (KernelObject.vspaceRoot vsr)
  have hObjK : ist.state.objects.invExtK := ist.hAllTables.objects
  exact ObjectStore.getElem?_insert_self ist.state.objects id _ hObjK.1

/-- **WS-RR RR5.13** (PR #889 review): `installBootVSpaceRoot` frames every
    *other* object-store slot — the companion of `installBootVSpaceRoot_objects_lookup`
    that the idle-slot freshness and thread-state proofs walk through. -/
theorem installBootVSpaceRoot_objects_ne
    (ist : IntermediateState) (id : SeLe4n.ObjId) (vsr : VSpaceRoot)
    (hMappings : vsr.mappings.invExt) (oid : SeLe4n.ObjId) (h : id ≠ oid) :
    (installBootVSpaceRoot ist id vsr hMappings).state.objects[oid]? =
      ist.state.objects[oid]? := by
  show (ist.state.objects.insert id (KernelObject.vspaceRoot vsr))[oid]? = _
  have hObjK : ist.state.objects.invExtK := ist.hAllTables.objects
  exact ObjectStore.getElem?_insert_ne ist.state.objects _ (Ne.symm h) hObjK.1

/-- An intermediate state with its ASID pool table replaced: the object store,
and so every invariant the intermediate state carries, is unchanged. -/
def _root_.SeLe4n.Model.IntermediateState.withAsidPools (ist : IntermediateState) (t : AsidPoolTable) :
    IntermediateState :=
  { state := { ist.state with asidPools := t }
    hAllTables := ist.hAllTables
    hPerObjectSlots := ist.hPerObjectSlots
    hPerObjectMappings := ist.hPerObjectMappings
    hLifecycleConsistent := ist.hLifecycleConsistent.of_frame rfl rfl (fun _ => rfl)
      ist.hLifecycleConsistent.types }

/-- **WS-SX SX53.2 part 4, part 8: the boot's empty state with its ASID pool
table**: each configured pool object named in the slot it is made for
(`bootPoolPairs`, `AsidPoolTable.withPools`), as seL4's boot writes the initial
thread's pool into `armKSASIDTable`.  The objects follow (`foldObjects`), the
pool objects among them, each binding the configured address spaces of its slot
(`bootPoolsBound`). -/
def bootInitial (config : PlatformConfig) : IntermediateState :=
  (mkEmptyIntermediateState ()).withAsidPools
    (AsidPoolTable.withPools (bootPoolPairs config.initialObjects))

/-- Q3-C: Construct an `IntermediateState` from platform configuration.

Starts from the empty state and applies:
1. Initial object insertions (via `Builder.createObject`)
2. Machine configuration application (via `applyMachineConfig`) — AH2-F

No interrupt line is bound at boot: as in seL4, every line starts inactive and
the root task issues a handler with the IRQControl capability.

The result carries all four IntermediateState invariant witnesses.

AF3-F (AF-44): Currently accepts empty `PlatformConfig` without
validation. Use `bootFromPlatformChecked` for production boot paths,
which validates `PlatformConfig.wellFormed` and rejects duplicates.
Minimum-configuration validation (e.g., at least one initial thread,
valid scheduler state) is recorded as a post-1.0 hardening candidate;
registered in `docs/REGISTERED_DEBT.md` (Registered debt index, C.1).

WS-RC R3 (DEEP-BOOT-01): The unchecked path deliberately does NOT
install `config.bootVSpaceRoot`.  Boot VSpaceRoot threading is
performed only by `bootFromPlatformChecked`, which composes the
unchecked fold with `installBootVSpaceRoot` after gate validation.
This split keeps all pre-R3 invariant-bridge proofs about
`bootFromPlatform` intact (they assume no VSpaceRoots in the
post-state) and concentrates the new boot-VSpace machinery in the
gated boot path.  See `bootFromPlatformChecked_eq_bootFromPlatform`
(when `bootVSpaceRoot = none`) and
`bootFromPlatformChecked_admits_bootVSpace` (when
`bootVSpaceRoot = some _`) for the bridging theorems.

WS-ZA ZA5.4: this is the checked boot's object-fold stage, not a boot of its
own.  It links no capability into the derivation tree, so no invariant bundle
is stated of its state; the boot is the started one
(`bootFromPlatformCheckedStartedFor`), which links every configured
capability (`linkBootCapabilities`). -/
def bootFromPlatform (config : PlatformConfig) : IntermediateState :=
  let initial := bootInitial config
  let withObjects := foldObjects config.initialObjects initial
  -- WS-ZA ZA5.5: the configured service interfaces, which only the boot adds.
  let withInterfaces := foldInterfaces config.initialInterfaces withObjects
  -- AH2-F: Integrate machine config into boot pipeline to prevent
  -- PA width misconfiguration (M-03/L-16). Previously callers had to
  -- manually chain `applyMachineConfig` after boot.
  applyMachineConfig withInterfaces config.machineConfig

/-- AK9-G (P-M06): Full HAL-parity boot — `bootFromPlatform` followed by the
    `bootEnableInterruptsOp` step that mirrors the Rust HAL Phase-3 IRQ
    re-enable after GIC + timer initialization. The result has
    `interruptsEnabled = true`, matching the post-boot hardware state.

    The pre-interrupts boot continues to be available via `bootFromPlatform`
    for contexts (negative-state tests, boot-invariant bridge proofs) that
    specifically need the reset-state `interruptsEnabled = false`. -/
def bootFromPlatformWithInterrupts (config : PlatformConfig) : IntermediateState :=
  bootEnableInterruptsOp (bootFromPlatform config)

/-- AK9-G: Full HAL-parity boot produces an IntermediateState with interrupts
    enabled, matching the post-boot Rust HAL state. -/
theorem bootFromPlatformWithInterrupts_interruptsEnabled (config : PlatformConfig) :
    (bootFromPlatformWithInterrupts config).state.machine.interruptsEnabled = true := rfl

/-- AK9-G: Non-machine state of `bootFromPlatformWithInterrupts` matches
    `bootFromPlatform` (the interrupts step only flips the machine flag). -/
theorem bootFromPlatformWithInterrupts_objects_eq (config : PlatformConfig) :
    (bootFromPlatformWithInterrupts config).state.objects =
    (bootFromPlatform config).state.objects := rfl

/-- Q3-C: Boot from empty config yields the empty IntermediateState. -/
theorem bootFromPlatform_empty :
    bootFromPlatform { initialObjects := [] } =
    bootInitial { initialObjects := [] } := rfl

/-- Q3-C: The booted state satisfies allTablesInvExtK. -/
theorem bootFromPlatform_allTablesInvExtK (config : PlatformConfig) :
    (bootFromPlatform config).state.allTablesInvExtK :=
  (bootFromPlatform config).hAllTables

/-- Q3-C: The booted state satisfies per-object CNode slots invariant. -/
theorem bootFromPlatform_perObjectSlots (config : PlatformConfig) :
    perObjectSlotsInvariant (bootFromPlatform config).state :=
  (bootFromPlatform config).hPerObjectSlots

/-- Q3-C: The booted state satisfies per-object VSpaceRoot mappings invariant. -/
theorem bootFromPlatform_perObjectMappings (config : PlatformConfig) :
    perObjectMappingsInvariant (bootFromPlatform config).state :=
  (bootFromPlatform config).hPerObjectMappings

/-- Q3-C: The booted state satisfies lifecycle metadata consistency. -/
theorem bootFromPlatform_objectTypeMetadataConsistent (config : PlatformConfig) :
    SystemState.objectTypeMetadataConsistent (bootFromPlatform config).state :=
  (bootFromPlatform config).hLifecycleConsistent.types

/-- Q3-C: Master validity theorem — boot produces a fully valid state. -/
theorem bootFromPlatform_valid (config : PlatformConfig) :
    let ist := bootFromPlatform config
    ist.state.allTablesInvExtK ∧
    perObjectSlotsInvariant ist.state ∧
    perObjectMappingsInvariant ist.state ∧
    SystemState.objectTypeMetadataConsistent ist.state :=
  ⟨bootFromPlatform_allTablesInvExtK config,
   bootFromPlatform_perObjectSlots config,
   bootFromPlatform_perObjectMappings config,
   bootFromPlatform_objectTypeMetadataConsistent config⟩

/-- U6-F: Empty object list has no duplicates. -/
theorem objectIdsUnique_empty : objectIdsUnique [] = true := by
  decide

/-- PR #889 review round 8: the fields of a boot **endpoint** that can hold a
    thread id — the two intrusive queues' heads and tails.  Destructured by the
    constructor so that a new `Endpoint` field fails this definition and has to
    be classified.  The service record (the registration flag and its words)
    names no thread. -/
def endpointReferencesReservedIdleSlot (ep : Endpoint) : Bool :=
  match ep with
  | ⟨_sendHead, _sendTail, _recvHead, _recvTail, _serviceRegistered, _serviceInterfaceId,
      _serviceMethodCount, _serviceMaxMessageSize, _serviceMaxResponseSize, _serviceRequiresGrant,
      _serviceCapRights, _serviceCapBadgeWord, _serviceCapBadged, _serviceCapMapAsid,
      _serviceCapMapVaddr, _serviceCapMapEpoch, _serviceCapMapped, _serviceCapFreeIndex⟩ =>
    ep.sendQ.head.any SeLe4n.Kernel.isIdleThreadId ||
    ep.sendQ.tail.any SeLe4n.Kernel.isIdleThreadId ||
    ep.receiveQ.head.any SeLe4n.Kernel.isIdleThreadId ||
    ep.receiveQ.tail.any SeLe4n.Kernel.isIdleThreadId

/-- PR #889 review round 8: a boot **notification**'s waiters and (round 4) its
    bound TCB — a boot notification pre-bound to an idle thread would be
    materialised into a one-sided binding: the idle TCB comes up with
    `boundNotification = none`, a later bind fails on the notification side,
    and no capability can reach the idle TCB to clear it. -/
def notificationReferencesReservedIdleSlot (notif : Notification) : Bool :=
  match notif with
  | ⟨_state, waitHeadCode, waitTailCode, _hasPendingBadge, _pendingWord, _cleared, boundTCBCode,
      -- The taint words name no object.
      _taintTag0, _taintTag1, _taintTag2, _taintTag3, _taintTag4, _taintTag5, _taintTag6, _taintTag7, _taintCount, _taintSaturated,
      _schedContextCode⟩ =>
    (SeLe4n.ThreadId.ofOptCode waitHeadCode).any SeLe4n.Kernel.isIdleThreadId ||
    (SeLe4n.ThreadId.ofOptCode waitTailCode).any SeLe4n.Kernel.isIdleThreadId ||
    (SeLe4n.ThreadId.ofOptCode boundTCBCode).any SeLe4n.Kernel.isIdleThreadId

/-- PR #889 review round 8: a boot **CNode**'s capabilities, by their targets
    (`capTargetsReservedKernelObject`). -/
def cnodeReferencesReservedIdleSlot (cn : CNode) : Bool :=
  match cn with
  -- The derivation links name slots of CNodes, never an idle object, and so do
  -- the occupancy links; the spare records are no slot's capability
  -- (`SpareCells`: logically one value).
  | ⟨_radixWidth, _cells, _, _links, _, _occ, _, _occHead, _, _spare⟩ =>
    !(cn.allSlots fun _ cap => !SeLe4n.Kernel.capTargetsReservedKernelObject cap)

/-- PR #889 review round 8: every field of a boot **TCB** that can hold an
    object, thread, scheduling-context or reply id, classified one by one.

    The constructor pattern is the pin: the TCB arm was extended in review
    rounds 2, 4, 7 and 8 — the queue links, the SchedContext references and
    the donation owner, the TCB's own `tid`, and then `queuePPrev`, whose
    `.tcbNext` payload is a thread id the projection-based arm never read —
    because a hand-written field list cannot see the field it omits.  Adding
    a field to `TCB` now fails this definition with an arity error, and the
    author says where the new field stands.  What each field holds:

    * `tid` (round 7) — the TCB's own identity, which `cleanupTcbReferences`
      reads back; `spaceCells` (the objects its CSpace and VSpace root
      slots name, `cspaceRoot` and `vspaceRoot`), `boundNotification` — object
      ids; `queuePrev`, `queueNext` and `queuePPrev`'s `.tcbNext` — thread
      ids (a stale `queuePPrev` also makes `endpointQueueEnqueue` refuse the
      otherwise detached thread with `.illegalState`, so the boot-safety
      check requires all three links empty); `schedContextBinding`,
      `timeoutBudget` — SchedContext ids and the donation owner;
      `replyObject`, `pendingReceiveReply` — reply object ids; `ntfnPrevCode`,
      `ntfnNextCode` (WS-ZA ZA4.4) — thread ids, the notification-queue links;
      `replyWaiterPrevCode`, `replyWaiterNextCode`, `replyWaitersHeadCode`
      (WS-ZA ZA4.6) — thread ids, the reply-waiter links and queue head.
    * `priority`, `domain`, `ipcBuffer` (a virtual address), `ipcState`,
      `threadState`, `timeSlice`, `deadline`, `registerContext`,
      `maxControlledPriority`, `pipBoost`, `timedOut`,
      `cpuAffinity` (a core), `pendingFault` (addresses, syndromes and a
      register window), `pendingMessage` (registers, a badge and a label:
      an `IpcMessage` holds no capability) and the blocked-sender fields `ipcBadge`, `ipcBadged`,
      `ipcCanGrant`, `ipcFaultSend` (WS-ZA ZA4.7: a badge word and three
      flags) hold no id.
    * `spaceLinks` — the space slots' derivation links, which name slots, not
      objects a capability reaches through, and which a boot thread leaves
      clear.
    * `spaceSpare` — the space slots' spare records, no slot's capability
      (`SpareCells`: logically one value). -/
def tcbReferencesReservedIdleSlot (tcb : TCB) : Bool :=
  match tcb with
  | ⟨tid, _priority, _domain, spaceCells, _spaceLinks, _ipcBuffer, _ipcObjectCode, _threadState,
     _timeSlice, _deadline, queuePrevCode, queuePPrevCode, queueNextCode, _pendingMessage, _registerContext,
     boundNotificationCode, scBindingScCode, scBindingOwnerCode, timeoutBudget,
     _maxControlledPriority, _pipBoost, _timedOut, _cpuAffinity, replyObjectCode,
     pendingReceiveReplyCode, _faultKind, _faultFlag, _faultWord0, _faultWord1, _faultLookup,
     _faultIp, _faultSp, _faultLr, _faultSpsr, _faultX0, _faultX1, _faultX2, _faultX3,
     _faultX4, _faultX5, _faultX6, _faultX7, _fpContext, ntfnPrevCode, ntfnNextCode,
     _runCoreCode, _runPrio, _runPrevCode, _runNextCode, _runBucketPrevCode, _runBucketNextCode,
     replyWaiterPrevCode, replyWaiterNextCode, replyWaitersHeadCode, _replyWaitersCount, _ipcStateCode,
     _ipcBadge, _ipcBadged, _ipcCanGrant, _ipcFaultSend,
     -- The space slots' spare records are no slot's capability (`SpareCells`).
     _spaceSpare,
     -- The taint words name no object.
     _taintTag0, _taintTag1, _taintTag2, _taintTag3, _taintTag4, _taintTag5, _taintTag6, _taintTag7, _taintCount, _taintSaturated, _yieldToCode,
     -- The grant-reply bit of a blocked sender names no object.
     _ipcCanGrantReply⟩ =>
    SeLe4n.Kernel.isIdleThreadId tid ||
    SeLe4n.Kernel.isIdleObjId (TCB.spaceCellObject spaceCells[0]) ||
    SeLe4n.Kernel.isIdleObjId (TCB.spaceCellObject spaceCells[1]) ||
    (SeLe4n.ObjId.ofOptCode boundNotificationCode).any SeLe4n.Kernel.isIdleObjId ||
    (SeLe4n.ThreadId.ofOptCode queueNextCode).any SeLe4n.Kernel.isIdleThreadId ||
    (SeLe4n.ThreadId.ofOptCode queuePrevCode).any SeLe4n.Kernel.isIdleThreadId ||
    (match QueuePPrev.ofOptCode queuePPrevCode with
     | some (.tcbNext prev) => SeLe4n.Kernel.isIdleThreadId prev
     | _ => false) ||
    timeoutBudget.any (fun sc => SeLe4n.Kernel.isIdleObjId sc.toObjId) ||
    (match SeLe4n.Kernel.SchedContextBinding.ofCodes scBindingScCode scBindingOwnerCode with
     | .unbound => false
     | .bound scId => SeLe4n.Kernel.isIdleObjId scId.toObjId
     | .donated scId owner =>
       SeLe4n.Kernel.isIdleObjId scId.toObjId || SeLe4n.Kernel.isIdleThreadId owner) ||
    (SeLe4n.ReplyId.ofOptCode replyObjectCode).any (fun rid => SeLe4n.Kernel.isIdleObjId rid.toObjId) ||
    (SeLe4n.ReplyId.ofOptCode pendingReceiveReplyCode).any
      (fun rid => SeLe4n.Kernel.isIdleObjId rid.toObjId) ||
    (SeLe4n.ThreadId.ofOptCode ntfnNextCode).any SeLe4n.Kernel.isIdleThreadId ||
    (SeLe4n.ThreadId.ofOptCode ntfnPrevCode).any SeLe4n.Kernel.isIdleThreadId ||
    (SeLe4n.ThreadId.ofOptCode replyWaiterNextCode).any SeLe4n.Kernel.isIdleThreadId ||
    (SeLe4n.ThreadId.ofOptCode replyWaiterPrevCode).any SeLe4n.Kernel.isIdleThreadId ||
    (SeLe4n.ThreadId.ofOptCode replyWaitersHeadCode).any SeLe4n.Kernel.isIdleThreadId

/-- PR #889 review round 8: the TCB reference check in projection form —
    the same Boolean, read off the fields rather than the constructor.  Proved
    by `rfl` (structure eta), so proofs can rewrite with it cheaply: Lean's
    equation lemmas for a 27-field constructor match are expensive to
    generate, and `simp only [tcbReferencesReservedIdleSlot]` timed out where
    this rewrite does not. -/
theorem tcbReferencesReservedIdleSlot_def (tcb : TCB) :
    tcbReferencesReservedIdleSlot tcb =
      (SeLe4n.Kernel.isIdleThreadId tcb.tid ||
       SeLe4n.Kernel.isIdleObjId tcb.cspaceRoot || SeLe4n.Kernel.isIdleObjId tcb.vspaceRoot ||
       tcb.boundNotification.any SeLe4n.Kernel.isIdleObjId ||
       tcb.queueNext.any SeLe4n.Kernel.isIdleThreadId ||
       tcb.queuePrev.any SeLe4n.Kernel.isIdleThreadId ||
       (match tcb.queuePPrev with
        | some (.tcbNext prev) => SeLe4n.Kernel.isIdleThreadId prev
        | _ => false) ||
       tcb.timeoutBudget.any (fun sc => SeLe4n.Kernel.isIdleObjId sc.toObjId) ||
       (match tcb.schedContextBinding with
        | .unbound => false
        | .bound scId => SeLe4n.Kernel.isIdleObjId scId.toObjId
        | .donated scId owner =>
          SeLe4n.Kernel.isIdleObjId scId.toObjId || SeLe4n.Kernel.isIdleThreadId owner) ||
       tcb.replyObject.any (fun rid => SeLe4n.Kernel.isIdleObjId rid.toObjId) ||
       tcb.pendingReceiveReply.any (fun rid => SeLe4n.Kernel.isIdleObjId rid.toObjId) ||
       tcb.ntfnNext.any SeLe4n.Kernel.isIdleThreadId ||
       tcb.ntfnPrev.any SeLe4n.Kernel.isIdleThreadId ||
       tcb.replyWaiterNext.any SeLe4n.Kernel.isIdleThreadId ||
       tcb.replyWaiterPrev.any SeLe4n.Kernel.isIdleThreadId ||
       tcb.replyWaitersHead.any SeLe4n.Kernel.isIdleThreadId) :=
  rfl

/-- **WS-SX SX53.3 part 3.4: some top-level entry below `n` names an idle
    slot** in its second word (`tableEntryObjectWord`), read in place, one entry
    a turn. -/
def topEntriesNameIdleSlotBelow (t : TableEntries) : Nat → Bool
  | 0 => false
  | n + 1 =>
    SeLe4n.Kernel.isIdleObjId
        ⟨(SeLe4n.Kernel.Architecture.le64At t.bytes (TableEntries.entryOffset n + 8)).toNat⟩ ||
      topEntriesNameIdleSlotBelow t n

/-- Entries all invalid name no idle slot: an invalid entry's object word is
    zero, and object 0 is no idle slot. -/
theorem topEntriesNameIdleSlotBelow_of_allInvalid {t : TableEntries} (h : t.allInvalid = true)
    (n : Nat) : topEntriesNameIdleSlotBelow t n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [topEntriesNameIdleSlotBelow, ih, Bool.or_false, ((TableEntries.allInvalid_iff t).1 h n).2]
    decide

/-- PR #889 review round 8: a **VSpace root** — an ASID, a virtual-to-physical
    map, its table's physical base (WS-BP BP7.1 slice 4b), its mapping epochs
    (PR #904 review), its spare mapping and epoch cells (`MappingSpare`,
    `EpochSpare`) and its slot cell in transit (`TableSlotCell`, which holds
    nothing a proof reads) — holds no object, thread or scheduling-context id.
    WS-SX SX53.3 part 3.4: two fields do: each table slot names the page table
    it holds (`PageTableSlot.table`), and each top-level entry's second word
    names the table beneath it (`tableEntryObjectWord`, zero at an invalid
    entry, and object 0 is no idle slot).  Pinned by arity, so the pattern
    fails when a field is added. -/
def vspaceRootReferencesReservedIdleSlot (vsr : VSpaceRoot) : Bool :=
  match vsr with
  | ⟨_asid, _mappings, _tableBase, tables, _mappingEpochs, _mappingSpare,
      _epochSpare, topEntries, _tableSlotSpare⟩ =>
    tables.any (fun s => SeLe4n.Kernel.isIdleObjId s.table) ||
      topEntriesNameIdleSlotBelow topEntries 512

/-- **WS-SX SX53.3 part 3.4**: a root whose top-level entries are all invalid
    names an idle slot only through its table slots — the entries read through
    `topEntriesNameIdleSlotBelow_of_allInvalid`, so a proof about a concrete root
    built with fresh entries decides the rest without evaluating them. -/
theorem vspaceRootReferencesReservedIdleSlot_of_allInvalid {vsr : VSpaceRoot}
    (h : vsr.topEntries.allInvalid = true) :
    vspaceRootReferencesReservedIdleSlot vsr = vsr.tables.any (fun s => SeLe4n.Kernel.isIdleObjId s.table) := by
  cases vsr with
  | mk asid mappings tableBase tables mappingEpochs mappingSpare epochSpare topEntries tableSlotSpare =>
    show (tables.any (fun s => SeLe4n.Kernel.isIdleObjId s.table) ||
      topEntriesNameIdleSlotBelow topEntries 512) = _
    rw [topEntriesNameIdleSlotBelow_of_allInvalid (t := topEntries) h, Bool.or_false]

/-- **WS-BP BP7.1**: a **frame** — a physical address, a memory kind,
    a mapping epoch counter (PR #904 review) and a write-or-execute mode
    (WS-SX SX43) — holds no object, thread or scheduling-context id.  By
    inspection of the constructor's fields, pinned by arity like the VSpace
    root above. -/
def frameReferencesReservedIdleSlot (f : FrameObject) : Bool :=
  match f with
  | ⟨_base, _isDevice, _mapEpoch, _writeMode, _executeMode⟩ => false

/-- **WS-BP BP7.1 (`v0.36.12`)**: a **page table** holds its physical base
    and the root it is installed in (an object id — which is why it is not `false` by
    inspection).  A configured page table is refused outright
    (`bootSafeObjectCheck`), so this arm only has to say where the id sits. -/
def pageTableReferencesReservedIdleSlot (p : PageTableObject) : Bool :=
  match p with
  | ⟨_base, installed, installRoot, _level, _index, _slotCell, _entries⟩ =>
    installed && SeLe4n.Kernel.isIdleObjId installRoot

/-- WS-SX SX53.2 part 8: a boot **ASID pool** names an object in each entry
    that binds one (a VSpace root's id); its slot is a table index, no id.
    Pinned by arity like the arms above. -/
def asidPoolReferencesReservedIdleSlot (p : AsidPool) : Bool :=
  match p with
  | ⟨_slot, entries⟩ =>
    entries.toArray.any fun w => (asidEntryRoot? w).any SeLe4n.Kernel.isIdleObjId

/-- PR #889 review round 8 (the round-6 check, pinned by arity): a boot
    **untyped** whose allocation record names an idle slot as a child, or whose
    ancestry names one as its parent, would keep user-supplied metadata about
    an object the idle fold materialises — the retype and revoke paths read
    both. -/
def untypedReferencesReservedIdleSlot (ut : UntypedObject) : Bool :=
  match ut with
  | ⟨_regionBase, _regionSize, children, _isDevice, parent⟩ =>
    children.any (fun child => SeLe4n.Kernel.isIdleObjId child.objId) ||
    parent.any SeLe4n.Kernel.isIdleObjId

/-- PR #889 review round 8: a boot **SchedContext**'s own id (`scId`, which
    `replenishScOnCore` keys the replenishment queue by), its bound thread and
    — since WS-OD OD2.1 — its reply-stack head (`scReply`, a Reply object id).
    Budgets, periods, the badge, replenishment entries and the consumed time hold no id.
    The head-link cell names the context's own id (`SchedContext.headLinkCell_eq`),
    so the id check covers it. -/
def schedContextReferencesReservedIdleSlot (sc : SchedContext) : Bool :=
  match sc with
  | ⟨scId, _budget, _period, _badge, _sporadic, _refillMax, _budgetRemaining, _periodStart,
     _refillHeadPresent, _refillHeadAmount, _refillHeadEligibleAt, _refillTailCount,
     _refillSlot1Amount, _refillSlot1EligibleAt, _refillSlot2Amount, _refillSlot2EligibleAt,
     _refillSlot3Amount, _refillSlot3EligibleAt, _refillSlot4Amount, _refillSlot4EligibleAt,
     _refillSlot5Amount, _refillSlot5EligibleAt, _refillSlot6Amount, _refillSlot6EligibleAt,
     _refillSlot7Amount, _refillSlot7EligibleAt,
     boundThreadCode, scReply, _isActive,
     releaseNextCode, _releaseCoreCode, _releaseAt, _consumed, _yieldFromCode,
     _notificationCode, _headLinkCell, _hHeadLinkCell⟩ =>
    SeLe4n.Kernel.isIdleObjId scId.toObjId ||
    -- **WS-ZA ZA6.3**: and its release-queue successor, which names a scheduling
    -- context by its code (`0` is none, `s + 1` is `s`).
    (releaseNextCode != 0 && SeLe4n.Kernel.isIdleObjId (SeLe4n.ObjId.ofNat (releaseNextCode - 1))) ||
    (SeLe4n.ThreadId.ofOptCode boundThreadCode).any SeLe4n.Kernel.isIdleThreadId ||
    scReply.any (fun rid => SeLe4n.Kernel.isIdleObjId rid.toObjId)

/-- PR #889 review round 8: a boot **Reply**'s own id, its blocked caller and its
    two reply-stack links — `prev` (a reply object id the round-6 arm did not
    read) and, since WS-OD `v0.35.4`, `next`, which names either the frame above
    (a reply object id) or the scheduling context this frame heads — and the
    thread it records as its stasher (`stasherCode`).  Its
    reply-capability target names its own id (`Reply.capTarget_eq`), so the id
    check covers it. -/
def replyReferencesReservedIdleSlot (r : Reply) : Bool :=
  match r with
  | ⟨replyId, callerCode, prev, next, stasherCode, _capTarget, _hCapTarget,
     -- The id and frame-link cells name the reply's own id (`Reply.idCell_eq`).
     _idCell, _frameLinkCell, _hIdCell, _hFrameLinkCell⟩ =>
    SeLe4n.Kernel.isIdleObjId replyId.toObjId ||
    (SeLe4n.ThreadId.ofOptCode callerCode).any SeLe4n.Kernel.isIdleThreadId ||
    (SeLe4n.ThreadId.ofOptCode stasherCode).any SeLe4n.Kernel.isIdleThreadId ||
    prev.any (fun p => SeLe4n.Kernel.isIdleObjId p.toObjId) ||
    next.any (fun
      | .frame above => SeLe4n.Kernel.isIdleObjId above.toObjId
      | .head sc => SeLe4n.Kernel.isIdleObjId sc.toObjId)

/-- PR #889 review round 2: does a boot object **reference** a reserved idle
    slot?  A config entry at an ordinary id can still name an idle thread in
    a queue link, a capability, a binding or a donation record, and the
    checked boot would then materialise an idle thread already reachable
    from user-supplied state — a `.tcbSuspend` through a boot CNode's
    capability, or a stale queue link, would remove the thread the no-stall
    guarantee rests on before the first instruction runs.  The reservation
    therefore refuses references as well as occupancy.

    Total over `KernelObject`, so a new kind must say where it stands — and,
    since review round 8, total over every kind's **fields** as well: each
    arm delegates to a per-kind helper that destructures the constructor, so
    a field added to any kernel object fails the helper with an arity error
    rather than defaulting to "unread".  The round-8 finding was exactly that
    default: `queuePPrev`'s `.tcbNext` payload is a thread id, and a TCB arm
    listing fields by hand had never named it (rounds 2, 4, 6 and 7 each
    extended the same list).  The sweep that pinned the arity also found the
    id-carrying fields the list still omitted — a reply's `prev` link, the
    two reply references and the carried capabilities of a TCB, and the own
    ids of a SchedContext and a Reply. -/
def bootObjectReferencesReservedIdleSlot (obj : KernelObject) : Bool :=
  match obj with
  | .endpoint ep => endpointReferencesReservedIdleSlot ep
  | .notification notif => notificationReferencesReservedIdleSlot notif
  | .cnode cn => cnodeReferencesReservedIdleSlot cn
  | .tcb tcb => tcbReferencesReservedIdleSlot tcb
  | .vspaceRoot vsr => vspaceRootReferencesReservedIdleSlot vsr
  | .untyped ut => untypedReferencesReservedIdleSlot ut
  | .schedContext sc => schedContextReferencesReservedIdleSlot sc
  | .reply r => replyReferencesReservedIdleSlot r
  | .frame f => frameReferencesReservedIdleSlot f
  | .pageTable p => pageTableReferencesReservedIdleSlot p
  | .asidPool p => asidPoolReferencesReservedIdleSlot p

/-- **WS-RR RR5.13** (PR #889 review): the per-core idle object slots
    `[idleThreadIdBase, idleThreadIdBase + numCores)` are **reserved** — no
    `initialObjects` entry and no boot VSpace root may occupy one, and (review
    round 2) no `initialObjects` entry may *reference* one
    (`bootObjectReferencesReservedIdleSlot`).  A config that fails this is
    refused with its own diagnostic (`bootFromPlatformChecked`), not as a
    duplicate object id.

    The production boot (`bootFromPlatformCheckedWithIdleThreads`) installs an
    idle TCB at every one of those slots through the kernel model's own store
    (`storeIdleThreadOnCore`), whose insert *overwrites* on key
    collision.  Without this check an otherwise valid
    config that placed an object there was accepted by the checked boot and then
    silently lost that object to the idle fold — the preservation theorem
    (`bootFromPlatformCheckedWithIdleThreads_preserves_platform_objects`) was
    true only under an `idleSlotsFreshAt` hypothesis nothing on the live path
    discharged.  Folded into `PlatformConfig.wellFormed` so it is decided on the
    one validation path every boot entry shares, and so a successful checked
    boot *implies* the freshness that theorem needs
    (`bootFromPlatformChecked_ok_idleSlotsFreshAt`).

    **The reservation is model-wide, not binding-wide** (PR #889 review round
    5).  It covers `[idleThreadIdBase, idleThreadIdBase + numCores)` for the
    model's `numCores`, not for the `coreCount` a binding declares, although
    the checked platform boot installs idle threads on the declared cores only
    (`bootFromPlatformCheckedWithIdleThreadsFor`).  The ids belong to the
    **model**: every per-core structure is `numCores` wide whatever a binding
    declares, the per-core dispatcher names `idleThreadId c` for every model
    core, and `syscallResolveCap` decides the reservation on the kernel state
    alone — which carries no binding, so a chokepoint parameterised by the
    declared cores would answer from state the kernel does not have.  Leaving
    an undeclared core's slot open would make it the one model core whose idle
    id could resolve to a config object: usable through a capability, and
    dispatchable by a core that is never brought up.  The cost is three object
    ids out of a 64-bit space on a single-core binding.  An undeclared core's
    slot is therefore *absent* after the declared-cores boot, never free
    (`bootFromPlatformCheckedWithIdleThreadsFor_undeclared_idle_absent`). -/
def idleSlotsReserved (config : PlatformConfig) : Bool :=
  config.initialObjects.all (fun entry =>
    !isIdleObjId entry.id && !bootObjectReferencesReservedIdleSlot entry.obj) &&
  (match config.bootVSpaceRoot with
   | none => true
   | some entry => !isIdleObjId entry.id)

/-- PR #889 review round 7: every boot TCB's **embedded identity is its own
    slot** — `tcb.tid.toObjId = entry.id` for every `.tcb` entry.

    A `TCB` carries its `ThreadId`, and the object store is keyed by `ObjId`;
    `getTcb? tid` reads `objects[tid.toObjId]`, and the lifecycle paths that
    take a TCB *object* read its `tid` back to find it in the queues
    (`cleanupTcbReferences`).  Nothing at boot related the two: a config could
    store, at ordinary id `9`, a TCB whose `tid` was `idleThreadId 0`, and a
    later retype of object `9` would dequeue idle `0` — the no-stall guarantee
    defeated through a field no reservation read, and no capability to the idle
    object needed.  Requiring the identity to be the slot is the relation
    itself, not the idle instance of it: with it, a TCB's `tid` names an object
    the config placed at that id, so every id-keyed lookup and every
    tid-keyed walk agree on which thread a boot TCB is.  The idle case follows
    (`idleSlotsReserved_no_idle_tid`), and the reference check reads `tid`
    directly as well, so the two refusals name different faults. -/
def tcbIdentitiesMatchSlots (config : PlatformConfig) : Bool :=
  config.initialObjects.all (fun entry =>
    match entry.obj with
    | .tcb tcb => tcb.tid.toObjId == entry.id
    | _ => true)

/-- PR #889 review round 8 (the round-7 relation, swept across the kinds that
    carry their own id): every boot **SchedContext** is stored under its own
    `scId` — `replenishScOnCore` keys the per-core replenishment queue by
    `sc.scId`, and `getSchedContext?` resolves that key to
    `objects[scId.toObjId]`, so a SchedContext at slot `9` carrying
    `scId = 12` would have its budget replenished on whatever object `12`
    is. -/
def schedContextIdentitiesMatchSlots (config : PlatformConfig) : Bool :=
  config.initialObjects.all (fun entry =>
    match entry.obj with
    | .schedContext sc => sc.scId.toObjId == entry.id
    | _ => true)

/-- PR #889 review round 8: every boot **Reply** is stored under its own
    `replyId` — the sentinel `replyId` marks `Reply.empty` for the observer
    projection, and a reply's identity is the slot the reply capability
    names. -/
def replyIdentitiesMatchSlots (config : PlatformConfig) : Bool :=
  config.initialObjects.all (fun entry =>
    match entry.obj with
    | .reply r => r.replyId.toObjId == entry.id
    | _ => true)

/-- PR #889 review round 8: the third `wellFormed` conjunct — every object
    that carries its own id is stored under it.  Round 7 stated it for TCBs;
    a SchedContext and a Reply carry theirs too, and each is read back by a
    live path (`replenishScOnCore` keys by `scId`; the observer projection
    classifies a Reply by `replyId`). -/
def embeddedIdentitiesMatchSlots (config : PlatformConfig) : Bool :=
  tcbIdentitiesMatchSlots config && schedContextIdentitiesMatchSlots config &&
    replyIdentitiesMatchSlots config

/-- **`v0.35.187`**: per entry, the three per-kind checks together are the shared
question — each is that question restricted to one kind and vacuous on the
others. -/
private theorem entryIdentity_iff (entry : ObjectEntry) :
    entry.obj.embeddedIdentityMatches entry.id = true ↔
      (((match entry.obj with | .tcb t => t.tid.toObjId == entry.id | _ => true) = true) ∧
       ((match entry.obj with
         | .schedContext sc => sc.scId.toObjId == entry.id | _ => true) = true) ∧
       ((match entry.obj with
         | .reply r => r.replyId.toObjId == entry.id | _ => true) = true)) := by
  cases entry.obj <;> simp [KernelObject.embeddedIdentityMatches]

/-- **`v0.35.187`: the boot check and the carve ask ONE question.**

`KernelObject.embeddedIdentityMatches` is that question — *is this object's own
embedded identity the key it is stored at* — and it is what the carve
establishes at the runtime (`CarveRequest.object_embeddedIdentityMatches`).
This theorem says the
boot's three-way conjunction above is the same predicate, applied per entry.

Stated rather than substituted into the definitions: the three per-kind checks
have their own consumers and their own place in `wellFormedConjuncts`'s
diagnostic, so collapsing them would rename a boot fault.  What matters is that
the two artefacts cannot drift about *what the question is*, and a theorem says
that where a shared spelling would only suggest it. -/
theorem embeddedIdentitiesMatchSlots_iff (config : PlatformConfig) :
    embeddedIdentitiesMatchSlots config = true ↔
      ∀ entry ∈ config.initialObjects,
        entry.obj.embeddedIdentityMatches entry.id = true := by
  simp only [embeddedIdentitiesMatchSlots, tcbIdentitiesMatchSlots,
    schedContextIdentitiesMatchSlots, replyIdentitiesMatchSlots,
    Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨hT, hS⟩, hR⟩ entry hMem
    exact (entryIdentity_iff entry).mpr ⟨hT entry hMem, hS entry hMem, hR entry hMem⟩
  · intro h
    exact ⟨⟨fun e hM => ((entryIdentity_iff e).mp (h e hM)).1,
            fun e hM => ((entryIdentity_iff e).mp (h e hM)).2.1⟩,
           fun e hM => ((entryIdentity_iff e).mp (h e hM)).2.2⟩

/-- PR #889 review round 18: the fourth `wellFormed` conjunct — the config
    leaves room for everything a successful boot installs beyond it.

    A boot state holds one object per `initialObjects` entry, at most one boot
    VSpace root, and — since WS-RR RR5.13 — one idle TCB per core.  Nothing
    bounded that: a config with 65 533 objects and a boot root satisfies every
    other conjunct, boots, and the idle fold takes the object index to 65 537,
    past `maxObjects` — so a *successful production boot* produced a state
    violating `objectCountBounded`, the invariant the carve (`untypedRetypeObject`) enforces
    at every later allocation.  The headroom is `numCores`, not the binding's
    `coreCount`: the idle slots are reserved model-wide, so the budget must
    hold for any binding this config could boot on.  WS-ZA ZA6.32 adds the
    interrupt nodes the started boot installs (`InterruptLineSet.capacity` of
    them at most, reserved model-wide for the same reason), and WS-SX SX5.3 the
    root server's four objects (`rootServerPages`, reserved whether or not the
    configuration names a reservation). -/
def objectBudgetRespected (config : PlatformConfig) : Bool :=
  config.initialObjects.length + 1 + SeLe4n.Kernel.Concurrency.numCores +
    InterruptLineSet.capacity + rootServerPages ≤ maxObjects

/-- PR #889 review round 19: the object budget's own boot diagnostic.  Round 18
    added the conjunct without a branch in `bootFromPlatformChecked`'s error
    cascade, so a config whose only fault was its *size* fell through to the
    embedded-identity message — naming a fault it does not have.  A plain
    literal rather than an interpolation: the cascade's arms are scrutinised by
    `split` in the downstream `_ok_` results, and a `toString` application there
    defeats the dependent elimination. -/
def objectBudgetBootError : String :=
  "boot: platform config leaves no object-index room for the boot VSpace root, the " ++
    "per-core idle threads and the interrupt nodes " ++
    "(initialObjects + 1 + numCores + the line capacity must not exceed maxObjects) " ++
    "(PR #889 review rounds 18 and 19)"

/-- The first conjunct's diagnostic. -/
def objectIdDuplicateBootError : String :=
  "boot: duplicate object ID detected in platform config"

/-- The second's (PR #889 review round 2). -/
def idleSlotReservationBootError : String :=
  "boot: platform config occupies or references a reserved per-core idle slot " ++
    "(WS-RR RR5.13 / PR #889 review)"

/-- The third's (PR #889 review rounds 7 and 8). -/
def embeddedIdentityBootError : String :=
  "boot: an entry's embedded identity (a TCB's thread id, a SchedContext's id or a " ++
    "Reply's id) is not its own object id (PR #889 review rounds 7 and 8)"

/-- Returned only where no conjunct fails, which `wellFormedDiagnostic_reports_a_fault`
    shows the refusal path never reaches. -/
def wellFormedNoFaultBootError : String :=
  "boot: platform config rejected with no failing well-formedness conjunct (unreachable)"

/-- **PR #889 review round 23**: the refusal for a configuration that declares
no PEs, or more than the model has.  A plain constant, like its siblings: the
error arms are scrutinised structurally by `split`, and an interpolation where
the dependent elimination expects a literal fails. -/
def declaredCoreCountBootError : String :=
  "PlatformConfig.machineConfig.declaredCoreCount must be between 1 and numCores"

/-- **PR #889 review round 23**: the configuration declares between one and
`numCores` PEs.

`MachineConfig.declaredCoreCount` had an upper bound only — round 22's
`declaredCoresOfConfig` clamps a too-large count to `allCores`, and said nothing
about zero.  At zero the derivation yields the *empty* core list, so the boot
installs no idle thread on any core and leaves no dispatchable fallback, while
`bootAffinitiesDeclared []` is satisfied by any config whose TCBs are unpinned.
Such a boot returns `.ok` and its first scheduling point finds `currentOnCore`
empty on every core with nothing to select — the machine is not merely narrow,
it has nowhere to run.

`numCores_pos` makes the range non-empty, so this refuses exactly the degenerate
count and nothing a real deployment declares.  The upper bound is stated here
too rather than left to the clamp: a config asking for more PEs than the model
has is a mistake worth a diagnostic, not something to silently widen. -/
def declaredCoreCountInRange (config : PlatformConfig) : Bool :=
  0 < config.machineConfig.declaredCoreCount &&
    config.machineConfig.declaredCoreCount ≤ SeLe4n.Kernel.Concurrency.numCores

/-- AK8-A (WS-AK / C-M01): Cross-untyped physical-region disjointness for
boot configs. For any two distinct `.untyped` entries in `initialObjects`
where **neither is a direct child of the other**, their physical ranges
must not overlap.

The `children` side-conditions mirror the runtime
`Kernel.untypedRegionsDisjoint` invariant so a config-level witness
transports cleanly to the runtime post-state. At boot, configurations
typically list only top-level untypeds (no `children`), so the
side-conditions are vacuous and this reduces to pairwise region
disjointness across the whole untyped set — the case the audit §C-M01
finding was motivating.

This mirrors the existing `mmioRegionDisjointCheck` pattern (which validates
MMIO region disjointness at boot) and is the config-level precondition that
discharges the runtime `Kernel.untypedRegionsDisjoint` invariant. -/
def PlatformConfig.untypedRegionsDisjoint (config : PlatformConfig) : Prop :=
  ∀ (e₁ e₂ : ObjectEntry) (ut₁ ut₂ : UntypedObject),
    e₁ ∈ config.initialObjects →
    e₂ ∈ config.initialObjects →
    e₁.id ≠ e₂.id →
    e₁.obj = .untyped ut₁ →
    e₂.obj = .untyped ut₂ →
    (∀ c ∈ ut₁.children, c.objId ≠ e₂.id) →
    (∀ c ∈ ut₂.children, c.objId ≠ e₁.id) →
    ut₁.regionBase.val + ut₁.regionSize ≤ ut₂.regionBase.val ∨
    ut₂.regionBase.val + ut₂.regionSize ≤ ut₁.regionBase.val

/-- AK8-A: Empty config trivially satisfies `untypedRegionsDisjoint`. -/
theorem PlatformConfig.untypedRegionsDisjoint_empty :
    PlatformConfig.untypedRegionsDisjoint { initialObjects := [] } := by
  intro _ _ _ _ hMem _ _ _ _ _ _; exact absurd hMem (by simp)

/-- **WS-BP BP3.2**: the kind of memory an untyped of this flavour may
    describe — device memory for a device untyped, RAM otherwise. -/
def untypedRegionKind (ut : UntypedObject) : MemoryKind :=
  if ut.isDevice then .device else .ram

/-- **WS-BP BP3.2**: the untyped lies inside one region the machine declares,
    of its own kind. -/
def untypedWithinDeclaredRegion (mc : MachineConfig) (ut : UntypedObject) : Bool :=
  mc.memoryMap.any (fun r =>
    r.kind == untypedRegionKind ut &&
      decide (r.base.toNat ≤ ut.regionBase.toNat) &&
      decide (ut.regionBase.toNat + ut.regionSize ≤ r.endAddr))

/-- **WS-BP BP3.2**: the untyped overlaps nothing the kernel keeps for
    itself (`MachineConfig.kernelReserved`). -/
def untypedClearOfKernel (mc : MachineConfig) (ut : UntypedObject) : Bool :=
  mc.kernelReserved.all (fun k =>
    decide (ut.regionBase.toNat + ut.regionSize ≤ k.base.toNat) ||
      decide (k.endAddr ≤ ut.regionBase.toNat))

/-- **The untyped overlaps no device the kernel itself drives**
    (`MachineConfig.kernelDevices`), as seL4 hands out no device untyped over
    the kernel's own devices.  Either kind of untyped is refused there: a
    device untyped would let its holder map the kernel's interrupt controller
    or console, and a normal one already fails `untypedWithinDeclaredRegion`
    over device memory, so the check costs it nothing. -/
def untypedClearOfKernelDevices (mc : MachineConfig) (ut : UntypedObject) : Bool :=
  mc.kernelDevices.all (fun d =>
    decide (ut.regionBase.toNat + ut.regionSize ≤ d.base.toNat) ||
      decide (d.endAddr ≤ ut.regionBase.toNat))

/-- **WS-BP BP3.2**: two entries do not describe overlapping untyped memory —
    vacuous unless both are untypeds, and for one entry compared with
    itself. -/
def untypedEntriesDisjoint (e₁ e₂ : ObjectEntry) : Bool :=
  match e₁.obj, e₂.obj with
  | .untyped u₁, .untyped u₂ =>
      e₁.id == e₂.id ||
        decide (u₁.regionBase.val + u₁.regionSize ≤ u₂.regionBase.val) ||
        decide (u₂.regionBase.val + u₂.regionSize ≤ u₁.regionBase.val)
  | _, _ => true

/-- **WS-BP BP3.2**: the sixth `wellFormed` conjunct — **a boot untyped
    describes only memory it may.**

    An untyped is authority over physical memory: its holder retypes it into
    frames, page tables and kernel objects.  `bootSafeUntypedCheck` reads the
    carve state, never the extent, by design, and before this conjunct
    nothing else read an untyped's extent, so a configuration could hand the root task an untyped
    over the kernel's own image, a normal untyped over the GIC's registers, one
    over RAM the board does not have, or two untypeds over one range — each a
    route to memory the kernel never meant to give out.  seL4's boot derives
    the root task's untypeds from free memory with the kernel image removed;
    this kernel takes them from the integrator's configuration, so it refuses
    the configurations seL4's derivation cannot produce.  Four conditions:

    * **inside one declared region of its own kind** — a normal untyped in
      `.ram`, a device untyped in `.device` (`untypedWithinDeclaredRegion`);
    * **clear of the kernel's reserved extent** (`untypedClearOfKernel`, over
      the bound machine configuration's `kernelReserved`);
    * **clear of every device the kernel itself drives**
      (`untypedClearOfKernelDevices`, over `kernelDevices`), as seL4's boot
      excludes the kernel's devices from the device untypeds it hands out;
    * **disjoint from every other boot untyped** (`untypedEntriesDisjoint`) —
      the runtime check of the config-level `untypedRegionsDisjoint` the proof
      bridge takes as a hypothesis, which nothing on the live path decided
      before (`untypedPlacementRespected_untypedRegionsDisjoint`).

    Registered at `v0.36.2` in `docs/REGISTERED_DEBT.md` table B and closed
    here.  Not attacker-reachable — untypeds come only from the integrator's
    compiled configuration — so it closes a misconfiguration class and a model
    gap against seL4, not an exploit. -/
def untypedPlacementRespected (config : PlatformConfig) : Bool :=
  config.initialObjects.all (fun e =>
    match e.obj with
    | .untyped ut =>
        untypedWithinDeclaredRegion config.machineConfig ut &&
          untypedClearOfKernel config.machineConfig ut &&
          untypedClearOfKernelDevices config.machineConfig ut
    | _ => true) &&
  config.initialObjects.all (fun e₁ =>
    config.initialObjects.all (fun e₂ => untypedEntriesDisjoint e₁ e₂))

/-- The sixth conjunct's diagnostic. -/
def untypedPlacementBootError : String :=
  "boot: an untyped lies outside every declared region of its kind, overlaps the " ++
    "kernel's reserved extent or a device the kernel drives, or overlaps another " ++
    "boot untyped (WS-BP BP3.2)"

/-- **WS-BP BP3.2**: the runtime conjunct decides the config-level
    disjointness the proof bridge takes as a hypothesis — strictly more, since
    it ignores the `children` carve-out the Prop grants a parent and its direct
    child (a boot untyped has no children to carve). -/
theorem untypedPlacementRespected_untypedRegionsDisjoint (config : PlatformConfig)
    (h : untypedPlacementRespected config = true) : config.untypedRegionsDisjoint := by
  intro e₁ e₂ u₁ u₂ h₁ h₂ hNe hO₁ hO₂ _ _
  simp only [untypedPlacementRespected, Bool.and_eq_true, List.all_eq_true] at h
  have hPair := h.2 e₁ h₁ e₂ h₂
  simp only [untypedEntriesDisjoint, hO₁, hO₂, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hPair
  rcases hPair with (hId | hLe) | hLe
  · exact absurd hId hNe
  · exact Or.inl hLe
  · exact Or.inr hLe

/-- **WS-BP BP7.1**: the top-level table pages of the address spaces a
    configuration declares — one per configured `.vspaceRoot`, `none` for a root
    that names none. -/
def configuredRootTableBases (config : PlatformConfig) : List (Option SeLe4n.PAddr) :=
  config.initialObjects.filterMap (fun e =>
    match e.obj with
    | .vspaceRoot r => some r.tableBase
    | _ => none)

/-- **WS-BP BP7.1**: a pool page lies on a page boundary inside the kernel's
    reserved extent, so no boot untyped describes it
    (`untypedPlacementRespected`) and no thread can retype it out from under
    the table it holds. -/
def bootTablePoolPageAdmissible (mc : SeLe4n.MachineConfig) (p : SeLe4n.PAddr) : Bool :=
  p.toNat % 4096 == 0 &&
    mc.kernelReserved.any (fun r => decide (r.base.toNat ≤ p.toNat) && decide (p.toNat + 4096 ≤ r.endAddr))

/-- **WS-BP BP7.1**: the seventh `wellFormed` conjunct — **every configured
    address space owns a table page.**

    A thread's root needs a page of RAM for a table walk to start at; without
    one nothing can be mapped into it (`VSpaceRoot.translationReady`) and the
    context restore has nothing to install.  A carved root is carved *on* its
    page, and a configured root has no untyped to be carved from, so it takes a
    page of the binding's pool (`MachineConfig.bootTablePool`).  Three
    conditions: every configured root names a page of the pool; no two name the
    same page, since two address spaces over one table are one address space;
    and every pool page is admissible — page-aligned inside the kernel's
    reserved extent.  A configuration that configures no root satisfies it
    whatever its pool, which is every simulation binding. -/
def bootRootTablesPlaced (config : PlatformConfig) : Bool :=
  (configuredRootTableBases config).all (fun b =>
    b.any (fun p => config.machineConfig.bootTablePool.contains p)) &&
  decide ((configuredRootTableBases config).filterMap id).Nodup &&
  config.machineConfig.bootTablePool.all (bootTablePoolPageAdmissible config.machineConfig)

/-- The seventh conjunct's diagnostic. -/
def bootRootTablesBootError : String :=
  "boot: a configured VSpace root names no page of the binding's table-page pool, " ++
    "two roots share a page, or a pool page lies outside the kernel's reserved extent " ++
    "(WS-BP BP7.1)"

/-- WS-ZA ZA5.4 part 13: the capabilities a boot object holds — a CNode's slot
    cells and a thread's three space slots.  No other object holds one. -/
def bootEntryCapabilities (e : ObjectEntry) : List Capability :=
  match e.obj with
  | .cnode cn => cn.cells.toList.filterMap id
  | .tcb t => t.spaceCells.toList.filterMap id
  | _ => []

/-- **WS-ZA ZA5.4 part 13**: the eighth `wellFormed` conjunct — **each boot
    untyped is named by at most one capability, an untyped capability.**

    Since part 13 the free index is in the capability (seL4's `freeIndex`), and
    an untyped's memory is carved without overlap only while at most one
    capability to it can carve: a derivation sets its source full (seL4's
    `setUntypedCapAsFull`), so no transition makes a second carver — but the
    boot installs the configuration's capabilities as given, and two of them
    naming one untyped would be two carvers, each starting at its own index
    over the same memory.  seL4's boot hands the root task exactly one
    capability per untyped; this refuses a configuration that does otherwise.
    Since part 20 the count is of the capabilities naming the untyped
    (`Capability.namedObject`, seL4's `sameObjectAs`), and the one there is must
    be an untyped capability: a CNode-slot capability aliasing an untyped's id
    would sit in its run of the derivation preorder without being a carver, so
    a carve's new child would split the run (`TreeShapeOver.untypedNamed`).
    Not attacker-reachable — the configuration is the integrator's. -/
def untypedCapabilitiesUnique (config : PlatformConfig) : Bool :=
  let caps := config.initialObjects.flatMap bootEntryCapabilities
  config.initialObjects.all fun e =>
    match e.obj with
    | .untyped _ =>
      let named := caps.filter fun c => decide (c.namedObject = some e.id)
      decide (named.length ≤ 1) && named.all fun c => decide (c.target = .object e.id)
    | _ => true

/-- The eighth conjunct's diagnostic. -/
def untypedCapabilityDuplicateBootError : String :=
  "boot: two capabilities name one boot untyped, or one names it other than as " ++
    "the untyped itself, so two could carve its memory (WS-ZA ZA5.4 parts 13, 20)"

/-- **WS-ZA ZA6.32**: the ninth `wellFormed` conjunct — **the boot issues no
    interrupt-handler capability.**

    As in seL4, every interrupt line starts inactive (masked, no handler), and
    the one interrupt authority the boot hands out is the IRQControl
    capability: a handler capability is issued only by `seL4_IRQControl_Get`,
    which checks the line against the board (`interruptLineCount`, seL4's
    `Arch_checkIRQ`), refuses a line already active (`isIRQActive`) and puts
    the line at IRQSignal.  A configured handler capability would name a line
    no Get activated — one the board may not have, at IRQInactive — so the
    boot refuses it.  It precedes the dangling-capability conjunct because a
    handler capability names its line's interrupt node (`Capability.namedObject`),
    which the boot installs and the configuration does not, so the refusal is
    reported in its own words rather than as a dangling capability.  Not
    attacker-reachable — the configuration is the integrator's. -/
def bootIssuesNoInterruptHandler (config : PlatformConfig) : Bool :=
  (config.initialObjects.flatMap bootEntryCapabilities).all fun c =>
    match c.target with
    | .irqHandler _ => false
    | _ => true

/-- The ninth conjunct's diagnostic. -/
def bootInterruptHandlerBootError : String :=
  "boot: a configured capability is an interrupt handler; handlers are issued by " ++
    "seL4_IRQControl_Get (WS-ZA ZA6.32)"

/-- **WS-ZA ZA5.4 part 18**: the tenth `wellFormed` conjunct — **every boot
    capability names an object the boot installs.**

    The capability invariant holds every capability to a live object
    (`TreeShapeOver.live`, seL4's `valid_cap`): the object a capability names
    (`Capability.namedObject`) is in the store.  No transition makes a
    capability to an absent object, but the boot installs the configuration's
    capabilities as given, and the objects it installs are the configured ones
    and the boot VSpace root; a capability naming anything else would dangle
    from the first instruction.  seL4's boot creates every object before the
    capability to it; this refuses a configuration that names one it does not
    create.  Not attacker-reachable — the configuration is the integrator's. -/
def bootCapabilitiesNameInstalledObjects (config : PlatformConfig) : Bool :=
  (config.initialObjects.flatMap bootEntryCapabilities).all fun c =>
    match c.namedObject with
    | none => true
    | some o => config.initialObjects.any (fun e => decide (e.id = o)) ||
        config.bootVSpaceRoot.any (fun v => decide (v.id = o))

/-- The tenth conjunct's diagnostic. -/
def bootCapabilityDanglingBootError : String :=
  "boot: a capability names an object the configuration does not install " ++
    "(WS-ZA ZA5.4 part 18)"

/-- **Whether a boot capability's target names a configured object of the kind
    it claims**: a CNode-slot capability a configured CNode, a reply capability a
    configured Reply; every other target claims no kind. -/
@[inline] def bootCapTargetKindInstalled (objs : List ObjectEntry) (c : Capability) : Bool :=
  match c.target with
  | .cnodeSlotWord word => objs.any fun e => decide (e.id = (SeLe4n.Model.CapTarget.wordCnode word)) && e.obj.objectType == .cnode
  | .replyCap r => objs.any fun e => decide (e.id = r.toObjId) && e.obj.objectType == .reply
  | _ => true

/-- The tenth conjunct's companion — **every boot capability names an object of
    the kind its target claims.**

    The capability invariant holds every capability's target to its kind
    (`capTargetKindBacked`): a CNode-slot capability names a CNode and a reply
    capability a Reply.  The presence check above cannot say it — a CNode-slot
    capability into a configured endpoint names an object the boot installs —
    so the boot reads the configuration's objects for the kind.  The boot root
    and the interrupt nodes are no capability's CNode at boot: the root is an
    address space, and a node is reserved (`irqNodeIdsReserved`).  Not
    attacker-reachable — the configuration is the integrator's. -/
def bootCapabilitiesNameObjectsOfTheirKind (config : PlatformConfig) : Bool :=
  (config.initialObjects.flatMap bootEntryCapabilities).all
    (bootCapTargetKindInstalled config.initialObjects)

/-- **Whether configured entry `e`, were it the object a capability with guard
    width `guardSize` names at `o`, leaves the guard and its radix inside the
    64-bit word**: true unless `e` is a CNode at `o` whose radix and the width
    together exceed 64. -/
@[inline] def bootEntryRadixFits (guardSize : Nat) (o : SeLe4n.ObjId) (e : ObjectEntry) : Bool :=
  match e.obj with
  | .cnode cn => !(decide (e.id = o)) || decide (guardSize + cn.radixWidth ≤ 64)
  | _ => true

/-- **Whether a boot capability has seL4's CNode geometry**
    (`cnodeCapGeometryAt`): its guard fits its guard width, and every
    configured CNode it names takes the guard and its radix within the 64-bit
    word, the bound seL4's `updateCapData` puts on a CNode capability. -/
@[inline] def bootCapGeometryHolds (objs : List ObjectEntry) (c : Capability) : Bool :=
  decide (c.cnodeGuard.toNat < 2 ^ c.cnodeGuardSize.toNat) &&
  match c.target with
  | .object o => objs.all (bootEntryRadixFits c.cnodeGuardSize.toNat o)
  | _ => true

/-- **WS-SX SX2**: **every boot capability has seL4's CNode geometry** — the
    capability invariant's `cnodeCapGeometry` at boot.  The guard sits in the
    capability (seL4's `cap_cnode_cap`), so whether it fits a CNode is a fact
    about a capability and the object it names, read off the configuration.
    Not attacker-reachable — the configuration is the integrator's. -/
def bootCapabilitiesHaveCNodeGeometry (config : PlatformConfig) : Bool :=
  (config.initialObjects.flatMap bootEntryCapabilities).all
    (bootCapGeometryHolds config.initialObjects)

/-- The geometry conjunct's diagnostic. -/
def bootCapabilityGeometryBootError : String :=
  "boot: a CNode capability's guard exceeds its width, or its guard and the CNode's radix " ++
    "exceed the 64-bit word"

/-- The kind conjunct's diagnostic. -/
def bootCapabilityKindBootError : String :=
  "boot: a CNode-slot or reply capability names a configured object of another kind"

/-- **Whether a configured object binding names, by code, an entry that names it
    back**: `code = 0` (unbound), or some entry sits at `code - 1` and holds
    `back` as the opposite code (`KernelObject.bindingCodes`). -/
@[inline] def bootBindingNamedBack (objs : List ObjectEntry) (code back : Nat)
    (opposite : KernelObject → Nat) : Bool :=
  code == 0 || objs.any fun e' => e'.id.val + 1 == code && opposite e'.obj == back

/-- **WS-ZA ZA5.4 part 27**: the eleventh `wellFormed` conjunct — **every boot
    notification binding is reciprocal.**

    The IPC invariant holds a thread's bound notification and a notification's
    bound thread to name each other (`notificationBindingReciprocal`, seL4's
    `tcbBoundNotification` / `ntfnBoundTCB` pair, which `bindNotification`
    writes as one fact on both ends).  A configuration may pre-bind a thread to
    a notification, and the boot installs both as given; a thread naming a
    notification that does not name it back — or naming an object that is no
    notification, or nothing at all — would leave the pair broken from the first
    instruction, and the unbind and the retire both read one end to clear the
    other.  This refuses such a configuration.  Not attacker-reachable — the
    configuration is the integrator's. -/
def bootNotificationBindingsReciprocal (config : PlatformConfig) : Bool :=
  config.initialObjects.all fun e =>
    bootBindingNamedBack config.initialObjects e.obj.bindingCodes.1 (e.id.val + 1)
        (fun o => o.bindingCodes.2) &&
      bootBindingNamedBack config.initialObjects e.obj.bindingCodes.2 (e.id.val + 1)
        (fun o => o.bindingCodes.1)

/-- The eleventh conjunct's diagnostic. -/
def bootNotificationBindingBootError : String :=
  "boot: a thread and a notification the configuration binds do not name each " ++
    "other (WS-ZA ZA5.4 part 27)"

/-- **WS-ZA ZA5.5**: the twelfth `wellFormed` conjunct — **the configured
    service interfaces have distinct ids, none the reserved sentinel, and
    there are at most `maxInterfaces` of them.**  The fold inserts each under
    its id (`foldInterfaces`), so a duplicate would be lost silently, the
    second specification replacing the first; a refusal names it instead.  The
    registry is a sorted array of at most `maxInterfaces` entries
    (`InterfaceRegistry`), filled here and nowhere else, so a configuration
    naming more would lose the ones past the bound; the boot refuses it.  Not
    attacker-reachable — the configuration is the integrator's. -/
def bootInterfacesWellFormed (config : PlatformConfig) : Bool :=
  listAllDistinct (config.initialInterfaces.map (·.ifaceId.val)) &&
    config.initialInterfaces.all (fun spec => !spec.ifaceId.isReserved) &&
    decide (config.initialInterfaces.length ≤ 64)

/-- The twelfth conjunct's diagnostic. -/
def bootInterfaceBootError : String :=
  "boot: two configured service interfaces share an id, one uses the reserved " ++
    "sentinel id 0, or more than 64 are configured (WS-ZA ZA5.5)"

/-- **WS-ZA ZA6.32: the thirteenth `wellFormed` conjunct — the interrupt nodes'
    ids are the kernel's.**  The boot installs one interrupt node per line of
    the board at its reserved id (`irqNodeId`, seL4's `intStateIRQNode`, kernel
    memory no untyped covers), so a configured object — an initial object or
    the binding's VSpace root — at one of those ids would be overwritten by the
    install, or would be a node no line's state reaches.  The boot refuses it,
    as it refuses an object at an idle thread's reserved slot
    (`idleSlotsReserved`).  Not attacker-reachable — the configuration is the
    integrator's. -/
def irqNodeIdsReserved (config : PlatformConfig) : Bool :=
  config.initialObjects.all (fun e => !isIrqNodeObjId InterruptLineSet.capacity e.id) &&
    config.bootVSpaceRoot.all (fun r => !isIrqNodeObjId InterruptLineSet.capacity r.id)

/-- The thirteenth conjunct's diagnostic. -/
def irqNodeIdReservationBootError : String :=
  "boot: a configured object holds an interrupt node's reserved id (WS-ZA ZA6.32)"

/-- The configured object at `id`: the first entry naming it. -/
def PlatformConfig.configuredObject? (config : PlatformConfig) (id : SeLe4n.ObjId) :
    Option KernelObject :=
  (config.initialObjects.find? (·.id == id)).map (·.obj)

/-- `[b, b + n)` misses the region `k`. -/
def rangeClearOfRegion (b n : Nat) (k : SeLe4n.MemoryRegion) : Bool :=
  decide (b + n ≤ k.base.toNat) || decide (k.endAddr ≤ b)

/-- **The root server's memory is placed** (WS-SX SX5.1, D13): its pages are
    whole, inside one RAM region of the machine, and clear of every configured
    untyped, of the kernel's reserved extent (which holds the kernel image and
    the boot table pool), of every device the kernel drives, and of the region
    map of every extension the boot maps.  So no untyped describes them and no
    capability other than the boot's own can name them, as seL4's rootserver
    region is cut before any untyped is made. -/
def rootServerMemoryPlaced (config : PlatformConfig) (r : RootServerReservation) : Bool :=
  let mc := config.machineConfig
  let b := r.base.toNat
  let n := rootServerReserveBytes
  b % SeLe4n.pageBytes == 0 &&
    mc.memoryMap.any (fun reg => reg.kind == .ram && decide (reg.base.toNat ≤ b) &&
      decide (b + n ≤ reg.endAddr)) &&
    config.initialObjects.all (fun e =>
      match e.obj with
      | .untyped ut => decide (b + n ≤ ut.regionBase.toNat) ||
          decide (ut.regionBase.toNat + ut.regionSize ≤ b)
      | _ => true) &&
    mc.kernelReserved.all (rangeClearOfRegion b n) &&
    mc.kernelDevices.all (rangeClearOfRegion b n) &&
    r.ramExtensions.all (fun e => decide (b + n ≤ regionMapBaseOf e) ||
      decide (e.1 + e.2 ≤ b))

/-- **The root server's thread is configured to take a buffer** (WS-SX SX5.1,
    D14): the reservation names a configured thread whose buffer slot is empty,
    whose CSpace root is a configured CNode with the reservation's four slots
    in range and empty, and whose VSpace root is a configured address space
    that owns its top-level table page.  The slots are read from the CNode's
    slot array (`CNode.lookupCells`, which is `CNode.lookup`:
    `CNode.lookup_eq_lookupCells`), so a deployment's placement is decided by
    evaluation. -/
def rootServerTaskPlaced (config : PlatformConfig) (r : RootServerReservation) : Bool :=
  match config.configuredObject? r.thread.toObjId with
  | some (.tcb t) =>
    t.spaceCells[2].isNone &&
      (match config.configuredObject? t.cspaceRoot with
       | some (.cnode cn) => (List.range rootServerPages).all fun i =>
           decide ((r.cnodeSlot i).toNat < cn.cells.size) && (cn.lookupCells (r.cnodeSlot i)).isNone
       | _ => false) &&
      (match config.configuredObject? t.vspaceRoot with
       | some (.vspaceRoot vs) => vs.tableBase.isSome
       | _ => false)
  | _ => false

/-- **The root server's object ids are free** (WS-SX SX5.1): none is the
    sentinel, a core's idle slot, an interrupt node's, a configured object's or
    the boot VSpace root's. -/
def rootServerIdsFresh (config : PlatformConfig) (r : RootServerReservation) : Bool :=
  (List.range rootServerPages).all fun i =>
    let id := r.objId i
    !id.isReserved && !isIdleObjId id && !isIrqNodeObjId InterruptLineSet.capacity id &&
      config.initialObjects.all (fun e => e.id != id) &&
      config.bootVSpaceRoot.all (fun e => e.id != id)

/-- **The root task's buffer address is a page of its user window**: page
    aligned and one an address space may translate (`pageTableAddressable`). -/
def rootServerVAddrPlaced (r : RootServerReservation) : Bool :=
  r.bufferVAddr.toNat % SeLe4n.pageBytes == 0 &&
    SeLe4n.Kernel.Architecture.pageTableAddressable r.bufferVAddr

/-- **WS-SX SX5.1 (D13, D14)**: the sixteenth `wellFormed` conjunct — **the root
    server is placed.**  Vacuous without a reservation; with one, its memory,
    its thread, its object ids and its buffer address are each placed. -/
def rootServerPlaced (config : PlatformConfig) : Bool :=
  match config.rootServer with
  | none => true
  | some r => rootServerMemoryPlaced config r && rootServerTaskPlaced config r &&
      rootServerIdsFresh config r && rootServerVAddrPlaced r

/-- The sixteenth conjunct's diagnostic. -/
def rootServerPlacementBootError : String :=
  "boot: the root server's reservation is not four pages of RAM clear of every untyped, " ++
    "the kernel and every region map, names no configured thread able to take a buffer, " ++
    "reuses an object id, or names a buffer address outside the user window (WS-SX SX5.1)"

/-- **WS-SX SX53.1 (D87)**: id `x` lies in the range `r`, `[r.1, r.1 + r.2)`. -/
def objIdInRange (r : Nat × Nat) (x : Nat) : Bool :=
  decide (r.1 ≤ x) && decide (x < r.1 + r.2)

/-- Two extents (`(base, size)`) share no point. -/
def extentsDisjoint (a b : Nat × Nat) : Bool :=
  decide (a.1 + a.2 ≤ b.1) || decide (b.1 + b.2 ≤ a.1)

/-- Every two positions of `l` hold disjoint extents. -/
def extentsPairwiseDisjoint : List (Nat × Nat) → Bool
  | [] => true
  | r :: rest => rest.all (extentsDisjoint r) && extentsPairwiseDisjoint rest

theorem extentsDisjoint_iff (a b : Nat × Nat) :
    extentsDisjoint a b = true ↔ a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1 := by
  simp [extentsDisjoint]

/-- **Pairwise-disjoint extents, read by position**: the extents at two
distinct positions meet nowhere. -/
theorem extentsPairwiseDisjoint_getElem? :
    ∀ {l : List (Nat × Nat)}, extentsPairwiseDisjoint l = true →
      ∀ {i j : Nat} {a b : Nat × Nat}, l[i]? = some a → l[j]? = some b → i ≠ j →
        a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1
  | [], _, _, _, _, _, ha, _, _ => by simp at ha
  | r :: rest, h, i, j, a, b, ha, hb, hij => by
    simp only [extentsPairwiseDisjoint, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hAll, hRest⟩ := h
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 0, j + 1 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact (extentsDisjoint_iff _ _).mp (hAll b (List.mem_of_getElem? hb))
    | i + 1, 0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      exact ((extentsDisjoint_iff _ _).mp (hAll a (List.mem_of_getElem? ha))).symm
    | i + 1, j + 1 =>
      exact extentsPairwiseDisjoint_getElem? hRest ha hb (fun e => hij (by rw [e]))

/-- The extents' sizes added up, walked without building a list. -/
def extentsTotalSize : List (Nat × Nat) → Nat
  | [] => 0
  | r :: rest => r.2 + extentsTotalSize rest

/-- The ids the boot gives a label's objects: every configured object's and the
    root server's four.  The boot VSpace root is the kernel's own, like the
    idle threads, and is kept out of every range instead. -/
def labelledBootObjIds (config : PlatformConfig) : List Nat :=
  config.initialObjects.map (·.id.toNat) ++
    match config.rootServer with
    | none => []
    | some r => (List.range rootServerPages).map fun i => (r.objId i).toNat

/-- **WS-SX SX53.3 part 3.7.4.13: every id the boot gives an object of its
    configuration is an index of the object store** — below `maxObjects`: each
    configured object's, the root server's and the boot VSpace root's.  The
    idle threads and the interrupt nodes sit at fixed ids below it.  Every
    object of a deployed boot therefore has an id below the bound
    (`SystemState.objectIndexBounded`). -/
def bootObjIdsIndexed (config : PlatformConfig) : Bool :=
  (labelledBootObjIds config).all (fun x => decide (x < maxObjects)) &&
    config.bootVSpaceRoot.all (fun v => decide (v.id.toNat < maxObjects))

/-- **WS-SX SX53.1 (D87): the seventeenth `wellFormed` conjunct — the id ranges
    are placed.**  No two ranges meet; the ranges, the idle threads, the
    interrupt nodes and the boot VSpace root fit the object table
    (`maxObjects`), so the boot's objects and free ids do
    (`bootFromPlatformCheckedStartedFor_idPoolsCounted`); no range holds the
    sentinel, an idle thread's id, an interrupt node's or the boot VSpace
    root's; (WS-SX SX53.1 part 2) every range ends inside the physical address
    space, so every id a retype draws names memory the machine has
    (`objectIdInAddressSpace`); and, where ranges are configured, every object
    the boot gives a label lies in one of them.  A configuration with no range
    admits no retype, so its objects need none. -/
def objIdRangesPlaced (config : PlatformConfig) : Bool :=
  extentsPairwiseDisjoint config.objIdRanges &&
    decide (extentsTotalSize config.objIdRanges + SeLe4n.Kernel.Concurrency.numCores +
      InterruptLineSet.capacity + 1 ≤ maxObjects) &&
    config.objIdRanges.all (fun r =>
      decide (0 < r.1) &&
        extentsDisjoint r (idleThreadIdBase, SeLe4n.Kernel.Concurrency.numCores) &&
        extentsDisjoint r (irqNodeIdBase, InterruptLineSet.capacity) &&
        config.bootVSpaceRoot.all (fun v => !objIdInRange r v.id.toNat) &&
        decide (r.1 + r.2 ≤
          2 ^ config.machineConfig.physicalAddressWidth / SeLe4n.Kernel.maxObjectAllocSize) &&
        decide (r.1 + r.2 ≤ maxObjects)) &&
    (config.objIdRanges.isEmpty ||
      (labelledBootObjIds config).all fun x => config.objIdRanges.any fun r => objIdInRange r x) &&
    bootObjIdsIndexed config

/-- The seventeenth conjunct's diagnostic. -/
def objIdRangePlacementBootError : String :=
  "boot: two object-id ranges meet, the ranges do not fit the object table, a range " ++
    "holds a reserved id or ends past the physical address space, or a boot object " ++
    "lies outside every range or at an id past the object table (WS-SX SX53.1)"

/-- Every extent of one label is disjoint from every extent of another. -/
def partitionsDisjoint : List (List (Nat × Nat)) → Bool
  | [] => true
  | p :: rest =>
    rest.all (fun q => p.all fun a => q.all fun b => extentsDisjoint a b) &&
      partitionsDisjoint rest

/-- **A boot untyped is labelled**: its id lies in a configured range and its
    region inside an extent of that range's label's memory. -/
def untypedLabelled (config : PlatformConfig) (id : SeLe4n.ObjId) (ut : UntypedObject) : Bool :=
  (config.objIdRanges.zip config.memoryPartitions).any fun rp =>
    objIdInRange rp.1 id.toNat && rp.2.any fun e =>
      decide (e.1 ≤ ut.regionBase.toNat) && decide (ut.regionBase.toNat + ut.regionSize ≤ e.1 + e.2)

/-- **WS-SX SX53.1 (D87): the eighteenth `wellFormed` conjunct — the boot
    untypeds are labelled.**  No two labels' memory meets, and, where ranges are
    configured, every boot untyped's id lies in its label's range and its region
    in that label's memory (`untypedLabelled`), so a retype from it draws its
    ids from that label's range and carves that label's memory. -/
def bootUntypedsLabelled (config : PlatformConfig) : Bool :=
  partitionsDisjoint config.memoryPartitions &&
    (config.objIdRanges.isEmpty || config.initialObjects.all fun e =>
      match e.obj with
      | .untyped ut => untypedLabelled config e.id ut
      | _ => true)

/-- The eighteenth conjunct's diagnostic. -/
def bootUntypedLabelBootError : String :=
  "boot: two labels' memory meets, or a boot untyped's id or region lies outside its " ++
    "label's range or memory (WS-SX SX53.1)"

/-- Whether a boot object, if it is an address space, has a valid ASID in the
    slot of one of the pool objects `pools`; every other object answers
    `true`. -/
def bootRootAsidPooled (pools : List (Nat × SeLe4n.ObjId)) (o : KernelObject) : Bool :=
  match o with
  | .vspaceRoot r =>
      decide (r.asid ≠ SeLe4n.ASID.invalid) && pools.any fun p => p.1 == r.asid.poolSlot
  | _ => true

/-- WS-SX SX53.2 part 8: whether a boot object, if it is an ASID pool object,
    binds exactly the configured address spaces of its slot
    (`bootPoolEntries`); every other object answers `true`. -/
def bootPoolBindsConfigured (objs : List ObjectEntry) (o : KernelObject) : Bool :=
  match o with
  | .asidPool p => p.entries == bootPoolEntries objs p.slot
  | _ => true

/-- **WS-SX SX53.2 part 8: every boot pool binds exactly the configured address
    spaces of its slot** — no entry names an object that is not a configured
    address space of that ASID.  It holds by construction of a configuration
    built with `withBootAsidPools` (`bootPoolsBound_withBootAsidPools`). -/
def bootPoolsBound (objs : List ObjectEntry) : Bool :=
  objs.all fun e => bootPoolBindsConfigured objs e.obj

/-- **WS-SX SX53.2 part 8: a configuration built with `withBootAsidPools`
    passes the pool check**, when the objects it starts from hold no pool: each
    pool binds the address spaces of its slot among them, and the pools bind
    nothing themselves.  A deployment proves its pool check this way, not by
    evaluating the comparison of each pool's array. -/
theorem bootPoolsBound_withBootAsidPools (objs : List ObjectEntry)
    (pools : List (Nat × SeLe4n.ObjId))
    (h : objs.all (fun e => (bootEntryPool? e).isNone) = true) :
    bootPoolsBound (withBootAsidPools objs pools) = true := by
  have hE : ∀ k, bootPoolEntries (withBootAsidPools objs pools) k = bootPoolEntries objs k := by
    intro k
    unfold bootPoolEntries withBootAsidPools
    rw [List.foldl_append]
    generalize objs.foldl (bootEntryBind k) (AsidPoolTable.freshPool asidPoolSize) = acc
    induction pools generalizing acc with
    | nil => rfl
    | cons p ps ih => exact ih acc
  unfold bootPoolsBound
  rw [List.all_eq_true]
  intro e he
  rcases List.mem_append.mp he with he | he
  · have hN := List.all_eq_true.mp h e he
    unfold bootPoolBindsConfigured
    cases hO : e.obj with
    | asidPool p => simp [bootEntryPool?, hO] at hN
    | _ => rfl
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
    simp only [bootAsidPoolEntry, bootPoolBindsConfigured, hE]
    simp

/-- **WS-SX SX53.2 (D84), part 8: the boot's user address spaces take their
    ASIDs from its pool objects.**  Every pool object the boot configures is
    made for a slot of the pool table (`asidPoolCount`), no two for one slot,
    and binds exactly the configured address spaces of its slot
    (`bootPoolsBound`); every address space the boot installs for a thread has
    a valid ASID (not seL4's `asidInvalid`, `0`) in the slot of a pool object
    the boot configures, as seL4's initial thread's address space takes its
    ASID from pool `0`.  The kernel's own boot address space (`bootVSpaceRoot`)
    is no thread's: it holds ASID `0` and takes no pool.  A configuration with
    an address space and no pool is refused. -/
def bootAsidsPooled (config : PlatformConfig) : Bool :=
  (bootPoolPairs config.initialObjects).all (fun p => decide (p.1 < asidPoolCount)) &&
    decide ((bootPoolPairs config.initialObjects).map (·.1)).Nodup &&
    config.initialObjects.all
      (fun e => bootRootAsidPooled (bootPoolPairs config.initialObjects) e.obj) &&
    config.bootVSpaceRoot.all (fun e => decide (e.root.asid = SeLe4n.ASID.invalid)) &&
    bootPoolsBound config.initialObjects

/-- The nineteenth conjunct's diagnostic. -/
def bootAsidPoolBootError : String :=
  "boot: an ASID pool object's slot lies outside the pool table or is another's, a " ++
    "pool binds other than the address spaces of its slot, a boot address space's ASID " ++
    "is invalid or in no pool the boot configures, or the kernel's boot address space " ++
    "holds an ASID (WS-SX SX53.2)"

/-- Whether the boot object `o` at id `id`, if it is an address space, has its
    ASID's pool object (`pools`) in an id range with `id`.  Every other object
    answers `true`. -/
def bootRootAsidLabelled (ranges : List (Nat × Nat)) (pools : List (Nat × SeLe4n.ObjId))
    (id : Nat) (o : KernelObject) : Bool :=
  match o with
  | .vspaceRoot r =>
      pools.any fun p => p.1 == r.asid.poolSlot &&
        ranges.any fun rg => objIdInRange rg p.2.val && objIdInRange rg id
  | _ => true

/-- **WS-SX SX53.2 part 6, part 8: each boot binding carries its root's
    label.**  Where the configuration has id ranges, every address space it
    installs shares an id range with its ASID's pool object, so under a
    labelling constant on the ranges the pool's label, its object's
    (`LabelingContext.asidPoolLabelOf`), is the root's label
    (`bootFromPlatformCheckedStartedFor_asidBindingsLabelled`).  It reads the
    boot's own bindings, not who holds the ASID-control capability. -/
def bootRootsAsidLabelled (config : PlatformConfig) : Bool :=
  config.objIdRanges.isEmpty ||
    config.initialObjects.all fun e =>
      bootRootAsidLabelled config.objIdRanges (bootPoolPairs config.initialObjects) e.id.val e.obj

/-- The twentieth conjunct's diagnostic. -/
def bootRootAsidLabelBootError : String :=
  "boot: a boot address space's ASID lies in a pool object of none of its own " ++
    "id ranges (WS-SX SX53.2)"

/-- U6-E/F: A well-formed PlatformConfig has unique IRQs, unique object IDs,
    (WS-RR RR5.13, PR #889 review) keeps the per-core idle slots free,
    (PR #889 review rounds 7 and 8) stores every TCB, SchedContext and Reply
    under its own id, (round 18) leaves object-index room for the boot
    root and the per-core idle threads, (round 23) declares between one and
    `numCores` PEs, (WS-BP BP3.2) places every boot untyped over memory it
    may describe, (WS-BP BP7.1) gives every configured address space a
    table page of its own, (WS-ZA ZA5.4 part 13) names each boot untyped
    by at most one capability, (part 18) names only objects it installs, and
    (part 27) binds threads and notifications only in reciprocal pairs, and
    (WS-ZA ZA5.5) installs service interfaces under distinct, non-sentinel
    ids, and (WS-ZA ZA6.32) names only interrupt lines the board has and
    places no object at an interrupt node's reserved id, and (WS-SX SX5.1)
    places its root server's reservation (`rootServerPlaced`), and (WS-SX
    SX53.1) places its id ranges and labels its boot untypeds, and (WS-SX
    SX53.2) takes its address spaces' ASIDs from its pools
    (`bootAsidsPooled`) and labels each boot binding as its root
    (`bootRootsAsidLabelled`). -/
def PlatformConfig.wellFormed (config : PlatformConfig) : Bool :=
  objectIdsUnique config.initialObjects &&
    idleSlotsReserved config && embeddedIdentitiesMatchSlots config &&
    objectBudgetRespected config && declaredCoreCountInRange config &&
    untypedPlacementRespected config && bootRootTablesPlaced config &&
    untypedCapabilitiesUnique config && bootIssuesNoInterruptHandler config &&
    bootCapabilitiesNameInstalledObjects config && bootCapabilitiesNameObjectsOfTheirKind config &&
    bootNotificationBindingsReciprocal config && bootInterfacesWellFormed config &&
    irqNodeIdsReserved config && bootCapabilitiesHaveCNodeGeometry config &&
    rootServerPlaced config && objIdRangesPlaced config && bootUntypedsLabelled config &&
    bootAsidsPooled config && bootRootsAsidLabelled config

/-- **WS-ZA ZA5.5**: a well-formed config installs at most `maxInterfaces`
    service interfaces, with distinct, non-sentinel ids. -/
theorem PlatformConfig.wellFormed_bootInterfacesWellFormed (config : PlatformConfig)
    (h : config.wellFormed = true) : bootInterfacesWellFormed config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- **WS-ZA ZA6.32**: a well-formed config names only interrupt lines the
    board has. -/
theorem PlatformConfig.wellFormed_bootIssuesNoInterruptHandler (config : PlatformConfig)
    (h : config.wellFormed = true) : bootIssuesNoInterruptHandler config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- **WS-ZA ZA6.32**: a well-formed config places no object at an interrupt
    node's id. -/
theorem PlatformConfig.wellFormed_irqNodeIdsReserved (config : PlatformConfig)
    (h : config.wellFormed = true) : irqNodeIdsReserved config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

theorem irqNodeIdsReserved_initialObject {config : PlatformConfig}
    (h : irqNodeIdsReserved config = true) {e : ObjectEntry} (he : e ∈ config.initialObjects) :
    isIrqNodeObjId InterruptLineSet.capacity e.id = false := by
  simp only [irqNodeIdsReserved, Bool.and_eq_true, List.all_eq_true] at h
  simpa using h.1 e he

theorem irqNodeIdsReserved_bootVSpaceRoot {config : PlatformConfig}
    (h : irqNodeIdsReserved config = true) {v : BootVSpaceRootEntry}
    (hv : config.bootVSpaceRoot = some v) :
    isIrqNodeObjId InterruptLineSet.capacity v.id = false := by
  simp only [irqNodeIdsReserved, Bool.and_eq_true, hv] at h
  simpa [Option.all] using h.2

/-- **PR #889 review round 23**: a well-formed config declares at least one PE
    and no more than the model has.  Zero is what this refuses: the derivation
    would hand the boot an empty core list, so no core would get an idle thread
    and the first scheduling point would find nothing to select anywhere. -/
theorem PlatformConfig.wellFormed_declaredCoreCountInRange (config : PlatformConfig)
    (h : config.wellFormed = true) : declaredCoreCountInRange config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- **WS-BP BP7.1**: a well-formed config gives every configured address space
    a table page of its own. -/
theorem PlatformConfig.wellFormed_bootRootTablesPlaced (config : PlatformConfig)
    (h : config.wellFormed = true) : bootRootTablesPlaced config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- **WS-ZA ZA5.4 part 13**: a well-formed config names each boot untyped by
    at most one capability. -/
theorem PlatformConfig.wellFormed_untypedCapabilitiesUnique (config : PlatformConfig)
    (h : config.wellFormed = true) : untypedCapabilitiesUnique config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- **WS-ZA ZA5.4 part 18**: a well-formed config's capabilities name only
    objects the boot installs. -/
theorem PlatformConfig.wellFormed_bootCapabilitiesNameInstalledObjects (config : PlatformConfig)
    (h : config.wellFormed = true) : bootCapabilitiesNameInstalledObjects config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- A well-formed config's CNode-slot and reply capabilities name configured
    objects of their kind. -/
theorem PlatformConfig.wellFormed_bootCapabilitiesHaveCNodeGeometry (config : PlatformConfig)
    (h : config.wellFormed = true) : bootCapabilitiesHaveCNodeGeometry config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

theorem PlatformConfig.wellFormed_bootCapabilitiesNameObjectsOfTheirKind (config : PlatformConfig)
    (h : config.wellFormed = true) : bootCapabilitiesNameObjectsOfTheirKind config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- **WS-ZA ZA5.4 part 27**: a well-formed config binds threads and
    notifications only in reciprocal pairs. -/
theorem PlatformConfig.wellFormed_bootNotificationBindingsReciprocal (config : PlatformConfig)
    (h : config.wellFormed = true) : bootNotificationBindingsReciprocal config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- **WS-BP BP3.2**: a well-formed config places every boot untyped over
    memory it may describe. -/
theorem PlatformConfig.wellFormed_untypedPlacementRespected (config : PlatformConfig)
    (h : config.wellFormed = true) : untypedPlacementRespected config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- **WS-BP BP3.2**: ...so a well-formed config discharges the proof bridge's
    untyped-disjointness hypothesis. -/
theorem PlatformConfig.wellFormed_untypedRegionsDisjoint (config : PlatformConfig)
    (h : config.wellFormed = true) : config.untypedRegionsDisjoint :=
  untypedPlacementRespected_untypedRegionsDisjoint config
    (config.wellFormed_untypedPlacementRespected h)

/-- **WS-SX SX53.1 (D87)**: a well-formed config places its id ranges — what
    the boot's pools read (`linkBootCapabilities_idPoolsSound`). -/
theorem PlatformConfig.wellFormed_objIdRangesPlaced (config : PlatformConfig)
    (h : config.wellFormed = true) : objIdRangesPlaced config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- **WS-SX SX53.1 (D87)**: a well-formed config labels its boot untypeds — what
    places each in a pool (`bootFromPlatformCheckedStartedFor_untypedsPooled`). -/
theorem PlatformConfig.wellFormed_bootUntypedsLabelled (config : PlatformConfig)
    (h : config.wellFormed = true) : bootUntypedsLabelled config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- **WS-SX SX53.2 (D84)**: a well-formed config takes its user address spaces'
    ASIDs from its pools (`bootAsidsPooled_sound`). -/
theorem PlatformConfig.wellFormed_bootAsidsPooled (config : PlatformConfig)
    (h : config.wellFormed = true) : bootAsidsPooled config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- **WS-SX SX53.2 part 6**: a well-formed config labels each boot binding as
    its root (`bootRootsAsidLabelled_sound`). -/
theorem PlatformConfig.wellFormed_bootRootsAsidLabelled (config : PlatformConfig)
    (h : config.wellFormed = true) : bootRootsAsidLabelled config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- **WS-SX SX53.2 part 6, part 8: what the binding-label check gives**: where
    id ranges are configured, every boot address space's ASID lies in the slot
    of a pool object that shares an id range with the address space. -/
theorem bootRootsAsidLabelled_sound {config : PlatformConfig}
    (h : bootRootsAsidLabelled config = true) (hNe : config.objIdRanges ≠ [])
    {e : ObjectEntry} (he : e ∈ config.initialObjects) {r : VSpaceRoot}
    (hr : e.obj = .vspaceRoot r) :
    ∃ p ∈ bootPoolPairs config.initialObjects, p.1 = r.asid.poolSlot ∧
      ∃ rg ∈ config.objIdRanges, objIdInRange rg p.2.val = true ∧
        objIdInRange rg e.id.val = true := by
  simp only [bootRootsAsidLabelled, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  rcases h with h0 | hAll
  · exact absurd h0 hNe
  · have := hAll e he
    rw [hr] at this
    simp only [bootRootAsidLabelled, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨p, hp, hk, rg, hrg, h1, h2⟩ := this
    exact ⟨p, hp, hk, rg, hrg, h1, h2⟩

/-- **WS-SX SX53.2 part 8: the boot's table names, in a slot it has a pool
    for, exactly that pool**: no two pools are made for one slot
    (`bootAsidsPooled`), so the table's lookup of a pool's slot is that pool. -/
theorem bootPoolPairs_lookup {pools : List (Nat × SeLe4n.ObjId)} (hNd : (pools.map (·.1)).Nodup)
    {p : Nat × SeLe4n.ObjId} (hp : p ∈ pools) : pools.lookup p.1 = some p.2 := by
  induction pools with
  | nil => cases hp
  | cons q qs ih =>
    rw [List.map_cons, List.nodup_cons] at hNd
    obtain ⟨k, v⟩ := q
    rcases List.mem_cons.mp hp with rfl | hq
    · simp [List.lookup]
    · have hne : p.1 ≠ k := fun e => hNd.1 (List.mem_map.mpr ⟨p, hq, e⟩)
      have hk : ¬(p.1 == k) = true := by simpa using hne
      simp only [List.lookup, hk]
      exact ih hNd.2 hq

/-- **WS-SX SX53.2 (D84), part 8: what the check gives**: every pool object
    the configuration installs is made for a slot of the table, no two for one
    slot, and binds exactly the configured address spaces of its slot; every
    address space the configuration installs for a thread has a valid ASID in
    the slot of one of them; and the kernel's boot address space holds ASID
    `0`. -/
theorem bootAsidsPooled_sound {config : PlatformConfig} (h : bootAsidsPooled config = true) :
    (∀ p ∈ bootPoolPairs config.initialObjects, p.1 < asidPoolCount) ∧
    ((bootPoolPairs config.initialObjects).map (·.1)).Nodup ∧
    (∀ e ∈ config.initialObjects, ∀ r : VSpaceRoot,
      e.obj = .vspaceRoot r → r.asid ≠ SeLe4n.ASID.invalid ∧
        ∃ p ∈ bootPoolPairs config.initialObjects, p.1 = r.asid.poolSlot) ∧
    (∀ e, config.bootVSpaceRoot = some e → e.root.asid = SeLe4n.ASID.invalid) ∧
    (∀ e ∈ config.initialObjects, ∀ p : AsidPool,
      e.obj = .asidPool p → p.entries = bootPoolEntries config.initialObjects p.slot) := by
  simp only [bootAsidsPooled, bootPoolsBound, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hK, hNd⟩, hAll⟩, hB⟩, hP⟩ := h
  refine ⟨hK, hNd, fun e he r hr => ?_, fun e he => ?_, fun e he p hp => ?_⟩
  · have := hAll e he
    rw [hr] at this
    simp only [bootRootAsidPooled, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      beq_iff_eq] at this
    exact this
  · rw [he] at hB; simpa using hB
  · have := hP e he
    rw [hp] at this
    simpa only [bootPoolBindsConfigured, beq_iff_eq] using this

/-- PR #889 review round 18: a well-formed config leaves room for the boot
    root and the idle threads. -/
theorem PlatformConfig.wellFormed_objectBudgetRespected (config : PlatformConfig)
    (h : config.wellFormed = true) : objectBudgetRespected config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- PR #889 review round 19 (maintainer follow-up): the `wellFormed` conjuncts
    paired with the diagnostic each one owns.

    The `else if` cascade this replaces was a *second* enumeration of the same
    conjuncts, and the two drifted twice: round 2 found `idleSlotsReserved`
    reported as a duplicate object id, and round 19 found
    `objectBudgetRespected` reported as an embedded-identity mismatch — each
    time because a conjunct was added to `wellFormed` and not to the cascade.
    One list read by both cannot drift that way, `wellFormed_eq_all_conjuncts`
    fails to elaborate if a conjunct is added to only one of them, and the
    refusal's *depth* is no longer encoded in five downstream tactic scripts. -/
def wellFormedConjuncts (config : PlatformConfig) : List (Bool × String) :=
  [(objectIdsUnique config.initialObjects, objectIdDuplicateBootError),
   (idleSlotsReserved config, idleSlotReservationBootError),
   (embeddedIdentitiesMatchSlots config, embeddedIdentityBootError),
   (objectBudgetRespected config, objectBudgetBootError),
   (declaredCoreCountInRange config, declaredCoreCountBootError),
   (untypedPlacementRespected config, untypedPlacementBootError),
   (bootRootTablesPlaced config, bootRootTablesBootError),
   (untypedCapabilitiesUnique config, untypedCapabilityDuplicateBootError),
   (bootIssuesNoInterruptHandler config, bootInterruptHandlerBootError),
   (bootCapabilitiesNameInstalledObjects config, bootCapabilityDanglingBootError),
   (bootCapabilitiesNameObjectsOfTheirKind config, bootCapabilityKindBootError),
   (bootNotificationBindingsReciprocal config, bootNotificationBindingBootError),
   (bootInterfacesWellFormed config, bootInterfaceBootError),
   (irqNodeIdsReserved config, irqNodeIdReservationBootError),
   (bootCapabilitiesHaveCNodeGeometry config, bootCapabilityGeometryBootError),
   (rootServerPlaced config, rootServerPlacementBootError),
   (objIdRangesPlaced config, objIdRangePlacementBootError),
   (bootUntypedsLabelled config, bootUntypedLabelBootError),
   (bootAsidsPooled config, bootAsidPoolBootError),
   (bootRootsAsidLabelled config, bootRootAsidLabelBootError)]

/-- The first conjunct `config` fails, reported in its own words. -/
def wellFormedDiagnostic (config : PlatformConfig) : String :=
  match (wellFormedConjuncts config).find? (fun row => !row.1) with
  | some row => row.2
  | none => wellFormedNoFaultBootError

/-- The pin: `wellFormed` and the diagnostic list enumerate the same conjuncts.
    A conjunct added to one and not the other fails here. -/
theorem wellFormed_eq_all_conjuncts (config : PlatformConfig) :
    config.wellFormed = (wellFormedConjuncts config).all (·.1) := by
  simp [PlatformConfig.wellFormed, wellFormedConjuncts, Bool.and_assoc]

/-- A refused config always has a failing conjunct to name, so the refusal path
    never returns `wellFormedNoFaultBootError`. -/
theorem wellFormedDiagnostic_reports_a_fault (config : PlatformConfig)
    (h : config.wellFormed = false) :
    ((wellFormedConjuncts config).find? (fun row => !row.1)).isSome = true := by
  rw [wellFormed_eq_all_conjuncts] at h
  cases hFind : (wellFormedConjuncts config).find? (fun row => !row.1) with
  | some _ => rfl
  | none =>
      rw [List.find?_eq_none] at hFind
      have hAll : ((wellFormedConjuncts config).all (·.1)) = true := by
        simp only [List.all_eq_true]
        intro row hRow
        simpa using hFind row hRow
      rw [hAll] at h
      exact absurd h (by simp)

/-- **PR #889 review round 23**: ...and duplicate-free object ids. -/
theorem PlatformConfig.wellFormed_objectIdsUnique (config : PlatformConfig)
    (h : config.wellFormed = true) : objectIdsUnique config.initialObjects = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- **WS-RR RR5.13**: a well-formed config reserves the idle slots. -/
theorem PlatformConfig.wellFormed_idleSlotsReserved (config : PlatformConfig)
    (h : config.wellFormed = true) : idleSlotsReserved config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- PR #889 review round 8: a well-formed config stores every id-carrying
    object under its own id. -/
theorem PlatformConfig.wellFormed_embeddedIdentitiesMatchSlots (config : PlatformConfig)
    (h : config.wellFormed = true) : embeddedIdentitiesMatchSlots config = true := by
  simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]

/-- PR #889 review round 7: a well-formed config stores every TCB under its
    own thread id. -/
theorem PlatformConfig.wellFormed_tcbIdentitiesMatchSlots (config : PlatformConfig)
    (h : config.wellFormed = true) : tcbIdentitiesMatchSlots config = true :=
  ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp (config.wellFormed_embeddedIdentitiesMatchSlots h)).1).1

/-- PR #889 review round 8: a well-formed config stores every SchedContext
    under its own id. -/
theorem PlatformConfig.wellFormed_schedContextIdentitiesMatchSlots (config : PlatformConfig)
    (h : config.wellFormed = true) : schedContextIdentitiesMatchSlots config = true :=
  ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp (config.wellFormed_embeddedIdentitiesMatchSlots h)).1).2

/-- PR #889 review round 8: a well-formed config stores every Reply under its
    own id. -/
theorem PlatformConfig.wellFormed_replyIdentitiesMatchSlots (config : PlatformConfig)
    (h : config.wellFormed = true) : replyIdentitiesMatchSlots config = true :=
  ((Bool.and_eq_true _ _).mp (config.wellFormed_embeddedIdentitiesMatchSlots h)).2

/-- PR #889 review round 7: the identity relation, entry by entry. -/
theorem tcbIdentitiesMatchSlots_tid_eq (config : PlatformConfig)
    (h : tcbIdentitiesMatchSlots config = true) :
    ∀ e ∈ config.initialObjects, ∀ tcb : TCB, e.obj = .tcb tcb → tcb.tid.toObjId = e.id := by
  intro e he tcb hObj
  have hE := List.all_eq_true.mp h e he
  simp only [hObj, beq_iff_eq] at hE
  exact hE

/-- PR #889 review round 8: the SchedContext identity relation, entry by entry. -/
theorem schedContextIdentitiesMatchSlots_scId_eq (config : PlatformConfig)
    (h : schedContextIdentitiesMatchSlots config = true) :
    ∀ e ∈ config.initialObjects, ∀ sc : SchedContext,
      e.obj = .schedContext sc → sc.scId.toObjId = e.id := by
  intro e he sc hObj
  have hE := List.all_eq_true.mp h e he
  simp only [hObj, beq_iff_eq] at hE
  exact hE

/-- PR #889 review round 8: the Reply identity relation, entry by entry. -/
theorem replyIdentitiesMatchSlots_replyId_eq (config : PlatformConfig)
    (h : replyIdentitiesMatchSlots config = true) :
    ∀ e ∈ config.initialObjects, ∀ r : Reply,
      e.obj = .reply r → r.replyId.toObjId = e.id := by
  intro e he r hObj
  have hE := List.all_eq_true.mp h e he
  simp only [hObj, beq_iff_eq] at hE
  exact hE

/-- **WS-RR RR5.13**: no config object sits in an idle slot under the reservation. -/
theorem idleSlotsReserved_initialObjects (config : PlatformConfig)
    (h : idleSlotsReserved config = true) :
    ∀ e ∈ config.initialObjects, isIdleObjId e.id = false := by
  intro e he
  have h1 := ((Bool.and_eq_true _ _).mp h).1
  have hE := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h1 e he)
  simpa using hE.1

/-- PR #889 review round 2: no config object references an idle slot under the
    reservation. -/
theorem idleSlotsReserved_no_idle_references (config : PlatformConfig)
    (h : idleSlotsReserved config = true) :
    ∀ e ∈ config.initialObjects, bootObjectReferencesReservedIdleSlot e.obj = false := by
  intro e he
  have h1 := ((Bool.and_eq_true _ _).mp h).1
  have hE := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h1 e he)
  simpa using hE.2

/-- PR #889 review round 7: no boot TCB's own identity is an idle thread's —
    the first disjunct of the reference check's TCB arm. -/
theorem idleSlotsReserved_no_idle_tid (config : PlatformConfig)
    (h : idleSlotsReserved config = true) :
    ∀ e ∈ config.initialObjects, ∀ tcb : TCB, e.obj = .tcb tcb →
      SeLe4n.Kernel.isIdleThreadId tcb.tid = false := by
  intro e he tcb hObj
  have hRef := idleSlotsReserved_no_idle_references config h e he
  rw [hObj] at hRef
  simp only [bootObjectReferencesReservedIdleSlot, tcbReferencesReservedIdleSlot_def,
    Bool.or_eq_false_iff, and_assoc] at hRef
  exact hRef.1

/-- PR #889 review round 8: no boot TCB's `queuePPrev` names an idle thread —
    the link the projection-based arm never read. -/
theorem idleSlotsReserved_no_idle_queuePPrev (config : PlatformConfig)
    (h : idleSlotsReserved config = true) :
    ∀ e ∈ config.initialObjects, ∀ tcb : TCB, e.obj = .tcb tcb →
      ∀ prev, tcb.queuePPrev = some (.tcbNext prev) →
        SeLe4n.Kernel.isIdleThreadId prev = false := by
  intro e he tcb hObj prev hPrev
  have hRef := idleSlotsReserved_no_idle_references config h e he
  rw [hObj] at hRef
  simp only [bootObjectReferencesReservedIdleSlot, tcbReferencesReservedIdleSlot_def,
    Bool.or_eq_false_iff, and_assoc] at hRef
  have hLink := hRef.2.2.2.2.2.2.1
  rw [hPrev] at hLink
  exact hLink

/-- **WS-RR RR5.13**: the boot VSpace root, when present, is not in an idle slot
    under the reservation. -/
theorem idleSlotsReserved_bootVSpaceRoot (config : PlatformConfig)
    (h : idleSlotsReserved config = true) (entry : BootVSpaceRootEntry)
    (hSome : config.bootVSpaceRoot = some entry) : isIdleObjId entry.id = false := by
  have h2 := ((Bool.and_eq_true _ _).mp h).2
  rw [hSome] at h2
  simpa using h2

/-- U6-E/F: Empty config is well-formed. -/
theorem PlatformConfig.wellFormed_empty :
    PlatformConfig.wellFormed { initialObjects := [] } = true := by
  decide

/-- X2-F: Transparent empty object ID uniqueness — fully kernel-evaluable. -/
theorem objectIdsUniqueTransparent_empty : objectIdsUniqueTransparent [] = true := by
  decide

-- ============================================================================
-- AJ3-C (M-16): bootSafeObjectCheck — Bool mirror of bootSafeObject
-- ============================================================================

/-! ### The per-kind boot-safety checks, pinned by constructor arity

PR #889 review round 8 (the sweep the reservation's fix implies).  The
reservation's TCB arm and this check's TCB arm were the same shape — a
hand-written list of fields — and the review found `queuePPrev` missing from
**both**.  Pinning one list and leaving its sibling is exactly the "fix applied
at one site and not its siblings" this project keeps re-learning, so each arm
below destructures its constructor: the pattern names every field (the ones the
check does not constrain as `_`), so a field added to any kernel object fails
this file with an arity error until the author says whether a boot object may
carry it.

The bodies are unchanged; each is restated in projection form by a `…_def`
lemma proved by `rfl` (structure eta), because a `simp only` that unfolds a
27-field constructor match times out at `whnf` while the rewrite does not.

`.vspaceRoot` is the one arm with no pin, and needs none: it passes the whole
object to `bootSafeVSpaceRootCheck`, so there is no enumeration here to drift —
a new `VSpaceRoot` field is that checker's to classify, in its own module. -/

/-- A boot **endpoint** is inert: both intrusive queues empty, and no service
    registered on it.  Since WS-ZA ZA5.9 the flag *is* the registration (the
    registry is read off the endpoints, `SystemState.serviceRegistry`), and the
    boot installs none, so an endpoint that came up carrying one would register
    a service no configuration named — against an interface nothing checked
    (`serviceRegistry_none_of_bootShape` reads the empty registry off this
    clause).  The registration's words beside the flag are read only while it is
    set (`Endpoint.service`), so they are left unconstrained. -/
def bootSafeEndpointCheck (ep : Endpoint) : Bool :=
  match ep with
  | ⟨_sendHead, _sendTail, _recvHead, _recvTail, _serviceRegistered, _serviceInterfaceId,
      _serviceMethodCount, _serviceMaxMessageSize, _serviceMaxResponseSize, _serviceRequiresGrant,
      _serviceCapRights, _serviceCapBadgeWord, _serviceCapBadged, _serviceCapMapAsid,
      _serviceCapMapVaddr, _serviceCapMapEpoch, _serviceCapMapped, _serviceCapFreeIndex⟩ =>
    ep.sendQ.head.isNone && ep.sendQ.tail.isNone &&
    ep.receiveQ.head.isNone && ep.receiveQ.tail.isNone && !ep.serviceRegistered

@[simp] theorem bootSafeEndpointCheck_def (ep : Endpoint) :
    bootSafeEndpointCheck ep =
      (ep.sendQ.head.isNone && ep.sendQ.tail.isNone &&
       ep.receiveQ.head.isNone && ep.receiveQ.tail.isNone && !ep.serviceRegistered) := rfl

/-- A boot **notification** is idle, unwaited and unbadged, and carries clean
    taint words (the boot records no taint, `SystemState.taintStored`).  `boundTCB` is
    unconstrained here — a boot notification may be pre-bound to a config
    thread; what it may not be bound to is an idle thread, which is the
    reservation's `notificationReferencesReservedIdleSlot`. -/
def bootSafeNotificationCheck (notif : Notification) : Bool :=
  match notif with
  | ⟨_state, _waitHeadCode, _waitTailCode, _hasPendingBadge, _pendingWord, _cleared, _boundTCBCode,
      -- The taint words name no object.
      _taintTag0, _taintTag1, _taintTag2, _taintTag3, _taintTag4, _taintTag5, _taintTag6, _taintTag7, _taintCount, _taintSaturated,
      _schedContextCode⟩ =>
    decide (notif.state = .idle) && notif.waitHead.isNone && notif.waitTail.isNone &&
    notif.pendingBadge.isNone && decide (notif.taintWords = {}) &&
    -- Bound to no scheduling context: a boot state has run no
    -- `SchedContext_Bind`, and a boot context names no notification.
    notif.schedContextCode == 0

@[simp] theorem bootSafeNotificationCheck_def (notif : Notification) :
    bootSafeNotificationCheck notif =
      (decide (notif.state = .idle) && notif.waitHead.isNone && notif.waitTail.isNone &&
       notif.pendingBadge.isNone && decide (notif.taintWords = {}) &&
       notif.schedContextCode == 0) := rfl

/-- **WS-BP BP3.5**: a boot **capability** carries a valid badge if it carries
    one, and is not a reply capability.

    Both are clauses of `bootSafeObject`'s CNode arm, and until BP3.5 neither
    was checked: the runtime sweep checked a CNode's shape and nothing about
    what its slots hold, so a configuration whose CNode held a reply capability
    — which can only dangle at boot, since reply capabilities are minted at
    runtime from retyped Reply objects — or an out-of-range badge passed the
    checked boot, and the state it installed violated the capability bundle's
    `replyCapPointsToValidReply` and `capabilityBadgesWellFormed`.  The
    Prop-level predicate stated the rule and the validator did not enforce it;
    the proof bridge assumed it (`PlatformConfig.bootSafe`) and the production
    boot never established it.  Now the check decides it, per capability. -/
def bootSafeCapCheck (cap : Capability) : Bool :=
  (match cap.badge with
   | some b => b.isValid
   | none => true) &&
  (match cap.target with
   | .replyCap _ => false
   | _ => true) &&
  -- **WS-BP BP7.1 (`v0.36.7`)**: and it records no frame mapping.  A mapping
  -- record is written only by `.vspaceMap`, on the capability that made the
  -- mapping; a configured one names a mapping no capability made (the boot
  -- admits no frame and no user mapping), so destroying the capability would
  -- tear down whatever a later thread maps at that address, and the CNode's
  -- retype would be refused for a mapping that does not exist.
  cap.mapping.isNone &&
  -- **WS-ZA ZA5.4 part 13**: and its free index is `0`.  The index is the
  -- capability's (seL4's `capFreeIndex`), and every boot untyped is pristine
  -- (`bootSafeUntypedCheck`), so a boot capability to one starts at its
  -- region's base; an index the deployment chose would place the first carve
  -- wherever it said.
  cap.freeIndex == 0

/-- A boot **CNode** is structurally well-formed, and every capability it holds
    passes `bootSafeCapCheck`.  The structural condition is its radix, at most
    the word's 64 bits, and its slot array, one slot per radix value (an
    interrupt node's radix is 0: one slot);
    its guard is the capabilities' that name it (WS-SX SX2), checked against
    the radix by `bootCapabilitiesHaveCNodeGeometry`.  The slot count needs no check, since every CNode holds at most
    `slotCount` capabilities (`CNode.slotCountBounded_holds`).  The
    per-capability condition walks the slot array (`CNode.allSlots`), so
    `decide` evaluates it on a configured CNode. -/
def bootSafeCnodeCheck (cn : CNode) : Bool :=
  match cn with
  -- The spare records are no slot's capability (`SpareCells`: logically one value);
  -- the occupancy links name slots of this CNode alone.
  | ⟨_radixWidth, _cells, _, _links, _, _occ, _, _occHead, _, _spare⟩ =>
    decide (cn.radixWidth ≤ 64) && decide (cn.cells.size = 2 ^ cn.radixWidth) &&
    cn.allSlots (fun _ cap => bootSafeCapCheck cap) &&
    cn.linksClear

@[simp] theorem bootSafeCnodeCheck_def (cn : CNode) :
    bootSafeCnodeCheck cn =
      (decide (cn.radixWidth ≤ 64) && decide (cn.cells.size = 2 ^ cn.radixWidth) &&
       cn.allSlots (fun _ cap => bootSafeCapCheck cap) &&
       cn.linksClear) := by
  unfold bootSafeCnodeCheck
  rfl

/-- **WS-BP BP3.5**: what a passed CNode check says of each capability. -/
theorem bootSafeCnodeCheck_caps {cn : CNode}
    (hFold : cn.allSlots (fun _ cap => bootSafeCapCheck cap) = true)
    {slot : SeLe4n.Slot} {cap : Capability} (hLookup : cn.lookup slot = some cap) :
    (∀ badge, cap.badge = some badge → badge.valid) ∧
    (∀ rid, cap.target ≠ .replyCap rid) ∧
    cap.mapping = none ∧ cap.freeIndex = 0 := by
  have hc := (CNode.allSlots_eq_true_iff cn _).1 hFold slot cap hLookup
  unfold bootSafeCapCheck at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨hBadge, hTarget⟩, hMap⟩, hIdx⟩ := hc
  refine ⟨fun badge hB => ?_, fun rid hT => ?_, Option.isNone_iff_eq_none.mp hMap, hIdx⟩
  · rw [hB] at hBadge
    simpa [SeLe4n.Badge.isValid, SeLe4n.Badge.valid] using hBadge
  · rw [hT] at hTarget
    cases hTarget

/-- A boot **TCB** is detached and inactive: no pending message, ready IPC
    state, all three queue links empty (PR #889 review round 8 for
    `queuePPrev` — `endpointQueueEnqueue` refuses a node whose `queuePPrev` is
    set as already queued, so a boot TCB carrying one could never block on an
    endpoint), no timeout budget, no SchedContext binding, no reply
    references, and `threadState = .Inactive` (it is neither current nor
    queued, so `inferThreadState` classifies it `.Inactive` and the stored
    field must agree, or the checked boot installs a `threadStateConsistent`
    violation), and on no run queue (`runCoreCode = 0`, WS-ZA ZA4.5: a thread's
    run-queue membership lives in its own TCB, so a boot TCB naming a core
    would claim a place on that core's queue the queue does not give it).

    Unconstrained, and why: the scheduling parameters (`priority`, `domain`,
    `timeSlice`, `deadline`, `maxControlledPriority`, `cpuAffinity`) and the
    address-space fields (`cspaceRoot`, `vspaceRoot`, `ipcBuffer`,
    `boundNotification`) are the deployment's to choose;
    `tid` is pinned to the slot by `PlatformConfig.wellFormed`; `pipBoost`,
    `timedOut` and `registerContext` are zero-valued
    by their own defaults and a config that sets them describes a thread mid
    flight, which `threadState = .Inactive` already excludes.  The fault record
    (`pendingFault`) must be empty (WS-ZA ZA6.37): the start makes a configured
    `.Inactive` thread ready (`startInitialThreadOnCore`), so a record carried in
    would reach a running thread, and the boot's `faultRecordParked`
    (`bootFromPlatformCheckedStartedFor_faultRecordParked`) rests on it.  The
    notification-queue links (`ntfnPrev`, `ntfnNext`) must be empty: the
    notification-waiter invariant requires every thread blocked on no
    notification to hold none (as seL4 clears `tcbEPNext`/`tcbEPPrev` on
    dequeue), so a boot TCB carrying one is refused; the run-queue
    fields (`runPrio`, `runPrevCode`, `runNextCode`, `runBucketPrevCode`,
    `runBucketNextCode`) likewise are read only while `runCoreCode` names a
    core, and the enqueue that sets it writes them all.  The reply-waiter
    fields (WS-ZA ZA4.6) must be empty: a boot thread is reply-blocked on no
    server, so the reply-waiter invariant gives it no links, and no thread is
    reply-blocked on it, so its own queue is empty with a count of zero.  The
    blocked-sender fields (`ipcBadge`, `ipcBadged`, `ipcCanGrant`,
    `ipcFaultSend`, WS-ZA ZA4.7) are read only while the thread is blocked
    on a send or call, and the send or fault that blocks it writes them all.
    The taint words must be clean: the boot records no taint, and the table
    agrees with the words (`SystemState.taintStored`). -/
def bootSafeTcbCheck (tcb : TCB) : Bool :=
  match tcb with
  | ⟨_tid, _priority, _domain, _spaceCells, _spaceLinks, _ipcBuffer, _ipcObjectCode, _threadState,
     _timeSlice, _deadline, _queuePrev, _queuePPrev, _queueNext, _pendingMessage,
     _registerContext, _boundNotification, _scBindingScCode, _scBindingOwnerCode, _timeoutBudget,
     _maxControlledPriority, _pipBoost, _timedOut, _cpuAffinity, _replyObject,
     _pendingReceiveReply, _faultKind, _faultFlag, _faultWord0, _faultWord1, _faultLookup,
     _faultIp, _faultSp, _faultLr, _faultSpsr, _faultX0, _faultX1, _faultX2, _faultX3,
     _faultX4, _faultX5, _faultX6, _faultX7, _fpContext, _ntfnPrevCode, _ntfnNextCode,
     _runCoreCode, _runPrio, _runPrevCode, _runNextCode, _runBucketPrevCode, _runBucketNextCode,
     _replyWaiterPrevCode, _replyWaiterNextCode, _replyWaitersHeadCode, _replyWaitersCount, _ipcStateCode,
     _ipcBadge, _ipcBadged, _ipcCanGrant, _ipcFaultSend,
     -- The space slots' spare records are no slot's capability (`SpareCells`).
     _spaceSpare,
     -- The taint words name no object.
     _taintTag0, _taintTag1, _taintTag2, _taintTag3, _taintTag4, _taintTag5, _taintTag6, _taintTag7, _taintCount, _taintSaturated,
     -- The yield link is empty (WS-ZA ZA6.6): a boot state has yielded to nothing.
     _yieldToCode,
     -- The grant-reply bit of a blocked sender names no object.
     _ipcCanGrantReply⟩ =>
    tcb.pendingMessage.isNone && decide (tcb.ipcState = .ready) &&
    tcb.queueNext.isNone && tcb.queuePrev.isNone && tcb.queuePPrev.isNone &&
    tcb.timeoutBudget.isNone &&
    decide (tcb.schedContextBinding = .unbound) &&
    tcb.replyObject.isNone &&
    tcb.pendingReceiveReply.isNone &&
    decide (tcb.threadState = .Inactive) &&
    decide (tcb.runCoreCode = 0) &&
    tcb.ntfnPrev.isNone && tcb.ntfnNext.isNone &&
    tcb.replyWaiterPrev.isNone && tcb.replyWaiterNext.isNone &&
    tcb.replyWaitersHead.isNone && decide (tcb.replyWaitersCount = 0) &&
    tcb.spaceSlotCaps.all (fun p => bootSafeCapCheck p.2) && tcb.spaceLinksClear &&
    decide (tcb.taintWords = {}) &&
    decide (tcb.yieldToCode = 0) &&
    tcb.pendingFault.isNone

@[simp] theorem bootSafeTcbCheck_def (tcb : TCB) :
    bootSafeTcbCheck tcb =
      (tcb.pendingMessage.isNone && decide (tcb.ipcState = .ready) &&
       tcb.queueNext.isNone && tcb.queuePrev.isNone && tcb.queuePPrev.isNone &&
       tcb.timeoutBudget.isNone &&
       decide (tcb.schedContextBinding = .unbound) &&
       tcb.replyObject.isNone &&
       tcb.pendingReceiveReply.isNone &&
       decide (tcb.threadState = .Inactive) &&
       decide (tcb.runCoreCode = 0) &&
       tcb.ntfnPrev.isNone && tcb.ntfnNext.isNone &&
       tcb.replyWaiterPrev.isNone && tcb.replyWaiterNext.isNone &&
       tcb.replyWaitersHead.isNone && decide (tcb.replyWaitersCount = 0) &&
       tcb.spaceSlotCaps.all (fun p => bootSafeCapCheck p.2) && tcb.spaceLinksClear &&
       decide (tcb.taintWords = {}) &&
       decide (tcb.yieldToCode = 0) &&
       tcb.pendingFault.isNone) := rfl

/-- What a boot thread's three space slots hold: every capability carries a valid
    badge, none is a reply capability and none records a mapping, as
    `bootSafeCnodeCheck` asks of a CNode's slots.  The last clause is what the
    mapping-record invariant reads of a thread's slots
    (`SystemState.threadSlotsRecordNoMapping`). -/
def bootSpaceSlotCapsSafe (tcb : TCB) : Prop :=
  (∀ slot cap badge, tcb.spaceSlotCap slot = some cap → cap.badge = some badge → badge.valid) ∧
  (∀ slot cap rid, tcb.spaceSlotCap slot = some cap → cap.target ≠ .replyCap rid) ∧
  (∀ slot cap, tcb.spaceSlotCap slot = some cap → cap.mapping = none)

/-- ...and no slot holds a derivation link, the tree being empty when the
    configured objects are installed (`linkBootCapabilities` links them last). -/
def bootSpaceSlotsSafe (tcb : TCB) : Prop :=
  bootSpaceSlotCapsSafe tcb ∧ tcb.spaceLinksClear = true

/-- The space-slot half of a passed TCB check says `bootSpaceSlotsSafe`. -/
theorem bootSpaceSlotsSafe_of_check {tcb : TCB}
    (hCaps : tcb.spaceSlotCaps.all (fun p => bootSafeCapCheck p.2) = true)
    (hClear : tcb.spaceLinksClear = true) : bootSpaceSlotsSafe tcb := by
  have hc : ∀ {slot cap}, tcb.spaceSlotCap slot = some cap →
      ((∀ badge, cap.badge = some badge → badge.valid) ∧ (∀ rid, cap.target ≠ .replyCap rid) ∧
        cap.mapping = none) := by
    intro slot cap hL
    obtain ⟨_, hm⟩ := TCB.mem_spaceSlotCaps hL
    have h := (List.all_eq_true.mp hCaps) _ hm
    simp only at h
    unfold bootSafeCapCheck at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hBadge, hTarget⟩, hMap⟩, _⟩ := h
    refine ⟨fun badge hB => ?_, fun rid hT => ?_, Option.isNone_iff_eq_none.mp hMap⟩
    · rw [hB] at hBadge
      simpa [SeLe4n.Badge.isValid, SeLe4n.Badge.valid] using hBadge
    · rw [hT] at hTarget
      cases hTarget
  exact ⟨⟨fun _ _ badge hL hB => (hc hL).1 badge hB, fun _ _ rid hL => (hc hL).2.1 rid,
    fun _ _ hL => (hc hL).2.2⟩, hClear⟩

/-- `bootSpaceSlotCapsSafe` reads a thread's space slots alone. -/
theorem bootSpaceSlotCapsSafe_of_cells_eq {t t' : TCB} (hCells : t'.spaceCells = t.spaceCells)
    (h : bootSpaceSlotCapsSafe t) : bootSpaceSlotCapsSafe t' := by
  unfold bootSpaceSlotCapsSafe TCB.spaceSlotCap
  rw [hCells]; exact h

/-- A boot **untyped** region is *pristine*: nothing has been carved from it
    and it descends from nothing.  `children = []`, because a child names an
    object the boot never carved (WS-ZA ZA5.4 part 13: the free index is the
    capability's, and a boot capability's is `0`, `bootSafeCapCheck`);
    `parent = none`,
    because a boot untyped is top-level by definition — `parent` is what
    `untypedAncestorRegionsDisjoint` walks, and a config-supplied ancestor is
    a chain the boot did not build.  Its region and device flag are the
    deployment's description of memory it owns (bounded by
    `untypedPlacementRespected`), what it may *not* record is a reserved idle
    slot (`untypedReferencesReservedIdleSlot`).  The pattern is the pin: a new
    field is classified here rather than inheriting an accept.

    Until the `v0.36.2` audit this arm was `true` — the one boot object whose
    record the check read no field of. -/
def bootSafeUntypedCheck (ut : UntypedObject) : Bool :=
  match ut with
  | ⟨_regionBase, _regionSize, _children, _isDevice, _parent⟩ =>
    ut.children.isEmpty && ut.parent.isNone

@[simp] theorem bootSafeUntypedCheck_def (ut : UntypedObject) :
    bootSafeUntypedCheck ut =
      (ut.children.isEmpty && ut.parent.isNone) := rfl

/-- A boot **SchedContext** has a well-formed CBS budget, no bound thread and
    (WS-OD OD2.1) an empty reply stack.  `scId` is pinned to the slot by
    `PlatformConfig.wellFormed`; `badge`, `sporadic`, `periodStart`
    and `isActive` are the deployment's.

    `scReply` is refused for the same reason `bootSafeReplyCheck` refuses a
    boot Reply's stack links: a head names a Reply that must be *on* this
    context's stack (`Reply.next = some (.head scId)`), and every admissible boot
    Reply is inert — so a config-supplied head could only dangle, installing a
    `donationChainWellFormed` violation before the first instruction runs. -/
def bootSafeSchedContextCheck (sc : SchedContext) : Bool :=
  match sc with
  | ⟨_scId, _budget, _period, _badge, _sporadic, _refillMax, _budgetRemaining, _periodStart,
     _refillHeadPresent, _refillHeadAmount, _refillHeadEligibleAt, _refillTailCount,
     _refillSlot1Amount, _refillSlot1EligibleAt, _refillSlot2Amount, _refillSlot2EligibleAt,
     _refillSlot3Amount, _refillSlot3EligibleAt, _refillSlot4Amount, _refillSlot4EligibleAt,
     _refillSlot5Amount, _refillSlot5EligibleAt, _refillSlot6Amount, _refillSlot6EligibleAt,
     _refillSlot7Amount, _refillSlot7EligibleAt,
     _boundThread, _scReply, _isActive,
     _releaseNextCode, _releaseCoreCode, _releaseAt, _consumed, _yieldFromCode,
     _notificationCode, _headLinkCell, _hHeadLinkCell⟩ =>
    sc.period.isPositive &&
    decide (sc.budget.val ≤ sc.period.val) &&
    decide (sc.budgetRemaining.val ≤ sc.budget.val) &&
    decide (sc.replenishments.length ≤ maxReplenishments) &&
    sc.replenishments.all (fun r => decide (r.amount.val > 0)) &&
    sc.replenishments.all (fun r => decide (r.amount.val ≤ sc.budget.val)) &&
    sc.boundThread.isNone &&
    sc.scReply.isNone &&
    -- **WS-ZA ZA6.3**: and on no release queue.  Boot installs every core's
    -- release queue empty, so a config-supplied core could only name a queue
    -- place that does not exist.
    sc.releaseCoreCode == 0 &&
    -- **WS-ZA ZA6.4**: and its refills conserved: the head and the pending
    -- refills hold the budget exactly once, within the context's refill limit
    -- (`refillsConserved`), the invariant the sliding-window bound rests on.
    decide (sc.refillTotal = sc.budget.val) &&
    decide (sc.refillSize ≤ sc.refillLimit) &&
    -- **WS-ZA ZA6.5**: and no consumed time.  A boot state has charged no
    -- context (seL4-MCS's boot contexts start with `scConsumed` 0), so a
    -- config-supplied count could only report time no thread ran.
    sc.consumed == 0 &&
    -- **WS-ZA ZA6.6**: and no yielder.  A boot state has run no yieldTo, so a
    -- config-supplied yielder could only name a link no thread holds.
    sc.yieldFromCode == 0 &&
    -- And bound to no notification.  A boot state has run no
    -- `SchedContext_Bind`, so a config-supplied link could only name a binding
    -- the notification does not hold.
    sc.notificationCode == 0

@[simp] theorem bootSafeSchedContextCheck_def (sc : SchedContext) :
    bootSafeSchedContextCheck sc =
      (sc.period.isPositive &&
       decide (sc.budget.val ≤ sc.period.val) &&
       decide (sc.budgetRemaining.val ≤ sc.budget.val) &&
       decide (sc.replenishments.length ≤ maxReplenishments) &&
       sc.replenishments.all (fun r => decide (r.amount.val > 0)) &&
       sc.replenishments.all (fun r => decide (r.amount.val ≤ sc.budget.val)) &&
       sc.boundThread.isNone &&
       sc.scReply.isNone &&
       sc.releaseCoreCode == 0 &&
       decide (sc.refillTotal = sc.budget.val) &&
       decide (sc.refillSize ≤ sc.refillLimit) &&
       sc.consumed == 0 &&
       sc.yieldFromCode == 0 &&
       sc.notificationCode == 0) := rfl

/-- WS-SM SM6.D: a boot **Reply** is inert — no blocked caller, no donated SC,
    no `prev` link.  `replyId` is pinned to the slot by
    `PlatformConfig.wellFormed`. -/
def bootSafeReplyCheck (r : Reply) : Bool :=
  match r with
  | ⟨_replyId, _caller, _prev, _next, _stasher, _capTarget, _hCapTarget,
     -- The id and frame-link cells name the reply's own id (`Reply.idCell_eq`).
     _idCell, _frameLinkCell, _hIdCell, _hFrameLinkCell⟩ => r.isFree

@[simp] theorem bootSafeReplyCheck_def (r : Reply) :
    bootSafeReplyCheck r = (r.caller.isNone && r.prev.isNone && r.next.isNone) := rfl

/-- AJ3-C (M-16): Bool-valued runtime check for boot-safe objects.
    Validates structural boot safety constraints that can be checked at
    runtime. Used by `bootFromPlatformChecked` to reject invalid objects.

    **Coverage**: every `bootSafeObject` conjunct (`bootSafeObjectCheck_sound`).
    Until WS-BP BP3.5 the CNode arm skipped the two clauses about what a slot
    holds — a valid badge and no reply capability — on the stated ground that
    boot CNodes are empty and the clauses were "checked at the Prop level" by
    the boot bridge.  Neither held: a deployment's CNodes hold its threads'
    capabilities, and the bridge assumed the clauses rather than checking
    them.  `bootSafeCapCheck` decides both.

    **WS-RC R3 (DEEP-BOOT-01)**: VSpaceRoots are now admitted iff they
    pass `Platform.RPi5.VSpaceBoot.bootSafeVSpaceRootCheck` (asid bounded,
    every mapping W^X compliant, at least one mapping present, every
    physical address fits within the Cortex-A76's 40-bit PA space, and — per
    the third-audit hardening — every virtual address is canonical
    (< 2^48)).  Previously the boot path rejected ALL VSpaceRoots,
    rendering the proven-W^X-compliant `rpi5BootVSpaceRoot` data
    structure inert at runtime.

    **WS-BP BP3.2**: a VSpace root in `initialObjects` is a *thread's* address
    space, not the binding's, so it is checked by
    `bootSafeUserVSpaceRootCheck` — a user ASID and no mappings — while the
    binding's root keeps `bootSafeVSpaceRootCheck` (`bootVSpaceRootSafe`).  The
    arm used to name the kernel root's check, and was dead: the retired
    `noVSpaceRootsInInitialObjects` gate refused every configured VSpace root
    before the arm could admit one. -/
def bootSafeObjectCheck (obj : KernelObject) : Bool :=
  match obj with
  | .endpoint ep => bootSafeEndpointCheck ep
  | .notification notif => bootSafeNotificationCheck notif
  | .cnode cn => bootSafeCnodeCheck cn
  | .tcb tcb => bootSafeTcbCheck tcb
  | .vspaceRoot vsr =>
    SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeUserVSpaceRootCheck vsr
  | .untyped ut => bootSafeUntypedCheck ut
  | .schedContext sc => bootSafeSchedContextCheck sc
  | .reply r => bootSafeReplyCheck r
  -- **WS-BP BP7.1: a configured frame is refused.**  A frame is authority over
  -- the page at its `base`, so admitting one would hand whoever holds its
  -- capability memory no boot check has placed — the same hazard
  -- `untypedPlacementRespected` closes for untypeds, which is why frames are
  -- carved from those untypeds rather than configured beside them.  A
  -- deployment that needs frames at boot (a root task's image) widens this
  -- with a placement check of its own, never by admitting them unchecked.
  | .frame _ => false
  -- **WS-BP BP7.1 (`v0.36.12`)**: and a configured page table, for the same
  -- reason — a table page is memory, carved from an untyped.
  | .pageTable _ => false
  -- **WS-SX SX53.2 part 8: a configured ASID pool object is admitted.**  It
  -- holds a binding array, no memory a capability reaches, as seL4's boot
  -- makes the initial thread's pool (`create_it_asid_pool`); what it binds is
  -- checked by `bootAsidsPooled`, which admits only the configured address
  -- spaces of its slot.
  | .asidPool _ => true

/-- **WS-SX SX53.3 part 3.4: the object check on a root built with fresh top
    entries**, its entries read through `TableEntries.fresh_allInvalid`
    (`bootSafeUserVSpaceRootCheck_of_freshTop`): what a deployment rewrites its
    configured roots with before it decides the check, since the kernel cannot
    evaluate an entry array. -/
theorem bootSafeObjectCheck_vspaceRoot_of_freshTop {r : VSpaceRoot}
    (h : r.topEntries = TableEntries.fresh ()) :
    bootSafeObjectCheck (.vspaceRoot r) =
      (decide (0 < r.asid.val) && decide (r.asid.val ≤ asidPoolCount * asidPoolSize) &&
        decide (r.mappings.size = 0) && r.tables.isEmpty &&
        decide (4 ≤ r.mappings.capacity) && r.mappingEpochs.vacant) :=
  SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeUserVSpaceRootCheck_of_freshTop h

/-- **WS-SX SX53.3 part 3.4: the idle-slot check on a root built with fresh top
    entries** reads its table slots alone (`vspaceRootReferencesReservedIdleSlot_of_allInvalid`). -/
theorem bootObjectReferencesReservedIdleSlot_vspaceRoot_of_freshTop {r : VSpaceRoot}
    (h : r.topEntries = TableEntries.fresh ()) :
    bootObjectReferencesReservedIdleSlot (.vspaceRoot r) =
      r.tables.any (fun s => SeLe4n.Kernel.isIdleObjId s.table) :=
  vspaceRootReferencesReservedIdleSlot_of_allInvalid (by rw [h]; exact TableEntries.fresh_allInvalid ())

set_option maxHeartbeats 400000 in
/-- AJ3-C (M-16), completed at **WS-BP BP3.5**: `bootSafeObjectCheck = true`
    implies every conjunct of `bootSafeObject` — the conclusion below is that
    predicate's body, stated here because the predicate is defined further down.

    It was `bootSafeObjectCheck_sound_structural` until BP3.5, and partial: the
    CNode arm concluded the three structural clauses and not the two about what
    the slots hold, with a docstring saying badge validity was "discharged by
    the boot invariant bridge".  It was not — that bridge *assumed* it — so the
    production boot installed CNodes no theorem had checked.  `bootSafeCapCheck`
    decides both clauses, and this theorem is now whole. -/
private theorem bootSafeObjectCheck_sound_core (obj : KernelObject)
    (h : bootSafeObjectCheck obj = true) :
    -- Endpoints: empty queues
    (∀ ep, obj = .endpoint ep →
      ep.sendQ.head = none ∧ ep.sendQ.tail = none ∧
      ep.receiveQ.head = none ∧ ep.receiveQ.tail = none ∧
      ep.serviceRegistered = false) ∧
    -- Notifications: idle + empty
    (∀ notif, obj = .notification notif →
      notif.state = .idle ∧ notif.waitHead = none ∧ notif.waitTail = none ∧
      notif.pendingBadge = none ∧ notif.schedContextCode = 0) ∧
    -- CNodes: structural, and (WS-BP BP3.5) every held capability's badge is
    -- valid and none is a reply capability
    (∀ cn, obj = .cnode cn →
      cn.radixWidth ≤ 64 ∧ cn.cells.size = 2 ^ cn.radixWidth ∧
      (∀ slot cap badge, cn.lookup slot = some cap →
        cap.badge = some badge → badge.valid) ∧
      (∀ slot cap rid, cn.lookup slot = some cap →
        cap.target ≠ .replyCap rid) ∧
      cn.linksClear = true) ∧
    -- TCBs: clean boot state
    -- PR #822: a boot TCB carries no reply object.
    (∀ tcb, obj = .tcb tcb →
      tcb.pendingMessage = none ∧ tcb.ipcState = .ready ∧
      tcb.queueNext = none ∧ tcb.queuePrev = none ∧ tcb.queuePPrev = none ∧
      tcb.timeoutBudget = none ∧
      tcb.schedContextBinding = .unbound ∧
      tcb.replyObject = none ∧
      tcb.pendingReceiveReply = none ∧
      tcb.threadState = .Inactive ∧ tcb.runCoreCode = 0 ∧
      tcb.ntfnPrev = none ∧ tcb.ntfnNext = none ∧
      tcb.replyWaiterPrev = none ∧ tcb.replyWaiterNext = none ∧
      tcb.replyWaitersHead = none ∧ tcb.replyWaitersCount = 0 ∧
      bootSpaceSlotsSafe tcb ∧ tcb.yieldToCode = 0 ∧ tcb.pendingFault = none) ∧
    -- WS-BP BP3.2: a configured VSpaceRoot is a thread's — admitted iff
    -- bootSafeUserVSpaceRoot (a user ASID, no mappings)
    (∀ vs, obj = .vspaceRoot vs →
      SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeUserVSpaceRoot vs) ∧
    -- SchedContexts: well-formed, unbound, and (WS-OD OD2.1) with an empty
    -- reply stack
    (∀ sc, obj = .schedContext sc →
      schedContextWellFormed sc ∧ sc.boundThread = none ∧ sc.scReply = none ∧
      sc.releaseCoreCode = 0 ∧ sc.consumed = 0 ∧
      sc.yieldFromCode = 0 ∧ sc.notificationCode = 0) ∧
    -- WS-SM SM6.D / PR #822: a boot Reply is inert — no blocked caller and no
    -- reply-stack link in either direction.
    (∀ r, obj = .reply r →
      r.caller = none ∧ r.prev = none ∧ r.next = none) ∧
    -- The `v0.36.2` audit: a boot untyped is pristine — nothing carved, no
    -- ancestry.
    (∀ ut, obj = .untyped ut →
      ut.children = [] ∧ ut.parent = none) := by
  -- Discharge each constructor case. Non-matching constructors produce absurd
  -- injection hypotheses, discharged by `intro _ h; cases h`.
  cases obj with
  | endpoint ep =>
    simp only [bootSafeObjectCheck, bootSafeEndpointCheck_def, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨fun _ he => by injection he; subst_vars; exact ⟨Option.eq_none_of_isNone h1, Option.eq_none_of_isNone h2, Option.eq_none_of_isNone h3, Option.eq_none_of_isNone h4, by simpa using h5⟩,
           fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he⟩
  | notification notif =>
    simp only [bootSafeObjectCheck, bootSafeNotificationCheck_def, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h2t⟩, h3⟩, -⟩, hSc0⟩ := h
    exact ⟨fun _ he => by injection he, fun _ he => by injection he; subst_vars; exact ⟨h1, Option.eq_none_of_isNone h2, Option.eq_none_of_isNone h2t, Option.eq_none_of_isNone h3, by simpa using hSc0⟩,
           fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he, fun _ he => by injection he⟩
  | cnode cn =>
    simp only [bootSafeObjectCheck, bootSafeCnodeCheck_def, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨hDepth, hWf⟩, hCaps⟩, hClear⟩ := h
    exact ⟨fun _ he => by injection he, fun _ he => by injection he,
           fun c hc => by
             injection hc; subst_vars
             exact ⟨hDepth, hWf,
               fun _ _ badge hL hB => (bootSafeCnodeCheck_caps hCaps hL).1 badge hB,
               fun _ _ rid hL => (bootSafeCnodeCheck_caps hCaps hL).2.1 rid, hClear⟩,
           fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he⟩
  | tcb tcb =>
    simp only [bootSafeObjectCheck, bootSafeTcbCheck_def, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h4b⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, hRun⟩, hNP⟩, hNN⟩,
      hWP⟩, hWN⟩, hWH⟩, hWC⟩, hSC⟩, hSL⟩, -⟩, hYield⟩, hFault⟩ := h
    exact ⟨fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he,
           fun _ he => by injection he; subst_vars; exact ⟨Option.eq_none_of_isNone h1, h2, Option.eq_none_of_isNone h3, Option.eq_none_of_isNone h4, Option.eq_none_of_isNone h4b, Option.eq_none_of_isNone h5, h6, Option.eq_none_of_isNone h7, Option.eq_none_of_isNone h8, h9, hRun, Option.eq_none_of_isNone hNP, Option.eq_none_of_isNone hNN, Option.eq_none_of_isNone hWP, Option.eq_none_of_isNone hWN, Option.eq_none_of_isNone hWH, hWC, bootSpaceSlotsSafe_of_check hSC hSL, hYield, Option.eq_none_of_isNone hFault⟩,
           fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he, fun _ he => by injection he⟩
  | vspaceRoot vsr =>
    -- WS-BP BP3.2: bootSafeObjectCheck for VSpaceRoot reduces to
    -- `bootSafeUserVSpaceRootCheck vsr = true`, iff `bootSafeUserVSpaceRoot vsr`.
    simp only [bootSafeObjectCheck] at h
    have hBoot := (SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeUserVSpaceRootCheck_iff vsr).mp h
    exact ⟨fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he, fun _ he => by injection he,
           fun v hv => by injection hv; subst_vars; exact hBoot,
           fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he⟩
  | untyped ut =>
    -- The `v0.36.2` audit: the check's `.untyped` arm reads the carve state;
    -- thread its two conjuncts to the `.untyped` conclusion clause.
    simp only [bootSafeObjectCheck, bootSafeUntypedCheck_def, Bool.and_eq_true] at h
    obtain ⟨hChildren, hParent⟩ := h
    exact ⟨fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he,
           fun _ he => by injection he; subst_vars; exact ⟨List.isEmpty_iff.mp hChildren, Option.eq_none_of_isNone hParent⟩⟩
  | reply r =>
    -- WS-SM SM6.D / PR #822: the check's `.reply` arm verifies the three
    -- inert-Reply fields; thread them to the `.reply` conclusion clause.
    simp only [bootSafeObjectCheck, bootSafeReplyCheck_def, Bool.and_eq_true] at h
    obtain ⟨⟨hCaller, hDonated⟩, hPrev⟩ := h
    exact ⟨fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he, fun _ he => by injection he,
           fun _ he => by injection he; subst_vars; exact ⟨Option.eq_none_of_isNone hCaller, Option.eq_none_of_isNone hDonated, Option.eq_none_of_isNone hPrev⟩,
           fun _ he => by injection he⟩
  | schedContext sc =>
    simp only [bootSafeObjectCheck, bootSafeSchedContextCheck_def, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hPeriod, hBudgetPeriod⟩, hRemaining⟩, hRepLen⟩, hRepPos⟩, hRepBound⟩,
      hUnbound⟩, hNoReplyStack⟩, hNoRelease⟩, hTot⟩, hFit⟩, hNoConsumed⟩, hNoYield⟩, hNoNtfn⟩ := h
    refine ⟨fun _ he => by injection he, fun _ he => by injection he,
            fun _ he => by injection he, fun _ he => by injection he,
            fun _ he => by injection he, fun s hs => ?_,
            fun _ he => by injection he, fun _ he => by injection he⟩
    injection hs; subst_vars
    refine ⟨?_, Option.eq_none_of_isNone hUnbound, Option.eq_none_of_isNone hNoReplyStack,
            by simpa using hNoRelease,
            by simpa using hNoConsumed, by simpa using hNoYield, by simpa using hNoNtfn⟩
    unfold schedContextWellFormed
    refine ⟨⟨hPeriod, hBudgetPeriod, hRemaining, hRepLen⟩, ⟨hRemaining, hBudgetPeriod⟩,
            ⟨hRepLen, ?_⟩, ?_, hTot, hFit⟩
    · intro r hr; exact decide_eq_true_eq.mp (List.all_eq_true.mp hRepPos r hr)
    · intro r hr; exact decide_eq_true_eq.mp (List.all_eq_true.mp hRepBound r hr)
  | frame _ | pageTable _ =>
    -- WS-BP BP7.1: the check refuses every configured frame.
    simp [bootSafeObjectCheck] at h
  | asidPool _ =>
    -- WS-SX SX53.2 part 8: a pool object is no kind the clauses constrain.
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ he <;> cases he

/-- **WS-BP BP7.1**: `bootSafeObjectCheck` refuses every frame — the executable
half of `bootSafeObject`'s last conjunct. -/
theorem bootSafeObjectCheck_not_frame (obj : KernelObject)
    (h : bootSafeObjectCheck obj = true) : ∀ f, obj ≠ .frame f := by
  intro f hf; subst hf; simp [bootSafeObjectCheck] at h

/-- **WS-BP BP7.1 (`v0.36.12`)**: and every page table. -/
theorem bootSafeObjectCheck_not_pageTable (obj : KernelObject)
    (h : bootSafeObjectCheck obj = true) : ∀ p, obj ≠ .pageTable p := by
  intro p hp; subst hp; simp [bootSafeObjectCheck] at h

/-- AJ3-C (M-16), completed at **WS-BP BP3.5**, and at **WS-BP BP7.1** for the
    frame refusal: `bootSafeObjectCheck = true` implies every conjunct of
    `bootSafeObject` — the conclusion is that predicate's body, stated here
    because the predicate is defined further down. -/
theorem bootSafeObjectCheck_sound (obj : KernelObject)
    (h : bootSafeObjectCheck obj = true) :
    (∀ ep, obj = .endpoint ep →
      ep.sendQ.head = none ∧ ep.sendQ.tail = none ∧
      ep.receiveQ.head = none ∧ ep.receiveQ.tail = none ∧
      ep.serviceRegistered = false) ∧
    (∀ notif, obj = .notification notif →
      notif.state = .idle ∧ notif.waitHead = none ∧ notif.waitTail = none ∧
      notif.pendingBadge = none ∧ notif.schedContextCode = 0) ∧
    (∀ cn, obj = .cnode cn →
      cn.radixWidth ≤ 64 ∧ cn.cells.size = 2 ^ cn.radixWidth ∧
      (∀ slot cap badge, cn.lookup slot = some cap →
        cap.badge = some badge → badge.valid) ∧
      (∀ slot cap rid, cn.lookup slot = some cap →
        cap.target ≠ .replyCap rid) ∧
      cn.linksClear = true) ∧
    (∀ tcb, obj = .tcb tcb →
      tcb.pendingMessage = none ∧ tcb.ipcState = .ready ∧
      tcb.queueNext = none ∧ tcb.queuePrev = none ∧ tcb.queuePPrev = none ∧
      tcb.timeoutBudget = none ∧
      tcb.schedContextBinding = .unbound ∧
      tcb.replyObject = none ∧
      tcb.pendingReceiveReply = none ∧
      tcb.threadState = .Inactive ∧ tcb.runCoreCode = 0 ∧
      tcb.ntfnPrev = none ∧ tcb.ntfnNext = none ∧
      tcb.replyWaiterPrev = none ∧ tcb.replyWaiterNext = none ∧
      tcb.replyWaitersHead = none ∧ tcb.replyWaitersCount = 0 ∧
      bootSpaceSlotsSafe tcb ∧ tcb.yieldToCode = 0 ∧ tcb.pendingFault = none) ∧
    (∀ vs, obj = .vspaceRoot vs →
      SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeUserVSpaceRoot vs) ∧
    (∀ sc, obj = .schedContext sc →
      schedContextWellFormed sc ∧ sc.boundThread = none ∧ sc.scReply = none ∧
      sc.releaseCoreCode = 0 ∧ sc.consumed = 0 ∧
      sc.yieldFromCode = 0 ∧ sc.notificationCode = 0) ∧
    (∀ r, obj = .reply r →
      r.caller = none ∧ r.prev = none ∧ r.next = none) ∧
    (∀ ut, obj = .untyped ut →
      ut.children = [] ∧ ut.parent = none) ∧
    (∀ f, obj ≠ .frame f) ∧ (∀ p, obj ≠ .pageTable p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := bootSafeObjectCheck_sound_core obj h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, bootSafeObjectCheck_not_frame obj h,
    bootSafeObjectCheck_not_pageTable obj h⟩

-- ============================================================================
-- WS-RC R3 (DEEP-BOOT-01) — Boot-safety admission witness theorems
-- ============================================================================

/-- **WS-BP BP3.2**: the object sweep **refuses** the kernel's own boot root
    as a configured object — its ASID is the kernel's, and it maps the kernel.

    This replaces `bootSafeObjectCheck_admits_rpi5BootVSpaceRoot` (WS-RC R3),
    which stated the opposite and was true only while the sweep's `.vspaceRoot`
    arm was dead code behind a gate refusing every configured VSpace root.  With
    that gate retired the arm is live and asks the *thread's* question
    (`bootSafeUserVSpaceRootCheck`); the binding's root is checked where it is
    installed (`bootVSpaceRootSafe`).  The refusal is the point: a
    configuration cannot hand a thread the kernel's translation map. -/
theorem bootSafeObjectCheck_refuses_rpi5BootVSpaceRoot :
    bootSafeObjectCheck
        (KernelObject.vspaceRoot SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot) =
      false := by
  unfold bootSafeObjectCheck
  exact SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot_not_bootSafeUser


-- ============================================================================
-- AK9-C (P-M01): IRQ Handler Existence Validation
-- ============================================================================

-- ============================================================================
-- WS-RC R3 (DEEP-BOOT-01) — bootVSpaceRoot config-level gates
-- ============================================================================

/-- **WS-RC R3 (DEEP-BOOT-01)**: Boot-VSpaceRoot ObjId distinctness gate.
    Returns `true` iff the boot VSpaceRoot entry (if any) carries an
    ObjId that does not collide with any entry in `initialObjects`.

    The collision check is necessary because `installBootVSpaceRoot`
    runs AFTER the `foldObjects` step.  Without this gate, a colliding
    ObjId would silently overwrite the prior `initialObjects` entry
    (last-wins on `ObjectStore.insert`), losing kernel state.  Returns
    `true` vacuously when `bootVSpaceRoot = none`. -/
def bootVSpaceRootObjIdDistinct (config : PlatformConfig) : Bool :=
  match config.bootVSpaceRoot with
  | none => true
  | some entry =>
      ! config.initialObjects.any (fun e => e.id == entry.id)

/-- The boot-safety gate's diagnostic: each conjunct of
    `bootSafeVSpaceRootCheck`, named.  WS-SX SX53.2 part 3: an installed
    table is refused too (`VSpaceRootNoTables`). -/
def bootVSpaceRootUnsafeBootError : String :=
  "boot: bootVSpaceRoot fails boot-safety check (W^X / asid / paddr / non-empty mappings / " ++
    "table room and vacant epochs / an installed table) (WS-RC R3 / DEEP-BOOT-01, WS-SX SX53.2)"

/-- **WS-RC R3 (DEEP-BOOT-01)**: Boot-VSpaceRoot boot-safety gate.
    Returns `true` iff the boot VSpaceRoot entry (if any) passes the
    runtime-decidable `bootSafeVSpaceRootCheck`.  Returns `true`
    vacuously when `bootVSpaceRoot = none`. -/
def bootVSpaceRootSafe (config : PlatformConfig) : Bool :=
  match config.bootVSpaceRoot with
  | none => true
  | some entry =>
      SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRootCheck entry.root

/-- **WS-RC R3**: Empty/no-boot-VSpace config trivially passes ObjId
    distinctness. -/
theorem bootVSpaceRootObjIdDistinct_none
    (config : PlatformConfig) (h : config.bootVSpaceRoot = none) :
    bootVSpaceRootObjIdDistinct config = true := by
  unfold bootVSpaceRootObjIdDistinct; rw [h]

/-- **WS-RC R3**: Empty/no-boot-VSpace config trivially passes boot-safety. -/
theorem bootVSpaceRootSafe_none
    (config : PlatformConfig) (h : config.bootVSpaceRoot = none) :
    bootVSpaceRootSafe config = true := by
  unfold bootVSpaceRootSafe; rw [h]

/-- **WS-BP BP3.2**: the ASID of every VSpace root the checked boot installs —
    each configured root's (`initialObjects`, in order) and then the binding's
    (`bootVSpaceRoot`). -/
def bootVSpaceAsids (config : PlatformConfig) : List SeLe4n.ASID :=
  config.initialObjects.filterMap bootEntryAsid? ++
  (match config.bootVSpaceRoot with
   | none => []
   | some entry => [entry.root.asid])

/-- **WS-BP BP3.2**: no two VSpace roots the boot installs share an ASID.

    Every boot install of a VSpace root registers its ASID
    (`createBootObject`), and a registration is an `RHTable.insert`: on a
    repeated key it re-points the ASID at the later root, so the earlier root
    would sit in the object store unreachable by `resolveAsidRoot` and a TLB
    tagged with its ASID would be read as the other's.  The runtime refuses a
    second root on a live ASID (the ASID manager allocates), and this is the
    boot's refusal of the same thing.

    **What it replaced.**  `noVSpaceRootsInInitialObjects` (WS-RC R3) refused
    *every* configured VSpace root, because `Builder.createObject` did not
    register an ASID and a root installed without one violates
    `asidBindingsConsistent`.  That was a refusal standing in for a missing write:
    with the write made (`bootEntryAsidTable`), the one remaining way a
    configured root can break the table is a collision, which is what this
    refuses.  A tombstone for the retired gate: the thread's own root is checked
    by `bootSafeUserVSpaceRootCheck` in the object sweep, the binding's by
    `bootVSpaceRootSafe`. -/
def bootVSpaceAsidsDistinct (config : PlatformConfig) : Bool :=
  decide (bootVSpaceAsids config).Nodup

/-- **WS-BP BP3.2**: a configuration installing no VSpace root but the
    binding's passes the ASID gate. -/
theorem bootVSpaceAsidsDistinct_of_no_configured_roots (config : PlatformConfig)
    (h : ∀ e ∈ config.initialObjects, ∀ vs, e.obj ≠ KernelObject.vspaceRoot vs) :
    bootVSpaceAsidsDistinct config = true := by
  have hNil : config.initialObjects.filterMap bootEntryAsid? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro e hMem
    unfold bootEntryAsid?
    cases hObj : e.obj with
    | vspaceRoot vs => exact absurd hObj (h e hMem vs)
    | _ => rfl
  unfold bootVSpaceAsidsDistinct bootVSpaceAsids
  rw [hNil]
  cases config.bootVSpaceRoot <;> simp

/-- **WS-BP BP3.2**: an empty configuration passes the ASID gate. -/
theorem bootVSpaceAsidsDistinct_empty (config : PlatformConfig)
    (h : config.initialObjects = []) :
    bootVSpaceAsidsDistinct config = true :=
  bootVSpaceAsidsDistinct_of_no_configured_roots config (by simp [h])

/-- **WS-RC R3 — security/correctness audit fix**: gate forbidding the
    boot VSpaceRoot ObjId from being the reserved `ObjId.sentinel`
    value (`⟨0⟩` per Prelude.lean H-06/WS-E3 — meaning "unallocated").

    Defense-in-depth: the canonical `rpi5BootVSpaceRootEntry` and
    `simBootVSpaceRootEntry` use ObjId 1 (non-sentinel), but a
    third-party `BootVSpaceRootEntry` constructed via the public API
    could use the sentinel.  This gate catches such misuse at the
    boot pipeline. -/
def bootVSpaceRootObjIdNonSentinel (config : PlatformConfig) : Bool :=
  match config.bootVSpaceRoot with
  | none => true
  | some entry => ! entry.id.isReserved

/-- **WS-RC R3**: Empty/no-boot-VSpace config trivially passes the
    non-sentinel check. -/
theorem bootVSpaceRootObjIdNonSentinel_none
    (config : PlatformConfig) (h : config.bootVSpaceRoot = none) :
    bootVSpaceRootObjIdNonSentinel config = true := by
  unfold bootVSpaceRootObjIdNonSentinel; rw [h]

/-- U6-E/F: Checked boot — rejects configs with duplicate object IDs, a
    configured interrupt-handler capability, or unsafe initial objects.

    V5-C (M-DEF-3): **Recommended boot entry point.** This is the enforcement
    variant of `bootFromPlatform`. It validates `PlatformConfig.wellFormed`
    (uniqueness) AND `bootSafeObjectCheck` (object-level semantic safety) before
    proceeding. Returns an error if validation fails.

    AJ3-C (M-16): Added `bootSafeObjectCheck` validation. A config with unique
    IDs but invalid object states (e.g., endpoint with non-empty queues, TCB with
    `ipcState != .ready`) is now rejected.

    WS-ZA ZA6.32: the boot binds no interrupt line.  Every line starts
    inactive with an empty IRQ-node slot, as in seL4, and the only way to
    activate one is `seL4_IRQControl_Get` on the root task's IRQControl
    capability; so a configured interrupt-handler capability is refused
    (`bootIssuesNoInterruptHandler`, a `wellFormed` conjunct) and the
    handler/notification reciprocity check AK9-C added has nothing left to
    decide.

    WS-ZA ZA5.4: the unchecked boot is retired; `bootFromPlatform` is this
    function's object-fold stage, not a boot of its own.  All boot paths use
    this function. -/
def bootFromPlatformChecked (config : PlatformConfig) :
    Except String IntermediateState :=
  if config.wellFormed then
    if config.initialObjects.all (fun entry => bootSafeObjectCheck entry.obj) then
      -- WS-BP BP3.2: every VSpace root the boot installs registers its
      -- ASID (`createBootObject`), so the one way a configured root can
      -- break the ASID table is a collision — refused here.  This gate
      -- replaced WS-RC R3's refusal of every configured VSpace root.
      if bootVSpaceAsidsDistinct config then
        -- AK9-F (P-M05): Validate MachineConfig well-formedness + PA width
        -- bound (ARMv8 LPA max = 52). Prevents the production boot path
        -- from silently accepting a malformed MachineConfig that would leave
        -- the runtime in an inconsistent state (region overlap, non-power-of-
        -- two page size, PA width > 52).
        if config.machineConfig.wellFormed then
          if config.machineConfig.physicalAddressWidth ≤ 52 then
            -- WS-RC R3 (DEEP-BOOT-01): Validate boot-VSpaceRoot
            -- entry (if present): the ObjId must not collide with
            -- any `initialObjects` entry, must not be the
            -- reserved sentinel value, and the root must satisfy
            -- the runtime-decidable boot-safety predicate.
            if bootVSpaceRootObjIdDistinct config then
              if bootVSpaceRootObjIdNonSentinel config then
                if bootVSpaceRootSafe config then
                  -- AK9-G (P-M06): Enable interrupts at the end of the
                  -- checked boot path, mirroring the Rust HAL Phase-3
                  -- IRQ re-enable after GIC + timer initialization.
                  -- The runtime begins with `interruptsEnabled = true`,
                  -- matching post-HAL hardware state.  The raw
                  -- `bootFromPlatform` pre-interrupts image is still
                  -- accessible (callers can inspect it by composing
                  -- `bootFromPlatform` directly) for negative-state or
                  -- boot-invariant-bridge contexts.
                  --
                  -- WS-RC R3 (DEEP-BOOT-01): When `bootVSpaceRoot`
                  -- carries an entry, install it via
                  -- `installBootVSpaceRoot` AFTER the standard fold
                  -- but BEFORE the interrupts step.  The install
                  -- binds a user ASID in its pool so subsequent
                  -- VSpace operations (`resolveAsidRoot`, etc.) can
                  -- find the boot root via the standard lookup path.
                  let basePost := bootFromPlatform config
                  let withBootVSpace : IntermediateState :=
                    match config.bootVSpaceRoot with
                    | none => basePost
                    | some entry =>
                        installBootVSpaceRoot basePost entry.id entry.root entry.hMappings
                  .ok (bootEnableInterruptsOp withBootVSpace)
                else
                  .error bootVSpaceRootUnsafeBootError
              else
                .error "boot: bootVSpaceRoot uses reserved ObjId.sentinel (WS-RC R3 / DEEP-BOOT-01 audit fix; H-06/WS-E3 sentinel is reserved as 'unallocated')"
            else
              .error "boot: bootVSpaceRoot ObjId collides with an initialObjects entry (WS-RC R3 / DEEP-BOOT-01)"
          else
            .error s!"boot: MachineConfig.physicalAddressWidth {config.machineConfig.physicalAddressWidth} > 52 (ARMv8 LPA max) (AK9-F / P-M05)"
        else
          .error "boot: MachineConfig fails well-formedness (AK9-F / P-M05)"
      else
        .error "boot: two VSpace roots the boot installs share an ASID (WS-BP BP3.2)"
    else
      .error "boot: object fails bootSafe check (invalid state for boot)"
  else
    -- PR #889 review round 19 (maintainer follow-up): one branch, reading the
    -- conjunct list that `wellFormed` is pinned against.  The five-deep `else
    -- if` chain this replaces was the second enumeration that kept drifting.
    .error (wellFormedDiagnostic config)

/-- U6-E/F/AJ3-C/AK9-C/AK9-F/AK9-G + WS-RC R3: Checked boot agrees with
    `bootFromPlatformWithInterrupts` on well-formed, boot-safe,
    MachineConfig-valid, PA-width-valid configs that
    do NOT install a boot VSpaceRoot.

    Precondition chain: `config.wellFormed` (AJ3-C)
    ∧ all objects are boot-safe (AJ3-C)
    ∧ `config.machineConfig.wellFormed` (AK9-F / P-M05)
    ∧ `config.machineConfig.physicalAddressWidth ≤ 52` (AK9-F / P-M05)
    ∧ `config.bootVSpaceRoot = none` (WS-RC R3 / DEEP-BOOT-01).

    The trailing precondition restricts the equality to the
    no-boot-VSpace case.  Configs that install a boot VSpaceRoot
    (RPi5 production binding) are covered by the sibling
    `bootFromPlatformChecked_admits_bootVSpace` theorem.  This split
    follows the implementation plan §7.4 R3.6: "If the unchecked
    function does not admit the root, the equality theorem becomes a
    conditional implication."

    Conclusion emits the post-interrupts state (AK9-G / P-M06) that
    the production path produces. -/
theorem bootFromPlatformChecked_eq_bootFromPlatform (config : PlatformConfig)
    (hWf : config.wellFormed = true)
    (hSafe : config.initialObjects.all (fun entry => bootSafeObjectCheck entry.obj) = true)
    (hAsids : bootVSpaceAsidsDistinct config = true)
    (hMc : config.machineConfig.wellFormed = true)
    (hPa : config.machineConfig.physicalAddressWidth ≤ 52)
    (hNoBootVSpace : config.bootVSpaceRoot = none) :
    bootFromPlatformChecked config =
      .ok (bootEnableInterruptsOp (bootFromPlatform config)) := by
  have hDistinct : bootVSpaceRootObjIdDistinct config = true :=
    bootVSpaceRootObjIdDistinct_none config hNoBootVSpace
  have hNonSentinel : bootVSpaceRootObjIdNonSentinel config = true :=
    bootVSpaceRootObjIdNonSentinel_none config hNoBootVSpace
  have hSafeBVR : bootVSpaceRootSafe config = true :=
    bootVSpaceRootSafe_none config hNoBootVSpace
  simp [bootFromPlatformChecked, hWf, hSafe, hAsids, hMc, hPa,
        hDistinct, hNonSentinel, hSafeBVR, hNoBootVSpace]

/-- **WS-RC R3 (DEEP-BOOT-01)**: Checked boot with a boot VSpaceRoot
    threads `installBootVSpaceRoot` between the standard fold and the
    interrupts-enable step.  Sibling theorem to
    `bootFromPlatformChecked_eq_bootFromPlatform` for the
    `bootVSpaceRoot = some _` case.

    Precondition chain mirrors `bootFromPlatformChecked_eq_bootFromPlatform`
    plus the two new R3 gates: `bootVSpaceRootObjIdDistinct` and
    `bootVSpaceRootSafe`. -/
theorem bootFromPlatformChecked_admits_bootVSpace (config : PlatformConfig)
    (hWf : config.wellFormed = true)
    (hSafe : config.initialObjects.all (fun entry => bootSafeObjectCheck entry.obj) = true)
    (hAsids : bootVSpaceAsidsDistinct config = true)
    (hMc : config.machineConfig.wellFormed = true)
    (hPa : config.machineConfig.physicalAddressWidth ≤ 52)
    (hDistinct : bootVSpaceRootObjIdDistinct config = true)
    (hNonSentinel : bootVSpaceRootObjIdNonSentinel config = true)
    (hSafeBVR : bootVSpaceRootSafe config = true)
    (entry : BootVSpaceRootEntry)
    (hEntry : config.bootVSpaceRoot = some entry) :
    bootFromPlatformChecked config =
      .ok (bootEnableInterruptsOp
        (installBootVSpaceRoot (bootFromPlatform config)
          entry.id entry.root entry.hMappings)) := by
  simp [bootFromPlatformChecked, hWf, hSafe, hAsids, hMc, hPa,
        hDistinct, hNonSentinel, hSafeBVR, hEntry]

/-- AK9-F (P-M05): Successful checked boot implies `MachineConfig.wellFormed`.

    WS-RC R3 audit fix: traverse the ASID gate (`bootVSpaceAsidsDistinct`, WS-BP BP3.2)
    gate that precedes `machineConfig.wellFormed`. -/
theorem bootFromPlatformChecked_ok_implies_machineConfigWellFormed
    (config : PlatformConfig) (ist : IntermediateState)
    (hOk : bootFromPlatformChecked config = .ok ist) :
    config.machineConfig.wellFormed = true := by
  unfold bootFromPlatformChecked at hOk
  split at hOk
  · split at hOk
    · split at hOk
      · split at hOk
        · rename_i hMc
          -- pull the Bool out of the if-condition
          exact (by
            rcases hMcB : config.machineConfig.wellFormed with _ | _
            · simp [hMcB] at hMc
            · rfl)
        · cases hOk
      · cases hOk
    · cases hOk
  · cases hOk

/-- AK9-F (P-M05): Successful checked boot implies `physicalAddressWidth ≤ 52`.

    WS-RC R3 audit fix: traverse the ASID gate (`bootVSpaceAsidsDistinct`, WS-BP BP3.2)
    gate that precedes `physicalAddressWidth`. -/
theorem bootFromPlatformChecked_ok_implies_physicalAddressWidth_bound
    (config : PlatformConfig) (ist : IntermediateState)
    (hOk : bootFromPlatformChecked config = .ok ist) :
    config.machineConfig.physicalAddressWidth ≤ 52 := by
  unfold bootFromPlatformChecked at hOk
  split at hOk
  · split at hOk
    · split at hOk
      · split at hOk
        · split at hOk
          · rename_i hPa; exact hPa
          · cases hOk
        · cases hOk
      · cases hOk
    · cases hOk
  · cases hOk

/-- AK9-G (P-M06): Successful checked boot produces a state with interrupts
    enabled. Matches the post-HAL hardware state.

    WS-RC R3: Updated to traverse the four new boot-VSpace gates
    (`bootVSpaceAsidsDistinct`, `bootVSpaceRootObjIdDistinct`,
    `bootVSpaceRootObjIdNonSentinel`, `bootVSpaceRootSafe`) and the
    inner `match` on `config.bootVSpaceRoot`. -/
theorem bootFromPlatformChecked_ok_interruptsEnabled (config : PlatformConfig)
    (ist : IntermediateState)
    (hOk : bootFromPlatformChecked config = .ok ist) :
    ist.state.machine.interruptsEnabled = true := by
  unfold bootFromPlatformChecked at hOk
  split at hOk
  · split at hOk
    · split at hOk
      · split at hOk
        · split at hOk
          · split at hOk
            · split at hOk
              · split at hOk
                · -- All gates pass; case on bootVSpaceRoot
                  split at hOk
                  · -- bootVSpaceRoot = none
                    cases hOk
                    exact bootEnableInterruptsOp_interruptsEnabled _
                  · -- bootVSpaceRoot = some entry
                    cases hOk
                    exact bootEnableInterruptsOp_interruptsEnabled _
                · cases hOk
              · cases hOk
            · cases hOk
          · cases hOk
        · cases hOk
      · cases hOk
    · cases hOk
  · cases hOk

/-- U6-E/F: Checked boot rejects configs that are not well-formed. -/
theorem bootFromPlatformChecked_rejects_invalid (config : PlatformConfig)
    (hNotWf : config.wellFormed = false) :
    (bootFromPlatformChecked config).isOk = false := by
  simp [bootFromPlatformChecked, hNotWf]
  rfl

/-- AJ3-C: Empty config trivially passes bootSafe check. -/
theorem bootSafeObjectCheck_empty_config :
    ([] : List ObjectEntry).all (fun entry => bootSafeObjectCheck entry.obj) = true := by
  rfl


/-- AG1-D: Boot with duplicate detection warnings.

Provides a middle ground between the silent `bootFromPlatform` (last-wins, no
feedback) and the rejecting `bootFromPlatformChecked` (fails on duplicates).
Returns the booted `IntermediateState` alongside a list of warning strings
describing any detected duplicates.

This is useful for development and debugging: the boot always succeeds (like
`bootFromPlatform`), but callers can inspect warnings to detect configuration
issues. Production boot paths should still use `bootFromPlatformChecked`.

**Warning categories**:
- Duplicate object IDs: "duplicate object ID: {n} (last-wins)" -/
def bootFromPlatformWithWarnings (config : PlatformConfig)
    : IntermediateState × List String :=
  let objWarnings := if objectIdsUnique config.initialObjects then []
    else config.initialObjects.foldl (fun (acc : List Nat × List String) entry =>
      if entry.id.toNat ∈ acc.1 then
        (acc.1, acc.2 ++ [s!"duplicate object ID: {entry.id.toNat} (last-wins)"])
      else
        (entry.id.toNat :: acc.1, acc.2)
    ) ([], []) |>.2
  (bootFromPlatform config, objWarnings)

/-- AG1-D: `bootFromPlatformWithWarnings` returns no warnings on well-formed configs. -/
theorem bootFromPlatformWithWarnings_wellFormed_no_warnings (config : PlatformConfig)
    (hWf : config.wellFormed = true) :
    (bootFromPlatformWithWarnings config).2 = [] := by
  have : objectIdsUnique config.initialObjects = true :=
    PlatformConfig.wellFormed_objectIdsUnique config hWf
  simp [bootFromPlatformWithWarnings, this]

-- ============================================================================
-- U6-G (U-M15): Boot-to-Runtime Invariant Bridge
-- ============================================================================

/-! ### U6-G: Boot-to-Runtime Invariant Bridge

The invariant bridge connects boot-time validity (`bootFromPlatform_valid`)
to runtime invariants (`proofLayerInvariantBundle`) through the freeze
transformation. Three intermediate composition lemmas:

1. **Boot→Intermediate**: `bootFromPlatform_valid` establishes 4 structural
   invariants. The empty-config case establishes the full runtime bundle:
   the boot's empty state is of linked boot shape
   (`emptyBoot_bootLinkedShape`, after `proofLayerInvariantBundle_of_bootLinkedShape`).

2. **Intermediate→Frozen**: `freeze_preserves_invariants` transfers the
   API invariant bundle across freeze (existential witness).

3. **Frozen→Runtime**: `apiInvariantBundle_frozenDirect` provides a
   non-existential frozen invariant suitable for FrozenOps.

The end-to-end bridge for the empty config is fully proved. For general
configs, the gap is that the builder operation (`createObject`)
only preserves 4 structural invariants, not the full 12-component
`proofLayerInvariantBundle`. Extending to general configs requires proving
that each builder operation preserves all 12 components — recorded as a
post-1.0 hardening candidate; registered in `docs/REGISTERED_DEBT.md`
(Registered debt index, C.1).
-/

/- Boot-to-Runtime Invariant Bridge — Known Limitation (AE5-D/U-21/PLT-01)

   `bootToRuntime_invariantBridge_empty` proves the full 12-component
   `proofLayerInvariantBundle` holds after booting with an empty
   PlatformConfig. For non-empty configs (real hardware with
   pre-allocated objects), the full bundle is NOT proven to hold.

   The checked boot path `bootFromPlatformChecked` validates per-object
   well-formedness and uniqueness, but does not prove the resulting state
   satisfies all 12 runtime invariants simultaneously.

   Remediation closed by AN9 (hardware binding, DEF-A-M04 / DEF-A-M06 /
   DEF-A-M08 / DEF-A-M09) per WS-AN's closure (`docs/REGISTERED_DEBT.md`,
   workstream registry). When RPi5 boot is fully wired, either:
   (a) Prove `bootToRuntime_invariantBridge` for arbitrary well-formed
       PlatformConfig, or
   (b) Add a post-boot runtime invariant validation pass that asserts all
       12 invariants hold before enabling syscall dispatch.

   AI6-B (M-07): Proven for empty PlatformConfig only. General config
   bridge requires a `bootSafe` predicate ensuring per-object well-formedness
   and inter-object consistency (endpoint queue references, CDT edges, etc.).
   The `bootFromPlatformChecked` variant (Boot.lean:370) validates structural
   per-object constraints but does not compose them into the full runtime
   invariant bundle. -/

-- ============================================================================
-- V4-A1: Builder Operation × Invariant Component Interaction Matrix
-- ============================================================================

/-! ### V4-A1: Interaction Matrix

The following matrix documents which builder operations affect which
invariant components of `proofLayerInvariantBundle`. Each cell is either
"vacuous" (operation doesn't modify fields read by that component) or
"substantive" (proof of preservation required).

| Component \ Operation       | createObject |
|-----------------------------|--------------|
| 1. schedulerInvariantFull   | vacuous      |
| 2. capabilityInvariantBundle| vacuous†     |
| 3. coreIpcInvariantBundle   | vacuous      |
| 4. ipcSchedCoupling         | vacuous      |
| 5. lifecycleInvariantBundle | substantive  |
| 6. serviceLifecycleCapBundle| vacuous†     |
| 7. vspaceInvariantBundle    | vacuous†     |
| 8. crossSubsystemInvariant  | vacuous†     |
| 9. tlbConsistent            | vacuous      |
| 10. schedInvariantExtended  | vacuous†     |
| 11. notificationWaiterCons. | vacuous†     |
| 12. pendingBounded (SM7.B)  | vacuous      |

† The component reads `objects`, which `createObject` modifies. However, the
  component's predicates are quantified over OTHER state fields (scheduler
  queues, CDT edges, service registry, ASID table) that are UNCHANGED by
  `createObject`. Since the quantification domain is unchanged and existing
  objects are unmodified, preservation is a frame argument. The new object
  is only reachable through the modified `objects` table and doesn't appear
  in any quantification domain (no scheduler membership, no CDT parent, no
  service backing, no ASID mapping).

**Key insight**: `createObject` modifies `objects`, `objectIndex`,
`objectIndexSet`, and `lifecycle.objectTypes`. All 12 components are preserved
because either they don't read the modified fields, or they quantify over
state structures (queues, CDT, registries, shootdown queues) that are
unmodified.

Note: `lifecycleInvariantBundle` component 5 is "substantive" because it
directly relates `objects` to `lifecycle.objectTypes`, both of which are
modified. The proof shows that the new entry is consistent.
-/

-- ============================================================================
-- V4-A2–A7: Per-operation and boot-state frame lemmas
-- ============================================================================

/-! ### V4-A2–A8: Boot state invariant proofs

**Strategy**: Rather than proving per-operation frame lemmas that transfer
`proofLayerInvariantBundle` through each builder operation (which requires
deep unfolding of 9×N invariant components), we prove the result directly:
the post-boot state satisfies the full 10-component bundle.

The key insight is that `bootFromPlatform` only modifies 3 fields from
default: `objects`, `objectIndex`/`objectIndexSet`, and
`lifecycle.objectTypes`. All other state fields remain at their default
values. Since:

1. **Scheduler** is default (empty queues, no current thread) →
   scheduler invariants hold vacuously
2. **CDT** is default (no edges) → CDT/capability derivation invariants
   hold vacuously
3. **Services**: the interface registry holds the configured interfaces, and
   no boot endpoint carries a service record (`bootSafeEndpointCheck`), so the
   registry read off the endpoints is empty → service invariants hold
   vacuously (`serviceRegistry_none_of_bootShape`)
4. **AsidTable** is default → ASID invariants hold vacuously
5. **TLB** is default → TLB consistency holds trivially
6. **IPC state** (endpoint queues, notifications) — fresh objects from
   boot have no queue membership, no blocking threads → IPC invariants
   hold vacuously

The proof chains through: (a) boot preserves default on non-modified fields,
(b) each invariant component depends only on fields that are either default
or satisfy the boot preconditions.
-/

-- Step 1: Per-field preservation for createObject
@[simp] private theorem createObject_scheduler (ist : IntermediateState) id obj hS hM :
    (createObject ist id obj hS hM).state.scheduler = ist.state.scheduler := rfl
@[simp] private theorem createObject_cdt (ist : IntermediateState) id obj hS hM :
    (createObject ist id obj hS hM).state.cdt = ist.state.cdt := rfl
@[simp] private theorem createObject_interfaceRegistry (ist : IntermediateState) id obj hS hM :
    (createObject ist id obj hS hM).state.interfaceRegistry = ist.state.interfaceRegistry := rfl
@[simp] private theorem createObject_asidPools (ist : IntermediateState) id obj hS hM :
    (createObject ist id obj hS hM).state.asidPools = ist.state.asidPools := rfl
@[simp] private theorem createObject_tlb (ist : IntermediateState) id obj hS hM :
    (createObject ist id obj hS hM).state.tlb = ist.state.tlb := rfl
@[simp] private theorem createObject_machine (ist : IntermediateState) id obj hS hM :
    (createObject ist id obj hS hM).state.machine = ist.state.machine := rfl
@[simp] private theorem createObject_irqSignalLines (ist : IntermediateState) id obj hS hM :
    (createObject ist id obj hS hM).state.irqSignalLines = ist.state.irqSignalLines := rfl

-- Step 2b (WS-BP BP3.2): per-field preservation for `createBootObject` — every
-- field is `createObject`'s.
@[simp] private theorem createBootObject_scheduler (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.scheduler = ist.state.scheduler := rfl
@[simp] private theorem createBootObject_cdt (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.cdt = ist.state.cdt := rfl
@[simp] private theorem createBootObject_interfaceRegistry (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.interfaceRegistry = ist.state.interfaceRegistry := rfl
@[simp] private theorem createBootObject_tlb (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.tlb = ist.state.tlb := rfl
@[simp] private theorem createBootObject_machine (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.machine = ist.state.machine := rfl
@[simp] private theorem createBootObject_irqSignalLines (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.irqSignalLines = ist.state.irqSignalLines := rfl
@[simp] private theorem createBootObject_tlbShootdown (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.tlbShootdown = ist.state.tlbShootdown := rfl
@[simp] private theorem createBootObject_perCoreTlb (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.perCoreTlb = ist.state.perCoreTlb := rfl
@[simp] private theorem createBootObject_perCoreICache (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.perCoreICache = ist.state.perCoreICache := rfl
@[simp] private theorem createBootObject_pendingIcacheMaintenance (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.pendingIcacheMaintenance = ist.state.pendingIcacheMaintenance := rfl
@[simp] private theorem createBootObject_declassificationAuditLog (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.declassificationAuditLog = ist.state.declassificationAuditLog := rfl
@[simp] private theorem createBootObject_declassificationAuditEpoch (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.declassificationAuditEpoch = ist.state.declassificationAuditEpoch := rfl
@[simp] private theorem createBootObject_declassificationRefusals (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.declassificationRefusals = ist.state.declassificationRefusals := rfl
@[simp] private theorem createBootObject_objects (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.objects = ist.state.objects.insert e.id e.obj := rfl
/-- WS-SX SX53.2 part 4, part 8: a boot install writes no slot of the ASID
pool table. -/
@[simp] private theorem createBootObject_asidPools (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.asidPools = ist.state.asidPools := rfl

private theorem foldObjects_asidPools (objs : List ObjectEntry) :
    ∀ (ist : IntermediateState),
      (foldObjects objs ist).state.asidPools = ist.state.asidPools := by
  induction objs with
  | nil => intro ist; rfl
  | cons e rest ih => intro ist; exact (ih _).trans (createBootObject_asidPools ist e)

-- Step 4: Fold-level field preservation (foldObjects)
private theorem foldObjects_scheduler (objs : List ObjectEntry) (ist : IntermediateState) :
    (foldObjects objs ist).state.scheduler = ist.state.scheduler := by
  induction objs generalizing ist with
  | nil => rfl
  | cons _ _ ih => simp [foldObjects, List.foldl] at ih ⊢; exact ih _

private theorem foldObjects_cdt (objs : List ObjectEntry) (ist : IntermediateState) :
    (foldObjects objs ist).state.cdt = ist.state.cdt := by
  induction objs generalizing ist with
  | nil => rfl
  | cons _ _ ih => simp [foldObjects, List.foldl] at ih ⊢; exact ih _

theorem foldObjects_interfaceRegistry (objs : List ObjectEntry) (ist : IntermediateState) :
    (foldObjects objs ist).state.interfaceRegistry = ist.state.interfaceRegistry := by
  induction objs generalizing ist with
  | nil => rfl
  | cons _ _ ih => simp [foldObjects, List.foldl] at ih ⊢; exact ih _

private theorem foldObjects_tlb (objs : List ObjectEntry) (ist : IntermediateState) :
    (foldObjects objs ist).state.tlb = ist.state.tlb := by
  induction objs generalizing ist with
  | nil => rfl
  | cons _ _ ih => simp [foldObjects, List.foldl] at ih ⊢; exact ih _

private theorem foldObjects_tlbShootdown (objs : List ObjectEntry) (ist : IntermediateState) :
    (foldObjects objs ist).state.tlbShootdown = ist.state.tlbShootdown := by
  induction objs generalizing ist with
  | nil => rfl
  | cons _ _ ih => simp [foldObjects, List.foldl] at ih ⊢; exact ih _

private theorem foldObjects_perCoreTlb (objs : List ObjectEntry) (ist : IntermediateState) :
    (foldObjects objs ist).state.perCoreTlb = ist.state.perCoreTlb := by
  induction objs generalizing ist with
  | nil => rfl
  | cons _ _ ih => simp [foldObjects, List.foldl] at ih ⊢; exact ih _

private theorem foldObjects_perCoreICache (objs : List ObjectEntry) (ist : IntermediateState) :
    (foldObjects objs ist).state.perCoreICache = ist.state.perCoreICache := by
  induction objs generalizing ist with
  | nil => rfl
  | cons _ _ ih => simp [foldObjects, List.foldl] at ih ⊢; exact ih _

private theorem foldObjects_pendingIcacheMaintenance (objs : List ObjectEntry)
    (ist : IntermediateState) :
    (foldObjects objs ist).state.pendingIcacheMaintenance =
      ist.state.pendingIcacheMaintenance := by
  induction objs generalizing ist with
  | nil => rfl
  | cons _ _ ih => simp [foldObjects, List.foldl] at ih ⊢; exact ih _

private theorem foldObjects_declassificationAuditLog (objs : List ObjectEntry)
    (ist : IntermediateState) :
    (foldObjects objs ist).state.declassificationAuditLog =
      ist.state.declassificationAuditLog := by
  induction objs generalizing ist with
  | nil => rfl
  | cons _ _ ih => simp [foldObjects, List.foldl] at ih ⊢; exact ih _

theorem foldObjects_declassificationAuditEpoch (objs : List ObjectEntry)
    (ist : IntermediateState) :
    (foldObjects objs ist).state.declassificationAuditEpoch =
      ist.state.declassificationAuditEpoch := by
  induction objs generalizing ist with
  | nil => rfl
  | cons _ _ ih => simp [foldObjects, List.foldl] at ih ⊢; exact ih _

private theorem foldObjects_declassificationRefusals (objs : List ObjectEntry)
    (ist : IntermediateState) :
    (foldObjects objs ist).state.declassificationRefusals =
      ist.state.declassificationRefusals := by
  induction objs generalizing ist with
  | nil => rfl
  | cons _ _ ih => simp [foldObjects, List.foldl] at ih ⊢; exact ih _

private theorem foldObjects_machine (objs : List ObjectEntry) (ist : IntermediateState) :
    (foldObjects objs ist).state.machine = ist.state.machine := by
  induction objs generalizing ist with
  | nil => rfl
  | cons _ _ ih => simp [foldObjects, List.foldl] at ih ⊢; exact ih _

theorem foldObjects_irqSignalLines (objs : List ObjectEntry) (ist : IntermediateState) :
    (foldObjects objs ist).state.irqSignalLines = ist.state.irqSignalLines := by
  induction objs generalizing ist with
  | nil => rfl
  | cons _ _ ih => simp [foldObjects, List.foldl] at ih ⊢; exact ih _

-- Bridge lemma: the boot's initial state is the boot's empty state with its pools
private theorem bootInitial_state_eq (config : PlatformConfig) :
    (bootInitial config).state =
      { (default : SystemState) with
        objects := ObjectStore.empty bootTableCapacity four_le_bootTableCapacity
        asidPools := AsidPoolTable.withPools (bootPoolPairs config.initialObjects) } := rfl

/-- The boot's initial store holds no object. -/
private theorem bootInitial_objects_getElem? (config : PlatformConfig) (k : SeLe4n.ObjId) :
    (bootInitial config).state.objects[k]? = none :=
  SystemState.bootEmpty_objects_getElem? k

-- Step 5: Boot-level field preservation (compose foldObjects)
/-- V4-A2/A4/A7: The post-boot state preserves scheduler from default. -/
theorem bootFromPlatform_scheduler_eq (config : PlatformConfig) :
    (bootFromPlatform config).state.scheduler =
    (default : SystemState).scheduler := by
  show _ = _; unfold bootFromPlatform
  rw [applyMachineConfig_scheduler_eq, foldInterfaces_scheduler, foldObjects_scheduler, bootInitial_state_eq]

-- ============================================================================
-- WS-SM SM4.G: per-core idle-thread identities (plan §3.7)
-- ============================================================================
--
-- WS-SM SM5.E: the idle-thread *identities* (`idleThreadIdBase`, `idleThreadId`,
-- and the injectivity witnesses `idleThreadId_injective` / `_ne` /
-- `_toObjId_ne`) were moved upstream to `SeLe4n.Kernel.Scheduler.IdleThread`
-- (namespace `SeLe4n.Kernel`) so the per-core dispatcher `scheduleEffectiveOnCore`
-- (`Scheduler/Operations/Core.lean`, upstream of `Platform.Boot`) can run a
-- core's idle thread.  v0.35.68 moved the idle *TCB* there too
-- (`createIdleThread`, `readyIdleThread`, and their field lemmas), because the
-- kernel model's idle store (`storeIdleThreadOnCore`,
-- `Scheduler/Operations/IdleStore.lean`) builds the TCB it stores and is now
-- what the production boot runs.  All of it resolves unqualified here via
-- `open SeLe4n.Kernel`.  Only the boot *installers* (`installIdleThread`,
-- `bootFromPlatformWithIdleThreads`, `storeIdleThread`) stay below — they
-- carry the `IntermediateState` witnesses through the write.

-- ============================================================================
-- WS-SM SM4.E.2: SMP-shape boot witness (replaces the retired
-- CrossSubsystem.bootFromPlatform_singleCore_witness)
-- ============================================================================

/-- **WS-SM SM4.E.2** (plan §3.8): substantive per-core boot witness — at
    boot, **every** core's current-thread slot is `none`, not just the boot
    core's.  This is the genuine SMP shape of `bootFromPlatform`'s scheduler
    after the SM4.B path-a `Vector` replacement: the freshly-booted scheduler
    holds no running thread on any of the `Concurrency.numCores` cores.

    Proved by transporting `bootFromPlatform`'s scheduler to the default
    scheduler (`bootFromPlatform_scheduler_eq`) and reading the per-core
    initialisation witness (`Model.default_state_perCoreInitialized`, the
    SM4.B.9 theorem).  Non-vacuous: it pins the actual boot value, not merely
    the `Option`-inhabitation tautology.

    This is the non-vacuous content behind the forward-compatible
    `bootFromPlatform_smp_witness` below, and it is the `sourceTheorem` that
    the AN12-B inventory entry `bootFromPlatform_currentCore_is_zero_smpLatent`
    points at after SM4.E.

    When WS-SM SM4.G (per-core idle-thread bootstrap, plan §3.7) lands, the
    *current-state* fact this theorem records evolves into
    `bootFromPlatform_all_cores_have_idle`
    (`currentOnCore c = some (idleThreadId c)`); the disjunctive
    `bootFromPlatform_smp_witness` below survives that change unchanged. -/
theorem bootFromPlatform_smp_currentAllNone
    (config : PlatformConfig) (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (bootFromPlatform config).state.scheduler.currentOnCore c = none := by
  rw [bootFromPlatform_scheduler_eq]
  exact (default_state_perCoreInitialized c).1

/-- **WS-SM SM4.E.2 / SM4.G** (plan §3.8 / §4.3): the SMP-shape boot witness
    that replaces the retired `SeLe4n.Kernel.bootFromPlatform_singleCore_witness`
    (SM4.E.1).

    The single-core witness only characterised the boot core's slot
    (`currentOnCore bootCoreId`).  SM4.B (v0.31.12) flipped
    `SchedulerState.current` to a per-core `Vector (Option ThreadId)
    Concurrency.numCores`, so the structural property worth witnessing is now
    the **per-core** one: for *every* core `c`, the boot scheduler's
    current-thread slot is either `none` (no thread bootstrapped yet) or
    `some (idleThreadId c)` — the core's **own idle thread**, never an
    arbitrary thread.  The `∀ c : CoreId` quantification proves
    `SchedulerState.current` is a per-core map (which the single slot could
    not express).

    **Non-vacuous shape (SM4.G).**  Naming `idleThreadId c` in the `some`
    disjunct makes this a genuine constraint, not the `Option`-inhabitation
    tautology `none ∨ ∃ tid, = some tid`: it *excludes* `current = some t` for
    any non-idle `t`.  Today the `none` disjunct holds on `bootFromPlatform`
    (witnessed substantively by `bootFromPlatform_smp_currentAllNone`); the
    `bootFromPlatformWithIdleThreads` boot path installs the idle threads and
    takes the `some (idleThreadId c)` disjunct (witnessed by
    `bootFromPlatformWithIdleThreads_all_cores_have_idle`).  The statement is
    identical on both paths, so this witness is **forward-compatible** and
    never needs a second retirement.  It is the `sourceTheorem` of the AN12-B
    inventory entry `architecture_singleCoreOnly_smpLatent` and the `anchor`
    of the `smpRetiredInventory` entry for `Architecture.ArchAssumption`. -/
theorem bootFromPlatform_smp_witness
    (config : PlatformConfig) (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (bootFromPlatform config).state.scheduler.currentOnCore c = none ∨
      (bootFromPlatform config).state.scheduler.currentOnCore c = some (idleThreadId c) :=
  Or.inl (bootFromPlatform_smp_currentAllNone config c)

-- ============================================================================
-- WS-SM SM4.G: per-core idle-thread bootstrap (plan §3.7)
-- ============================================================================

-- The idle TCB (`createIdleThread`, the dispatched form; `readyIdleThread`, the
-- stored form) is defined in `SeLe4n.Kernel.Scheduler.IdleThread` since
-- v0.35.68 — see the banner above.

/-- **WS-SM SM4.G** (plan §3.7): install core `c`'s idle thread into a boot
    `IntermediateState` — create the idle TCB in the object store (via the
    builder, so every structural invariant carries forward exactly as for
    `installBootVSpaceRoot`) and set the scheduler's per-core current slot to
    the idle thread.

    The `.tcb` object discharges both `createObject` obligations vacuously
    (`.tcb _` is neither a `.cnode` nor a `.vspaceRoot`).  The scheduler
    `setCurrentOnCore` update does not touch `objects` / `cdt` / `lifecycle`,
    so the `IntermediateState` invariant witnesses forward unchanged (the
    `applyMachineConfig` pattern — they do not depend on scheduler fields). -/
def installIdleThread (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) : IntermediateState :=
  let withTcb : IntermediateState :=
    Builder.createObject ist (idleThreadId c).toObjId
      (KernelObject.tcb (createIdleThread c))
      (fun _ hEq => by cases hEq) (fun _ hEq => by cases hEq)
  { state := { withTcb.state with
      scheduler := withTcb.state.scheduler.setCurrentOnCore c (some (idleThreadId c)) }
    hAllTables := withTcb.hAllTables
    hPerObjectSlots := withTcb.hPerObjectSlots
    hPerObjectMappings := withTcb.hPerObjectMappings
    hLifecycleConsistent := withTcb.hLifecycleConsistent.of_frame rfl rfl (fun _ => rfl)
      withTcb.hLifecycleConsistent.types }

/-- **WS-SM SM4.G**: `installIdleThread` inserts the idle TCB into the object
    store (definitional — the scheduler-update record update leaves `objects`
    untouched). -/
theorem installIdleThread_objects (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (installIdleThread ist c).state.objects =
      ist.state.objects.insert (idleThreadId c).toObjId
        (KernelObject.tcb (createIdleThread c)) := rfl

/-- **WS-SM SM4.G**: `installIdleThread` sets core `c`'s current slot
    (definitional — `createObject` preserves the scheduler). -/
theorem installIdleThread_scheduler (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (installIdleThread ist c).state.scheduler =
      ist.state.scheduler.setCurrentOnCore c (some (idleThreadId c)) := rfl

/-- **WS-SM SM4.G**: after installing core `c`'s idle thread, `c`'s current
    slot reads the idle thread. -/
theorem installIdleThread_currentOnCore_self (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (installIdleThread ist c).state.scheduler.currentOnCore c = some (idleThreadId c) := by
  rw [installIdleThread_scheduler]
  exact SchedulerState.setCurrentOnCore_currentOnCore_self _ _ _

/-- **WS-SM SM4.G**: installing core `c`'s idle thread frames any *other*
    core `c'`'s current slot. -/
theorem installIdleThread_currentOnCore_ne (ist : IntermediateState)
    (c c' : SeLe4n.Kernel.Concurrency.CoreId) (h : c ≠ c') :
    (installIdleThread ist c).state.scheduler.currentOnCore c' =
      ist.state.scheduler.currentOnCore c' := by
  rw [installIdleThread_scheduler]
  exact SchedulerState.setCurrentOnCore_currentOnCore_ne _ c c' _ h

/-- **WS-SM SM4.G**: after installing core `c`'s idle thread, its object-store
    slot holds the idle TCB. -/
theorem installIdleThread_objects_self (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (installIdleThread ist c).state.objects[(idleThreadId c).toObjId]? =
      some (KernelObject.tcb (createIdleThread c)) := by
  rw [installIdleThread_objects]
  have hObjK : ist.state.objects.invExtK := ist.hAllTables.objects
  exact ObjectStore.getElem?_insert_self ist.state.objects (idleThreadId c).toObjId _ hObjK.1

/-- **WS-SM SM4.G**: installing core `c`'s idle thread frames the object-store
    slot of any *distinct* ObjId. -/
theorem installIdleThread_objects_ne (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) (oid : SeLe4n.ObjId)
    (h : (idleThreadId c).toObjId ≠ oid) :
    (installIdleThread ist c).state.objects[oid]? = ist.state.objects[oid]? := by
  rw [installIdleThread_objects]
  have hObjK : ist.state.objects.invExtK := ist.hAllTables.objects
  exact ObjectStore.getElem?_insert_ne ist.state.objects _ (Ne.symm h) hObjK.1

/-- **WS-SM SM4.G** (plan §3.7): the SMP boot path — `bootFromPlatform`
    followed by installing a per-core idle thread on every core in
    `allCores`.  Each core's current slot becomes its own idle thread; the
    object store gains the per-core idle TCBs.  This is the path on which the
    `some (idleThreadId c)` disjunct of `bootFromPlatform_smp_witness` is the
    live one (witnessed by `bootFromPlatformWithIdleThreads_all_cores_have_idle`).

    Defined as a wrapper (analogous to `bootFromPlatformWithInterrupts`) so the
    base `bootFromPlatform` — and its entire verified invariant surface — is
    left unchanged.

    **SM5 integration scope (WS-RR RR5: two of the three closed).**  This
    wrapper was forward-looking infrastructure with no production caller, and
    its docstring named three consequences deferred to SM5.  RR5 closed the
    first two — through a *different* operation, for a reason worth recording:

    1. **Not on the checked boot path — CLOSED at RR5.14, and not by this
       wrapper.**  The production entry is now
       `bootFromPlatformCheckedWithIdleThreads`, which folds `storeIdleThread`
       rather than `installIdleThread`.  The difference: this wrapper points
       each core's *current* slot at its idle thread, while the production
       boot dispatches nothing and leaves each core's first scheduling point
       to run its idle thread from the selection fallback when its queue is
       empty (`idleFallbackOnCore`).  This wrapper remains the SM4.G
       install-and-dispatch form and is not production.
    2. **Boot-core-only thread-state inference — CLOSED at RR5.10.**
       `Scheduler.Operations.Core.inferThreadState` / `syncThreadStates` read
       only `currentOnCore bootCoreId` / `runQueueOnCore bootCoreId`, so a
       *secondary* core's idle TCB (created `.Running`) would be re-inferred as
       `.Inactive` by a sync, even though that core's own slot points at it.
       They now ask every core (`threadRunningOnSomeCore` /
       `threadQueuedOnSomeCore`), conservatively on every state the old
       definition classified
       (`inferThreadState_eq_bootCore_of_secondaries_quiescent`).
    3. **Idle TCBs are not `KernelObject.wellFormed`.**  `createIdleThread`
       uses `ObjId.sentinel` for `cspaceRoot` / `vspaceRoot` (idle runs in
       kernel context with no user caps — seL4 idle-thread semantics), so the
       idle TCB fails `KernelObject.wellFormed` (which requires both roots to
       resolve).  That predicate is **not** a global invariant — the
       in-place retype that checked it before installing an object is retired
       (WS-ZA ZA5.4 part 14), and idle TCBs are builder-installed — so there
       is **no current contract violation** and no system invariant is
       broken.  SM5, when wiring idle through any `wellFormed`-checked path,
       either installs valid idle roots or formalises an explicit idle-thread
       exemption in `KernelObject.wellFormed`. -/
def bootFromPlatformWithIdleThreads (config : PlatformConfig) : IntermediateState :=
  SeLe4n.Kernel.Concurrency.allCores.foldl installIdleThread (bootFromPlatform config)

/-- **WS-SM SM4.G**: folding `installIdleThread` over a list of cores all
    distinct from `c` frames core `c`'s current slot. -/
theorem foldl_installIdleThread_currentOnCore_frame
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) (h : ∀ c' ∈ L, c' ≠ c) :
    (L.foldl installIdleThread ist).state.scheduler.currentOnCore c =
      ist.state.scheduler.currentOnCore c := by
  induction L generalizing ist with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (installIdleThread ist x) (fun c' hc' => h c' (List.mem_cons.mpr (Or.inr hc')))]
    exact installIdleThread_currentOnCore_ne ist x c (h x (List.mem_cons.mpr (Or.inl rfl)))

/-- **WS-SM SM4.G**: folding `installIdleThread` over a list of cores all
    distinct from `c` frames core `c`'s idle-object slot. -/
theorem foldl_installIdleThread_objects_frame
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) (h : ∀ c' ∈ L, c' ≠ c) :
    (L.foldl installIdleThread ist).state.objects[(idleThreadId c).toObjId]? =
      ist.state.objects[(idleThreadId c).toObjId]? := by
  induction L generalizing ist with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (installIdleThread ist x) (fun c' hc' => h c' (List.mem_cons.mpr (Or.inr hc')))]
    exact installIdleThread_objects_ne ist x (idleThreadId c).toObjId
      (idleThreadId_toObjId_ne (h x (List.mem_cons.mpr (Or.inl rfl))))

/-- **WS-SM SM4.G**: folding `installIdleThread` over a `Nodup` list `L`
    containing `c` installs `c`'s idle thread — both the per-core current slot
    and the object-store entry hold the idle thread after the whole fold.
    `c`'s install step is preserved by every later step (which targets a
    distinct core, by `Nodup`), via the two frame lemmas. -/
theorem foldl_installIdleThread_installs
    (c : SeLe4n.Kernel.Concurrency.CoreId) (L : List SeLe4n.Kernel.Concurrency.CoreId)
    (ist : IntermediateState) :
    L.Nodup → c ∈ L →
    (L.foldl installIdleThread ist).state.scheduler.currentOnCore c = some (idleThreadId c) ∧
    (L.foldl installIdleThread ist).state.objects[(idleThreadId c).toObjId]? =
      some (KernelObject.tcb (createIdleThread c)) := by
  induction L generalizing ist with
  | nil => intro _ hc; exact (List.not_mem_nil hc).elim
  | cons x xs ih =>
    intro hnd hc
    simp only [List.foldl_cons]
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hc with hxc | hxs
    · -- `c = x`: installed by the head step; the (distinct) tail frames it.
      subst hxc
      have hframe : ∀ c' ∈ xs, c' ≠ c := fun c' hc' heq => hnd.1 (heq ▸ hc')
      refine ⟨?_, ?_⟩
      · rw [foldl_installIdleThread_currentOnCore_frame xs (installIdleThread ist c) c hframe]
        exact installIdleThread_currentOnCore_self ist c
      · rw [foldl_installIdleThread_objects_frame xs (installIdleThread ist c) c hframe]
        exact installIdleThread_objects_self ist c
    · -- `c ∈ xs`: the tail fold installs it (induction hypothesis).
      exact ih (installIdleThread ist x) hnd.2 hxs

/-- **WS-SM SM4.G** (plan §3.7, Theorem 3.7.1): on the SMP boot path, **every**
    core's current slot holds its own idle thread and the idle TCB is present
    in the object store.  This is the fully-substantive `some (idleThreadId c)`
    witness — the live branch of `bootFromPlatform_smp_witness` on the
    idle-thread boot path.  Holds unconditionally (the per-core idle ObjIds are
    distinct by `idleThreadId_injective`, and `createObject`'s insert makes the
    idle TCB present regardless of the base config). -/
theorem bootFromPlatformWithIdleThreads_all_cores_have_idle (config : PlatformConfig)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (bootFromPlatformWithIdleThreads config).state.scheduler.currentOnCore c =
        some (idleThreadId c) ∧
    (bootFromPlatformWithIdleThreads config).state.objects[(idleThreadId c).toObjId]? =
      some (KernelObject.tcb (createIdleThread c)) := by
  unfold bootFromPlatformWithIdleThreads
  exact foldl_installIdleThread_installs c SeLe4n.Kernel.Concurrency.allCores
    (bootFromPlatform config) SeLe4n.Kernel.Concurrency.allCores_nodup (List.mem_finRange c)

/-- **WS-SM SM4.G** (plan §3.7): the per-core idle `ObjId` slots are *fresh*
    (unoccupied) in intermediate state `ist` — no object already lives at any
    idle thread's `ObjId`.  This is the precondition under which the idle-thread
    install is purely additive (overwrites nothing): `createObject` uses
    `ObjectStore.insert`, which overwrites on key collision, so installing an idle
    thread at an already-occupied slot would silently clobber the prior object.
    The canonical platforms discharge `idleSlotsFreshAt` because their config
    objects live below `idleThreadIdBase` (witnessed generally by
    `idleSlotsFreshAt_of_initialObjects_below_base`). -/
def idleSlotsFreshAt (ist : IntermediateState) : Prop :=
  ∀ c : SeLe4n.Kernel.Concurrency.CoreId,
    ist.state.objects[(idleThreadId c).toObjId]? = none

/-- **WS-SM SM4.G**: folding `installIdleThread` over a list of cores frames any
    `ObjId` `oid` distinct from *every* idle slot the fold touches.  Generalises
    `foldl_installIdleThread_objects_frame` (which fixed `oid` to a particular
    core's idle slot) to an arbitrary non-idle `oid`. -/
theorem foldl_installIdleThread_objects_frame_of_not_idle
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (oid : SeLe4n.ObjId)
    (h : ∀ c' ∈ L, (idleThreadId c').toObjId ≠ oid) :
    (L.foldl installIdleThread ist).state.objects[oid]? = ist.state.objects[oid]? := by
  induction L generalizing ist with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (installIdleThread ist x) (fun c' hc' => h c' (List.mem_cons.mpr (Or.inr hc')))]
    exact installIdleThread_objects_ne ist x oid (h x (List.mem_cons.mpr (Or.inl rfl)))

/-- **WS-SM SM4.G** (plan §3.7): under `idleSlotsFreshAt`, the idle-thread
    install fold preserves *every* platform object — no platform object is
    silently overwritten by an idle TCB.  This substantiates the
    `idleThreadIdBase` disjointness rationale: when the platform config's objects
    do not occupy any idle slot (the canonical case, since config objects live
    below the 16-bit `idleThreadIdBase`), the idle install is purely additive.
    Without freshness the install theorems still hold (`…_all_cores_have_idle`
    is unconditional), but a config object placed in the idle range would be
    clobbered — which this theorem's hypothesis rules out. -/
theorem bootFromPlatformWithIdleThreads_preserves_platform_objects
    (config : PlatformConfig)
    (hFresh : idleSlotsFreshAt (bootFromPlatform config))
    (oid : SeLe4n.ObjId) (o : KernelObject)
    (hPlat : (bootFromPlatform config).state.objects[oid]? = some o) :
    (bootFromPlatformWithIdleThreads config).state.objects[oid]? = some o := by
  unfold bootFromPlatformWithIdleThreads
  rw [foldl_installIdleThread_objects_frame_of_not_idle SeLe4n.Kernel.Concurrency.allCores
    (bootFromPlatform config) oid (fun c' _ hEq => ?_)]
  · exact hPlat
  · -- If `oid` were an idle slot, freshness (`= none`) would contradict `hPlat`.
    have hAt : (bootFromPlatform config).state.objects[(idleThreadId c').toObjId]? = some o := by
      rw [hEq]; exact hPlat
    rw [hFresh c'] at hAt
    simp at hAt

/-- **WS-SM SM4.G**: `installIdleThread` (via `setCurrentOnCore`) frames every
    core's run queue — idle install only writes current slots. -/
theorem installIdleThread_runQueueOnCore (ist : IntermediateState)
    (c c' : SeLe4n.Kernel.Concurrency.CoreId) :
    (installIdleThread ist c).state.scheduler.runQueueOnCore c' =
      ist.state.scheduler.runQueueOnCore c' := by
  rw [installIdleThread_scheduler]
  exact SchedulerState.setCurrentOnCore_runQueueOnCore _ _ _ _

/-- **WS-SM SM4.G**: the idle-thread install fold frames every core's run
    queue. -/
theorem foldl_installIdleThread_runQueueOnCore
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (L.foldl installIdleThread ist).state.scheduler.runQueueOnCore c =
      ist.state.scheduler.runQueueOnCore c := by
  induction L generalizing ist with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (installIdleThread ist x)]
    exact installIdleThread_runQueueOnCore ist x c

/-- **WS-SM SM4.G**: the SMP idle-thread boot path leaves the boot-core run
    queue empty (idle threads are dispatched as `current`, not enqueued — the
    dequeue-on-dispatch discipline `queueCurrentConsistent` encodes). -/
theorem bootFromPlatformWithIdleThreads_runnable_nil (config : PlatformConfig) :
    (bootFromPlatformWithIdleThreads config).state.scheduler.runnable = [] := by
  show ((bootFromPlatformWithIdleThreads config).state.scheduler.runQueueOnCore
        SeLe4n.Kernel.Concurrency.bootCoreId).toList = []
  unfold bootFromPlatformWithIdleThreads
  rw [foldl_installIdleThread_runQueueOnCore, bootFromPlatform_scheduler_eq]
  have h : (default : SystemState).scheduler.runQueueOnCore
      SeLe4n.Kernel.Concurrency.bootCoreId = SeLe4n.Kernel.RunQueue.empty :=
    (default_state_perCoreInitialized SeLe4n.Kernel.Concurrency.bootCoreId).2.1
  rw [h]
  exact SeLe4n.Kernel.RunQueue.toList_empty

/-- **WS-SM SM4.G**: soundness of the idle-thread boot path — the installed
    state satisfies the scheduler invariant bundle.  The boot-core current
    thread is the idle thread, which is a valid TCB in the object store
    (`currentThreadValid`), is not in the (empty) run queue
    (`queueCurrentConsistent` / dequeue-on-dispatch), and the empty run queue
    is duplicate-free (`runQueueUnique`).  Confirms that installing an idle
    thread as `current` yields a scheduler-valid state — no dangling current
    reference, no double-scheduling. -/
theorem bootFromPlatformWithIdleThreads_schedulerInvariantBundle (config : PlatformConfig) :
    SeLe4n.Kernel.schedulerInvariantBundle (bootFromPlatformWithIdleThreads config).state := by
  have hCur := bootFromPlatformWithIdleThreads_all_cores_have_idle config
    SeLe4n.Kernel.Concurrency.bootCoreId
  have hNil := bootFromPlatformWithIdleThreads_runnable_nil config
  refine ⟨?_, ?_, ?_⟩
  · -- queueCurrentConsistent: idle thread is not in the (empty) run queue.
    simp only [SeLe4n.Kernel.queueCurrentConsistent, hCur.1, hNil, List.not_mem_nil,
      not_false_eq_true]
  · -- runQueueUnique: the empty run queue is duplicate-free.
    simp only [SeLe4n.Kernel.runQueueUnique, hNil, List.nodup_nil]
  · -- currentThreadValid: the idle thread resolves to a TCB in the store.
    simp only [SeLe4n.Kernel.currentThreadValid, hCur.1]
    exact ⟨createIdleThread SeLe4n.Kernel.Concurrency.bootCoreId, hCur.2⟩

/-- **WS-SM SM4.G**: the idle-thread boot path preserves the four structural
    boot invariants — the idle TCBs are added via `Builder.createObject`,
    exactly as platform objects, so `allTablesInvExtK`, per-object CNode slots,
    per-object VSpace mappings, and lifecycle metadata all carry forward
    (the `IntermediateState` witnesses thread through the scheduler update by
    defeq).  Mirrors `bootFromPlatform_valid`. -/
theorem bootFromPlatformWithIdleThreads_valid (config : PlatformConfig) :
    let ist := bootFromPlatformWithIdleThreads config
    ist.state.allTablesInvExtK ∧
    perObjectSlotsInvariant ist.state ∧
    perObjectMappingsInvariant ist.state ∧
    SystemState.objectTypeMetadataConsistent ist.state :=
  ⟨(bootFromPlatformWithIdleThreads config).hAllTables,
   (bootFromPlatformWithIdleThreads config).hPerObjectSlots,
   (bootFromPlatformWithIdleThreads config).hPerObjectMappings,
   (bootFromPlatformWithIdleThreads config).hLifecycleConsistent.types⟩

/-- **WS-SM SM4.G**: `installIdleThread` frames the machine state (it touches
    only `objects` and the scheduler's current slot — `applyMachineConfig`
    pattern). -/
theorem installIdleThread_machine (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (installIdleThread ist c).state.machine = ist.state.machine := rfl

/-- **WS-SM SM4.G**: the install fold frames the machine state. -/
theorem foldl_installIdleThread_machine
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState) :
    (L.foldl installIdleThread ist).state.machine = ist.state.machine := by
  induction L generalizing ist with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (installIdleThread ist x)]
    exact installIdleThread_machine ist x

/-- **WS-SM SM4.G**: the install fold frames every core's domain-time-remaining
    slot (idle install writes only the current slot). -/
theorem foldl_installIdleThread_domainTimeRemainingOnCore
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (L.foldl installIdleThread ist).state.scheduler.domainTimeRemainingOnCore c =
      ist.state.scheduler.domainTimeRemainingOnCore c := by
  induction L generalizing ist with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (installIdleThread ist x), installIdleThread_scheduler]
    exact SchedulerState.setCurrentOnCore_domainTimeRemainingOnCore _ _ _ _

/-- **WS-SM SM4.G**: the install fold frames every core's active-domain slot. -/
theorem foldl_installIdleThread_activeDomainOnCore
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (L.foldl installIdleThread ist).state.scheduler.activeDomainOnCore c =
      ist.state.scheduler.activeDomainOnCore c := by
  induction L generalizing ist with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (installIdleThread ist x), installIdleThread_scheduler]
    exact SchedulerState.setCurrentOnCore_activeDomainOnCore _ _ _ _

/-- **WS-SM SM4.G**: the install fold frames the (system-wide) domain
    schedule. -/
theorem foldl_installIdleThread_domainSchedule
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState) :
    (L.foldl installIdleThread ist).state.scheduler.domainSchedule =
      ist.state.scheduler.domainSchedule := by
  induction L generalizing ist with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (installIdleThread ist x), installIdleThread_scheduler]
    exact SchedulerState.setCurrentOnCore_domainSchedule _ _ _

-- ============================================================================
-- WS-RR RR5.11: the idle-thread store, at `IntermediateState` level
-- ============================================================================

/-- **WS-RR RR5.11**: install core `c`'s idle TCB into a boot `IntermediateState`
    by running the kernel model's own store, `storeIdleThreadOnCore`
    (`Scheduler/Operations/IdleStore.lean`), on the intermediate state's
    `state`, and carrying the four structural witnesses through it with that
    operation's own preservation theorems.

    **One body, not two** (`v0.35.68`).  Until then this was a second
    implementation of the same operation — `Builder.createObject` for the TCB —
    held to the kernel model's by a docstring sentence, which was true of
    `objects` and false of the bookkeeping the store (`withObjectStored`)
    maintains.  The store binds no ASID (`storeObject_asidPools`), so the
    derivation changes no ASID binding.  `storeIdleThread_state` is the definitional equation; every
    frame below is an instance of the kernel model's.

    **Idle is on no run queue** (seL4's posture, `v0.36.83`).  The store writes
    the TCB and nothing else: no run queue, no queue ends, no current slot.  A
    core whose queue is empty dispatches its idle thread through the selection
    fallback (`idleFallbackOnCore`), so the idle thread never has to be queued
    to be reachable, and the ready-queue invariant (`currentDequeuedUnique`:
    idle threads are queued nowhere) holds of the boot state as built.

    The operation `installIdleThread` is not this.  That one creates the idle
    TCB and points core `c`'s *current* slot at it.

    The stored TCB is `readyIdleThread`, whose `threadState` is `.Ready`: the
    idle thread is always dispatchable. -/
def storeIdleThread (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) : IntermediateState where
  state := storeIdleThreadOnCore ist.state c
  hAllTables := storeIdleThreadOnCore_preserves_allTablesInvExtK ist.state c ist.hAllTables
  hPerObjectSlots := storeIdleThreadOnCore_preserves_perObjectSlotsInvariant ist.state c
    ist.hAllTables.objects.1 ist.hPerObjectSlots
  hPerObjectMappings := storeIdleThreadOnCore_preserves_perObjectMappingsInvariant ist.state c
    ist.hAllTables.objects.1 ist.hPerObjectMappings
  hLifecycleConsistent := storeIdleThreadOnCore_preserves_bookkeepingAgreesUnbounded
    ist.state c ist.hAllTables ist.hLifecycleConsistent

/-- **v0.35.68** (the derivation, pinned): the boot's idle install *is* the
    kernel model's store on the intermediate state's `state`.  Definitional —
    and decisive: a second body here, however faithfully it mirrored the
    kernel model's, would not be `rfl` to it. -/
theorem storeIdleThread_state (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (storeIdleThread ist c).state = storeIdleThreadOnCore ist.state c := rfl

/-- **WS-RR RR5.11** (frame): the store writes no scheduler field — no run
    queue, no queue ends, no current slot, no domain. -/
theorem storeIdleThread_scheduler (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (storeIdleThread ist c).state.scheduler = ist.state.scheduler :=
  storeIdleThreadOnCore_scheduler ist.state c

/-- **WS-RR RR5.11** (frame): the store writes no core's *current* slot. -/
theorem storeIdleThread_currentOnCore (ist : IntermediateState)
    (c c' : SeLe4n.Kernel.Concurrency.CoreId) :
    (storeIdleThread ist c).state.scheduler.currentOnCore c' =
      ist.state.scheduler.currentOnCore c' :=
  storeIdleThreadOnCore_currentOnCore ist.state c c'

/-- **WS-RR RR5.11** (frame): the store writes no core's active domain. -/
theorem storeIdleThread_activeDomainOnCore (ist : IntermediateState)
    (c c' : SeLe4n.Kernel.Concurrency.CoreId) :
    (storeIdleThread ist c).state.scheduler.activeDomainOnCore c' =
      ist.state.scheduler.activeDomainOnCore c' :=
  storeIdleThreadOnCore_activeDomainOnCore ist.state c c'

/-- **WS-RR RR5.11** (frame): the store frames the machine state. -/
theorem storeIdleThread_machine (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (storeIdleThread ist c).state.machine = ist.state.machine :=
  storeIdleThreadOnCore_machine ist.state c

/-- **WS-RR RR5.11**: after the store, core `c`'s idle slot holds the idle TCB —
    the analogue of `installIdleThread_objects_self`. -/
theorem storeIdleThread_objects_self (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (storeIdleThread ist c).state.objects[(idleThreadId c).toObjId]? =
      some (KernelObject.tcb (readyIdleThread c)) :=
  storeIdleThreadOnCore_objects_self ist.state c ist.hAllTables.objects.1

/-- **WS-RR RR5.11**: the store frames the object-store slot of any *distinct*
    ObjId — the analogue of `installIdleThread_objects_ne`. -/
theorem storeIdleThread_objects_ne (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) (oid : SeLe4n.ObjId)
    (h : (idleThreadId c).toObjId ≠ oid) :
    (storeIdleThread ist c).state.objects[oid]? = ist.state.objects[oid]? :=
  storeIdleThreadOnCore_objects_ne ist.state c oid ist.hAllTables.objects.1 h

/-- **WS-RR RR5.11** (fold frame): folding `storeIdleThread` writes no scheduler
    field, at any length — every run queue, current slot and domain of the
    fold's result is the start's. -/
theorem foldl_storeIdleThread_scheduler
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState) :
    (L.foldl storeIdleThread ist).state.scheduler = ist.state.scheduler := by
  induction L generalizing ist with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (storeIdleThread ist x)]
    exact storeIdleThread_scheduler ist x

/-- **WS-RR RR5.11** (fold frame): the fold writes no core's current slot. -/
theorem foldl_storeIdleThread_currentOnCore
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (L.foldl storeIdleThread ist).state.scheduler.currentOnCore c =
      ist.state.scheduler.currentOnCore c := by
  rw [foldl_storeIdleThread_scheduler]

/-- **WS-RR RR5.11** (fold frame): the fold writes no core's active domain. -/
theorem foldl_storeIdleThread_activeDomainOnCore
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (L.foldl storeIdleThread ist).state.scheduler.activeDomainOnCore c =
      ist.state.scheduler.activeDomainOnCore c := by
  rw [foldl_storeIdleThread_scheduler]

/-- **WS-RR RR5.11** (fold frame): the fold frames the machine state. -/
theorem foldl_storeIdleThread_machine
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState) :
    (L.foldl storeIdleThread ist).state.machine = ist.state.machine := by
  induction L generalizing ist with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (storeIdleThread ist x)]
    exact storeIdleThread_machine ist x

/-- **WS-RR RR5.11** (fold frame): the fold frames any `ObjId` distinct from
    every idle slot it touches.  This is what shows the store is purely additive
    over the platform's own objects. -/
theorem foldl_storeIdleThread_objects_frame_of_not_idle
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (oid : SeLe4n.ObjId) (h : ∀ c' ∈ L, (idleThreadId c').toObjId ≠ oid) :
    (L.foldl storeIdleThread ist).state.objects[oid]? = ist.state.objects[oid]? := by
  induction L generalizing ist with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (storeIdleThread ist x) (fun c' hc' => h c' (List.mem_cons.mpr (Or.inr hc')))]
    exact storeIdleThread_objects_ne ist x oid (h x (List.mem_cons.mpr (Or.inl rfl)))

/-- **WS-RR RR5.11** (fold frame): the fold frames core `c`'s idle object slot
    when no step targets `c`. -/
theorem foldl_storeIdleThread_objects_frame
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) (h : ∀ c' ∈ L, c' ≠ c) :
    (L.foldl storeIdleThread ist).state.objects[(idleThreadId c).toObjId]? =
      ist.state.objects[(idleThreadId c).toObjId]? :=
  foldl_storeIdleThread_objects_frame_of_not_idle L ist _
    fun c' hc' => idleThreadId_toObjId_ne (h c' hc')

/-- **WS-RR RR8.16** (the fold at an arbitrary key): every object the fold's store
    holds is either the pre-fold store's object at that key or one of the idle TCBs
    the fold installs — a case analysis over one key, asserting nothing about
    *which* core's idle thread a matching key belongs to. -/
theorem foldl_storeIdleThread_objects_cases
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (oid : SeLe4n.ObjId) (obj : KernelObject)
    (h : (L.foldl storeIdleThread ist).state.objects[oid]? = some obj) :
    ist.state.objects[oid]? = some obj ∨
      ∃ c ∈ L, obj = KernelObject.tcb (readyIdleThread c) := by
  induction L generalizing ist with
  | nil => exact Or.inl h
  | cons x xs ih =>
    simp only [List.foldl_cons] at h
    rcases ih (storeIdleThread ist x) h with hStep | ⟨c, hc, hEq⟩
    · by_cases hKey : (idleThreadId x).toObjId = oid
      · subst hKey
        rw [storeIdleThread_objects_self ist x] at hStep
        exact Or.inr ⟨x, List.mem_cons_self .., by injection hStep with hStep; exact hStep.symm⟩
      · rw [storeIdleThread_objects_ne ist x oid hKey] at hStep
        exact Or.inl hStep
    · exact Or.inr ⟨c, List.mem_cons.mpr (Or.inr hc), hEq⟩

/-- **WS-RR RR5.11** (the fold's payoff, mirroring
    `foldl_installIdleThread_installs`): folding `storeIdleThread` over a list
    containing `c` leaves core `c`'s ready idle TCB in the object store.  The
    last step targeting `c` writes it; every later step targets another core and
    frames it. -/
theorem foldl_storeIdleThread_installs
    (c : SeLe4n.Kernel.Concurrency.CoreId) (L : List SeLe4n.Kernel.Concurrency.CoreId)
    (ist : IntermediateState) (hc : c ∈ L) :
    (L.foldl storeIdleThread ist).state.objects[(idleThreadId c).toObjId]? =
      some (KernelObject.tcb (readyIdleThread c)) := by
  induction L generalizing ist with
  | nil => exact (List.not_mem_nil hc).elim
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hxs : c ∈ xs
    · exact ih (storeIdleThread ist x) hxs
    · have hxc : c = x := by
        rcases List.mem_cons.mp hc with h | h
        · exact h
        · exact (hxs h).elim
      subst hxc
      rw [foldl_storeIdleThread_objects_frame xs (storeIdleThread ist c) c
        (fun c' hc' heq => hxs (heq ▸ hc'))]
      exact storeIdleThread_objects_self ist c

-- ============================================================================
-- WS-RR RR5.13: the checked boot entry that stores per-core idle threads
-- ============================================================================

/-- **WS-RR RR5.13**: the production boot entry — `bootFromPlatformChecked`
    followed by a per-core idle store on every core in `allCores`.

    **A thin composition, deliberately.**  The alternative was to mutate
    `bootFromPlatformChecked`'s own base from `bootFromPlatform config` to the
    idle-installing variant.  That would have broken the six results that
    characterize the checked boot in terms of `bootFromPlatform config`
    (`_eq_bootFromPlatform`, `_admits_bootVSpace`,
    `_ok_implies_machineConfigWellFormed`, `_ok_implies_physicalAddressWidth_bound`,
    `_ok_interruptsEnabled`, `_rejects_invalid`) — either failing to compile or,
    worse, continuing to compile while no longer covering the live path.  As a
    composition they stay true verbatim and this entry's own chain is *derived*
    from them (`bootFromPlatformCheckedWithIdleThreads_map_ok` and the results
    below), which is what let RR5.13 and RR5.14 land as separate cuts.

    **One validation path, not two.**  Every well-formedness decision is
    `bootFromPlatformChecked`'s; this entry adds no check of its own and rejects
    exactly what that one rejects
    (`bootFromPlatformCheckedWithIdleThreads_rejects_invalid`).  A second
    `PlatformConfig` validator would be the `trap.rs` two-classifiers defect in
    miniature. -/
def bootFromPlatformCheckedWithIdleThreads (config : PlatformConfig) :
    Except String IntermediateState :=
  (bootFromPlatformChecked config).map fun ist =>
    SeLe4n.Kernel.Concurrency.allCores.foldl storeIdleThread ist

/-- **WS-ZA ZA4.5**: the boot error for a core list naming a core twice.  A
    declared core list is the platform's topology; one naming a core twice is
    a malformed binding, refused rather than silently collapsed. -/
def duplicateBootCoreError : String :=
  "boot: the declared core list names a core twice"

/-- **PR #889 review round 15**: the boot error for a configured thread pinned
    to a core the platform does not declare. -/
def undeclaredAffinityBootError : String :=
  "boot: a configured TCB's cpuAffinity names a core the platform does not " ++
  "declare (PR #889 review round 15)"

/-- **PR #889 review round 15**: does this TCB's `cpuAffinity` name a core the
    platform **declares**?

    `cpuAffinity = none` is fine: `determineTargetCore` routes such a thread to
    `bootCoreId`, which every binding declares (`coreCount ≥ 1`).  A `some c`
    with `c` outside the declared list is not: nothing rejects it today, the
    boot succeeds, and the first `tcbResume`/wake reads the affinity through
    `determineTargetCore` and enqueues the thread on a PE that does not exist —
    reporting success, possibly firing an SGI at it, and stranding the thread
    permanently.

    Destructured like `bootSafeTcbCheck`, so a new TCB field must be classified
    rather than silently ignored (the round-8 arity discipline). -/
def tcbAffinityDeclared (cores : List SeLe4n.Kernel.Concurrency.CoreId) (tcb : TCB) : Bool :=
  match tcb with
  | ⟨_tid, _priority, _domain, _spaceCells, _spaceLinks, _ipcBuffer, _ipcObjectCode, _threadState,
     _timeSlice, _deadline, _queuePrev, _queuePPrev, _queueNext, _pendingMessage,
     _registerContext, _boundNotification, _scBindingScCode, _scBindingOwnerCode, _timeoutBudget,
     _maxControlledPriority, _pipBoost, _timedOut, _cpuAffinity, _replyObject,
     _pendingReceiveReply, _faultKind, _faultFlag, _faultWord0, _faultWord1, _faultLookup,
     _faultIp, _faultSp, _faultLr, _faultSpsr, _faultX0, _faultX1, _faultX2, _faultX3,
     _faultX4, _faultX5, _faultX6, _faultX7, _fpContext, _ntfnPrevCode, _ntfnNextCode,
     _runCoreCode, _runPrio, _runPrevCode, _runNextCode, _runBucketPrevCode, _runBucketNextCode,
     _replyWaiterPrevCode, _replyWaiterNextCode, _replyWaitersHeadCode, _replyWaitersCount, _ipcStateCode,
     _ipcBadge, _ipcBadged, _ipcCanGrant, _ipcFaultSend,
     -- The space slots' spare records are no slot's capability (`SpareCells`).
     _spaceSpare,
     -- The taint words name no object.
     _taintTag0, _taintTag1, _taintTag2, _taintTag3, _taintTag4, _taintTag5, _taintTag6, _taintTag7, _taintCount, _taintSaturated, _yieldToCode,
     -- The grant-reply bit of a blocked sender names no object.
     _ipcCanGrantReply⟩ =>
    match tcb.cpuAffinity with
    | some c => cores.contains c
    | none   => true

@[simp] theorem tcbAffinityDeclared_def
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (tcb : TCB) :
    tcbAffinityDeclared cores tcb =
      (match tcb.cpuAffinity with
       | some c => cores.contains c
       | none   => true) := rfl

/-- **PR #889 review round 15**: only a TCB carries an affinity; every other
    kernel object is declared-core-agnostic. -/
def objectAffinityDeclared
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (obj : KernelObject) : Bool :=
  match obj with
  | .tcb tcb => tcbAffinityDeclared cores tcb
  | _ => true

/-- **PR #889 review round 15**: every configured TCB is pinned to a core the
    platform declares, or to none at all. -/
def bootAffinitiesDeclared
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig) : Bool :=
  config.initialObjects.all fun entry => objectAffinityDeclared cores entry.obj

/-- **PR #889 review round 15**: on the model's full core list the check is
    vacuous — every `CoreId` is a member of `allCores`. -/
@[simp] theorem bootAffinitiesDeclared_allCores (config : PlatformConfig) :
    bootAffinitiesDeclared SeLe4n.Kernel.Concurrency.allCores config = true := by
  unfold bootAffinitiesDeclared
  apply List.all_eq_true.mpr
  intro entry _
  unfold objectAffinityDeclared
  cases entry.obj with
  | tcb tcb =>
    simp only [tcbAffinityDeclared_def]
    cases hAff : tcb.cpuAffinity with
    | none => rfl
    | some c =>
      simp [SeLe4n.Kernel.Concurrency.mem_allCores c]
  | _ => rfl

-- ============================================================================
-- WS-BP BP7.10 — the boot's gates that do not read memory extents
-- ============================================================================

/-- **WS-BP BP7.10**: an untyped with its physical extent forgotten — every
    other field (the carve state, the children, the parent, the device flag)
    kept. -/
def untypedWithoutExtent (ut : UntypedObject) : UntypedObject :=
  { ut with regionBase := SeLe4n.PAddr.ofNat 0, regionSize := 0 }

/-- **WS-BP BP7.10**: a kernel object with its untyped extent forgotten, and
    every other object unchanged. -/
def objectWithoutUntypedExtent : KernelObject → KernelObject
  | .untyped ut => .untyped (untypedWithoutExtent ut)
  | obj => obj

theorem objectWithoutUntypedExtent_eq_cnode {obj : KernelObject} {cn : CNode}
    (h : objectWithoutUntypedExtent obj = .cnode cn) : obj = .cnode cn := by
  cases obj <;> first | exact h | cases h

theorem objectWithoutUntypedExtent_eq_vspaceRoot {obj : KernelObject} {vs : VSpaceRoot}
    (h : objectWithoutUntypedExtent obj = .vspaceRoot vs) : obj = .vspaceRoot vs := by
  cases obj <;> first | exact h | cases h

/-- **WS-BP BP7.10**: a boot entry with its untyped extent forgotten. -/
def ObjectEntry.withoutUntypedExtent (e : ObjectEntry) : ObjectEntry where
  id := e.id
  obj := objectWithoutUntypedExtent e.obj
  hSlots := fun cn h => e.hSlots cn (objectWithoutUntypedExtent_eq_cnode h)
  hMappings := fun vs h => e.hMappings vs (objectWithoutUntypedExtent_eq_vspaceRoot h)

/-- **WS-BP BP7.10**: a configuration with every untyped's extent and the
memory map forgotten (and, WS-SX SX5.1, the root server's pages; WS-SX
SX53.1, the labels' memory partitions).

What it is for: every gate of the checked boot but four reads a configuration
only through this projection — the object ids, kinds and non-extent fields,
the IRQ table, the boot root, the PE count and the address width.  The four
that read what it forgets are the untyped placement (`untypedPlacementRespected`),
the root server's memory placement (`rootServerMemoryPlaced`), the boot
untypeds' labels (`bootUntypedsLabelled`) and the machine
configuration's own well-formedness.  So a deployment whose
untyped extents and memory map are read off a board's account passes every
other gate on every account exactly when it passes them on one — which is how
the RPi5 deployment's gates, decided by evaluation on the five RAM variants,
hold at every first-gigabyte top the firmware may report (WS-BP BP7.10,
`rpi5BoundPlatformConfigAt_withoutExtents`). -/
def PlatformConfig.withoutExtents (c : PlatformConfig) : PlatformConfig :=
  { c with
    initialObjects := c.initialObjects.map ObjectEntry.withoutUntypedExtent
    machineConfig := { c.machineConfig with memoryMap := [] }
    memoryPartitions := []
    rootServer := c.rootServer.map RootServerReservation.withoutMemory }

@[simp] theorem ObjectEntry.withoutUntypedExtent_id (e : ObjectEntry) :
    e.withoutUntypedExtent.id = e.id := rfl

@[simp] theorem ObjectEntry.withoutUntypedExtent_obj (e : ObjectEntry) :
    e.withoutUntypedExtent.obj = objectWithoutUntypedExtent e.obj := rfl

private theorem all_withoutUntypedExtent {f : ObjectEntry → Bool} (objs : List ObjectEntry)
    (hf : ∀ e, f e.withoutUntypedExtent = f e) :
    (objs.map ObjectEntry.withoutUntypedExtent).all f = objs.all f := by
  rw [List.all_map]
  congr 1
  funext e
  exact hf e

theorem objectIdsUnique_withoutExtents (c : PlatformConfig) :
    objectIdsUnique c.withoutExtents.initialObjects = objectIdsUnique c.initialObjects := by
  unfold objectIdsUnique PlatformConfig.withoutExtents
  simp only [List.map_map]
  rfl

theorem idleSlotsReserved_withoutExtents (c : PlatformConfig) :
    idleSlotsReserved c.withoutExtents = idleSlotsReserved c := by
  unfold idleSlotsReserved PlatformConfig.withoutExtents
  simp only
  rw [all_withoutUntypedExtent]
  intro e
  simp only [ObjectEntry.withoutUntypedExtent_id, ObjectEntry.withoutUntypedExtent_obj]
  cases e.obj <;> rfl

theorem embeddedIdentitiesMatchSlots_withoutExtents (c : PlatformConfig) :
    embeddedIdentitiesMatchSlots c.withoutExtents = embeddedIdentitiesMatchSlots c := by
  unfold embeddedIdentitiesMatchSlots tcbIdentitiesMatchSlots schedContextIdentitiesMatchSlots
    replyIdentitiesMatchSlots PlatformConfig.withoutExtents
  simp only
  rw [all_withoutUntypedExtent, all_withoutUntypedExtent, all_withoutUntypedExtent] <;>
    (intro e
     simp only [ObjectEntry.withoutUntypedExtent_id, ObjectEntry.withoutUntypedExtent_obj]
     cases e.obj <;> rfl)

theorem objectBudgetRespected_withoutExtents (c : PlatformConfig) :
    objectBudgetRespected c.withoutExtents = objectBudgetRespected c := by
  unfold objectBudgetRespected PlatformConfig.withoutExtents
  simp only [List.length_map]

theorem configuredRootTableBases_withoutExtents (c : PlatformConfig) :
    configuredRootTableBases c.withoutExtents = configuredRootTableBases c := by
  unfold configuredRootTableBases PlatformConfig.withoutExtents
  simp only [List.filterMap_map]
  congr 1
  funext e
  simp only [Function.comp_apply, ObjectEntry.withoutUntypedExtent_obj]
  cases e.obj <;> rfl

theorem bootRootTablesPlaced_withoutExtents (c : PlatformConfig) :
    bootRootTablesPlaced c.withoutExtents = bootRootTablesPlaced c := by
  unfold bootRootTablesPlaced
  rw [configuredRootTableBases_withoutExtents]
  rfl

theorem bootEntryCapabilities_withoutUntypedExtent (e : ObjectEntry) :
    bootEntryCapabilities e.withoutUntypedExtent = bootEntryCapabilities e := by
  unfold bootEntryCapabilities
  simp only [ObjectEntry.withoutUntypedExtent_obj]
  cases e.obj <;> rfl

theorem untypedCapabilitiesUnique_withoutExtents (c : PlatformConfig) :
    untypedCapabilitiesUnique c.withoutExtents = untypedCapabilitiesUnique c := by
  unfold untypedCapabilitiesUnique PlatformConfig.withoutExtents
  simp only
  rw [List.flatMap_map]
  simp only [bootEntryCapabilities_withoutUntypedExtent]
  rw [all_withoutUntypedExtent]
  intro e
  simp only [ObjectEntry.withoutUntypedExtent_id, ObjectEntry.withoutUntypedExtent_obj]
  cases e.obj <;> rfl

theorem bootCapabilitiesNameInstalledObjects_withoutExtents (c : PlatformConfig) :
    bootCapabilitiesNameInstalledObjects c.withoutExtents =
      bootCapabilitiesNameInstalledObjects c := by
  unfold bootCapabilitiesNameInstalledObjects PlatformConfig.withoutExtents
  simp only [List.flatMap_map, bootEntryCapabilities_withoutUntypedExtent, List.any_map,
    Function.comp_def, ObjectEntry.withoutUntypedExtent_id]

theorem bootCapabilitiesNameObjectsOfTheirKind_withoutExtents (c : PlatformConfig) :
    bootCapabilitiesNameObjectsOfTheirKind c.withoutExtents =
      bootCapabilitiesNameObjectsOfTheirKind c := by
  have hT : ∀ e : ObjectEntry, e.withoutUntypedExtent.obj.objectType = e.obj.objectType := by
    intro e; simp only [ObjectEntry.withoutUntypedExtent_obj]
    cases e.obj <;> rfl
  unfold bootCapabilitiesNameObjectsOfTheirKind bootCapTargetKindInstalled
    PlatformConfig.withoutExtents
  simp only [List.flatMap_map, bootEntryCapabilities_withoutUntypedExtent, List.any_map,
    Function.comp_def, ObjectEntry.withoutUntypedExtent_id, hT]

theorem bootCapabilitiesHaveCNodeGeometry_withoutExtents (c : PlatformConfig) :
    bootCapabilitiesHaveCNodeGeometry c.withoutExtents =
      bootCapabilitiesHaveCNodeGeometry c := by
  have hF : ∀ (g : Nat) (o : SeLe4n.ObjId) (e : ObjectEntry),
      bootEntryRadixFits g o e.withoutUntypedExtent = bootEntryRadixFits g o e := by
    intro g o e
    unfold bootEntryRadixFits
    simp only [ObjectEntry.withoutUntypedExtent_obj, ObjectEntry.withoutUntypedExtent_id]
    cases e.obj <;> rfl
  unfold bootCapabilitiesHaveCNodeGeometry bootCapGeometryHolds PlatformConfig.withoutExtents
  simp only [List.flatMap_map, bootEntryCapabilities_withoutUntypedExtent, List.all_map,
    Function.comp_def, hF]

theorem bootIssuesNoInterruptHandler_withoutExtents (c : PlatformConfig) :
    bootIssuesNoInterruptHandler c.withoutExtents = bootIssuesNoInterruptHandler c := by
  unfold bootIssuesNoInterruptHandler PlatformConfig.withoutExtents
  simp only [List.flatMap_map, bootEntryCapabilities_withoutUntypedExtent]

theorem irqNodeIdsReserved_withoutExtents (c : PlatformConfig) :
    irqNodeIdsReserved c.withoutExtents = irqNodeIdsReserved c := by
  unfold irqNodeIdsReserved PlatformConfig.withoutExtents
  simp only [List.all_map, Function.comp_def, ObjectEntry.withoutUntypedExtent_id]

theorem bootNotificationBindingsReciprocal_withoutExtents (c : PlatformConfig) :
    bootNotificationBindingsReciprocal c.withoutExtents =
      bootNotificationBindingsReciprocal c := by
  have hCodes : ∀ o : KernelObject, (objectWithoutUntypedExtent o).bindingCodes = o.bindingCodes :=
    fun o => by cases o <;> rfl
  unfold bootNotificationBindingsReciprocal bootBindingNamedBack PlatformConfig.withoutExtents
  simp only [List.all_map, List.any_map, Function.comp_def, ObjectEntry.withoutUntypedExtent_id,
    ObjectEntry.withoutUntypedExtent_obj, hCodes]

theorem declaredCoreCountInRange_withoutExtents (c : PlatformConfig) :
    declaredCoreCountInRange c.withoutExtents = declaredCoreCountInRange c := rfl

theorem bootSafe_withoutExtents (c : PlatformConfig) :
    c.withoutExtents.initialObjects.all (fun entry => bootSafeObjectCheck entry.obj) =
      c.initialObjects.all (fun entry => bootSafeObjectCheck entry.obj) := by
  unfold PlatformConfig.withoutExtents
  simp only
  rw [all_withoutUntypedExtent]
  intro e
  simp only [ObjectEntry.withoutUntypedExtent_obj]
  cases e.obj <;> rfl

theorem bootVSpaceAsidsDistinct_withoutExtents (c : PlatformConfig) :
    bootVSpaceAsidsDistinct c.withoutExtents = bootVSpaceAsidsDistinct c := by
  unfold bootVSpaceAsidsDistinct bootVSpaceAsids PlatformConfig.withoutExtents
  simp only [List.filterMap_map]
  have : (bootEntryAsid? ∘ ObjectEntry.withoutUntypedExtent) = bootEntryAsid? := by
    funext e
    simp only [Function.comp_apply]
    unfold bootEntryAsid?
    simp only [ObjectEntry.withoutUntypedExtent_obj]
    cases e.obj <;> rfl
  rw [this]

theorem bootVSpaceRootObjIdDistinct_withoutExtents (c : PlatformConfig) :
    bootVSpaceRootObjIdDistinct c.withoutExtents = bootVSpaceRootObjIdDistinct c := by
  unfold bootVSpaceRootObjIdDistinct PlatformConfig.withoutExtents
  simp only [List.any_map]
  rfl

theorem bootVSpaceRootObjIdNonSentinel_withoutExtents (c : PlatformConfig) :
    bootVSpaceRootObjIdNonSentinel c.withoutExtents = bootVSpaceRootObjIdNonSentinel c := rfl

theorem bootVSpaceRootSafe_withoutExtents (c : PlatformConfig) :
    bootVSpaceRootSafe c.withoutExtents = bootVSpaceRootSafe c := rfl

theorem bootAffinitiesDeclared_withoutExtents (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (c : PlatformConfig) :
    bootAffinitiesDeclared cores c.withoutExtents = bootAffinitiesDeclared cores c := by
  unfold bootAffinitiesDeclared PlatformConfig.withoutExtents
  simp only
  rw [all_withoutUntypedExtent]
  intro e
  simp only [ObjectEntry.withoutUntypedExtent_obj]
  cases e.obj <;> rfl

theorem physicalAddressWidth_withoutExtents (c : PlatformConfig) :
    c.withoutExtents.machineConfig.physicalAddressWidth = c.machineConfig.physicalAddressWidth :=
  rfl

theorem configuredObject?_withoutExtents (c : PlatformConfig) (id : SeLe4n.ObjId) :
    c.withoutExtents.configuredObject? id =
      (c.configuredObject? id).map objectWithoutUntypedExtent := by
  unfold PlatformConfig.configuredObject? PlatformConfig.withoutExtents
  simp only [List.find?_map, Option.map_map]
  rfl

theorem rootServerTaskPlaced_withoutExtents (c : PlatformConfig) (r : RootServerReservation) :
    rootServerTaskPlaced c.withoutExtents r.withoutMemory = rootServerTaskPlaced c r := by
  unfold rootServerTaskPlaced
  rw [configuredObject?_withoutExtents]
  change (match (c.configuredObject? r.thread.toObjId).map objectWithoutUntypedExtent with
    | some (.tcb t) => _ | _ => _) = _
  rcases c.configuredObject? r.thread.toObjId with _ | o
  · rfl
  · cases o with
    | tcb t =>
      simp only [Option.map, objectWithoutUntypedExtent]
      rw [configuredObject?_withoutExtents, configuredObject?_withoutExtents]
      congr 1
      congr 1
      · rcases c.configuredObject? t.cspaceRoot with _ | o
        · rfl
        · cases o <;> rfl
      · rcases c.configuredObject? t.vspaceRoot with _ | o
        · rfl
        · cases o <;> rfl
    | _ => rfl

theorem rootServerIdsFresh_withoutExtents (c : PlatformConfig) (r : RootServerReservation) :
    rootServerIdsFresh c.withoutExtents r.withoutMemory = rootServerIdsFresh c r := by
  unfold rootServerIdsFresh PlatformConfig.withoutExtents
  simp only [List.all_map]
  rfl

/-- **WS-SX SX5.1**: the root server's placement transfers along the projection,
    given its memory placement — its thread, ids and buffer address are read
    only through it. -/
theorem rootServerPlaced_of_withoutExtents (c c' : PlatformConfig)
    (hEq : c.withoutExtents = c'.withoutExtents) (hWf : rootServerPlaced c' = true)
    (hMem : c.rootServer.all (rootServerMemoryPlaced c) = true) :
    rootServerPlaced c = true := by
  have hR := congrArg PlatformConfig.rootServer hEq
  simp only [PlatformConfig.withoutExtents] at hR
  unfold rootServerPlaced at hWf ⊢
  cases hc : c.rootServer with
  | none => rfl
  | some r =>
    cases hc' : c'.rootServer with
    | none => rw [hc, hc'] at hR; cases hR
    | some r' =>
      rw [hc, hc'] at hR
      have hrr : r.withoutMemory = r'.withoutMemory := Option.some.inj hR
      rw [hc'] at hWf
      rw [hc] at hMem
      simp only [Option.all_some] at hMem
      simp only [Bool.and_eq_true] at hWf ⊢
      obtain ⟨⟨⟨_, hT⟩, hI⟩, hV⟩ := hWf
      refine ⟨⟨⟨hMem, ?_⟩, ?_⟩, ?_⟩
      · rw [← rootServerTaskPlaced_withoutExtents, hEq, hrr, rootServerTaskPlaced_withoutExtents]
        exact hT
      · rw [← rootServerIdsFresh_withoutExtents, hEq, hrr, rootServerIdsFresh_withoutExtents]
        exact hI
      · have : rootServerVAddrPlaced r = rootServerVAddrPlaced r.withoutMemory := rfl
        rw [this, hrr]
        exact hV

/-- **WS-BP BP7.10**: well-formedness transfers along the projection, given the
    two conjuncts it forgets — so a configuration agreeing with a well-formed
    one on everything but its extents is well-formed exactly when its own
    untypeds and (WS-SX SX5.1) its root server's pages, which lie in that RAM,
    are placed. -/
theorem objIdRangesPlaced_withoutExtents (c : PlatformConfig) :
    objIdRangesPlaced c.withoutExtents = objIdRangesPlaced c := by
  unfold objIdRangesPlaced bootObjIdsIndexed labelledBootObjIds PlatformConfig.withoutExtents
  cases c.rootServer <;>
    simp only [List.map_map, Function.comp_def, ObjectEntry.withoutUntypedExtent_id,
      Option.map_some, Option.map_none, RootServerReservation.withoutMemory,
      RootServerReservation.objId]

/-- WS-SX SX53.2 part 8: dropping the extents changes no pool object. -/
theorem bootPoolPairs_withoutExtents (objs : List ObjectEntry) :
    bootPoolPairs (objs.map ObjectEntry.withoutUntypedExtent) = bootPoolPairs objs := by
  unfold bootPoolPairs
  rw [List.filterMap_map]
  congr 1
  funext e
  show bootEntryPool? e.withoutUntypedExtent = bootEntryPool? e
  unfold bootEntryPool?
  rw [ObjectEntry.withoutUntypedExtent_obj, ObjectEntry.withoutUntypedExtent_id]
  cases e.obj <;> rfl

/-- ...and no address space, so no pool's bindings. -/
theorem bootPoolEntries_withoutExtents (objs : List ObjectEntry) (k : Nat) :
    bootPoolEntries (objs.map ObjectEntry.withoutUntypedExtent) k = bootPoolEntries objs k := by
  unfold bootPoolEntries
  rw [List.foldl_map]
  congr 1
  funext acc e
  show bootEntryBind k acc e.withoutUntypedExtent = bootEntryBind k acc e
  unfold bootEntryBind
  rw [ObjectEntry.withoutUntypedExtent_obj, ObjectEntry.withoutUntypedExtent_id]
  cases e.obj <;> rfl

/-- ...so the pool check reads no extent. -/
theorem bootPoolsBound_withoutExtents (objs : List ObjectEntry) :
    bootPoolsBound (objs.map ObjectEntry.withoutUntypedExtent) = bootPoolsBound objs := by
  unfold bootPoolsBound
  rw [List.all_map]
  congr 1
  funext e
  show bootPoolBindsConfigured _ e.withoutUntypedExtent.obj = bootPoolBindsConfigured objs e.obj
  rw [ObjectEntry.withoutUntypedExtent_obj]
  cases e.obj <;> simp only [objectWithoutUntypedExtent, bootPoolBindsConfigured,
    bootPoolEntries_withoutExtents]

/-- ...and a configuration's boot pools commute with dropping the extents:
    a pool object carries no extent, and its bindings read none. -/
theorem withBootAsidPools_withoutExtents (objs : List ObjectEntry)
    (pools : List (Nat × SeLe4n.ObjId)) :
    (withBootAsidPools objs pools).map ObjectEntry.withoutUntypedExtent =
      withBootAsidPools (objs.map ObjectEntry.withoutUntypedExtent) pools := by
  unfold withBootAsidPools
  rw [List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  have hEq : ∀ a b : ObjectEntry, a.id = b.id → a.obj = b.obj → a = b := by
    intro a b h₁ h₂; cases a; cases b; cases h₁; cases h₂; rfl
  refine hEq ((bootAsidPoolEntry objs p.1 p.2).withoutUntypedExtent) _ rfl ?_
  show KernelObject.asidPool { slot := p.1, entries := bootPoolEntries objs p.1 } =
    .asidPool
      { slot := p.1, entries := bootPoolEntries (objs.map ObjectEntry.withoutUntypedExtent) p.1 }
  rw [bootPoolEntries_withoutExtents]

/-- WS-SX SX53.2: the boot's ASID pools read no extent: a VSpace root's ASID
and a pool object are all `bootAsidsPooled` reads of an object, and dropping
the extents changes neither. -/
theorem bootAsidsPooled_withoutExtents (c : PlatformConfig) :
    bootAsidsPooled c.withoutExtents = bootAsidsPooled c := by
  have hRoot : ∀ o : KernelObject,
      bootRootAsidPooled (bootPoolPairs c.initialObjects) (objectWithoutUntypedExtent o) =
        bootRootAsidPooled (bootPoolPairs c.initialObjects) o := fun o => by cases o <;> rfl
  unfold bootAsidsPooled PlatformConfig.withoutExtents
  simp only [bootPoolPairs_withoutExtents, bootPoolsBound_withoutExtents, List.all_map,
    Function.comp_def, ObjectEntry.withoutUntypedExtent_obj, hRoot]

/-- WS-SX SX53.2 part 6: the binding-label check reads no extent: an address
    space's id and ASID and the pool objects are all it reads. -/
theorem bootRootsAsidLabelled_withoutExtents (c : PlatformConfig) :
    bootRootsAsidLabelled c.withoutExtents = bootRootsAsidLabelled c := by
  have hRoot : ∀ (id : Nat) (o : KernelObject),
      bootRootAsidLabelled c.objIdRanges (bootPoolPairs c.initialObjects) id
          (objectWithoutUntypedExtent o) =
        bootRootAsidLabelled c.objIdRanges (bootPoolPairs c.initialObjects) id o := fun _ o => by
    cases o <;> rfl
  unfold bootRootsAsidLabelled PlatformConfig.withoutExtents
  simp only [bootPoolPairs_withoutExtents, List.all_map, Function.comp_def,
    ObjectEntry.withoutUntypedExtent_obj, ObjectEntry.withoutUntypedExtent_id, hRoot]

theorem PlatformConfig.wellFormed_of_withoutExtents (c c' : PlatformConfig)
    (hEq : c.withoutExtents = c'.withoutExtents) (hWf : c'.wellFormed = true)
    (hPlace : untypedPlacementRespected c = true)
    (hRootMem : c.rootServer.all (rootServerMemoryPlaced c) = true)
    (hLabels : bootUntypedsLabelled c = true) :
    c.wellFormed = true := by
  have hRoot : rootServerPlaced c = true :=
    rootServerPlaced_of_withoutExtents c c' hEq (by
      unfold PlatformConfig.wellFormed at hWf
      simp only [Bool.and_eq_true] at hWf
      exact hWf.1.1.1.1.2) hRootMem
  have hRanges := objIdRangesPlaced_withoutExtents c
  rw [hEq, objIdRangesPlaced_withoutExtents] at hRanges
  have h7 := bootRootTablesPlaced_withoutExtents c
  rw [hEq, bootRootTablesPlaced_withoutExtents] at h7
  have h2 := objectIdsUnique_withoutExtents c
  have h3 := idleSlotsReserved_withoutExtents c
  have h4 := embeddedIdentitiesMatchSlots_withoutExtents c
  have h5 := objectBudgetRespected_withoutExtents c
  have h6 := declaredCoreCountInRange_withoutExtents c
  rw [hEq, objectIdsUnique_withoutExtents] at h2
  rw [hEq, idleSlotsReserved_withoutExtents] at h3
  rw [hEq, embeddedIdentitiesMatchSlots_withoutExtents] at h4
  rw [hEq, objectBudgetRespected_withoutExtents] at h5
  rw [hEq, declaredCoreCountInRange_withoutExtents] at h6
  have h8 := untypedCapabilitiesUnique_withoutExtents c
  rw [hEq, untypedCapabilitiesUnique_withoutExtents] at h8
  have h9 := bootCapabilitiesNameInstalledObjects_withoutExtents c
  rw [hEq, bootCapabilitiesNameInstalledObjects_withoutExtents] at h9
  have hKinds := bootCapabilitiesNameObjectsOfTheirKind_withoutExtents c
  rw [hEq, bootCapabilitiesNameObjectsOfTheirKind_withoutExtents] at hKinds
  have hRecip := bootNotificationBindingsReciprocal_withoutExtents c
  rw [hEq, bootNotificationBindingsReciprocal_withoutExtents] at hRecip
  unfold PlatformConfig.wellFormed at hWf ⊢
  simp only [Bool.and_eq_true] at hWf ⊢
  have hIfaces : bootInterfacesWellFormed c = bootInterfacesWellFormed c' := by
    have := congrArg PlatformConfig.initialInterfaces hEq
    unfold bootInterfacesWellFormed; exact this ▸ rfl
  have hLines := bootIssuesNoInterruptHandler_withoutExtents c
  rw [hEq, bootIssuesNoInterruptHandler_withoutExtents] at hLines
  have hNodes := irqNodeIdsReserved_withoutExtents c
  rw [hEq, irqNodeIdsReserved_withoutExtents] at hNodes
  have hGeo := bootCapabilitiesHaveCNodeGeometry_withoutExtents c
  rw [hEq, bootCapabilitiesHaveCNodeGeometry_withoutExtents] at hGeo
  have hAsids := bootAsidsPooled_withoutExtents c
  rw [hEq, bootAsidsPooled_withoutExtents] at hAsids
  have hBind := bootRootsAsidLabelled_withoutExtents c
  rw [hEq, bootRootsAsidLabelled_withoutExtents] at hBind
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w2, w3⟩, w4⟩, w5⟩, w6⟩, _⟩, w7⟩, w8⟩, wLines⟩, w9⟩, wKinds⟩, wRecip⟩,
    wIf⟩, wNodes⟩, wGeo⟩, _⟩, wRanges⟩, _⟩, wAsids⟩, wBind⟩ := hWf
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2 ▸ w2, h3 ▸ w3⟩, h4 ▸ w4⟩, h5 ▸ w5⟩, h6 ▸ w6⟩, hPlace⟩, h7 ▸ w7⟩,
    h8 ▸ w8⟩, hLines ▸ wLines⟩, h9 ▸ w9⟩, hKinds ▸ wKinds⟩, hRecip ▸ wRecip⟩, hIfaces ▸ wIf⟩,
    hNodes ▸ wNodes⟩, hGeo ▸ wGeo⟩, hRoot⟩, hRanges ▸ wRanges⟩, hLabels⟩, hAsids ▸ wAsids⟩,
    hBind ▸ wBind⟩

/-- PR #889 review round 3: the idle store over a **declared** core list — the
    cores a platform binding says exist (`PlatformBinding.declaredCores`), rather than
    the model's `allCores`.  A single-core binding (`SimSingleCorePlatform`,
    `coreCount = 1`) booted through the all-cores form came up with idle TCBs
    and runnable queues on three cores the binding does not have, and reserved
    their slots; the binding's topology never reached the boot.  On the full
    core count the two forms coincide definitionally
    (`bootFromPlatformCheckedWithIdleThreadsFor_allCores`), which is the RPi5
    case (`rpi5_cores_eq_allCores`), so every all-cores theorem is a theorem of
    the hardware boot.  Same validation, same rejections: the checked boot is
    the one validation path, and the fold adds none. -/
def bootFromPlatformCheckedWithIdleThreadsFor
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig) :
    Except String IntermediateState :=
  (bootFromPlatformChecked config).bind fun ist =>
    if bootAffinitiesDeclared cores config then
      if cores.Nodup then .ok (cores.foldl storeIdleThread ist)
      else .error duplicateBootCoreError
    else
      .error undeclaredAffinityBootError

/-- PR #889 review round 3: on every core the declared-list form **is** the
    all-cores form. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_allCores (config : PlatformConfig) :
    bootFromPlatformCheckedWithIdleThreadsFor SeLe4n.Kernel.Concurrency.allCores config =
      bootFromPlatformCheckedWithIdleThreads config := by
  unfold bootFromPlatformCheckedWithIdleThreadsFor bootFromPlatformCheckedWithIdleThreads
  cases bootFromPlatformChecked config with
  | error e => rfl
  | ok ist => simp [Except.bind, Except.map, bootAffinitiesDeclared_allCores,
      SeLe4n.Kernel.Concurrency.allCores_nodup]

/-- PR #889 review round 3: the declared-list form rejects exactly what the
    checked boot rejects, whatever the list. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig) (e : String)
    (h : bootFromPlatformChecked config = .error e) :
    bootFromPlatformCheckedWithIdleThreadsFor cores config = .error e := by
  unfold bootFromPlatformCheckedWithIdleThreadsFor
  rw [h]
  rfl

/-- PR #889 review round 5: on a successful checked boot the declared-list form
    is the fold over the declared cores, and nothing else. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_map_ok
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist)
    (hAff : bootAffinitiesDeclared cores config = true) (hNd : cores.Nodup) :
    bootFromPlatformCheckedWithIdleThreadsFor cores config =
      .ok (cores.foldl storeIdleThread ist) := by
  unfold bootFromPlatformCheckedWithIdleThreadsFor
  rw [h]
  simp [Except.bind, hAff, hNd]

/-- **PR #889 review round 15**: a **successful** boot's configured threads are
    all pinned to cores the platform declares, so `determineTargetCore` on any
    of them names a PE the platform has.

    Nothing rejected an undeclared affinity before: the boot succeeded, and the
    first `tcbResume` or wake enqueued the thread on a core that does not
    exist — reporting success, possibly firing an SGI at it, and stranding the
    thread permanently.  `bootSafeTcbCheck` cannot decide this: the declared
    core set is the *binding's*, and the checked boot is binding-agnostic by
    design (one validation path).  So the check lives where the core list
    arrives. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    bootAffinitiesDeclared cores config = true := by
  cases hAff : bootAffinitiesDeclared cores config with
  | true => rfl
  | false =>
    exfalso
    cases hChecked : bootFromPlatformChecked config with
    | error e =>
      rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config e hChecked] at h
      cases h
    | ok base =>
      unfold bootFromPlatformCheckedWithIdleThreadsFor at h
      rw [hChecked] at h
      simp [Except.bind, hAff] at h

/-- **WS-ZA ZA4.5**: a successful declared-list boot names each core once. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    cores.Nodup := by
  by_cases hNd : cores.Nodup
  · exact hNd
  exfalso
  cases hChecked : bootFromPlatformChecked config with
  | error e =>
    rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config e hChecked] at h
    cases h
  | ok base =>
    unfold bootFromPlatformCheckedWithIdleThreadsFor at h
    rw [hChecked] at h
    simp only [Except.bind] at h
    split at h
    · simp at h
    · cases h

/-- **PR #889 review round 15**: the contrapositive, as the refusal — a config
    pinning a thread to an undeclared core produces no state at all, so the
    caller never reaches `initialiseKernelState`. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_undeclared_affinity_refused
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (hAff : bootAffinitiesDeclared cores config = false)
    (ist : IntermediateState) :
    bootFromPlatformCheckedWithIdleThreadsFor cores config ≠ .ok ist := by
  intro h
  have hTrue := bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared cores config ist h
  rw [hAff] at hTrue
  cases hTrue

/-- PR #889 review round 3: are the labeling's **declared separation witnesses**
    installed threads of `st`?  `isInsecureDefaultContext` decides that the
    labeling separates two admissible *ids*; it cannot see whether either id is
    a thread the deployment actually creates, so a boot whose every live thread
    sits on one side of the boundary — the empty config's, whose only TCBs are
    the idle threads — was admitted with a partition that separated nothing
    running.  The boot wrapper refuses such a boot before committing anything
    (`uninstalledSeparationWitnessBootError`).  A labeling with no declared
    witness fails closed here too, though the guard has already refused it. -/
def declaredWitnessesInstalled (st : SystemState) (ctx : LabelingContext) : Bool :=
  match ctx.separatedThreads with
  | none => false
  | some (lo, hi) => (st.getTcb? lo).isSome && (st.getTcb? hi).isSome

/-- **WS-RR RR5.13**: `installBootVSpaceRoot` frames the scheduler — it writes
    the object store and the ASID pools, neither of which the scheduler reads.
    Definitional, and the missing step in
    `bootFromPlatformChecked_ok_scheduler_eq`'s boot-VSpace arm. -/
theorem installBootVSpaceRoot_scheduler
    (ist : IntermediateState) (id : SeLe4n.ObjId) (vsr : VSpaceRoot)
    (hMappings : vsr.mappings.invExt) :
    (installBootVSpaceRoot ist id vsr hMappings).state.scheduler = ist.state.scheduler := rfl

/-- **WS-RR RR5.13**: whatever a successful checked boot returns, its scheduler
    is the default one.

    Neither of the two things the checked boot adds over `bootFromPlatform`
    touches the scheduler: `installBootVSpaceRoot` writes the object store and
    the ASID pools, and `bootEnableInterruptsOp` writes `machine`.  Stated over the
    `.ok` *result* rather than over the seven well-formedness hypotheses
    `bootFromPlatformChecked_eq_bootFromPlatform` takes, because that is the form
    the idle entry's callers have: they hold a successful boot, not a proof that
    the config passes each gate. -/
theorem bootFromPlatformChecked_ok_scheduler_eq (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    ist.state.scheduler = (default : SystemState).scheduler := by
  unfold bootFromPlatformChecked at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · split at h
              · split at h
                · -- All gates pass; case on `bootVSpaceRoot`.
                  split at h
                  · -- `bootVSpaceRoot = none`: the base fold's scheduler.
                    cases h
                    rw [bootEnableInterruptsOp_scheduler_eq]
                    exact bootFromPlatform_scheduler_eq config
                  · -- `bootVSpaceRoot = some entry`: the install frames it.
                    cases h
                    rw [bootEnableInterruptsOp_scheduler_eq,
                      installBootVSpaceRoot_scheduler]
                    exact bootFromPlatform_scheduler_eq config
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **WS-RR RR5.13** (PR #889 review): what a successful checked boot **is**.

    Every gate passed — the two the results below read are the config's
    well-formedness (which now carries the idle-slot reservation) and the
    per-object boot-safety check — and the state is the interrupt-enabled image
    of the plain boot, with the boot VSpace root installed when the config
    carries one.  Stated once so the freshness and thread-state results derive
    from it instead of each re-walking the checked boot's ten gates. -/
theorem bootFromPlatformChecked_ok_shape (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    config.wellFormed = true ∧
    config.initialObjects.all (fun entry => bootSafeObjectCheck entry.obj) = true ∧
    ((config.bootVSpaceRoot = none ∧ ist = bootEnableInterruptsOp (bootFromPlatform config)) ∨
      ∃ entry, config.bootVSpaceRoot = some entry ∧
        ist = bootEnableInterruptsOp
          (installBootVSpaceRoot (bootFromPlatform config) entry.id entry.root entry.hMappings)) := by
  unfold bootFromPlatformChecked at h
  split at h
  · rename_i hWf
    split at h
    · rename_i hSafe
      split at h
      · split at h
        · split at h
          · split at h
            · split at h
              · split at h
                · split at h
                  · rename_i hNone
                    cases h
                    exact ⟨hWf, hSafe, Or.inl ⟨hNone, rfl⟩⟩
                  · rename_i entry hSome
                    cases h
                    exact ⟨hWf, hSafe, Or.inr ⟨entry, hSome, rfl⟩⟩
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-! ### The object-capacity invariant of a successful boot (PR #889 review round 18)

`objectCountBounded` is the allocation-boundary invariant the carve (`untypedRetypeObject`)
enforces, and nothing in the boot path established it: the checked boot did not
bound the object count, and the idle fold — live since WS-RR RR5.13 — adds one
entry per core on top of whatever the config brought.  The chain below derives
the count from the config, so `objectBudgetRespected` (the fifth `wellFormed`
conjunct) is what makes a successful boot bounded. -/

/-- `createObject` prepends at most one entry: an id already present leaves the
    index alone. -/
theorem createObject_objectIndex_length_le (ist : IntermediateState)
    (id : SeLe4n.ObjId) (obj : KernelObject)
    (hSlots : ∀ cn, obj = KernelObject.cnode cn → cn.slotsUnique)
    (hMappings : ∀ vs, obj = KernelObject.vspaceRoot vs → vs.mappings.invExt) :
    (Builder.createObject ist id obj hSlots hMappings).state.objectIndex.length ≤
      ist.state.objectIndex.length + 1 := by
  unfold Builder.createObject
  by_cases h : (ist.state.objects[id]?).isSome
  · simp [h]
  · simp [h]

/-- **WS-BP BP3.2**: a boot install adds at most one index entry — the ASID
    binding writes the ASID pools only. -/
theorem createBootObject_objectIndex_length_le (ist : IntermediateState) (e : ObjectEntry) :
    (createBootObject ist e).state.objectIndex.length ≤ ist.state.objectIndex.length + 1 :=
  createObject_objectIndex_length_le ist e.id e.obj e.hSlots e.hMappings

/-- Folding the config's objects adds at most one index entry each. -/
theorem foldObjects_objectIndex_length_le (objs : List ObjectEntry)
    (ist : IntermediateState) :
    (foldObjects objs ist).state.objectIndex.length ≤
      ist.state.objectIndex.length + objs.length := by
  unfold foldObjects
  induction objs generalizing ist with
  | nil => simp
  | cons entry rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      refine Nat.le_trans (ih _) ?_
      have := createBootObject_objectIndex_length_le ist entry
      omega

/-- The raw boot installs one index entry per config object at most. -/
theorem bootFromPlatform_objectIndex_length_le (config : PlatformConfig) :
    (bootFromPlatform config).state.objectIndex.length ≤ config.initialObjects.length := by
  have hEmpty : (bootInitial config).state.objectIndex = [] := default_objectIndex
  have := foldObjects_objectIndex_length_le config.initialObjects
    (bootInitial config)
  rw [hEmpty] at this
  simpa [bootFromPlatform, applyMachineConfig, foldInterfaces_objectIndex] using this

/-- Enabling interrupts touches `machine` only. -/
@[simp] theorem bootEnableInterruptsOp_objectIndex (ist : IntermediateState) :
    (bootEnableInterruptsOp ist).state.objectIndex = ist.state.objectIndex := rfl
@[simp] theorem bootEnableInterruptsOp_idPools (ist : IntermediateState) :
    (bootEnableInterruptsOp ist).state.idPools = ist.state.idPools := rfl

/-- A successful checked boot holds one entry per config object, plus at most
    the boot VSpace root. -/
theorem bootFromPlatformChecked_ok_objectIndex_length_le (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    ist.state.objectIndex.length ≤ config.initialObjects.length + 1 := by
  obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  have hBase := bootFromPlatform_objectIndex_length_le config
  rcases hShape with ⟨_, hEq⟩ | ⟨entry, _, hEq⟩
  · subst hEq; simpa using Nat.le_trans hBase (Nat.le_succ _)
  · subst hEq
    simp only [bootEnableInterruptsOp_objectIndex, installBootVSpaceRoot]
    exact Nat.le_trans (createBootObject_objectIndex_length_le _ _) (by omega)

/-- **PR #889 review round 20**: the unchecked boot installs the config's
    declared PE count.  `applyMachineConfig` is the only writer of `machine`
    on this path, and the two folds beneath it leave `machine` alone. -/
theorem bootFromPlatform_machine_declaredCoreCount (config : PlatformConfig) :
    (bootFromPlatform config).state.machine.declaredCoreCount =
    config.machineConfig.declaredCoreCount := by
  show _ = _; unfold bootFromPlatform
  rw [applyMachineConfig_declaredCoreCount]

/-- **PR #889 review round 20**: ...and the checked boot's two shapes preserve
    it — `installBootVSpaceRoot` writes the object store and the ASID table,
    `bootEnableInterruptsOp` writes one machine flag, neither touches the PE
    count. -/
theorem bootFromPlatformChecked_ok_declaredCoreCount (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    ist.state.machine.declaredCoreCount = config.machineConfig.declaredCoreCount := by
  obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  rcases hShape with ⟨_, hEq⟩ | ⟨entry, _, hEq⟩
  · subst hEq
    rw [bootEnableInterruptsOp_declaredCoreCount_eq]
    exact bootFromPlatform_machine_declaredCoreCount config
  · subst hEq
    rw [bootEnableInterruptsOp_declaredCoreCount_eq]
    show (bootFromPlatform config).state.machine.declaredCoreCount = _
    exact bootFromPlatform_machine_declaredCoreCount config

/-- WS-ZA ZA6.32: the unchecked boot installs the config's interrupt-line
    count (`applyMachineConfig`, the only writer of `machine` on this path). -/
theorem bootFromPlatform_machine_interruptLineCount (config : PlatformConfig) :
    (bootFromPlatform config).state.machine.interruptLineCount =
    config.machineConfig.interruptLineCount := by
  show _ = _; unfold bootFromPlatform
  rw [applyMachineConfig_interruptLineCount]

/-- WS-ZA ZA6.32: ...and the checked boot's two shapes preserve it. -/
theorem bootFromPlatformChecked_ok_interruptLineCount (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    ist.state.machine.interruptLineCount = config.machineConfig.interruptLineCount := by
  obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  rcases hShape with ⟨_, hEq⟩ | ⟨entry, _, hEq⟩
  · subst hEq
    rw [bootEnableInterruptsOp_interruptLineCount_eq]
    exact bootFromPlatform_machine_interruptLineCount config
  · subst hEq
    rw [bootEnableInterruptsOp_interruptLineCount_eq]
    show (bootFromPlatform config).state.machine.interruptLineCount = _
    exact bootFromPlatform_machine_interruptLineCount config

/-- The idle store adds at most one index entry: it stores one TCB. -/
theorem storeIdleThread_objectIndex_length_le (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (storeIdleThread ist c).state.objectIndex.length ≤ ist.state.objectIndex.length + 1 :=
  storeIdleThreadOnCore_objectIndex_length_le ist.state c

/-- ...so the fold adds at most one per core. -/
theorem foldl_storeIdleThread_objectIndex_length_le
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState) :
    (cores.foldl storeIdleThread ist).state.objectIndex.length ≤
      ist.state.objectIndex.length + cores.length := by
  induction cores generalizing ist with
  | nil => simp
  | cons c rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      refine Nat.le_trans (ih _) ?_
      have := storeIdleThread_objectIndex_length_le ist c
      omega

/-- **PR #889 review round 18**: a successful production boot satisfies
    `objectCountBounded`.

    The budget conjunct reserves `numCores` slots, so any core list no longer
    than the model's — every binding's, by `PlatformBinding.coreCountLe` —
    leaves the object count inside `maxObjects` (WS-UC UC2: the count is the
    object table's size, which the ghost index's length equals on every booted
    state, `bookkeepingAgrees.objectIndex_length`). -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_objectCountBounded
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState)
    (hCores : cores.length ≤ SeLe4n.Kernel.Concurrency.numCores)
    (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    objectCountBounded ist.state := by
  have hNd := bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config ist h
  unfold bootFromPlatformCheckedWithIdleThreadsFor at h
  cases hBase : bootFromPlatformChecked config with
  | error e => rw [hBase] at h; simp [Except.bind] at h
  | ok base =>
      rw [hBase] at h
      simp only [Except.bind] at h
      by_cases hAff : bootAffinitiesDeclared cores config
      · simp only [hAff, if_true, if_pos hNd] at h
        obtain ⟨hWf, _, _⟩ := bootFromPlatformChecked_ok_shape config base hBase
        have hBudget := PlatformConfig.wellFormed_objectBudgetRespected config hWf
        unfold objectBudgetRespected at hBudget
        have hBudget' : config.initialObjects.length + 1 +
            SeLe4n.Kernel.Concurrency.numCores + InterruptLineSet.capacity + rootServerPages ≤
              maxObjects := by
          simpa using decide_eq_true_eq.mp hBudget
        have hChecked := bootFromPlatformChecked_ok_objectIndex_length_le config base hBase
        have hFold := foldl_storeIdleThread_objectIndex_length_le cores base
        have hIst : ist = cores.foldl storeIdleThread base := by
          simpa using h.symm
        subst hIst
        unfold objectCountBounded
        rw [← (cores.foldl storeIdleThread base).hLifecycleConsistent.objectIndex_length
          (cores.foldl storeIdleThread base).hAllTables.objects]
        omega
      · simp [hAff] at h

/-- **A successful idle boot leaves room for the interrupt nodes and the root
server**: the budget conjunct reserves `InterruptLineSet.capacity` index entries
past the config's objects, the boot root and the idle threads, and (WS-SX SX5.1)
`rootServerPages` more, so the started boot's node install (`installIrqNodes`)
and root-server install (`installRootServer`) keep the index within
`maxObjects`. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_objectIndex_room
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState)
    (hCores : cores.length ≤ SeLe4n.Kernel.Concurrency.numCores)
    (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    ist.state.objectIndex.length + InterruptLineSet.capacity + rootServerPages ≤ maxObjects := by
  have hNd := bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config ist h
  unfold bootFromPlatformCheckedWithIdleThreadsFor at h
  cases hBase : bootFromPlatformChecked config with
  | error e => rw [hBase] at h; simp [Except.bind] at h
  | ok base =>
      rw [hBase] at h
      simp only [Except.bind] at h
      by_cases hAff : bootAffinitiesDeclared cores config
      · simp only [hAff, if_true, if_pos hNd] at h
        obtain ⟨hWf, _, _⟩ := bootFromPlatformChecked_ok_shape config base hBase
        have hBudget := PlatformConfig.wellFormed_objectBudgetRespected config hWf
        unfold objectBudgetRespected at hBudget
        have hBudget' : config.initialObjects.length + 1 +
            SeLe4n.Kernel.Concurrency.numCores + InterruptLineSet.capacity + rootServerPages ≤
              maxObjects := by
          simpa using decide_eq_true_eq.mp hBudget
        have hChecked := bootFromPlatformChecked_ok_objectIndex_length_le config base hBase
        have hFold := foldl_storeIdleThread_objectIndex_length_le cores base
        have hIst : ist = cores.foldl storeIdleThread base := by
          simpa using h.symm
        subst hIst
        omega
      · simp [hAff] at h

/-- The all-cores production boot is bounded: `allCores` has exactly `numCores`
    members, which is the headroom the budget conjunct reserves. -/
theorem bootFromPlatformCheckedWithIdleThreads_objectCountBounded (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist) :
    objectCountBounded ist.state := by
  refine bootFromPlatformCheckedWithIdleThreadsFor_objectCountBounded
    SeLe4n.Kernel.Concurrency.allCores config ist ?_ ?_
  · simp [SeLe4n.Kernel.Concurrency.allCores]
  · rw [bootFromPlatformCheckedWithIdleThreadsFor_allCores]; exact h

/-- **WS-RR RR5.13**: the composition's shape — a successful checked boot yields
    a successful idle boot whose state is the fold, and nothing else does.  Every
    result below is derived through this rather than restated. -/
theorem bootFromPlatformCheckedWithIdleThreads_map_ok (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    bootFromPlatformCheckedWithIdleThreads config =
      .ok (SeLe4n.Kernel.Concurrency.allCores.foldl storeIdleThread ist) := by
  unfold bootFromPlatformCheckedWithIdleThreads
  rw [h]
  rfl

/-- **WS-RR RR5.13**: the idle boot entry rejects exactly what the checked boot
    rejects — the "one validation path" property, machine-checked. -/
theorem bootFromPlatformCheckedWithIdleThreads_rejects_invalid (config : PlatformConfig)
    (e : String) (h : bootFromPlatformChecked config = .error e) :
    bootFromPlatformCheckedWithIdleThreads config = .error e := by
  unfold bootFromPlatformCheckedWithIdleThreads
  rw [h]
  rfl

/-- **WS-RR RR5.13**: and it succeeds exactly when the checked boot succeeds, so
    the two entries agree on *acceptance* as well as on rejection. -/
theorem bootFromPlatformCheckedWithIdleThreads_isOk_iff (config : PlatformConfig) :
    (bootFromPlatformCheckedWithIdleThreads config).toOption.isSome =
      (bootFromPlatformChecked config).toOption.isSome := by
  unfold bootFromPlatformCheckedWithIdleThreads
  cases bootFromPlatformChecked config with
  | error e => rfl
  | ok ist => simp only [Except.map, Except.toOption, Option.isSome]

/-- **WS-RR RR5.13**: the machine configuration the checked boot established
    survives the idle store — the store writes only the object store, so every `machine`-level result of
    `bootFromPlatformChecked` (interrupts enabled, the physical-address-width
    bound, machine well-formedness) transports to this entry unchanged. -/
theorem bootFromPlatformCheckedWithIdleThreads_machine (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    ∀ ist', bootFromPlatformCheckedWithIdleThreads config = .ok ist' →
      ist'.state.machine = ist.state.machine := by
  intro ist' h'
  rw [bootFromPlatformCheckedWithIdleThreads_map_ok config ist h] at h'
  injection h' with h'
  rw [← h']
  exact foldl_storeIdleThread_machine _ ist

/-- **PR #889 review round 20**: the production boot state carries the config's
    declared PE count, whichever core list the binding supplies.

    This is the link that makes `PlatformBinding.declaredCoreCountAgrees`
    operative: the boot enforces the binding's `coreCount`
    (`bootAffinitiesDeclared`, round 15), while the live affinity transition
    reads `SystemState.machine.declaredCoreCount`, because a kernel transition
    sees the machine and not the binding.  With the obligation discharged by
    every binding, the two are the same number on any state this entry
    produces. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_declaredCoreCount
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist' : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist') :
    ist'.state.machine.declaredCoreCount = config.machineConfig.declaredCoreCount := by
  unfold bootFromPlatformCheckedWithIdleThreadsFor at h
  cases hChecked : bootFromPlatformChecked config with
  | error e => rw [hChecked] at h; simp [Except.bind] at h
  | ok ist =>
      rw [hChecked] at h
      simp only [Except.bind] at h
      split at h
      · split at h
        · injection h with h
          rw [← h, foldl_storeIdleThread_machine]
          exact bootFromPlatformChecked_ok_declaredCoreCount config ist hChecked
        · cases h
      · cases h

/-- WS-ZA ZA6.32: the idle store keeps the board's interrupt-line count. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_interruptLineCount
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist' : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist') :
    ist'.state.machine.interruptLineCount = config.machineConfig.interruptLineCount := by
  unfold bootFromPlatformCheckedWithIdleThreadsFor at h
  cases hChecked : bootFromPlatformChecked config with
  | error e => rw [hChecked] at h; simp [Except.bind] at h
  | ok ist =>
      rw [hChecked] at h
      simp only [Except.bind] at h
      split at h
      · split at h
        · injection h with h
          rw [← h, foldl_storeIdleThread_machine]
          exact bootFromPlatformChecked_ok_interruptLineCount config ist hChecked
        · cases h
      · cases h

/-- **WS-RR RR5.13**: every core's current slot is still `none` after the idle
    store.  The boot dispatches nothing: each core's first scheduling point
    selects from its queue, and runs its idle thread from the selection
    fallback when the queue is empty. -/
theorem bootFromPlatformCheckedWithIdleThreads_currentAllNone (config : PlatformConfig)
    (ist' : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist')
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    ist'.state.scheduler.currentOnCore c = none := by
  unfold bootFromPlatformCheckedWithIdleThreads at h
  cases hChecked : bootFromPlatformChecked config with
  | error e => rw [hChecked] at h; simp [Except.map] at h
  | ok ist =>
      rw [hChecked] at h
      injection h with h
      rw [← h, foldl_storeIdleThread_currentOnCore,
        bootFromPlatformChecked_ok_scheduler_eq config ist hChecked]
      exact (default_state_perCoreInitialized c).1

-- ============================================================================
-- PR #889 review: every platform binding's labeling is `LabelingContextValid`
-- ============================================================================

/-- **WS-RR RR5.1** (PR #889 review): the labeling **any** platform binding
    installs is `LabelingContextValid` — thread/object coherence, its
    observability corollary and non-triviality — because the binding carries the
    `DeploymentLabeling` source and `PlatformBinding.labeling` is the
    constructor's output on it (`deploymentLabelingContext_valid`).

    This is what the boot-time guard cannot decide: `isInsecureDefaultContext`
    evaluates non-triviality alone, so a binding that stored a bare context the
    guard admits could still have labelled a thread and its own TCB object
    incompatibly, and the non-interference theorems would have stopped applying
    to that deployment without any check noticing.  Stated here, beside the
    boot, rather than in `Platform/Contract.lean`, because the validity
    predicate lives in the information-flow invariant surface that the contract
    module does not import. -/
theorem _root_.SeLe4n.Platform.PlatformBinding.labeling_valid
    (platform : Type) [SeLe4n.Platform.PlatformBinding platform] :
    LabelingContextValid (SeLe4n.Platform.PlatformBinding.labeling (platform := platform)) :=
  deploymentLabelingContext_valid _

/-- V4-A2/A4: The post-boot state preserves CDT from default. -/
theorem bootFromPlatform_cdt_eq (config : PlatformConfig) :
    (bootFromPlatform config).state.cdt =
    (default : SystemState).cdt := by
  show _ = _; unfold bootFromPlatform
  rw [applyMachineConfig_cdt_eq, foldInterfaces_cdt, foldObjects_cdt, bootInitial_state_eq]

/-- V4-A3, WS-ZA ZA5.5: the post-boot interface registry is the configured
    interfaces inserted, in order, into the default's. -/
theorem bootFromPlatform_interfaceRegistry_eq (config : PlatformConfig) :
    (bootFromPlatform config).state.interfaceRegistry =
    config.initialInterfaces.foldl (fun r spec => r.insert spec)
      (default : SystemState).interfaceRegistry := by
  show _ = _; unfold bootFromPlatform
  rw [applyMachineConfig_interfaceRegistry_eq, foldInterfaces_interfaceRegistry,
    foldObjects_interfaceRegistry, bootInitial_state_eq]

/-- V4-A7: The post-boot state preserves TLB from default. -/
theorem bootFromPlatform_tlb_eq (config : PlatformConfig) :
    (bootFromPlatform config).state.tlb =
    (default : SystemState).tlb := by
  show _ = _; unfold bootFromPlatform
  rw [applyMachineConfig_tlb_eq, foldInterfaces_tlb, foldObjects_tlb, bootInitial_state_eq]

/-- WS-SM SM7.B: The post-boot state preserves TLB-shootdown state from
    default — boot never posts a shootdown descriptor, so the post-boot
    shootdown state is the quiescent `TlbShootdownState.initial`. -/
theorem bootFromPlatform_tlbShootdown_eq (config : PlatformConfig) :
    (bootFromPlatform config).state.tlbShootdown =
    (default : SystemState).tlbShootdown := by
  show _ = _; unfold bootFromPlatform
  rw [applyMachineConfig_tlbShootdown_eq, foldInterfaces_tlbShootdown, foldObjects_tlbShootdown,
      bootInitial_state_eq]

/-- WS-SM SM7.C: after boot, every core's TLB view is the empty default —
boot never fills a TLB (it operates on page tables directly), so the
post-boot per-core TLB state is the quiescent `Vector.replicate numCores
TlbState.empty`.  Mirrors `bootFromPlatform_tlbShootdown_eq`. -/
theorem bootFromPlatform_perCoreTlb_eq (config : PlatformConfig) :
    (bootFromPlatform config).state.perCoreTlb =
    (default : SystemState).perCoreTlb := by
  show _ = _; unfold bootFromPlatform
  rw [applyMachineConfig_perCoreTlb_eq, foldInterfaces_perCoreTlb, foldObjects_perCoreTlb,
      bootInitial_state_eq]

/-- WS-SM SM7.D: after boot, every core's instruction cache is the cold default
— boot loads objects and page tables but executes no user instructions through
them, so no line is filled.  The instruction-side twin of
`bootFromPlatform_perCoreTlb_eq`. -/
theorem bootFromPlatform_perCoreICache_eq (config : PlatformConfig) :
    (bootFromPlatform config).state.perCoreICache =
    (default : SystemState).perCoreICache := by
  show _ = _; unfold bootFromPlatform
  rw [applyMachineConfig_perCoreICache_eq, foldInterfaces_perCoreICache, foldObjects_perCoreICache,
      bootInitial_state_eq]

/-- WS-SM SM7.D.1: boot owes no instruction-cache maintenance — it fills no
cache and destroys no mapping, so the emission ledger is the empty default.
(When the boot image itself becomes real memory, the *data*-side clean to the
Point of Unification lands with SM10.1 — see the SM7.D obligation registered in
`Architecture/CacheModel.lean`.) -/
theorem bootFromPlatform_pendingIcacheMaintenance_eq (config : PlatformConfig) :
    (bootFromPlatform config).state.pendingIcacheMaintenance =
    (default : SystemState).pendingIcacheMaintenance := by
  show _ = _; unfold bootFromPlatform
  rw [applyMachineConfig_pendingIcacheMaintenance_eq, foldInterfaces_pendingIcacheMaintenance, 
      foldObjects_pendingIcacheMaintenance,
      bootInitial_state_eq]

/-- WS-SM SM8.C.8: boot declassifies nothing, so the audit trail after boot is
the empty default.  The general bridge carrying `default_auditLogBounded` (the
16th `proofLayerInvariantBundle` conjunct) from the default state to any
platform-booted one. -/
theorem bootFromPlatform_declassificationAuditLog_eq (config : PlatformConfig) :
    (bootFromPlatform config).state.declassificationAuditLog =
    (default : SystemState).declassificationAuditLog := by
  show _ = _; unfold bootFromPlatform
  rw [applyMachineConfig_declassificationAuditLog_eq, foldInterfaces_declassificationAuditLog, 
      foldObjects_declassificationAuditLog,
      bootInitial_state_eq]

/-- WS-SM SM9.A.1a: boot drains nothing, so the audit epoch after boot is the
zero default.  Together with `bootFromPlatform_declassificationAuditLog_eq`
this is what makes a platform-booted trail well-formed *at its epoch* — the
0-anchored SM8.C predicate is the boot instance rather than an invariant that
happens to hold. -/
theorem bootFromPlatform_declassificationAuditEpoch_eq (config : PlatformConfig) :
    (bootFromPlatform config).state.declassificationAuditEpoch =
    (default : SystemState).declassificationAuditEpoch := by
  show _ = _; unfold bootFromPlatform
  rw [applyMachineConfig_declassificationAuditEpoch_eq, foldInterfaces_declassificationAuditEpoch, 
      foldObjects_declassificationAuditEpoch,
      bootInitial_state_eq]

/-- WS-SM SM9.B.7: boot refuses nothing, so the refusal ledger after boot is the
empty default.  The general bridge that makes "a platform-booted system has
recorded no declassification attempt" a fact about *any* configuration rather
than only about the default state — which is what a monitor's first read
depends on to distinguish a quiet system from an unexamined one. -/
theorem bootFromPlatform_declassificationRefusals_eq (config : PlatformConfig) :
    (bootFromPlatform config).state.declassificationRefusals =
    (default : SystemState).declassificationRefusals := by
  show _ = _; unfold bootFromPlatform
  rw [applyMachineConfig_declassificationRefusals_eq, foldInterfaces_declassificationRefusals, 
      foldObjects_declassificationRefusals,
      bootInitial_state_eq]

/-- AH2-F: After boot, machine config-set fields come from `config.machineConfig`.
    This replaces the pre-AH2 `bootFromPlatform_machine_eq` which stated the
    machine state was always default — that is no longer true since `bootFromPlatform`
    now integrates `applyMachineConfig`. -/
theorem bootFromPlatform_machine_physicalAddressWidth (config : PlatformConfig) :
    (bootFromPlatform config).state.machine.physicalAddressWidth =
    config.machineConfig.physicalAddressWidth := by
  show _ = _; unfold bootFromPlatform
  rw [applyMachineConfig_physicalAddressWidth]

/-- AH2-F: Non-config machine fields (regs, memory, timer, systemRegisters,
    interruptsEnabled) are preserved from default after `bootFromPlatform`
    (the unchecked / pre-interrupts boot image).

    AK7-K (F-L4 / LOW) — boot interrupt-enable window: the Lean model's
    `bootFromPlatform` does NOT enable interrupts. The default
    `MachineState.interruptsEnabled = false` (AJ3-E) is preserved through
    boot, matching ARM64 reset state. On real hardware the Rust HAL boot
    sequence (`sele4n-hal/src/boot.rs` `rust_boot_main`) enables
    interrupts in **Phase 3** (after GIC init + timer programming) via
    `interrupts::enable_irq()`. Between MMU enable (Phase 1) and GIC init
    (Phase 3) the kernel runs with IRQs masked — this is the
    interrupt-enable window. `tests/InterruptDispatchSuite.lean` covers
    the Lean-side interrupt path.

    AK9-G (P-M06): The HAL Phase-3 enable is now MIRRORED in the Lean
    model's checked boot path: `bootFromPlatformChecked` invokes
    `bootEnableInterruptsOp` at the end of its ok-branch, so successful
    checked boots emit `interruptsEnabled = true`. See
    `bootFromPlatformChecked_ok_interruptsEnabled`. The plain
    `bootFromPlatform` retains `interruptsEnabled = false` for
    negative-state / boot-invariant-bridge contexts that need the
    reset-state semantics. -/
theorem bootFromPlatform_machine_non_config_fields (config : PlatformConfig) :
    (bootFromPlatform config).state.machine.regs = (default : SystemState).machine.regs ∧
    (bootFromPlatform config).state.machine.memory = (default : SystemState).machine.memory ∧
    (bootFromPlatform config).state.machine.timer = (default : SystemState).machine.timer ∧
    (bootFromPlatform config).state.machine.systemRegisters = (default : SystemState).machine.systemRegisters ∧
    (bootFromPlatform config).state.machine.interruptsEnabled = (default : SystemState).machine.interruptsEnabled := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (show _ = _; unfold bootFromPlatform; simp [applyMachineConfig, foldInterfaces_machine, foldObjects_machine, bootInitial_state_eq, MachineState.regs, MachineState.regsOnCore])

/-- WS-ZA ZA6.10: **the boot records no core's resident thread**: no stage
    writes a residency code, so every core's is the default `0`. -/
theorem bootFromPlatform_machine_residentCode (config : PlatformConfig) :
    (bootFromPlatform config).state.machine.residentCode =
      (default : SystemState).machine.residentCode := by
  unfold bootFromPlatform
  simp [applyMachineConfig, foldInterfaces_machine, foldObjects_machine,
    bootInitial_state_eq]

/-- ...and so does the checked boot: the boot root's install is one object
    store, the interrupt enable one machine flag. -/
theorem bootFromPlatformChecked_ok_residentCode (config : PlatformConfig)
    (ist : IntermediateState) (hOk : bootFromPlatformChecked config = .ok ist) :
    ist.state.machine.residentCode = (default : SystemState).machine.residentCode := by
  unfold bootFromPlatformChecked at hOk
  repeat' split at hOk
  all_goals first | (cases hOk; done) | skip
  all_goals
    cases hOk
    simp [bootEnableInterruptsOp, enableInterrupts, installBootVSpaceRoot,
      bootFromPlatform_machine_residentCode]

/-- ...and so does the idle store on every core. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_residentCode
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    ist.state.machine.residentCode = (default : SystemState).machine.residentCode := by
  unfold bootFromPlatformCheckedWithIdleThreadsFor at h
  cases hB : bootFromPlatformChecked config with
  | error e => rw [hB] at h; cases h
  | ok base =>
    rw [hB] at h
    simp only [Except.bind] at h
    split at h
    · split at h
      · cases h
        rw [foldl_storeIdleThread_machine]
        exact bootFromPlatformChecked_ok_residentCode config base hB
      · cases h
    · cases h

/-- **WS-SM SM4.G**: the idle-thread boot state's boot-core current thread is in
    the active domain — the idle thread's domain `⟨0⟩` equals the boot active
    domain `⟨0⟩` (so the idle thread is legitimately schedulable, not stranded
    in a foreign domain).  This is the `currentThreadInActiveDomain` conjunct of
    the *extended* scheduler bundle, established for the idle-thread state (the
    plain `bootFromPlatform` discharges it vacuously via `current = none`; the
    idle path discharges it substantively via the idle TCB's domain). -/
theorem bootFromPlatformWithIdleThreads_currentThreadInActiveDomain (config : PlatformConfig) :
    SeLe4n.Kernel.currentThreadInActiveDomain (bootFromPlatformWithIdleThreads config).state := by
  have hCur := bootFromPlatformWithIdleThreads_all_cores_have_idle config
    SeLe4n.Kernel.Concurrency.bootCoreId
  have hAD : (bootFromPlatformWithIdleThreads config).state.scheduler.activeDomainOnCore
      SeLe4n.Kernel.Concurrency.bootCoreId = ⟨0⟩ := by
    unfold bootFromPlatformWithIdleThreads
    rw [foldl_installIdleThread_activeDomainOnCore, bootFromPlatform_scheduler_eq]
    exact (default_state_perCoreInitialized SeLe4n.Kernel.Concurrency.bootCoreId).2.2.2.1
  simp only [SeLe4n.Kernel.currentThreadInActiveDomain, hCur.1, hCur.2, hAD]
  rfl

/-- **WS-SM SM4.G**: the idle-thread boot state satisfies the **full** scheduler
    invariant bundle (all 9 conjuncts), not merely the base triad — the stronger
    soundness claim that the installed idle-thread state is a fully scheduler-valid
    boot state.  The `∀ tid ∈ runnable` conjuncts (`timeSlicePositive`,
    `edfCurrentHasEarliestDeadline`'s inner quantifier, `runnableThreadsAreTCBs`,
    `schedulerPriorityMatch`) hold vacuously (empty run queue);
    `currentTimeSlicePositive` via the idle TCB's `timeSlice = 5`;
    `contextMatchesCurrent` because the boot machine registers and the idle TCB's
    `registerContext` are both the default `RegisterFile`
    (`bootFromPlatform_machine_non_config_fields`); `domainTimeRemainingPositive`
    via the default `5`; `domainScheduleEntriesPositive` vacuously (empty domain
    schedule).  Unlike the plain `bootFromPlatform` Full bundle (which discharges
    every current-thread conjunct vacuously via `current = none`), the idle path
    discharges `currentTimeSlicePositive` / `contextMatchesCurrent` substantively
    against the live idle TCB. -/
theorem bootFromPlatformWithIdleThreads_schedulerInvariantBundleFull (config : PlatformConfig) :
    SeLe4n.Kernel.schedulerInvariantBundleFull (bootFromPlatformWithIdleThreads config).state := by
  have hCur := bootFromPlatformWithIdleThreads_all_cores_have_idle config
    SeLe4n.Kernel.Concurrency.bootCoreId
  have hNil := bootFromPlatformWithIdleThreads_runnable_nil config
  have hRegs : (bootFromPlatformWithIdleThreads config).state.machine.regs =
      (default : SystemState).machine.regs := by
    have hm : (bootFromPlatformWithIdleThreads config).state.machine =
        (bootFromPlatform config).state.machine := by
      unfold bootFromPlatformWithIdleThreads; exact foldl_installIdleThread_machine _ _
    rw [hm]; exact (bootFromPlatform_machine_non_config_fields config).1
  have hDTR : (bootFromPlatformWithIdleThreads config).state.scheduler.domainTimeRemainingOnCore
      SeLe4n.Kernel.Concurrency.bootCoreId = 5 := by
    unfold bootFromPlatformWithIdleThreads
    rw [foldl_installIdleThread_domainTimeRemainingOnCore, bootFromPlatform_scheduler_eq]
    exact (default_state_perCoreInitialized SeLe4n.Kernel.Concurrency.bootCoreId).2.2.2.2.1
  have hDS : (bootFromPlatformWithIdleThreads config).state.scheduler.domainSchedule = [] := by
    unfold bootFromPlatformWithIdleThreads
    rw [foldl_installIdleThread_domainSchedule, bootFromPlatform_scheduler_eq]
    decide
  refine ⟨bootFromPlatformWithIdleThreads_schedulerInvariantBundle config,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- timeSlicePositive (vacuous: empty run queue)
    intro tid hMem
    rw [hNil] at hMem
    exact (List.not_mem_nil hMem).elim
  · -- currentTimeSlicePositive (idle TCB timeSlice = 5 > 0)
    simp only [SeLe4n.Kernel.currentTimeSlicePositive, hCur.1, hCur.2]
    decide
  · -- edfCurrentHasEarliestDeadline (vacuous inner: empty run queue)
    simp only [SeLe4n.Kernel.edfCurrentHasEarliestDeadline, hCur.1, hCur.2]
    intro tid hMem
    rw [hNil] at hMem
    exact (List.not_mem_nil hMem).elim
  · -- contextMatchesCurrent (machine.regs = default = idle.registerContext)
    exact SeLe4n.Kernel.contextMatchesCurrent_of_regs_eq hCur.1 hCur.2 (hRegs.trans rfl)
  · -- runnableThreadsAreTCBs (vacuous: empty run queue)
    intro tid hMem
    rw [hNil] at hMem
    exact (List.not_mem_nil hMem).elim
  · -- schedulerPriorityMatch (vacuous: empty run queue / empty bucket index)
    intro tid hMem
    have hFlat : tid ∈ (bootFromPlatformWithIdleThreads config).state.scheduler.runnable :=
      (SeLe4n.Kernel.RunQueue.mem_toList_iff_mem _ tid).mpr hMem
    rw [hNil] at hFlat
    exact (List.not_mem_nil hFlat).elim
  · -- domainTimeRemainingPositive (= 5 > 0)
    unfold SeLe4n.Kernel.domainTimeRemainingPositive
    rw [hDTR]
    decide
  · -- domainScheduleEntriesPositive (vacuous: empty domain schedule)
    intro e he
    rw [hDS] at he
    exact (List.not_mem_nil he).elim

-- ============================================================================
-- V4-A4/A8: Boot-safe object predicate
-- ============================================================================

/-- V4-A4: A kernel object is "boot-safe" if it satisfies invariant
    preconditions for a freshly-booted state. During boot, there are no
    scheduler queues, no CDT edges, no service registrations, and no
    ASID mappings. Objects must satisfy IPC, queue, and structural
    constraints for the full 10-component `proofLayerInvariantBundle`.

    M-04/AH5-A/AI6-B(M-11): **Design rationale — VSpaceRoot exclusion**. VSpaceRoots are
    excluded from `bootSafeObject` because an ASID binding
    (an entry of an ASID pool object) requires a fully initialized
    ASID manager, which is not available during the builder-phase boot sequence.
    The boot pipeline constructs an `IntermediateState` that does not yet
    contain ASID pool infrastructure.

    **Tradeoff**: All address spaces must be configured post-boot via `vspaceMap`
    syscalls. This prevents pre-populating address space mappings during boot.

    **WS-RC R3 (DEEP-BOOT-01)**: VSpaceRoots are now admitted iff they
    satisfy `Platform.RPi5.VSpaceBoot.bootSafeVSpaceRoot` (asid bounded,
    every mapping W^X compliant, at least one mapping present, every
    physical address fits within the Cortex-A76's 40-bit PA space, and — per
    the third-audit hardening — every virtual address is canonical
    (< 2^48)).  The `installBootVSpaceRoot` builder operation (defined
    above) binds the boot VSpaceRoot's user ASID in its pool so
    subsequent VSpace operations can resolve it via the standard
    `resolveAsidRoot` path.  Previously this clause was
    `(∀ vs, obj ≠ .vspaceRoot vs)`, rendering the proven-W^X-compliant
    `rpi5BootVSpaceRoot` data structure inert at boot time.

    See `SeLe4n/Platform/RPi5/VSpaceBoot.lean` for the substantive
    well-formedness predicates and the
    `rpi5BootVSpaceRoot_bootSafe` discharge witness. -/
def bootSafeObject (obj : KernelObject) : Prop :=
  -- Endpoints must have empty queues (no thread references)
  (∀ ep, obj = .endpoint ep →
    ep.sendQ.head = none ∧ ep.sendQ.tail = none ∧
    ep.receiveQ.head = none ∧ ep.receiveQ.tail = none ∧
    ep.serviceRegistered = false) ∧
  -- Notifications must be idle with empty wait lists and no pending badge
  -- WS-RC R4.C: `.val = []` references the underlying List projection.
  (∀ notif, obj = .notification notif →
    notif.state = .idle ∧ notif.waitHead = none ∧ notif.waitTail = none ∧
      notif.pendingBadge = none ∧ notif.schedContextCode = 0) ∧
  -- CNodes must satisfy slot-count bound, depth consistency, and badge validity
  -- WS-SM SM6.D / PR #822 Phase H (#1.a): a boot CNode holds no reply capabilities —
  -- reply caps are minted at runtime (`mintReplyCap`) from retyped Reply objects, never
  -- planted at boot, so a boot reply cap could only dangle.  This makes the
  -- `replyCapPointsToValidReply` conjunct of `capabilityInvariantBundle` vacuously true
  -- for the boot state.
  (∀ cn, obj = .cnode cn →
    cn.radixWidth ≤ 64 ∧ cn.cells.size = 2 ^ cn.radixWidth ∧
    (∀ slot cap badge, cn.lookup slot = some cap →
      cap.badge = some badge → badge.valid) ∧
    (∀ slot cap rid, cn.lookup slot = some cap →
      cap.target ≠ .replyCap rid) ∧
    -- WS-ZA ZA5.3: and no derivation link, the tree being empty at boot.
    cn.linksClear = true) ∧
  -- TCBs must have clean boot state: no pending messages, ready IPC state,
  -- no queue links (queueNext/queuePrev/queuePPrev = none, PR #889 review
  -- round 8 for the third), no timeout budget
  (∀ tcb, obj = .tcb tcb →
    tcb.pendingMessage = none ∧ tcb.ipcState = .ready ∧
    tcb.queueNext = none ∧ tcb.queuePrev = none ∧ tcb.queuePPrev = none ∧
    tcb.timeoutBudget = none ∧
    tcb.schedContextBinding = .unbound ∧
    tcb.replyObject = none ∧
    tcb.pendingReceiveReply = none ∧
    -- PR #889 review: neither current nor queued at boot ⟹ `.Inactive`.
    tcb.threadState = .Inactive ∧
    -- WS-ZA ZA4.5: and on no core's run queue, whose membership the TCB holds.
    tcb.runCoreCode = 0 ∧
    -- PR #932 review: and on no notification queue (seL4 clears both links
    -- on dequeue; the notification-waiter invariant requires it).
    tcb.ntfnPrev = none ∧ tcb.ntfnNext = none ∧
    tcb.replyWaiterPrev = none ∧ tcb.replyWaiterNext = none ∧
    tcb.replyWaitersHead = none ∧ tcb.replyWaitersCount = 0 ∧
    -- and its space slots hold safe capabilities and no link.
    bootSpaceSlotsSafe tcb ∧
    -- WS-ZA ZA6.6: and it has yielded to no context.
    tcb.yieldToCode = 0 ∧
    -- WS-ZA ZA6.37: and it carries no fault record (`faultRecordParked`).
    tcb.pendingFault = none) ∧
  -- WS-BP BP3.2: a configured VSpaceRoot is a thread's — admitted iff
  -- bootSafeUserVSpaceRoot (a user ASID, no mappings)
  (∀ vs, obj = .vspaceRoot vs →
    SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeUserVSpaceRoot vs) ∧
  -- Z9-I: SchedContexts must be well-formed and unbound at boot, and — WS-OD
  -- OD2.1 — must head no reply stack: every admissible boot Reply is inert,
  -- so a config-supplied `scReply` could only dangle.
  --
  -- WS-ZA ZA6.5: and no consumed time, as the executable check refuses one.
  (∀ sc, obj = .schedContext sc →
    schedContextWellFormed sc ∧ sc.boundThread = none ∧ sc.scReply = none ∧
      sc.releaseCoreCode = 0 ∧ sc.consumed = 0 ∧
      sc.yieldFromCode = 0 ∧ sc.notificationCode = 0) ∧
  -- WS-SM SM6.D: a boot Reply is inert — no blocked caller and no reply-stack
  -- link in either direction.
  (∀ r, obj = .reply r →
    r.caller = none ∧ r.prev = none ∧ r.next = none) ∧
  -- The `v0.36.2` audit: a boot untyped is pristine — nothing carved from it
  -- and no ancestry.  The one boot object this predicate had no clause for,
  -- while `bootSafeUntypedCheck` accepted every record: a configuration could
  -- ship `children` naming objects that do not exist, and no theorem was
  -- false because none read
  -- these fields.  Stated at the end so every positional projection into
  -- this conjunction is unchanged.
  (∀ ut, obj = .untyped ut →
    ut.children = [] ∧ ut.parent = none) ∧
  -- **WS-BP BP7.1**: and no boot object is a frame.  A frame is authority over
  -- the page at its `base`; the executable check refuses every configured one
  -- (`bootSafeObjectCheck`'s `.frame` arm), and this is that refusal's Prop
  -- side, stated in the same cut so the two cannot answer differently.
  (∀ f, obj ≠ .frame f) ∧
  -- **WS-BP BP7.1 (`v0.36.12`)**: nor a page table, for the same reason.
  (∀ p, obj ≠ .pageTable p)

/-- V4-A4: A PlatformConfig is boot-safe if all initial objects satisfy
    boot safety constraints. This is the standard precondition for
    extending the invariant bridge to non-empty configs. -/
def PlatformConfig.bootSafe (config : PlatformConfig) : Prop :=
  ∀ entry, entry ∈ config.initialObjects → bootSafeObject entry.obj

/-- **WS-BP BP3.2**: the Prop-level mirror of
    `bootSafeObjectCheck_refuses_rpi5BootVSpaceRoot` — the kernel's boot root is
    not a boot-safe *configured* object, since its ASID is the kernel's.
    Replaces `bootSafeObject_admits_rpi5BootVSpaceRoot` (WS-RC R3). -/
theorem not_bootSafeObject_rpi5BootVSpaceRoot :
    ¬ bootSafeObject
        (KernelObject.vspaceRoot
          SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot) := by
  intro h
  have hUser := h.2.2.2.2.1 _ rfl
  rw [← SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeUserVSpaceRootCheck_iff,
    SeLe4n.Platform.RPi5.VSpaceBoot.rpi5BootVSpaceRoot_not_bootSafeUser] at hUser
  exact Bool.false_ne_true hUser

-- ============================================================================
-- WS-BP BP3.5: the shape of every object a boot installs
-- ============================================================================

/-- What the proof-layer bundle reads of a boot CNode: bounded depth,
    well-formed bit allocation, valid badges and no reply capability. -/
def bootCNodeShape (cn : CNode) : Prop :=
  cn.radixWidth ≤ 64 ∧ cn.cells.size = 2 ^ cn.radixWidth ∧
  (∀ slot cap badge, cn.lookup slot = some cap →
    cap.badge = some badge → badge.valid) ∧
  (∀ slot cap rid, cn.lookup slot = some cap →
    cap.target ≠ .replyCap rid)

/-- What the proof-layer bundle reads of a boot thread: the clean-state fields
    and safe space-slot capabilities. -/
def bootTcbShape (tcb : TCB) : Prop :=
  tcb.pendingMessage = none ∧ tcb.ipcState = .ready ∧
  tcb.queueNext = none ∧ tcb.queuePrev = none ∧ tcb.queuePPrev = none ∧
  tcb.timeoutBudget = none ∧
  tcb.schedContextBinding = .unbound ∧
  tcb.replyObject = none ∧
  tcb.pendingReceiveReply = none ∧
  tcb.ntfnPrev = none ∧ tcb.ntfnNext = none ∧
  tcb.replyWaiterPrev = none ∧ tcb.replyWaiterNext = none ∧
  tcb.replyWaitersHead = none ∧ tcb.replyWaitersCount = 0 ∧
  bootSpaceSlotCapsSafe tcb ∧ tcb.yieldToCode = 0 ∧ tcb.pendingFault = none

/-- **The boot shape off the derivation links**: what the proof-layer bundle
    reads of an object, none of it a link word — so it holds of the linked boot
    state as of the state before the links (`bootObjectShapeOffLinks_of_withoutLinks`). -/
def bootObjectShapeOffLinks (obj : KernelObject) : Prop :=
  (∀ ep, obj = .endpoint ep →
    ep.sendQ.head = none ∧ ep.sendQ.tail = none ∧
    ep.receiveQ.head = none ∧ ep.receiveQ.tail = none ∧
    ep.serviceRegistered = false) ∧
  (∀ notif, obj = .notification notif →
    notif.state = .idle ∧ notif.waitHead = none ∧ notif.waitTail = none ∧
      notif.pendingBadge = none ∧ notif.schedContextCode = 0) ∧
  (∀ cn, obj = .cnode cn → bootCNodeShape cn) ∧
  (∀ tcb, obj = .tcb tcb → bootTcbShape tcb) ∧
  (∀ vs, obj = .vspaceRoot vs →
    SeLe4n.Platform.RPi5.VSpaceBoot.bootVSpaceRootMappingsSafe vs) ∧
  (∀ sc, obj = .schedContext sc →
    schedContextWellFormed sc ∧ sc.boundThread = none ∧ sc.scReply = none ∧
      sc.releaseCoreCode = 0 ∧ sc.consumed = 0 ∧
      sc.yieldFromCode = 0 ∧ sc.notificationCode = 0) ∧
  (∀ r, obj = .reply r →
    r.caller = none ∧ r.prev = none ∧ r.next = none) ∧
  -- WS-SX SX5.3: the root task's IPC buffer frame and the tables on its walk,
  -- which the boot builds (`installRootServer`): each a whole page, the frame
  -- of RAM.
  (∀ f, obj = .frame f → f.wellFormed ∧ f.isDevice = false) ∧
  (∀ p, obj = .pageTable p → p.wellFormed)

/-- The shape reads no derivation link: two objects that agree off their links
    have it together. -/
theorem bootObjectShapeOffLinks_of_withoutLinks {o o' : KernelObject}
    (hw : o'.withoutLinks = o.withoutLinks) (h : bootObjectShapeOffLinks o) :
    bootObjectShapeOffLinks o' := by
  cases o <;> cases o' <;> simp only [KernelObject.withoutLinks, KernelObject.cnode.injEq,
    KernelObject.tcb.injEq, reduceCtorEq] at hw
  all_goals first
    | (cases hw; exact h)
    | (rename_i cn cn'
       refine ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun x e => ?_, fun _ e => (by cases e),
         fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e),
         fun _ e => (by cases e), fun _ e => (by cases e)⟩
       cases e
       exact (CNode.proj_eq_of_withoutLinks_eq bootCNodeShape hw).mpr (h.2.2.1 cn rfl))
    | (rename_i t t'
       refine ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e), fun x e => ?_,
         fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e),
         fun _ e => (by cases e), fun _ e => (by cases e)⟩
       cases e
       exact (TCB.proj_eq_of_withoutLinks_eq bootTcbShape hw).mpr (h.2.2.2.1 t rfl))

/-- No derivation link in the object: what a configured object holds when the
    boot installs it, before `linkBootCapabilities` links its capabilities. -/
def bootObjectLinksClear (obj : KernelObject) : Prop :=
  (∀ cn, obj = .cnode cn → cn.linksClear = true) ∧
  (∀ tcb, obj = .tcb tcb → tcb.spaceLinksClear = true)

/-- **WS-BP BP3.5**: what the proof-layer invariant bundle reads of an object
    in a freshly booted state.  `bootSafeObject` with two arms widened to admit
    the two kinds of object the *checked* boot installs beyond the
    configuration:

    * **A TCB may be ready.**  The per-core idle threads the boot stores
      are `.Ready` where a configured thread is `.Inactive`, so the TCB arm
      drops the thread-state clause — which no bundle conjunct reads — and
      keeps the nine clean-state fields every conjunct does.
    * **A VSpace root may map.**  The binding's boot root maps the kernel,
      where a thread's maps nothing, so the VSpace arm asks only the three
      per-mapping facts the bundle reads (`bootVSpaceRootMappingsSafe`); the
      ASID facts are the table's, stated separately.

    The bundle reads only the half off the derivation links
    (`bootObjectShapeOffLinks`); the other half (`bootObjectLinksClear`) is
    what lets the boot start the tree empty. -/
def bootObjectShape (obj : KernelObject) : Prop :=
  bootObjectShapeOffLinks obj ∧ bootObjectLinksClear obj

/-- **WS-BP BP3.5**: a boot-safe configured object has the boot shape.  A
    configured VSpace root is a thread's, which maps nothing; reading that per
    lookup needs its mapping table's `invExt`, which every object entry
    carries. -/
theorem bootSafeObject_bootObjectShape {obj : KernelObject} (h : bootSafeObject obj)
    (hMappings : ∀ vs, obj = .vspaceRoot vs → vs.mappings.invExt) :
    bootObjectShape obj :=
  ⟨⟨h.1, h.2.1,
    fun cn hEq => let c := h.2.2.1 cn hEq; ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩,
    fun tcb hEq =>
      let t := h.2.2.2.1 tcb hEq
      let r := t.2.2.2.2.2.2.2.2.2.2.2.2
      ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
       t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2.1,
       r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1.1, r.2.2.2.2.2.2⟩,
    fun vs hEq =>
      SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeUserVSpaceRoot_mappingsSafe
        (h.2.2.2.2.1 vs hEq) (hMappings vs hEq),
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    fun f e => absurd e (h.2.2.2.2.2.2.2.2.1 f), fun p e => absurd e (h.2.2.2.2.2.2.2.2.2 p)⟩,
   fun cn hEq => (h.2.2.1 cn hEq).2.2.2.2,
   fun tcb hEq => (h.2.2.2.1 tcb hEq).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2⟩

/-- **WS-BP BP3.5**: the binding's boot root has the boot shape — every arm
    but the VSpace one is vacuous, and that one is its checks read per
    mapping. -/
theorem bootSafeVSpaceRoot_bootObjectShape {vs : VSpaceRoot}
    (h : SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRoot vs) :
    bootObjectShape (.vspaceRoot vs) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intro x hx <;> cases hx
  exact SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRoot_mappingsSafe h

/-- **WS-BP BP3.5**: the stored idle TCB has the boot shape — it is
    `createIdleThread`'s structure defaults with `threadState := .Ready`, and
    every clean-state field the TCB arm reads is a default. -/
theorem readyIdleThread_bootObjectShape (c : SeLe4n.Kernel.Concurrency.CoreId) :
    bootObjectShape (.tcb (readyIdleThread c)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intro x hx <;> cases hx
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (bootSpaceSlotsSafe_of_check rfl rfl).1, rfl, rfl⟩
  · rfl

-- ============================================================================
-- V4-A4b: Boot-safe object bridge — connect boot state objects to bootSafe
-- ============================================================================

/-- V4-A4b: Every object in the fold result is either from the base state or
    from one of the folded entries. Combined with bootSafe, this shows all
    post-boot objects satisfy bootSafeObject. -/
private theorem foldObjects_objects_bootSafe
    (objs : List ObjectEntry) :
    ∀ (ist : IntermediateState),
    (∀ (oid : SeLe4n.ObjId) (obj : KernelObject), ist.state.objects[oid]? = some obj → bootSafeObject obj) →
    (∀ e, e ∈ objs → bootSafeObject e.obj) →
    ∀ (oid : SeLe4n.ObjId) (obj : KernelObject), (foldObjects objs ist).state.objects[oid]? = some obj →
    bootSafeObject obj := by
  induction objs with
  | nil => intro ist hBase _; exact hBase
  | cons e rest ih =>
    intro ist hBase hObjs
    have heSafe : bootSafeObject e.obj := hObjs e (List.mem_cons_self ..)
    have hRestSafe : ∀ e', e' ∈ rest → bootSafeObject e'.obj :=
      fun e' hMem => hObjs e' (List.mem_cons_of_mem _ hMem)
    have hNewBase : ∀ (oid : SeLe4n.ObjId) (obj' : KernelObject), (createBootObject ist e).state.objects[oid]? = some obj' → bootSafeObject obj' := by
      intro oid₂ obj₂ hLookup₂
      have hObjInvExt : ist.state.objects.invExt := ist.hAllTables.objects.1
      simp only [createBootObject_objects] at hLookup₂
      by_cases hEq : e.id = oid₂
      · subst hEq
        rw [ObjectStore.getElem?_insert_self ist.state.objects e.id e.obj hObjInvExt] at hLookup₂
        cases hLookup₂; exact heSafe
      · rw [ObjectStore.getElem?_insert_ne ist.state.objects e.obj (Ne.symm hEq) hObjInvExt] at hLookup₂
        exact hBase oid₂ obj₂ hLookup₂
    exact ih (createBootObject ist e) hNewBase hRestSafe

/-- V4-A4b: Every object in the post-boot state satisfies bootSafeObject. -/
private theorem bootFromPlatform_objects_bootSafe
    (config : PlatformConfig) (hSafe : config.bootSafe) :
    ∀ (oid : SeLe4n.ObjId) (obj : KernelObject), (bootFromPlatform config).state.objects[oid]? = some obj →
    bootSafeObject obj := by
  unfold bootFromPlatform
  rw [applyMachineConfig_objects_eq, foldInterfaces_objects]
  apply foldObjects_objects_bootSafe
  · -- Base: mkEmpty objects = empty → vacuous
    intro oid obj hLookup
    have hEmpty : (bootInitial config).state.objects[oid]? = none := by
      exact bootInitial_objects_getElem? _ _
    rw [hEmpty] at hLookup; exact absurd hLookup (by simp)
  · exact hSafe

-- ============================================================================
-- AK8-A (C-M01): Untyped-region reachability through boot fold
-- ============================================================================

/-- AK8-A: Reachability lemma — any object in the fold result either came from
one of the entries or was in the base state. Proven by induction on the entry
list, using `createObject_objects` to track each `insert`. -/
private theorem foldObjects_objects_reachable
    (objs : List ObjectEntry) :
    ∀ (ist : IntermediateState) (oid : SeLe4n.ObjId) (obj : KernelObject),
    (foldObjects objs ist).state.objects[oid]? = some obj →
    (∃ e ∈ objs, e.id = oid ∧ e.obj = obj) ∨
    ist.state.objects[oid]? = some obj := by
  induction objs with
  | nil => intro ist oid obj h; exact Or.inr h
  | cons e rest ih =>
    intro ist oid obj hLookup
    have hInvExt : ist.state.objects.invExt := ist.hAllTables.objects.1
    rcases ih (createBootObject ist e) oid obj hLookup with
      ⟨e', hMem, hId, hObj⟩ | hBase
    · -- Entry e' is in rest; lift membership to (e :: rest)
      exact Or.inl ⟨e', List.mem_cons_of_mem _ hMem, hId, hObj⟩
    · -- Reached base via createBootObject; case-split on whether oid = e.id
      simp only [createBootObject_objects] at hBase
      by_cases hEq : e.id = oid
      · subst hEq
        rw [ObjectStore.getElem?_insert_self ist.state.objects e.id e.obj hInvExt] at hBase
        cases hBase; exact Or.inl ⟨e, List.mem_cons_self .., rfl, rfl⟩
      · rw [ObjectStore.getElem?_insert_ne ist.state.objects e.obj (Ne.symm hEq) hInvExt] at hBase
        exact Or.inr hBase

/-- **WS-SM SM4.G** (plan §3.7): canonical-platform discharge of
    `idleSlotsFreshAt`.  When every config object's `ObjId` lies below
    `idleThreadIdBase` (the 16-bit ObjId space the canonical platforms — RPi5,
    Sim — assign their objects from), no config object occupies an idle slot
    (every idle slot's value is `idleThreadIdBase + c.val ≥ idleThreadIdBase`),
    so the boot state's idle slots are all empty.  This makes the
    `idleThreadIdBase` disjointness rationale a *proven* property and is the
    hypothesis-discharge for
    `bootFromPlatformWithIdleThreads_preserves_platform_objects`. -/
theorem idleSlotsFreshAt_of_initialObjects_below_base
    (config : PlatformConfig)
    (hBelow : ∀ e ∈ config.initialObjects, e.id.val < idleThreadIdBase) :
    idleSlotsFreshAt (bootFromPlatform config) := by
  intro c
  -- Every idle slot's ObjId value is ≥ idleThreadIdBase.
  have hGe : idleThreadIdBase ≤ (idleThreadId c).toObjId.val := by
    show idleThreadIdBase ≤ idleThreadIdBase + c.val
    exact Nat.le_add_right _ _
  cases hLook : (bootFromPlatform config).state.objects[(idleThreadId c).toObjId]? with
  | none => rfl
  | some o =>
    exfalso
    -- `applyMachineConfig` preserves objects; trace the lookup into `foldObjects`.
    have hLook' : (foldObjects config.initialObjects
        (bootInitial config)).state.objects[(idleThreadId c).toObjId]? =
          some o := by
      have hb := hLook
      unfold bootFromPlatform at hb
      rwa [applyMachineConfig_objects_eq, foldInterfaces_objects] at hb
    rcases foldObjects_objects_reachable config.initialObjects _ _ _ hLook' with
      ⟨e, hMem, hId, _hObj⟩ | hBase
    · -- A config object lives at the idle slot ⟹ its id ≥ base, contradicting hBelow.
      have hlt : (idleThreadId c).toObjId.val < idleThreadIdBase := hId ▸ hBelow e hMem
      omega
    · -- The base (the empty intermediate state) has no objects.
      have hEmpty : (bootInitial config).state.objects[(idleThreadId c).toObjId]? = none := by
        exact bootInitial_objects_getElem? _ _
      rw [hEmpty] at hBase
      simp at hBase

/-- **WS-RR RR5.13** (PR #889 review): the reservation `PlatformConfig.wellFormed`
    now decides is exactly what `idleSlotsFreshAt` needs — a config that keeps
    its objects out of the idle slots boots into a state whose idle slots are
    empty.  Generalises `idleSlotsFreshAt_of_initialObjects_below_base` (whose
    hypothesis, that every object sits *below* the idle range, is sufficient
    but not necessary) to the decided predicate. -/
theorem idleSlotsFreshAt_of_idleSlotsReserved
    (config : PlatformConfig) (h : idleSlotsReserved config = true) :
    idleSlotsFreshAt (bootFromPlatform config) := by
  have hObjs := idleSlotsReserved_initialObjects config h
  intro c
  cases hLook : (bootFromPlatform config).state.objects[(idleThreadId c).toObjId]? with
  | none => rfl
  | some o =>
    exfalso
    have hLook' : (foldObjects config.initialObjects
        (bootInitial config)).state.objects[(idleThreadId c).toObjId]? =
          some o := by
      have hb := hLook
      unfold bootFromPlatform at hb
      rwa [applyMachineConfig_objects_eq, foldInterfaces_objects] at hb
    rcases foldObjects_objects_reachable config.initialObjects _ _ _ hLook' with
      ⟨e, hMem, hId, _hObj⟩ | hBase
    · exact idleThreadId_toObjId_ne_of_not_isIdleObjId e.id (hObjs e hMem) c hId.symm
    · have hEmpty : (bootInitial config).state.objects[(idleThreadId c).toObjId]? = none := by
        exact bootInitial_objects_getElem? _ _
      rw [hEmpty] at hBase
      simp at hBase

/-- AK8-A: If the base-state has no untyped objects and the config satisfies
`untypedRegionsDisjoint`, the post-boot object store satisfies the runtime
`untypedRegionsDisjoint` invariant. Uses `foldObjects_objects_reachable` to
trace each post-boot untyped back to its entry, then discharges via the
config-level disjointness. -/
private theorem bootFromPlatform_untypedRegionsDisjoint
    (config : PlatformConfig)
    (hUntypedDisj : config.untypedRegionsDisjoint) :
    Kernel.untypedRegionsDisjoint (bootFromPlatform config).state := by
  intro oid₁ oid₂ ut₁ ut₂ h₁ h₂ hNe hChildren₁ hChildren₂
  unfold bootFromPlatform at h₁ h₂
  rw [applyMachineConfig_objects_eq, foldInterfaces_objects] at h₁ h₂
  -- Trace oid₁'s untyped back to initialObjects.
  rcases foldObjects_objects_reachable config.initialObjects
    (bootInitial config) oid₁ _ h₁ with
    ⟨e₁, hMem₁, hId₁, hObj₁⟩ | hBase₁
  · -- oid₁ came from entry e₁ ∈ initialObjects.
    rcases foldObjects_objects_reachable config.initialObjects
      (bootInitial config) oid₂ _ h₂ with
      ⟨e₂, hMem₂, hId₂, hObj₂⟩ | hBase₂
    · -- Both oid₁ and oid₂ from entries.
      -- e₁.id = oid₁ ≠ oid₂ = e₂.id, so e₁.id ≠ e₂.id.
      have hIdNe : e₁.id ≠ e₂.id := by rw [hId₁, hId₂]; exact hNe
      -- Transport the children-exclusion hypotheses from post-boot ObjIds
      -- (oid₁ / oid₂) to entry-level IDs (e₁.id / e₂.id) via hId₁ / hId₂.
      have hChildrenE₁ : ∀ c ∈ ut₁.children, c.objId ≠ e₂.id := by
        intro c hc; rw [hId₂]; exact hChildren₁ c hc
      have hChildrenE₂ : ∀ c ∈ ut₂.children, c.objId ≠ e₁.id := by
        intro c hc; rw [hId₁]; exact hChildren₂ c hc
      exact hUntypedDisj e₁ e₂ ut₁ ut₂ hMem₁ hMem₂ hIdNe hObj₁ hObj₂ hChildrenE₁ hChildrenE₂
    · -- oid₂ in the empty base — impossible.
      have hEmpty : (bootInitial config).state.objects[oid₂]? = none := by
        exact bootInitial_objects_getElem? _ _
      rw [hEmpty] at hBase₂; exact absurd hBase₂ (by simp)
  · -- oid₁ in the empty base — impossible.
    have hEmpty : (bootInitial config).state.objects[oid₁]? = none := by
      exact bootInitial_objects_getElem? _ _
    rw [hEmpty] at hBase₁; exact absurd hBase₁ (by simp)

-- ============================================================================
-- V4-A8: Composition — proofLayerInvariantBundle for general configs
-- ============================================================================

/-! ### V4-A8: General Boot Invariant Bridge

The composition theorem shows that for ANY `PlatformConfig`, the post-boot
state satisfies all sixteen components of `proofLayerInvariantBundle`.

**WS-BP BP3.5**: the argument is stated once, over a *boot-shaped* state
(`proofLayerInvariantBundle_of_bootShape`): every object satisfies
`bootObjectShape`, the untouched fields are their defaults
(`bootQuiescentFields`), the ASID table is consistent with the roots, and the
scheduler supplies its own run-queue facts.  The unchecked boot and the
production boot are its two instances.
-/

/-- **WS-ZA ZA5.9**: a state whose endpoints all have the boot shape records
    no service registration — the registry is read off the endpoints' flags
    (`SystemState.serviceRegistry`), and a boot endpoint's is clear. -/
theorem serviceRegistry_none_of_bootShape (st : SystemState)
    (hShape : ∀ (oid : SeLe4n.ObjId) (obj : KernelObject),
      st.objects[oid]? = some obj → bootObjectShapeOffLinks obj)
    (sid : ServiceId) : st.serviceRegistry[sid]? = none := by
  rw [SystemState.serviceRegistry_getElem?]
  split
  · next ep hE =>
    rw [((hShape _ _ hE).1 ep rfl).2.2.2.2]; rfl
  · rfl

/-- **WS-BP BP3.5**: the fields a booted state leaves at their defaults —
    every TLB and instruction-cache view, the shootdown state and the audit
    trail.  Boot writes none of them: it installs objects,
    registers ASIDs, stores the idle threads, starts the initial threads and
    links the capabilities, and each of those is framed here. -/
def bootQuiescentFieldsOffCdt (st : SystemState) : Prop :=
  st.tlb = (default : SystemState).tlb ∧
  st.tlbShootdown = (default : SystemState).tlbShootdown ∧
  st.perCoreTlb = (default : SystemState).perCoreTlb ∧
  st.perCoreICache = (default : SystemState).perCoreICache ∧
  st.declassificationAuditLog = (default : SystemState).declassificationAuditLog

/-- ...and, until `linkBootCapabilities` links the capabilities, the
    capability derivation tree. -/
def bootQuiescentFields (st : SystemState) : Prop :=
  st.cdt = (default : SystemState).cdt ∧ bootQuiescentFieldsOffCdt st

/-- **WS-ZA ZA5.4**: what the proof-layer bundle reads of a booted state's
    derivation tree — every slot it names holds a capability, it is acyclic,
    the slots' links spell it — and its shape over the slots: every slot
    holding a capability is in it, and it has a preorder (`CapTreeShape`); and
    the capabilities it orders name objects of the kinds their targets claim
    (`capTargetKindBacked`), each with seL4's CNode geometry
    (`cnodeCapGeometry`). -/
def bootDerivationTreeSound (st : SystemState) : Prop :=
  cdtCompleteness st ∧ cdtAcyclicity st ∧ cdtLinksAgree st ∧ st.CapTreeShape ∧
    capTargetKindBacked st ∧ cnodeCapGeometry st

/-- The empty tree, over objects that hold no link, agrees with their links. -/
theorem cdtLinksAgree_of_bootEmpty {st : SystemState}
    (hCdt : st.cdt = (default : SystemState).cdt)
    (hClear : ∀ (oid : SeLe4n.ObjId) (obj : KernelObject),
      st.objects[oid]? = some obj → bootObjectLinksClear obj) :
    cdtLinksAgree st := by
  refine LinksAgree.of_empty (by rw [hCdt]; exact CapDerivationTree.empty_edges)
    (by rw [hCdt]; exact CapDerivationTree.empty_rootChains) fun r f => ?_
  rw [SystemState.slotLinkAt_def]
  cases hO : st.objects[r.cnode]? with
  | none => rfl
  | some o =>
    cases o with
    | cnode cn => exact CNode.linkAt_of_linksClear ((hClear _ _ hO).1 cn rfl) r.slot f
    | tcb t => exact TCB.spaceLinkAt_of_spaceLinksClear ((hClear _ _ hO).2 t rfl) r.slot f
    | _ => rfl

/-- **WS-BP BP3.5**: **the proof-layer invariant bundle of any boot-shaped
    state** — one argument for every boot this tree has, stated over what a
    boot leaves rather than over one boot's construction.

    What a boot leaves splits cleanly.  The **objects** are boot-shaped
    (`bootObjectShape`): every conjunct that quantifies over the object store
    — the capability, IPC, lifecycle, service, cross-subsystem and
    SchedContext halves, and the VSpace bundle's per-mapping half — is derived
    here from that shape alone.  The **ASID table** is consistent with the
    roots, which is the VSpace bundle's other half (root uniqueness and
    cross-ASID isolation read bound roots, and hold of every state).  The **scheduler** facts that read the
    run queue are the scheduler's, supplied by the boot that built it, since
    only it knows what it enqueued; every object-side question about a queued
    thread — its IPC readiness, its budget, its binding — is again the shape's.
    And the **untouched fields** are their defaults (`bootQuiescentFields`).

    Its one instance is the started, linked boot
    (`proofLayerInvariantBundle_of_bootLinkedShape`): a boot whose
    capabilities are not yet linked leaves them outside the derivation tree,
    which the bundle's `CapTreeShape` refuses. -/
theorem proofLayerInvariantBundle_of_bootShape (ist : IntermediateState)
    (hShape : ∀ (oid : SeLe4n.ObjId) (obj : KernelObject),
      ist.state.objects[oid]? = some obj → bootObjectShapeOffLinks obj)
    (hFields : bootQuiescentFieldsOffCdt ist.state)
    (hTree : bootDerivationTreeSound ist.state)
    (hAsidTable : Architecture.asidBindingsConsistent ist.state)
    (hUntyped : Kernel.untypedRegionsDisjoint ist.state)
    (hSched : schedulerInvariantBundleFull ist.state)
    (hCur : ist.state.scheduler.currentOnCore bootCoreId = none)
    (hReplenish : replenishQueueValid ist.state)
    (hEffective : effectiveParamsMatchRunQueue ist.state)
    (hRun : ist.state.runQueueRefined)
    (hBindings : notificationBindingReciprocal ist.state)
    (hRel : ist.state.releaseQueueRefined)
    (hRefill : ist.state.refillsSound)
    (hFresh : ist.state.idPoolsFresh) (hPlaced : idPoolsPlaced ist.state.idPools)
    (hCounted : ist.state.idPoolsCounted) (hIndexed : ist.state.objectIndexBounded)
    (hMappings : ist.state.liveMappingsRecorded) :
    Architecture.proofLayerInvariantBundle ist.state := by
  obtain ⟨hTlb, hShoot, hPerCoreTlb, hPerCoreICache, hAudit⟩ := hFields
  obtain ⟨hComp, hAcyc, hLinks, hTreeShape, hKinds, hGeom⟩ := hTree
  have hAllTables := ist.hAllTables
  have hBS := hShape
  have h1 := hSched
  -- 2. capabilityInvariantBundle
  have hCapBundle : capabilityInvariantBundle ist.state := by
    -- The per-CNode `slotsUnique` and slot-count invariants are carried
    -- structurally (both read the fixed slot array), so neither is a
    -- conjunct of this bundle.
    refine ⟨?_, ?_, ?_, hGeom, hAllTables.objects.1, hKinds, hLinks, hTreeShape⟩
    · exact cspaceLookupSound_holds _
    · exact hComp
    · exact hAcyc
  -- 5. lifecycleInvariantBundle
  have hLifeBundle : lifecycleInvariantBundle ist.state :=
    ist.hLifecycleConsistent.types
  -- 3. ipcInvariantFull (WS-RC R4.C.7: 15 sub-components after uniqueWaiters retirement)
  have hIpcFull : ipcInvariantFull ist.state := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- ipcInvariant: notifications well-formed
      intro oid ntfn hObj
      have hNtfn := (hBS oid _ hObj).2.1 ntfn rfl
      show notificationInvariant ntfn
      unfold notificationInvariant notificationQueueWellFormed
      rw [hNtfn.1]; exact ⟨hNtfn.2.1, hNtfn.2.2.2.1⟩
    · -- dualQueueSystemInvariant
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- all endpoints have well-formed queues
        intro epId ep hObj
        have hEp := (hBS epId _ hObj).1 ep rfl
        show dualQueueEndpointWellFormed epId ist.state
        unfold dualQueueEndpointWellFormed; rw [hObj]
        constructor
        · -- sendQ well-formed
          unfold intrusiveQueueWellFormed
          refine ⟨⟨fun _ => ?_, fun _ => ?_⟩, ?_, ?_⟩
          · exact hEp.2.1
          · exact hEp.1
          · intro hd hH; rw [hEp.1] at hH; exact absurd hH (by simp)
          · intro tl hT; rw [hEp.2.1] at hT; exact absurd hT (by simp)
        · -- receiveQ well-formed
          unfold intrusiveQueueWellFormed
          refine ⟨⟨fun _ => ?_, fun _ => ?_⟩, ?_, ?_⟩
          · exact hEp.2.2.2.1
          · exact hEp.2.2.1
          · intro hd hH; rw [hEp.2.2.1] at hH; exact absurd hH (by simp)
          · intro tl hT; rw [hEp.2.2.2.1] at hT; exact absurd hT (by simp)
      · -- tcbQueueLinkIntegrity
        constructor
        · intro a tcbA hObj b hNext
          have hTcb := (hBS a.toObjId _ hObj).2.2.2.1 tcbA rfl
          rw [hTcb.2.2.1] at hNext; exact absurd hNext (by simp)
        · intro b tcbB hObj a hPrev
          have hTcb := (hBS b.toObjId _ hObj).2.2.2.1 tcbB rfl
          rw [hTcb.2.2.2.1] at hPrev; exact absurd hPrev (by simp)
      · -- tcbQueueChainAcyclic: all boot TCBs have queueNext = none
        exact tcbQueueChainAcyclic_of_allNextNone (fun tid tcb hObj => by
          exact ((hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl).2.2.1)
      · -- WS-RR RR8.3: the pairing.  `bootSafeObjectCheck` admits a TCB only
        -- with all three queue links empty, which is what the strengthened
        -- `none` arm asks (`v0.35.99`): carrying no `queuePPrev` is the claim
        -- that the thread is on no queue, so its `queuePrev` is part of the
        -- claim rather than unconstrained.
        intro tid tcb hObj
        exact TCB.queuePPrevAgreesWithPrev_of_pprev_none
          ((hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl).2.2.2.2.1
          ((hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl).2.2.2.1
      · -- **PR #897 review (`v0.35.106`)**: head-disjointness is vacuous on the
        -- boot state, whose endpoints `bootSafeObjectCheck` admits only with both
        -- queues empty — so no endpoint has a head to collide.
        intro epA _ eA _ hd recvA _ hEpA _ hA _
        have hEp := (hBS epA _ hEpA).1 eA rfl
        cases recvA with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hA
            rw [hEp.1] at hA; exact absurd hA (by simp)
        | true =>
            simp only [↓reduceIte] at hA
            rw [hEp.2.2.1] at hA; exact absurd hA (by simp)
    · -- allPendingMessagesBounded
      intro tid tcb msg hObj hPend
      have hTcb := (hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl
      rw [hTcb.1] at hPend; exact absurd hPend (by simp)
    · -- badgeWellFormed
      constructor
      · -- notificationBadgesWellFormed
        intro oid ntfn badge hObj hBadge
        have hNtfn := (hBS oid _ hObj).2.1 ntfn rfl
        rw [hNtfn.2.2.2.1] at hBadge; exact absurd hBadge (by simp)
      · -- capabilityBadgesWellFormed
        intro oid o slot cap badge hObj hSlotLookup hBadge
        cases o with
        | cnode cn => exact ((hBS oid _ hObj).2.2.1 cn rfl).2.2.1 slot cap badge hSlotLookup hBadge
        | tcb t =>
          exact ((hBS oid _ hObj).2.2.2.1 t rfl).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
            slot cap badge hSlotLookup hBadge
        | _ => simp [KernelObject.slotCap] at hSlotLookup
    · -- blockedThreadsPendingMessageConsistent
      intro tid tcb hObj
      have hTcb := (hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl
      rw [hTcb.2.1]; trivial
    · -- endpointQueueNoDup
      intro oid ep hObj
      have hEp := (hBS oid _ hObj).1 ep rfl
      constructor
      · intro tid tcb hTcbObj
        have hTcb := (hBS tid.toObjId _ hTcbObj).2.2.2.1 tcb rfl
        rw [hTcb.2.2.1]; simp
      · left; exact hEp.1
    · -- ipcStateQueueMembershipConsistent
      intro tid tcb hObj
      have hTcb := (hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl
      rw [hTcb.2.1]; trivial
    · -- queueNextBlockingConsistent
      intro a b tcbA tcbB hObjA _ hNext
      have hTcb := (hBS a.toObjId _ hObjA).2.2.2.1 tcbA rfl
      rw [hTcb.2.2.1] at hNext; exact absurd hNext (by simp)
    · -- queueHeadBlockedConsistent
      intro epId ep hd tcb hObjEp _
      have hEp := (hBS epId _ hObjEp).1 ep rfl
      constructor
      · intro hRecv; rw [hEp.2.2.1] at hRecv; exact absurd hRecv (by simp)
      · intro hSend; rw [hEp.1] at hSend; exact absurd hSend (by simp)
    · -- blockedThreadTimeoutConsistent
      intro tid tcb scId hObj hTimeout
      have hTcb := (hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl
      rw [hTcb.2.2.2.2.2.1] at hTimeout; exact absurd hTimeout (by simp)
    · -- Z7: donationChainAcyclic (vacuous: boot TCBs have .unbound binding)
      intro tid1 _ tcb1 _ _ _ h1 _ hB1 _
      have hTcb1 := (hBS tid1.toObjId _ h1).2.2.2.1 tcb1 rfl
      rw [hTcb1.2.2.2.2.2.2.1] at hB1; cases hB1
    · -- Z7: donationOwnerValid (vacuous: no donated bindings at boot)
      intro tid tcb _ _ h hBinding
      have hTcb := (hBS tid.toObjId _ h).2.2.2.1 tcb rfl
      rw [hTcb.2.2.2.2.2.2.1] at hBinding; cases hBinding
    · -- Z7: donationBudgetTransfer (vacuous: all TCBs have .unbound → scId? = none)
      intro tid1 _ tcb1 _ _ h1 _ _ hB1 _
      have hTcb1 := (hBS tid1.toObjId _ h1).2.2.2.1 tcb1 rfl
      simp [hTcb1.2.2.2.2.2.2.1, SchedContextBinding.scId?] at hB1
    · -- WS-SM SM6.D (PR #822): replyCallerLinkage (16th, vacuous — boot TCBs have
      -- replyObject = none and boot Replies have caller = none) ∧
      -- pendingReceiveReplyWellFormed (17th, vacuous — boot TCBs have
      -- pendingReceiveReply = none).
      refine ⟨⟨⟨fun tid tcb rid hObj hRep => ?_, fun rid r tid hObj hCaller => ?_⟩,
         fun tid tcb ep rt hObj hIpc => ?_⟩,
        ⟨fun tid tcb rid hObj hRep => ?_,
         fun tid₁ _ tcb₁ _ _ hObj₁ _ hRep₁ _ => ?_,
         fun tidS tcbS ridS hObjS hRepS => ?_⟩,
        fun tidA _ tcbA _ _ _ _ hA _ hBA _ => ?_,
        ?_,
        ?_,
        ?_⟩
      · have hTcb := (hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl
        rw [hTcb.2.2.2.2.2.2.2.1] at hRep; cases hRep
      · have hR := (hBS rid.toObjId _ hObj).2.2.2.2.2.2.1 r rfl
        rw [hR.1] at hCaller; cases hCaller
      · -- WS-SM SM6.D (#7.4): replyCallerLinkage third clause (vacuous — boot TCBs
        -- have ipcState = .ready, never .blockedOnReply, so no caller needs a reply).
        have hTcb := (hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl
        rw [hTcb.2.1] at hIpc; cases hIpc
      · have hObjRaw := (SystemState.getTcb?_eq_some_iff _ tid tcb).mp hObj
        have hTcb := (hBS tid.toObjId _ hObjRaw).2.2.2.1 tcb rfl
        rw [hTcb.2.2.2.2.2.2.2.2.1] at hRep; cases hRep
      · -- pendingReceiveReplyWellFormed uniqueness (17th.2): boot TCBs carry no stash.
        have hObjRaw := (SystemState.getTcb?_eq_some_iff _ tid₁ tcb₁).mp hObj₁
        have hTcb := (hBS tid₁.toObjId _ hObjRaw).2.2.2.1 tcb₁ rfl
        rw [hTcb.2.2.2.2.2.2.2.2.1] at hRep₁; cases hRep₁
      · -- pendingReceiveReplyWellFormed record clause (17th.3): boot TCBs carry no stash.
        have hObjRaw := (SystemState.getTcb?_eq_some_iff _ tidS tcbS).mp hObjS
        have hTcb := (hBS tidS.toObjId _ hObjRaw).2.2.2.1 tcbS rfl
        rw [hTcb.2.2.2.2.2.2.2.2.1] at hRepS; cases hRepS
      · -- IPC de-threading D6: donationOwnerUnique (18th, vacuous — boot TCBs are .unbound).
        have hTcb := (hBS tidA.toObjId _ hA).2.2.2.1 tcbA rfl
        rw [hTcb.2.2.2.2.2.2.1] at hBA; cases hBA
      · -- IPC de-threading D4 (Finding F-2): endpointQueueTailBlockedConsistent (19th, vacuous —
        -- boot endpoints have empty send/receive queues).
        intro epId ep tl tcb hObjEp _
        have hEp := (hBS epId _ hObjEp).1 ep rfl
        constructor
        · intro hRecv; rw [hEp.2.2.2.1] at hRecv; exact absurd hRecv (by simp)
        · intro hSend; rw [hEp.2.1] at hSend; exact absurd hSend (by simp)
      · -- IPC de-threading D4 Slice 2c: queueNextTargetBlocked (20th, vacuous — boot TCBs
        -- have queueNext = none, so no link antecedent can hold).
        intro a b tcbA tcbB hObjA _ hNext
        have hTcb := (hBS a.toObjId _ hObjA).2.2.2.1 tcbA rfl
        rw [hTcb.2.2.1] at hNext; exact absurd hNext (by simp)
      · -- WS-ZA ZA5.4 part 27: notificationBindingReciprocal (21st) — the boot's
        -- bindings are the configuration's, which the boot admits only in
        -- reciprocal pairs (`bootNotificationBindingsReciprocal`).
        refine ⟨hBindings, ?_⟩
        -- WS-ZA ZA5.4 part 27: endpointQueueLinksOnlyBlocked (the last, vacuous — boot
        -- TCBs have queueNext = none, which `bootSafeTcbCheck` refuses otherwise).
        intro a tcbA hObjA hNext
        have hTcb := (hBS a.toObjId _ hObjA).2.2.2.1 tcbA rfl
        exact absurd hTcb.2.2.1 hNext
  -- 4. ipcSchedulerCouplingInvariantBundle
  have hCouplingBundle : ipcSchedulerCouplingInvariantBundle
      ist.state := by
    refine ⟨⟨h1.1, hCapBundle, hIpcFull⟩, ?_, ?_, ?_⟩
    · -- ipcSchedulerCoherenceComponent: every boot TCB is IPC-ready, so the
      -- runnable half holds of whatever the run queue holds and the five
      -- blocked halves are vacuous.
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro tid tcb hObj _
        exact ((hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl).2.1
      · intro tid tcb _ hObj hIpc
        rw [((hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl).2.1] at hIpc; cases hIpc
      · intro tid tcb _ hObj hIpc
        rw [((hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl).2.1] at hIpc; cases hIpc
      · intro tid tcb _ hObj hIpc
        rw [((hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl).2.1] at hIpc; cases hIpc
      · intro tid tcb _ _ hObj hIpc
        rw [((hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl).2.1] at hIpc; cases hIpc
      · intro tid tcb _ hObj hIpc
        rw [((hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl).2.1] at hIpc; cases hIpc
    · -- contextMatchesCurrent
      unfold contextMatchesCurrent; rw [hCur]; trivial
    · -- currentThreadDequeueCoherent (current = none → True)
      refine ⟨?_, ?_, ?_⟩
      · unfold currentThreadIpcReady; rw [hCur]; trivial
      · unfold currentNotEndpointQueueHead; rw [hCur]; trivial
      · unfold currentNotOnNotificationWaitList; rw [hCur]; trivial
  -- 6. registryInvariant (no boot endpoint carries a registration → vacuous)
  have hSvcNone := serviceRegistry_none_of_bootShape ist.state hShape
  have hServiceBundle : registryInvariant ist.state := by
    constructor <;> {
      intro sid reg hLookup; rw [hSvcNone sid] at hLookup; cases hLookup
    }
  -- 7. vspaceInvariantBundle (WS-BP BP3.5): the ASID half is the table's
  -- consistency — the boot's — with root uniqueness and cross-ASID isolation,
  -- which read bound roots and hold of every state (WS-SX SX53.2 part 7), and
  -- the three per-mapping conjuncts are each root's shape.
  have hVspaceBundle : Architecture.vspaceInvariantBundle
      ist.state := by
    refine ⟨Architecture.vspaceAsidRootsUnique_holds _, ?_, hAsidTable, ?_, ?_,
      Architecture.vspaceCrossAsidIsolation_holds _, ?_, ?_⟩
    · intro oid root _; exact VSpaceRoot.noVirtualOverlap_trivial root
    · intro oid root v p perms hObj hMap
      exact ((hBS oid _ hObj).2.2.2.2.1 root rfl).1 v p perms hMap |>.1
    · intro oid root v p perms hObj hMap
      exact ((hBS oid _ hObj).2.2.2.2.1 root rfl).1 v p perms hMap |>.2.1
    · intro oid root v p perms hObj hMap
      exact ((hBS oid _ hObj).2.2.2.2.1 root rfl).1 v p perms hMap |>.2.2
    · -- every boot root's table carries the table invariant and has room
      intro oid root hObj
      obtain ⟨hLt, hCap, hEpochs⟩ := ((hBS oid _ hObj).2.2.2.2.1 root rfl).2
      exact ⟨⟨ist.hPerObjectMappings oid root hObj, hLt, hCap⟩, hEpochs⟩
  -- 8. crossSubsystemInvariant (Z9-D + AE5-C + AF1-B + AM4-A + AK8-A: 10 predicates)
  have hCrossBundle : crossSubsystemInvariant ist.state := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- registryEndpointValid
      exact registryEndpointValid_holds _
    · -- AE5-C: registryInterfaceValid
      intro sid reg hLookup; rw [hSvcNone sid] at hLookup; cases hLookup
    · -- noStaleEndpointQueueReferences
      intro oid ep hObj
      have hEp := (hBS oid _ hObj).1 ep rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro tid hH; rw [hEp.1] at hH; exact absurd hH (by simp)
      · intro tid hH; rw [hEp.2.1] at hH; exact absurd hH (by simp)
      · intro tid hH; rw [hEp.2.2.1] at hH; exact absurd hH (by simp)
      · intro tid hH; rw [hEp.2.2.2.1] at hH; exact absurd hH (by simp)
      · -- sendQ interior: head = none ⇒ collectQueueMembers returns some []
        intro members hMem tid hIn
        rw [hEp.1, collectQueueMembers_none] at hMem; cases hMem; simp at hIn
      · -- receiveQ interior: head = none ⇒ collectQueueMembers returns some []
        intro members hMem tid hIn
        rw [hEp.2.2.1, collectQueueMembers_none] at hMem; cases hMem; simp at hIn
    · -- noStaleNotificationWaitReferences
      intro oid notif hObj tid hMem
      have hNtfn := (hBS oid _ hObj).2.1 notif rfl
      rw [Notification.mem_queueEnds, hNtfn.2.1, hNtfn.2.2.1] at hMem
      simp at hMem
    · -- Z9-A: schedContextStoreConsistent — all TCBs have .unbound binding at boot
      intro tid tcb hObj scId hBinding
      have hTcbProps := (hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl
      rw [hTcbProps.2.2.2.2.2.2.1] at hBinding
      simp [SchedContextBinding.scId?] at hBinding
    · -- Z9-B: schedContextNotDualBound — all TCBs have .unbound at boot, so no scId matches
      intro tid₁ tid₂ tcb₁ tcb₂ scId h₁ h₂ hB₁ hB₂
      have hTcb₁ := (hBS tid₁.toObjId _ h₁).2.2.2.1 tcb₁ rfl
      rw [hTcb₁.2.2.2.2.2.2.1] at hB₁
      simp [SchedContextBinding.scId?] at hB₁
    · -- Z9-C: schedContextRunQueueConsistent — every boot TCB is `.unbound`,
      -- so no runnable thread names a scheduling context.
      intro tid _ tcb hObj scId hBinding
      rw [((hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl).2.2.2.2.2.2.1] at hBinding
      simp [SchedContextBinding.scId?] at hBinding
    · -- AF1-B7: blockingAcyclic — all TCBs have ipcState = .ready at boot
      intro tid hMem
      -- blockingChain uses fuel = objects.size. If fuel = 0, chain = [].
      -- If fuel > 0, use step lemma: chain = match blockingServer tid with ...
      -- All boot TCBs have .ready ipcState → blockingServer = none → chain = []
      cases hF : ist.state.objects.size with
      | zero =>
        have : PriorityInheritance.blockingChain ist.state tid 0 = [] := rfl
        rw [show ist.state.objects.size = 0 from hF] at hMem
        rw [this] at hMem; simp at hMem
      | succ n =>
        rw [show ist.state.objects.size = n + 1 from hF] at hMem
        rw [PriorityInheritance.blockingChain_step] at hMem
        -- Show blockingServer returns none for tid at boot
        have hServer : PriorityInheritance.blockingServer ist.state tid = none := by
          -- The split stays over the store because `hBS` is a whole-store
          -- boot-shape fact keyed by `ObjId`; `blockingServer` now reads
          -- `getTcb?`, so the accessor is unfolded to meet it.
          cases hObj : ist.state.objects[tid.toObjId]? with
          | none => simp [PriorityInheritance.blockingServer, SystemState.getTcb?, hObj]
          | some obj =>
            cases obj with
            | tcb tcb =>
              have hReady := (hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl |>.2.1
              simp [PriorityInheritance.blockingServer, SystemState.getTcb?, hObj, hReady]
            | _ => simp [PriorityInheritance.blockingServer, SystemState.getTcb?, hObj]
        simp [hServer] at hMem
    · -- AM4-F (AL6-C.hygiene): lifecycleObjectTypeLockstep at boot.
      -- The builder's `hLifecycleConsistent` already witnesses
      -- `objectTypeMetadataConsistent`, which is semantically stronger
      -- than (and directly implies) the lockstep predicate.
      intro oid obj hObj
      have hMeta := ist.hLifecycleConsistent.types
      -- objectTypeMetadataConsistent: ∀ oid, lookupObjectTypeMeta st oid
      --   = (st.objects[oid]?).map KernelObject.objectType
      -- With hObj : st.objects[oid]? = some obj, the RHS is
      -- `some obj.objectType`, matching the lockstep goal.
      have := hMeta oid
      simp [SystemState.lookupObjectTypeMeta, hObj] at this
      exact this
    · -- AK8-A (C-M01): untypedRegionsDisjoint at boot.
      -- Discharged via the config-level `untypedRegionsDisjoint` precondition
      -- (passed as `hUntypedDisj`) plus the `foldObjects_objects_reachable`
      -- lemma which traces every post-boot untyped back to its entry.
      exact hUntyped
  -- 9. tlbConsistent
  have hTlbBundle : Architecture.tlbConsistent ist.state
      ist.state.tlb := by
    rw [hTlb]; exact Architecture.tlbConsistent_empty _
  -- 10. schedulerInvariantBundleExtended (Z9-G: SchedContext invariants at boot)
  have hExtBundle : schedulerInvariantBundleExtended ist.state := by
    refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- budgetPositive: every boot TCB is `.unbound`, whose budget arm is `True`.
      intro tid _
      cases hGet : ist.state.getTcb? tid with
      | none => trivial
      | some tcb =>
        have hObj := (SystemState.getTcb?_eq_some_iff _ tid tcb).mp hGet
        simp only [((hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl).2.2.2.2.2.2.1]
    · -- currentBudgetPositive: current = none at boot
      simp [currentBudgetPositive, hCur]
    · -- schedContextsWellFormed: boot-safe SchedContexts are well-formed (Z9-I)
      intro oid sc hObj
      exact ((hBS oid _ hObj).2.2.2.2.2.1 sc rfl).1
    · exact hReplenish
    · -- schedContextBindingConsistent: all TCBs have .unbound at boot
      constructor
      · intro tid tcb hTcb scId hBound
        have hTcbProps := (hBS tid.toObjId _ hTcb).2.2.2.1 tcb rfl
        rw [hTcbProps.2.2.2.2.2.2.1] at hBound; cases hBound
      · intro scId sc hSc tid hBound
        -- At boot, all SchedContexts have boundThread = none (Z9-I bootSafeObject)
        have hNone := ((hBS scId.toObjId _ hSc).2.2.2.2.2.1 sc rfl).2.1
        rw [hNone] at hBound; cases hBound
    · exact hEffective
  -- AG7-D, WS-ZA ZA4.4: notificationWaiterConsistent — boot notifications
  -- have empty queues, no boot TCB is blocked on anything, and no boot TCB
  -- holds a notification-queue link.
  have hNtfnWaiter : notificationWaiterConsistent ist.state := by
    refine ⟨fun oid ntfn hObj => ?_, fun tid tcb oid hObj hBl => ?_,
      fun tid tcb oid hObj hBl => ?_, fun oid ntfn h tcb hObj hH _ => ?_,
      fun tid tcb hObj _ => ?_⟩
    · have hNtfn := (hBS oid _ hObj).2.1 ntfn rfl
      refine ⟨by rw [hNtfn.2.1, hNtfn.2.2.1], fun h hH => ?_, fun t hT => ?_⟩
      · rw [hNtfn.2.1] at hH; cases hH
      · rw [hNtfn.2.2.1] at hT; cases hT
    rotate_left 2
    · -- a boot notification has no queue head
      rw [((hBS oid _ hObj).2.1 ntfn rfl).2.1] at hH; cases hH
    · -- and no boot TCB holds a notification link
      have hTcbProps := (hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl
      exact ⟨hTcbProps.2.2.2.2.2.2.2.2.2.1, hTcbProps.2.2.2.2.2.2.2.2.2.2.1⟩
    all_goals
      have hTcbProps := (hBS tid.toObjId _ hObj).2.2.2.1 tcb rfl
      rw [hTcbProps.2.1] at hBl; cases hBl
  -- 12. pendingBounded (WS-SM SM7.B): boot never posts a shootdown descriptor,
  -- so the post-boot shootdown state is the quiescent default.
  have hPBBundle : SeLe4n.Kernel.Architecture.pendingBounded
      ist.state.tlbShootdown := by
    rw [hShoot]; exact SeLe4n.Model.default_tlbShootdown_pendingBounded
  -- 13. tlbInvalidationConsistent_perCore (WS-SM SM7.C): boot never fills a
  -- TLB, so every core's view is the empty default — vacuously consistent.
  have hPerCoreTlbBundle : SeLe4n.Kernel.Architecture.tlbInvalidationConsistent_perCore
      ist.state := by
    intro c e he
    have hview : SeLe4n.Kernel.Architecture.tlbOnCore ist.state c
        = SeLe4n.Model.TlbState.empty := by
      unfold SeLe4n.Kernel.Architecture.tlbOnCore
      rw [hPerCoreTlb]; exact SeLe4n.Model.default_perCoreTlb c
    rw [hview] at he; simp [SeLe4n.Model.TlbState.empty] at he
  -- 14. icacheCoherent_perCore (WS-SM SM7.D): boot fills no instruction cache
  -- (it loads objects and page tables, it does not execute through them), so
  -- every core's view is the cold default — vacuously coherent.
  have hPerCoreICacheBundle : SeLe4n.Kernel.Architecture.icacheCoherent_perCore
      ist.state := by
    intro c l hl
    have hview : SeLe4n.Kernel.Architecture.icacheOnCore ist.state c
        = SeLe4n.Model.ICacheState.empty := by
      unfold SeLe4n.Kernel.Architecture.icacheOnCore
      rw [hPerCoreICache]; exact SeLe4n.Model.default_perCoreICache c
    rw [hview] at hl; simp [SeLe4n.Model.ICacheState.empty] at hl
  -- 15. ackBounded (WS-SM SM7.F.3, PR #854 review): boot opens no round, so
  -- the post-boot shootdown state is the quiescent default — every slot and
  -- the round counter `0`.
  have hAckBounded : SeLe4n.Kernel.Architecture.ackBounded
      ist.state.tlbShootdown := by
    rw [hShoot]; exact SeLe4n.Model.default_tlbShootdown_ackBounded
  -- 16. auditLogBounded (WS-SM SM8.C.8): boot declassifies nothing, so the
  -- post-boot audit trail is the empty default — trivially within capacity.
  have hAuditBounded : SeLe4n.Kernel.auditLogBounded
      ist.state.declassificationAuditLog := by
    rw [hAudit]
    exact SeLe4n.Model.default_auditLogBounded
  -- 17. runQueueRefined: the caller's hypothesis.
  -- 18. liveMappingsRecorded (WS-ZA ZA5.4 parts 37 and 39; WS-SX SX5.3): the
  -- caller's hypothesis — every mapping a boot root carries under an epoch (the
  -- root task's IPC buffer, which the boot maps) is recorded on the root CNode's
  -- frame capability, and no thread's space slot records one.
  -- 19. releaseQueueRefined (WS-ZA ZA6.3): the caller's hypothesis.
  -- 20. refillsSound (WS-ZA ZA6.4): the caller's hypothesis.
  -- 21. yieldLinksAgree (WS-ZA ZA6.6): no boot thread yields to a context and
  -- no boot context is yielded from, so every code is 0 and no link is open.
  have hYield : ist.state.yieldLinksAgree := SystemState.yieldLinksAgree_of_clear fun k => by
    cases hO : ist.state.objects[k]? with
    | none => rfl
    | some o =>
      cases o with
      | tcb t =>
        show (t.yieldToCode, 0) = (0, 0)
        rw [((hShape _ _ hO).2.2.2.1 t rfl).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      | schedContext sc =>
        show (0, sc.yieldFromCode) = (0, 0)
        rw [((hShape _ _ hO).2.2.2.2.2.1 sc rfl).2.2.2.2.2.1]
      | _ => rfl
  -- 22. bookkeepingAgrees (WS-UC UC2): every intermediate state carries the
  -- agreement, and (WS-SX SX53.1) the caller supplies the pools' freshness,
  -- placement and count, which bounds the object count.
  -- 23. notificationLinksAgree (WS-SX SX8.3): no boot notification is bound
  -- to a context and no boot context to a notification, so every code is 0.
  have hNtfnLinks : notificationLinksAgree ist.state := notificationLinksAgree_of_clear fun k => by
    cases hO : ist.state.objects[k]? with
    | none => rfl
    | some o =>
      cases o with
      | notification n =>
        show (n.schedContextCode, 0) = (0, 0)
        rw [((hShape _ _ hO).2.1 n rfl).2.2.2.2]
      | schedContext sc =>
        show (0, sc.notificationCode) = (0, 0)
        rw [((hShape _ _ hO).2.2.2.2.2.1 sc rfl).2.2.2.2.2.2]
      | _ => rfl
  -- Compose all 23 components
  exact ⟨h1, hCapBundle, ⟨h1.1, hCapBundle, hIpcFull⟩, hCouplingBundle,
         hLifeBundle, hServiceBundle, hVspaceBundle, hCrossBundle, hTlbBundle, hExtBundle,
         hNtfnWaiter, hPBBundle, hPerCoreTlbBundle, hPerCoreICacheBundle, hAckBounded,
         hAuditBounded, hRun, hMappings, hRel, hRefill, hYield, ⟨ist.hLifecycleConsistent, hFresh, hPlaced, hCounted, hIndexed⟩, hNtfnLinks⟩

/-- WS-ZA ZA6.8: **a boot-shaped state keeps no linked thread current or
resident** — no boot thread yields to a context, so every yield-to code is 0
(`bootObjectShapeOffLinks`), whichever threads the cores run or hold. -/
theorem yieldLinkedNotResident_of_bootShape (ist : IntermediateState)
    (hShape : ∀ (oid : SeLe4n.ObjId) (obj : KernelObject),
      ist.state.objects[oid]? = some obj → bootObjectShapeOffLinks obj) :
    ist.state.yieldLinkedNotResident :=
  SystemState.yieldLinkedNotResident_of_codesClear fun k => by
    cases hO : ist.state.objects[k]? with
    | none => rfl
    | some o =>
      cases o with
      | tcb t =>
        show t.yieldToCode = 0
        exact ((hShape _ _ hO).2.2.2.1 t rfl).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      | _ => rfl

-- ============================================================================
-- WS-RR RR5.13 / PR #889 review: results that read the object store through
-- `foldObjects_objects_reachable`, placed after it
-- ============================================================================

/-- **WS-RR RR5.13** (PR #889 review): a successful checked boot's idle slots are
    **empty** — the hypothesis `bootFromPlatformCheckedWithIdleThreads_preserves_platform_objects`
    used to take is now a consequence of the boot succeeding, because the
    reservation is decided on the validation path. -/
theorem bootFromPlatformChecked_ok_idleSlotsFreshAt (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    idleSlotsFreshAt ist := by
  obtain ⟨hWf, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  have hRes := PlatformConfig.wellFormed_idleSlotsReserved config hWf
  have hFresh := idleSlotsFreshAt_of_idleSlotsReserved config hRes
  intro c
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, hSome, rfl⟩
  · rw [bootEnableInterruptsOp_objects_eq]
    exact hFresh c
  · rw [bootEnableInterruptsOp_objects_eq]
    have hVs := idleSlotsReserved_bootVSpaceRoot config hRes entry hSome
    rw [installBootVSpaceRoot_objects_ne _ _ _ _ _
      (idleThreadId_toObjId_ne_of_not_isIdleObjId entry.id hVs c).symm]
    exact hFresh c

/-- **WS-RR RR5.12** (the boot scheduler, characterised): the production boot
    state's scheduler is the default one — the checked boot leaves it
    (`bootFromPlatformChecked_ok_scheduler_eq`) and the idle fold writes no
    scheduler field (`foldl_storeIdleThread_scheduler`).  Every run queue is
    empty, no core has a current thread, every core is in domain `⟨0⟩`. -/
theorem bootFromPlatformCheckedWithIdleThreads_scheduler_eq (config : PlatformConfig)
    (ist' : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist') :
    ist'.state.scheduler = (default : SystemState).scheduler := by
  unfold bootFromPlatformCheckedWithIdleThreads at h
  cases hChecked : bootFromPlatformChecked config with
  | error e => rw [hChecked] at h; simp [Except.map] at h
  | ok ist =>
      rw [hChecked] at h
      injection h with h
      subst h
      rw [foldl_storeIdleThread_scheduler, bootFromPlatformChecked_ok_scheduler_eq config ist hChecked]

/-- **WS-RR RR5.12**: the boot state's per-core idle facts — for **every** core,
    the ready idle TCB is in the object store and the core's active domain is
    the idle thread's domain `⟨0⟩`.  These are what make the idle thread
    dispatchable from the selection fallback (`idleDispatchableOnCore`,
    `Scheduler/Operations/PerCoreIdle.lean`): the idle thread is reachable
    without being queued. -/
theorem bootFromPlatformCheckedWithIdleThreads_idle_resident (config : PlatformConfig)
    (ist' : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist')
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    ist'.state.objects[(idleThreadId c).toObjId]? =
      some (KernelObject.tcb (readyIdleThread c)) ∧
    ist'.state.scheduler.activeDomainOnCore c = ⟨0⟩ := by
  refine ⟨?_, ?_⟩
  · unfold bootFromPlatformCheckedWithIdleThreads at h
    cases hChecked : bootFromPlatformChecked config with
    | error e => rw [hChecked] at h; simp [Except.map] at h
    | ok ist =>
        rw [hChecked] at h
        injection h with h
        subst h
        exact foldl_storeIdleThread_installs c _ ist (SeLe4n.Kernel.Concurrency.mem_allCores c)
  · rw [bootFromPlatformCheckedWithIdleThreads_scheduler_eq config ist' h]
    exact (default_state_perCoreInitialized c).2.2.2.1

/-- **WS-RR RR5.12** (the boot queue, characterised): on **every** core, the
    production boot state's run queue is empty.  No thread is runnable from a
    queue at boot: the idle thread runs from the selection fallback, and every
    thread the platform config names waits for a resume, a wake or a dispatch
    that the model's transitions account for. -/
theorem bootFromPlatformCheckedWithIdleThreads_runQueueOnCore_eq (config : PlatformConfig)
    (ist' : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist')
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    ist'.state.scheduler.runQueueOnCore c = SeLe4n.Kernel.RunQueue.empty := by
  rw [bootFromPlatformCheckedWithIdleThreads_scheduler_eq config ist' h]
  exact (default_state_perCoreInitialized c).2.1

/-- **WS-RR RR5.12**: the boot run queues hold **no** thread — in particular no
    idle thread, which is seL4's posture (an idle thread is never queued). -/
theorem bootFromPlatformCheckedWithIdleThreads_not_mem_runQueueOnCore (config : PlatformConfig)
    (ist' : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist')
    (c : SeLe4n.Kernel.Concurrency.CoreId) (tid : SeLe4n.ThreadId) :
    tid ∉ (ist'.state.scheduler.runQueueOnCore c).toList := by
  rw [bootFromPlatformCheckedWithIdleThreads_runQueueOnCore_eq config ist' h c,
    SeLe4n.Kernel.RunQueue.mem_toList_iff_mem]
  exact SeLe4n.Kernel.RunQueue.not_mem_empty tid

/-- **WS-RR RR5.13** (purely additive): the idle store overwrites **no**
    platform object.

    `Builder.createObject` inserts, and `ObjectStore.insert` overwrites on key
    collision, so a config object placed in the idle `ObjId` range would be
    silently clobbered by the boot fold.  The first cut of this theorem took an
    `idleSlotsFreshAt` hypothesis that nothing on the live path discharged (PR
    #889 review); the reservation is now part of `PlatformConfig.wellFormed`,
    so a successful checked boot *is* fresh
    (`bootFromPlatformChecked_ok_idleSlotsFreshAt`) and the theorem takes
    nothing beyond the two boots.

    Stated over the *checked* boot's own base rather than `bootFromPlatform`'s so
    it composes with a caller holding a successful boot, which is the form the
    production wrapper has.  The store theorems above hold unconditionally;
    this one is what says the addition is not also a removal. -/
theorem bootFromPlatformCheckedWithIdleThreads_preserves_platform_objects
    (config : PlatformConfig) (ist ist' : IntermediateState)
    (hChecked : bootFromPlatformChecked config = .ok ist)
    (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist')
    (oid : SeLe4n.ObjId) (o : KernelObject)
    (hPlat : ist.state.objects[oid]? = some o) :
    ist'.state.objects[oid]? = some o := by
  have hFresh := bootFromPlatformChecked_ok_idleSlotsFreshAt config ist hChecked
  rw [bootFromPlatformCheckedWithIdleThreads_map_ok config ist hChecked] at h
  injection h with h
  subst h
  rw [foldl_storeIdleThread_objects_frame_of_not_idle
    SeLe4n.Kernel.Concurrency.allCores ist oid (fun c' _ hEq => ?_)]
  · exact hPlat
  · -- If `oid` were an idle slot, freshness (`= none`) would contradict `hPlat`.
    have hAt : ist.state.objects[(idleThreadId c').toObjId]? = some o := by
      rw [hEq]; exact hPlat
    rw [hFresh c'] at hAt
    simp at hAt

/-- PR #889 review round 5: after the declared-cores boot, a core the binding
    does **not** declare has no idle object at all — the checked boot leaves
    every model idle slot fresh (`bootFromPlatformChecked_ok_idleSlotsFreshAt`,
    by the model-wide reservation) and the fold writes only the declared cores'
    slots (`foldl_storeIdleThread_objects_frame`).  The reservation's other
    half: an undeclared core's slot is *absent*, not available, so no
    capability can resolve to it (`syscallResolveCap_ok_not_reserved`) and no
    config object can be dispatched from it. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_undeclared_idle_absent
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist)
    (c : SeLe4n.Kernel.Concurrency.CoreId) (hc : c ∉ cores) :
    ist.state.objects[(idleThreadId c).toObjId]? = none := by
  cases hChecked : bootFromPlatformChecked config with
  | error e =>
    rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config e hChecked] at h
    cases h
  | ok base =>
    have hNd := bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config ist h
    rw [bootFromPlatformCheckedWithIdleThreadsFor_map_ok cores config base hChecked
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared cores config ist h)
      hNd] at h
    injection h with h
    subst h
    rw [foldl_storeIdleThread_objects_frame cores base c
      (fun c' hc' hEq => hc (hEq ▸ hc'))]
    exact bootFromPlatformChecked_ok_idleSlotsFreshAt config base hChecked c

-- ============================================================================
-- WS-BP BP3.3: every configured object is in the boot state, at its own id
-- ============================================================================

/-- **WS-BP BP3.3**: the transparent duplicate check is `List.Nodup`. -/
private theorem listAllDistinct_eq_true_iff {α : Type} [DecidableEq α] (l : List α) :
    listAllDistinct l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [listAllDistinct]
  | cons x xs ih =>
      simp only [listAllDistinct, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ih]
      simp

/-- **WS-BP BP3.3**: a well-formed config's object ids are pairwise distinct. -/
theorem PlatformConfig.wellFormed_objectIds_pairwise (config : PlatformConfig)
    (h : config.wellFormed = true) :
    config.initialObjects.Pairwise (fun a b => a.id ≠ b.id) := by
  have hU := config.wellFormed_objectIdsUnique h
  rw [objectIdsUnique_eq_transparent, objectIdsUniqueTransparent,
    listAllDistinct_eq_true_iff, List.Nodup, List.pairwise_map] at hU
  exact hU.imp fun hNe hEq => hNe (congrArg SeLe4n.ObjId.toNat hEq)

/-- **The boot installs every configured interface, and no other**: a
configuration that passes the interface check (`bootInterfacesWellFormed`:
distinct ids, at most `maxInterfaces` of them) has each interface in the boot
state's registry under its own id, and an id no interface names reads as
absent.  The bound is what makes this hold: the registry is a sorted array of
at most `maxInterfaces` entries, so the check is the boot's, not the
registry's. -/
theorem bootFromPlatform_interfaceRegistry_get? (config : PlatformConfig)
    (h : bootInterfacesWellFormed config = true) (k : SeLe4n.InterfaceId) :
    (bootFromPlatform config).state.interfaceRegistry.get? k =
      config.initialInterfaces.find? (fun s => s.ifaceId == k) := by
  unfold bootInterfacesWellFormed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hDistinct, -⟩, hLen⟩ := h
  rw [listAllDistinct_eq_true_iff, List.Nodup, List.pairwise_map] at hDistinct
  rw [bootFromPlatform_interfaceRegistry_eq,
    InterfaceRegistry.get?_foldl_insert _ _
      (hDistinct.imp fun hNe hEq => hNe (congrArg SeLe4n.InterfaceId.val hEq))
      (by rw [maxInterfaces_eq]; show 0 + _ ≤ _; omega),
    show (default : SystemState).interfaceRegistry = {} from rfl,
    InterfaceRegistry.get?_emptyCollection, Option.or_none]

/-- **WS-BP BP3.3**: the object fold leaves a key no entry names alone. -/
theorem foldObjects_objects_ne (objs : List ObjectEntry) (ist : IntermediateState)
    (oid : SeLe4n.ObjId) (h : ∀ e ∈ objs, e.id ≠ oid) :
    (foldObjects objs ist).state.objects[oid]? = ist.state.objects[oid]? := by
  induction objs generalizing ist with
  | nil => rfl
  | cons e rest ih =>
      show (foldObjects rest (createBootObject ist e)).state.objects[oid]? = _
      rw [ih _ (fun e' hMem => h e' (List.mem_cons_of_mem _ hMem)), createBootObject_objects]
      exact ObjectStore.getElem?_insert_ne _ _ (Ne.symm (h e List.mem_cons_self))
        ist.hAllTables.objects.1

/-- **WS-BP BP3.3**: over entries with pairwise-distinct ids, the object fold
    leaves every entry at its own id. -/
theorem foldObjects_objects_of_mem (objs : List ObjectEntry) (ist : IntermediateState)
    (hUniq : objs.Pairwise (fun a b => a.id ≠ b.id)) (e : ObjectEntry) (hMem : e ∈ objs) :
    (foldObjects objs ist).state.objects[e.id]? = some e.obj := by
  induction objs generalizing ist with
  | nil => cases hMem
  | cons x rest ih =>
      rw [List.pairwise_cons] at hUniq
      show (foldObjects rest (createBootObject ist x)).state.objects[e.id]? = _
      rcases List.mem_cons.mp hMem with rfl | hRest
      · rw [foldObjects_objects_ne _ _ _ (fun e' hE' => (hUniq.1 e' hE').symm),
          createBootObject_objects]
        exact ObjectStore.getElem?_insert_self _ _ _ ist.hAllTables.objects.1
      · exact ih _ hUniq.2 hRest

/-- **WS-BP BP3.3**: a successful checked boot rejected no colliding boot root
    — the gate's fact, read off the result. -/
theorem bootFromPlatformChecked_ok_bootVSpaceRootObjIdDistinct (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    bootVSpaceRootObjIdDistinct config = true := by
  unfold bootFromPlatformChecked at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · rename_i hD; exact hD
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **WS-BP BP3.3**: **every configured object is in a successful checked
    boot's state, at its own id.**  The object ids are distinct
    (`wellFormed`), the fold installs each (`foldObjects_objects_of_mem`), the
    binding's root is installed at an id no entry names
    (`bootVSpaceRootObjIdDistinct`), and enabling interrupts touches no object.
    What a configuration names is what the boot built — the fact a deployment's
    witness threads, root task and untypeds are read off. -/
theorem bootFromPlatformChecked_ok_objects_of_mem (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist)
    (e : ObjectEntry) (hMem : e ∈ config.initialObjects) :
    ist.state.objects[e.id]? = some e.obj := by
  have hDist := bootFromPlatformChecked_ok_bootVSpaceRootObjIdDistinct config ist h
  obtain ⟨hWf, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  have hBase : (bootFromPlatform config).state.objects[e.id]? = some e.obj := by
    unfold bootFromPlatform
    rw [applyMachineConfig_objects_eq, foldInterfaces_objects]
    exact foldObjects_objects_of_mem _ _ (config.wellFormed_objectIds_pairwise hWf) e hMem
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, hSome, rfl⟩
  · rw [bootEnableInterruptsOp_objects_eq]; exact hBase
  · rw [bootEnableInterruptsOp_objects_eq, installBootVSpaceRoot_objects_ne]
    · exact hBase
    · intro hEq
      unfold bootVSpaceRootObjIdDistinct at hDist
      rw [hSome] at hDist
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hDist
      exact hDist e hMem hEq.symm

/-- **WS-BP BP3.3**: ...and the idle store on any core list keeps it there —
    a configured object is never at an idle slot (`idleSlotsReserved`). -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_objects_of_mem
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist)
    (e : ObjectEntry) (hMem : e ∈ config.initialObjects) :
    ist.state.objects[e.id]? = some e.obj := by
  cases hChecked : bootFromPlatformChecked config with
  | error err =>
    rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config err hChecked] at h
    cases h
  | ok base =>
    have hNd := bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config ist h
    rw [bootFromPlatformCheckedWithIdleThreadsFor_map_ok cores config base hChecked
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared cores config ist h)
      hNd] at h
    injection h with h
    subst h
    obtain ⟨hWf, _, _⟩ := bootFromPlatformChecked_ok_shape config base hChecked
    have hRes := PlatformConfig.wellFormed_idleSlotsReserved config hWf
    have hNotIdle : SeLe4n.Kernel.isIdleObjId e.id = false := by
      unfold idleSlotsReserved at hRes
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hRes
      exact (hRes.1 e hMem).1
    rw [foldl_storeIdleThread_objects_frame_of_not_idle cores base e.id
      (fun c _ => SeLe4n.Kernel.idleThreadId_toObjId_ne_of_not_isIdleObjId e.id hNotIdle c)]
    exact bootFromPlatformChecked_ok_objects_of_mem config base hChecked e hMem


-- ============================================================================
-- PR #889 review: the boot state is `threadStateConsistent`
-- ============================================================================

/-- **WS-RR RR5.11** (PR #889 review): the boot state's idle TCBs carry the
    thread state the classification infers for them.

    The store writes `readyIdleThread c` (`threadState := .Ready`); on the boot
    state idle `c` is in no core's current slot
    (`bootFromPlatformCheckedWithIdleThreads_currentAllNone`) and on no queue, and
    `inferThreadState` classifies an idle thread that is not running as `.Ready`:
    the idle thread is always dispatchable, from the selection fallback rather
    than from a queue. -/
theorem bootFromPlatformCheckedWithIdleThreads_idle_threadState (config : PlatformConfig)
    (ist' : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist')
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    inferThreadState ist'.state (idleThreadId c) (readyIdleThread c) =
      (readyIdleThread c).threadState := by
  rw [readyIdleThread_threadState]
  have hRun : threadRunningOnSomeCore ist'.state (idleThreadId c) = false := by
    unfold threadRunningOnSomeCore runningOnSomeCore
    rw [List.any_eq_false]
    intro c' _
    rw [bootFromPlatformCheckedWithIdleThreads_currentAllNone config ist' h c']
    simp
  simp [inferThreadState, hRun, isIdleThreadId_idleThreadId]

/-- **PR #889 review**, generalised at **WS-RR RR8.16**: every TCB a successful
    checked boot installs is a config entry that passed `bootSafeObjectCheck`, so
    it carries **every** field that check's soundness bridge establishes.  The boot
    VSpace root, when present, is not a TCB, and the interrupt-enable step frames
    the store.

    Stated at the whole clause rather than at a projection of it.  The original
    shape concluded only `threadState` and `ipcState` — the two fields
    `inferThreadState` reads — so the *other eight* fields the very same
    object-reachability argument establishes were unreachable without a second copy
    of that argument, which is this project's `a recognised set is not a derived
    set` rule applied to a conclusion.  RR8.16 needed
    `schedContextBinding = .unbound`, which was in the bridge and not in the
    theorem; `bootFromPlatformChecked_ok_tcb_inactive` is now this theorem's
    two-field corollary, so the argument exists once. -/
theorem bootFromPlatformChecked_ok_tcb_bootSafeFields (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist)
    (oid : SeLe4n.ObjId) (tcb : TCB)
    (hObj : ist.state.objects[oid]? = some (KernelObject.tcb tcb)) :
    tcb.pendingMessage = none ∧ tcb.ipcState = .ready ∧
      tcb.queueNext = none ∧ tcb.queuePrev = none ∧ tcb.queuePPrev = none ∧
      tcb.timeoutBudget = none ∧
      tcb.schedContextBinding = .unbound ∧
      tcb.replyObject = none ∧
      tcb.pendingReceiveReply = none ∧
      tcb.threadState = .Inactive ∧ tcb.runCoreCode = 0 ∧
      tcb.ntfnPrev = none ∧ tcb.ntfnNext = none ∧
      tcb.replyWaiterPrev = none ∧ tcb.replyWaiterNext = none ∧
      tcb.replyWaitersHead = none ∧ tcb.replyWaitersCount = 0 ∧
      bootSpaceSlotsSafe tcb ∧ tcb.yieldToCode = 0 ∧ tcb.pendingFault = none := by
  obtain ⟨_, hSafe, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  have hPlain : (bootFromPlatform config).state.objects[oid]? = some (KernelObject.tcb tcb) := by
    rcases hShape with ⟨_, rfl⟩ | ⟨entry, _, rfl⟩
    · rwa [bootEnableInterruptsOp_objects_eq] at hObj
    · rw [bootEnableInterruptsOp_objects_eq] at hObj
      by_cases hEq : entry.id = oid
      · subst hEq
        rw [installBootVSpaceRoot_objects_lookup] at hObj
        exact absurd hObj (by simp)
      · rwa [installBootVSpaceRoot_objects_ne _ _ _ _ _ hEq] at hObj
  have hLook' : (foldObjects config.initialObjects
      (bootInitial config)).state.objects[oid]? =
        some (KernelObject.tcb tcb) := by
    unfold bootFromPlatform at hPlain
    rwa [applyMachineConfig_objects_eq, foldInterfaces_objects] at hPlain
  rcases foldObjects_objects_reachable config.initialObjects _ _ _ hLook' with
    ⟨e, hMem, _, hEObj⟩ | hBase
  · have hCheck : bootSafeObjectCheck e.obj = true := List.all_eq_true.mp hSafe e hMem
    rw [hEObj] at hCheck
    exact (bootSafeObjectCheck_sound _ hCheck).2.2.2.1 tcb rfl
  · have hEmpty : (bootInitial config).state.objects[oid]? = none := by
      exact bootInitial_objects_getElem? _ _
    rw [hEmpty] at hBase
    simp at hBase

/-- WS-ZA ZA4.5: the checked boot's run queues agree with its threads' links —
its queues and ends are the default (empty) ones, and every configured TCB
claims no run-queue place (`bootSafeTcbCheck`). -/
theorem bootFromPlatformChecked_ok_runQueueRefined (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    ist.state.runQueueRefined := by
  have hSch := bootFromPlatformChecked_ok_scheduler_eq config ist h
  refine SystemState.runQueueRefined_of_default_queues (by rw [hSch]) (by rw [hSch])
    (fun t tcb hT => ?_)
  exact (bootFromPlatformChecked_ok_tcb_bootSafeFields config ist h _ tcb
    ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)).2.2.2.2.2.2.2.2.2.2.1

/-- WS-ZA ZA4.5: the idle fold keeps the run queues in agreement with the
threads' links, provided no queue holds an idle thread of the fold — each step's
stored TCB claims no place and no queue is written
(`storeIdleThreadOnCore_runQueueRefined`). -/
theorem foldl_storeIdleThread_runQueueRefined (L : List SeLe4n.Kernel.Concurrency.CoreId)
    (ist : IntermediateState) (hR : ist.state.runQueueRefined)
    (hOff : ∀ c ∈ L, ∀ c', (ist.state.scheduler.runQueueOnCore c').contains (idleThreadId c) = false) :
    (L.foldl storeIdleThread ist).state.runQueueRefined := by
  induction L generalizing ist with
  | nil => exact hR
  | cons x xs ih =>
    refine ih _ (storeIdleThreadOnCore_runQueueRefined ist.state x
      ist.hAllTables.objects.1 hR (hOff x List.mem_cons_self)) (fun c hc c' => ?_)
    rw [show (storeIdleThread ist x).state.scheduler = ist.state.scheduler from
      storeIdleThread_scheduler ist x]
    exact hOff c (List.mem_cons_of_mem _ hc) c'

/-- WS-ZA ZA4.5: and so does the idle boot's. -/
theorem bootFromPlatformCheckedWithIdleThreads_runQueueRefined (config : PlatformConfig)
    (ist' : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist') :
    ist'.state.runQueueRefined := by
  cases hChecked : bootFromPlatformChecked config with
  | error e =>
    unfold bootFromPlatformCheckedWithIdleThreads at h
    rw [hChecked] at h; simp [Except.map] at h
  | ok ist =>
    rw [bootFromPlatformCheckedWithIdleThreads_map_ok config ist hChecked] at h
    injection h with h
    subst h
    refine foldl_storeIdleThread_runQueueRefined _ ist
      (bootFromPlatformChecked_ok_runQueueRefined config ist hChecked) (fun c _ c' => ?_)
    have hE : ist.state.scheduler.runQueueOnCore c' = SeLe4n.Kernel.RunQueue.empty := by
      rw [bootFromPlatformChecked_ok_scheduler_eq config ist hChecked]
      exact (default_state_perCoreInitialized c').2.1
    rw [hE]
    exact SeLe4n.Kernel.RunQueue.contains_false_of_not_mem (SeLe4n.Kernel.RunQueue.not_mem_empty _)

/-- **PR #889 review**: every TCB a successful checked boot installs is `.Inactive`
    with a `.ready` IPC state — the two fields `inferThreadState` reads for a thread
    that is neither current nor queued.  The two-field projection of
    `bootFromPlatformChecked_ok_tcb_bootSafeFields`, which carries the rest. -/
theorem bootFromPlatformChecked_ok_tcb_inactive (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist)
    (oid : SeLe4n.ObjId) (tcb : TCB)
    (hObj : ist.state.objects[oid]? = some (KernelObject.tcb tcb)) :
    tcb.threadState = .Inactive ∧ tcb.ipcState = .ready :=
  let hTcb := bootFromPlatformChecked_ok_tcb_bootSafeFields config ist h oid tcb hObj
  ⟨hTcb.2.2.2.2.2.2.2.2.2.1, hTcb.2.1⟩

/-- On the plain checked boot no TCB sits in an idle thread's slot: the
    well-formedness gate reserves those slots (`idleSlotsReserved`). -/
theorem bootFromPlatformChecked_ok_tcb_not_idle (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist)
    (oid : SeLe4n.ObjId) (tcb : TCB)
    (hObj : ist.state.objects[oid]? = some (KernelObject.tcb tcb)) :
    isIdleThreadId ⟨oid.toNat⟩ = false := by
  obtain ⟨hWf, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  have hPlain : (bootFromPlatform config).state.objects[oid]? = some (KernelObject.tcb tcb) := by
    rcases hShape with ⟨_, rfl⟩ | ⟨entry, _, rfl⟩
    · rwa [bootEnableInterruptsOp_objects_eq] at hObj
    · rw [bootEnableInterruptsOp_objects_eq] at hObj
      by_cases hEq : entry.id = oid
      · subst hEq
        rw [installBootVSpaceRoot_objects_lookup] at hObj
        exact absurd hObj (by simp)
      · rwa [installBootVSpaceRoot_objects_ne _ _ _ _ _ hEq] at hObj
  have hLook' : (foldObjects config.initialObjects
      (bootInitial config)).state.objects[oid]? =
        some (KernelObject.tcb tcb) := by
    unfold bootFromPlatform at hPlain
    rwa [applyMachineConfig_objects_eq, foldInterfaces_objects] at hPlain
  rcases foldObjects_objects_reachable config.initialObjects _ _ _ hLook' with
    ⟨e, hMem, hId, _⟩ | hBase
  · have := idleSlotsReserved_initialObjects config
      (PlatformConfig.wellFormed_idleSlotsReserved config hWf) e hMem
    rw [hId] at this
    exact this
  · have hEmpty : (bootInitial config).state.objects[oid]? = none := by
      exact bootInitial_objects_getElem? _ _
    rw [hEmpty] at hBase
    simp at hBase

/-- **PR #889 review**: on the plain checked boot no thread is current and no
    thread is queued — the two `inferThreadState` tests, both `false`. -/
theorem bootFromPlatformChecked_ok_not_running_not_queued (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist)
    (tid : SeLe4n.ThreadId) :
    threadRunningOnSomeCore ist.state tid = false ∧
      threadQueuedOnSomeCore ist.state tid = false := by
  have hSched := bootFromPlatformChecked_ok_scheduler_eq config ist h
  constructor
  · unfold threadRunningOnSomeCore runningOnSomeCore
    rw [List.any_eq_false]
    intro c _
    rw [hSched]
    show ¬(((default : SchedulerState).currentOnCore c) == some tid) = true
    rw [(default_state_perCoreInitialized c).1]
    simp
  · unfold threadQueuedOnSomeCore runnableOnSomeCore
    rw [List.any_eq_false]
    intro c _
    rw [(bootFromPlatformChecked_ok_runQueueRefined config ist h c).queuedOn, hSched]
    show tid ∉ (default : SchedulerState).runQueueOnCore c
    rw [(default_state_perCoreInitialized c).2.1]
    exact SeLe4n.Kernel.RunQueue.not_mem_empty tid

/-- **PR #889 review**: the plain checked boot is `threadStateConsistent` —
    every installed TCB is a boot-safe config entry (`.Inactive`, IPC-ready),
    and on the default scheduler nothing is current or queued, so the
    classification agrees with the stored field on every object. -/
theorem bootFromPlatformChecked_ok_threadStateConsistent (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    threadStateConsistent ist.state := by
  intro oid tcb hObj
  obtain ⟨hInactive, hReady⟩ := bootFromPlatformChecked_ok_tcb_inactive config ist h oid tcb hObj
  obtain ⟨hRun, hQ⟩ := bootFromPlatformChecked_ok_not_running_not_queued config ist h ⟨oid.toNat⟩
  rw [hInactive]
  unfold inferThreadState
  rw [hRun, hQ, bootFromPlatformChecked_ok_tcb_not_idle config ist h oid tcb hObj, hReady]
  rfl

-- ============================================================================
-- WS-RR RR8.16: the boot state inhabits the two information-flow gate facts
-- ============================================================================

/-- **WS-RR RR8.16**: every TCB the *production* boot installs is IPC-quiescent and
    owns no scheduling context.

    Two populations, one conclusion.  A key the idle fold did not write holds a
    config entry that passed `bootSafeObjectCheck`
    (`bootFromPlatformChecked_ok_tcb_bootSafeFields`, whose `.ipcState = .ready` and
    `.schedContextBinding = .unbound` clauses are exactly these); a key it did write
    holds `readyIdleThread c`, which sets neither field and so carries the `TCB`
    record's own defaults, both by `rfl`.  `foldl_storeIdleThread_objects_cases` is
    what makes that a case analysis rather than a `Nodup` argument. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_tcb_quiescent
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist)
    (oid : SeLe4n.ObjId) (tcb : TCB)
    (hObj : ist.state.objects[oid]? = some (KernelObject.tcb tcb)) :
    tcb.ipcState = .ready ∧ tcb.schedContextBinding = .unbound := by
  cases hChecked : bootFromPlatformChecked config with
  | error e =>
    rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config e hChecked] at h
    cases h
  | ok base =>
    have hNd := bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config ist h
    rw [bootFromPlatformCheckedWithIdleThreadsFor_map_ok cores config base hChecked
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared cores config ist h)
      hNd] at h
    injection h with h
    subst h
    rcases foldl_storeIdleThread_objects_cases cores base oid _ hObj with hBase | ⟨c, _, hEq⟩
    · have hFields :=
        bootFromPlatformChecked_ok_tcb_bootSafeFields config base hChecked oid tcb hBase
      exact ⟨hFields.2.1, hFields.2.2.2.2.2.2.1⟩
    · injection hEq with hEq
      subst hEq
      exact ⟨rfl, rfl⟩

/-- **WS-RR RR8.16**: the boot state satisfies `blockedSenderLabelsEqual`, for
    **every** labelling context.

    The base case, and the reason it is unconditional in `ctx`: a state with no
    blocked sender constrains no label, so the predicate's antecedent is empty rather
    than its conclusion cheap.  With this, the transport family in
    `InformationFlow/Invariant/Composition.lean` carries the fact forward from a real
    state instead of from a hypothesis — which is what the PR #897 review found
    missing, and what this project's own rule demands of a stated fact: *a hypothesis
    nothing exhibits is indistinguishable from one that cannot hold.* -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_blockedSenderLabelsEqual
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist)
    (ctx : LabelingContext) :
    blockedSenderLabelsEqual ctx ist.state := by
  refine blockedSenderLabelsEqual_of_none_blocked ?_
  intro tid t epId hLook
  have hReady :=
    (bootFromPlatformCheckedWithIdleThreadsFor_ok_tcb_quiescent cores config ist h
      tid.toObjId t (lookupTcb_some_objects ist.state tid t hLook)).1
  rw [hReady]
  exact ⟨by simp, by simp⟩

/-- **WS-RR RR8.16**: the boot state satisfies `donationOwnerFlowsToHolder`, for
    **every** labelling context.

    Vacuous for the same structural reason and not by coincidence: `bootSafeTcbCheck`
    refuses a bound config TCB and the idle fold installs an unbound one, so
    `replyDonationReturn?` answers `none` at every thread — a donation is something
    the kernel *mints*, and a boot state has minted none. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_donationOwnerFlowsToHolder
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist)
    (ctx : LabelingContext) :
    donationOwnerFlowsToHolder ctx ist.state := by
  intro holder owner scId hRes
  have hNone : replyDonationReturn? ist.state holder = none := by
    unfold replyDonationReturn?
    cases hLook : lookupTcb ist.state holder with
    | none => rfl
    | some t =>
      have hUnbound :=
        (bootFromPlatformCheckedWithIdleThreadsFor_ok_tcb_quiescent cores config ist h
          holder.toObjId t (lookupTcb_some_objects ist.state holder t hLook)).2
      simp only [hUnbound]
  rw [hNone] at hRes
  exact absurd hRes (by simp)

/-- **WS-RR RR8.16**: the all-cores production boot — the one
    `bootAndInitialiseFromPlatform` runs — inhabits both facts.  The declared-list
    form at `allCores` (`bootFromPlatformCheckedWithIdleThreadsFor_allCores`). -/
theorem bootFromPlatformCheckedWithIdleThreads_flowGateFacts
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist)
    (ctx : LabelingContext) :
    blockedSenderLabelsEqual ctx ist.state ∧
      donationOwnerFlowsToHolder ctx ist.state := by
  rw [← bootFromPlatformCheckedWithIdleThreadsFor_allCores] at h
  exact ⟨bootFromPlatformCheckedWithIdleThreadsFor_blockedSenderLabelsEqual _ config ist h ctx,
    bootFromPlatformCheckedWithIdleThreadsFor_donationOwnerFlowsToHolder _ config ist h ctx⟩

/-- **PR #889 review**: two states that neither run nor queue `tid` classify it
    identically — `inferThreadState` then reads only the TCB's own IPC state. -/
theorem inferThreadState_eq_of_not_running_not_queued (st₁ st₂ : SystemState)
    (tid : SeLe4n.ThreadId) (tcb : TCB)
    (h₁ : threadRunningOnSomeCore st₁ tid = false) (h₂ : threadQueuedOnSomeCore st₁ tid = false)
    (h₃ : threadRunningOnSomeCore st₂ tid = false) (h₄ : threadQueuedOnSomeCore st₂ tid = false) :
    inferThreadState st₁ tid tcb = inferThreadState st₂ tid tcb := by
  unfold inferThreadState
  rw [h₁, h₂, h₃, h₄]

/-- **PR #889 review** (the closure): the **production boot state** is
    `threadStateConsistent`.

    The finding was that `storeIdleThread` stored the dispatched idle form
    while queuing it, so every successful production boot installed a state the
    invariant rejected on every core — concealed by a harness that syncs the
    field before checking it, and installed raw by
    `bootAndInitialiseFromPlatform`.  Two things close it: the store writes the
    **ready** form (`readyIdleThread`, `.Ready`), whose classification the
    boot state matches (`bootFromPlatformCheckedWithIdleThreads_idle_threadState`);
    and every config TCB is `.Inactive` (`bootSafeObjectCheck`, PR #889 review)
    and stays so classified, because the idle store queues and dispatches
    nothing.  So the invariant holds of the state the kernel
    boots into, with no hypothesis beyond the boot. -/
theorem bootFromPlatformCheckedWithIdleThreads_threadStateConsistent (config : PlatformConfig)
    (ist' : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist') :
    threadStateConsistent ist'.state := by
  unfold bootFromPlatformCheckedWithIdleThreads at h
  cases hChecked : bootFromPlatformChecked config with
  | error e => rw [hChecked] at h; simp [Except.map] at h
  | ok ist =>
      rw [hChecked] at h
      injection h with h
      subst h
      have hIdleBoot := bootFromPlatformCheckedWithIdleThreads_map_ok config ist hChecked
      have hPlain := bootFromPlatformChecked_ok_threadStateConsistent config ist hChecked
      intro oid tcb hObj
      by_cases hIdle : ∃ c, (idleThreadId c).toObjId = oid
      · -- An idle slot: the object is the ready idle TCB, classified `.Ready`.
        obtain ⟨c, rfl⟩ := hIdle
        have hIdleObj := foldl_storeIdleThread_installs c SeLe4n.Kernel.Concurrency.allCores ist
          (SeLe4n.Kernel.Concurrency.mem_allCores c)
        rw [hIdleObj, Option.some.injEq, KernelObject.tcb.injEq] at hObj
        subst hObj
        exact (bootFromPlatformCheckedWithIdleThreads_idle_threadState config _ hIdleBoot c).symm
      · -- A config slot: framed by the fold, and classified as on the plain boot
        -- — nothing is current or queued on either state.
        have hFrame : ∀ c' ∈ SeLe4n.Kernel.Concurrency.allCores, (idleThreadId c').toObjId ≠ oid :=
          fun c' _ hEq => hIdle ⟨c', hEq⟩
        rw [foldl_storeIdleThread_objects_frame_of_not_idle
          SeLe4n.Kernel.Concurrency.allCores ist oid hFrame] at hObj
        have hStore := hPlain oid tcb hObj
        obtain ⟨hRun₁, hQ₁⟩ :=
          bootFromPlatformChecked_ok_not_running_not_queued config ist hChecked ⟨oid.toNat⟩
        have hRun₂ : threadRunningOnSomeCore
            (SeLe4n.Kernel.Concurrency.allCores.foldl storeIdleThread ist).state ⟨oid.toNat⟩
              = false := by
          unfold threadRunningOnSomeCore runningOnSomeCore
          rw [List.any_eq_false]
          intro c' _
          rw [bootFromPlatformCheckedWithIdleThreads_currentAllNone config _ hIdleBoot c']
          simp
        have hQ₂ : threadQueuedOnSomeCore
            (SeLe4n.Kernel.Concurrency.allCores.foldl storeIdleThread ist).state ⟨oid.toNat⟩
              = false := by
          unfold threadQueuedOnSomeCore runnableOnSomeCore
          rw [List.any_eq_false]
          intro c' _
          rw [(bootFromPlatformCheckedWithIdleThreads_runQueueRefined config _ hIdleBoot c').queuedOn]
          show (⟨oid.toNat⟩ : SeLe4n.ThreadId) ∉
            (SeLe4n.Kernel.Concurrency.allCores.foldl storeIdleThread
              ist).state.scheduler.runQueueOnCore c'
          rw [← SeLe4n.Kernel.RunQueue.mem_toList_iff_mem]
          exact bootFromPlatformCheckedWithIdleThreads_not_mem_runQueueOnCore config _ hIdleBoot c' _
        rw [hStore]
        exact inferThreadState_eq_of_not_running_not_queued _ _ _ _ hRun₁ hQ₁ hRun₂ hQ₂

/-- PR #889 review round 2: the inactive-flag relation the live decisions read
    (`threadInactiveFlagConsistent`) holds of the production boot state — a
    corollary of the full classification, which the boot establishes and the
    dispatch does not preserve (see `threadInactiveFlagConsistent`'s docstring
    and the register). -/
theorem bootFromPlatformCheckedWithIdleThreads_threadInactiveFlagConsistent
    (config : PlatformConfig) (ist' : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist') :
    threadInactiveFlagConsistent ist'.state :=
  threadStateConsistent_implies_threadInactiveFlagConsistent _
    (bootFromPlatformCheckedWithIdleThreads_threadStateConsistent config ist' h)

/-- **The idle boot's TCBs** (WS-ZA, `ct_not_in_q`): every TCB of the production
    idle boot state is either a configured thread — ready in IPC, `.Inactive`,
    on no run queue (`runCoreCode = 0`) — or one core's ready idle TCB. -/
theorem bootFromPlatformCheckedWithIdleThreads_tcb_cases (config : PlatformConfig)
    (ist' : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist')
    (oid : SeLe4n.ObjId) (tcb : TCB)
    (hObj : ist'.state.objects[oid]? = some (KernelObject.tcb tcb)) :
    (tcb.ipcState = .ready ∧ tcb.threadState = .Inactive ∧ tcb.runCoreCode = 0) ∨
      ∃ c, tcb = readyIdleThread c := by
  unfold bootFromPlatformCheckedWithIdleThreads at h
  cases hChecked : bootFromPlatformChecked config with
  | error e => rw [hChecked] at h; simp [Except.map] at h
  | ok ist =>
      rw [hChecked] at h
      injection h with h
      subst h
      rcases foldl_storeIdleThread_objects_cases _ ist oid _ hObj with hB | ⟨c, _, hEq⟩
      · have hF := bootFromPlatformChecked_ok_tcb_bootSafeFields config ist hChecked oid tcb hB
        exact Or.inl ⟨hF.2.1, hF.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2.1⟩
      · injection hEq with hEq
        exact Or.inr ⟨c, hEq⟩

/-- **The production boot state satisfies seL4's ready-queue invariant**
    (`currentDequeuedUnique`: `ct_not_in_q`, a current thread runs on one core,
    no idle thread is queued, every queued thread is runnable, every TCB's
    state fields agree, every core's idle thread is runnable).  Nothing is
    current and nothing is queued, so the current-thread and queue clauses are
    vacuous; the idle store makes every core's idle thread runnable; every
    configured thread is ready in IPC, so coherent; every core's idle thread is
    pinned to it, so homed there. -/
theorem bootFromPlatformCheckedWithIdleThreads_currentDequeuedUnique (config : PlatformConfig)
    (ist' : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist') :
    ist'.state.currentDequeuedUnique := by
  have hNone := bootFromPlatformCheckedWithIdleThreads_currentAllNone config ist' h
  have hCases : ∀ t tcb, ist'.state.getTcb? t = some tcb →
      tcb.ipcState = .ready ∧ tcb.runCoreCode = 0 := by
    intro t tcb hT
    rcases bootFromPlatformCheckedWithIdleThreads_tcb_cases config ist' h _ tcb
      ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) with ⟨hI, -, hR⟩ | ⟨c, rfl⟩
    · exact ⟨hI, hR⟩
    · exact ⟨rfl, rfl⟩
  have hNotQ : ∀ c t, ist'.state.queuedOn c t = false := by
    intro c t
    unfold SystemState.queuedOn
    cases hT : ist'.state.getTcb? t with
    | none => rfl
    | some tcb => simp only [(hCases t tcb hT).2]; simp
  refine ⟨fun c t ht => ?_, fun t _ c' => hNotQ c' t, fun c c' ht => ?_,
    fun c t hq => ?_, fun t tcb hT => .inl (hCases t tcb hT).1, fun c => ?_,
    fun c t ht => ?_, fun c t ht => ?_, fun c t hq => ?_, fun c => ?_⟩
  · rw [hNone c] at ht; cases ht
  · rw [hNone c'] at ht; cases ht
  · rw [hNotQ c t] at hq; cases hq
  · refine ⟨readyIdleThread c, (SystemState.getTcb?_eq_some_iff _ _ _).mpr
      (bootFromPlatformCheckedWithIdleThreads_idle_resident config ist' h c).1, rfl, ?_⟩
    simp
  · rw [hNone c] at ht; cases ht
  · rw [hNone c] at ht; cases ht
  · rw [hNotQ c t] at hq; cases hq
  · intro x hx
    rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr
      (bootFromPlatformCheckedWithIdleThreads_idle_resident config ist' h c).1] at hx
    cases hx
    rw [readyIdleThread_cpuAffinity]; rfl

-- ============================================================================
-- WS-RR RR7.27 — the DeviceTree → PlatformConfig bridge
--
-- Register §6 finding 46: `DeviceTree.fromDtbFull` is documented as production
-- DTB parsing, carries a correctness theorem, and had **zero consumers** —
-- there was no path from a bootloader's blob to anything the kernel boots
-- with.  This is that path's pure half.
--
-- What the device tree is *for* here is worth stating, because it is not what
-- a first reading suggests.  It does **not** supply the machine configuration
-- the kernel runs on: `bindPlatformConfig` binds the binding's own (PR #889
-- review round 7 — a caller must not be able to describe other hardware).  It
-- supplies the *board's own account of itself*, which the boot checks the
-- binding against: an image built for the BCM2712 that finds itself on a board
-- whose device tree does not describe the RAM and the MMIO the binding
-- declares is on the wrong hardware, and must refuse rather than program
-- peripherals that are not there.  What the account *does* decide is which
-- member of the binding's declared family is installed (PR #892 review round
-- 2, `PlatformBinding.bindMachineConfig`): the RPi5 ships in several RAM
-- sizes, and the largest variant the account covers is the one the boot runs
-- on.  The coverage vocabulary itself lives in `Boot/MemoryCoverage.lean`,
-- upstream of the bindings, so a binding can select by the same predicate the
-- bridge checks with.
-- ============================================================================

/-- **WS-RR RR7.27**: does the device tree describe a board with all the RAM
`mc` declares, at least as wide a physical address space?

Only the `.ram` regions are compared here, and that is not a narrowing — it is
what the two maps are *about*.  A device tree's `machineConfig.memoryMap` is
built by `DeviceTree.fromDtbFull` from the `/memory` nodes, which describe
DRAM; its peripherals are a separate surface (`DeviceTree.peripherals`,
discovered per node) and are checked by `deviceTreeCoversMmioRegions` below.
`.reserved` regions are the binding's statement about memory it will *not*
touch, and a board that does not carve out the same holes is not thereby
unusable.

Fail-closed by construction: anything the device tree does not mention is not
covered, so a blob that parses to an empty or partial map is refused. -/
def deviceTreeCoversMachineConfig (dt : DeviceTree) (mc : SeLe4n.MachineConfig) : Bool :=
  machineConfigCovers dt.machineConfig mc

/-- **PR #892 review round 2**: the device-tree check *is* the machine-level
coverage predicate at the device tree's own machine configuration — stated so
a binding that selects among its variants by `machineConfigCovers` and the
bridge that validates the board by `deviceTreeCoversMachineConfig` are asking
one question, and cannot drift apart. -/
theorem deviceTreeCoversMachineConfig_eq (dt : DeviceTree) (mc : SeLe4n.MachineConfig) :
    deviceTreeCoversMachineConfig dt mc = machineConfigCovers dt.machineConfig mc := rfl

/-- **WS-RR RR7.27**: is every MMIO window in `required` inside a peripheral the
device tree discovered **as that device**?

The other half of the board check, at the granularity the two sides actually
share: a binding names its MMIO windows one register block at a time
(`RPi5.mmioRegions` — the PL011, the GIC distributor, the GIC CPU interface),
and a device tree discovers peripherals the same way.  An image that would
program a GIC the board's own device tree does not have must refuse. -/
def deviceTreeCoversMmioRegions (dt : DeviceTree)
    (required : List RequiredMmioWindow) : Bool :=
  required.all fun w =>
    dt.peripherals.any fun d =>
      d.compatible.any (fun c => w.compatible.contains c)
        && d.base.toNat ≤ w.region.base.toNat
        && w.region.endAddr ≤ d.base.toNat + d.size

/-- **WS-RR RR7.27**: the bridge the finding names — a `PlatformConfig` whose
machine configuration is the device tree's and whose deployment half (the
initial objects and the boot VSpace root) is the caller's.

The split is the honest one: a device tree describes the *board*, and the
objects a deployment starts with are not on it. -/
def PlatformConfig.fromDeviceTree (dt : DeviceTree)
    (initialObjects : List ObjectEntry)
    (bootVSpaceRoot : Option BootVSpaceRootEntry) : PlatformConfig :=
  { initialObjects := initialObjects
    machineConfig := dt.machineConfig
    bootVSpaceRoot := bootVSpaceRoot }

/-- **WS-RR RR7.27**: the bridge carries the device tree's machine map through
unchanged — the property that makes the coverage check above a check *of the
board*. -/
@[simp] theorem PlatformConfig.fromDeviceTree_machineConfig (dt : DeviceTree)
    (initialObjects : List ObjectEntry)
    (bootVSpaceRoot : Option BootVSpaceRootEntry) :
    (PlatformConfig.fromDeviceTree dt initialObjects bootVSpaceRoot).machineConfig
      = dt.machineConfig := rfl

/-- **WS-RR RR7.27**: and the deployment half through unchanged. -/
@[simp] theorem PlatformConfig.fromDeviceTree_deployment (dt : DeviceTree)
    (initialObjects : List ObjectEntry)
    (bootVSpaceRoot : Option BootVSpaceRootEntry) :
    (PlatformConfig.fromDeviceTree dt initialObjects bootVSpaceRoot).initialObjects
      = initialObjects ∧
    (PlatformConfig.fromDeviceTree dt initialObjects bootVSpaceRoot).bootVSpaceRoot
      = bootVSpaceRoot := ⟨rfl, rfl⟩

/-- **WS-RR RR7.27**: hence a device tree whose map is the binding's own covers
it.  The witness that `deviceTreeCoversMachineConfig` is not vacuously false —
the shape a board matching its own binding produces. -/
theorem deviceTreeCoversMachineConfig_self (dt : DeviceTree) :
    deviceTreeCoversMachineConfig dt dt.machineConfig = true :=
  machineConfigCovers_self dt.machineConfig

/-- **WS-RR RR7.27**: the MMIO half is vacuous on an empty demand and
fail-closed on a non-empty one against a device tree that discovered nothing —
the direction that matters, since "no peripherals" is what a truncated or
foreign blob produces. -/
theorem deviceTreeCoversMmioRegions_no_peripherals (dt : DeviceTree)
    (required : List RequiredMmioWindow) (hEmpty : dt.peripherals = [])
    (hNonEmpty : required ≠ []) :
    deviceTreeCoversMmioRegions dt required = false := by
  unfold deviceTreeCoversMmioRegions
  cases required with
  | nil => exact absurd rfl hNonEmpty
  | cons r rest => simp [hEmpty]

-- ============================================================================
-- WS-BP BP3.5: the production boot's proof-layer invariant bundle
-- ============================================================================

/-! ### WS-BP BP3.5: the state the hardware boot installs satisfies the bundle

The state the hardware boot installs carries the binding's root and the
threads' roots, and the checked boot stores an idle thread on every declared
core on top.  This section discharges `proofLayerInvariantBundle_of_bootShape`'s
object, field, ASID, untyped and scheduler hypotheses for that state, one per
fact the boot establishes; the tree's comes from the linking
(`linkBootCapabilities_bootLinkedShape`):

* **every object is boot-shaped** — a boot-safe configured object, the
  binding's root (its checks), or a stored idle TCB;
* **the untouched fields are their defaults** — every step writes objects,
  the object index, lifecycle metadata or the ASID table, and nothing else;
* **the ASID table is consistent with the roots** — each install registers
  its root's ASID at a key nothing else holds, which is what the boot's ASID
  gate (`bootVSpaceAsidsDistinct`) and its object-id gates refuse to let fail;
* **the untyped regions are disjoint** — the configuration's placement
  conjunct, since nothing the checked boot adds is an untyped;
* **the scheduler's run-queue facts hold** — the boot core's queue is empty:
  no idle thread is queued. -/

/-- **WS-BP BP3.5**: a boot install writes objects, the object index,
    lifecycle metadata and the ASID table — none of the quiescent fields. -/
theorem createBootObject_bootQuiescentFields (ist : IntermediateState) (e : ObjectEntry)
    (h : bootQuiescentFields ist.state) : bootQuiescentFields (createBootObject ist e).state :=
  h

/-- **WS-SX SX53.2 part 3**: the boot root's install is a boot install plus
    the global-root field, which is none of the quiescent fields. -/
theorem installBootVSpaceRoot_bootQuiescentFields (ist : IntermediateState)
    (id : SeLe4n.ObjId) (vsr : VSpaceRoot) (hM : vsr.mappings.invExt)
    (h : bootQuiescentFields ist.state) :
    bootQuiescentFields (installBootVSpaceRoot ist id vsr hM).state :=
  h

/-- **WS-BP BP3.5**: enabling interrupts writes the machine state only. -/
theorem bootEnableInterruptsOp_bootQuiescentFields (ist : IntermediateState)
    (h : bootQuiescentFields ist.state) :
    bootQuiescentFields (bootEnableInterruptsOp ist).state :=
  h

/-- **WS-BP BP3.5**: the idle store is a store, and a store writes objects, the
    object index, lifecycle metadata and the ASID table. -/
theorem storeIdleThread_bootQuiescentFields (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) (h : bootQuiescentFields ist.state) :
    bootQuiescentFields (storeIdleThread ist c).state := by
  rw [storeIdleThread_state]
  unfold storeIdleThreadOnCore
  have hs := SystemState.storeObject_eq_withObjectStored
    ist.state (idleThreadId c).toObjId (KernelObject.tcb (readyIdleThread c))
  generalize ist.state.withObjectStored
    (idleThreadId c).toObjId (KernelObject.tcb (readyIdleThread c)) = st' at hs ⊢
  unfold storeObject at hs
  cases hs
  exact h

/-- **WS-BP BP3.5**: ...and so does the fold of it over any core list. -/
theorem foldl_storeIdleThread_bootQuiescentFields
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (h : bootQuiescentFields ist.state) :
    bootQuiescentFields (L.foldl storeIdleThread ist).state := by
  induction L generalizing ist with
  | nil => exact h
  | cons x xs ih => exact ih _ (storeIdleThread_bootQuiescentFields ist x h)

/-- **WS-BP BP3.5**: the unchecked boot leaves every quiescent field at its
    default. -/
theorem bootFromPlatform_bootQuiescentFields (config : PlatformConfig) :
    bootQuiescentFields (bootFromPlatform config).state :=
  ⟨bootFromPlatform_cdt_eq config,
   bootFromPlatform_tlb_eq config, bootFromPlatform_tlbShootdown_eq config,
   bootFromPlatform_perCoreTlb_eq config, bootFromPlatform_perCoreICache_eq config,
   bootFromPlatform_declassificationAuditLog_eq config⟩

/-- **WS-BP BP3.5**: a successful checked boot leaves every quiescent field at
    its default — the plain boot does, and the root install and the interrupt
    enable frame them. -/
theorem bootFromPlatformChecked_ok_bootQuiescentFields (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    bootQuiescentFields ist.state := by
  obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, _, rfl⟩
  · exact bootEnableInterruptsOp_bootQuiescentFields _
      (bootFromPlatform_bootQuiescentFields config)
  · exact bootEnableInterruptsOp_bootQuiescentFields _
      (installBootVSpaceRoot_bootQuiescentFields _ _ _ _
        (bootFromPlatform_bootQuiescentFields config))

/-- **WS-BP BP3.5**: a successful checked boot passed its ASID gate and its
    boot-root safety gate — the two gate facts the bundle reads, read off the
    result. -/
theorem bootFromPlatformChecked_ok_vspaceGates (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    bootVSpaceAsidsDistinct config = true ∧ bootVSpaceRootSafe config = true := by
  unfold bootFromPlatformChecked at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · split at h
              · split at h
                · exact ⟨by assumption, by assumption⟩
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **WS-BP BP3.5**: every object a successful checked boot installs is
    boot-shaped — a configured object passed `bootSafeObjectCheck`, and the
    binding's root passed `bootSafeVSpaceRootCheck`. -/
theorem bootFromPlatformChecked_ok_bootObjectShape (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    ∀ (oid : SeLe4n.ObjId) (obj : KernelObject),
      ist.state.objects[oid]? = some obj → bootObjectShape obj := by
  obtain ⟨_, hSafeChk, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  obtain ⟨_, hRootSafe⟩ := bootFromPlatformChecked_ok_vspaceGates config ist h
  have hBase : ∀ (oid : SeLe4n.ObjId) (obj : KernelObject),
      (bootFromPlatform config).state.objects[oid]? = some obj → bootObjectShape obj := by
    intro oid obj hObj
    refine bootSafeObject_bootObjectShape
      (bootFromPlatform_objects_bootSafe config ?_ oid obj hObj) ?_
    · intro e hMem
      exact bootSafeObjectCheck_sound _ (List.all_eq_true.mp hSafeChk e hMem)
    · intro vs hEq
      subst hEq
      exact (bootFromPlatform config).hPerObjectMappings oid vs hObj
  intro oid obj hObj
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, hSome, rfl⟩
  · rw [bootEnableInterruptsOp_objects_eq] at hObj
    exact hBase oid obj hObj
  · rw [bootEnableInterruptsOp_objects_eq] at hObj
    by_cases hEq : entry.id = oid
    · subst hEq
      rw [installBootVSpaceRoot_objects_lookup] at hObj
      cases hObj
      unfold bootVSpaceRootSafe at hRootSafe
      rw [hSome] at hRootSafe
      exact bootSafeVSpaceRoot_bootObjectShape
        ((SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRootCheck_iff _).mp hRootSafe)
    · rw [installBootVSpaceRoot_objects_ne _ _ _ _ _ hEq] at hObj
      exact hBase oid obj hObj

/-- **WS-SX SX5.3**: every address space the checked boot installs has a
    vacant mapping-epoch table — a configured root maps nothing
    (`bootSafeUserVSpaceRoot`) and the binding's root carries no epoch
    (`VSpaceRootTableRoom`) — so no mapping it holds was made by a capability
    (`SystemState.liveMappingsRecorded_of_epochsVacant`).  The boot shape asks
    only a well-formed epoch table, which the root-server stage's root, mapping
    the IPC buffer under epoch 0, has too. -/
theorem bootFromPlatformChecked_ok_epochsVacant (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    ∀ (oid : SeLe4n.ObjId) (vs : VSpaceRoot),
      ist.state.objects[oid]? = some (.vspaceRoot vs) → vs.mappingEpochs.vacant = true := by
  obtain ⟨_, hSafeChk, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  obtain ⟨_, hRootSafe⟩ := bootFromPlatformChecked_ok_vspaceGates config ist h
  have hBase : ∀ (oid : SeLe4n.ObjId) (vs : VSpaceRoot),
      (bootFromPlatform config).state.objects[oid]? = some (.vspaceRoot vs) →
        vs.mappingEpochs.vacant = true := by
    intro oid vs hObj
    have hSafe := bootFromPlatform_objects_bootSafe config (fun e hMem =>
      bootSafeObjectCheck_sound _ (List.all_eq_true.mp hSafeChk e hMem)) oid _ hObj
    exact (hSafe.2.2.2.2.1 vs rfl).2.2.2.2.2.1
  intro oid vs hObj
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, hSome, rfl⟩
  · rw [bootEnableInterruptsOp_objects_eq] at hObj
    exact hBase oid vs hObj
  · rw [bootEnableInterruptsOp_objects_eq] at hObj
    by_cases hEq : entry.id = oid
    · subst hEq
      rw [installBootVSpaceRoot_objects_lookup] at hObj
      cases hObj
      unfold bootVSpaceRootSafe at hRootSafe
      rw [hSome] at hRootSafe
      obtain ⟨_, _, _, _, _, hRoom, _⟩ :=
        (SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRootCheck_iff _).mp hRootSafe
      exact hRoom.2.2
    · rw [installBootVSpaceRoot_objects_ne _ _ _ _ _ hEq] at hObj
      exact hBase oid vs hObj

/-- **WS-SX SX53.2 part 3, part 8**: the boot shape's ASID half — the table's
    consistency with the roots — carries to a state that binds as the
    pre-state does, holds every root of the pre-state in place and no root the
    pre-state did not hold. -/
theorem asidShape_of_rootsKept {st st' : SystemState}
    (hL : st'.asidLookup = st.asidLookup)
    (hFwd : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (KernelObject.vspaceRoot root) →
      st'.objects[oid]? = some (KernelObject.vspaceRoot root))
    (hBack : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st'.objects[oid]? = some (KernelObject.vspaceRoot root) →
      st.objects[oid]? = some (KernelObject.vspaceRoot root))
    (h : Architecture.asidBindingsConsistent st) :
    Architecture.asidBindingsConsistent st' := by
  obtain ⟨h1, -, h4⟩ := h
  refine ⟨fun asid oid hA => ?_, SystemState.asidLookup_invalid _,
    fun oid root hR => h4 oid root (hBack oid root hR)⟩
  rw [hL] at hA
  obtain ⟨root, hr, ha⟩ := h1 asid oid hA
  exact ⟨root, hFwd oid root hr, ha⟩

/-- **WS-BP BP3.5**: untyped disjointness reads the untypeds alone, so a state
    whose untypeds are all another's inherits it. -/
theorem untypedRegionsDisjoint_of_untyped_subset {st st' : SystemState}
    (h : Kernel.untypedRegionsDisjoint st)
    (hSub : ∀ (oid : SeLe4n.ObjId) (ut : UntypedObject), st'.objects[oid]? = some (KernelObject.untyped ut) →
      st.objects[oid]? = some (KernelObject.untyped ut)) :
    Kernel.untypedRegionsDisjoint st' :=
  fun oid₁ oid₂ ut₁ ut₂ h₁ h₂ => h oid₁ oid₂ ut₁ ut₂ (hSub _ _ h₁) (hSub _ _ h₂)

/-- A CNode a successful checked boot holds is one the plain boot installed —
    the binding's root is not a CNode. -/
private theorem bootFromPlatformChecked_ok_cnode (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist)
    (oid : SeLe4n.ObjId) (cn : CNode)
    (hObj : ist.state.objects[oid]? = some (KernelObject.cnode cn)) :
    (bootFromPlatform config).state.objects[oid]? = some (KernelObject.cnode cn) := by
  obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, _, rfl⟩
  · rwa [bootEnableInterruptsOp_objects_eq] at hObj
  · rw [bootEnableInterruptsOp_objects_eq] at hObj
    by_cases hEq : entry.id = oid
    · subst hEq
      rw [installBootVSpaceRoot_objects_lookup] at hObj
      cases hObj
    · rwa [installBootVSpaceRoot_objects_ne _ _ _ _ _ hEq] at hObj

/-- **WS-BP BP3.5**: an untyped a successful checked boot holds is one the
    plain boot installed — the binding's root is not an untyped. -/
private theorem bootFromPlatformChecked_ok_untyped (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist)
    (oid : SeLe4n.ObjId) (ut : UntypedObject)
    (hObj : ist.state.objects[oid]? = some (KernelObject.untyped ut)) :
    (bootFromPlatform config).state.objects[oid]? = some (KernelObject.untyped ut) := by
  obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, _, rfl⟩
  · rwa [bootEnableInterruptsOp_objects_eq] at hObj
  · rw [bootEnableInterruptsOp_objects_eq] at hObj
    by_cases hEq : entry.id = oid
    · subst hEq
      rw [installBootVSpaceRoot_objects_lookup] at hObj
      cases hObj
    · rwa [installBootVSpaceRoot_objects_ne _ _ _ _ _ hEq] at hObj

/-- **Every object the plain boot installs is a configured object at its id.** -/
theorem bootFromPlatform_objects_of_config (config : PlatformConfig) (oid : SeLe4n.ObjId)
    (obj : KernelObject) (hB : (bootFromPlatform config).state.objects[oid]? = some obj) :
    ∃ e ∈ config.initialObjects, e.id = oid ∧ e.obj = obj := by
  unfold bootFromPlatform at hB
  rw [applyMachineConfig_objects_eq, foldInterfaces_objects] at hB
  have hB' : (foldObjects config.initialObjects
      (bootInitial config)).state.objects[oid]? = some obj := by
    exact hB
  rcases foldObjects_objects_reachable config.initialObjects _ oid obj hB' with hE | hE
  · exact hE
  · have hEmpty : (bootInitial config).state.objects[oid]? = none := by
      exact bootInitial_objects_getElem? _ _
    rw [hEmpty] at hE; cases hE


/-! ### WS-SX SX53.2 part 8: the boot's ASID bindings, read through its pool objects

The boot's table names its configured pool objects (`bootInitial`), and each
binds exactly the configured address spaces of its slot (`bootPoolsBound`), so
every ASID the boot binds is a configured address space's
(`bootAsidLookup_configured`), whatever else the state holds beside them. -/

/-- One configured object's binding names a root only where the array named it
    already or where the object is that root, of that ASID. -/
private theorem bootEntryBind_root? {k : Nat} {a : SeLe4n.ASID} (hk : a.poolSlot = k)
    (acc : AsidPoolEntries) (entry : ObjectEntry) {r : SeLe4n.ObjId}
    (h : (bootEntryBind k acc entry).root? a = some r) :
    acc.root? a = some r ∨
      (entry.id = r ∧ ∃ root : VSpaceRoot, entry.obj = .vspaceRoot root ∧ root.asid = a) := by
  unfold bootEntryBind at h
  cases hO : entry.obj with
  | vspaceRoot root =>
    simp only [hO] at h
    split at h
    · next hC =>
      by_cases hi : root.asid.entryIndex = a.entryIndex
      · have hEq : root.asid = a := SeLe4n.ASID.eq_of_slot_entry (hC.2.trans hk.symm) hi
        subst hEq
        rw [AsidPoolEntries.root?_write_self, asidEntryRoot?_word] at h
        exact .inr ⟨Option.some.inj h, root, rfl, rfl⟩
      · rw [AsidPoolEntries.root?_write_ne _ _ hi] at h
        exact .inl h
    · exact .inl h
  | _ => simp only [hO] at h; exact .inl h

/-- ...over a fold of configured objects. -/
private theorem foldl_bootEntryBind_root? {k : Nat} {a : SeLe4n.ASID} (hk : a.poolSlot = k)
    {r : SeLe4n.ObjId} :
    ∀ (objs : List ObjectEntry) (acc : AsidPoolEntries),
      (objs.foldl (bootEntryBind k) acc).root? a = some r →
      acc.root? a = some r ∨ ∃ e ∈ objs, e.id = r ∧
        ∃ root : VSpaceRoot, e.obj = .vspaceRoot root ∧ root.asid = a
  | [], _, h => .inl h
  | x :: xs, acc, h => by
    rcases foldl_bootEntryBind_root? hk xs _ h with h1 | ⟨e, he, h2⟩
    · rcases bootEntryBind_root? hk acc x h1 with h3 | h3
      · exact .inl h3
      · exact .inr ⟨x, List.mem_cons_self, h3⟩
    · exact .inr ⟨e, List.mem_cons_of_mem _ he, h2⟩

/-- **A boot pool binds only configured address spaces of its ASIDs**: every
    entry of the array `bootPoolEntries objs k` that names a root, for an ASID
    of slot `k`, names a configured address space of that ASID. -/
theorem bootPoolEntries_root? {objs : List ObjectEntry} {k : Nat} {a : SeLe4n.ASID}
    (hk : a.poolSlot = k) {r : SeLe4n.ObjId} (h : (bootPoolEntries objs k).root? a = some r) :
    ∃ e ∈ objs, e.id = r ∧ ∃ root : VSpaceRoot, e.obj = .vspaceRoot root ∧ root.asid = a := by
  rcases foldl_bootEntryBind_root? hk objs _ h with h0 | h0
  · rw [AsidPoolEntries.root?_fresh] at h0; cases h0
  · exact h0

/-- WS-SX SX53.2 part 8: **a boot pool names no reserved idle slot** when no
    configured object is one: each entry it binds names a configured address
    space (`bootPoolEntries_root?`). -/
theorem asidPoolReferencesReservedIdleSlot_bootPool {objs : List ObjectEntry} {k : Nat}
    (h : objs.all (fun e => !SeLe4n.Kernel.isIdleObjId e.id) = true) :
    asidPoolReferencesReservedIdleSlot { slot := k, entries := bootPoolEntries objs k } = false := by
  unfold asidPoolReferencesReservedIdleSlot
  rw [Bool.eq_false_iff]
  intro hAny
  rw [Array.any_eq_true] at hAny
  obtain ⟨i, hi, hW⟩ := hAny
  have hi' : i < asidPoolSize := by simpa using hi
  have hSlot : (SeLe4n.ASID.mk (k * asidPoolSize + i)).poolSlot = k := by
    show (k * asidPoolSize + i) / asidPoolSize = k
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < asidPoolSize),
      Nat.div_eq_of_lt hi', Nat.zero_add]
  have hIdx : (SeLe4n.ASID.mk (k * asidPoolSize + i)).entryIndex = i := by
    show (k * asidPoolSize + i) % asidPoolSize = i
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi']
  cases hR : asidEntryRoot? (bootPoolEntries objs k).toArray[i] with
  | none => rw [hR] at hW; cases hW
  | some r =>
    rw [hR] at hW
    have hRoot : (bootPoolEntries objs k).root? (SeLe4n.ASID.mk (k * asidPoolSize + i)) = some r := by
      unfold AsidPoolEntries.root?
      rw [← hR]
      congr 1
      simp only [Vector.getElem_toArray, hIdx]
    obtain ⟨e, he, hId, -⟩ := bootPoolEntries_root? hSlot hRoot
    have := List.all_eq_true.mp h e he
    rw [hId] at this
    simp only [Option.any_some] at hW
    rw [hW] at this; cases this

/-- WS-SX SX53.2 part 8: **the idle-slot check of a configuration built with
    `withBootAsidPools`**, read without its pools' arrays: each boot pool binds
    configured address spaces only, so it names a reserved slot only by its
    own id.  A deployment proves the check this way, not by evaluating each
    pool's array. -/
theorem idleSlotsReserved_withBootAsidPools {config : PlatformConfig} {objs : List ObjectEntry}
    {pools : List (Nat × SeLe4n.ObjId)} (hC : config.initialObjects = withBootAsidPools objs pools) :
    idleSlotsReserved config =
      (objs.all (fun e => !SeLe4n.Kernel.isIdleObjId e.id && !bootObjectReferencesReservedIdleSlot e.obj) &&
        pools.all (fun p => !SeLe4n.Kernel.isIdleObjId p.2) &&
        (match config.bootVSpaceRoot with
         | none => true
         | some entry => !SeLe4n.Kernel.isIdleObjId entry.id)) := by
  unfold idleSlotsReserved
  rw [hC, withBootAsidPools, List.all_append, List.all_map]
  cases hO : objs.all (fun e => !SeLe4n.Kernel.isIdleObjId e.id && !bootObjectReferencesReservedIdleSlot e.obj)
  · cases config.bootVSpaceRoot <;> simp only [Bool.false_and]
  · have hI : objs.all (fun e => !SeLe4n.Kernel.isIdleObjId e.id) = true := by
      rw [List.all_eq_true] at hO ⊢
      intro e he
      have := hO e he
      simp only [Bool.and_eq_true] at this
      exact this.1
    have hP : (pools.all ((fun e : ObjectEntry => !SeLe4n.Kernel.isIdleObjId e.id &&
          !bootObjectReferencesReservedIdleSlot e.obj) ∘ fun p => bootAsidPoolEntry objs p.1 p.2)) =
        pools.all (fun p => !SeLe4n.Kernel.isIdleObjId p.2) := by
      congr 1
      funext p
      simp only [Function.comp, bootAsidPoolEntry, bootObjectReferencesReservedIdleSlot,
        asidPoolReferencesReservedIdleSlot_bootPool hI, Bool.not_false, Bool.and_true]
    rw [hP]
    all_goals cases config.bootVSpaceRoot <;> rfl

/-- **Every ASID a state of the boot binds is a configured address space's**,
    when every pool object it holds is a configured one and every configured
    pool binds exactly the configured address spaces of its slot
    (`bootAsidsPooled_sound`): the lookup reads a pool object made for the
    ASID's slot (`SystemState.asidPoolView`), whose array is the boot's. -/
theorem bootAsidLookup_configured {st : SystemState} {objs : List ObjectEntry}
    (hPools : ∀ (pid : SeLe4n.ObjId) (p : AsidPool), st.objects[pid]? = some (.asidPool p) →
      ∃ e ∈ objs, e.obj = .asidPool p)
    (hBound : ∀ e ∈ objs, ∀ p : AsidPool, e.obj = .asidPool p → p.entries = bootPoolEntries objs p.slot)
    {a : SeLe4n.ASID} {oid : SeLe4n.ObjId} (hL : st.asidLookup a = some oid) :
    ∃ e ∈ objs, e.id = oid ∧ ∃ r : VSpaceRoot, e.obj = .vspaceRoot r ∧ r.asid = a := by
  unfold SystemState.asidLookup at hL
  split at hL
  · cases hL
  cases hView : st.asidPoolView a.poolSlot with
  | none => simp only [hView] at hL; cases hL
  | some ent =>
    simp only [hView] at hL
    unfold SystemState.asidPoolView at hView
    cases hP : st.asidPools.poolAt? a.poolSlot with
    | none => simp only [hP] at hView; cases hView
    | some pid =>
      simp only [hP] at hView
      cases hO : st.asidPoolAt? pid with
      | none => simp only [hO] at hView; cases hView
      | some p =>
        simp only [hO] at hView
        split at hView
        · next hs =>
          cases hView
          unfold SystemState.asidPoolAt? at hO
          cases hPo : st.objects[pid]? with
          | none => simp only [hPo] at hO; cases hO
          | some o =>
            simp only [hPo] at hO
            cases o <;> simp only [reduceCtorEq, Option.some.injEq] at hO
            subst hO
            obtain ⟨e, he, heo⟩ := hPools pid _ hPo
            rw [hBound e he _ heo, hs] at hL
            exact bootPoolEntries_root? rfl hL
        · cases hView

/-- The plain boot installs each configured object at its id, when the ids are
    distinct. -/
theorem bootFromPlatform_objects_of_mem (config : PlatformConfig)
    (hIds : config.initialObjects.Pairwise (fun a b => a.id ≠ b.id)) {e : ObjectEntry}
    (he : e ∈ config.initialObjects) :
    (bootFromPlatform config).state.objects[e.id]? = some e.obj := by
  unfold bootFromPlatform
  rw [applyMachineConfig_objects_eq, foldInterfaces_objects]
  exact foldObjects_objects_of_mem _ _ hIds e he

/-- **The plain boot's pool table names the configured pool objects**, each in
    the slot it is made for (`bootInitial`); no install writes it. -/
theorem bootFromPlatform_asidPools (config : PlatformConfig) :
    (bootFromPlatform config).state.asidPools =
      AsidPoolTable.withPools (bootPoolPairs config.initialObjects) := by
  unfold bootFromPlatform
  rw [applyMachineConfig_asidPools_eq, foldInterfaces_asidPools, foldObjects_asidPools]
  rfl

/-- **WS-BP BP3.5, WS-SX SX53.2 part 8**: the plain boot's ASID bindings are
    consistent with its roots when the configured ids are distinct: every
    binding is a configured address space's (`bootAsidLookup_configured`), and
    the object sweep admits a configured root only at a user ASID. -/
private theorem bootFromPlatform_asidBindingsConsistent (config : PlatformConfig)
    (hIds : config.initialObjects.Pairwise (fun a b => a.id ≠ b.id))
    (hSafe : config.initialObjects.all (fun entry => bootSafeObjectCheck entry.obj) = true)
    (hPool : bootAsidsPooled config = true) :
    Architecture.asidBindingsConsistent (bootFromPlatform config).state := by
  refine ⟨fun a oid hL => ?_, SystemState.asidLookup_invalid _, fun oid r hO hV => ?_⟩
  · obtain ⟨e, he, rfl, r, hr, hra⟩ := bootAsidLookup_configured
      (fun pid p hP => by
        obtain ⟨e, he, -, h⟩ := bootFromPlatform_objects_of_config config pid _ hP
        exact ⟨e, he, h⟩)
      (bootAsidsPooled_sound hPool).2.2.2.2 hL
    exact ⟨r, by rw [← hr]; exact bootFromPlatform_objects_of_mem config hIds he, hra⟩
  · -- WS-SX SX53.2 part 3: no configured root is unnamed — the object sweep
    -- admits a configured root only at a user ASID (`bootSafeUserVSpaceRoot`).
    obtain ⟨e, he, -, hr⟩ := bootFromPlatform_objects_of_config config oid _ hO
    have hChk := List.all_eq_true.mp hSafe e he
    rw [hr] at hChk
    have hPos := ((SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeUserVSpaceRootCheck_iff r).mp hChk).1
    rw [hV] at hPos
    exact absurd hPos (by decide)

/-- **WS-SX SX53.2 part 3, part 8: the kernel's boot address space binds
    nothing**: installed at a free id, it is no pool object and displaces none,
    so every lookup reads as before. -/
theorem installBootVSpaceRoot_asidLookup (ist : IntermediateState) (id : SeLe4n.ObjId)
    (vsr : VSpaceRoot) (hMappings : vsr.mappings.invExt) (hFree : ist.state.objects[id]? = none) :
    (installBootVSpaceRoot ist id vsr hMappings).state.asidLookup = ist.state.asidLookup :=
  SystemState.asidLookup_congr (SystemState.asidPoolView_congr rfl fun o => by
    unfold SystemState.asidPoolAt?
    by_cases h : id = o
    · subst h; rw [installBootVSpaceRoot_objects_lookup, hFree]
    · rw [installBootVSpaceRoot_objects_ne _ _ _ _ _ h])

/-- The binding's boot address space's id names no configured object. -/
private theorem bootFromPlatform_bootRoot_fresh (config : PlatformConfig)
    {entry : BootVSpaceRootEntry} (hSome : config.bootVSpaceRoot = some entry)
    (hDist : bootVSpaceRootObjIdDistinct config = true) :
    (bootFromPlatform config).state.objects[entry.id]? = none := by
  cases hL : (bootFromPlatform config).state.objects[entry.id]? with
  | none => rfl
  | some o =>
    exfalso
    obtain ⟨e, hMem, hId, -⟩ := bootFromPlatform_objects_of_config config _ _ hL
    unfold bootVSpaceRootObjIdDistinct at hDist
    rw [hSome] at hDist
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hDist
    exact hDist e hMem hId

/-- **WS-SX SX53.2 part 8: a successful checked boot binds as the plain boot
    does**: the kernel's boot address space, at an id no configured object
    holds (`bootVSpaceRootObjIdDistinct`), binds nothing
    (`installBootVSpaceRoot_asidLookup`), and the interrupt step writes no
    object. -/
theorem bootFromPlatformChecked_ok_asidLookup (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    ist.state.asidLookup = (bootFromPlatform config).state.asidLookup := by
  obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  have hDist := bootFromPlatformChecked_ok_bootVSpaceRootObjIdDistinct config ist h
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, hSome, rfl⟩
  · exact SystemState.asidLookup_of_objects_eq (bootEnableInterruptsOp_asidPools_eq _)
      (bootEnableInterruptsOp_objects_eq _)
  · rw [SystemState.asidLookup_of_objects_eq (bootEnableInterruptsOp_asidPools_eq _)
      (bootEnableInterruptsOp_objects_eq _)]
    exact installBootVSpaceRoot_asidLookup _ _ _ _ (bootFromPlatform_bootRoot_fresh config hSome hDist)

/-- **WS-BP BP3.5, WS-SX SX53.2 part 8**: a successful checked boot's ASID
    bindings are consistent with its roots — the configured roots and the
    binding's.  It binds as the plain boot does
    (`bootFromPlatformChecked_ok_asidLookup`); `bootVSpaceRootObjIdDistinct`
    keeps the binding's root off every bound one, and its gate admits it only
    with a vacant epoch table and no tables. -/
theorem bootFromPlatformChecked_ok_asidBindingsConsistent (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    Architecture.asidBindingsConsistent ist.state := by
  obtain ⟨hWf, hSafeChk, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  obtain ⟨-, hRootSafe⟩ := bootFromPlatformChecked_ok_vspaceGates config ist h
  have hDist := bootFromPlatformChecked_ok_bootVSpaceRootObjIdDistinct config ist h
  have hBase := bootFromPlatform_asidBindingsConsistent config
    (config.wellFormed_objectIds_pairwise hWf) hSafeChk (config.wellFormed_bootAsidsPooled hWf)
  have hLk := bootFromPlatformChecked_ok_asidLookup config ist h
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, hSome, rfl⟩
  · exact asidShape_of_rootsKept hLk
      (fun _ _ hr => by rw [bootEnableInterruptsOp_objects_eq]; exact hr)
      (fun _ _ hr => by rw [bootEnableInterruptsOp_objects_eq] at hr; exact hr) hBase
  · have hFresh := bootFromPlatform_bootRoot_fresh config hSome hDist
    obtain ⟨h1, -, h3⟩ := hBase
    refine ⟨fun a oid hA => ?_, SystemState.asidLookup_invalid _, fun oid r hr hV => ?_⟩
    · rw [hLk] at hA
      obtain ⟨root, hR, hRA⟩ := h1 a oid hA
      have hNe : entry.id ≠ oid := by
        intro e; subst e; rw [hFresh] at hR; cases hR
      refine ⟨root, ?_, hRA⟩
      rw [bootEnableInterruptsOp_objects_eq, installBootVSpaceRoot_objects_ne _ _ _ _ _ hNe]
      exact hR
    · rw [bootEnableInterruptsOp_objects_eq] at hr
      by_cases hEq : entry.id = oid
      · subst hEq
        rw [installBootVSpaceRoot_objects_lookup] at hr
        cases hr
        -- The binding's root, unnamed, carries no epoch and no table: the gate
        -- admits it only with a vacant epoch table and no tables.
        unfold bootVSpaceRootSafe at hRootSafe
        rw [hSome] at hRootSafe
        obtain ⟨_, _, _, _, _, hRoom, _⟩ :=
          (SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRootCheck_iff _).mp hRootSafe
        refine ⟨fun v => ?_, SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRootCheck_noTables hRootSafe⟩
        rw [RHTable_getElem?_eq_get?]
        exact RHTable.get?_none_of_vacant _ hRoom.2.2 v
      · rw [installBootVSpaceRoot_objects_ne _ _ _ _ _ hEq] at hr
        exact h3 oid r hr hV

/-- WS-SX SX53.2 part 4, part 8: **every ASID a successful checked boot binds
    is a configured address space's**: it binds as the plain boot does
    (`bootFromPlatformChecked_ok_asidLookup`), whose every pool object is a
    configured one binding the configured address spaces of its slot
    (`bootAsidLookup_configured`). -/
theorem bootFromPlatformChecked_ok_asidLookup_configured (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist)
    (a : SeLe4n.ASID) (oid : SeLe4n.ObjId) (hL : ist.state.asidLookup a = some oid) :
    ∃ e ∈ config.initialObjects, e.id = oid ∧
      ∃ r : VSpaceRoot, e.obj = .vspaceRoot r ∧ r.asid = a := by
  obtain ⟨hWf, -, -⟩ := bootFromPlatformChecked_ok_shape config ist h
  rw [bootFromPlatformChecked_ok_asidLookup config ist h] at hL
  exact bootAsidLookup_configured
    (fun pid p hP => by
      obtain ⟨e, he, -, h⟩ := bootFromPlatform_objects_of_config config pid _ hP
      exact ⟨e, he, h⟩)
    (bootAsidsPooled_sound (config.wellFormed_bootAsidsPooled hWf)).2.2.2.2 hL

/-- WS-SX SX53.2 part 4, part 8: **a successful checked boot's pool table names
    the configured pool objects**, each in the slot it is made for
    (`bootInitial`); no install writes it. -/
theorem bootFromPlatformChecked_ok_asidPools (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    ist.state.asidPools = AsidPoolTable.withPools (bootPoolPairs config.initialObjects) := by
  obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, _, rfl⟩
  · rw [bootEnableInterruptsOp_asidPools_eq]; exact bootFromPlatform_asidPools config
  · rw [bootEnableInterruptsOp_asidPools_eq]; exact bootFromPlatform_asidPools config

/-- WS-SX SX53.2 part 4: the idle install writes no ASID pool table. -/
private theorem storeIdleThread_asidPools (ist : IntermediateState)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    (storeIdleThread ist c).state.asidPools = ist.state.asidPools := by
  rw [storeIdleThread_state]
  unfold storeIdleThreadOnCore
  exact storeObject_asidPools (SystemState.storeObject_eq_withObjectStored _ _ _)

/-- WS-SX SX53.2 part 4: ...over the fold. -/
private theorem foldl_storeIdleThread_asidPools (L : List SeLe4n.Kernel.Concurrency.CoreId) :
    ∀ (ist : IntermediateState),
    (L.foldl storeIdleThread ist).state.asidPools = ist.state.asidPools := by
  induction L with
  | nil => intro ist; rfl
  | cons x xs ih =>
    intro ist
    rw [List.foldl_cons, ih _, storeIdleThread_asidPools ist x]

/-- WS-SX SX53.2 part 8: the idle stores, into free slots, keep every pool
    object: a slot they write held nothing and holds an idle TCB. -/
private theorem foldl_storeIdleThread_asidPoolAt? (L : List SeLe4n.Kernel.Concurrency.CoreId)
    (ist : IntermediateState)
    (hFresh : ∀ c ∈ L, ist.state.objects[(idleThreadId c).toObjId]? = none) (oid : SeLe4n.ObjId) :
    (L.foldl storeIdleThread ist).state.asidPoolAt? oid = ist.state.asidPoolAt? oid := by
  unfold SystemState.asidPoolAt?
  by_cases hI : ∃ c ∈ L, (idleThreadId c).toObjId = oid
  · obtain ⟨c, hc, rfl⟩ := hI
    rw [hFresh c hc]
    cases hP : (L.foldl storeIdleThread ist).state.objects[(idleThreadId c).toObjId]? with
    | none => rfl
    | some o =>
      rcases foldl_storeIdleThread_objects_cases L ist _ o hP with h0 | ⟨c', -, rfl⟩
      · rw [hFresh c hc] at h0; cases h0
      · rfl
  · rw [foldl_storeIdleThread_objects_frame_of_not_idle L ist oid (fun c hc h => hI ⟨c, hc, h⟩)]

/-- WS-SX SX53.2 part 8: **the idle stores, into free slots, bind as before.** -/
theorem foldl_storeIdleThread_asidLookup (L : List SeLe4n.Kernel.Concurrency.CoreId)
    (ist : IntermediateState)
    (hFresh : ∀ c ∈ L, ist.state.objects[(idleThreadId c).toObjId]? = none) :
    (L.foldl storeIdleThread ist).state.asidLookup = ist.state.asidLookup :=
  SystemState.asidLookup_congr (SystemState.asidPoolView_congr (foldl_storeIdleThread_asidPools L ist)
    (foldl_storeIdleThread_asidPoolAt? L ist hFresh))

/-- **WS-BP BP3.5, WS-SX SX53.2 part 8**: the idle stores keep the ASID
    bindings consistent when every slot they write starts out free: they bind
    as before (`foldl_storeIdleThread_asidLookup`), displace no root and add
    only idle TCBs. -/
private theorem foldl_storeIdleThread_preserves_asidBindingsConsistent
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (hCons : Architecture.asidBindingsConsistent ist.state)
    (hFresh : ∀ c ∈ L, ist.state.objects[(idleThreadId c).toObjId]? = none) :
    Architecture.asidBindingsConsistent (L.foldl storeIdleThread ist).state :=
  asidShape_of_rootsKept (foldl_storeIdleThread_asidLookup L ist hFresh)
    (fun oid r hr => by
      rw [foldl_storeIdleThread_objects_frame_of_not_idle L ist oid ?_]
      · exact hr
      · intro c hc h; subst h; rw [hFresh c hc] at hr; cases hr)
    (fun oid r hr => by
      rcases foldl_storeIdleThread_objects_cases L ist oid _ hr with h0 | ⟨c, -, h0⟩
      · exact h0
      · cases h0)
    hCons

/-- **WS-ZA ZA5.4**: **every object the checked boot holds that holds a
    capability is a configured object at its id** — the binding's VSpace root
    holds none. -/
theorem bootFromPlatformChecked_ok_capObject_of_config (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist)
    (oid : SeLe4n.ObjId) (obj : KernelObject)
    (hObj : ist.state.objects[oid]? = some obj) (s : SeLe4n.Slot) (hs : obj.slotCap s ≠ none) :
    ∃ e ∈ config.initialObjects, e.id = oid ∧ e.obj = obj := by
  have hBase := bootFromPlatform_objects_of_config config oid obj
  obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, _, rfl⟩
  · rw [bootEnableInterruptsOp_objects_eq] at hObj; exact hBase hObj
  · rw [bootEnableInterruptsOp_objects_eq] at hObj
    by_cases hEq : entry.id = oid
    · subst hEq
      rw [installBootVSpaceRoot_objects_lookup] at hObj
      cases hObj; exact absurd rfl hs
    · rw [installBootVSpaceRoot_objects_ne _ _ _ _ _ hEq] at hObj; exact hBase hObj

/-- **WS-ZA ZA5.4 part 27**: **every object the checked boot holds that holds a
    notification-binding code is a configured object at its id** — the
    binding's VSpace root holds none. -/
theorem bootFromPlatformChecked_ok_boundObject_of_config (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist)
    (oid : SeLe4n.ObjId) (obj : KernelObject)
    (hObj : ist.state.objects[oid]? = some obj) (hb : obj.bindingCodes ≠ (0, 0)) :
    ∃ e ∈ config.initialObjects, e.id = oid ∧ e.obj = obj := by
  have hBase := bootFromPlatform_objects_of_config config oid obj
  obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, _, rfl⟩
  · rw [bootEnableInterruptsOp_objects_eq] at hObj; exact hBase hObj
  · rw [bootEnableInterruptsOp_objects_eq] at hObj
    by_cases hEq : entry.id = oid
    · subst hEq
      rw [installBootVSpaceRoot_objects_lookup] at hObj
      cases hObj; exact absurd rfl hb
    · rw [installBootVSpaceRoot_objects_ne _ _ _ _ _ hEq] at hObj; exact hBase hObj

/-- **WS-ZA ZA5.4 part 27**: **the checked boot's notification bindings are
    reciprocal.**  A slot holding a binding code holds a configured object
    (`bootFromPlatformChecked_ok_boundObject_of_config`), whose code names an
    entry that names it back (`bootNotificationBindingsReciprocal`, a
    `wellFormed` conjunct), and that entry is in the state at its id
    (`bootFromPlatformChecked_ok_objects_of_mem`). -/
theorem bootFromPlatformChecked_ok_notificationBindingReciprocal (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    notificationBindingReciprocal ist.state := by
  obtain ⟨hWf, _, _⟩ := bootFromPlatformChecked_ok_shape config ist h
  have hChk := List.all_eq_true.mp (config.wellFormed_bootNotificationBindingsReciprocal hWf)
  intro k
  cases hO : ist.state.objects[k]? with
  | none =>
    exact ⟨fun c hc => absurd hc (by simp [notificationBindingCodes]),
      fun c hc => absurd hc (by simp [notificationBindingCodes])⟩
  | some o =>
    simp only [notificationBindingCodes]
    have hEntry : o.bindingCodes ≠ (0, 0) → ∃ e ∈ config.initialObjects, e.id = k ∧ e.obj = o :=
      bootFromPlatformChecked_ok_boundObject_of_config config ist h k o hO
    have hAt : ∀ e' ∈ config.initialObjects, ∀ c : Nat, e'.id.val + 1 = c + 1 →
        ist.state.objects[(⟨c⟩ : SeLe4n.ObjId)]? = some e'.obj := by
      intro e' hMem' c hc
      have hId : e'.id = ⟨c⟩ := SeLe4n.ObjId.ext (by simp only at hc ⊢; omega)
      rw [← hId]; exact bootFromPlatformChecked_ok_objects_of_mem config ist h e' hMem'
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨e, hMem, hId, rfl⟩ := hEntry (fun h0 => by rw [h0] at hc; cases hc)
      have hE := hChk e hMem
      simp only [bootBindingNamedBack, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        List.any_eq_true] at hE
      rcases hE.1 with h0 | ⟨e', hMem', hId', hBack⟩
      · rw [h0] at hc; cases hc
      · rw [hAt e' hMem' c (hId'.trans hc)]
        simp only; rw [hBack, hId]
    · obtain ⟨e, hMem, hId, rfl⟩ := hEntry (fun h0 => by rw [h0] at hc; cases hc)
      have hE := hChk e hMem
      simp only [bootBindingNamedBack, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        List.any_eq_true] at hE
      rcases hE.2 with h0 | ⟨e', hMem', hId', hBack⟩
      · rw [h0] at hc; cases hc
      · rw [hAt e' hMem' c (hId'.trans hc)]
        simp only; rw [hBack, hId]

/-- **WS-ZA ZA5.4 part 27**: **the idle store keeps the bindings reciprocal**
    over a store whose idle slots are empty: an idle thread is bound to nothing,
    and it lands on a slot no binding names. -/
theorem foldl_storeIdleThread_notificationBindingReciprocal
    (L : List SeLe4n.Kernel.Concurrency.CoreId) (ist : IntermediateState)
    (hFresh : idleSlotsFreshAt ist) (hR : notificationBindingReciprocal ist.state) :
    notificationBindingReciprocal (L.foldl storeIdleThread ist).state := by
  refine .of_boundCodes_agree hR (fun k hk => ?_) (fun k hk => ?_)
  · cases hO : (L.foldl storeIdleThread ist).state.objects[k]? with
    | none => rw [hO] at hk; exact absurd rfl hk
    | some o =>
      rcases foldl_storeIdleThread_objects_cases L ist k o hO with hB | ⟨c, _, rfl⟩
      · rw [hB]
      · rw [hO] at hk; exact absurd rfl hk
  · rw [foldl_storeIdleThread_objects_frame_of_not_idle L ist k]
    intro c _ hEq
    rw [← hEq, hFresh c] at hk
    exact hk rfl

/-- The plain boot activates no interrupt line: every line keeps the empty
    state's inactive state (seL4's `IRQInactive` at boot). -/
theorem bootFromPlatform_irqSignalLines (config : PlatformConfig) :
    (bootFromPlatform config).state.irqSignalLines =
      (bootInitial config).state.irqSignalLines := by
  unfold bootFromPlatform
  exact (foldInterfaces_irqSignalLines _ _).trans (foldObjects_irqSignalLines _ _)

/-- ...and so is the checked boot's. -/
theorem bootFromPlatformChecked_ok_irqSignalLines (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    ist.state.irqSignalLines =
      (bootInitial config).state.irqSignalLines := by
  obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, _, rfl⟩
  · exact bootFromPlatform_irqSignalLines config
  · exact bootFromPlatform_irqSignalLines config

/-- A configured object that passes the boot check carries clean taint words. -/
theorem bootSafeObjectCheck_taintWords {obj : KernelObject}
    (h : bootSafeObjectCheck obj = true) : obj.taintWords = {} := by
  cases obj with
  | notification n =>
    simp only [bootSafeObjectCheck, bootSafeNotificationCheck_def, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.1.2
  | tcb t =>
    simp only [bootSafeObjectCheck, bootSafeTcbCheck_def, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.1.1.2
  | _ => rfl

/-- **Every object the checked boot holds that holds a table back-link is a
    configured object at its id** — the binding's VSpace root holds none. -/
theorem bootFromPlatformChecked_ok_backLinkedObject_of_config (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist)
    (oid : SeLe4n.ObjId) (obj : KernelObject)
    (hObj : ist.state.objects[oid]? = some obj) (hb : obj.tableBackLinks ≠ ({}, {})) :
    ∃ e ∈ config.initialObjects, e.id = oid ∧ e.obj = obj := by
  have hBase := bootFromPlatform_objects_of_config config oid obj
  obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, _, rfl⟩
  · rw [bootEnableInterruptsOp_objects_eq] at hObj; exact hBase hObj
  · rw [bootEnableInterruptsOp_objects_eq] at hObj
    by_cases hEq : entry.id = oid
    · subst hEq
      rw [installBootVSpaceRoot_objects_lookup] at hObj
      cases hObj; exact absurd rfl hb
    · rw [installBootVSpaceRoot_objects_ne _ _ _ _ _ hEq] at hObj; exact hBase hObj

/-- WS-SM SM9.D.5, WS-ZA ZA5.12: **the checked boot records no taint** — every
object it installs carries clean words: a configured one passed
`bootSafeObjectCheck`, and the binding's VSpace root and the idle threads hold
none.  So a platform-booted system carries no declassification provenance,
whatever its configuration, which is what the causal detector's base case rests
on: a chain reported on a freshly booted system must have been produced by the
run, not inherited from the image. -/
theorem bootFromPlatformChecked_ok_declassificationTaint (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    ist.state.declassificationTaint = SeLe4n.Kernel.TaintMap.empty := by
  funext k
  rw [SystemState.taintStored, SeLe4n.Kernel.TaintMap.empty_apply]
  cases hO : ist.state.objects[k]? with
  | none => rfl
  | some o =>
    have hW : o.taintWords = {} := by
      by_cases hb : o.tableBackLinks = ({}, {})
      · simp only [KernelObject.taintWords, hb]
      · obtain ⟨en, hMem, -, hEo⟩ :=
          bootFromPlatformChecked_ok_backLinkedObject_of_config config ist h k o hO hb
        obtain ⟨_, hSafe, -⟩ := bootFromPlatformChecked_ok_shape config ist h
        exact hEo ▸ bootSafeObjectCheck_taintWords (List.all_eq_true.mp hSafe en hMem)
    simp only [objTaint, objTableBackLinks_some]
    rw [show o.tableBackLinks.2 = o.taintWords from rfl, hW]; rfl

/-- **WS-ZA ZA5.4**: ...and the idle store keeps it so: an idle TCB holds no
    capability. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_capObject_of_config
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist)
    (oid : SeLe4n.ObjId) (obj : KernelObject)
    (hObj : ist.state.objects[oid]? = some obj) (s : SeLe4n.Slot) (hs : obj.slotCap s ≠ none) :
    ∃ e ∈ config.initialObjects, e.id = oid ∧ e.obj = obj := by
  cases hChecked : bootFromPlatformChecked config with
  | error e =>
    rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config e hChecked] at h
    cases h
  | ok base =>
    have hNd := bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config ist h
    rw [bootFromPlatformCheckedWithIdleThreadsFor_map_ok cores config base hChecked
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared cores config ist h)
      hNd] at h
    injection h with h
    subst h
    rcases foldl_storeIdleThread_objects_cases cores base oid obj hObj with hB | ⟨c, _, rfl⟩
    · exact bootFromPlatformChecked_ok_capObject_of_config config base hChecked oid obj hB s hs
    · have hc : (readyIdleThread c).spaceCells = Vector.replicate 4 none := rfl
      have hn : ∀ (i : Nat) (hi : i < 4),
          (Vector.replicate 4 none : Vector (Option Capability) 4)[i] = none :=
        fun i hi => Vector.getElem_replicate hi
      exact absurd (by
        simp only [KernelObject.slotCap, TCB.spaceSlotCap]
        split
        · rw [hc]; exact hn _ _
        · rfl) hs

/-- **WS-ZA ZA5.4 part 18**: a configured object's slot capability is one of
    its boot capabilities (`bootEntryCapabilities`). -/
theorem mem_bootEntryCapabilities_of_slotCap {e : ObjectEntry} {s : SeLe4n.Slot}
    {c : Capability} (hs : e.obj.slotCap s = some c) : c ∈ bootEntryCapabilities e := by
  unfold bootEntryCapabilities
  cases ho : e.obj with
  | cnode cn =>
    rw [ho] at hs
    simp only [KernelObject.slotCap, CNode.lookup_eq_lookupCells, CNode.lookupCells,
      slotArrayGet] at hs
    split at hs
    · rename_i hl
      exact List.mem_filterMap.mpr ⟨some c, Array.mem_toList_iff.mpr (hs ▸ Array.getElem_mem hl), rfl⟩
    · cases hs
  | tcb t =>
    rw [ho] at hs
    simp only [KernelObject.slotCap, TCB.spaceSlotCap] at hs
    split at hs
    · rename_i hl
      exact List.mem_filterMap.mpr ⟨some c, Vector.mem_toList_iff.mpr (hs ▸ Vector.getElem_mem hl), rfl⟩
    · cases hs
  | _ => rw [ho] at hs; cases hs

/-- **WS-ZA ZA5.4 part 18**: the idle-storing boot installs the boot VSpace root. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_bootVSpaceRoot_present
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist)
    (v : BootVSpaceRootEntry) (hv : config.bootVSpaceRoot = some v) :
    ist.state.objects[v.id]? ≠ none := by
  cases hChecked : bootFromPlatformChecked config with
  | error err =>
    rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config err hChecked] at h
    cases h
  | ok base =>
    have hNd := bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config ist h
    rw [bootFromPlatformCheckedWithIdleThreadsFor_map_ok cores config base hChecked
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared cores config ist h)
      hNd] at h
    injection h with h
    subst h
    obtain ⟨hWf, _, hShape⟩ := bootFromPlatformChecked_ok_shape config base hChecked
    have hNotIdle := idleSlotsReserved_bootVSpaceRoot config
      (PlatformConfig.wellFormed_idleSlotsReserved config hWf) v hv
    rw [foldl_storeIdleThread_objects_frame_of_not_idle cores base v.id
      (fun c _ => SeLe4n.Kernel.idleThreadId_toObjId_ne_of_not_isIdleObjId v.id hNotIdle c)]
    rcases hShape with ⟨hNone, -⟩ | ⟨entry, hSome, rfl⟩
    · rw [hv] at hNone; cases hNone
    · rw [hv] at hSome; cases hSome
      rw [bootEnableInterruptsOp_objects_eq, installBootVSpaceRoot_objects_lookup]
      exact Option.some_ne_none _

/-- **WS-ZA ZA5.4 part 18**: **every capability the idle-storing boot installs
    names an object it installs** — the capability invariant's live-object
    conjunct at boot.  A capability is a configured object's
    (`bootFromPlatformCheckedWithIdleThreadsFor_ok_capObject_of_config`), so one
    of the configuration's boot capabilities, which the configuration check
    holds to configured objects and the boot root
    (`bootCapabilitiesNameInstalledObjects`); the boot installs each. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_capabilitiesLive
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist)
    (r : SlotRef) (o : SeLe4n.ObjId) (hN : SystemState.namesAt ist.state.slotCapAt r o) :
    ist.state.objectPresent o := by
  obtain ⟨c, hc, hn⟩ := hN
  rw [SystemState.slotCapAt_eq_bind] at hc
  cases hO : ist.state.objects[r.cnode]? with
  | none => rw [hO] at hc; cases hc
  | some obj =>
    rw [hO, Option.bind_some] at hc
    obtain ⟨e, he, -, hObj⟩ := bootFromPlatformCheckedWithIdleThreadsFor_ok_capObject_of_config
      cores config ist h r.cnode obj hO r.slot (by rw [hc]; exact Option.some_ne_none _)
    have hMem := mem_bootEntryCapabilities_of_slotCap (e := e) (s := r.slot) (by rw [hObj]; exact hc)
    have hWf : config.wellFormed = true := by
      cases hChecked : bootFromPlatformChecked config with
      | error err =>
        rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config err hChecked] at h
        cases h
      | ok base => exact (bootFromPlatformChecked_ok_shape config base hChecked).1
    have hChk := config.wellFormed_bootCapabilitiesNameInstalledObjects hWf
    unfold bootCapabilitiesNameInstalledObjects at hChk
    have hC := List.all_eq_true.mp hChk c (List.mem_flatMap.mpr ⟨e, he, hMem⟩)
    rw [hn] at hC
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hC
    rcases hC with ⟨e', he', rfl⟩ | hv
    · refine ⟨?_, ?_⟩
      · rw [bootFromPlatformCheckedWithIdleThreadsFor_ok_objects_of_mem cores config ist h e' he']
        exact Option.some_ne_none _
      · exact SystemState.irqNodeIssued_of_not_node _
          (irqNodeIdsReserved_initialObject (config.wellFormed_irqNodeIdsReserved hWf) he')
    · cases hR : config.bootVSpaceRoot with
      | none => rw [hR] at hv; cases hv
      | some v =>
        rw [hR] at hv
        simp only [Option.any_some, decide_eq_true_eq] at hv
        subst hv
        exact ⟨bootFromPlatformCheckedWithIdleThreadsFor_ok_bootVSpaceRoot_present cores config ist
          h v hR, SystemState.irqNodeIssued_of_not_node _
            (irqNodeIdsReserved_bootVSpaceRoot (config.wellFormed_irqNodeIdsReserved hWf) hR)⟩

/-- **Every capability the idle-storing boot installs names an object of the
    kind its target claims** — the capability invariant's `capTargetKindBacked`
    at boot.  A capability is a configured object's, so one of the
    configuration's boot capabilities, which the configuration check holds to a
    configured object of its kind (`bootCapabilitiesNameObjectsOfTheirKind`); the
    boot installs each configured object as given. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_capTargetKindBacked
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    capTargetKindBacked ist.state := by
  intro oid obj slot c hO hc
  obtain ⟨e, he, -, hObj⟩ := bootFromPlatformCheckedWithIdleThreadsFor_ok_capObject_of_config
    cores config ist h oid obj hO slot (by rw [hc]; exact Option.some_ne_none _)
  have hMem := mem_bootEntryCapabilities_of_slotCap (e := e) (s := slot) (by rw [hObj]; exact hc)
  have hWf : config.wellFormed = true := by
    cases hChecked : bootFromPlatformChecked config with
    | error err =>
      rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config err hChecked] at h
      cases h
    | ok base => exact (bootFromPlatformChecked_ok_shape config base hChecked).1
  have hChk := config.wellFormed_bootCapabilitiesNameObjectsOfTheirKind hWf
  unfold bootCapabilitiesNameObjectsOfTheirKind at hChk
  have hC := List.all_eq_true.mp hChk c (List.mem_flatMap.mpr ⟨e, he, hMem⟩)
  unfold bootCapTargetKindInstalled at hC
  -- a configured object of the claimed kind sits at the named id
  have hInst : ∀ (k : SeLe4n.ObjId) (t : KernelObjectType),
      (config.initialObjects.any fun e => decide (e.id = k) && e.obj.objectType == t) = true →
      ∃ o, ist.state.objects[k]? = some o ∧ o.objectType = t := by
    intro k t hA
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hA
    obtain ⟨e', he', rfl, hT⟩ := hA
    exact ⟨e'.obj, bootFromPlatformCheckedWithIdleThreadsFor_ok_objects_of_mem cores config ist h
      e' he', hT⟩
  cases hT : c.target with
  | cnodeSlotWord w =>
    rw [hT] at hC
    obtain ⟨o, hO', hK⟩ := hInst (SeLe4n.Model.CapTarget.wordCnode w) .cnode hC
    show ist.state.getCNode? (SeLe4n.Model.CapTarget.wordCnode w) ≠ none
    unfold SystemState.getCNode?; rw [hO']
    cases o <;> simp_all [KernelObject.objectType]
  | replyCap r =>
    rw [hT] at hC
    obtain ⟨o, hO', hK⟩ := hInst r.toObjId .reply hC
    show ist.state.getReply? r ≠ none
    unfold SystemState.getReply?; rw [hO']
    cases o <;> simp_all [KernelObject.objectType]
  | _ => trivial

/-- **WS-ZA ZA5.4 part 19**: **every untyped the idle-storing boot holds is a
    configured untyped at its id** — the binding's root and the idle threads
    are not untypeds. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_untyped_of_config
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist)
    (oid : SeLe4n.ObjId) (ut : UntypedObject)
    (hObj : ist.state.objects[oid]? = some (KernelObject.untyped ut)) :
    ∃ e ∈ config.initialObjects, e.id = oid ∧ e.obj = .untyped ut := by
  cases hChecked : bootFromPlatformChecked config with
  | error e =>
    rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config e hChecked] at h
    cases h
  | ok base =>
    have hNd := bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config ist h
    rw [bootFromPlatformCheckedWithIdleThreadsFor_map_ok cores config base hChecked
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared cores config ist h)
      hNd] at h
    injection h with h
    subst h
    rcases foldl_storeIdleThread_objects_cases cores base oid _ hObj with hB | ⟨c, _, hc⟩
    · exact bootFromPlatform_objects_of_config config oid _
        (bootFromPlatformChecked_ok_untyped config base hChecked oid ut hB)
    · cases hc

/-- **Every CNode the idle-storing boot holds is a configured CNode at its id**
    — the binding's root and the idle threads are not CNodes. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_cnode_of_config
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist)
    (oid : SeLe4n.ObjId) (cn : CNode)
    (hObj : ist.state.objects[oid]? = some (KernelObject.cnode cn)) :
    ∃ e ∈ config.initialObjects, e.id = oid ∧ e.obj = .cnode cn := by
  cases hChecked : bootFromPlatformChecked config with
  | error e =>
    rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config e hChecked] at h
    cases h
  | ok base =>
    have hNd := bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config ist h
    rw [bootFromPlatformCheckedWithIdleThreadsFor_map_ok cores config base hChecked
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared cores config ist h)
      hNd] at h
    injection h with h
    subst h
    rcases foldl_storeIdleThread_objects_cases cores base oid _ hObj with hB | ⟨c, _, hc⟩
    · exact bootFromPlatform_objects_of_config config oid _
        (bootFromPlatformChecked_ok_cnode config base hChecked oid cn hB)
    · cases hc

/-- **WS-SX SX2**: **every capability the idle-storing boot installs has seL4's
    CNode geometry** — the capability invariant's `cnodeCapGeometry` at boot.
    A capability is a configured object's, so one of the configuration's boot
    capabilities, which the configuration check holds to its guard width and to
    every configured CNode it names (`bootCapabilitiesHaveCNodeGeometry`); a
    CNode the boot holds is a configured one. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_cnodeCapGeometry
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    cnodeCapGeometry ist.state := by
  intro oid obj slot c hO hc
  obtain ⟨e, he, -, hObj⟩ := bootFromPlatformCheckedWithIdleThreadsFor_ok_capObject_of_config
    cores config ist h oid obj hO slot (by rw [hc]; exact Option.some_ne_none _)
  have hMem := mem_bootEntryCapabilities_of_slotCap (e := e) (s := slot) (by rw [hObj]; exact hc)
  have hWf : config.wellFormed = true := by
    cases hChecked : bootFromPlatformChecked config with
    | error err =>
      rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config err hChecked] at h
      cases h
    | ok base => exact (bootFromPlatformChecked_ok_shape config base hChecked).1
  have hChk := config.wellFormed_bootCapabilitiesHaveCNodeGeometry hWf
  unfold bootCapabilitiesHaveCNodeGeometry at hChk
  have hC := List.all_eq_true.mp hChk c (List.mem_flatMap.mpr ⟨e, he, hMem⟩)
  unfold bootCapGeometryHolds at hC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
  refine ⟨hC.1, fun id cn hT hCn => ?_⟩
  have hR := hC.2
  rw [hT] at hR
  obtain ⟨e', he', hId, hE⟩ := bootFromPlatformCheckedWithIdleThreadsFor_ok_cnode_of_config
    cores config ist h id cn ((SystemState.getCNode?_eq_some_iff _ _ _).mp hCn)
  have hF := List.all_eq_true.mp hR e' he'
  unfold bootEntryRadixFits at hF
  rw [hE] at hF
  simpa [hId] using hF

/-- The configuration the idle-storing boot accepted is well formed and every
    configured object passed its boot-safety check. -/
private theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_checks
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    config.wellFormed = true ∧
      config.initialObjects.all (fun entry => bootSafeObjectCheck entry.obj) = true := by
  cases hChecked : bootFromPlatformChecked config with
  | error err =>
    rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config err hChecked] at h
    cases h
  | ok base =>
    obtain ⟨hWf, hSafe, -⟩ := bootFromPlatformChecked_ok_shape config base hChecked
    exact ⟨hWf, hSafe⟩

/-- **WS-ZA ZA5.4 part 19**: **every untyped the idle-storing boot holds records
    no child** — a configured untyped is pristine (`bootSafeUntypedCheck`). -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedsUncarved
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist)
    (u : SeLe4n.ObjId) (U : UntypedObject) (hU : ist.state.getUntyped? u = some U) :
    U.children = [] := by
  obtain ⟨e, he, -, hObj⟩ := bootFromPlatformCheckedWithIdleThreadsFor_ok_untyped_of_config
    cores config ist h u U ((SystemState.getUntyped?_eq_some_iff _ _ _).mp hU)
  have hCheck := List.all_eq_true.mp
    (bootFromPlatformCheckedWithIdleThreadsFor_ok_checks cores config ist h).2 e he
  rw [hObj] at hCheck
  exact ((bootSafeObjectCheck_sound _ hCheck).2.2.2.2.2.2.2.1 U rfl).1

/-- A filter of a flattened list counts at least what one member contributes. -/
private theorem length_filter_le_flatMap {α β : Type} {L : List α} {f : α → List β}
    {p : β → Bool} {a : α} (ha : a ∈ L) :
    ((f a).filter p).length ≤ ((L.flatMap f).filter p).length := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append]
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · have := ih ha; omega

/-- Two members of a list, each contributing an element a filter keeps, make
    the flattened filter at least two long. -/
private theorem two_le_length_filter_flatMap {α β : Type} {L : List α} {f : α → List β}
    {p : β → Bool} {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b)
    (hfa : 0 < ((f a).filter p).length) (hfb : 0 < ((f b).filter p).length) :
    2 ≤ ((L.flatMap f).filter p).length := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · have := length_filter_le_flatMap (f := f) (p := p) hb'; omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have := length_filter_le_flatMap (f := f) (p := p) ha'; omega
      · have := ih ha' hb'; omega

/-- Two distinct positions of a list of cells, each holding a value a filter
    keeps, make the filter of the held values at least two long. -/
private theorem two_le_length_filter_filterMap {β : Type} {p : β → Bool} :
    ∀ {l : List (Option β)} {i j : Nat} {x y : β}, i ≠ j → l[i]? = some (some x) →
      l[j]? = some (some y) → p x = true → p y = true →
      2 ≤ ((l.filterMap id).filter p).length
  | [], _, _, _, _, _, hi, _, _, _ => by cases hi
  | a :: t, i, j, x, y, hij, hi, hj, hx, hy => by
    have hpos : ∀ {k z}, t[k]? = some (some z) → p z = true →
        0 < ((t.filterMap id).filter p).length := fun {k z} hk hz =>
      List.length_pos_of_mem (List.mem_filter.mpr
        ⟨List.mem_filterMap.mpr ⟨some z, List.mem_of_getElem? hk, rfl⟩, hz⟩)
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        simp only [List.getElem?_cons_succ] at hj
        simp only [List.filterMap_cons, id, List.filter_cons, hx, if_true, List.length_cons]
        have := hpos hj hy; omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        simp only [List.filterMap_cons, id, List.filter_cons, hy, if_true, List.length_cons]
        have := hpos hi hx; omega
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        have ih := two_le_length_filter_filterMap (fun e => hij (by rw [e])) hi hj hx hy
        cases a with
        | none => simpa only [List.filterMap_cons, id] using ih
        | some z =>
          simp only [List.filterMap_cons, id, List.filter_cons]
          split <;> (try simp only [List.length_cons]) <;> omega

/-- A configured object's slot capability sits in its cell list at the slot's
    index. -/
private theorem bootEntryCapabilities_cells {e : ObjectEntry} :
    ∃ l : List (Option Capability), bootEntryCapabilities e = l.filterMap id ∧
      ∀ s c, e.obj.slotCap s = some c → l[s.toNat]? = some (some c) := by
  unfold bootEntryCapabilities
  cases ho : e.obj with
  | cnode cn =>
    refine ⟨cn.cells.toList, rfl, fun s c hs => ?_⟩
    simp only [KernelObject.slotCap, CNode.lookup_eq_lookupCells, CNode.lookupCells,
      slotArrayGet] at hs
    split at hs
    · rename_i hl; simp [hl, hs]
    · cases hs
  | tcb t =>
    refine ⟨t.spaceCells.toList, rfl, fun s c hs => ?_⟩
    simp only [KernelObject.slotCap, TCB.spaceSlotCap] at hs
    split at hs
    · rename_i hl; simp [hl, hs]
    · cases hs
  | _ => exact ⟨[], rfl, fun s c hs => by simp [KernelObject.slotCap] at hs⟩

/-- **WS-ZA ZA5.4 part 19**: **the idle-storing boot names each untyped from one
    slot at most** — the capability invariant's untyped-chain conjuncts at boot.
    Two slots naming one untyped are configured objects' slots, so the
    configuration's capability list holds two capabilities to it — two cells of
    one object, or one cell of each of two — which `untypedCapabilitiesUnique`
    refuses. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedCapUnique
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist)
    (u : SeLe4n.ObjId) (r r' : SlotRef)
    (hr : SystemState.untypedCapAt ist.state.slotCapAt ist.state.getUntyped? r u)
    (hr' : SystemState.untypedCapAt ist.state.slotCapAt ist.state.getUntyped? r' u) :
    r = r' := by
  obtain ⟨c, hc, hct, hu⟩ := hr
  obtain ⟨c', hc', hct', -⟩ := hr'
  obtain ⟨U, hU⟩ := Option.ne_none_iff_exists'.mp hu
  obtain ⟨eu, heu, hIdU, hObjU⟩ := bootFromPlatformCheckedWithIdleThreadsFor_ok_untyped_of_config
    cores config ist h u U ((SystemState.getUntyped?_eq_some_iff _ _ _).mp hU)
  have hEntry : ∀ {x : SlotRef} {d : Capability}, ist.state.slotCapAt x = some d →
      ∃ e ∈ config.initialObjects, e.id = x.cnode ∧ e.obj.slotCap x.slot = some d := by
    intro x d hd
    rw [SystemState.slotCapAt_eq_bind] at hd
    cases hO : ist.state.objects[x.cnode]? with
    | none => rw [hO] at hd; cases hd
    | some obj =>
      rw [hO, Option.bind_some] at hd
      obtain ⟨e, he, hId, hObj⟩ := bootFromPlatformCheckedWithIdleThreadsFor_ok_capObject_of_config
        cores config ist h x.cnode obj hO x.slot (by rw [hd]; exact Option.some_ne_none _)
      exact ⟨e, he, hId, by rw [hObj]; exact hd⟩
  obtain ⟨e, he, hId, hs⟩ := hEntry hc
  obtain ⟨e', he', hId', hs'⟩ := hEntry hc'
  have hChk := (config.wellFormed_untypedCapabilitiesUnique
    (bootFromPlatformCheckedWithIdleThreadsFor_ok_checks cores config ist h).1)
  unfold untypedCapabilitiesUnique at hChk
  dsimp only at hChk
  have hOne := List.all_eq_true.mp hChk eu heu
  rw [hObjU, hIdU] at hOne
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOne
  let p : Capability → Bool := fun d => decide (d.namedObject = some u)
  have hp : p c = true := by simp [p, Capability.namedObject, hct]
  have hp' : p c' = true := by simp [p, Capability.namedObject, hct']
  have hPos : ∀ {x : ObjectEntry} {s d}, x.obj.slotCap s = some d → p d = true →
      0 < ((bootEntryCapabilities x).filter p).length := by
    intro x s d hd hpd
    obtain ⟨l, hl, hcl⟩ := bootEntryCapabilities_cells (e := x)
    rw [hl]
    exact List.length_pos_of_mem (List.mem_filter.mpr
      ⟨List.mem_filterMap.mpr ⟨some d, List.mem_of_getElem? (hcl s d hd), rfl⟩, hpd⟩)
  refine Classical.byContradiction fun hne => ?_
  have hTwo : 2 ≤ ((config.initialObjects.flatMap bootEntryCapabilities).filter p).length := by
    by_cases hcn : r.cnode = r'.cnode
    · have hss : r.slot ≠ r'.slot := fun e => hne (by cases r; cases r'; simp_all)
      have hs'' : e.obj.slotCap r'.slot = some c' := by
        obtain ⟨o, ho⟩ : ∃ o, ist.state.objects[r.cnode]? = some o := by
          rw [SystemState.slotCapAt_eq_bind] at hc
          cases hO : ist.state.objects[r.cnode]? with
          | none => rw [hO] at hc; cases hc
          | some o => exact ⟨o, rfl⟩
        have hE : ∀ {x : ObjectEntry}, x ∈ config.initialObjects → x.id = r.cnode → x.obj = o := by
          intro x hx hxid
          rw [← hxid, bootFromPlatformCheckedWithIdleThreadsFor_ok_objects_of_mem cores config ist
            h x hx] at ho
          exact Option.some.inj ho
        rw [hE he hId, ← hE he' (hId'.trans hcn.symm)]; exact hs'
      obtain ⟨l, hl, hcl⟩ := bootEntryCapabilities_cells (e := e)
      have h2 : 2 ≤ ((bootEntryCapabilities e).filter p).length := by
        rw [hl]
        exact two_le_length_filter_filterMap (fun h => hss (SeLe4n.Slot.ext h))
          (hcl _ _ hs) (hcl _ _ hs'') hp hp'
      exact Nat.le_trans h2 (length_filter_le_flatMap he)
    · exact two_le_length_filter_flatMap he he' (fun e => hcn (by rw [← hId, ← hId', e]))
        (hPos hs hp) (hPos hs' hp')
  have : ((config.initialObjects.flatMap bootEntryCapabilities).filter p).length ≤ 1 := hOne.1
  omega

/-- **WS-ZA ZA5.4 part 20**: **every capability the idle-storing boot holds that
    names an untyped is an untyped capability** — the capability is a
    configured one, and `untypedCapabilitiesUnique` admits only an untyped
    capability among those naming a boot untyped. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedNamed
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist)
    (r : SlotRef) (u : SeLe4n.ObjId) (hr : SystemState.namesAt ist.state.slotCapAt r u)
    (hu : ist.state.getUntyped? u ≠ none) :
    SystemState.untypedCapAt ist.state.slotCapAt ist.state.getUntyped? r u := by
  obtain ⟨c, hc, hco⟩ := hr
  obtain ⟨U, hU⟩ := Option.ne_none_iff_exists'.mp hu
  obtain ⟨eu, heu, hIdU, hObjU⟩ := bootFromPlatformCheckedWithIdleThreadsFor_ok_untyped_of_config
    cores config ist h u U ((SystemState.getUntyped?_eq_some_iff _ _ _).mp hU)
  have hc0 := hc
  rw [SystemState.slotCapAt_eq_bind] at hc0
  obtain ⟨e, he, hs⟩ : ∃ e ∈ config.initialObjects, e.obj.slotCap r.slot = some c := by
    cases hO : ist.state.objects[r.cnode]? with
    | none => rw [hO] at hc0; cases hc0
    | some obj =>
      rw [hO, Option.bind_some] at hc0
      obtain ⟨e, he, -, hObj⟩ := bootFromPlatformCheckedWithIdleThreadsFor_ok_capObject_of_config
        cores config ist h r.cnode obj hO r.slot (by rw [hc0]; exact Option.some_ne_none _)
      exact ⟨e, he, by rw [hObj]; exact hc0⟩
  have hChk := (config.wellFormed_untypedCapabilitiesUnique
    (bootFromPlatformCheckedWithIdleThreadsFor_ok_checks cores config ist h).1)
  unfold untypedCapabilitiesUnique at hChk
  dsimp only at hChk
  have hOne := List.all_eq_true.mp hChk eu heu
  rw [hObjU, hIdU] at hOne
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOne
  obtain ⟨l, hl, hcl⟩ := bootEntryCapabilities_cells (e := e)
  have hmem : c ∈ (config.initialObjects.flatMap bootEntryCapabilities).filter
      (fun d => decide (d.namedObject = some u)) :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨e, he, by
      rw [hl]; exact List.mem_filterMap.mpr ⟨some c, List.mem_of_getElem? (hcl _ _ hs), rfl⟩⟩,
      by simp [hco]⟩
  exact ⟨c, hc, of_decide_eq_true (List.all_eq_true.mp hOne.2 c hmem), hu⟩

/-- WS-ZA ZA5.4 part 36: **a capability a boot-safe object holds is at free
index 0** (`bootSafeCapCheck`'s last clause), in a CNode's slots and in a
thread's three space slots alike. -/
theorem bootSafeObjectCheck_slotCap_freeIndex {obj : KernelObject}
    (h : bootSafeObjectCheck obj = true) {s : SeLe4n.Slot} {c : Capability}
    (hs : obj.slotCap s = some c) : c.freeIndex = 0 := by
  cases obj with
  | cnode cn =>
    simp only [bootSafeObjectCheck, bootSafeCnodeCheck_def, Bool.and_eq_true] at h
    exact (bootSafeCnodeCheck_caps h.1.2 hs).2.2.2
  | tcb t =>
    simp only [bootSafeObjectCheck, bootSafeTcbCheck_def, Bool.and_eq_true] at h
    obtain ⟨_, hm⟩ := TCB.mem_spaceSlotCaps hs
    have hc := (List.all_eq_true.mp h.1.1.1.1.2) _ hm
    simp only at hc
    unfold bootSafeCapCheck at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.2
  | _ => simp [KernelObject.slotCap] at hs

/-- WS-ZA ZA5.4 part 36: **every capability the idle-storing boot holds is at
free index 0** — it is a configured object's, and the configured objects pass
`bootSafeObjectCheck`. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_freeIndexZero
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist)
    (r : SlotRef) (c : Capability) (hc : ist.state.slotCapAt r = some c) : c.freeIndex = 0 := by
  rw [SystemState.slotCapAt_eq_bind] at hc
  cases hO : ist.state.objects[r.cnode]? with
  | none => rw [hO] at hc; cases hc
  | some o =>
    rw [hO, Option.bind_some] at hc
    obtain ⟨e, he, -, hObj⟩ := bootFromPlatformCheckedWithIdleThreadsFor_ok_capObject_of_config
      cores config ist h r.cnode o hO r.slot (by rw [hc]; exact Option.some_ne_none _)
    have hCheck := List.all_eq_true.mp
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_checks cores config ist h).2 e he
    rw [hObj] at hCheck
    exact bootSafeObjectCheck_slotCap_freeIndex hCheck hc

/-- **WS-BP BP7.11**: **what a boot leaves, for the bundle to be read off** —
    every object boot-shaped, the untouched fields their defaults, the ASID
    table consistent, the untypeds disjoint, the scheduler the default one but
    for its run queues (ghost queues and concrete ends), every queue in
    agreement with the threads' run-queue links (`runQueueRefined`, WS-ZA
    ZA4.5), and the boot core's queue boot-sound
    (`Kernel.runQueueBootSound`: distinct members, each a stored TCB with a
    positive time slice and no inherited boost, bucketed at its own priority).

    It is the idle boot's state and — BP7.11's point — the started boot's too:
    starting a designated thread writes one TCB that was already boot-shaped
    and inserts it into one queue, so every conjunct survives it.  No bundle
    is read off it directly: its capabilities are not yet in the derivation
    tree, which the bundle requires (`CapTreeShape`), so the bundle is read
    off the linked shape it is taken to (`linkBootCapabilities_bootLinkedShape`). -/
def bootStartShape (ist : IntermediateState) : Prop :=
  (∀ (oid : SeLe4n.ObjId) (obj : KernelObject),
    ist.state.objects[oid]? = some obj → bootObjectShape obj) ∧
  bootQuiescentFields ist.state ∧
  Architecture.asidBindingsConsistent ist.state ∧
  Kernel.untypedRegionsDisjoint ist.state ∧
  (∃ rq re rp, ist.state.scheduler =
    { (default : SystemState).scheduler with
      runQueue := rq, runQueueEnds := re, reschedulePending := rp }) ∧
  ist.state.runQueueRefined ∧
  Kernel.runQueueBootSound ist.state bootCoreId ∧
  notificationBindingReciprocal ist.state ∧
  -- WS-SX SX5.3: every mapping made under an epoch — the root task's IPC
  -- buffer — recorded on a capability, and no thread slot recording one.
  ist.state.liveMappingsRecorded

/-- **WS-ZA ZA5.4**: **what the linked boot leaves** — `bootStartShape` with
    the objects read off their derivation links and the empty tree replaced by
    a sound one (`bootDerivationTreeSound`): the shape `linkBootCapabilities`
    takes a boot-shaped state to. -/
def bootLinkedShape (ist : IntermediateState) : Prop :=
  (∀ (oid : SeLe4n.ObjId) (obj : KernelObject),
    ist.state.objects[oid]? = some obj → bootObjectShapeOffLinks obj) ∧
  bootQuiescentFieldsOffCdt ist.state ∧
  Architecture.asidBindingsConsistent ist.state ∧
  Kernel.untypedRegionsDisjoint ist.state ∧
  (∃ rq re rp, ist.state.scheduler =
    { (default : SystemState).scheduler with
      runQueue := rq, runQueueEnds := re, reschedulePending := rp }) ∧
  ist.state.runQueueRefined ∧
  Kernel.runQueueBootSound ist.state bootCoreId ∧
  bootDerivationTreeSound ist.state ∧
  notificationBindingReciprocal ist.state ∧
  ist.state.liveMappingsRecorded

/-- **WS-BP BP7.11**: **the proof-layer bundle of any state of linked boot
    shape.**  The scheduler half of `proofLayerInvariantBundle_of_bootShape`'s
    hypotheses is discharged from the boot core's queue facts and the default
    scheduler; the rest is passed through. -/
theorem proofLayerInvariantBundle_of_bootLinkedShape (ist : IntermediateState)
    (h : bootLinkedShape ist) (hFresh : ist.state.idPoolsFresh)
    (hPlaced : idPoolsPlaced ist.state.idPools) (hCounted : ist.state.idPoolsCounted)
    (hIndexed : ist.state.objectIndexBounded) :
    Architecture.proofLayerInvariantBundle ist.state := by
  obtain ⟨hShape, hFields, hAsid, hUntyped, ⟨rq, re, rp, hSch⟩, hRun, ⟨hNodup, hQueue⟩,
    hTree, hBindings, hMaps⟩ := h
  have hCur : ist.state.scheduler.currentOnCore bootCoreId = none := by
    rw [hSch]; exact (default_state_perCoreInitialized bootCoreId).1
  have hRunnableTcb : ∀ tid, tid ∈ ist.state.scheduler.runnable →
      ∃ tcb, ist.state.objects[tid.toObjId]? = some (.tcb tcb) ∧ 0 < tcb.timeSlice ∧
        tcb.pipBoost = none ∧
        (ist.state.scheduler.runQueueOnCore bootCoreId).priorityOf tid =
          some tcb.priority :=
    fun tid hMem => hQueue tid ((SeLe4n.Kernel.RunQueue.mem_toList_iff_mem _ _).mp hMem)
  have hSched : schedulerInvariantBundleFull ist.state := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [queueCurrentConsistent, hCur]
    · exact hNodup
    · unfold currentThreadValid; rw [hCur]; trivial
    · intro tid hMem
      obtain ⟨t, hObj, hPos, _, _⟩ := hRunnableTcb tid hMem
      simp only [hObj]
      exact hPos
    · unfold currentTimeSlicePositive; rw [hCur]; trivial
    · unfold edfCurrentHasEarliestDeadline; rw [hCur]; trivial
    · unfold contextMatchesCurrent; rw [hCur]; trivial
    · intro tid hMem
      obtain ⟨t, hObj, _⟩ := hRunnableTcb tid hMem
      exact ⟨t, hObj⟩
    · intro tid hMem
      obtain ⟨t, hObj, _, hB, hPrio⟩ := hQueue tid hMem
      simp only [hObj]
      rw [hPrio]
      show some t.priority = some (t.priority.raisedBy t.pipBoost)
      rw [hB]; rfl
    · unfold domainTimeRemainingPositive
      rw [hSch]
      exact (by decide : (default : SchedulerState).domainTimeRemainingOnCore bootCoreId > 0)
    · intro e hMem
      have hDS : ist.state.scheduler.domainSchedule = [] := by rw [hSch]; rfl
      rw [hDS] at hMem
      simp at hMem
  -- WS-ZA ZA6.3: the default release slots queue nothing, and no boot context
  -- is linked into a release queue (`bootObjectShapeOffLinks`).
  have hRel : ist.state.releaseQueueRefined := SystemState.releaseQueueRefined_of_empty
    (fun c => by
      rw [hSch]
      show ((default : SchedulerState).replenishQueueOnCore c).entries = []
      rw [(default_state_perCoreInitialized c).2.2.1]; rfl)
    (fun c => by rw [hSch]; exact PerCoreVector.replicate_get _ _ c)
    (fun c => by rw [hSch]; exact PerCoreVector.replicate_get _ _ c)
    (fun c s => by
      unfold SystemState.releaseQueuedOn SystemState.getSchedContext?
      cases hO : ist.state.objects[s.toObjId]? with
      | none => rfl
      | some o =>
        cases o with
        | schedContext sc =>
          have h0 := ((hShape _ _ hO).2.2.2.2.2.1 sc rfl).2.2.2
          simp [h0]
        | _ => rfl)
  -- WS-ZA ZA6.4: no boot context is bound, every one is well formed, and the
  -- default release slots queue nothing, so the refill state is sound.
  have hRefill : ist.state.refillsSound := SystemState.refillsSound_of_empty
    (fun c => by
      rw [hSch]
      show ((default : SchedulerState).replenishQueueOnCore c).entries = []
      rw [(default_state_perCoreInitialized c).2.2.1]; rfl)
    (fun oid sc hO => ⟨((hShape _ _ hO).2.2.2.2.2.1 sc rfl).1,
      ((hShape _ _ hO).2.2.2.2.2.1 sc rfl).2.1⟩)
  refine proofLayerInvariantBundle_of_bootShape ist hShape hFields hTree hAsid hUntyped hSched hCur
    ?_ ?_ hRun hBindings hRel hRefill hFresh hPlaced hCounted hIndexed hMaps
  · have hE : ist.state.scheduler.replenishQueueOnCore bootCoreId = ReplenishQueue.empty := by
      rw [hSch]; exact (default_state_perCoreInitialized bootCoreId).2.2.1
    simp only [replenishQueueValid, hE]
    exact ⟨empty_sorted, empty_sizeConsistent⟩
  · intro tid hMem
    obtain ⟨t, hObj, _, _, hPrio⟩ := hQueue tid hMem
    simp only [hObj]
    exact hPrio

-- ============================================================================
-- U6-G (U-M15): the empty boot satisfies the bundle
-- ============================================================================

/-- U6-G Step 1: Boot from empty config produces the boot's empty state — the
    default state with boot-sized object and ASID tables (WS-UC UC3). -/
theorem bootFromPlatform_empty_state :
    (bootFromPlatform { initialObjects := [] }).state = SystemState.bootEmpty () := rfl

private theorem emptyBoot_objects_none (oid : SeLe4n.ObjId) :
    (bootFromPlatform { initialObjects := [] }).state.objects[oid]? = none := by
  rw [bootFromPlatform_empty_state]
  exact SystemState.bootEmpty_objects_getElem? oid

private theorem emptyBoot_asidLookup_none (a : SeLe4n.ASID) :
    (bootFromPlatform { initialObjects := [] }).state.asidLookup a = none := by
  have hP : ∀ oid, (bootFromPlatform { initialObjects := [] }).state.asidPoolAt? oid = none :=
    fun oid => by unfold SystemState.asidPoolAt?; rw [emptyBoot_objects_none]
  unfold SystemState.asidLookup SystemState.asidPoolView
  simp only [hP]
  split <;> (try rfl)
  split
  · rename_i heq; split at heq <;> cases heq
  · rfl

private theorem emptyBoot_slotCapAt_none (r : SlotRef) :
    (bootFromPlatform { initialObjects := [] }).state.slotCapAt r = none := by
  rw [SystemState.slotCapAt_eq_bind, emptyBoot_objects_none]; rfl

private theorem emptyBoot_getUntyped?_none (u : SeLe4n.ObjId) :
    (bootFromPlatform { initialObjects := [] }).state.getUntyped? u = none := by
  rw [SystemState.getUntyped?_eq_bind, emptyBoot_objects_none]; rfl

/-- U6-G / WS-UC UC3: **the empty boot is of linked boot shape**: it holds no
    object, no ASID and no capability, its derivation tree is empty, and every
    field the boot does not write is the default state's. -/
theorem emptyBoot_bootLinkedShape :
    bootLinkedShape (bootFromPlatform { initialObjects := [] }) := by
  have hO := emptyBoot_objects_none
  have hE : (bootFromPlatform { initialObjects := [] }).state.scheduler.runQueueOnCore
      bootCoreId = SeLe4n.Kernel.RunQueue.empty :=
    (default_state_perCoreInitialized bootCoreId).2.1
  refine ⟨fun oid _ h => (by rw [hO] at h; cases h), ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨fun a _ h => (by rw [emptyBoot_asidLookup_none] at h; cases h),
      emptyBoot_asidLookup_none _, fun oid _ h => (by rw [hO] at h; cases h)⟩,
    fun o₁ _ _ _ h => (by rw [hO] at h; cases h),
    ⟨_, _, _, rfl⟩, ?_, ⟨?_, fun tid hMem => ?_⟩, ?_, fun k => ?_,
    fun _ _ _ _ _ _ h => (by rw [hO] at h; cases h), fun _ _ _ _ h => (by rw [hO] at h; cases h)⟩
  · intro c
    refine SystemState.runQueueRefinedOnCore_of_empty (default_state_perCoreInitialized c).2.1
      (PerCoreVector.replicate_get _ _ c) (fun t => ?_)
    have hNone : (bootFromPlatform { initialObjects := [] }).state.getTcb? t = none := by
      unfold SystemState.getTcb?; rw [hO]
    unfold SystemState.runLinkOn
    rw [hNone]
    rfl
  · rw [hE]; simp
  · rw [hE] at hMem; exact absurd hMem (SeLe4n.Kernel.RunQueue.not_mem_empty _)
  · refine ⟨fun ref h => absurd h (CapDerivationTree.empty_not_mentions ref),
      CapDerivationTree.empty_edgeWellFounded,
      cdtLinksAgree_of_bootEmpty rfl (fun oid _ h => (by rw [hO] at h; cases h)), ?_,
      fun oid cn slot cap hObj _ => (by rw [hO] at hObj; cases hObj),
      fun oid cn slot cap hObj _ => (by rw [hO] at hObj; cases hObj)⟩
    exact ⟨fun r hr => absurd (emptyBoot_slotCapAt_none r) hr,
      ⟨[], CapDerivationTree.TreeOrder.empty_tree CapDerivationTree.empty_edges
        CapDerivationTree.empty_rootChains⟩,
      fun r _ h => absurd (emptyBoot_slotCapAt_none r) (SystemState.namesAt_occupied h),
      fun _ _ _ _ _ hp => absurd (emptyBoot_slotCapAt_none _) hp,
      (by intro _ p _ ⟨_, h, _, _⟩; rw [emptyBoot_slotCapAt_none] at h; cases h),
      (by intro _ p _ ⟨_, h, _, _⟩; rw [emptyBoot_slotCapAt_none] at h; cases h),
      (by intro p _ _ _ _ h; rw [emptyBoot_slotCapAt_none] at h; cases h),
      (by intro _ _ _ p _ ⟨_, h, _, _⟩; rw [emptyBoot_slotCapAt_none] at h; cases h),
      (by intro u _ h; rw [emptyBoot_getUntyped?_none] at h; cases h),
      (by intro u _ _ _ h; rw [emptyBoot_getUntyped?_none] at h; cases h),
      (by intro r _ ⟨_, h, _⟩; rw [emptyBoot_slotCapAt_none] at h; cases h),
      fun _ _ _ => SlotList.Chunked.of_none fun x _ ⟨_, h, _⟩ => by
        rw [emptyBoot_slotCapAt_none] at h; cases h⟩
  · refine ⟨fun c h => ?_, fun c h => ?_⟩ <;> rw [hO] at h <;> simp [notificationBindingCodes] at h

/-- U6-G Step 2: **the boot's empty state satisfies the full runtime invariant
    bundle** — the base case of invariant induction, and the `bootObjectTyping`
    consumer (`archAssumptionConsumer`). -/
theorem emptyBoot_proofLayerInvariantBundle :
    SeLe4n.Kernel.Architecture.proofLayerInvariantBundle
      (bootFromPlatform { initialObjects := [] }).state :=
  have hP : (bootFromPlatform { initialObjects := [] }).state.idPools = #[] := rfl
  proofLayerInvariantBundle_of_bootLinkedShape _ emptyBoot_bootLinkedShape
    (fun _ _ hp => by rw [hP] at hp; simp at hp)
    ⟨fun _ _ _ _ hp => by rw [hP] at hp; simp at hp, fun _ _ hp => by rw [hP] at hp; simp at hp,
      fun _ _ hp => by rw [hP] at hp; simp at hp⟩
    (by
      unfold SystemState.idPoolsCounted idPoolsFreeCount
      rw [hP]
      have := bootFromPlatform_objectIndex_length_le ({ initialObjects := [] } : PlatformConfig)
      simp only [List.length_nil] at this
      simp only [List.map_nil, List.sum_nil]
      unfold maxObjects; omega)
    (fun x hx => by
      have hO := ((bootFromPlatform { initialObjects := [] }).hLifecycleConsistent.index x).mp hx
      cases hc : (bootFromPlatform { initialObjects := [] }).state.objects[x]? with
      | none => exact absurd hc hO
      | some o =>
        obtain ⟨e, he, -⟩ := bootFromPlatform_objects_of_config _ x o hc
        cases he)

/-- U6-G Step 3: Freeze preserves the API invariant bundle.
    If the builder-phase state satisfies `apiInvariantBundle`, then the
    frozen state satisfies `apiInvariantBundle_frozen`. -/
theorem emptyBoot_freeze_preserves :
    SeLe4n.Model.apiInvariantBundle_frozen
      (SeLe4n.Model.freeze
        (bootFromPlatform { initialObjects := [] })) :=
  SeLe4n.Model.freeze_preserves_invariants _ emptyBoot_proofLayerInvariantBundle

/-- U6-G End-to-end bridge (empty config): booting from empty config, then
    freezing, produces a frozen state satisfying the API invariant bundle.

    This is the base-case bridge theorem. It composes:
    1. `bootFromPlatform_empty_state` (boot produces the boot's empty state)
    2. `emptyBoot_proofLayerInvariantBundle` (that state satisfies the full bundle)
    3. `freeze_preserves_invariants` (freeze transfers the bundle)

    For general configs, the bridge requires extending builder operations
    to preserve all 12 components of `proofLayerInvariantBundle` (not just
    the 4 structural invariants). V4-A extends this to general configs. -/
theorem bootToRuntime_invariantBridge_empty :
    let ist := bootFromPlatform { initialObjects := [] }
    SeLe4n.Kernel.Architecture.proofLayerInvariantBundle ist.state ∧
    SeLe4n.Model.apiInvariantBundle_frozen (SeLe4n.Model.freeze ist) :=
  ⟨emptyBoot_proofLayerInvariantBundle, emptyBoot_freeze_preserves⟩

/-- WS-ZA ZA6.8: a state of linked boot shape keeps no linked thread current or
resident. -/
theorem yieldLinkedNotResident_of_bootLinkedShape (ist : IntermediateState)
    (h : bootLinkedShape ist) : ist.state.yieldLinkedNotResident :=
  yieldLinkedNotResident_of_bootShape ist h.1

/-- WS-ZA ZA6.37: **a boot-shaped state carries no fault record** -- the boot
admits no configured thread with one (`bootSafeTcbCheck`), the idle threads are
stored with none, and a start writes only a thread's state, its IPC state and its
run-queue links (`bootObjectShapeOffLinks`), so `faultRecordParked` holds
vacuously. -/
theorem faultRecordParked_of_bootShape (ist : IntermediateState)
    (hShape : ∀ (oid : SeLe4n.ObjId) (obj : KernelObject),
      ist.state.objects[oid]? = some obj → bootObjectShapeOffLinks obj) :
    ist.state.faultRecordParked := by
  intro t tcb hT hF
  have hO := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  have hNone := ((hShape _ _ hO).2.2.2.1 tcb rfl).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [hNone] at hF; cases hF

theorem faultRecordParked_of_bootLinkedShape (ist : IntermediateState)
    (h : bootLinkedShape ist) : ist.state.faultRecordParked :=
  faultRecordParked_of_bootShape ist h.1

/-- WS-SX SX53.2 part 4: **every ASID the checked, idle-storing boot binds is
    a configured address space's** — the idle stores bind nothing, so they
    leave the checked boot's bindings (`bootFromPlatformChecked_ok_asidLookup_configured`):
    each writes a free slot (`bootFromPlatformChecked_ok_idleSlotsFreshAt`). -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_asidLookup_configured
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist)
    (a : SeLe4n.ASID) (oid : SeLe4n.ObjId) (hL : ist.state.asidLookup a = some oid) :
    ∃ e ∈ config.initialObjects, e.id = oid ∧
      ∃ r : VSpaceRoot, e.obj = .vspaceRoot r ∧ r.asid = a := by
  cases hChecked : bootFromPlatformChecked config with
  | error e =>
    rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config e hChecked] at h
    cases h
  | ok base =>
    have hNd := bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config ist h
    rw [bootFromPlatformCheckedWithIdleThreadsFor_map_ok cores config base hChecked
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared cores config ist h)
      hNd] at h
    injection h with h
    subst h
    rw [foldl_storeIdleThread_asidLookup cores base
      (fun c _ => bootFromPlatformChecked_ok_idleSlotsFreshAt config base hChecked c)] at hL
    exact bootFromPlatformChecked_ok_asidLookup_configured config base hChecked a oid hL

/-- WS-SX SX53.2 part 4, part 8: **the checked, idle-storing boot's pool table
    names the configured pool objects**: the idle stores write no table
    (`bootFromPlatformChecked_ok_asidPools`). -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_asidPools
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    ist.state.asidPools = AsidPoolTable.withPools (bootPoolPairs config.initialObjects) := by
  cases hChecked : bootFromPlatformChecked config with
  | error e =>
    rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config e hChecked] at h
    cases h
  | ok base =>
    have hNd := bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config ist h
    rw [bootFromPlatformCheckedWithIdleThreadsFor_map_ok cores config base hChecked
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared cores config ist h)
      hNd] at h
    injection h with h
    subst h
    rw [foldl_storeIdleThread_asidPools cores base]
    exact bootFromPlatformChecked_ok_asidPools config base hChecked

/-- **WS-BP BP7.11**: the checked, idle-storing boot leaves a state of boot
    shape — for any configuration the checked boot accepts and any
    duplicate-free core list.  Each conjunct is discharged from the boot
    itself: the objects' shape from the checked boot's object and root checks
    and the idle TCBs' defaults, the ASID table from the id and ASID gates, the
    untyped regions from `wellFormed`'s placement conjunct, and the boot core's
    queue from the fold, which writes none: it is empty. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_bootStartShape
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    bootStartShape ist := by
  cases hChecked : bootFromPlatformChecked config with
  | error e =>
    rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config e hChecked] at h
    cases h
  | ok base =>
    have hNd := bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config ist h
    rw [bootFromPlatformCheckedWithIdleThreadsFor_map_ok cores config base hChecked
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared cores config ist h)
      hNd] at h
    injection h with h
    subst h
    obtain ⟨hWf, _, _⟩ := bootFromPlatformChecked_ok_shape config base hChecked
    have hFresh := bootFromPlatformChecked_ok_idleSlotsFreshAt config base hChecked
    have hBaseSch := bootFromPlatformChecked_ok_scheduler_eq config base hChecked
    have hSch : (cores.foldl storeIdleThread base).state.scheduler =
        (default : SystemState).scheduler := by
      rw [foldl_storeIdleThread_scheduler, hBaseSch]
    have hQ : (cores.foldl storeIdleThread base).state.scheduler.runQueueOnCore bootCoreId =
        SeLe4n.Kernel.RunQueue.empty := by
      rw [hSch]; exact (default_state_perCoreInitialized bootCoreId).2.1
    refine ⟨?_, foldl_storeIdleThread_bootQuiescentFields cores base
        (bootFromPlatformChecked_ok_bootQuiescentFields config base hChecked),
      foldl_storeIdleThread_preserves_asidBindingsConsistent cores base
        (bootFromPlatformChecked_ok_asidBindingsConsistent config base hChecked)
        (fun c _ => hFresh c),
      ?_, ⟨_, _, _, hSch⟩,
      foldl_storeIdleThread_runQueueRefined cores base
        (bootFromPlatformChecked_ok_runQueueRefined config base hChecked) (fun c _ c' => ?_),
      ⟨?_, ?_⟩, foldl_storeIdleThread_notificationBindingReciprocal cores base hFresh
        (bootFromPlatformChecked_ok_notificationBindingReciprocal config base hChecked), ?_⟩
    · -- Every object: the checked boot's, or an idle TCB.
      intro oid obj hObj
      rcases foldl_storeIdleThread_objects_cases cores base oid obj hObj with
        hB | ⟨c, _, rfl⟩
      · exact bootFromPlatformChecked_ok_bootObjectShape config base hChecked oid obj hB
      · exact readyIdleThread_bootObjectShape c
    · -- The untypeds are the plain boot's, whose regions the placement
      -- conjunct keeps apart.
      refine untypedRegionsDisjoint_of_untyped_subset
        (bootFromPlatform_untypedRegionsDisjoint config
          (config.wellFormed_untypedRegionsDisjoint hWf)) ?_
      intro oid ut hObj
      rcases foldl_storeIdleThread_objects_cases cores base oid _ hObj with
        hB | ⟨c, _, hEq⟩
      · exact bootFromPlatformChecked_ok_untyped config base hChecked oid ut hB
      · cases hEq
    · -- No queue holds anything at the start of the fold.
      have hE : base.state.scheduler.runQueueOnCore c' = SeLe4n.Kernel.RunQueue.empty := by
        rw [hBaseSch]; exact (default_state_perCoreInitialized c').2.1
      rw [hE]
      exact SeLe4n.Kernel.RunQueue.contains_false_of_not_mem
        (SeLe4n.Kernel.RunQueue.not_mem_empty _)
    · -- The boot core's queue is empty: duplicate-free...
      show ((cores.foldl storeIdleThread base).state.scheduler.runQueueOnCore
        bootCoreId).toList.Nodup
      rw [hQ, SeLe4n.Kernel.RunQueue.toList_empty]
      exact List.nodup_nil
    · -- ...and holds no thread to resolve.
      intro tid hMem
      rw [hQ] at hMem
      exact absurd hMem (SeLe4n.Kernel.RunQueue.not_mem_empty tid)
    · -- WS-SX SX5.3: no root carries an epoch, and no thread slot a record.
      refine SystemState.liveMappingsRecorded_of_epochsVacant (fun rid root hR => ?_)
        (fun tid t sl cap hT hc => ?_)
      · rcases foldl_storeIdleThread_objects_cases cores base rid _ hR with hB | ⟨c, _, hEq⟩
        · exact bootFromPlatformChecked_ok_epochsVacant config base hChecked rid root hB
        · cases hEq
      · rcases foldl_storeIdleThread_objects_cases cores base tid _ hT with hB | ⟨c, _, hEq⟩
        · exact ((bootFromPlatformChecked_ok_bootObjectShape config base hChecked tid _ hB).1.2.2.2.1
            t rfl).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2 sl cap hc
        · cases hEq
          exact ((readyIdleThread_bootObjectShape c).1.2.2.2.1 _ rfl).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2
            sl cap hc

end SeLe4n.Platform.Boot
