-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

-- The whole kernel: the exerciser image calls its library root's initializer
-- in place of the kernel's (`rust/sele4n-hal/src/lean_entry.rs`), so the
-- exerciser's modules must reach everything the kernel's root does.
import SeLe4n

/-!
# The allocation exerciser's deployment, on any board (WS-ZA ZA5.13, WS-RB RB3)

The test image that carries the in-image drivers (`smp_exercisers`) measures
the heap allocations of every syscall round trip
(`rust/sele4n-hal/src/smp_exercisers.rs`).  It boots this deployment instead of
the shipped one, on the Raspberry Pi 5 (`SeLe4n/Platform/RPi5/Exerciser.lean`,
on rpi5_machine's `raspi5b`) and on QEMU `virt`
(`SeLe4n/Platform/QemuVirt/Exerciser.lean`).  Everything the exerciser's
scenarios name is here, once: the objects and their ids, the root CNode's
slots, the labeling, and where the boot builds the root task's IPC buffer
(`rootServer`, WS-SX SX5).  A board supplies only its memory: the page its boot table pool
starts each address space's top-level table at (`tablePage`) and the RAM the
boot maps outside the kernel's extent (`extensions`).  So the HAL drives one
layout on both boards, and a count that differs between them is a finding
about the kernel, not about the deployment.

The shipped deployments refuse four of the calls the exerciser measures — the
declassification, the declassified signal, the audit read and the audit drain
— before they do anything: their declassification policy denies every
downgrade and they configure no audit monitor.  A refusal measures nothing, so
this deployment differs from the shipped labeling in five ways, each the least
its scenarios need, and in nothing else.

* **The labeling** (`deploymentLabeling`): the shipped partition at the shipped
  boundary (`upperDomainBase`) with the shipped witnesses, its lower half
  labeled `kernelTrusted` rather than `lowTrusted`.  The audit monitor's
  clearance must be a top of the lattice (`validatedAuditMonitorClearance`), and
  a monitor must dominate it, so the boot domain's threads must be at the top;
  the upper half stays `highUntrusted`, so the two halves still carry
  different labels (the boot guard's `verifiesDeclaredSeparation`).
  Information may now flow up into the boot domain, which the shipped
  confinement forbids: this image is a test image, and the shipped images keep
  the confinement.
* **One downgrade** (`declassificationPolicy`): from the boot domain to the
  upper one, the one pair the base lattice refuses that a boot thread can
  reach.
* **The audit monitor**: the clearance is the top, so the boot domain's
  threads qualify, and the root task holds the boot audit capability in slot
  10 (`auditSlot`, the exerciser's copy slot), which the exerciser deletes
  before the invocation scenarios copy into it.
* **Interrupt handlers at run time** (WS-ZA ZA6.32): the boot binds no line,
  as seL4's does not.  The exerciser issues the handler capabilities of two
  shared peripheral interrupts its board wires to nothing (the HAL's
  `IRQ_BOUND_LINE` / `IRQ_UNBOUND_LINE`, per board) from the root task's
  IRQControl capability (`seL4_IRQControl_Get`) into slots 24 and 25, and binds
  the first to the interrupt notification, so the interrupt entry's bound and
  unbound branches each have a line the exerciser raises at the distributor.

| Object | Id |
|---|---|
| root task TCB (the lower separation witness) | `2` |
| root task CNode (64 slots, 58-bit guard) | `3` |
| root task VSpace (ASID 1, pool page 0) | `4` |
| interrupt notification | `5` |
| root task untyped: the boot domain's part of the first extension's untyped part (`lowerLabelPartOf`, `untypedExtentsOf`) | `6` |
| partner TCB (`.Inactive` until resumed) | `7` |
| endpoint | `8` |
| reply object | `9` |
| scheduling context (unconfigured, unbound) | `10` |
| the root task's IPC buffer frame and the three tables that reach it, which the boot builds (`rootServer`) | `11` to `14` |
| one untyped per further extension (boards past their first gigabyte) | `0x7000`, … |
| untrusted initial TCB (the upper witness, pinned to core 1) | `0x10_0000` |
| its CNode | `0x10_0001` |
| its VSpace (ASID 32768, pool 64, page 1) | `0x10_0002` |
| the root task's untrusted-domain untyped: the rest of the first extension's untyped part (`upperLabelPartOf`) | `0x10_0003` |

Every untyped's id lies in its domain's id range and its region in its
domain's memory (`Boot.bootUntypedsLabelled`, WS-SX SX53.1): a retype from the
root task's untyped draws boot-domain ids and carves boot-domain memory, and
one from the untrusted-domain untyped draws untrusted-domain ids and carves
that domain's memory.  The root server's four pages lie directly below the
last extension's region map (`Platform.rootServerReservationOf`), and that
extension's untyped part stops below them (`Platform.untypedExtentsOf`), so on
a board whose boot maps one extension the untrusted-domain untyped ends where
the reservation begins.

**Not in the shipped images.**  These modules are their own library
(`SeLe4nExerciser` in `lakefile.toml`, rooted at `SeLe4n.Platform.Exerciser`),
outside `SeLe4n.lean`'s import closure, so the kernel's archive
(`libsele4n.a`) holds none of it.  The archive builder compiles them into a
second archive (`libsele4n_exerciser.a`) with its own link roots, and only an
exerciser image links them (`rust/sele4n-hal/build.rs`) and runs their
initializer.  `scripts/check_kernel_image.py --excludes` refuses a shipped
image that defines any symbol of that archive.
-/

namespace SeLe4n.Platform.Exerciser

open SeLe4n.Model
open SeLe4n.Platform.Boot
open SeLe4n.Platform.FFI
open SeLe4n.Platform.RPi5 (rpi5InitialThread rpi5InitialCap rpi5InitialCNode rpi5InitialUntyped
  schedControlBootSlots)

-- ============================================================================
-- The labeling
-- ============================================================================

/-- The index the untrusted domain begins at: the boundary both boards' shipped
    deployments draw (`rpi5UpperDomainBase`, `qemuVirtUpperDomainBase`). -/
def upperDomainBase : Nat := 0x10_0000

/-- The lower separation witness, the root task's TCB: the shipped one on both
    boards (`rpi5LowerWitnessIndex`, `qemuVirtLowerWitnessIndex`). -/
def lowerWitnessIndex : Nat := 2

theorem lowerWitnessIndex_admissible :
    SeLe4n.Kernel.separationWitnessAdmissible ⟨lowerWitnessIndex⟩ = true := by
  decide

theorem lowerWitnessIndex_below_boundary :
    lowerWitnessIndex < SeLe4n.Kernel.separationBoundary upperDomainBase := by
  decide

/-- The exerciser's one authorized downgrade: from the boot domain
    (`kernelTrusted`, domain 3) to the upper one (`highUntrusted`, domain 2). -/
def declassificationPolicy : SeLe4n.Kernel.DeclassificationPolicy :=
  { canDeclassify := fun src dst =>
      src.id == (SeLe4n.Kernel.embedLegacyLabel .kernelTrusted).id &&
        dst.id == (SeLe4n.Kernel.embedLegacyLabel .highUntrusted).id }

/-- The exerciser's entity labels: the shipped partition, its lower half at the
    top of the lattice. -/
def entityLabel (index : Nat) : SeLe4n.Kernel.SecurityLabel :=
  SeLe4n.Kernel.indexPartitionedLabel upperDomainBase .kernelTrusted .highUntrusted index

/-- The exerciser's labeling: the shipped partition at the shipped boundary and
    witnesses, its lower half at the top of the lattice, one downgrade and the
    top as the audit monitor's clearance.  An endpoint's flow
    label is its entity label, so the two agree everywhere. -/
def deploymentLabeling : SeLe4n.Kernel.DeploymentLabeling :=
  { SeLe4n.Kernel.indexPartitionedDeploymentLabeling upperDomainBase
      lowerWitnessIndex .kernelTrusted .highUntrusted (by decide)
      lowerWitnessIndex_admissible lowerWitnessIndex_below_boundary with
    entityLabelOf := entityLabel
    endpointLabelOf := fun oid => entityLabel oid.toNat
    hSeparated := by decide
    hEndpointObjectCoherence := fun _ => SeLe4n.Kernel.securityFlowsTo_refl _
    declassificationPolicy := declassificationPolicy
    auditMonitorClearance := some (SeLe4n.Kernel.embedLegacyLabel .kernelTrusted) }

/-- The exerciser's policy authorizes exactly one pair: the boot domain to the
    upper one. -/
theorem declassificationPolicy_canDeclassify_iff (src dst : SeLe4n.Kernel.SecurityDomain) :
    declassificationPolicy.canDeclassify src dst = true ↔
      src = SeLe4n.Kernel.embedLegacyLabel .kernelTrusted ∧
        dst = SeLe4n.Kernel.embedLegacyLabel .highUntrusted := by
  obtain ⟨s⟩ := src
  obtain ⟨d⟩ := dst
  simp [declassificationPolicy, SeLe4n.Kernel.embedLegacyLabel,
    SeLe4n.Kernel.SecurityLabel.kernelTrusted, SeLe4n.Kernel.SecurityLabel.highUntrusted]

/-- The exerciser's monitor clearance validates — it is the top — so its audit
    calls are not refused for want of a monitor. -/
theorem validatedAuditMonitorClearance_eq :
    SeLe4n.Kernel.validatedAuditMonitorClearance
        (SeLe4n.Kernel.deploymentLabelingContext deploymentLabeling) =
      some (SeLe4n.Kernel.embedLegacyLabel .kernelTrusted) := by
  decide

-- ============================================================================
-- Object ids and the root CNode's slots
-- ============================================================================

/-- The root task's TCB — the lower separation witness. -/
def rootTaskTcbId : SeLe4n.ObjId := ⟨lowerWitnessIndex⟩
/-- The root task's CNode. -/
def rootTaskCNodeId : SeLe4n.ObjId := ⟨3⟩
/-- The root task's VSpace. -/
def rootTaskVSpaceId : SeLe4n.ObjId := ⟨4⟩
/-- The notification the root task binds its interrupt handlers to. -/
def interruptNotificationId : SeLe4n.ObjId := ⟨5⟩
/-- The root task's untyped, over its board's first extension. -/
def rootTaskUntypedId : SeLe4n.ObjId := ⟨6⟩
/-- **WS-ZA ZA4.1**: a second boot-domain thread.  The root task cannot make a
    thread, an endpoint or a reply object itself (untyped retype carves frames,
    page tables, untypeds and address spaces only), so the scenarios that need
    a partner — a send that finds a receiver waiting, a call answered by a
    reply, a wait woken by a signal — have their objects configured here.  The
    thread shares the root task's CSpace and address space and stays
    `.Inactive` until the exerciser resumes it. -/
def partnerTcbId : SeLe4n.ObjId := ⟨7⟩
/-- The endpoint the partner scenarios rendezvous on. -/
def endpointId : SeLe4n.ObjId := ⟨8⟩
/-- The reply object a call's receiver answers through. -/
def replyId : SeLe4n.ObjId := ⟨9⟩
/-- **WS-ZA ZA5.2**: the scheduling context the exerciser configures, binds to
    the partner and unbinds, configured here because the root task cannot make
    one. -/
def schedContextId : SeLe4n.ObjId := ⟨10⟩
/-- **WS-SX SX5.1**: the first of the root server's four object ids — its IPC
    buffer frame's, then the three tables' — the first above the boot objects. -/
def rootServerFirstObjId : SeLe4n.ObjId := ⟨11⟩
/-- The first id of the untypeds over a board's further extensions: the top of
    the boot domain's id range (`confinedObjIdRanges`), so each is a
    boot-domain untyped (WS-SX SX53.1). -/
def extraUntypedIdBase : Nat := 0x7000
/-- **WS-SX SX53.2 part 8: the untyped the exerciser makes its ASID pools
    from** (`poolUntyped`), at an id of the boot domain's range below its boot
    pools' and the further extensions' untypeds'.  Part 10 retires it. -/
def poolUntypedId : SeLe4n.ObjId :=
  ⟨lowerWitnessIndex + SeLe4n.Platform.confinedObjIdRangeSize - 5⟩
/-- The untrusted domain's initial TCB — the upper separation witness. -/
def untrustedTcbId : SeLe4n.ObjId := ⟨upperDomainBase⟩
/-- Its CNode. -/
def untrustedCNodeId : SeLe4n.ObjId := ⟨upperDomainBase + 1⟩
/-- Its VSpace. -/
def untrustedVSpaceId : SeLe4n.ObjId := ⟨upperDomainBase + 2⟩
/-- **WS-SX SX53.1 (D87)**: the root task's untyped over the untrusted
    domain's memory, at an id of that domain's range. -/
def upperUntypedId : SeLe4n.ObjId := ⟨upperDomainBase + 3⟩

/-- The core the untrusted thread is pinned to — core 1, so the two domains'
    threads start on two cores. -/
def untrustedCore : SeLe4n.Kernel.Concurrency.CoreId := ⟨1, by decide⟩

/-- The root CNode's guard: its top bit set, so a slot's capability address is
    `2^63 + n`.  WS-ZA ZA4.8: every capability address the exerciser resolves is
    then a word that does not fit a scalar `Nat`, and its guard and slot are
    read from that word on every lookup the gate measures. -/
def rootTaskCNodeGuard : UInt64 := 2 ^ 57

/-- The root guard's width: 58 bits above the 6-bit radix, so one level
    resolves a whole 64-bit CPtr.  Carried by the capabilities naming the root
    CNode (each root thread's CSpace root and the CNode's own slot 2), as seL4
    keeps a CNode's guard in `cap_cnode_cap`. -/
def rootTaskCNodeGuardSize : UInt8 := 58

/-- **WS-ZA ZA6.4**: the first of the root task's scheduling-control slots, core
    `c`'s at `16 + c`. -/
def schedControlSlotBase : Nat := 16

/-- **WS-ZA ZA6.32**: the root task's interrupt-control slot, above the
    scheduling controls — seL4's boot info `seL4_CapIRQControl`. -/
def irqControlSlot : Nat := 20

/-- **WS-SX SX6.7**: the root task's service-registry slot, past the root
    server's frame and tables (`rootServerFrameSlot` and the three after it),
    which no scenario fills.  `rust/sele4n-hal/src/smp_exercisers.rs` names it
    `SERVICE_REGISTRY_SLOT`. -/
def serviceRegistrySlot : Nat := 36

/-- **WS-SX SX53.2 part 3**: the root CNode slot of the root task's capability
    to ASID pool 0 (seL4's `seL4_CapInitThreadASIDPool`), a retype window's
    slot past the empty slots the refusal and walk scenarios name (48 to 52).
    The exerciser invokes it, assigns the lifecycle scenario's carved VSpace
    roots through it (part 4), and deletes it before the windows run, so the
    windows find the slot empty.  `rust/sele4n-hal/src/smp_exercisers.rs`
    names it `ASID_POOL_SLOT`. -/
def asidPoolSlot : Nat := 53

/-- **The ASID pool the exerciser's boot takes and binds nothing in**: a pool
    slot of the trusted label (the lower half of the table) beside pool 0, so the
    exerciser can assign into a pool whose entries are all still the boot's
    zeros.  Its first assign is the one write a pool array shared at boot
    would copy (`AsidPoolTable.freshPool`), and the heap gate reads it. -/
def emptyBootAsidPool : Nat := 1

/-- **WS-SX SX53.2 part 9**: the object id of pool 0, the root task's own
    ASID's pool, near the top of the trusted label's id range
    (`SeLe4n.Platform.confinedBootAsidPoolId`); the capability in
    `asidPoolSlot` names it. -/
def bootAsidPoolId : SeLe4n.ObjId := SeLe4n.Platform.confinedBootAsidPoolId lowerWitnessIndex 2

/-- **WS-SX SX53.2 part 9**: the object id of `emptyBootAsidPool`'s pool, beside
    pool 0's; the capability in `emptyAsidPoolSlot` names it. -/
def emptyBootAsidPoolId : SeLe4n.ObjId :=
  SeLe4n.Platform.confinedBootAsidPoolId lowerWitnessIndex 3

/-- **WS-SX SX53.2 part 8: the exerciser's boot ASID pool objects**,
    `(slot, id)`: each label's first pool, which binds that label's boot
    address space's ASID, and `emptyBootAsidPool`, which binds none; pools 0 and
    `emptyBootAsidPool` near the top of the trusted label's id range, below
    the two ids at its top that the further extensions' untypeds take
    (`extraUntypedIdBase`), the upper pool at the top of the untrusted label's
    (`SeLe4n.Platform.confinedBootAsidPoolId`), so each carries the label of the
    address spaces it binds (`bootRootsAsidLabelled`). -/
def bootAsidPools : List (Nat × SeLe4n.ObjId) :=
  [(0, bootAsidPoolId),
   (emptyBootAsidPool, emptyBootAsidPoolId),
   (SeLe4n.Platform.confinedUpperAsidPool,
    SeLe4n.Platform.confinedBootAsidPoolId upperDomainBase 0)]

/-- The root CNode slot of the root task's capability to `emptyBootAsidPool`,
    a retype window's slot no earlier scenario names, deleted with
    `asidPoolSlot`'s before the windows run.
    `rust/sele4n-hal/src/smp_exercisers.rs` names it `EMPTY_ASID_POOL_SLOT`. -/
def emptyAsidPoolSlot : Nat := 56

/-- **WS-SX SX53.2 part 6**: the root CNode slot of the root task's
    ASID-control capability (seL4's `seL4_CapASIDControl`), a retype window's
    slot no other scenario names.  The exerciser runs as the initialiser
    (D86): it holds the capability while the table carries both labels'
    pools, which `asidControlConfined` (`pas_refined`'s ASID-control clause)
    does not admit, so it makes a pool through it and deletes it with the pool
    capabilities before the windows run, which rely on the partitioned
    invariants.
    `rust/sele4n-hal/src/smp_exercisers.rs` names it `ASID_CONTROL_SLOT`. -/
def asidControlSlot : Nat := 57

/-- **WS-SX SX53.2 part 8: the root CNode slot of the root task's capability
    to `poolUntyped`**, a retype window's slot no other scenario names, and the
    slot after it, which holds the untyped's first carve, kept while the
    exerciser makes pools from it so the untyped is never reset over them;
    both deleted before the windows run.  A pool object outlives its
    capability until part 10 wires its retire, so its untyped cannot be reset
    once a pool is carved from it; the exerciser therefore makes its pools
    from this untyped, which no other scenario carves from, and leaves the
    root task's untyped resettable.  `rust/sele4n-hal/src/smp_exercisers.rs`
    names them `POOL_UNTYPED_SLOT` and `POOL_ANCHOR_SLOT`. -/
def poolUntypedSlot : Nat := 58

/-- The root CNode slot holding the boot audit capability: the exerciser's copy
    slot, which no scenario fills before the audit scenarios end, and whose
    next use is a copy rather than a carve. -/
def auditSlot : SeLe4n.Slot := SeLe4n.Slot.ofNat 10

/-- **WS-SX SX5.1**: the root CNode slot of the root task's IPC buffer frame's
    capability, which the boot installs mapped (seL4's
    `seL4_CapInitThreadIPCBuffer`), the three tables' in the slots after it:
    past the 32 slots the shipped root CNodes have, which the exerciser's
    scenarios fill.  `rust/sele4n-hal/src/smp_exercisers.rs` names it
    `ROOT_IPC_BUFFER_FRAME_SLOT`. -/
def rootServerFrameSlot : Nat := 32

/-- The first root CNode slot of the further extensions' untypeds: the top
    three but one, above every slot a scenario names. -/
def extraUntypedSlotBase : Nat := 61

/-- **WS-SX SX53.1 (D87)**: the root CNode slot of the root task's
    untrusted-domain untyped: the top one, past the retype windows' slots
    (37 to 62).  `rust/sele4n-hal/src/smp_exercisers.rs` names it
    `UPPER_UNTYPED_SLOT`. -/
def upperUntypedSlot : Nat := 63

/-- **The root task's IPC buffer address**: the first page of the 512 GiB
    window under level-0 index 2 of its address space, a window no exerciser
    scenario maps into (the scenarios' window is index 1, the HAL's
    `FRAME_VADDR`).  `rust/sele4n-hal/src/smp_exercisers.rs` names it
    `ROOT_IPC_BUFFER`. -/
def rootIpcBufferVAddr : Nat := 2 <<< 39

/-- The root task's boot capabilities, by slot: its own TCB, CNode (with the
    exerciser's guard) and VSpace, the interrupt notification, the untyped,
    the partner thread, endpoint and reply object, and in slot 0 the scheduling
    context (slot 9 is left free for the reply capability the exerciser mints
    from slot 8, and slots 10 to 15 for what it copies and carves), the
    interrupt control, the service registry (`serviceRegistrySlot`), each
    core's scheduling control, the audit trail's
    capability with read and write (`Capability.auditTrailManage`), and one
    per further extension's untyped (`extraUntypeds`, `count` of them), and
    (WS-SX SX53.1) the untrusted domain's untyped (`upperUntypedSlot`), and
    (WS-SX SX53.2 part 3) pool 0's capability (`asidPoolSlot`), and the
    capability to the pool the boot leaves empty (`emptyAsidPoolSlot`), and
    (part 6) the ASID-control capability (`asidControlSlot`), and (part 8)
    the untyped the exerciser makes pools from (`poolUntypedSlot`).  The
    boot adds the root server's four (`rootServerFrameSlot`). -/
def rootTaskCNodeSlots (count : Nat) : List (SeLe4n.Slot × Capability) :=
  [ (SeLe4n.Slot.ofNat 1, rpi5InitialCap rootTaskTcbId [.read, .write, .grant, .grantReply])
  , (SeLe4n.Slot.ofNat 2, rpi5InitialCap rootTaskCNodeId [.read, .write, .grant, .grantReply]
      rootTaskCNodeGuard rootTaskCNodeGuardSize)
  , (SeLe4n.Slot.ofNat 3, rpi5InitialCap rootTaskVSpaceId [.read, .write])
  , (SeLe4n.Slot.ofNat 4, rpi5InitialCap interruptNotificationId [.read, .write])
  , (SeLe4n.Slot.ofNat 5, rpi5InitialCap rootTaskUntypedId [.read, .write, .retype])
  , (SeLe4n.Slot.ofNat 6, rpi5InitialCap partnerTcbId [.read, .write, .grant, .grantReply])
  , (SeLe4n.Slot.ofNat 7, rpi5InitialCap endpointId [.read, .write, .grant, .grantReply])
  , (SeLe4n.Slot.ofNat 8, rpi5InitialCap replyId [.read, .write, .grant])
  , (SeLe4n.Slot.ofNat 0, rpi5InitialCap schedContextId [.read, .write])
  , (SeLe4n.Slot.ofNat irqControlSlot, Capability.irqControl)
  , (SeLe4n.Slot.ofNat serviceRegistrySlot, Capability.serviceRegistry)
  , (SeLe4n.Slot.ofNat asidPoolSlot, Capability.asidPoolOf bootAsidPoolId)
  , (SeLe4n.Slot.ofNat emptyAsidPoolSlot, Capability.asidPoolOf emptyBootAsidPoolId)
  , (SeLe4n.Slot.ofNat asidControlSlot, Capability.asidControl)
  , (SeLe4n.Slot.ofNat poolUntypedSlot,
      rpi5InitialCap poolUntypedId [.read, .write, .retype])
  , (SeLe4n.Slot.ofNat upperUntypedSlot,
      rpi5InitialCap upperUntypedId [.read, .write, .retype]) ] ++
  schedControlBootSlots schedControlSlotBase ++
  [ (auditSlot, Capability.auditTrailManage) ] ++
  (List.range count).map fun i =>
    (SeLe4n.Slot.ofNat (extraUntypedSlotBase + i),
      rpi5InitialCap ⟨extraUntypedIdBase + i⟩ [.read, .write, .retype])

/-- The root CNode: 64 slots, one level resolving a whole 64-bit CPtr through
    the 58-bit guard its capabilities carry. -/
def rootTaskCNode (count : Nat) : CNode :=
  CNode.ofList 6 (rootTaskCNodeSlots count)

/-- The untrusted thread's CNode: its own objects and nothing of the boot
    domain's. -/
def untrustedCNode : CNode :=
  rpi5InitialCNode
    [ (SeLe4n.Slot.ofNat 1, rpi5InitialCap untrustedTcbId [.read, .write, .grant, .grantReply])
    , (SeLe4n.Slot.ofNat 2, rpi5InitialCap untrustedCNodeId [.read, .write, .grant, .grantReply]
      (guardSize := 60))
    , (SeLe4n.Slot.ofNat 3, rpi5InitialCap untrustedVSpaceId [.read, .write]) ]

-- ============================================================================
-- Objects, over a board's memory
-- ============================================================================

/-- An empty user address space on `asid` whose top-level table is the
    `page`-th page of the board's table-page pool. -/
def initialVSpace (tablePage : Nat → SeLe4n.PAddr) (asid : SeLe4n.ASID) (page : Nat) :
    VSpaceRoot :=
  { asid := asid, mappings := SeLe4n.Kernel.RobinHood.RHTable.empty 16
    tableBase := some (tablePage page) }

/-- **WS-SX SX53.2 part 8: the bytes of `poolUntyped`**: four pages, the
    untyped's first carve and each run's one-page child untyped a pool is made
    from. -/
def poolUntypedBytes : Nat := 4 * 4096

/-- The root task's untyped: the boot domain's part (`lowerLabelPartOf`) of the
    first extension's untyped part (`untypedExtentsOf`: below the region map's
    reservation, and below the root server's when the first extension is the
    last), less its top `poolUntypedBytes` (`poolUntyped`, WS-SX SX53.2
    part 8). -/
def rootTaskUntyped (extensions : List (Nat × Nat)) : UntypedObject :=
  rpi5InitialUntyped (lowerLabelPartOf ((untypedExtentsOf extensions).headD (0, 0))).1
    ((lowerLabelPartOf ((untypedExtentsOf extensions).headD (0, 0))).2 - poolUntypedBytes)

/-- **WS-SX SX53.2 part 8: the untyped the exerciser makes its ASID pools
    from**: the top `poolUntypedBytes` of the boot domain's part of the first
    extension, above the root task's untyped (`poolUntypedSlot` says why). -/
def poolUntyped (extensions : List (Nat × Nat)) : UntypedObject :=
  rpi5InitialUntyped
    ((lowerLabelPartOf ((untypedExtentsOf extensions).headD (0, 0))).1 +
      (lowerLabelPartOf ((untypedExtentsOf extensions).headD (0, 0))).2 - poolUntypedBytes)
    poolUntypedBytes

/-- **WS-SX SX53.1 (D87)**: the root task's untrusted-domain untyped: the rest
    of the first extension's untyped part (`upperLabelPartOf`). -/
def upperUntyped (extensions : List (Nat × Nat)) : UntypedObject :=
  rpi5InitialUntyped (upperLabelPartOf ((untypedExtentsOf extensions).headD (0, 0))).1
    (upperLabelPartOf ((untypedExtentsOf extensions).headD (0, 0))).2

/-- One untyped per further extension, each over its untyped part
    (`untypedExtentsOf`), the `i`-th at id `extraUntypedIdBase + i`. -/
def extraUntypeds (extensions : List (Nat × Nat)) : List (SeLe4n.ObjId × UntypedObject) :=
  (untypedExtentsOf extensions).tail.mapIdx fun i e =>
    (⟨extraUntypedIdBase + i⟩, rpi5InitialUntyped e.1 e.2)

/-- **WS-SX SX5.1 (D13, D14): where the boot builds the root task's IPC
    buffer** on a board whose boot maps `extensions`: four pages directly below
    the last extension's region map (`rootServerReservationOf`), the objects at
    `rootServerFirstObjId` up, their capabilities at `rootServerFrameSlot` up,
    and the buffer at `rootIpcBufferVAddr`.  What each board's exerciser
    binding returns as its `rootServerFor`. -/
def rootServer (extensions : List (Nat × Nat)) : Option RootServerReservation :=
  rootServerReservationOf extensions ⟨lowerWitnessIndex⟩ (SeLe4n.VAddr.ofNat rootIpcBufferVAddr)
    rootServerFirstObjId (SeLe4n.Slot.ofNat rootServerFrameSlot)

private def tcbEntry (id : SeLe4n.ObjId) (tcb : TCB) : ObjectEntry :=
  { id := id, obj := .tcb tcb
    hSlots := fun _ h => nomatch h
    hMappings := fun _ h => nomatch h }

private def cnodeEntry (id : SeLe4n.ObjId) (cn : CNode) : ObjectEntry :=
  { id := id, obj := .cnode cn
    hSlots := fun _ h => by cases h; exact CNode.slotsUnique_holds _
    hMappings := fun _ h => nomatch h }

private def vspaceEntry (tablePage : Nat → SeLe4n.PAddr) (id : SeLe4n.ObjId)
    (asid : SeLe4n.ASID) (page : Nat) : ObjectEntry :=
  { id := id, obj := .vspaceRoot (initialVSpace tablePage asid page)
    hSlots := fun _ h => nomatch h
    hMappings := fun _ h => by
      cases h; exact SeLe4n.Kernel.RobinHood.RHTable.empty_invExt 16 (by omega) }

/-- WS-SX SX53.3 part 3.4: a configured address space passes the object check
    by its other conjuncts, its fresh top entries read through
    `bootSafeObjectCheck_vspaceRoot_of_freshTop`, so a board's proof decides
    the rest without evaluating them. -/
theorem bootSafeObjectCheck_vspaceEntry (tablePage : Nat → SeLe4n.PAddr) (id : SeLe4n.ObjId)
    (asid : SeLe4n.ASID) (page : Nat) :
    bootSafeObjectCheck (vspaceEntry tablePage id asid page).obj =
      (decide (0 < (initialVSpace tablePage asid page).asid.val) &&
        decide ((initialVSpace tablePage asid page).asid.val ≤ asidPoolCount * asidPoolSize) &&
        decide ((initialVSpace tablePage asid page).mappings.size = 0) &&
        (initialVSpace tablePage asid page).tables.isEmpty &&
        decide (4 ≤ (initialVSpace tablePage asid page).mappings.capacity) &&
        (initialVSpace tablePage asid page).mappingEpochs.vacant) :=
  bootSafeObjectCheck_vspaceRoot_of_freshTop rfl

/-- WS-SX SX53.3 part 3.4: a configured address space names no idle slot — it
    holds no table slot, and its fresh top entries are read through
    `bootObjectReferencesReservedIdleSlot_vspaceRoot_of_freshTop`. -/
theorem bootObjectReferencesReservedIdleSlot_vspaceEntry (tablePage : Nat → SeLe4n.PAddr)
    (id : SeLe4n.ObjId) (asid : SeLe4n.ASID) (page : Nat) :
    bootObjectReferencesReservedIdleSlot (vspaceEntry tablePage id asid page).obj = false :=
  bootObjectReferencesReservedIdleSlot_vspaceRoot_of_freshTop rfl

private def untypedEntry (id : SeLe4n.ObjId) (ut : UntypedObject) : ObjectEntry :=
  { id := id, obj := .untyped ut
    hSlots := fun _ h => nomatch h
    hMappings := fun _ h => nomatch h }

private def notificationEntry (id : SeLe4n.ObjId) : ObjectEntry :=
  { id := id
    obj := .notification
      { state := .idle, hasPendingBadge := false, pendingWord := SeLe4n.Badge.zero }
    hSlots := fun _ h => nomatch h
    hMappings := fun _ h => nomatch h }

private def endpointEntry (id : SeLe4n.ObjId) : ObjectEntry :=
  { id := id, obj := .endpoint {}
    hSlots := fun _ h => nomatch h
    hMappings := fun _ h => nomatch h }

private def replyEntry (id : SeLe4n.ObjId) : ObjectEntry :=
  { id := id, obj := .reply (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId id))
    hSlots := fun _ h => nomatch h
    hMappings := fun _ h => nomatch h }

private def schedContextEntry (id : SeLe4n.ObjId) : ObjectEntry :=
  { id := id
    obj := .schedContext
      (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId id))
    hSlots := fun _ h => nomatch h
    hMappings := fun _ h => nomatch h }

/-- The root thread and the partner: both in the root task's CSpace, through
    the exerciser's guard, and its address space. -/
def rootThread (id : SeLe4n.ObjId) : TCB :=
  rpi5InitialThread id rootTaskCNodeId rootTaskVSpaceId rootTaskCNodeGuard rootTaskCNodeGuardSize

/-- The untrusted domain's initial thread, pinned to `untrustedCore`. -/
def untrustedThread : TCB :=
  { rpi5InitialThread untrustedTcbId untrustedCNodeId untrustedVSpaceId with
    cpuAffinity := some untrustedCore }

/-- **The exerciser's objects on a board beside its boot ASID pools**: whose
    boot table pool starts at `tablePage` and whose boot maps `extensions`
    outside the kernel's extent (`Platform.FFI.extendBootRamMap`'s
    argument). -/
def configuredObjects (tablePage : Nat → SeLe4n.PAddr) (extensions : List (Nat × Nat)) :
    List ObjectEntry :=
  [ tcbEntry rootTaskTcbId (rootThread rootTaskTcbId)
  , cnodeEntry rootTaskCNodeId (rootTaskCNode extensions.tail.length)
  , vspaceEntry tablePage rootTaskVSpaceId (SeLe4n.ASID.ofNat 1) 0
  , notificationEntry interruptNotificationId
  , untypedEntry rootTaskUntypedId (rootTaskUntyped extensions)
  , untypedEntry poolUntypedId (poolUntyped extensions)
  , tcbEntry partnerTcbId (rootThread partnerTcbId)
  , endpointEntry endpointId
  , replyEntry replyId
  , schedContextEntry schedContextId
  , tcbEntry untrustedTcbId untrustedThread
  , cnodeEntry untrustedCNodeId untrustedCNode
  , vspaceEntry tablePage untrustedVSpaceId SeLe4n.Platform.confinedUpperBootAsid 1
  , untypedEntry upperUntypedId (upperUntyped extensions) ] ++
  (extraUntypeds extensions).map fun u => untypedEntry u.1 u.2

/-- **The exerciser's initial objects on a board**: its objects and its boot
    ASID pools, each binding the address spaces of its slot
    (`withBootAsidPools`). -/
def initialObjects (tablePage : Nat → SeLe4n.PAddr) (extensions : List (Nat × Nat)) :
    List ObjectEntry :=
  withBootAsidPools (configuredObjects tablePage extensions) bootAsidPools

/-- On a board whose boot maps one extension, the root task's untypeds run
    from the extension's base to the root server's reservation, which ends at
    the region map's base — the boot domain's first, then (WS-SX SX53.2
    part 8) the untyped its pools are made from, then the untrusted domain's
    from where that ends: the exerciser hands the root task the memory the
    shipped deployment does, and none of the reservation's or the map's
    pages. -/
theorem rootTaskUntyped_below_rootServer (e : Nat × Nat)
    (h : rootServerReserveBytes ≤ untypedSizeOf e.2)
    (hP : poolUntypedBytes ≤ (lowerLabelPartOf (untypedExtentBelowRootServerOf e)).2) :
    (rootTaskUntyped [e]).regionBase.toNat = e.1 ∧
    (rootTaskUntyped [e]).regionBase.toNat + (rootTaskUntyped [e]).regionSize =
      (poolUntyped [e]).regionBase.toNat ∧
    (poolUntyped [e]).regionBase.toNat + (poolUntyped [e]).regionSize =
      (upperUntyped [e]).regionBase.toNat ∧
    (upperUntyped [e]).regionBase.toNat + (upperUntyped [e]).regionSize =
      rootServerBaseOf e ∧
    rootServerBaseOf e + rootServerReserveBytes = regionMapBaseOf e := by
  obtain ⟨b, s⟩ := e
  have hBase (b s : Nat) : (rpi5InitialUntyped b s).regionBase.toNat = b := rfl
  have hSize (b s : Nat) : (rpi5InitialUntyped b s).regionSize = s := rfl
  have hU : (untypedExtentsOf [(b, s)]).headD (0, 0) = untypedExtentBelowRootServerOf (b, s) := by
    simp only [untypedExtentsOf, List.isEmpty_nil, if_true, List.headD_cons]
  obtain ⟨t1, -, t3, t4⟩ := labelParts_tile (untypedExtentBelowRootServerOf (b, s))
  unfold rootTaskUntyped poolUntyped upperUntyped
  rw [hU]
  simp only [hBase, hSize]
  -- Each fact is stated over the extension's two fields: the kernel compares
  -- `(b, s).1` with `e.1` through `e`'s eta expansion, which would evaluate
  -- the reservation's subtraction.
  have hB1 : (untypedExtentBelowRootServerOf (b, s)).1 = b := rfl
  have hS : (untypedExtentBelowRootServerOf (b, s)).2 = untypedSizeOf s - rootServerReserveBytes :=
    rfl
  have hR : rootServerBaseOf (b, s) = b + untypedSizeOf s - rootServerReserveBytes := rfl
  have hM : regionMapBaseOf (b, s) = b + untypedSizeOf s := rfl
  have hB2 : b + (untypedExtentBelowRootServerOf (b, s)).2 = rootServerBaseOf (b, s) := by
    rw [hS, hR]
    generalize untypedSizeOf s = u at *
    generalize rootServerReserveBytes = r at *
    omega
  have hRM : rootServerBaseOf (b, s) + rootServerReserveBytes = regionMapBaseOf (b, s) := by
    rw [hR, hM]
    generalize untypedSizeOf s = u at *
    generalize rootServerReserveBytes = r at *
    omega
  clear hS hR hM
  generalize lowerLabelPartOf (untypedExtentBelowRootServerOf (b, s)) = lo at *
  generalize upperLabelPartOf (untypedExtentBelowRootServerOf (b, s)) = up at *
  generalize untypedExtentBelowRootServerOf (b, s) = u at *
  generalize poolUntypedBytes = q at *
  refine ⟨by omega, by omega, by omega, by omega, hRM⟩

/-- The root task's IPC buffer is page aligned, canonical, and under a level-0
    entry of its own: not the scenarios' window (level-0 index 1). -/
theorem rootIpcBufferVAddr_placed :
    rootIpcBufferVAddr % 4096 = 0 ∧ rootIpcBufferVAddr < 2 ^ 48 ∧
    rootIpcBufferVAddr >>> 39 = 2 := by
  decide

/-- **The exerciser's boot at platform `P`**, its failure handled: the checked
    platform boot of `config` at `P`'s binding, the machine performing the
    writes the boot owes (`completePhysicalWrites`), a refusal halting every
    PE.  The boot itself builds the root task's IPC buffer (WS-SX SX5.3,
    `Boot.installRootServer`, at `P`'s `rootServerFor`), so the root task's
    first syscall finds it mapped, as seL4's initial thread does. -/
def bootAndInitialiseOrHalt (P : Type) [PlatformBinding P] (config : PlatformConfig) :
    BaseIO Unit := do
  match ← bootAndInitialisePlatform P (some completePhysicalWrites) config with
  | .ok _ => pure ()
  | .error _ => ffiFatalHaltAll

end SeLe4n.Platform.Exerciser
