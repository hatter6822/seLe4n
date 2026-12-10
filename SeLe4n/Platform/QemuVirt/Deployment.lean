-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Platform.QemuVirt.BootEntry
import SeLe4n.Platform.RPi5.Deployment

/-!
# QEMU `virt` — the deployment the `virt` boot installs (WS-BP BP8.1)

The Raspberry Pi 5 deployment's object layout (`RPi5/Deployment.lean`), on this
board's RAM and table pool: two domains as the confined labeling declares them,
each with one initial thread, its CSpace and its own empty address space, and
the root task holding one untyped over all the RAM outside the kernel's extent
but the root server's four pages and the region map at its top.

| Object | Id | Domain |
|---|---|---|
| root task TCB (the lower separation witness) | `2` | boot |
| root task CNode | `3` | boot |
| root task VSpace (ASID 1, pool page 0) | `4` | boot |
| interrupt notification (the root task binds handlers to it) | `5` | boot |
| untyped over `[0x5000_0000, 0x7FE7_C000)`, below the root server's pages and the region map | `6` | boot |
| exerciser partner TCB (`.Inactive` until resumed) | `7` | boot |
| exerciser endpoint | `8` | boot |
| exerciser reply object | `9` | boot |
| exerciser scheduling context (unconfigured, unbound) | `10` | boot |
| root server (WS-SX SX5.1): the root task's IPC-buffer frame at `0x7FE7_C000` and its three page tables, built by the boot; the mapped frame capability at root CNode slot `10`, a derived copy in the TCB's buffer slot | `11`–`14` | boot |
| untrusted initial TCB (the upper witness, pinned to core 1) | `0x10_0000` | untrusted |
| its CNode | `0x10_0001` | untrusted |
| its VSpace (ASID 32768, pool 64, page 1) | `0x10_0002` | untrusted |

The object *builders* are the RPi5 deployment's (`rpi5InitialThread`,
`rpi5InitialCap`, `rpi5InitialCNode`, `rpi5InitialUntyped`), which read no
board constant; only what names this board — the table pool, the untyped's
extent, the SPI count — is this module's.

Because `virt` is one fixed configuration, every gate of the checked boot is
decided outright (`qemuVirtBoundPlatformConfig_*`), and the boot is proved to
accept this deployment and install both witnesses on every board account
(`bootAndInitialiseQemuVirt_qemuVirtPlatformConfigFor`).
-/

namespace SeLe4n.Platform.QemuVirt

open SeLe4n.Model
open SeLe4n.Platform.Boot
open SeLe4n.Platform.FFI
open SeLe4n.Platform.RPi5 (rpi5InitialThread rpi5InitialCap rpi5InitialCNode rpi5InitialUntyped)

/-- The root task's TCB — the lower separation witness. -/
def qemuVirtRootTaskTcbId : SeLe4n.ObjId := ⟨qemuVirtLowerWitnessIndex⟩
/-- The root task's CNode. -/
def qemuVirtRootTaskCNodeId : SeLe4n.ObjId := ⟨3⟩
/-- The root task's VSpace. -/
def qemuVirtRootTaskVSpaceId : SeLe4n.ObjId := ⟨4⟩
/-- The notification the root task binds its interrupt handlers to. -/
def qemuVirtInterruptNotificationId : SeLe4n.ObjId := ⟨5⟩
/-- The root task's untyped over the boot domain's half of the RAM outside the
    kernel's extent (`qemuVirtRootTaskUntyped`). -/
def qemuVirtRootTaskUntypedId : SeLe4n.ObjId := ⟨6⟩
/-- **WS-ZA ZA4.1**: a second boot-domain thread for the allocation exerciser.
    The root task cannot make a thread, an endpoint or a reply object itself
    (untyped retype carves frames, page tables, untypeds and address spaces
    only), so the scenarios that need a partner — a send that finds a receiver
    waiting, a call answered by a reply, a wait woken by a signal — have their
    objects configured here.  The thread shares the root task's CSpace and
    address space and stays `.Inactive` until the exerciser resumes it. -/
def qemuVirtPartnerTcbId : SeLe4n.ObjId := ⟨7⟩
/-- The endpoint the partner scenarios rendezvous on. -/
def qemuVirtExerciserEndpointId : SeLe4n.ObjId := ⟨8⟩
/-- The reply object a call's receiver answers through. -/
def qemuVirtExerciserReplyId : SeLe4n.ObjId := ⟨9⟩
/-- **WS-ZA ZA5.2**: the scheduling context the exerciser configures, binds to
    the partner and unbinds.  Configured here for the reason the partner is:
    the root task cannot make one (the untyped carve makes memory objects
    only). -/
def qemuVirtExerciserSchedContextId : SeLe4n.ObjId := ⟨10⟩
/-- The untrusted domain's initial TCB — the upper separation witness. -/
def qemuVirtUntrustedTcbId : SeLe4n.ObjId := ⟨qemuVirtUpperDomainBase⟩
/-- Its CNode. -/
def qemuVirtUntrustedCNodeId : SeLe4n.ObjId := ⟨qemuVirtUpperDomainBase + 1⟩
/-- Its VSpace. -/
def qemuVirtUntrustedVSpaceId : SeLe4n.ObjId := ⟨qemuVirtUpperDomainBase + 2⟩
/-- **WS-SX SX53.1 (D87)**: the root task's untyped over the untrusted
    domain's half of the RAM (`qemuVirtUpperUntyped`), at an id of that
    domain's range, so a retype from it draws that domain's ids. -/
def qemuVirtUpperUntypedId : SeLe4n.ObjId := ⟨qemuVirtUpperDomainBase + 3⟩

/-- The core the untrusted thread is pinned to — core 1, as on the RPi5, so the
    two domains' threads start on two cores. -/
def qemuVirtUntrustedCore : SeLe4n.Kernel.Concurrency.CoreId := ⟨1, by decide⟩

/-- The untrusted domain's initial thread. -/
def qemuVirtUntrustedThread : TCB :=
  { rpi5InitialThread qemuVirtUntrustedTcbId qemuVirtUntrustedCNodeId qemuVirtUntrustedVSpaceId with
    cpuAffinity := some qemuVirtUntrustedCore }

/-- An empty user address space on `asid` whose top-level table is the
    `page`-th page of this board's table-page pool. -/
def qemuVirtInitialVSpace (asid : SeLe4n.ASID) (page : Nat) : VSpaceRoot :=
  { asid := asid, mappings := SeLe4n.Kernel.RobinHood.RHTable.empty 16
    tableBase := some (qemuVirtBootTablePage page) }

/-- The untyped part of the one extension the boot maps — below the region
    map's reservation at its top (WS-UC UC5) and the root server's reservation
    below that (WS-SX SX5.1): its part of `untypedExtentsOf`. -/
def qemuVirtUntypedExtent : Nat × Nat :=
  (qemuVirtKernelReservedEnd,
    untypedSizeOf (qemuVirtRamTop - qemuVirtKernelReservedEnd) - rootServerReserveBytes)

/-- **WS-SX SX53.1 (D87)**: the root task's boot-domain untyped — the lower
    label's part of the untyped extent (`lowerLabelPartOf`). -/
def qemuVirtRootTaskUntyped : UntypedObject :=
  rpi5InitialUntyped (lowerLabelPartOf qemuVirtUntypedExtent).1
    (lowerLabelPartOf qemuVirtUntypedExtent).2

/-- **WS-SX SX53.1 (D87)**: the root task's untrusted-domain untyped — the
    upper label's part of the untyped extent (`upperLabelPartOf`). -/
def qemuVirtUpperUntyped : UntypedObject :=
  rpi5InitialUntyped (upperLabelPartOf qemuVirtUntypedExtent).1
    (upperLabelPartOf qemuVirtUntypedExtent).2

/-- The two untypeds' regions are exactly the two labels' memory
    (`confinedMemoryPartitions` over `untypedExtentsOf`), the boot domain's then
    the untrusted domain's. -/
theorem qemuVirtUntypeds_regions :
    [[(qemuVirtRootTaskUntyped.regionBase.toNat, qemuVirtRootTaskUntyped.regionSize)],
      [(qemuVirtUpperUntyped.regionBase.toNat, qemuVirtUpperUntyped.regionSize)]] =
      confinedMemoryPartitions (untypedExtentsOf qemuVirtBootRamExtensions) := by
  -- The extent is exactly the untyped part of the extension the boot maps.
  have hExtent : [qemuVirtUntypedExtent] = untypedExtentsOf qemuVirtBootRamExtensions := by
    unfold qemuVirtBootRamExtensions untypedExtentsOf untypedExtentBelowRootServerOf
    rfl
  rw [← hExtent]
  rfl

/-- **WS-UC UC5, WS-SX SX5.1**: the extension holds the region map and the root
    server's reservation, and the three tile it: `[0x5000_0000, 0x7FE7_C000)`
    for the untyped, `[0x7FE7_C000, 0x7FE8_0000)` (four pages) for the root
    server, `[0x7FE8_0000, 0x8000_0000)` (1.5 MiB, 384 pages) for the map. -/
theorem qemuVirtRegionMap_layout :
    qemuVirtBootRamExtensions.all rootServerFits = true ∧
      qemuVirtBootRamExtensions.map regionMapBaseOf = [0x7FE8_0000] ∧
      qemuVirtBootRamExtensions.map (fun e => regionMapReserveBytes e.2) = [0x18_0000] ∧
      qemuVirtBootRamExtensions.map rootServerBaseOf = [0x7FE7_C000] ∧
      qemuVirtRootTaskUntyped.regionBase.toNat + qemuVirtRootTaskUntyped.regionSize =
        qemuVirtUpperUntyped.regionBase.toNat ∧
      qemuVirtUpperUntyped.regionBase.toNat + qemuVirtUpperUntyped.regionSize =
        0x7FE7_C000 ∧
      (qemuVirtRootServerAt qemuVirtRootServerFrameSlot).map (·.base.toNat) =
        some 0x7FE7_C000 := by
  decide

/-- The root CNode's 59-bit guard: its top bit set, so the root task's
    capability address for slot `n` is `2^63 + n`.  WS-ZA ZA4.8: every
    capability address the allocation exerciser resolves is then a word that
    does not fit a scalar `Nat`, and its guard and slot are read from that word
    on every lookup the gate measures. -/
def qemuVirtRootTaskCNodeGuard : UInt64 := 2 ^ 58

/-- The root CNode's guard width: 59 bits above its 5-bit radix, so one level
    resolves a whole 64-bit CPtr.  Carried by the capabilities naming the root
    CNode (the root task's CSpace root and the CNode's own slot 2), as seL4
    keeps a CNode's guard in `cap_cnode_cap`. -/
def qemuVirtRootTaskCNodeGuardSize : UInt8 := 59

/-- **WS-ZA ZA6.4**: the root CNode's geometry: 32 slots, reached through the
    59-bit guard `qemuVirtRootTaskCNodeGuard` its capabilities carry, so one
    level resolves a whole 64-bit CPtr —
    the first sixteen the boot objects' and the exerciser's, the next four each
    core's scheduling control (`qemuVirtSchedControlSlotBase`). -/
def qemuVirtRootCNodeOf (slots : List (SeLe4n.Slot × Capability)) : CNode :=
  CNode.ofList 5 slots

/-- **WS-ZA ZA6.4**: the first of the root task's scheduling-control slots, core
    `c`'s at `16 + c`. -/
def qemuVirtSchedControlSlotBase : Nat := 16

/-- **WS-ZA ZA6.32**: the root task's interrupt-control slot, above the
    scheduling controls — seL4's boot info `seL4_CapIRQControl`. -/
def qemuVirtIrqControlSlot : Nat := 20

/-- **WS-SX SX6.7**: the root task's service-registry slot, above the
    interrupt control (`Capability.serviceRegistry`). -/
def qemuVirtServiceRegistrySlot : Nat := 21

/-- **WS-SX SX53.1 (D87)**: the root task's slot of its untrusted-domain
    untyped, above the service registry.  The root task holds both domains'
    untypeds, as seL4's initial thread holds every untyped, and hands them out
    at user level. -/
def qemuVirtUpperUntypedSlot : Nat := 22

/-- **WS-SX SX53.2 (D84)**: the root task's ASID-control slot, above the
    untrusted domain's untyped — seL4's boot info `seL4_CapASIDControl`. -/
def qemuVirtAsidControlSlot : Nat := 23

/-- **WS-SX SX53.2 (D84)**: the root task's slot of its own ASID's pool, pool
    `0` — seL4's boot info `seL4_CapInitThreadASIDPool`. -/
def qemuVirtAsidPoolSlot : Nat := 24

/-- **WS-SX SX53.2 part 9**: the object id of pool `0`, the root task's own
    ASID's pool, at the top of the trusted label's id range
    (`confinedBootAsidPoolId`); the capability in `qemuVirtAsidPoolSlot` names
    it, as seL4's `seL4_CapInitThreadASIDPool` names the initial pool. -/
def qemuVirtBootAsidPoolId : SeLe4n.ObjId := confinedBootAsidPoolId qemuVirtLowerWitnessIndex 0

/-- The root task's boot capabilities, by slot: its own TCB, CNode and VSpace,
    the interrupt notification, the untyped, and the allocation exerciser's
    partner thread, endpoint and reply object, and in slot 0 the exerciser's
    scheduling context (slot 9 is left free for the reply capability the
    exerciser mints from slot 8, and slots 10 to 15 for the objects it copies
    and carves), (WS-ZA ZA6.4) each core's scheduling control from
    `qemuVirtSchedControlSlotBase`, (WS-ZA ZA6.32) the interrupt control
    at `qemuVirtIrqControlSlot`, and (WS-SX SX6.7) the service registry at
    `qemuVirtServiceRegistrySlot`, and (WS-SX SX53.1) the untrusted domain's
    untyped at `qemuVirtUpperUntypedSlot`, and (WS-SX SX53.2) the ASID control
    and pool `0` at `qemuVirtAsidControlSlot` and `qemuVirtAsidPoolSlot`. -/
def qemuVirtRootTaskCNodeSlots : List (SeLe4n.Slot × Capability) :=
  [ (SeLe4n.Slot.ofNat 1, rpi5InitialCap qemuVirtRootTaskTcbId [.read, .write, .grant, .grantReply])
  , (SeLe4n.Slot.ofNat 2, rpi5InitialCap qemuVirtRootTaskCNodeId [.read, .write, .grant, .grantReply]
      qemuVirtRootTaskCNodeGuard qemuVirtRootTaskCNodeGuardSize)
  , (SeLe4n.Slot.ofNat 3, rpi5InitialCap qemuVirtRootTaskVSpaceId [.read, .write])
  , (SeLe4n.Slot.ofNat 4, rpi5InitialCap qemuVirtInterruptNotificationId [.read, .write])
  , (SeLe4n.Slot.ofNat 5, rpi5InitialCap qemuVirtRootTaskUntypedId [.read, .write, .retype])
  , (SeLe4n.Slot.ofNat 6, rpi5InitialCap qemuVirtPartnerTcbId [.read, .write, .grant, .grantReply])
  , (SeLe4n.Slot.ofNat 7, rpi5InitialCap qemuVirtExerciserEndpointId [.read, .write, .grant, .grantReply])
  , (SeLe4n.Slot.ofNat 8, rpi5InitialCap qemuVirtExerciserReplyId [.read, .write, .grant])
  , (SeLe4n.Slot.ofNat 0, rpi5InitialCap qemuVirtExerciserSchedContextId [.read, .write])
  , (SeLe4n.Slot.ofNat qemuVirtIrqControlSlot, Capability.irqControl)
  , (SeLe4n.Slot.ofNat qemuVirtServiceRegistrySlot, Capability.serviceRegistry)
  , (SeLe4n.Slot.ofNat qemuVirtUpperUntypedSlot,
      rpi5InitialCap qemuVirtUpperUntypedId [.read, .write, .retype])
  , (SeLe4n.Slot.ofNat qemuVirtAsidControlSlot, Capability.asidControl)
  , (SeLe4n.Slot.ofNat qemuVirtAsidPoolSlot, Capability.asidPoolOf qemuVirtBootAsidPoolId) ] ++
  SeLe4n.Platform.RPi5.schedControlBootSlots qemuVirtSchedControlSlotBase

/-- The root task's CNode: its boot capabilities (`qemuVirtRootTaskCNodeSlots`)
    in the root CNode's geometry (`qemuVirtRootCNodeOf`). -/
def qemuVirtRootTaskCNode : CNode :=
  qemuVirtRootCNodeOf qemuVirtRootTaskCNodeSlots

/-- The untrusted thread's CNode: its own objects and nothing of the boot
    domain's. -/
def qemuVirtUntrustedCNode : CNode :=
  rpi5InitialCNode
    [ (SeLe4n.Slot.ofNat 1, rpi5InitialCap qemuVirtUntrustedTcbId [.read, .write, .grant, .grantReply])
    , (SeLe4n.Slot.ofNat 2, rpi5InitialCap qemuVirtUntrustedCNodeId [.read, .write, .grant, .grantReply]
      (guardSize := 60))
    , (SeLe4n.Slot.ofNat 3, rpi5InitialCap qemuVirtUntrustedVSpaceId [.read, .write]) ]

private def tcbEntry (id : SeLe4n.ObjId) (tcb : TCB) : ObjectEntry :=
  { id := id, obj := .tcb tcb
    hSlots := fun _ h => nomatch h
    hMappings := fun _ h => nomatch h }

private def cnodeEntry (id : SeLe4n.ObjId) (cn : CNode) : ObjectEntry :=
  { id := id, obj := .cnode cn
    hSlots := fun _ h => by cases h; exact CNode.slotsUnique_holds _
    hMappings := fun _ h => nomatch h }

private def vspaceEntry (id : SeLe4n.ObjId) (asid : SeLe4n.ASID) (page : Nat) : ObjectEntry :=
  { id := id, obj := .vspaceRoot (qemuVirtInitialVSpace asid page)
    hSlots := fun _ h => nomatch h
    hMappings := fun _ h => by
      cases h; exact SeLe4n.Kernel.RobinHood.RHTable.empty_invExt 16 (by omega) }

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

/-- The deployment's objects beside its boot ASID pools. -/
def qemuVirtConfiguredObjects : List ObjectEntry :=
  [ tcbEntry qemuVirtRootTaskTcbId
      (rpi5InitialThread qemuVirtRootTaskTcbId qemuVirtRootTaskCNodeId qemuVirtRootTaskVSpaceId
        qemuVirtRootTaskCNodeGuard qemuVirtRootTaskCNodeGuardSize)
  , cnodeEntry qemuVirtRootTaskCNodeId qemuVirtRootTaskCNode
  , vspaceEntry qemuVirtRootTaskVSpaceId (SeLe4n.ASID.ofNat 1) 0
  , notificationEntry qemuVirtInterruptNotificationId
  , untypedEntry qemuVirtRootTaskUntypedId qemuVirtRootTaskUntyped
  , tcbEntry qemuVirtPartnerTcbId
      (rpi5InitialThread qemuVirtPartnerTcbId qemuVirtRootTaskCNodeId qemuVirtRootTaskVSpaceId
        qemuVirtRootTaskCNodeGuard qemuVirtRootTaskCNodeGuardSize)
  , endpointEntry qemuVirtExerciserEndpointId
  , replyEntry qemuVirtExerciserReplyId
  , schedContextEntry qemuVirtExerciserSchedContextId
  , tcbEntry qemuVirtUntrustedTcbId qemuVirtUntrustedThread
  , cnodeEntry qemuVirtUntrustedCNodeId qemuVirtUntrustedCNode
  , vspaceEntry qemuVirtUntrustedVSpaceId SeLe4n.Platform.confinedUpperBootAsid 1
  , untypedEntry qemuVirtUpperUntypedId qemuVirtUpperUntyped ]

/-- **WS-SX SX53.2 (D84), part 8: the deployment's boot ASID pool objects**,
    `(slot, id)`: each label's first pool, which binds that label's boot
    address space's ASID, as seL4's boot makes the initial thread's pool; each
    at the top of its label's id range (`confinedBootAsidPoolId`). -/
def qemuVirtBootAsidPools : List (Nat × SeLe4n.ObjId) :=
  [(0, qemuVirtBootAsidPoolId),
   (confinedUpperAsidPool, confinedBootAsidPoolId qemuVirtUpperDomainBase 0)]

/-- The deployment's initial objects: its objects and its boot ASID pools,
    each binding the address spaces of its slot (`withBootAsidPools`). -/
def qemuVirtInitialObjects : List ObjectEntry :=
  withBootAsidPools qemuVirtConfiguredObjects qemuVirtBootAsidPools

/-- The deployment's configuration on a board account — the caller's half.
    `bindPlatformConfig` supplies the binding's machine configuration and boot
    root. -/
def qemuVirtPlatformConfigFor (board : SeLe4n.MachineConfig) : PlatformConfig :=
  { initialObjects := qemuVirtInitialObjects
    machineConfig := board }

/-- The configuration the `virt` boot checks, whatever the account. -/
def qemuVirtBoundPlatformConfig : PlatformConfig :=
  { initialObjects := qemuVirtInitialObjects
    machineConfig := qemuVirtMachineConfig
    bootVSpaceRoot := PlatformBinding.bootVSpaceRoot (platform := QemuVirtPlatform)
    initialThreads := PlatformBinding.initialThreads (platform := QemuVirtPlatform)
    initialInterfaces := PlatformBinding.serviceInterfaces (platform := QemuVirtPlatform)
    objIdRanges := PlatformBinding.objIdRanges (platform := QemuVirtPlatform)
    memoryPartitions := PlatformBinding.memoryPartitionsFor (platform := QemuVirtPlatform)
      qemuVirtMachineConfig
    rootServer := qemuVirtRootServerAt qemuVirtRootServerFrameSlot }

/-- Binding any account yields the one bound configuration. -/
theorem bindPlatformConfig_qemuVirtPlatformConfigFor (board : SeLe4n.MachineConfig) :
    bindPlatformConfig QemuVirtPlatform (qemuVirtPlatformConfigFor board) =
      qemuVirtBoundPlatformConfig := rfl

-- ============================================================================
-- Every gate of the checked boot, decided
-- ============================================================================

set_option maxRecDepth 8192 in
theorem qemuVirtBoundPlatformConfig_wellFormed :
    qemuVirtBoundPlatformConfig.wellFormed = true := by
  -- WS-SX SX53.2 part 8: the boot pools' arrays are read through their
  -- construction, not evaluated.
  have hB : bootPoolsBound qemuVirtBoundPlatformConfig.initialObjects = true :=
    bootPoolsBound_withBootAsidPools _ _ (by decide)
  unfold PlatformConfig.wellFormed bootAsidsPooled
  rw [objectIdsUnique_eq_transparent, hB,
    idleSlotsReserved_withBootAsidPools (config := qemuVirtBoundPlatformConfig) rfl]
  -- WS-SX SX53.3 part 3.4: each configured root's fresh top entries are read
  -- through their lemma, not evaluated.
  simp only [qemuVirtConfiguredObjects, List.all_cons, vspaceEntry, qemuVirtInitialVSpace,
    bootObjectReferencesReservedIdleSlot_vspaceRoot_of_freshTop]
  decide

-- WS-ZA ZA6.4: the root CNode's 32 cells (each core's scheduling control above
-- the first sixteen) lengthen the object check's walk past the default budget.
set_option maxRecDepth 8192 in
theorem qemuVirtBoundPlatformConfig_bootSafe :
    qemuVirtBoundPlatformConfig.initialObjects.all
      (fun entry => bootSafeObjectCheck entry.obj) = true := by
  -- WS-SX SX53.3 part 3.4: each configured root's fresh top entries are read
  -- through `bootSafeObjectCheck_vspaceRoot_of_freshTop`, not evaluated.
  simp only [qemuVirtBoundPlatformConfig, qemuVirtInitialObjects, withBootAsidPools,
    qemuVirtConfiguredObjects, List.cons_append, List.all_cons, vspaceEntry, qemuVirtInitialVSpace,
    bootSafeObjectCheck_vspaceRoot_of_freshTop]
  decide

theorem qemuVirtBoundPlatformConfig_asidsDistinct :
    bootVSpaceAsidsDistinct qemuVirtBoundPlatformConfig = true := by
  decide

theorem qemuVirtBoundPlatformConfig_rootDistinct :
    bootVSpaceRootObjIdDistinct qemuVirtBoundPlatformConfig = true := by
  decide

theorem qemuVirtBoundPlatformConfig_rootNonSentinel :
    bootVSpaceRootObjIdNonSentinel qemuVirtBoundPlatformConfig = true := by
  decide

theorem qemuVirtBoundPlatformConfig_rootSafe :
    bootVSpaceRootSafe qemuVirtBoundPlatformConfig = true := by
  unfold bootVSpaceRootSafe
  decide

theorem qemuVirtBoundPlatformConfig_affinities :
    bootAffinitiesDeclared (PlatformBinding.declaredCores (platform := QemuVirtPlatform))
      qemuVirtBoundPlatformConfig = true := by
  decide

theorem qemuVirtBoundPlatformConfig_physicalAddressWidth :
    qemuVirtBoundPlatformConfig.machineConfig.physicalAddressWidth ≤ 52 := by
  decide

/-- The checked boot takes its success arm on this deployment — none of its
    refusals is reachable. -/
theorem qemuVirtBoundPlatformConfig_checked :
    bootFromPlatformChecked qemuVirtBoundPlatformConfig =
      .ok (bootEnableInterruptsOp
        (installBootVSpaceRoot (bootFromPlatform qemuVirtBoundPlatformConfig)
          qemuVirtBootVSpaceRootEntry.id qemuVirtBootVSpaceRootEntry.root
          qemuVirtBootVSpaceRootEntry.hMappings)) :=
  bootFromPlatformChecked_admits_bootVSpace _ qemuVirtBoundPlatformConfig_wellFormed
    qemuVirtBoundPlatformConfig_bootSafe qemuVirtBoundPlatformConfig_asidsDistinct
    qemuVirtMachineConfig_wellFormed
    qemuVirtBoundPlatformConfig_physicalAddressWidth
    qemuVirtBoundPlatformConfig_rootDistinct qemuVirtBoundPlatformConfig_rootNonSentinel
    qemuVirtBoundPlatformConfig_rootSafe qemuVirtBootVSpaceRootEntry rfl

-- ============================================================================
-- The deployment boots, with both witnesses installed and started
-- ============================================================================

/-- The idle stage: the checked boot with each core's idle thread stored.

    WS-UC UC3: this stage and the two after it are `noncomputable`: they are
    the states the proofs name, and the kernel computes its boot state from the
    device tree it is handed (`kernelMain`).  Lean builds a computable constant
    when its module initializes and keeps it for the kernel's life, so each
    would hold boot-sized object and ASID tables nothing reads. -/
noncomputable def qemuVirtDeploymentIdleState : IntermediateState :=
  (PlatformBinding.declaredCores (platform := QemuVirtPlatform)).foldl storeIdleThread
    (bootEnableInterruptsOp
      (installBootVSpaceRoot (bootFromPlatform qemuVirtBoundPlatformConfig)
        qemuVirtBootVSpaceRootEntry.id qemuVirtBootVSpaceRootEntry.root
        qemuVirtBootVSpaceRootEntry.hMappings))

/-- The started stage: the idle stage with both initial threads started. -/
noncomputable def qemuVirtDeploymentStartedState : IntermediateState :=
  (PlatformBinding.initialThreads (platform := QemuVirtPlatform)).foldl startInitialThread
    qemuVirtDeploymentIdleState

/-- The state the `virt` boot installs: the started stage with its capabilities
    linked into the derivation tree. -/
noncomputable def qemuVirtDeploymentBootState : IntermediateState :=
  linkBootCapabilities qemuVirtBoundPlatformConfig
    (installRootServer qemuVirtBoundPlatformConfig
      (installIrqNodes (irqNodeLineCount qemuVirtBoundPlatformConfig) qemuVirtDeploymentStartedState))

theorem qemuVirtBoundPlatformConfig_idleBoot :
    bootFromPlatformCheckedWithIdleThreadsFor
        (PlatformBinding.declaredCores (platform := QemuVirtPlatform))
        qemuVirtBoundPlatformConfig =
      .ok qemuVirtDeploymentIdleState :=
  bootFromPlatformCheckedWithIdleThreadsFor_map_ok _ _ _ qemuVirtBoundPlatformConfig_checked
    qemuVirtBoundPlatformConfig_affinities PlatformBinding.declaredCores_nodup

private theorem qemuVirtBoundPlatformConfig_idleBoot_allCores :
    bootFromPlatformCheckedWithIdleThreads qemuVirtBoundPlatformConfig =
      .ok qemuVirtDeploymentIdleState := by
  rw [← bootFromPlatformCheckedWithIdleThreadsFor_allCores, ← qemuVirt_cores_eq_allCores]
  exact qemuVirtBoundPlatformConfig_idleBoot

private theorem qemuVirtDeployment_tcb_idle (id : SeLe4n.ObjId) (tcb : TCB)
    (hMem : tcbEntry id tcb ∈ qemuVirtInitialObjects) :
    qemuVirtDeploymentIdleState.state.getTcb? ⟨id.val⟩ = some tcb := by
  have h := bootFromPlatformCheckedWithIdleThreadsFor_ok_objects_of_mem _ _ _
    qemuVirtBoundPlatformConfig_idleBoot _ hMem
  exact (SystemState.getTcb?_eq_some_iff _ _ _).mpr h

/-- The binding's initial threads are the root task and the untrusted thread. -/
theorem qemuVirt_initialThreads :
    PlatformBinding.initialThreads (platform := QemuVirtPlatform) =
      [⟨qemuVirtRootTaskTcbId.val⟩, ⟨qemuVirtUntrustedTcbId.val⟩] := rfl

private theorem qemuVirt_initialThreads_not_idle :
    (∀ c, (⟨qemuVirtRootTaskTcbId.val⟩ : SeLe4n.ThreadId) ≠ Kernel.idleThreadId c) ∧
    (∀ c, (⟨qemuVirtUntrustedTcbId.val⟩ : SeLe4n.ThreadId) ≠ Kernel.idleThreadId c) := by
  decide

private theorem qemuVirtDeployment_initialThreads_startable :
    ∀ tid ∈ PlatformBinding.initialThreads (platform := QemuVirtPlatform),
      Kernel.initialThreadStartable qemuVirtDeploymentIdleState.state tid = true := by
  rw [qemuVirt_initialThreads]
  intro tid hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with h | h
  · rw [h]
    have hT := qemuVirtDeployment_tcb_idle qemuVirtRootTaskTcbId
      (rpi5InitialThread qemuVirtRootTaskTcbId qemuVirtRootTaskCNodeId qemuVirtRootTaskVSpaceId
        qemuVirtRootTaskCNodeGuard qemuVirtRootTaskCNodeGuardSize)
      (List.mem_append_left _ (by simp [qemuVirtConfiguredObjects]))
    exact bootFromPlatformCheckedWithIdleThreads_initialThreadStartable _ _
      qemuVirtBoundPlatformConfig_idleBoot_allCores _ _ hT
      qemuVirt_initialThreads_not_idle.1 (by decide) rfl
  · rw [h]
    have hT := qemuVirtDeployment_tcb_idle qemuVirtUntrustedTcbId qemuVirtUntrustedThread
      (List.mem_append_left _ (by simp [qemuVirtConfiguredObjects]))
    exact bootFromPlatformCheckedWithIdleThreads_initialThreadStartable _ _
      qemuVirtBoundPlatformConfig_idleBoot_allCores _ _ hT
      qemuVirt_initialThreads_not_idle.2 (by decide) rfl

private theorem qemuVirtDeployment_startInitialThreads :
    startInitialThreads (PlatformBinding.initialThreads (platform := QemuVirtPlatform))
        qemuVirtDeploymentIdleState = .ok qemuVirtDeploymentStartedState :=
  startInitialThreads_eq_foldl _ _ (by rw [qemuVirt_initialThreads]; decide)
    qemuVirtDeployment_initialThreads_startable

/-- The started boot on the binding's cores succeeds, and this is what it
    returns. -/
theorem qemuVirtBoundPlatformConfig_boot :
    bootFromPlatformCheckedStartedFor
        (PlatformBinding.declaredCores (platform := QemuVirtPlatform))
        qemuVirtBoundPlatformConfig =
      .ok qemuVirtDeploymentBootState := by
  rw [bootFromPlatformCheckedStartedFor_of_idle _ _ _ qemuVirtBoundPlatformConfig_idleBoot]
  exact congrArg (Except.map fun started => linkBootCapabilities qemuVirtBoundPlatformConfig
      (installRootServer qemuVirtBoundPlatformConfig
        (installIrqNodes (irqNodeLineCount qemuVirtBoundPlatformConfig) started)))
    qemuVirtDeployment_startInitialThreads

/-- The started state leaves every interrupt node's id free. -/
theorem qemuVirtDeploymentStartedState_irqNodesFresh :
    irqNodesFresh (irqNodeLineCount qemuVirtBoundPlatformConfig)
      qemuVirtDeploymentStartedState.state = true :=
  bootFromPlatformCheckedStartedFor_irqNodesFresh _ _ _ _ qemuVirtBoundPlatformConfig_idleBoot
    qemuVirtDeployment_startInitialThreads

/-- Both witnesses are installed on the state the boot installs, so its last
    refusal is unreachable. -/
theorem qemuVirtDeploymentBootState_witnessesInstalled :
    declaredWitnessesInstalled qemuVirtDeploymentBootState.state
      (PlatformBinding.labeling (platform := QemuVirtPlatform)) = true := by
  rw [qemuVirtDeploymentBootState, linkBootCapabilities_declaredWitnessesInstalled,
    installRootServer_declaredWitnessesInstalled,
    installIrqNodes_declaredWitnessesInstalled qemuVirtDeploymentStartedState_irqNodesFresh]
  refine startInitialThreads_preserves_declaredWitnessesInstalled _ _ _
    qemuVirtDeployment_startInitialThreads _ ?_
  unfold declaredWitnessesInstalled
  rw [qemuVirt_deploymentLabeling_separatedThreads]
  simp only [Bool.and_eq_true]
  have h1 := qemuVirtDeployment_tcb_idle qemuVirtRootTaskTcbId
    (rpi5InitialThread qemuVirtRootTaskTcbId qemuVirtRootTaskCNodeId qemuVirtRootTaskVSpaceId
        qemuVirtRootTaskCNodeGuard qemuVirtRootTaskCNodeGuardSize)
    (List.mem_append_left _ (by simp [qemuVirtConfiguredObjects]))
  have h2 := qemuVirtDeployment_tcb_idle qemuVirtUntrustedTcbId qemuVirtUntrustedThread
    (List.mem_append_left _ (by simp [qemuVirtConfiguredObjects]))
  exact ⟨Option.isSome_iff_exists.mpr ⟨_, h1⟩, Option.isSome_iff_exists.mpr ⟨_, h2⟩⟩

/-- Every configured object is notification-inert: the deployment queues no
    thread on its notification and binds none to it. -/
private theorem qemuVirtInitialObjects_notificationInert :
    ∀ e ∈ qemuVirtInitialObjects, notificationInertObject e.obj = true := by
  intro e he
  unfold qemuVirtInitialObjects withBootAsidPools at he
  rcases List.mem_append.mp he with he | he
  · simp only [qemuVirtConfiguredObjects, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
    rfl

/-- The state the `virt` boot installs is notification-label coherent under
    every labeling, so the boot's coherence refusal is unreachable for it. -/
theorem qemuVirtDeploymentBootState_notificationLabelsCoherent (ctx : SeLe4n.Kernel.LabelingContext) :
    SeLe4n.Kernel.notificationLabelsCoherent qemuVirtDeploymentBootState.state ctx = true :=
  notificationLabelsCoherent_of_inertObjects
    qemuVirtDeploymentBootState.hAllTables.objects.1
    (bootPipeline_notificationInertObjects _ _ _ _ _ _ _
      qemuVirtInitialObjects_notificationInert) ctx

/-- On the installed state both initial threads are started. -/
theorem qemuVirtDeploymentBootState_initialThreadsStarted :
    Kernel.threadStarted qemuVirtDeploymentBootState.state ⟨qemuVirtRootTaskTcbId.val⟩ ∧
    Kernel.threadStarted qemuVirtDeploymentBootState.state ⟨qemuVirtUntrustedTcbId.val⟩ := by
  have h := bootFromPlatformCheckedStartedFor_started _ _ _ qemuVirtBoundPlatformConfig_boot
  have hT : qemuVirtBoundPlatformConfig.initialThreads =
      [⟨qemuVirtRootTaskTcbId.val⟩, ⟨qemuVirtUntrustedTcbId.val⟩] := qemuVirt_initialThreads
  rw [hT] at h
  exact ⟨h _ (List.mem_cons_self ..), h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

/-- The `virt` boot, given this deployment on **any** board account, commits the
    deployment's state and the binding's labeling and returns `.ok`. -/
theorem bootAndInitialiseQemuVirt_qemuVirtPlatformConfigFor (board : SeLe4n.MachineConfig) :
    bootAndInitialiseQemuVirt (qemuVirtPlatformConfigFor board) =
      (do
        completePhysicalWrites qemuVirtDeploymentBootState.state.drainedPhysicalWrites
        initialiseKernelState (drainBootPhysicalWrites qemuVirtDeploymentBootState).state
        initialiseKernelLabelingContext (PlatformBinding.labeling (platform := QemuVirtPlatform))
        pure (Except.ok (drainBootPhysicalWrites qemuVirtDeploymentBootState).state)) := by
  rw [bootAndInitialiseQemuVirt_eq, bootAndInitialisePlatform_eq_checked_boot]
  show (match bootFromPlatformCheckedStartedFor _
      (bindPlatformConfig QemuVirtPlatform (qemuVirtPlatformConfigFor board)) with
    | .error e => _ | .ok ist => _) = _
  rw [bindPlatformConfig_qemuVirtPlatformConfigFor, qemuVirtBoundPlatformConfig_boot]
  simp only [qemuVirtDeploymentBootState_witnessesInstalled,
    qemuVirtDeploymentBootState_notificationLabelsCoherent, ↓reduceIte]

/-- ...so the halting boot never halts on it. -/
theorem bootAndInitialiseQemuVirtOrHalt_qemuVirtPlatformConfigFor (board : SeLe4n.MachineConfig) :
    bootAndInitialiseQemuVirtOrHalt (qemuVirtPlatformConfigFor board) =
      (do
        completePhysicalWrites qemuVirtDeploymentBootState.state.drainedPhysicalWrites
        initialiseKernelState (drainBootPhysicalWrites qemuVirtDeploymentBootState).state
        initialiseKernelLabelingContext (PlatformBinding.labeling (platform := QemuVirtPlatform))) := by
  exact bootAndInitialiseQemuVirtOrHalt_of_ok (bootAndInitialiseQemuVirt_qemuVirtPlatformConfigFor board)

/-- The installed state — the boot's, its physical-write ledger drained
    (WS-SX SX5.3, D15) — satisfies the proof-layer invariant bundle, and its
    freeze the frozen one. -/
theorem qemuVirtDeploymentBootState_invariantBridge :
    SeLe4n.Kernel.Architecture.proofLayerInvariantBundle
      (drainBootPhysicalWrites qemuVirtDeploymentBootState).state ∧
    SeLe4n.Model.apiInvariantBundle_frozen
      (SeLe4n.Model.freeze (drainBootPhysicalWrites qemuVirtDeploymentBootState)) :=
  bootToRuntime_invariantBridge_installed _ PlatformBinding.declaredCores_nodup _ _
    qemuVirtBoundPlatformConfig_boot

/-- The device-tree bridge, given this deployment's half, yields
    `qemuVirtPlatformConfigFor` of the board's own account. -/
theorem qemuVirtPlatformConfigFromDtb_deployment_ok (blob : ByteArray) (config : PlatformConfig)
    (h : qemuVirtPlatformConfigFromDtb blob qemuVirtInitialObjects none =
      .ok config) :
    config = qemuVirtPlatformConfigFor config.machineConfig := by
  obtain ⟨dt, -, rfl⟩ := qemuVirtPlatformConfigFromDtb_ok_eq_fromDeviceTree _ _ _ _ h
  rfl

/-- The root task's untyped is an object of the installed state — so the RAM
    the boot maps is the RAM the root task owns. -/
theorem qemuVirtDeploymentBootState_untypedInstalled :
    qemuVirtDeploymentBootState.state.objects[qemuVirtRootTaskUntypedId]? =
      some (.untyped qemuVirtRootTaskUntyped) :=
  ((linkBootCapabilities_agree _ _).obj_iff (fun _ e => by cases e)).mpr <|
  (fun h => installRootServer_objects_of_some h (fun _ e => by cases e) (fun _ e => by cases e)
    (fun _ e => by cases e)) <|
  installIrqNodes_objects_of_some qemuVirtDeploymentStartedState_irqNodesFresh <|
  startInitialThreads_objects_of_nonTcb _ _ _
    qemuVirtDeployment_startInitialThreads _ _ (fun _ h => by cases h)
    (bootFromPlatformCheckedWithIdleThreadsFor_ok_objects_of_mem _ _ _
      qemuVirtBoundPlatformConfig_idleBoot (untypedEntry qemuVirtRootTaskUntypedId
        qemuVirtRootTaskUntyped)
        (List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <|
          List.mem_cons_of_mem _ <| List.mem_cons_self ..))

end SeLe4n.Platform.QemuVirt
