-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.KernelRecords.Frame
import SeLe4n.Platform.Boot.InitialThreads

/-!
# The records the started boot installs

WS-ZA ZA6.37.  The first kernel entry starts from the state the started boot
installs, so each record the entries carry must hold of it.  The machine's
physical-address width is the configuration's (`applyMachineConfig` is the only
writer of the machine's configured fields, and the idle stores, the starts, the
interrupt-node install and the capability linking keep the machine), and the
checked boot refuses a configuration wider than 52 bits.
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model
open SeLe4n.Kernel

/-- The checked boot installs the configuration's physical-address width. -/
theorem bootFromPlatformChecked_ok_physicalAddressWidth (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) :
    ist.state.machine.physicalAddressWidth = config.machineConfig.physicalAddressWidth := by
  obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  rcases hShape with ⟨_, hEq⟩ | ⟨entry, _, hEq⟩
  · subst hEq
    rw [bootEnableInterruptsOp_physicalAddressWidth_eq]
    exact bootFromPlatform_machine_physicalAddressWidth config
  · subst hEq
    rw [bootEnableInterruptsOp_physicalAddressWidth_eq]
    show (bootFromPlatform config).state.machine.physicalAddressWidth = _
    exact bootFromPlatform_machine_physicalAddressWidth config

/-- **The started boot installs a physical-address width within the VSpace
bundle's bound.** -/
theorem bootFromPlatformCheckedStartedFor_physicalAddressWidthWithinBound
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.physicalAddressWidthWithinBound := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  unfold SystemState.physicalAddressWidthWithinBound
  rw [linkBootCapabilities_machine, installRootServer_machine, installIrqNodes_machine,
    startInitialThreads_machine _ _ _ hStart]
  unfold bootFromPlatformCheckedWithIdleThreadsFor at hBase
  cases hB : bootFromPlatformChecked config with
  | error e => rw [hB] at hBase; cases hBase
  | ok ist0 =>
    rw [hB] at hBase
    simp only [Except.bind] at hBase
    split at hBase
    · split at hBase
      · cases hBase
        rw [foldl_storeIdleThread_machine, bootFromPlatformChecked_ok_physicalAddressWidth config ist0 hB]
        exact bootFromPlatformChecked_ok_implies_physicalAddressWidth_bound config ist0 hB
      · cases hBase
    · cases hBase

/-- A boot-shaped thread waits on no reply and heads no reply-waiter queue. -/
theorem bootTcbShape_replyView_idle {tcb : TCB} (h : bootTcbShape tcb) :
    tcb.replyView = ReplyView.idle := by
  obtain ⟨-, hIpc, -, -, -, -, -, -, -, -, -, hP, hN, hH, hC, -⟩ := h
  have hP' : tcb.replyWaiterPrevCode = 0 := by
    rw [← TCB.optCode_replyWaiterPrev, hP]; rfl
  have hN' : tcb.replyWaiterNextCode = 0 := by
    rw [← TCB.optCode_replyWaiterNext, hN]; rfl
  have hH' : tcb.replyWaitersHeadCode = 0 := by
    rw [← TCB.optCode_replyWaitersHead, hH]; rfl
  unfold TCB.replyView ReplyView.idle
  rw [hP', hN', hH', hC]
  simp only [TCB.blockingServer?_eq, hIpc]

/-- **A state of linked boot shape keeps the reply-waiter queues consistent**:
every thread is boot shaped, so every view is idle and every queue empty. -/
theorem replyWaitersConsistent_of_bootLinkedShape (ist : IntermediateState)
    (h : bootLinkedShape ist) : ist.state.replyWaitersConsistent :=
  SystemState.replyWaitersConsistent_of_idle fun _ _ hv => by
    obtain ⟨t, hO, rfl⟩ := SystemState.tcb_of_replyViews hv
    exact bootTcbShape_replyView_idle ((h.1 _ _ hO).2.2.2.1 t rfl)

/-- WS-SX SX53.2 part 4: **the started boot binds only configured address
spaces**: every ASID its table binds is the ASID of a configured address space
whose id the binding names
(`bootFromPlatformCheckedWithIdleThreadsFor_asidTable_configured`); the stages
after the idle stores leave the table as it is. -/
theorem bootFromPlatformCheckedStartedFor_asidTable_configured
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist)
    (a : SeLe4n.ASID) (oid : SeLe4n.ObjId) (hL : ist.state.asidTable[a]? = some oid) :
    ∃ e ∈ config.initialObjects, e.id = oid ∧
      ∃ r : VSpaceRoot, e.obj = .vspaceRoot r ∧ r.asid = a := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hS : started.state.asidTable = base.state.asidTable :=
    startInitialThreads_induct (fun i => i.state.asidTable = base.state.asidTable)
      (fun i tid _ hP => by
        show (startInitialThreadOnCore i.state tid).asidTable = _
        rw [startInitialThreadOnCore_asidTable]; exact hP) _ _ _ hStart rfl
  have hT : (linkBootCapabilities config (installRootServer config
      (installIrqNodes (irqNodeLineCount config) started))).state.asidTable =
        base.state.asidTable := by
    rw [linkBootCapabilities_fields]
    simp only [installRootServer_asidTable, installIrqNodes_asidTable, hS]
  rw [hT] at hL
  exact bootFromPlatformCheckedWithIdleThreadsFor_asidTable_configured cores config base hBase
    a oid hL

/-- WS-SX SX53.2 part 4: **the started boot's ASID pools are well formed**
(`Architecture.asidPoolsWellFormed`).  Every ASID it binds is a configured
address space's (`bootFromPlatformCheckedStartedFor_asidTable_configured`),
which the boot's pool check puts in the pool of a slot the boot takes and never
at ASID `0` (`bootFromPlatformCheckedStartedFor_asidsPooled`). -/
theorem bootFromPlatformCheckedStartedFor_asidPoolsWellFormed
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    Architecture.asidPoolsWellFormed ist.state := by
  obtain ⟨-, -, hRoots⟩ := bootFromPlatformCheckedStartedFor_asidsPooled cores config ist h
  have hCfg := bootFromPlatformCheckedStartedFor_asidTable_configured cores config ist h
  refine ⟨fun a oid hL => ?_, ?_⟩
  · obtain ⟨e, he, -, r, hr, rfl⟩ := hCfg a oid hL
    obtain ⟨-, hk, hGet⟩ := hRoots e he r hr
    unfold Architecture.asidPoolTaken
    rw [dif_pos hk]; exact hGet
  · cases hZ : ist.state.asidTable[SeLe4n.ASID.invalid]? with
    | none => rfl
    | some oid =>
      obtain ⟨e, he, -, r, hr, hA⟩ := hCfg _ oid hZ
      exact absurd hA (hRoots e he r hr).1

/-- **A configured object lies in an id range paired with a slot range**: with
slot ranges configured there are as many as id ranges (`bootAsidSlotsLabelled`),
and every configured object's id lies in an id range (`objIdRangesPlaced`), so
the pair at that range's index holds it. -/
theorem bootObjectRange_of_slotRanges {config : PlatformConfig}
    (hWf : config.wellFormed = true) (hNe : config.asidSlotRanges ≠ [])
    {e : ObjectEntry} (he : e ∈ config.initialObjects) :
    ∃ p ∈ config.objIdRanges.zip config.asidSlotRanges, objIdInRange p.1 e.id.val = true := by
  have hS := config.wellFormed_bootAsidSlotsLabelled hWf
  have hP := config.wellFormed_objIdRangesPlaced hWf
  unfold bootAsidSlotsLabelled at hS
  unfold objIdRangesPlaced at hP
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hS hP
  have hLen : config.asidSlotRanges.length = config.objIdRanges.length := by
    rcases hS.2 with h0 | h1
    · exact absurd h0 hNe
    · exact h1.1.1
  have hObjNe : config.objIdRanges ≠ [] := by
    intro h0; rw [h0] at hLen; exact hNe (List.length_eq_zero_iff.mp hLen)
  have hCover : ∃ r ∈ config.objIdRanges, objIdInRange r e.id.toNat = true := by
    rcases hP.2 with h0 | h1
    · exact absurd h0 hObjNe
    · have := (List.all_eq_true.mp h1) e.id.toNat
        (List.mem_append_left _ (List.mem_map_of_mem he))
      exact List.any_eq_true.mp this
  obtain ⟨r, hr, hIn⟩ := hCover
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have hi' : i < config.asidSlotRanges.length := hLen ▸ hi
  refine ⟨(config.objIdRanges[i], config.asidSlotRanges[i]), ?_, hIn⟩
  exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hi, hi'⟩,
    by simp [List.getElem_zip]⟩

/-- WS-SX SX53.2 part 4 (D88): **the started boot's bindings carry their roots'
labels** (`asidBindingsLabelled`) under a deployment labelling constant on the
configuration's id ranges whose slot ranges carry their id ranges' labels.
Every binding is a configured address space's
(`bootFromPlatformCheckedStartedFor_asidTable_configured`), whose id lies in
one of the id ranges (the seventeenth well-formedness conjunct,
`objIdRangesPlaced`), and that range's slot range holds its ASID's pool slot
(`bootRootAsidLabel_eq`). -/
theorem bootFromPlatformCheckedStartedFor_asidBindingsLabelled
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist)
    {d : DeploymentLabeling}
    (hL : labelingConstantOnRanges d config.objIdRanges)
    (hA : asidSlotLabelsAgree d config.objIdRanges config.asidSlotRanges)
    (hNe : config.asidSlotRanges ≠ []) :
    asidBindingsLabelled (deploymentLabelingContext d) ist.state := by
  intro a oid hB
  obtain ⟨e, he, hId, r, hr, hRA⟩ :=
    bootFromPlatformCheckedStartedFor_asidTable_configured cores config ist h a oid hB
  subst hId hRA
  obtain ⟨base, _, hBase, _, _⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hWf := bootFromPlatformCheckedWithIdleThreadsFor_wellFormed cores config base hBase
  obtain ⟨p, hp, hIn⟩ := bootObjectRange_of_slotRanges hWf hNe he
  exact bootFromPlatformCheckedStartedFor_asidsLabelled cores config ist h hL hA hNe e he r hr
    p hp hIn

/-- **The started boot installs every record the kernel entries carry**
(`kernelRecordsSound`): the object and ASID tables well formed and the VSpace
bundle (the intermediate state's table facts and the proof-layer bundle), the
reply-waiter queues consistent and no fault record outside a parked thread (the
boot shape), the machine's physical-address width within the bound (the
checked boot's width gate), and the ASID pools well formed (the boot's pool
check).  Every kernel entry keeps it, so it holds of every
state the kernel reaches. -/
theorem bootFromPlatformCheckedStartedFor_kernelRecordsSound
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (hNodup : cores.Nodup)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.kernelRecordsSound := by
  have hShape := bootFromPlatformCheckedStartedFor_bootLinkedShape cores config ist h
  have hB := bootFromPlatformCheckedStartedFor_proofLayerInvariantBundle cores hNodup config ist h
  exact ⟨⟨ist.hAllTables.objects.1, ist.hAllTables.asidTable, hB.2.2.2.2.2.2.1⟩,
    replyWaitersConsistent_of_bootLinkedShape ist hShape,
    bootFromPlatformCheckedStartedFor_faultRecordParked cores config ist h,
    bootFromPlatformCheckedStartedFor_physicalAddressWidthWithinBound cores config ist h,
    bootFromPlatformCheckedStartedFor_asidPoolsWellFormed cores config ist h⟩

end SeLe4n.Platform.Boot
