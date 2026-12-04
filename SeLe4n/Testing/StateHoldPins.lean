/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Testing.StateHoldAnalysis

/-!
# The pinned state holds

Every hold the state-hold gate (`tests/StateHoldGate.lean`) finds in the
compiled closure of the committing exports, counted per (kind, caller, callee)
by IR declaration name.  A **pin**, in the shape of
`KernelTransitionReachabilityCensus`'s: the set is derived by the gate, and this
list makes a change to it visible.  It may only shrink.  A hold not listed, or
more of them than an entry counts, fails the gate; an entry with fewer holds
behind it than it counts fails too, so a removed hold is unpinned in the same
change.  The holds are the remaining classes of the refusal-checks-first
workstream (defensive exits and their wrappers, decode after write, reads of
the entry state after a write, fields held across a write, values written
while a parent or the original of a returned alias stays live) and the boot.
Kinds: `state` (a value that may hold the state passed at a destructive
position while it stays live), `field` (passed while another live value
reaches the same storage by part-of steps alone: a parent, a field),
`alias` (passed while another live value may share its storage through a
call's result, a join point, a constant or a store), `capture` (a closure
built over it).
-/

namespace SeLe4n.Testing.StateHoldPins
open SeLe4n.Testing.StateHoldAnalysis

/-- 4038 holds in 1111 entries. -/
def pinnedHolds : Array PinnedHold := #[
  { kind := "alias", caller := "Array.append._redArg",
      callee := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Array.append.spec_0._redArg", count := 2 }
  , { kind := "alias", caller := "Array.extract._redArg",
      callee := "Array.extract.loop._redArg", count := 1 }
  , { kind := "alias", caller := "Array.extract.loop._redArg",
      callee := "Array.extract.loop._redArg", count := 1 }
  , { kind := "alias", caller := "Array.extract.loop._redArg",
      callee := "Array.push", count := 1 }
  , { kind := "alias", caller := "List.appendTR._redArg",
      callee := "List.reverse._redArg", count := 1 }
  , { kind := "alias", caller := "List.foldl._at_.Array.appendList.spec_0._redArg",
      callee := "Array.push", count := 1 }
  , { kind := "alias", caller := "List.zipWith._at_.List.zip.spec_0._redArg",
      callee := "List.zipWith._at_.List.zip.spec_0._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.pageTableUnmap",
      callee := "SeLe4n.Kernel.Architecture.performDetachWrites", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.saveCapturedFrameImpl",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.stageCallerReturnWords",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.tlbDrainOperand",
      callee := "SeLe4n.Kernel.Architecture.setTlbOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.tlbPushWalked",
      callee := "SeLe4n.Kernel.Architecture.setTlbSpareOnCore", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.tlbRetireOnCore",
      callee := "SeLe4n.Kernel.Architecture.setTlbOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.vspaceMapPage",
      callee := "SeLe4n.Model.SystemState.recordPhysicalWriteWords._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.vspaceUnifyInstructionPage",
      callee := "SeLe4n.Kernel.Architecture.icInvalidateBroadcast", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.vspaceUnifyInstructionPage",
      callee := "SeLe4n.Kernel.Architecture.recordIcacheMaintenance", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.vspaceUnmapPage",
      callee := "SeLe4n.Model.SystemState.recordPhysicalWriteWords._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.vspaceUnmapPageWithShootdownPerCore",
      callee := "SeLe4n.Kernel.Architecture.tlbRetireOpsOnCore", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.withIcacheBroadcast",
      callee := "SeLe4n.Kernel.Architecture.icInvalidateBroadcast", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.withIcacheBroadcast",
      callee := "SeLe4n.Kernel.Architecture.recordIcacheMaintenance", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore",
      callee := "SeLe4n.Kernel.Architecture.fpReleaseOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.suspendPerform",
      callee := "SeLe4n.Kernel.Lifecycle.Suspend.releaseRemoveThread", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.suspendPerform",
      callee := "SeLe4n.Kernel.Lifecycle.Suspend.suspendTeardownState._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.suspendPerform",
      callee := "SeLe4n.Kernel.cancelYieldTo", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.suspendPerform",
      callee := "SeLe4n.Kernel.descheduleAt", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.suspendPerform",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.clearPendingState.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.suspendPerform",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.suspendPerform.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.LinkedQueue.walk",
      callee := "SeLe4n.Kernel.LinkedQueue.walk", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.PriorityInheritance.propagatePipChainCrossCore",
      callee := "List.appendTR._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.PriorityInheritance.propagatePipChainCrossCore",
      callee := "SeLe4n.Kernel.PriorityInheritance.propagatePipChainCrossCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.PriorityInheritance.settleResidencyOnCoreImpl",
      callee := "SeLe4n.Kernel.PriorityInheritance.pokeReleasedResident", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.PriorityInheritance.settleResidencyOnCoreImpl",
      callee := "SeLe4n.Kernel.PriorityInheritance.writeResidentCode", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.eraseAt._redArg",
      callee := "SeLe4n.Kernel.RobinHood.backshiftLoopImpl._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_1.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_1.spec_4.spec_7._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_0.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_0.spec_2.spec_4._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withAsidRegistered.spec_0.spec_0.spec_3._redArg",
      callee := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withAsidRegistered.spec_0.spec_0.spec_3.spec_5._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withObjectInserted.spec_0.spec_0.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withObjectInserted.spec_0.spec_0.spec_2.spec_4._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertCell._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withAsidRegistered.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withObjectInserted.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.modifyTcbOpt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.modifyTcbOpt.spec_0.spec_0.spec_1._redArg._lam_0", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_2._redArg",
      callee := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_2.spec_6._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_1._redArg",
      callee := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_1.spec_4._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withAsidRegistered.spec_0.spec_1._redArg",
      callee := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withAsidRegistered.spec_0.spec_1.spec_5._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withObjectInserted.spec_0.spec_1._redArg",
      callee := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withObjectInserted.spec_0.spec_1.spec_4._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.backshiftLoopImpl._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.backshiftLoopImpl._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHEntry.shiftedBack._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_1.spec_4.spec_7._redArg",
      callee := "Array.set", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_0.spec_2.spec_4._redArg",
      callee := "Array.set", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withAsidRegistered.spec_0.spec_0.spec_3.spec_5._redArg",
      callee := "Array.set", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withObjectInserted.spec_0.spec_0.spec_2.spec_4._redArg",
      callee := "Array.set", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore",
      callee := "SeLe4n.Kernel.PriorityInheritance.repropagateFromWaiter", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore",
      callee := "SeLe4n.Kernel.SchedContext.PriorityManagement.migrateRunQueueBucketOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore",
      callee := "SeLe4n.Kernel.markKeyChangeParts", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withObjectInserted.spec_0._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextConfigure",
      callee := "SeLe4n.Kernel.SchedContextOps.configureResumeBound", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextConfigure",
      callee := "SeLe4n.Kernel.markCandidacyGainFor", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextConfigure",
      callee := "SeLe4n.Model.SystemState.releasePlaceImpl", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextConfigure",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextUnbind",
      callee := "SeLe4n.Kernel.SchedContextOps.schedContextUnbindQueueStage", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextUnbind",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyCallDonationOnCore",
      callee := "SeLe4n.Kernel.migrateSchedContextReplenishmentImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyCallDonationOnCoreR",
      callee := "SeLe4n.Kernel.migrateSchedContextReplenishmentImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyReceiveRendezvousHandoffChecked._redArg",
      callee := "SeLe4n.Kernel.applyReceiverPipHandoff._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyReplyDonationOnCore",
      callee := "SeLe4n.Kernel.SchedContextOps.settleReturnedContext", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyReplyDonationOnCore",
      callee := "SeLe4n.Kernel.descheduleAtPlacement", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyReplyDonationOnCore",
      callee := "SeLe4n.Kernel.descheduleKeepingCurrentOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.asidPoolAssignLabelAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.auditedRoutedArm",
      callee := "SeLe4n.Kernel.auditReadFastRefusal", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.auditedRoutedArm",
      callee := "SeLe4n.Kernel.auditWindowAllVisible", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.auditedRoutedArm",
      callee := "«a closure»", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.authorizeDeclassificationOnCore",
      callee := "SeLe4n.Kernel.declassificationDecision", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.bindNotificationChecked",
      callee := "SeLe4n.Kernel.notificationFlowGate", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.callLongRoutedArm",
      callee := "SeLe4n.Kernel.storeCallBlock", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.callLongRoutedArm",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.callRoutedArm",
      callee := "SeLe4n.Kernel.storeCallBlock", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.callRoutedArm",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.capStepsApply",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.capStepsApply",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.capStepsApply",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cleanupPreReceiveDonationMigratedChecked",
      callee := "SeLe4n.Kernel.migrateSchedContextReplenishmentImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.completeShootdownRounds",
      callee := "SeLe4n.Kernel.Architecture.shootdownCatchUpPerCoreInWindow", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceCopy",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceCopy",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceCopy",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceCopyChecked",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceCopyPerformAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_2", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceCopyPerformAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceCopyPerformAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceCopyPerformAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceMintPerformAtImpl.spec_2", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceCopyPerformAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceCopyPerformAt",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceCopyPerformAt.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceDeleteTeardownAt",
      callee := "SeLe4n.Kernel.threadSlotCleared", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceDeleteTeardownAt",
      callee := "SeLe4n.Model.SystemState.linkSpliceNode", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceDeleteTeardownAt",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMovePerformAt.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceDeleteTeardownAtFrame",
      callee := "SeLe4n.Kernel.cspaceDeletePerformAt", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceDeleteTeardownAtFrame",
      callee := "SeLe4n.Kernel.unmapPageStateInPlace", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceDeleteTeardownAtTable",
      callee := "SeLe4n.Kernel.cspaceDeletePerformAt", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMintChecked",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMintPerformAtImpl",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_2", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMintPerformAtImpl",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMintPerformAtImpl",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMintPerformAtImpl",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceMintPerformAtImpl.spec_2", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMintPerformAtImpl",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMintPerformAtImpl",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMintPerformAtImpl.spec_1", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMintWithCdt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMintWithCdt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_2", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMintWithCdt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMintWithCdt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMintWithCdt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMoveChecked",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceRevokeCdtFinalising",
      callee := "SeLe4n.Kernel.cspaceRevokePerformAt", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.declassificationDecision",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.declassifiedSignalPlan",
      callee := "SeLe4n.Kernel.declassifiedSignalHopAuthorization", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.declassifyGeneralR",
      callee := "SeLe4n.Kernel.declassifyObjectFromCore", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.declassifySignalGeneralR",
      callee := "SeLe4n.Kernel.notificationSignalDeclassifiedCrossCoreDispatch", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.declassifySignalStoredPerform",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalBoundWoken.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.declassifySignalStoredPerform",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalWoken.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.deliverReplyRecvCapsFrameW",
      callee := "Array.push", count := 6 }
  , { kind := "alias", caller := "SeLe4n.Kernel.dispatchInvocationBy",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 6 }
  , { kind := "alias", caller := "SeLe4n.Kernel.dispatchInvocationBy",
      callee := "SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.dispatchInvocationBy",
      callee := "SeLe4n.Kernel.SchedContext.PriorityManagement.setPriorityOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.dispatchInvocationBy",
      callee := "SeLe4n.Kernel.asidPoolAssignLabelAdmits", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.dispatchInvocationBy",
      callee := "SeLe4n.Kernel.schedContextBindLabelAdmits", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.dispatchInvocationBy",
      callee := "SeLe4n.Kernel.schedContextBindNotificationLabelAdmits", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.donateSchedContext",
      callee := "SeLe4n.Kernel.markKeyChangeFrom", count := 12 }
  , { kind := "alias", caller := "SeLe4n.Kernel.donateSchedContext",
      callee := "SeLe4n.Kernel.storeDonationFramePush", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.donateSchedContext",
      callee := "SeLe4n.Model.storeObjectImpl", count := 16 }
  , { kind := "alias", caller := "SeLe4n.Kernel.donateSchedContextR",
      callee := "SeLe4n.Kernel.markKeyChangeOf", count := 10 }
  , { kind := "alias", caller := "SeLe4n.Kernel.donateSchedContextR",
      callee := "SeLe4n.Model.SystemState.withObjectStored", count := 8 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointCallCheckedArmGeneralR",
      callee := "SeLe4n.Kernel.endpointCallCrossCoreDispatchChecked", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointCallCrossCoreDispatchChecked",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointCallOnCore",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcStateAndMessage.spec_0", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointCallOnCore",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbReceiveComplete.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointCallOnCore",
      callee := "SeLe4n.Model.SystemState.linkReplyWaiterImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointCallOnCore",
      callee := "SeLe4n.Model.SystemState.linkServerStashedReply", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointCallOnCore",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointCallWithCapsOnCore",
      callee := "SeLe4n.Kernel.receiveTransferCaps", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointQueueEnqueue",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbQueueLinks.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointQueuePopHead",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbQueueLinks.spec_0", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointQueuePopHead",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointQueueRemove",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withObjectInserted.spec_0._redArg", count := 11 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointQueueRemoveDual",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbQueueLinks.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Kernel.endpointQueueEnqueue", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcStateAndMessage.spec_0", count := 12 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Model.SystemState.linkCallerReply", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Model.SystemState.linkReplyWaiterImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReceiveDual.spec_1", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked",
      callee := "SeLe4n.Kernel.receiveTransferCaps", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.Architecture.stageDeliveredMessage", count := 25 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.applyReceiveRendezvousHandoffChecked._redArg", count := 50 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked", count := 25 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.performCallNoLinkTakeCapsDelivered", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.performCallNoLinkTakeCapsDeliveredLong", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.performCallTakeCapsDelivered._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.performCallTakeCapsDeliveredLong._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.performTakeCapsDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.performTakeCapsDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReplyCheckedArmGeneralR",
      callee := "SeLe4n.Kernel.replyTransferOnCoreChecked", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReplyCrossCoreDispatch._redArg",
      callee := "SeLe4n.Kernel.PriorityInheritance.propagatePipChainStateWalk", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReplyCrossCoreDispatch._redArg",
      callee := "SeLe4n.Kernel.applyReplyDonationOnCore", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReplyCrossCoreDispatchChecked",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReplyLongGeneralR",
      callee := "SeLe4n.Kernel.endpointReplyCheckedArmGeneralR", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReplyOnCoreChecked._redArg",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReplyOnCoreChecked._redArg",
      callee := "SeLe4n.Kernel.removeCallerReplyFrameState", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReplyOnCoreChecked._redArg",
      callee := "SeLe4n.Model.SystemState.unlinkReplyWaiterImpl", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReplyRecvAnsweringBodyR",
      callee := "SeLe4n.Kernel.applyReceiveLegPipHandoff._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReplyRecvAnsweringBodyR",
      callee := "SeLe4n.Kernel.replyRecvNothingReceived", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointSendCapsGeneralR",
      callee := "SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointSendDualOnCoreImpl",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointSendDualOnCoreImpl",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcStateAndMessage.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointSendDualOnCoreImpl",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbReceiveComplete.spec_0", count := 6 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointSendDualWithCapsOnCore",
      callee := "SeLe4n.Kernel.receiveTransferCaps", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultDeliverCheckedWords",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultDeliverCheckedWords",
      callee := "SeLe4n.Kernel.faultDeliverHandledWords", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultDeliverOnCore",
      callee := "SeLe4n.Kernel.faultSuspendOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultDeliverOnCore",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.recordPendingFault.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultEntry",
      callee := "SeLe4n.Kernel.Architecture.clearIcacheMaintenanceCells", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultEntry",
      callee := "SeLe4n.Kernel.Architecture.clearPhysicalWrites", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultEntry",
      callee := "SeLe4n.Kernel.Architecture.saveCapturedTrapFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultEntry",
      callee := "SeLe4n.Kernel.PriorityInheritance.dispatchVacatedCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultEntry",
      callee := "SeLe4n.Kernel.PriorityInheritance.settleResidencyOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultEntry",
      callee := "SeLe4n.Kernel.activateThreadOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultEntry",
      callee := "SeLe4n.Kernel.faultDeliverCheckedWords", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultEntry",
      callee := "SeLe4n.Kernel.handleRescheduleOnCoreState", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultEntry",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.writeFaultWordsToTcb.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultReplyOnCore._redArg",
      callee := "SeLe4n.Kernel.faultReplyApplyOnCore", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseSchedContext",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseSchedContext",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseThread",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseThread",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.fpAccessEntry",
      callee := "SeLe4n.Kernel.Architecture.fpAccessStateOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.fpAccessEntry",
      callee := "SeLe4n.Kernel.Architecture.saveCapturedTrapFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.fpAccessEntry",
      callee := "SeLe4n.Kernel.PriorityInheritance.dispatchVacatedCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.fpAccessEntry",
      callee := "SeLe4n.Kernel.PriorityInheritance.settleResidencyOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.fpAccessEntry",
      callee := "SeLe4n.Kernel.activateThreadOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.handleInterruptOnCore",
      callee := "SeLe4n.Kernel.maybeDonateSchedContextFast", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.handleInterruptOnCore",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalBoundWoken.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.handleInterruptOnCore",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalWoken.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.handleInterruptOnCore",
      callee := "SeLe4n.Kernel.performSignalBoundDelivered._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.handleInterruptOnCore",
      callee := "SeLe4n.Kernel.performSignalWoken._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.handleRescheduleSgiOnCore",
      callee := "SeLe4n.Kernel.dropCurrentOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.handleRescheduleSgiOnCore",
      callee := "SeLe4n.Model.SystemState.clearReschedulePendingOnCore", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptEntry",
      callee := "SeLe4n.Kernel.Architecture.clearIcacheMaintenanceCells", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptEntry",
      callee := "SeLe4n.Kernel.Architecture.clearPhysicalWrites", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptEntry",
      callee := "SeLe4n.Kernel.Architecture.saveCapturedTrapFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptEntry",
      callee := "SeLe4n.Kernel.PriorityInheritance.settleResidencyOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptEntry",
      callee := "SeLe4n.Kernel.activateThreadOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptEntry",
      callee := "SeLe4n.Kernel.interruptEntryStep", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptSignalGeneral",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalBoundWoken.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptSignalGeneral",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalWoken.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.setInterruptLineMask", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.PriorityInheritance.repropagateFromWaiter", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.SchedContext.PriorityManagement.migrateRunQueueBucketOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.SchedContextOps.schedContextUnbindQueueStage", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.SchedContextOps.unbindVacateRunningCore", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.asidPoolAssignLabelAdmits", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.cspaceRevokePerformAt", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.dispatchInvocationBy", count := 21 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.irqHandlerSetNotificationBindAt", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.lookupServiceChecked", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.markCandidacyGainFor", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.markKeyChangeParts", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.retireFinalObject", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.threadSlotCopiedImpl", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.unbindSchedContextNotification", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.vspaceUnmapPerformAtCells", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.zombiePasses", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.markReschedulePendingOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.releasePlaceImpl", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.runEnqueueOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_10", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.finaliseThread.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_2", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_4", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.restartThreadOnCore.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.discardPendingFault.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_3", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_5", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.maybeReturnSchedContext.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.ipcUnwrapCapsLoop",
      callee := "SeLe4n.Kernel.recordUnwrappedBadge", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.ipcUnwrapCapsLoop",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.ipcUnwrapCapsLoop",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_2", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.ipcUnwrapCapsLoop",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.ipcUnwrapCapsLoop",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.ipcUnwrapCapsLoop",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.ipcUnwrapCapsLoop",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMintPerformAtImpl.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.ipcUnwrapCapsLoop",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.ipcUnwrapCapsLoop.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqControlGet",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqControlGet",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqControlGet",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqControlGetPerformAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqControlGetPerformAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqControlGetPerformAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotification",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_1", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotification",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_2", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotification",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_3", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotification",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_4", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotification",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_5", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotification",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_0", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotificationBindAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_1", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotificationBindAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_2", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotificationBindAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_3", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotificationBindAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_4", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotificationBindAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_5", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotificationBindAt",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_0", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.keepDonatedSchedContext",
      callee := "SeLe4n.Kernel.storeDonationHeadPop", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.lookupServiceChecked",
      callee := "SeLe4n.Kernel.serviceEndpointReadAdmitted", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.markReschedulePendingWhere",
      callee := "SeLe4n.Model.SystemState.markReschedulePendingOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.mintReplyCapPerformAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.mintReplyCapPerformAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.mintReplyCapPerformAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.mintReplyCapPerformAt",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.mintReplyCapPerformAt.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.mintReplyCapWithCdt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.mintReplyCapWithCdt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.mintReplyCapWithCdt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.modifyTcbOpt.spec_0",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationFlowGate",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationLabelsCoherent",
      callee := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.notificationLabelsCoherent.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedCrossCoreDispatch",
      callee := "SeLe4n.Kernel.donateToSignalled", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedCrossCoreDispatch",
      callee := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Kernel.declassifiedSignalPlan", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Kernel.detachNtfnHead", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 20 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalBoundWoken.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalWoken.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Kernel.recordDeclassifiedHops", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationWaitArmGeneralR",
      callee := "SeLe4n.Kernel.maybeDonateSchedContextFast", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationWaitArmGeneralR",
      callee := "SeLe4n.Kernel.maybeReturnSchedContextFast", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationWaitArmGeneralR",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeReturnFrameToTcb.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationWaitCrossCoreDispatchChecked",
      callee := "SeLe4n.Kernel.notificationFlowGate", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationWaitOnCoreImpl",
      callee := "SeLe4n.Kernel.linkNtfnWaiter", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationWaitOnCoreImpl",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcState.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationWaitOnCoreImpl",
      callee := "SeLe4n.Kernel.storeTcbIpcStateAndMessage_fromTcb", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.originateWindow",
      callee := "SeLe4n.Model.SystemState.joinTaintScalarsAt", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Kernel.cspaceCopyChecked", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Kernel.serviceEndpointWriteAdmitted", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Kernel.setAffinityPerformImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Model.SystemState.releasePlaceImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.overflowOneRoutedArm.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.cspaceCopyChecked", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.cspaceMintChecked", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.serviceEndpointWriteAdmitted", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.setAffinityPerformImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.untypedRetypeWindowCode", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Model.SystemState.releasePlaceImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.overflowOneRoutedArm.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "SeLe4n.Kernel.Architecture.clearIcacheMaintenanceCells", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "SeLe4n.Kernel.Architecture.clearPhysicalWrites", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "SeLe4n.Kernel.Architecture.saveCapturedTrapFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "SeLe4n.Kernel.PriorityInheritance.settleResidencyOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "SeLe4n.Kernel.activateThreadOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "SeLe4n.Kernel.perCoreRescheduleStepImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.Architecture.clearIcacheMaintenanceCells", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.Architecture.clearPhysicalWrites", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.Architecture.saveCapturedTrapFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.PriorityInheritance.settleResidencyOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.activateThreadOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.decrementDomainTimeOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.idleFallbackOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.requeueOutgoingOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.restoreIncomingContextOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.saveOutgoingContextOnCoreImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.tickClockedState", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.timerTickOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Model.SystemState.clearReschedulePendingOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Model.SystemState.runRemoveOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performCallCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performCallCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performCallNoLinkTakeCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performCallNoLinkTakeCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performCallNoReplyCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performCallNoReplyCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performCallTakeCapsDelivered._redArg",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performCallTakeCapsDeliveredLong._redArg",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyCapsDelivered._redArg",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyCapsDeliveredLong._redArg",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyDonatedCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyDonatedCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyRecvArmCallTakeCapsLegs._redArg",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyRecvArmCallTakeCapsLegsLong._redArg",
      callee := "Array.append._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyRecvArmCallTakeCapsLegsLong._redArg",
      callee := "Array.push", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyRecvArmCallTakeCapsLegsLong._redArg",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyRecvArmCallTakeLegsLong._redArg",
      callee := "Array.append._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyRecvArmCallTakeLegsLong._redArg",
      callee := "Array.push", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyRecvArmCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyRecvArmCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyRecvArmTakeCapsLegs",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyRecvArmTakeCapsLegsLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyUnheldCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyUnheldCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyUnlinkedCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performReplyUnlinkedCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performSendCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performSendCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performTakeCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.performTakeCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.popUnheldReplyHeadR",
      callee := "SeLe4n.Kernel.SchedContextOps.settleReturnedContext", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.preemptCurrentOnCoreImpl",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.preemptCurrentOnCoreImpl.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveArmHolderCode",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.applyReceiveRendezvousHandoffChecked._redArg", count := 25 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.cancelReplyHolder._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.notificationFlowGate", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.performCallNoLinkTakeCapsDelivered", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.performCallNoLinkTakeCapsDeliveredLong", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.performCallTakeCapsDelivered._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.performCallTakeCapsDeliveredLong._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.performTakeCapsDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.performTakeCapsDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveSlotEndpointRefused",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.removeFromNotificationWaitQueue",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.clearNtfnLinks.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyDonatedAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyDonatedFaultAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyHeldAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.endpointReplyLongGeneralPlainR", count := 148 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyCapsDeliveredLong._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyDonatedCapsDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnheldCapsDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnlinkedCapsDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.SchedContextOps.settleReturnedContext", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.holdReplyRecvBody", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.keepDonatedSchedContextInPlace", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.notificationWaitCrossCoreDispatchChecked", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.popDonationSettledInPlace", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.replyRecvAnsweringReplyLegR._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.replyRecvReceiveEndpoint", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.returnUnheldSchedContextInPlace", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.storeReplyRendezvousReady", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Model.SystemState.joinTaintScalarsAt", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_2.spec_4", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvousReady.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReplyRendezvous.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAnsweringReceiveLegR",
      callee := "SeLe4n.Kernel.applyReceiveLegPipHandoff._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAnsweringReceiveLegR",
      callee := "SeLe4n.Kernel.replyRecvNothingReceived", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvCallTakeAnswer._redArg",
      callee := "SeLe4n.Kernel.performReplyRecvArmCallTakeCapsLegs._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongCallTakeAnswer._redArg",
      callee := "SeLe4n.Kernel.performReplyRecvArmCallTakeCapsLegsLong._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRendezvousR",
      callee := "SeLe4n.Kernel.Architecture.stageDeliveredMessage", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.applyReceiveRendezvousHandoffChecked._redArg", count := 25 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.cancelReplyHolder._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR", count := 21 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.notificationWaitArmGeneralR", count := 34 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performCallNoLinkTakeCapsDelivered", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performCallNoLinkTakeCapsDeliveredLong", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performCallTakeCapsDelivered._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performCallTakeCapsDeliveredLong._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmCapsDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmTakeCapsLegsLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performTakeCapsDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performTakeCapsDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvEntryRefusalStepW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvLongRendezvousR", count := 35 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvRoutedRefusalFlow", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "«a closure»", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvPopDonationR",
      callee := "SeLe4n.Kernel.SchedContextOps.settleReturnedContext", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvPostReceiveDonationR._redArg",
      callee := "SeLe4n.Kernel.PriorityInheritance.propagatePipChainStateWalk", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvReceiveEndpoint",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRendezvousR",
      callee := "SeLe4n.Kernel.Architecture.stageDeliveredMessage", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvReplyAnswers",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.applyReceiveRendezvousHandoffChecked._redArg", count := 25 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.cancelReplyHolder._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR", count := 21 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.notificationWaitArmGeneralR", count := 34 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performCallNoLinkTakeCapsDelivered", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performCallNoLinkTakeCapsDeliveredLong", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performCallTakeCapsDelivered._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performCallTakeCapsDeliveredLong._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmCapsDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmTakeCapsLegs", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performTakeCapsDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performTakeCapsDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvEntryRefusalStepW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvRendezvousR", count := 39 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvRoutedRefusalFlow", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedRefusalFlow",
      callee := "SeLe4n.Kernel.replyRecvAnsweringCallerCode", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.endpointReplyCheckedArmRegsPlainR", count := 60 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performReplyCapsDelivered._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performReplyDonatedCapsDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnheldCapsDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnlinkedCapsDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyTransferCaps",
      callee := "SeLe4n.Kernel.receiverCapTarget?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyTransferOnCoreChecked",
      callee := "SeLe4n.Kernel.Architecture.stageDeliveredMessage", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyTransferOnCoreChecked",
      callee := "SeLe4n.Kernel.endpointReplyCrossCoreDispatchChecked", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyUnheldAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyUnheldFaultAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyUnlinkedAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyUnlinkedFaultAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.resolveSetSpace",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.restoreIncomingContextOnCoreImpl",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnDonatedSchedContext",
      callee := "SeLe4n.Kernel.markKeyChangeFrom", count := 6 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnDonatedSchedContext",
      callee := "SeLe4n.Kernel.storeDonationHeadPop", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnDonatedSchedContext",
      callee := "SeLe4n.Model.storeObjectImpl", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnUnheldSchedContext",
      callee := "SeLe4n.Kernel.markKeyChangeFrom", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnUnheldSchedContext",
      callee := "SeLe4n.Kernel.storeDonationHeadPop", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnUnheldSchedContext",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.revokeServiceChecked",
      callee := "SeLe4n.Kernel.serviceEndpointWriteAdmitted", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.saveOutgoingContextOnCoreImpl",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.preemptCurrentOnCoreImpl.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.schedContextBindLabelAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.schedContextBindNotificationLabelAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.sendLongRoutedArm",
      callee := "SeLe4n.Kernel.storeSendBlock", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.sendLongRoutedArm",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.sendRoutedArm",
      callee := "SeLe4n.Kernel.storeSendBlock", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.sendRoutedArm",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.serviceEndpointReadAdmitted",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.serviceEndpointWriteAdmitted",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.setThreadCpuAffinity",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withObjectInserted.spec_0._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.detachNtfnHead", count := 66 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 550 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.maybeDonateSchedContextFast", count := 24 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalBoundWoken.spec_0", count := 66 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalWoken.spec_0", count := 66 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.notificationFlowGate", count := 11 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.performSignalBoundDelivered._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.performSignalWoken._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.storeSignalPending", count := 44 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.storeSignalWoken", count := 44 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Model.SystemState.joinTaintScalarsAt", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Model.SystemState.withObjectStored", count := 44 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncUserWords", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.Architecture.clearIcacheMaintenanceCells", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.Architecture.clearPhysicalWrites", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.Architecture.recordErrorOverflowWord", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.Architecture.saveCapturedSyscallFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.Architecture.stageCallerReturnWords", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.Architecture.withoutShootdownAsidOpsSpare", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.Architecture.withoutShootdownOpsSpare", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.PriorityInheritance.settleResidencyOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.activateThreadOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.auditedRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.callLongRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.callRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.faultDeliverCheckedWords", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.handleRescheduleOnCoreState", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.invocationRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.overflowOneRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.overflowedRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.receiveRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.replyLongRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.replyRecvLongRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.replyRecvRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.replyRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.sendLongRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.sendRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.shortArgsRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.signalRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.transferringRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.waitRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.yieldRoutedArm", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Model.SystemState.popEntryReport", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Model.SystemState.pushEntryReport", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.writeFaultWordsToTcb.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Model.SystemState.withKernelHeapFreeBytes", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Platform.FFI.deliverSyscallLookupFault", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Platform.FFI.recordSyscallRefusalW", count := 26 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Platform.FFI.writeFfiRegistersToTcbImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallOperandLookup",
      callee := "SeLe4n.Kernel.callerExtraCapsFault?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.threadSlotRefilled",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.threadSlotRefilled",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.threadSlotRefilled",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.timeoutBlockedThreadStep",
      callee := "List.appendTR._redArg", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.timeoutThread",
      callee := "SeLe4n.Kernel.PriorityInheritance.revertPriorityInheritance", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.timeoutThread",
      callee := "SeLe4n.Model.SystemState.unlinkReplyWaiterImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.timerTickOnCore",
      callee := "SeLe4n.Kernel.markKeyChangeParts", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.timerTickOnCore",
      callee := "SeLe4n.Kernel.spendBudgetWrite", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.timerTickOnCore",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickOnCore.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.performCallCapsDelivered", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.performCallCapsDeliveredLong", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.performCallNoReplyCapsDelivered", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.performCallNoReplyCapsDeliveredLong", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.performSendCapsDelivered", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.performSendCapsDeliveredLong", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.storeCallBlock", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.storeSendBlock", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 6 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Kernel.Architecture.clearIcacheMaintenanceCells", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Kernel.Architecture.clearPhysicalWrites", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Kernel.Architecture.saveCapturedSyscallFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Kernel.PriorityInheritance.dispatchVacatedCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Kernel.PriorityInheritance.settleResidencyOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Kernel.activateThreadOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Kernel.faultDeliverCheckedWords", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Kernel.handleRescheduleOnCoreState", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.writeFaultWordsToTcb.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unmapPageState",
      callee := "SeLe4n.Model.SystemState.recordPhysicalWriteWords._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.untypedRetypePerformCode",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.untypedRetypePerformCode",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.untypedRetypePerformCode",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.untypedRetypePerformCode",
      callee := "SeLe4n.zeroMemoryRangeImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.verifiesDeclaredSeparation",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.vspaceMapFromFrameCap",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceMapFromFrameCap.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.vspaceUnifyPerformAtCells",
      callee := "SeLe4n.Kernel.Architecture.icInvalidateBroadcast", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.vspaceUnmapFrameCap",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceUnmapFrameCap.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.vspaceUnmapFrameCapPerformAt",
      callee := "SeLe4n.Kernel.unmapPageStateInPlace", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.vspaceUnmapPerformAtCells",
      callee := "SeLe4n.Kernel.vspaceUnmapWritesAt", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Kernel.maybeDonateSchedContextFast", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Kernel.maybeReturnSchedContextFast", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Kernel.notificationFlowGate", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Kernel.notificationWaitArmGeneralR", count := 17 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Kernel.storeWaitBlocked", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Kernel.storeWaitConsumed", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Model.SystemState.joinTaintScalarsAt", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReplyRecvCheckedArmGeneralR.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.receiveResolvedArm.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.writeConsumedToBank",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.yieldRoutedArm",
      callee := "SeLe4n.Kernel.markKeyChangeParts", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.yieldRoutedArm",
      callee := "SeLe4n.Kernel.spendBudgetWrite", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.yieldRoutedArm",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickOnCore.spec_1", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.CNode.remove",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.SlotOccupancy.buildWords._redArg",
      callee := "Array.set", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.linkMoveNode",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.linkMoveNode",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.linkMoveNode",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_2", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.linkMoveNode",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_3", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.linkMoveNode",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_3", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.linkMoveNode",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_4", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.linkMoveNode",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_5", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.linkSetParentRunImpl",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkSpliceRun.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.linkSpliceNode",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_3", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.linkSpliceNode",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_4", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.linkSpliceNode",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_5", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.linkSpliceRun",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkSpliceRun.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.linkUnlinkChild",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_4", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.linkUnlinkChild",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_5", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.modifyTcbOpt.spec_0.spec_0",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.modifyTcbOpt.spec_0.spec_0.spec_1._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.runAppendOnCoreImpl",
      callee := "Array.set", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.runMaxBucketWalk",
      callee := "SeLe4n.Kernel.LinkedQueue.walk", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.runPrependOnCoreImpl",
      callee := "Array.set", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.runUnlinkEndsAt",
      callee := "Array.set", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0",
      callee := "Array.set", count := 9 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0",
      callee := "Array.set", count := 9 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeTcbWith._at_.SeLe4n.Kernel.threadSlotCleared.spec_0",
      callee := "Array.set", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.pageTableMapPerformCells.spec_1",
      callee := "List.appendTR._redArg", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1",
      callee := "Array.pop", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertCell._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_0._redArg", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4",
      callee := "Array.pop", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertCell._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_0._redArg", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Model.storeObjectImpl",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withAsidRegistered.spec_0._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.bootFromPlatformCheckedStartedFor",
      callee := "SeLe4n.Platform.Boot.installIrqNodes", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.bootFromPlatformCheckedStartedFor",
      callee := "SeLe4n.Platform.Boot.installRootServer", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.bootFromPlatformCheckedStartedFor",
      callee := "SeLe4n.Platform.Boot.linkBootCapabilities", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreadsFor",
      callee := "List.foldl._at_.SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreads.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "List.appendTR._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "SeLe4n.Model.SystemState.linkAppendRoot", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_2", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Platform.Exerciser.bootAndInitialiseOrHalt._at_.SeLe4n.Platform.QemuVirt.bootAndInitialiseQemuVirtExerciserFromDtbOrHalt.spec_0",
      callee := "SeLe4n.Kernel.Architecture.clearPhysicalWrites", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.Exerciser.bootAndInitialiseOrHalt._at_.SeLe4n.Platform.QemuVirt.bootAndInitialiseQemuVirtExerciserFromDtbOrHalt.spec_0",
      callee := "SeLe4n.Platform.FFI.initialiseKernelState", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.Exerciser.bootAndInitialiseOrHalt._at_.SeLe4n.Platform.RPi5.bootAndInitialiseRPi5ExerciserFromDtbOrHalt.spec_0",
      callee := "SeLe4n.Kernel.Architecture.clearPhysicalWrites", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.Exerciser.bootAndInitialiseOrHalt._at_.SeLe4n.Platform.RPi5.bootAndInitialiseRPi5ExerciserFromDtbOrHalt.spec_0",
      callee := "SeLe4n.Platform.FFI.initialiseKernelState", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.FFI.bootAndInitialiseRPi5",
      callee := "SeLe4n.Kernel.Architecture.clearPhysicalWrites", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.FFI.bootAndInitialiseRPi5",
      callee := "SeLe4n.Platform.FFI.initialiseKernelLabelingContext", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.FFI.deliverSyscallLookupFault",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.writeFaultWordsToTcb.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.FFI.initialiseKernelState",
      callee := "SeLe4n.Kernel.Architecture.withShootdownSparesSeeded", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.FFI.initialiseKernelState",
      callee := "SeLe4n.Model.SystemState.withFreshAuditRing", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.FFI.initialiseKernelState",
      callee := "SeLe4n.Model.SystemState.withFreshCoreCaches", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.FFI.initialiseKernelState",
      callee := "SeLe4n.Model.SystemState.withFreshIrqLines", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.FFI.initialiseKernelState",
      callee := "SeLe4n.Model.SystemState.withFreshPerCoreSlots", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.FFI.initialiseKernelState",
      callee := "SeLe4n.Model.SystemState.withFreshPhysicalWrites", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.FFI.initialiseKernelState",
      callee := "SeLe4n.Model.SystemState.withFreshRefusalLedger", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.FFI.recordSyscallRefusalW",
      callee := "«a closure»", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Platform.QemuVirt.bootAndInitialiseQemuVirt",
      callee := "SeLe4n.Kernel.Architecture.clearPhysicalWrites", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.QemuVirt.bootAndInitialiseQemuVirt",
      callee := "SeLe4n.Platform.FFI.initialiseKernelLabelingContext", count := 1 }
  , { kind := "alias", caller := "Std.DHashMap.Internal.AssocList.foldlM._at_._private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.Raw₀.expand.go._at_.Std.DHashMap.Internal.Raw₀.expand._at_.Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1.spec_2.spec_3.spec_4._redArg",
      callee := "Array.uset", count := 2 }
  , { kind := "alias", caller := "Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1._redArg",
      callee := "Std.DHashMap.Internal.Raw₀.expand._at_.Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1.spec_2._redArg", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Array.append.spec_0._redArg",
      callee := "Array.push", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Array.append.spec_0._redArg",
      callee := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Array.append.spec_0._redArg", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_2.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_1._redArg", count := 2 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_2.spec_6._redArg",
      callee := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_2.spec_6._redArg", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_1.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_0._redArg", count := 2 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_1.spec_4._redArg",
      callee := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_1.spec_4._redArg", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withAsidRegistered.spec_0.spec_1.spec_5._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withAsidRegistered.spec_0.spec_0._redArg", count := 2 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withAsidRegistered.spec_0.spec_1.spec_5._redArg",
      callee := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withAsidRegistered.spec_0.spec_1.spec_5._redArg", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withObjectInserted.spec_0.spec_1.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withObjectInserted.spec_0.spec_0._redArg", count := 2 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withObjectInserted.spec_0.spec_1.spec_4._redArg",
      callee := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withObjectInserted.spec_0.spec_1.spec_4._redArg", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.SystemState.withFreshCoreCaches.spec_1",
      callee := "List.appendTR._redArg", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.ofFn.go._redArg",
      callee := "Array.push", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.List.Impl.0.List.takeTR.go._redArg",
      callee := "Array.push", count := 1 }
  , { kind := "alias", caller := "_private.SeLe4n.Platform.DeviceTree.0.SeLe4n.Platform.extractPeripheralsWalk",
      callee := "_private.SeLe4n.Platform.DeviceTree.0.SeLe4n.Platform.extractPeripheralsWalk", count := 1 }
  , { kind := "alias", caller := "_private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.Raw₀.expand.go._at_.Std.DHashMap.Internal.Raw₀.expand._at_.Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1.spec_2.spec_3._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "_private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.Raw₀.expand.go._at_.Std.DHashMap.Internal.Raw₀.expand._at_.Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1.spec_2.spec_3._redArg",
      callee := "Std.DHashMap.Internal.AssocList.foldlM._at_._private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.Raw₀.expand.go._at_.Std.DHashMap.Internal.Raw₀.expand._at_.Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1.spec_2.spec_3.spec_4._redArg", count := 2 }
  , { kind := "capture", caller := "Fin.foldr.loop._at_.List.ofFn.spec_0._redArg",
      callee := "«a closure»", count := 1 }
  , { kind := "capture", caller := "SeLe4n.Kernel.deploymentLabelingContext",
      callee := "SeLe4n.Kernel.deploymentLabelingContext._lam_0", count := 2 }
  , { kind := "capture", caller := "SeLe4n.Kernel.deploymentLabelingContext",
      callee := "SeLe4n.Kernel.deploymentLabelingContext._lam_1", count := 2 }
  , { kind := "capture", caller := "SeLe4n.Kernel.liftLegacyContext",
      callee := "SeLe4n.Kernel.liftLegacyContext._lam_0", count := 1 }
  , { kind := "capture", caller := "SeLe4n.Kernel.liftLegacyContext",
      callee := "SeLe4n.Kernel.liftLegacyContext._lam_1", count := 1 }
  , { kind := "capture", caller := "SeLe4n.Kernel.liftLegacyContext",
      callee := "SeLe4n.Kernel.liftLegacyContext._lam_2", count := 1 }
  , { kind := "capture", caller := "SeLe4n.Platform.FdtAddressContext.forChildren",
      callee := "SeLe4n.Platform.FdtAddressContext.forChildren._lam_1", count := 2 }
  , { kind := "capture", caller := "SeLe4n.zeroMemoryRange",
      callee := "SeLe4n.zeroMemoryRange._lam_0._boxed", count := 2 }
  , { kind := "capture", caller := "_private.Init.Data.Array.Basic.0.Array.ofFn.go._redArg",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "List.filterMapTR.go._at_._private.SeLe4n.Platform.DeviceTree.0.SeLe4n.Platform.classifyPeripheralNode.spec_0",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "List.mapM.loop._at_.SeLe4n.Kernel.senderExtraCapAddrs.spec_0",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 2 }
  , { kind := "field", caller := "List.zipWith._at_.List.zip.spec_0._redArg",
      callee := "List.zipWith._at_.List.zip.spec_0._redArg", count := 5 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.eraseAt._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_1.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_1.spec_4.spec_7._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_0.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_0.spec_2.spec_4._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withAsidRegistered.spec_0.spec_0.spec_3._redArg",
      callee := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withAsidRegistered.spec_0.spec_0.spec_3.spec_5._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withObjectInserted.spec_0.spec_0.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.withObjectInserted.spec_0.spec_0.spec_2.spec_4._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.SchedContextOps.schedContextUnbind",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContextOps.schedContextUnbind.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.asidPoolAssignLabelAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.auditWindowAllVisible",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.auditWindowFindVisible",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.auditWindowVisibleCount",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.auditedRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 3 }
  , { kind := "field", caller := "SeLe4n.Kernel.auditedRoutedArm",
      callee := "«a closure»", count := 25 }
  , { kind := "field", caller := "SeLe4n.Kernel.callLongRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.callLongRoutedArm",
      callee := "«a closure»", count := 6 }
  , { kind := "field", caller := "SeLe4n.Kernel.callRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.callRoutedArm",
      callee := "«a closure»", count := 6 }
  , { kind := "field", caller := "SeLe4n.Kernel.declassifiedSignalHopAuthorization",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.declassifiedSignalPlan",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.declassifyGeneralR",
      callee := "SeLe4n.Kernel.liftLegacyContext", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.declassifyObjectFromCore",
      callee := "«a closure»", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.declassifySignalGeneralR",
      callee := "SeLe4n.Kernel.liftLegacyContext", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.dispatchInvocationBy",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 22 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointCallCrossCoreDispatchChecked",
      callee := "«a closure»", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReplyCheckedArmGeneralR",
      callee := "«a closure»", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointSendCapsGeneralR",
      callee := "«a closure»", count := 4 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointSendCheckedArmGeneralR",
      callee := "«a closure»", count := 4 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked",
      callee := "«a closure»", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.extraCapsFailFrom",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.faultDeliverCheckedWords",
      callee := "«a closure»", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.finaliseThreadReleaseCores",
      callee := "SeLe4n.MachineState.releaseThreadOnCores", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.holdLongSendMessage",
      callee := "SeLe4n.Kernel.overflowRegsFrom", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 15 }
  , { kind := "field", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.notificationFlowGate",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.overflowCopyStore",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 4 }
  , { kind := "field", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.overflowRegsFrom",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 7 }
  , { kind := "field", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "«a closure»", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "«a closure»", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.receiveSlot?",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.receiveSlotEndpointRefused",
      callee := "«a closure»", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "«a closure»", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvAfterReplyLegCode",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "«a closure»", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvAnsweringCallerCode",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvCallTakeReplyInert",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 6 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvReceiveEndpoint",
      callee := "«a closure»", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 8 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvRoutedRefusalAtW",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvRoutedRefusalFlow",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvRoutedRefusalL",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 4 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.resolveServiceEndpoint",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.schedContextBindLabelAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.sendLongRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.sendLongRoutedArm",
      callee := "«a closure»", count := 6 }
  , { kind := "field", caller := "SeLe4n.Kernel.sendRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.sendRoutedArm",
      callee := "«a closure»", count := 6 }
  , { kind := "field", caller := "SeLe4n.Kernel.serviceEndpointReadAdmitted",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.serviceEndpointWriteAdmitted",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.shortArgsRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "«a closure»", count := 6 }
  , { kind := "field", caller := "SeLe4n.Kernel.tickClockedState",
      callee := "SeLe4n.tick", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 10 }
  , { kind := "field", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "«a closure»", count := 36 }
  , { kind := "field", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootEnableInterruptsOp",
      callee := "SeLe4n.enableInterrupts", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "SeLe4n.Model.SystemState.linkAppendRoot", count := 2 }
  , { kind := "field", caller := "SeLe4n.zeroMemoryRangeImpl",
      callee := "SeLe4n.rangeReadsZero", count := 1 }
  , { kind := "field", caller := "Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1._redArg",
      callee := "Array.uset", count := 1 }
  , { kind := "state", caller := "List.mapM.loop._at_.SeLe4n.Kernel.Architecture.RegisterDecode.mergeOverflowWords.spec_0",
      callee := "SeLe4n.Kernel.Architecture.RegisterDecode.readOverflowWord", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.Architecture.readUInt64",
      callee := "«a closure»", count := 7 }
  , { kind := "state", caller := "SeLe4n.Kernel.Architecture.withIcacheBroadcast",
      callee := "SeLe4n.Kernel.Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast._lam_0._boxed", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore",
      callee := "ST.Prim.Ref.set", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore",
      callee := "ST.Prim.Ref.take", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.Lifecycle.Suspend.resumeThreadOnCore",
      callee := "SeLe4n.Kernel.Lifecycle.Suspend.resumeReadyMidStateImpl", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.Lifecycle.Suspend.returnDonationToCancelledCaller",
      callee := "SeLe4n.Kernel.popHeldReplyHead", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.LinkedQueue.walk",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.PriorityInheritance.pipBoostWithWake",
      callee := "SeLe4n.Kernel.PriorityInheritance.updatePipBoostOnCoreImpl", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.PriorityInheritance.propagatePipChainCrossCore",
      callee := "SeLe4n.Kernel.PriorityInheritance.pipBoostWithWake", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.PriorityInheritance.revertPriorityInheritance",
      callee := "SeLe4n.Kernel.PriorityInheritance.updatePipBoost", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore.spec_0", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.SchedContextOps.schedContextConfigure",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.SchedContextOps.schedContextUnbindOnCore",
      callee := "SeLe4n.Kernel.SchedContextOps.schedContextUnbind", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.applyCallDonationOnCore",
      callee := "SeLe4n.Kernel.applyCallDonation", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.auditReadFastCode",
      callee := "SeLe4n.Kernel.auditWindowFindVisible", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.auditedRoutedArm",
      callee := "SeLe4n.Kernel.auditReadFastCode", count := 4 }
  , { kind := "state", caller := "SeLe4n.Kernel.auditedRoutedArm",
      callee := "SeLe4n.Kernel.auditReadFastRefusal", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.auditedRoutedArm",
      callee := "SeLe4n.Kernel.auditWindowFindVisible", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.auditedRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.callLongRoutedArm",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.callLongRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.callRoutedArm",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.callRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.cancelIpcBlockingMigrated",
      callee := "SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.cancelIpcBlockingReclaimed",
      callee := "SeLe4n.Kernel.cancelIpcBlockingMigrated", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.chooseBestInWalksEffective",
      callee := "SeLe4n.Kernel.chooseBestRunnableInDomainEffective", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.chooseBestRunnableEffective",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.chooseThreadEffectiveOnCore",
      callee := "SeLe4n.Model.SystemState.runMaxBucketWalk", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.chooseThreadEffectiveOnCore",
      callee := "SeLe4n.Model.SystemState.runQueueWalk", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.completeShootdownRounds",
      callee := "ST.Prim.Ref.set", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.completeShootdownRounds",
      callee := "ST.Prim.Ref.take", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.cspaceCopy",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMint.spec_0", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.cspaceCopyChecked",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.cspaceMintChecked",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.cspaceMintWithCdt",
      callee := "SeLe4n.Kernel.cspaceMint", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.cspaceMoveChecked",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.declassifyGeneralR",
      callee := "SeLe4n.Kernel.declassifyObjectFromCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.declassifySignalGeneralR",
      callee := "SeLe4n.Kernel.notificationSignalDeclassifiedCrossCoreDispatch", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.declassifySignalStoredPerform",
      callee := "SeLe4n.Kernel.endpointQueueRemoveDual", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.declassifySignalStoredPerform",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.dispatchInvocationBy",
      callee := "SeLe4n.Kernel.resolveCNodeOpSlotsImpl", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.dispatchInvocationBy",
      callee := "SeLe4n.Kernel.resolveSchedContextBindThread", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.dispatchInvocationBy",
      callee := "SeLe4n.Kernel.resolveServiceEndpoint", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.dispatchInvocationBy",
      callee := "SeLe4n.Kernel.resolveSetSpace", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.donateSchedContext",
      callee := "SeLe4n.Kernel.markKeyChangeFrom", count := 10 }
  , { kind := "state", caller := "SeLe4n.Kernel.donateSchedContext",
      callee := "SeLe4n.Model.storeObjectImpl", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointCallCheckedArmGeneralR",
      callee := "SeLe4n.Kernel.endpointCallCrossCoreDispatchChecked", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointCallCrossCoreDispatch",
      callee := "SeLe4n.Kernel.applyCallDonationOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointCallCrossCoreDispatch",
      callee := "SeLe4n.Kernel.endpointCallWithCapsOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointCallOnCore",
      callee := "SeLe4n.Kernel.endpointQueueEnqueue", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointCallOnCore",
      callee := "SeLe4n.Kernel.endpointQueuePopHead", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointCallOnCore",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointCallOnCore",
      callee := "SeLe4n.Kernel.senderFrameDecode", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointCallWithCapsOnCore",
      callee := "SeLe4n.Kernel.receiverCapTarget?", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointCallWithCapsOnCore",
      callee := "SeLe4n.Kernel.sendCapRequest", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Kernel.blockedSenderMessage", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Kernel.cleanupPreReceiveDonationMigratedChecked", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Kernel.endpointQueuePopHead", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReceiveDualOnCoreChecked",
      callee := "SeLe4n.Kernel.blockedSenderMessage", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked",
      callee := "SeLe4n.Kernel.receiveCapRequest", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked",
      callee := "SeLe4n.Kernel.receiverCapTarget?", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.receiveReturnSchedContextFast", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReplyCheckedArmGeneralR",
      callee := "SeLe4n.Kernel.replyTransferOnCoreChecked", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReplyCheckedArmGeneralR",
      callee := "«a closure»", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReplyCrossCoreDispatch._redArg",
      callee := "SeLe4n.Kernel.endpointReplyOnCoreChecked._redArg", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReplyCrossCoreDispatchChecked",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReplyLongGeneralR",
      callee := "SeLe4n.Kernel.overflowRegsFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointSendCapsGeneralR",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointSendCapsGeneralR",
      callee := "SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointSendCheckedArmGeneralR",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointSendDualOnCoreImpl",
      callee := "SeLe4n.Kernel.endpointQueueEnqueue", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointSendDualOnCoreImpl",
      callee := "SeLe4n.Kernel.endpointQueuePopHead", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointSendDualOnCoreImpl",
      callee := "SeLe4n.Kernel.senderFrameDecode", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointSendDualWithCapsOnCore",
      callee := "SeLe4n.Kernel.receiverCapTarget?", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointSendDualWithCapsOnCore",
      callee := "SeLe4n.Kernel.sendCapRequest", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.faultDeliverOnCore",
      callee := "SeLe4n.Kernel.endpointCallCrossCoreDispatch", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.faultDeliverOnCore",
      callee := "SeLe4n.Kernel.resolveFaultHandler", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.faultEntry",
      callee := "ST.Prim.Ref.set", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.faultEntry",
      callee := "ST.Prim.Ref.take", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.faultReplyOnCore._redArg",
      callee := "SeLe4n.Kernel.endpointReplyCrossCoreDispatch._redArg", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.finaliseDestroyedCapabilities",
      callee := "SeLe4n.Kernel.detachPageTablesState", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.finaliseReplyImpl",
      callee := "SeLe4n.Kernel.returnUnheldSchedContextResolved", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.finaliseReplyImpl",
      callee := "SeLe4n.Kernel.severUnheldSchedContextResolved", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.finaliseSchedContext",
      callee := "SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.finaliseThread.spec_0", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.finaliseThread",
      callee := "SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.finaliseThread.spec_0", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.fpAccessEntry",
      callee := "ST.Prim.Ref.set", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.fpAccessEntry",
      callee := "ST.Prim.Ref.take", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.handleInterruptOnCore",
      callee := "SeLe4n.Kernel.endpointQueueRemoveDual", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.handleInterruptOnCore",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.handleRescheduleSgiOnCore",
      callee := "SeLe4n.Kernel.chooseThreadEffectiveOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.handleRescheduleSgiOnCore",
      callee := "SeLe4n.Kernel.switchToThreadOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.interruptEntry",
      callee := "ST.Prim.Ref.set", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.interruptEntry",
      callee := "ST.Prim.Ref.take", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.interruptSignalGeneral",
      callee := "SeLe4n.Kernel.endpointQueueRemoveDual", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.interruptSignalGeneral",
      callee := "SeLe4n.Model.storeObjectImpl", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferValidation.setIPCBufferFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.Lifecycle.Suspend.restartThreadOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.Lifecycle.Suspend.suspendThreadOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.SchedContext.PriorityManagement.setPriorityOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.SchedContextOps.schedContextUnbindAllOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.SchedContextOps.schedContextUnbindThreadObjectOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.SchedContextOps.schedContextYieldToOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.dispatchInvocationBy", count := 21 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.lookupServiceChecked", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.notificationFlowGate", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.schedContextBindLabelAdmits", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.schedContextBindNotificationLabelAdmits", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.schedContextConsumedOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.serviceEndpointReadAdmitted", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.serviceEndpointWriteAdmitted", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.setThreadCpuAffinityWithMigration", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.unmapPageStateInPlace", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.lookupExtraCaps",
      callee := "SeLe4n.Kernel.senderExtraCapAddrs", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.markReschedulePendingWhere",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedCrossCoreDispatch",
      callee := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Kernel.endpointQueueRemoveDual", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Kernel.storeSignalPending", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Kernel.storeSignalWoken", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Model.SystemState.withObjectStored", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.notificationWaitOnCoreImpl",
      callee := "SeLe4n.Model.storeObjectImpl", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Kernel.SchedContextOps.schedControlConfigure", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Kernel.cspaceCopyChecked", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Kernel.resolveCNodeOpSlotsImpl", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Kernel.serviceEndpointWriteAdmitted", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 14 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.SchedContextOps.schedControlConfigure", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.cspaceCopyChecked", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.cspaceMintChecked", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.resolveCNodeOpSlotsImpl", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.serviceEndpointWriteAdmitted", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "«a closure»", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "ST.Prim.Ref.set", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "ST.Prim.Ref.take", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "ST.Prim.Ref.set", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "ST.Prim.Ref.take", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.performCallCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performCallCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performCallNoLinkTakeCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performCallNoLinkTakeCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performCallNoReplyCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performCallNoReplyCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performCallTakeCapsDelivered._redArg",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performCallTakeCapsDeliveredLong._redArg",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performFaultAnswerLong",
      callee := "SeLe4n.Kernel.faultReplyWordLong", count := 13 }
  , { kind := "state", caller := "SeLe4n.Kernel.performFaultAnswerLongW",
      callee := "SeLe4n.Kernel.faultReplyWordLongW", count := 13 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyCapsDelivered._redArg",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyCapsDeliveredLong._redArg",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyDonatedCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyDonatedCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyRecvArmCallTakeCapsLegs._redArg",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyRecvArmCallTakeCapsLegsLong._redArg",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyRecvArmCallTakeCapsLegsLong._redArg",
      callee := "SeLe4n.Kernel.overflowRegsFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyRecvArmCallTakeLegsLong._redArg",
      callee := "SeLe4n.Kernel.overflowRegsFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyRecvArmCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyRecvArmCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyRecvArmTakeCapsLegs",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyRecvArmTakeCapsLegsLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyUnheldCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyUnheldCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyUnlinkedCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performReplyUnlinkedCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performSendCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performSendCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performTakeCapsDelivered",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.performTakeCapsDeliveredLong",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.receiveArmHolderCode",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked", count := 25 }
  , { kind := "state", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.notificationFlowGate", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.receiveArmHolderCode", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.receiveSlot?",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyDonatedAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyDonatedFaultAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyHeldAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "«a closure»", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvAfterReplyLegCode",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.notificationFlowGate", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.notificationWaitCrossCoreDispatchChecked", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.overflowRegsFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.receiverCapTarget?", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.replyCapRequest", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.replyRecvAfterReplyLegCode", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.replyRecvReceiveEndpoint", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.replyTransferOnCoreChecked", count := 4 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvAnsweringCallerCode",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvCallTakeAnswer._redArg",
      callee := "SeLe4n.Kernel.replyRecvCallTakeReplyInert", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvCallTakeReplyInert",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongCallTakeAdmits",
      callee := "SeLe4n.Kernel.replyRecvCallTakeReplyInert", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongCallTakeAnswer._redArg",
      callee := "SeLe4n.Kernel.replyRecvCallTakeReplyInert", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRendezvousR",
      callee := "SeLe4n.Kernel.overflowRegsFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 8 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked", count := 25 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.endpointReplyLongGeneralKeepingR", count := 148 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.notificationFlowGate", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyAnswerLong._redArg", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyDonatedAnswerLong", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyUnheldAnswerLong", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyUnlinkedAnswerLong", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyCapsDeliveredLong._redArg", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyDeliveredLong._redArg", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyDonatedCapsDeliveredLong", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnheldCapsDeliveredLong", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnlinkedCapsDeliveredLong", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.receiveArmHolderCode", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.receiveSlotEndpointRefused", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvAnsweringCallerCode", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvLongCallTakeAdmits", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvReplyAnswers", count := 4 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvReplyAnswers",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 12 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked", count := 25 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.endpointReplyCheckedArmRegsKeepingR", count := 60 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.notificationFlowGate", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyAnswer._redArg", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyDonatedAnswer", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyUnheldAnswer", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyUnlinkedAnswer", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyCapsDelivered._redArg", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyDelivered._redArg", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyDonatedCapsDelivered", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyDonatedDelivered", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyHeldDelivered._redArg", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRendezvousRegs._redArg", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnheldCapsDelivered", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnheldDelivered", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnlinkedCapsDelivered", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnlinkedDelivered", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.receiveArmHolderCode", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.receiveSlotEndpointRefused", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyDonatedAdmits", count := 4 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyDonatedFaultAdmits", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyHeldAdmits", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvAnsweringCallerCode", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvReplyAnswers", count := 4 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvShortCallTakeAdmits", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyUnheldAdmits", count := 4 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyUnheldFaultAdmits", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyUnlinkedAdmits", count := 4 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyUnlinkedFaultAdmits", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedRefusalAtW",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedRefusalAtW",
      callee := "SeLe4n.Kernel.replyRecvReplyAnswers", count := 4 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedRefusalFlow",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedRefusalFlow",
      callee := "SeLe4n.Kernel.replyRecvAnsweringCallerCode", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedRefusalFlow",
      callee := "SeLe4n.Kernel.replyRecvReplyAnswers", count := 4 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedRefusalL",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedRefusalL",
      callee := "SeLe4n.Kernel.replyRecvReplyAnswers", count := 4 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvShortCallTakeAdmits",
      callee := "SeLe4n.Kernel.replyRecvCallTakeReplyInert", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvTransferOnCoreR",
      callee := "SeLe4n.Kernel.receiverCapTarget?", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvTransferOnCoreR",
      callee := "SeLe4n.Kernel.replyCapRequest", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 6 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.replyDonatedAdmits", count := 4 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.replyDonatedFaultAdmits", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.replyHeldAdmits", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.replyUnheldAdmits", count := 4 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.replyUnheldFaultAdmits", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.replyUnlinkedAdmits", count := 4 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.replyUnlinkedFaultAdmits", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyTransferCaps",
      callee := "SeLe4n.Kernel.replyCapRequest", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyTransferOnCoreChecked",
      callee := "SeLe4n.Kernel.endpointReplyCrossCoreDispatchChecked", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyUnheldAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyUnheldFaultAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyUnlinkedAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyUnlinkedFaultAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.requeueOutgoingOnCore",
      callee := "SeLe4n.Kernel.saveOutgoingContextOnCoreImpl", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.resolveSetSpace",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.returnDonatedSchedContext",
      callee := "SeLe4n.Kernel.markKeyChangeFrom", count := 4 }
  , { kind := "state", caller := "SeLe4n.Kernel.returnDonatedSchedContext",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.returnUnheldSchedContext",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.schedContextBindNotificationLabelAdmits",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.sendLongRoutedArm",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.sendLongRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.sendRoutedArm",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.sendRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.senderFrameCapRequest",
      callee := "SeLe4n.Kernel.blockedSenderDecode", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.shortArgsRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.endpointQueueRemoveDual", count := 44 }
  , { kind := "state", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.notificationFlowGate", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Model.storeObjectImpl", count := 44 }
  , { kind := "state", caller := "SeLe4n.Kernel.startInitialThreadOnCore",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.startInitialThreadOnCore.spec_0", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "ST.Prim.Ref.set", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "ST.Prim.Ref.take", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.auditedRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.callLongRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.callRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.invocationRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.isInsecureDefaultContext", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.overflowOneRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.overflowedRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.receiveRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.replyLongRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.replyRecvLongRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.replyRecvRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.replyRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.sendLongRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.sendRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.signalRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.transferringRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.waitRoutedArm", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Platform.FFI.syscallCapFaultOfW", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.syscallOperandLookup",
      callee := "SeLe4n.Kernel.callerExtraCapsFault?", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.timeoutBlockedThreadStep",
      callee := "SeLe4n.Kernel.timeoutThread", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.timeoutThread",
      callee := "SeLe4n.Kernel.abortPendingIpcOnEndpoint", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.Architecture.IpcBufferRead.syncedWordFromW", count := 12 }
  , { kind := "state", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.endpointFlowGate", count := 18 }
  , { kind := "state", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "ST.Prim.Ref.set", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "ST.Prim.Ref.take", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.unmapLivePagesState",
      callee := "SeLe4n.Kernel.mappedPageLive", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.unmapPageState",
      callee := "SeLe4n.Kernel.Architecture.unmapIcacheOperand", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.verifiesDeclaredSeparation",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.vspaceMapFromFrameCap",
      callee := "SeLe4n.Kernel.resolveVSpaceMapFrame", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.vspaceMapOrRemapFromFrameCap",
      callee := "SeLe4n.Kernel.resolveVSpaceMapFrame", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Kernel.extraCapsFailFrom", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Kernel.notificationFlowGate", count := 1 }
  , { kind := "state", caller := "SeLe4n.Platform.Exerciser.bootAndInitialiseOrHalt._at_.SeLe4n.Platform.QemuVirt.bootAndInitialiseQemuVirtExerciserFromDtbOrHalt.spec_0",
      callee := "SeLe4n.Kernel.notificationLabelsCoherent", count := 1 }
  , { kind := "state", caller := "SeLe4n.Platform.Exerciser.bootAndInitialiseOrHalt._at_.SeLe4n.Platform.RPi5.bootAndInitialiseRPi5ExerciserFromDtbOrHalt.spec_0",
      callee := "SeLe4n.Kernel.notificationLabelsCoherent", count := 1 }
  , { kind := "state", caller := "SeLe4n.Platform.Exerciser.initialObjects",
      callee := "_private.SeLe4n.Platform.Exerciser.Deployment.0.SeLe4n.Platform.Exerciser.vspaceEntry", count := 1 }
  , { kind := "state", caller := "SeLe4n.Platform.FFI.bootAndInitialiseRPi5",
      callee := "SeLe4n.Kernel.notificationLabelsCoherent", count := 1 }
  , { kind := "state", caller := "SeLe4n.Platform.FFI.bootAndInitialiseRPi5",
      callee := "SeLe4n.Platform.FFI.initialiseKernelState", count := 1 }
  , { kind := "state", caller := "SeLe4n.Platform.FFI.getKernelLabelingContext",
      callee := "ST.Prim.Ref.get", count := 1 }
  , { kind := "state", caller := "SeLe4n.Platform.FFI.getKernelState",
      callee := "ST.Prim.Ref.get", count := 1 }
  , { kind := "state", caller := "SeLe4n.Platform.FFI.initialiseKernelLabelingContext",
      callee := "ST.Prim.Ref.set", count := 1 }
  , { kind := "state", caller := "SeLe4n.Platform.FFI.initialiseKernelState",
      callee := "ST.Prim.Ref.set", count := 1 }
  , { kind := "state", caller := "SeLe4n.Platform.FFI.syscallCapFaultOfW",
      callee := "SeLe4n.Kernel.Architecture.RegisterDecode.mergeOverflowWords", count := 1 }
  , { kind := "state", caller := "SeLe4n.Platform.FFI.syscallCapFaultOfW",
      callee := "SeLe4n.Kernel.receiveReplyFault?", count := 1 }
  , { kind := "state", caller := "SeLe4n.Platform.QemuVirt.bootAndInitialiseQemuVirt",
      callee := "SeLe4n.Kernel.notificationLabelsCoherent", count := 1 }
  , { kind := "state", caller := "SeLe4n.Platform.QemuVirt.bootAndInitialiseQemuVirt",
      callee := "SeLe4n.Platform.FFI.initialiseKernelState", count := 1 }
  , { kind := "state", caller := "SeLe4n.rangeReadsZero",
      callee := "«a closure»", count := 1 }
  , { kind := "state", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.notificationLabelsCoherent.spec_0",
      callee := "SeLe4n.Kernel.notificationFlowGate", count := 6 }
  , { kind := "state", caller := "_private.SeLe4n.Platform.DeviceTree.0.SeLe4n.Platform.extractPeripheralsWalk",
      callee := "SeLe4n.Platform.FdtAddressContext.forChildren", count := 1 }
  , { kind := "state", caller := "_private.SeLe4n.Platform.DeviceTree.0.SeLe4n.Platform.extractPeripheralsWalk",
      callee := "_private.SeLe4n.Platform.DeviceTree.0.SeLe4n.Platform.classifyPeripheralNode", count := 1 } ]
end SeLe4n.Testing.StateHoldPins
