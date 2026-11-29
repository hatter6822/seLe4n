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
Kinds: `state` (the state passed while kept live), `field` (a field kept live
while its parent is passed, or a field passed while its parent stays live),
`alias` (a value a callee returned as an alias passed while the original
stays live), `capture` (a closure built over the state).
-/

namespace SeLe4n.Testing.StateHoldPins
open SeLe4n.Testing.StateHoldAnalysis

/-- 1381 holds in 587 entries. -/
def pinnedHolds : Array PinnedHold := #[
  { kind := "alias", caller := "Array.extract.loop._redArg",
      callee := "Array.extract.loop._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.withIcacheBroadcast",
      callee := "SeLe4n.Kernel.Architecture.recordIcacheMaintenance", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.withIcacheBroadcast",
      callee := "SeLe4n.Kernel.Architecture.vspaceUnmapPageWithShootdownPerCore._boxed", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore",
      callee := "ST.Prim.Ref.set", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore",
      callee := "SeLe4n.Kernel.Architecture.fpReleaseOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.eraseAt._redArg",
      callee := "SeLe4n.Kernel.RobinHood.backshiftLoopImpl._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertCell._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_1.spec_3._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.backshiftLoopImpl._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.backshiftLoopImpl._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHEntry.shiftedBack._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_1.spec_4.spec_7._redArg",
      callee := "Array.set", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_0.spec_2.spec_4._redArg",
      callee := "Array.set", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0.spec_0.spec_3.spec_8._redArg",
      callee := "Array.set", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_1.spec_3.spec_8.spec_14._redArg",
      callee := "Array.set", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore",
      callee := "SeLe4n.Kernel.PriorityInheritance.repropagateFromWaiter", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore",
      callee := "SeLe4n.Kernel.SchedContext.PriorityManagement.migrateRunQueueBucketOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore",
      callee := "SeLe4n.Kernel.markKeyChangeParts", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextConfigure",
      callee := "SeLe4n.Kernel.SchedContextOps.configureResumeBound", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextConfigure",
      callee := "SeLe4n.Kernel.markCandidacyGainFor", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextConfigure",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextUnbind",
      callee := "SeLe4n.Kernel.SchedContextOps.schedContextUnbindQueueStage", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextUnbind",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyCallDonationOnCore",
      callee := "SeLe4n.Kernel.callDonationSchedContext?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyReplyDonationOnCore",
      callee := "SeLe4n.Kernel.descheduleAtPlacement", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyReplyDonationOnCore",
      callee := "SeLe4n.Kernel.descheduleKeepingCurrentOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.completeShootdownRounds",
      callee := "ST.Prim.Ref.set", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.completeShootdownRounds",
      callee := "SeLe4n.Kernel.Architecture.shootdownCatchUpPerCoreInWindow", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.donateSchedContext",
      callee := "SeLe4n.Kernel.markKeyChangeFrom", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointCallOnCore",
      callee := "SeLe4n.Model.SystemState.linkReplyWaiterImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointQueueRemove",
      callee := "SeLe4n.Model.queueUnlinkSuccessorImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Kernel.endpointQueueEnqueue", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked", count := 25 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultDeliverOnCore",
      callee := "SeLe4n.Kernel.faultSuspendOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultDeliverOnCore",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.recordPendingFault.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultEntry",
      callee := "SeLe4n.Kernel.Architecture.saveCapturedTrapFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultEntry",
      callee := "SeLe4n.Kernel.PriorityInheritance.dispatchVacatedCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultEntry",
      callee := "SeLe4n.Kernel.faultDeliverCheckedWords", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultEntry",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.writeFaultWordsToTcb.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseDestroyedCapabilities",
      callee := "SeLe4n.Kernel.orphanedTableMappings", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseSchedContext",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseSchedContext",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseThread",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseThread",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.fpAccessEntry",
      callee := "ST.Prim.Ref.set", count := 1 }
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
      callee := "SeLe4n.Kernel.maybeDonateSchedContextFast", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.handleRescheduleSgiOnCore",
      callee := "SeLe4n.Kernel.dropCurrentOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.handleRescheduleSgiOnCore",
      callee := "SeLe4n.Model.SystemState.clearReschedulePendingOnCore", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptEntry",
      callee := "ST.Prim.Ref.set", count := 1 }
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
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.PriorityInheritance.repropagateFromWaiter", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.SchedContext.PriorityManagement.migrateRunQueueBucketOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.SchedContextOps.schedContextUnbindQueueStage", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.markCandidacyGainFor", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.markKeyChangeParts", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.retireFinalObject", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_8", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_3", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.maybeReturnSchedContext.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedCrossCoreDispatch",
      callee := "SeLe4n.Kernel.donateToSignalled", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationWaitArmGeneralR",
      callee := "SeLe4n.Kernel.maybeDonateSchedContextFast", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Kernel.markCandidacyGainFor", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Model.SystemState.releasePlaceImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.overflowOneRoutedArm.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.markCandidacyGainFor", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Model.SystemState.releasePlaceImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.overflowOneRoutedArm.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "ST.Prim.Ref.set", count := 1 }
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
      callee := "SeLe4n.Kernel.Architecture.saveCapturedTrapFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.decrementDomainTimeOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.requeueOutgoingOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.tickClockedState", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Kernel.timerTickOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Model.SystemState.joinTaintScalarsAt", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongCallTakeAnswer._redArg",
      callee := "SeLe4n.Kernel.performReplyRecvArmCallTakeCapsLegsLong._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnDonatedSchedContext",
      callee := "SeLe4n.Kernel.markKeyChangeFrom", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 88 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.maybeDonateSchedContextFast", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.Architecture.saveCapturedSyscallFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.activateThreadOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.handleRescheduleOnCoreState", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Model.SystemState.pushEntryReport", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallOperandLookup",
      callee := "SeLe4n.Kernel.callerExtraCapsFault?", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.timeoutThread",
      callee := "SeLe4n.Kernel.PriorityInheritance.revertPriorityInheritance", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Kernel.Architecture.saveCapturedSyscallFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Kernel.PriorityInheritance.dispatchVacatedCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Kernel.faultDeliverCheckedWords", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.writeFaultWordsToTcb.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Kernel.maybeDonateSchedContextFast", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Kernel.maybeReturnSchedContextFast", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReplyRecvCheckedArmGeneralR.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0",
      callee := "SeLe4n.Model.Capability.overwriteIrqHandler", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0",
      callee := "SeLe4n.Model.Capability.overwriteObject", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1",
      callee := "Array.pop", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1",
      callee := "SeLe4n.Kernel.epochCellOver", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4",
      callee := "Array.pop", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4",
      callee := "SeLe4n.Kernel.mappingCellOver", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.bootFromPlatformCheckedStartedFor",
      callee := "SeLe4n.Platform.Boot.installRootServer", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.bootFromPlatformCheckedStartedFor",
      callee := "SeLe4n.Platform.Boot.linkBootCapabilities", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Array.append.spec_0._redArg",
      callee := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Array.append.spec_0._redArg", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_2.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_1._redArg", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_1.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_0._redArg", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0.spec_1.spec_5._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0.spec_0._redArg", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.SeLe4n.Kernel.RobinHood.RHTable.resize._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_1.spec_4.spec_10._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_1.spec_3._redArg", count := 1 }
  , { kind := "alias", caller := "_private.SeLe4n.Platform.DeviceTree.0.SeLe4n.Platform.extractPeripheralsWalk",
      callee := "_private.SeLe4n.Platform.DeviceTree.0.SeLe4n.Platform.extractPeripheralsWalk", count := 1 }
  , { kind := "alias", caller := "_private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.Raw₀.expand.go._at_.Std.DHashMap.Internal.Raw₀.expand._at_.Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1.spec_2.spec_3._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "_private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.Raw₀.expand.go._at_.Std.DHashMap.Internal.Raw₀.expand._at_.Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1.spec_2.spec_3._redArg",
      callee := "Std.DHashMap.Internal.AssocList.foldlM._at_._private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.Raw₀.expand.go._at_.Std.DHashMap.Internal.Raw₀.expand._at_.Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1.spec_2.spec_3.spec_4._redArg", count := 1 }
  , { kind := "field", caller := "List.zipWith._at_.List.zip.spec_0._redArg",
      callee := "List.zipWith._at_.List.zip.spec_0._redArg", count := 3 }
  , { kind := "field", caller := "SeLe4n.Kernel.Architecture.tlbPushWalked",
      callee := "SeLe4n.Kernel.Architecture.setTlbSpareOnCore", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.Architecture.tlbPushWalked",
      callee := "SeLe4n.Kernel.Architecture.tlbEntryOverwrite", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.Architecture.vspaceUnifyInstructionPage",
      callee := "SeLe4n.Kernel.Architecture.recordIcacheMaintenance", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.Architecture.vspaceUnmapPageWithShootdownPerCore",
      callee := "SeLe4n.Kernel.Architecture.tlbRetireOpsOnCore", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.Architecture.withIcacheBroadcast",
      callee := "SeLe4n.Kernel.Architecture.icInvalidateBroadcast", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.AuditRing.recordEventSlots",
      callee := "SeLe4n.Kernel.DeclassificationActor.overwrite", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.AuditRing.recordEventSlots",
      callee := "SeLe4n.Kernel.TaintWords.overwrite", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.eraseAt._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_1.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Kernel.registerInterface.spec_1.spec_1.spec_4.spec_7._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_0.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0.spec_0.spec_2.spec_4._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0.spec_0.spec_3._redArg",
      callee := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0.spec_0.spec_3.spec_8._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_1.spec_3.spec_8._redArg",
      callee := "SeLe4n.Kernel.RobinHood.insertCellLoop._at_.SeLe4n.Kernel.RobinHood.RHTable.insertAbsentCell._at_.SeLe4n.Kernel.RobinHood.RHTable.insertNoResizeImpl._at_.SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_1.spec_3.spec_8.spec_14._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.performCallDelivered.spec_0",
      callee := "SeLe4n.RegisterFile.stageDeliveredWords", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.joinTaintScalarsAt.spec_0",
      callee := "SeLe4n.Model.KernelObject.joinTaintScalars", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.Architecture.saveCapturedFrameImpl.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.Architecture.saveCapturedFrameImpl.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlocking.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlocking.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlocking.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlocking.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.bindNotificationSchedLink.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.bindNotificationSchedLink.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.clearServiceRecordImpl.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.clearServiceRecordImpl.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3.spec_6._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4.spec_8._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4.spec_8._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceMintPerformAt.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_3.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_3.spec_6._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_4.spec_8._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_4.spec_8._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.enqueueRunnableOnCoreImpl.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.enqueueRunnableOnCoreImpl.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.irqHandlerSetNotificationPerform._lam_5", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_3.spec_6._redArg",
      callee := "SeLe4n.Kernel.irqHandlerSetNotificationPerform._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_4.spec_8._redArg",
      callee := "SeLe4n.Kernel.irqHandlerSetNotificationPerform._lam_6", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_5.spec_10._redArg",
      callee := "SeLe4n.Kernel.irqHandlerSetNotificationPerform._lam_7", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.modifyTcbOpt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.modifyTcbOpt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcState.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcState.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcStateAndMessage.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcStateAndMessage.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbNtfnLinks.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbNtfnLinks.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbQueueLinks.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbQueueLinks.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbReceiveComplete.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbReceiveComplete.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalBoundWoken.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalBoundWoken.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalWoken.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalWoken.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performReceiveDelivered.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performReceiveDelivered.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performSignalBoundDelivered.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performSignalBoundDelivered.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performSignalBoundDelivered.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performSignalBoundDelivered.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performSignalWoken.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performSignalWoken.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.registerServicePerformImpl.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.registerServicePerformImpl.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.spendBudgetWrite.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.spendBudgetWrite.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeBindNotificationImpl.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeBindNotificationImpl.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeCallRendezvous.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeCallRendezvous.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeNotificationBlockedCancelled.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeNotificationBlockedCancelled.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeReceiveBlock.spec_4.spec_7._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeReceiveBlock.spec_4.spec_7._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSendBlock.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSendBlock.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSendRendezvous.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSendRendezvous.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSignalPending.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSignalPending.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSignalWoken.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSignalWoken.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeWaitBlocked.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeWaitBlocked.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeWaitConsumed.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeWaitConsumed.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickBudgetOnCore.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickBudgetOnCore.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickOnCore.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickOnCore.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickOnCore.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickOnCore.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.unbindMaybeNotification.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.unbindMaybeNotification.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_3.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_3.spec_6._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkSpliceNode.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkSpliceNode.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkSpliceRun.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkSpliceRun.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_3.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_3.spec_6._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_4.spec_8._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_4.spec_8._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_5.spec_10._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_5.spec_10._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceCopy.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceCopy.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceCopyPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceCopyPerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceDeleteSlot.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceDeleteSlot.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMint.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMint.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMintPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMintPerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMintPerformAt.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMintPerformAt.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMovePerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMovePerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.ipcUnwrapCapsLoop.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.ipcUnwrapCapsLoop.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0.spec_0.spec_1._redArg._lam_0",
      callee := "SeLe4n.Model.Capability.overwriteIrqHandler", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.mintReplyCapPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.mintReplyCapPerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0.spec_0.spec_1._redArg._lam_0",
      callee := "SeLe4n.Model.Capability.overwriteObject", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformWords.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformWords.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceMapFromFrameCap.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceMapFromFrameCap.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_3.spec_6.spec_9._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_3.spec_6.spec_9._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceUnmapFrameCap.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceUnmapFrameCap.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceUnmapFrameCapPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceUnmapFrameCapPerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeFrameWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_2.spec_4.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeFrameWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_2.spec_4.spec_6._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storePageTableWith._at_.SeLe4n.Kernel.pageTableMapPerformCells.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storePageTableWith._at_.SeLe4n.Kernel.pageTableMapPerformCells.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storePageTableWith._at_.SeLe4n.Kernel.pageTableUnmapPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storePageTableWith._at_.SeLe4n.Kernel.pageTableUnmapPerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_2.spec_4.spec_7._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_2.spec_4.spec_7._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_3.spec_6.spec_10._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_3.spec_6.spec_10._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_4.spec_8.spec_13._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_4.spec_8.spec_13._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_5.spec_10.spec_16._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_5.spec_10.spec_16._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_6.spec_12.spec_19._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_6.spec_12.spec_19._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_7.spec_14.spec_22._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_7.spec_14.spec_22._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_8.spec_16.spec_25._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_8.spec_16.spec_25._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.endpointReceiveDual.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.endpointReceiveDual.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeTcbWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeTcbWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeTcbWith._at_.SeLe4n.Kernel.threadSlotCleared.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeTcbWith._at_.SeLe4n.Kernel.threadSlotCleared.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.reparentChildren.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.reparentChildren.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.retireRecordedObject.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.retireRecordedObject.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.untypedRetypePerformWords.spec_2.spec_4.spec_7._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.untypedRetypePerformWords.spec_2.spec_4.spec_7._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.detachTableAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.detachTableAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.pageTableMapPerformCells.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.pageTableMapPerformCells.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.pageTableUnmapPerformCells.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.pageTableUnmapPerformCells.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1.spec_2.spec_3._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1.spec_2.spec_3._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4.spec_8.spec_12._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4.spec_8.spec_12._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceUnmapPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceUnmapPerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.cutHeadFrameKeepingContext.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.cutHeadFrameKeepingContext.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.resumeContext.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.resumeContext.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.bindNotificationSchedLink.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.bindNotificationSchedLink.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.cancelYieldTo.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.cancelYieldTo.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_2.spec_4.spec_7._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_2.spec_4.spec_7._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.finaliseThread.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.finaliseThread.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_2.spec_4.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_2.spec_4.spec_6._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_4.spec_8.spec_12._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_4.spec_8.spec_12._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.keepDonatedSchedContextInPlace.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.keepDonatedSchedContextInPlace.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.maybeDonateSchedContext.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.maybeDonateSchedContext.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.maybeReturnSchedContext.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.maybeReturnSchedContext.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.overflowOneRoutedArm.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.overflowOneRoutedArm.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.refillSchedContext.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.refillSchedContext.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.schedContextUnbindReply.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.schedContextUnbindReply.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.setConsumed.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.setConsumed.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.setYieldLink.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.setYieldLink.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.unbindSchedContextNotification.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.unbindSchedContextNotification.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.IpcBufferValidation.setIPCBufferFrom.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.IpcBufferValidation.setIPCBufferFrom.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.saveCapturedFrameImpl.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.saveCapturedFrameImpl.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.stageCallerReturnWords.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.stageCallerReturnWords.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeCallReturnWord.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeCallReturnWord.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeDeliveredFrameToTcb.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeDeliveredFrameToTcb.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeFpContextToTcb.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeFpContextToTcb.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeReturnFrameToTcb.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeReturnFrameToTcb.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.clearPendingState.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.clearPendingState.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.cutHeadFrameKeepingContext.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.cutHeadFrameKeepingContext.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.restartThreadOnCore.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.restartThreadOnCore.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.restoreToReadyStaging.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.restoreToReadyStaging.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.resumeReadyMidStateImpl.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.resumeReadyMidStateImpl.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.suspendThreadOnCore.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.suspendThreadOnCore.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.PriorityInheritance.updatePipBoostOnCoreImpl.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.PriorityInheritance.updatePipBoostOnCoreImpl.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContextOps.schedContextBind.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContextOps.schedContextBind.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContextOps.schedContextUnbind.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContextOps.schedContextUnbind.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.auditReadPerform.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.auditReadPerform.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.cancelBoundDonationOnCore.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.cancelBoundDonationOnCore.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.cancelYieldTo.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.cancelYieldTo.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.clearNtfnLinks.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.clearNtfnLinks.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.detachNtfnHeadCode.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.detachNtfnHeadCode.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.discardPendingFault.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.discardPendingFault.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReceiveDual.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReceiveDual.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReplyRecvCheckedArmGeneralR.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReplyRecvCheckedArmGeneralR.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.faultAbandon.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.faultAbandon.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.faultDeliverCheckedWords.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.faultDeliverCheckedWords.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.faultDeliverHandledWords.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.faultDeliverHandledWords.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.finaliseReplyUnstash.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.finaliseReplyUnstash.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.finaliseThreadSuspend.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.finaliseThreadSuspend.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_1.spec_2.spec_3._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_1.spec_2.spec_3._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_3.spec_6.spec_9._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_3.spec_6.spec_9._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_5.spec_10.spec_15._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_5.spec_10.spec_15._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.maybeReturnSchedContext.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.maybeReturnSchedContext.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.performFaultAnswer.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.performFaultAnswer.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.preemptCurrentOnCoreImpl.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.preemptCurrentOnCoreImpl.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.receiveResolvedArm.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.receiveResolvedArm.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.recordPendingFault.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.recordPendingFault.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.removeFromAllEndpointQueues.spec_1.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.removeFromAllEndpointQueues.spec_1.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.removeFromAllEndpointQueues.spec_2.spec_3.spec_5._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.removeFromAllEndpointQueues.spec_2.spec_3.spec_5._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.retirePendingFaultForResume.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.retirePendingFaultForResume.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.returnDonatedSchedContextInPlace.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.returnDonatedSchedContextInPlace.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.setAffinityPerform.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.setAffinityPerform.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.setConsumed.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.setConsumed.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.setYieldLink.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.setYieldLink.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.startInitialThreadOnCore.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.startInitialThreadOnCore.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeBindNotificationImpl.spec_1.spec_2.spec_3._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeBindNotificationImpl.spec_1.spec_2.spec_3._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallBlock.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallBlock.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_3.spec_6.spec_9._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_3.spec_6.spec_9._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_4.spec_8.spec_12._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_4.spec_8.spec_12._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvousReady.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvousReady.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_1.spec_2.spec_3._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_1.spec_2.spec_3._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_3.spec_6.spec_8._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_3.spec_6.spec_8._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterFaulted.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterFaulted.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_3.spec_6.spec_9._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_3.spec_6.spec_9._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeFaultReplyRendezvous.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeFaultReplyRendezvous.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_2.spec_4.spec_7._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_2.spec_4.spec_7._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_5.spec_9.spec_13._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_5.spec_9.spec_13._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendBlock.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendBlock.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendBlock.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendBlock.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendBlock.spec_3.spec_6.spec_9._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendBlock.spec_3.spec_6.spec_9._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvous.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvous.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvous.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvous.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvous.spec_3.spec_6.spec_9._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvous.spec_3.spec_6.spec_9._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvousReady.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvousReady.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeWaitBlocked.spec_1.spec_2.spec_3._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeWaitBlocked.spec_1.spec_2.spec_3._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeWaitBlocked.spec_2.spec_4.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeWaitBlocked.spec_2.spec_4.spec_6._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeWaitBlocked.spec_3.spec_6.spec_9._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeWaitBlocked.spec_3.spec_6.spec_9._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.threadSpaceCellWritten.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.threadSpaceCellWritten.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.unbindMaybeNotification.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.unbindMaybeNotification.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.unlinkNtfnNeighbours.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.unlinkNtfnNeighbours.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.unlinkNtfnNeighbours.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.unlinkNtfnNeighbours.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.writeFaultWordsToTcb.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.writeFaultWordsToTcb.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Platform.FFI.writeFfiRegistersToTcbImpl.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Platform.FFI.writeFfiRegistersToTcbImpl.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.unshareImpl._redArg",
      callee := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Kernel.RobinHood.RHTable.unshareImpl.spec_0._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.SchedContextOps.schedContextConfigure",
      callee := "SeLe4n.Model.SystemState.releasePlaceImpl", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.SchedContextOps.schedContextUnbind",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContextOps.schedContextUnbind.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.applyCallDonationOnCore",
      callee := "SeLe4n.Kernel.migrateSchedContextReplenishmentImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.applyCallDonationOnCoreR",
      callee := "SeLe4n.Kernel.migrateSchedContextReplenishmentImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.applyReceiveRendezvousHandoffChecked._redArg",
      callee := "SeLe4n.Kernel.applyReceiverPipHandoff._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.applyReplyDonationOnCore",
      callee := "SeLe4n.Kernel.SchedContextOps.settleReturnedContext", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.callLongRoutedArm",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.callRoutedArm.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.callRoutedArm",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.callRoutedArm.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.cleanupPreReceiveDonationMigratedChecked",
      callee := "SeLe4n.Kernel.migrateSchedContextReplenishmentImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.cspaceCopy",
      callee := "SeLe4n.Model.CapDerivationTree.addEdge._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.cspaceDeletePerformAt",
      callee := "SeLe4n.Model.CapDerivationTree.spliceNode._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.cspaceDeleteSlot",
      callee := "SeLe4n.Model.CapDerivationTree.spliceNode._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.cspaceDeleteTeardownAt",
      callee := "SeLe4n.Model.CapDerivationTree.spliceNode._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.cspaceMove",
      callee := "SeLe4n.Model.CapDerivationTree.moveNode._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.declassifySignalStoredPerform",
      callee := "SeLe4n.Kernel.seedWordsFrom._at_.SeLe4n.Kernel.declassifySignalStoredPerform.spec_1", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.donateSchedContext",
      callee := "SeLe4n.Kernel.markKeyChangeFrom", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.donateSchedContextR",
      callee := "SeLe4n.Model.SystemState.withObjectStored", count := 3 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointCallOnCore",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointCallWithCapsOnCore",
      callee := "SeLe4n.Kernel.receiveTransferCaps", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointQueueEnqueue",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbQueueLinks.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointQueueRemove",
      callee := "SeLe4n.Model.queueUnlinkPredecessorImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointQueueRemove",
      callee := "SeLe4n.Model.queueUnlinkSuccessorImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointQueueRemoveDual",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbQueueLinks.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcStateAndMessage.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Model.SystemState.linkReplyWaiterImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked",
      callee := "SeLe4n.Kernel.receiveTransferCaps", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.Architecture.stageDeliveredMessage", count := 25 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReplyCrossCoreDispatch._redArg",
      callee := "SeLe4n.Kernel.PriorityInheritance.propagatePipChainStateWalk", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReplyCrossCoreDispatch._redArg",
      callee := "SeLe4n.Kernel.answeredReplyObject?", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReplyCrossCoreDispatch._redArg",
      callee := "SeLe4n.Kernel.applyReplyDonationOnCore", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReplyCrossCoreDispatch._redArg",
      callee := "SeLe4n.Kernel.recordedReplyServer?", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReplyRecvAnsweringBodyR",
      callee := "SeLe4n.Kernel.applyReceiveLegPipHandoff._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReplyRecvAnsweringBodyR",
      callee := "SeLe4n.Kernel.replyRecvNothingReceived", count := 4 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointSendDualOnCoreImpl",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbReceiveComplete.spec_0", count := 4 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointSendDualWithCapsOnCore",
      callee := "SeLe4n.Kernel.receiveTransferCaps", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.faultDeliverCheckedWords",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.faultReplyOnCore._redArg",
      callee := "SeLe4n.Kernel.faultReplyApplyOnCore", count := 3 }
  , { kind := "field", caller := "SeLe4n.Kernel.finaliseThreadReleaseCores",
      callee := "SeLe4n.MachineState.releaseThreadOnCores", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.handleRescheduleSgiOnCore",
      callee := "SeLe4n.Model.SystemState.clearReschedulePendingOnCore", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.ipcUnwrapCapsLoop",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.ipcUnwrapCapsLoop.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.irqHandlerSetNotification",
      callee := "SeLe4n.Model.CapDerivationTree.spliceNode._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.irqHandlerSetNotificationBindAt",
      callee := "SeLe4n.Model.CapDerivationTree.spliceNode._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.keepDonatedSchedContext",
      callee := "SeLe4n.Kernel.storeDonationHeadPop", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.migrateReplenishmentWrite",
      callee := "SeLe4n.Model.SchedulerState.setReplenishQueueOnCore._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedCrossCoreDispatch",
      callee := "SeLe4n.Kernel.donateToSignalled", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalBoundWoken.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalWoken.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.notificationWaitArmGeneralR",
      callee := "SeLe4n.Kernel.maybeReturnSchedContextFast", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.notificationWaitArmGeneralR",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeReturnFrameToTcb.spec_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.notificationWaitOnCoreImpl",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcState.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.performFaultReceiveNoLinkDelivered",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.performCallDelivered.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.performReceiveCallNoLinkDeliveredLong",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.performCallDelivered.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.performReceiveDeliveredLong",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.performCallDelivered.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.performReplyRecvArmCallTakeCapsLegsLong._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.holdDeliveredBody.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.performReplyRecvArmCallTakeCapsLegsLong._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.performCallDelivered.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.performReplyRecvArmCallTakeLegsLong._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.holdDeliveredBody.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.performReplyRecvArmCallTakeLegsLong._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.performCallDelivered.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.performReplyRecvArmDelivered",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.performCallDelivered.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.performReplyRecvArmTakeCapsLegsLong",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.performCallDelivered.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.performReplyRecvArmTakeLegsLong",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.performCallDelivered.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.performSendDelivered",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.performCallDelivered.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.performSendDeliveredLong",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.performCallDelivered.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.popUnheldReplyHeadR",
      callee := "SeLe4n.Kernel.SchedContextOps.settleReturnedContext", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.performCallDelivered.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvAnsweringReceiveLegR",
      callee := "SeLe4n.Kernel.applyReceiveLegPipHandoff._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvAnsweringReceiveLegR",
      callee := "SeLe4n.Kernel.replyRecvNothingReceived", count := 4 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvLongRendezvousR",
      callee := "SeLe4n.Kernel.Architecture.stageDeliveredMessage", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.receiveSlotEndpointRefused", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvPopDonationR",
      callee := "SeLe4n.Kernel.SchedContextOps.settleReturnedContext", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvPostReceiveDonationR._redArg",
      callee := "SeLe4n.Kernel.PriorityInheritance.propagatePipChainStateWalk", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvRendezvousR",
      callee := "SeLe4n.Kernel.Architecture.stageDeliveredMessage", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.receiveSlotEndpointRefused", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyTransferOnCoreChecked",
      callee := "SeLe4n.Kernel.Architecture.stageDeliveredMessage", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.returnDonatedSchedContext",
      callee := "SeLe4n.Kernel.markKeyChangeFrom", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.returnUnheldSchedContext",
      callee := "SeLe4n.Kernel.markKeyChangeFrom", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.seedWordsFrom._at_.SeLe4n.Kernel.declassifySignalWokenPerform.spec_0",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.dispatchCheckedArmThenDeclassifySignalTaint.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.seedWordsFrom._at_.SeLe4n.Kernel.dispatchCheckedArmThenDeclassifySignalTaint.spec_1",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.dispatchCheckedArmThenDeclassifySignalTaint.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.sendLongRoutedArm",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.sendRoutedArm.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.sendRoutedArm",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.sendRoutedArm.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.setThreadCpuAffinity",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.applyTaintStep.spec_1", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalBoundWoken.spec_0", count := 22 }
  , { kind := "field", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalWoken.spec_0", count := 22 }
  , { kind := "field", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.tickClockedState",
      callee := "SeLe4n.tick", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.timeoutThread",
      callee := "SeLe4n.Model.SystemState.unlinkReplyWaiterImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.timerTickOnCore",
      callee := "SeLe4n.Model.SchedulerState.setLastTimeoutErrorsOnCore", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.transferringRoutedArm.spec_0", count := 6 }
  , { kind := "field", caller := "SeLe4n.Kernel.unmapPageState",
      callee := "SeLe4n.Model.adapterFlushTlbByVAddr", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.untypedRetypePerformCode",
      callee := "SeLe4n.Kernel.Architecture.PhysicalWriteLedger.pushWords._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.untypedRetypePerformCode",
      callee := "SeLe4n.zeroMemoryRangeImpl", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.vspaceMapFromFrameCap",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceMapFromFrameCap.spec_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.vspaceMapPerformAt",
      callee := "SeLe4n.Model.adapterFlushTlbByVAddr", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.vspaceUnmapWritesAt",
      callee := "SeLe4n.Kernel.Architecture.pageRoundQueueOver", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.vspaceUnmapWritesAt",
      callee := "SeLe4n.Kernel.Architecture.postShootdownRoundQueue", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.vspaceUnmapWritesAt",
      callee := "SeLe4n.Model.adapterFlushTlbByVAddr", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.applyTaintStep.spec_1", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.CNode.insertFields",
      callee := "SeLe4n.Model.Capability.overwrite", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.CNode.insertImpl",
      callee := "SeLe4n.Model.Capability.overwrite", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.runEnqueueAdmittedImpl",
      callee := "SeLe4n.Model.SchedulerState.setRunQueueOnCore._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.runEnqueueHeadAdmittedImpl",
      callee := "SeLe4n.Model.SchedulerState.setRunQueueOnCore._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.runRemoveOnCoreImpl",
      callee := "SeLe4n.Model.SchedulerState.setRunQueueOnCore._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0",
      callee := "Array.set", count := 5 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0",
      callee := "SeLe4n.Model.CNode.fillOccOf", count := 4 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0",
      callee := "SeLe4n.Model.Capability.overwriteIrqHandler", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0",
      callee := "Array.set", count := 5 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0",
      callee := "SeLe4n.Model.CNode.fillOccOf", count := 4 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0",
      callee := "SeLe4n.Model.Capability.overwriteObject", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.retireRecordedObject.spec_0",
      callee := "SeLe4n.Kernel.childListAdoptImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.detachTableAt.spec_0",
      callee := "SeLe4n.Kernel.rootWithoutTablesBeneathCell", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.pageTableMapPerformCells.spec_1",
      callee := "List.appendTR._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.pageTableUnmapPerformCells.spec_0",
      callee := "SeLe4n.Kernel.rootWithoutTableCell", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1",
      callee := "Array.pop", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertCell._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_0._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4",
      callee := "Array.pop", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertCell._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_0._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceUnmapPerformAt.spec_0",
      callee := "SeLe4n.Kernel.rootWithoutMappingCells", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootEnableInterruptsOp",
      callee := "SeLe4n.enableInterrupts", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootFromPlatformCheckedStartedFor",
      callee := "SeLe4n.Platform.Boot.installIrqNodes", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreadsFor",
      callee := "List.foldl._at_.SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreads.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "SeLe4n.Model.Capability.namedObject", count := 3 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "SeLe4n.Model.SystemState.linkAppendRoot", count := 2 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "SeLe4n.Platform.Boot.bootLinkSlot._lam_0._boxed", count := 2 }
  , { kind := "field", caller := "Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1._redArg",
      callee := "Array.uset", count := 1 }
  , { kind := "field", caller := "Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1._redArg",
      callee := "Std.DHashMap.Internal.Raw₀.expand._at_.Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1.spec_2._redArg", count := 1 }
  , { kind := "field", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.SystemState.withFreshPerCoreSlots.spec_2",
      callee := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.SystemState.withFreshPerCoreSlots.spec_0", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.Lifecycle.Suspend.resumeThreadOnCore",
      callee := "SeLe4n.Kernel.Lifecycle.Suspend.resumeReadyMidStateImpl", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.Lifecycle.Suspend.returnDonationToCancelledCaller",
      callee := "SeLe4n.Kernel.popHeldReplyHead", count := 1 }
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
  , { kind := "state", caller := "SeLe4n.Kernel.applyCallDonationOnCore",
      callee := "SeLe4n.Kernel.applyCallDonation", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.cancelIpcBlockingMigrated",
      callee := "SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.cancelIpcBlockingReclaimed",
      callee := "SeLe4n.Kernel.cancelIpcBlockingMigrated", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.cspaceCopy",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMint.spec_0", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.cspaceMintWithCdt",
      callee := "SeLe4n.Kernel.cspaceMint", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.declassifySignalGeneralR",
      callee := "SeLe4n.Kernel.notificationSignalDeclassifiedCrossCoreDispatch", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.declassifySignalStoredPerform",
      callee := "SeLe4n.Kernel.endpointQueueRemoveDual", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.declassifySignalStoredPerform",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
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
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Kernel.cleanupPreReceiveDonationMigratedChecked", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Kernel.endpointQueuePopHead", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.receiveReturnSchedContextFast", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReplyCheckedArmGeneralR",
      callee := "SeLe4n.Kernel.replyTransferOnCoreChecked", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointReplyCrossCoreDispatch._redArg",
      callee := "SeLe4n.Kernel.endpointReplyOnCoreChecked._redArg", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointSendCapsGeneralR",
      callee := "SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointSendDualOnCoreImpl",
      callee := "SeLe4n.Kernel.endpointQueueEnqueue", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.endpointSendDualOnCoreImpl",
      callee := "SeLe4n.Kernel.endpointQueuePopHead", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.faultDeliverOnCore",
      callee := "SeLe4n.Kernel.endpointCallCrossCoreDispatch", count := 1 }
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
  , { kind := "state", caller := "SeLe4n.Kernel.handleInterruptOnCore",
      callee := "SeLe4n.Kernel.endpointQueueRemoveDual", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.handleInterruptOnCore",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.handleRescheduleSgiOnCore",
      callee := "SeLe4n.Kernel.switchToThreadOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.interruptSignalGeneral",
      callee := "SeLe4n.Kernel.endpointQueueRemoveDual", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.interruptSignalGeneral",
      callee := "SeLe4n.Model.storeObjectImpl", count := 2 }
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
      callee := "SeLe4n.Kernel.SchedContextOps.schedContextYieldToOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.dispatchInvocationBy", count := 21 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.schedContextConsumedOnCore", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.setThreadCpuAffinityWithMigration", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.unmapPageStateInPlace", count := 1 }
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
      callee := "SeLe4n.Kernel.SchedContextOps.schedControlConfigure", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Kernel.cspaceCopyChecked", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.SchedContextOps.schedControlConfigure", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.cspaceCopyChecked", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.cspaceMintChecked", count := 5 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked", count := 25 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.notificationWaitCrossCoreDispatchChecked", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.replyTransferOnCoreChecked", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked", count := 25 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.endpointReplyLongGeneralKeepingR", count := 74 }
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
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked", count := 25 }
  , { kind := "state", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.endpointReplyCheckedArmRegsKeepingR", count := 30 }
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
  , { kind := "state", caller := "SeLe4n.Kernel.replyTransferOnCoreChecked",
      callee := "SeLe4n.Kernel.endpointReplyCrossCoreDispatchChecked", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.requeueOutgoingOnCore",
      callee := "SeLe4n.Kernel.saveOutgoingContextOnCoreImpl", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.returnDonatedSchedContext",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.returnUnheldSchedContext",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.endpointQueueRemoveDual", count := 44 }
  , { kind := "state", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Model.storeObjectImpl", count := 44 }
  , { kind := "state", caller := "SeLe4n.Kernel.startInitialThreadOnCore",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.startInitialThreadOnCore.spec_0", count := 1 }
  , { kind := "state", caller := "SeLe4n.Kernel.timeoutBlockedThreadStep",
      callee := "SeLe4n.Kernel.timeoutThread", count := 3 }
  , { kind := "state", caller := "SeLe4n.Kernel.timeoutThread",
      callee := "SeLe4n.Kernel.abortPendingIpcOnEndpoint", count := 1 }
  , { kind := "state", caller := "SeLe4n.Platform.FFI.bootAndInitialiseRPi5",
      callee := "SeLe4n.Platform.FFI.initialiseKernelState", count := 1 }
  , { kind := "state", caller := "SeLe4n.Platform.QemuVirt.bootAndInitialiseQemuVirt",
      callee := "SeLe4n.Platform.FFI.initialiseKernelState", count := 1 } ]
end SeLe4n.Testing.StateHoldPins
