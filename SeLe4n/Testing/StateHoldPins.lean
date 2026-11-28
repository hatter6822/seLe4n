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
the entry state after a write, fields held across a write) and the boot.
-/

namespace SeLe4n.Testing.StateHoldPins
open SeLe4n.Testing.StateHoldAnalysis

/-- 419 holds in 113 entries. -/
def pinnedHolds : Array PinnedHold := #[
  { kind := "field", caller := "SeLe4n.Kernel.declassifyGeneralR",
      callee := "SeLe4n.Kernel.originateWindow", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.declassifyPerform",
      callee := "SeLe4n.Kernel.originateWindow", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.declassifySignalBoundPerform",
      callee := "SeLe4n.Kernel.seedWordsFrom._at_.SeLe4n.Kernel.declassifySignalBoundPerform.spec_1", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.declassifySignalStoredPerform",
      callee := "SeLe4n.Kernel.seedWordsFrom._at_.SeLe4n.Kernel.declassifySignalStoredPerform.spec_1", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.declassifySignalWokenPerform",
      callee := "SeLe4n.Kernel.seedWordsFrom._at_.SeLe4n.Kernel.declassifySignalWokenPerform.spec_1", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.fpAccessEntry",
      callee := "SeLe4n.Kernel.PriorityInheritance.settleResidencyOnCoreImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.interruptEntry",
      callee := "SeLe4n.Kernel.Architecture.clearPhysicalWrites", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "SeLe4n.Kernel.Architecture.clearPhysicalWrites", count := 1 }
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
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 2 }
  , { kind := "state", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.SchedContextOps.schedControlConfigure", count := 1 }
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
