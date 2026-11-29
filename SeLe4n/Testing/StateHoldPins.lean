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

/-- 2596 holds in 1223 entries. -/
def pinnedHolds : Array PinnedHold := #[
  { kind := "alias", caller := "Array.extract.loop._redArg",
      callee := "Array.extract.loop._redArg", count := 1 }
  , { kind := "alias", caller := "List.filterTR.loop._at_.SeLe4n.Platform.RPi5.rpi5VariantsCoveredBy.spec_0",
      callee := "SeLe4n.Platform.Boot.machineConfigCovers", count := 2 }
  , { kind := "alias", caller := "List.foldl._at_.SeLe4n.Kernel.Architecture.icBroadcastViews.spec_0",
      callee := "SeLe4n.Kernel.Architecture.applyICacheInvalidation", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.IpcBufferValidation.setIPCBufferOp",
      callee := "SeLe4n.Kernel.lookupSlot", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.enqueueShootdownOrCoalesceDirect",
      callee := "List.appendTR._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.handleTlbShootdownReqOnCorePerCoreInWindowOnce",
      callee := "List.filterTR.loop._at_.SeLe4n.Kernel.Architecture.completeShootdownOnCoreInWindow.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.handleTlbShootdownReqOnCorePerCoreInWindowOnce",
      callee := "List.filterTR.loop._at_.SeLe4n.Kernel.Architecture.drainShootdownsInWindow.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.handleTlbShootdownReqOnCorePerCoreInWindowOnce",
      callee := "SeLe4n.Kernel.Architecture.TlbShootdownState.setPendingOnCore", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.pageTableMap",
      callee := "SeLe4n.Model.PageTableObject.installedAt", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.pageTableMap",
      callee := "SeLe4n.Model.storeObjectImpl", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.pageTableUnmap",
      callee := "SeLe4n.Model.storeObjectImpl", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.postShootdownRoundCoalescingOnce",
      callee := "SeLe4n.Kernel.Architecture.beginShootdownRoundForOnce", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.saveCapturedFrameImpl",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.saveCapturedFrameImpl",
      callee := "SeLe4n.Kernel.Architecture.InFlightContext.snapshotInto", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.stageCallerReturnWords",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.stageCallerReturnWords",
      callee := "SeLe4n.Kernel.Architecture.stageReturnWords", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.stageDeliveredMessage",
      callee := "SeLe4n.Kernel.Architecture.overflowDeliveryWrites", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.tlbDrainPage",
      callee := "SeLe4n.Kernel.Architecture.setTlbOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.tlbPushWalked",
      callee := "SeLe4n.Kernel.Architecture.setTlbSpareOnCore", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.tlbRetireOnCore",
      callee := "SeLe4n.Kernel.Architecture.setTlbOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.vspaceMapPage",
      callee := "SeLe4n.Model.SystemState.recordPhysicalWriteWords._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.vspaceMapPage",
      callee := "SeLe4n.Model.VSpaceRoot.mapPage", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.vspaceUnifyInstructionPage",
      callee := "SeLe4n.Kernel.Architecture.icInvalidateBroadcast", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.vspaceUnifyInstructionPage",
      callee := "SeLe4n.Kernel.Architecture.recordIcacheMaintenance", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.vspaceUnmapPage",
      callee := "SeLe4n.Model.SystemState.recordPhysicalWriteWords._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.vspaceUnmapPage",
      callee := "SeLe4n.Model.VSpaceRoot.unmapPage", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.withIcacheBroadcast",
      callee := "SeLe4n.Kernel.Architecture.recordIcacheMaintenance", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Architecture.withIcacheBroadcast",
      callee := "SeLe4n.Kernel.Architecture.vspaceUnmapPageWithShootdownPerCore._boxed", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.AuditRing.recordEventSlots",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.AuditRing.recordEventSlots",
      callee := "SeLe4n.Kernel.DeclassificationActor.overwrite", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.AuditRing.recordEventSlots",
      callee := "SeLe4n.Kernel.TaintWords.overwrite", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore",
      callee := "ST.Prim.Ref.set", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore",
      callee := "SeLe4n.Kernel.Architecture.fpReleaseOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl",
      callee := "SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_6", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.removeFromAllEndpointQueues.spec_2", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.cutThreadHeadFrameKeepingContext",
      callee := "SeLe4n.Kernel.markCandidacyGainFor", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.cutThreadHeadFrameKeepingContext",
      callee := "SeLe4n.Kernel.markKeyChangeParts", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.cutThreadHeadFrameKeepingContext",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.cutHeadFrameKeepingContext.spec_1", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.resumePerform",
      callee := "SeLe4n.Kernel.Lifecycle.Suspend.resumeReadyMidStateImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.resumePerform",
      callee := "SeLe4n.Kernel.markCandidacyGainFor", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.resumePerform",
      callee := "SeLe4n.Kernel.markKeyChangeParts", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.resumeThreadOnCore",
      callee := "SeLe4n.Kernel.Lifecycle.Suspend.resumeContext", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.resumeThreadOnCore",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.Lifecycle.Suspend.resumeThreadOnCore",
      callee := "SeLe4n.Kernel.markKeyChangeFrom", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.PriorityInheritance.settleResidencyOnCoreImpl",
      callee := "SeLe4n.Kernel.PriorityInheritance.pokeReleasedResident", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.PriorityInheritance.settleResidencyOnCoreImpl",
      callee := "SeLe4n.Kernel.PriorityInheritance.writeResidentCode", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.PriorityInheritance.updatePipBoostOnCoreImpl",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.PriorityInheritance.updatePipBoostOnCoreImpl.spec_0", count := 1 }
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
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.applyTaintStep.spec_1",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.callRoutedArm.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.clearRetiredChildren.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.dispatchCheckedArmThenDeclassifySignalTaint.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.holdDeliveredBody.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.orphanReplyWaiters.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.performCallDelivered.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.performCallDelivered.spec_0",
      callee := "SeLe4n.RegisterFile.stageDeliveredWords", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.performFaultCallBlock.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.recordSendCap.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.sendRoutedArm.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.transferringRoutedArm.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.appendLinkObjects.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.joinTaintScalarsAt.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.joinTaintScalarsAt.spec_0",
      callee := "SeLe4n.Model.KernelObject.joinTaintScalars", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.linkReplyWaiter.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.linkReplyWaiter.spec_1",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.linkReplyWaiter.spec_2",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.prependLinkObjects.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.releaseLinkIn.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.releaseUnlinkOn.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.releaseUnlinkOn.spec_1",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.runAppendLinks.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.runAppendLinks.spec_2",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.runPrependLinks.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.runPrependLinks.spec_2",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.runUnlinkLinks.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.runUnlinkLinks.spec_1",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.runUnlinkLinks.spec_2",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.runUnlinkLinks.spec_3",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.runUnlinkLinks.spec_4",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.unlinkReplyObjects.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.unlinkReplyObjects.spec_1",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.unlinkReplyWaiter.spec_2",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Model.SystemState.unlinkReplyWaiter.spec_3",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.Architecture.saveCapturedFrameImpl.spec_1.spec_2._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.Architecture.saveCapturedFrameImpl.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.Architecture.saveCapturedFrameImpl.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlocking.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlocking.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlocking.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlocking.spec_1.spec_2._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlocking.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlocking.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.bindNotificationSchedLink.spec_1.spec_2._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.bindNotificationSchedLink.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.bindNotificationSchedLink.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.clearServiceRecordImpl.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.clearServiceRecordImpl.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.clearServiceRecordImpl.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_1.spec_2._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3.spec_6._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_3.spec_6._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4.spec_8._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4.spec_8._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4.spec_8._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceMintPerformAt.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceMintPerformAt.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_3.spec_6._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_3.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_3.spec_6._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_4.spec_8._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_4.spec_8._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_4.spec_8._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.enqueueRunnableOnCoreImpl.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.enqueueRunnableOnCoreImpl.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.enqueueRunnableOnCoreImpl.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_1.spec_2._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.irqHandlerSetNotificationPerform._lam_5", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_3.spec_6._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_3.spec_6._redArg",
      callee := "SeLe4n.Kernel.irqHandlerSetNotificationPerform._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_4.spec_8._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_4.spec_8._redArg",
      callee := "SeLe4n.Kernel.irqHandlerSetNotificationPerform._lam_6", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_5.spec_10._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_5.spec_10._redArg",
      callee := "SeLe4n.Kernel.irqHandlerSetNotificationPerform._lam_7", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.modifyTcbOpt.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.modifyTcbOpt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.modifyTcbOpt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcState.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcState.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcState.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcStateAndMessage.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcStateAndMessage.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcStateAndMessage.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbNtfnLinks.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbNtfnLinks.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbNtfnLinks.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbQueueLinks.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbQueueLinks.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbQueueLinks.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbReceiveComplete.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbReceiveComplete.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbReceiveComplete.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalBoundWoken.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalBoundWoken.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalBoundWoken.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalWoken.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalWoken.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbSignalWoken.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performReceiveDelivered.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performReceiveDelivered.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performReceiveDelivered.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performSignalBoundDelivered.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performSignalBoundDelivered.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performSignalBoundDelivered.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performSignalBoundDelivered.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performSignalBoundDelivered.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performSignalBoundDelivered.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performSignalWoken.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performSignalWoken.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.performSignalWoken.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.registerServicePerformImpl.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.registerServicePerformImpl.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.registerServicePerformImpl.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.spendBudgetWrite.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.spendBudgetWrite.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.spendBudgetWrite.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeBindNotificationImpl.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeBindNotificationImpl.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeBindNotificationImpl.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeCallRendezvous.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeCallRendezvous.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeCallRendezvous.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeNotificationBlockedCancelled.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeNotificationBlockedCancelled.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeNotificationBlockedCancelled.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeReceiveBlock.spec_4.spec_7._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeReceiveBlock.spec_4.spec_7._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeReceiveBlock.spec_4.spec_7._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSendBlock.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSendBlock.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSendBlock.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSendRendezvous.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSendRendezvous.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSendRendezvous.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSignalPending.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSignalPending.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSignalPending.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSignalWoken.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSignalWoken.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeSignalWoken.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeWaitBlocked.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeWaitBlocked.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeWaitBlocked.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeWaitConsumed.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeWaitConsumed.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeWaitConsumed.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickBudgetOnCore.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickBudgetOnCore.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickBudgetOnCore.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickOnCore.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickOnCore.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickOnCore.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickOnCore.spec_1.spec_2._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickOnCore.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickOnCore.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.unbindMaybeNotification.spec_1.spec_2._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.unbindMaybeNotification.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.unbindMaybeNotification.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1.spec_2._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_3.spec_6._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_3.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkMoveNode.spec_3.spec_6._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkSpliceNode.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkSpliceNode.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkSpliceNode.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkSpliceRun.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkSpliceRun.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkSpliceRun.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_0.spec_0._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_0.spec_0._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_0.spec_0._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_1.spec_2._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_3.spec_6._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_3.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_3.spec_6._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_4.spec_8._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_4.spec_8._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_4.spec_8._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_5.spec_10._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_5.spec_10._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.linkUnlinkChild.spec_5.spec_10._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceCopy.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceCopy.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceCopy.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceCopyPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceCopyPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceCopyPerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceDeleteSlot.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceDeleteSlot.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceDeleteSlot.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMint.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMint.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMint.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMintPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMintPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMintPerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMintPerformAt.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMintPerformAt.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMintPerformAt.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMovePerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMovePerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMovePerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.ipcUnwrapCapsLoop.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.ipcUnwrapCapsLoop.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.ipcUnwrapCapsLoop.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0.spec_0.spec_1._redArg._lam_0",
      callee := "Array.set", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0.spec_0.spec_1._redArg._lam_0",
      callee := "SeLe4n.Model.Capability.overwriteIrqHandler", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.mintReplyCapPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.mintReplyCapPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.mintReplyCapPerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0.spec_0.spec_1._redArg._lam_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0.spec_0.spec_1._redArg._lam_0",
      callee := "SeLe4n.Model.Capability.overwriteObject", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformWords.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformWords.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformWords.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceMapFromFrameCap.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceMapFromFrameCap.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceMapFromFrameCap.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_3.spec_6.spec_9._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_3.spec_6.spec_9._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_3.spec_6.spec_9._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceUnmapFrameCap.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceUnmapFrameCap.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceUnmapFrameCap.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceUnmapFrameCapPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceUnmapFrameCapPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceUnmapFrameCapPerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeFrameWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_2.spec_4.spec_6._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeFrameWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_2.spec_4.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeFrameWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_2.spec_4.spec_6._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storePageTableWith._at_.SeLe4n.Kernel.pageTableMapPerformCells.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storePageTableWith._at_.SeLe4n.Kernel.pageTableMapPerformCells.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storePageTableWith._at_.SeLe4n.Kernel.pageTableMapPerformCells.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storePageTableWith._at_.SeLe4n.Kernel.pageTableUnmapPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storePageTableWith._at_.SeLe4n.Kernel.pageTableUnmapPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storePageTableWith._at_.SeLe4n.Kernel.pageTableUnmapPerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_2.spec_4.spec_7._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_2.spec_4.spec_7._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_2.spec_4.spec_7._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_3.spec_6.spec_10._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_3.spec_6.spec_10._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_3.spec_6.spec_10._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_4.spec_8.spec_13._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_4.spec_8.spec_13._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_4.spec_8.spec_13._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_5.spec_10.spec_16._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_5.spec_10.spec_16._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_5.spec_10.spec_16._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_6.spec_12.spec_19._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_6.spec_12.spec_19._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_6.spec_12.spec_19._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_7.spec_14.spec_22._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_7.spec_14.spec_22._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_7.spec_14.spec_22._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_8.spec_16.spec_25._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_8.spec_16.spec_25._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_8.spec_16.spec_25._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.endpointReceiveDual.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.endpointReceiveDual.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.endpointReceiveDual.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeTcbWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeTcbWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeTcbWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeTcbWith._at_.SeLe4n.Kernel.threadSlotCleared.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeTcbWith._at_.SeLe4n.Kernel.threadSlotCleared.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeTcbWith._at_.SeLe4n.Kernel.threadSlotCleared.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeTcbWith._at_.SeLe4n.Kernel.threadSlotCleared.spec_0.spec_0.spec_1._redArg._lam_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.reparentChildren.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.reparentChildren.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.reparentChildren.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.retireRecordedObject.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.retireRecordedObject.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.retireRecordedObject.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.untypedRetypePerformWords.spec_2.spec_4.spec_7._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.untypedRetypePerformWords.spec_2.spec_4.spec_7._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeUntypedWith._at_.SeLe4n.Kernel.untypedRetypePerformWords.spec_2.spec_4.spec_7._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.detachTableAt.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.detachTableAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.detachTableAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.pageTableMapPerformCells.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.pageTableMapPerformCells.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.pageTableMapPerformCells.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.pageTableUnmapPerformCells.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.pageTableUnmapPerformCells.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.pageTableUnmapPerformCells.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1.spec_2.spec_3._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1.spec_2.spec_3._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1.spec_2.spec_3._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1.spec_2.spec_3._redArg._lam_0",
      callee := "Array.pop", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1.spec_2.spec_3._redArg._lam_0",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertCell._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_0._redArg", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1.spec_2.spec_3._redArg._lam_0",
      callee := "SeLe4n.Kernel.epochCellOver", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4.spec_8.spec_12._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4.spec_8.spec_12._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4.spec_8.spec_12._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4.spec_8.spec_12._redArg._lam_0",
      callee := "Array.pop", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4.spec_8.spec_12._redArg._lam_0",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertCell._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_0._redArg", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4.spec_8.spec_12._redArg._lam_0",
      callee := "SeLe4n.Kernel.mappingCellOver", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceUnmapPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceUnmapPerformAt.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceUnmapPerformAt.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.cutHeadFrameKeepingContext.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.cutHeadFrameKeepingContext.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.cutHeadFrameKeepingContext.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.resumeContext.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.resumeContext.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.resumeContext.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.bindNotificationSchedLink.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.bindNotificationSchedLink.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.bindNotificationSchedLink.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.cancelYieldTo.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.cancelYieldTo.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.cancelYieldTo.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_2.spec_4.spec_7._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_2.spec_4.spec_7._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_2.spec_4.spec_7._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.finaliseThread.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.finaliseThread.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.finaliseThread.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_2.spec_4.spec_6._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_2.spec_4.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_2.spec_4.spec_6._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_4.spec_8.spec_12._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_4.spec_8.spec_12._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_4.spec_8.spec_12._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.keepDonatedSchedContextInPlace.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.keepDonatedSchedContextInPlace.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.keepDonatedSchedContextInPlace.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.maybeDonateSchedContext.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.maybeDonateSchedContext.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.maybeDonateSchedContext.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.maybeReturnSchedContext.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.maybeReturnSchedContext.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.maybeReturnSchedContext.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.overflowOneRoutedArm.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.overflowOneRoutedArm.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.overflowOneRoutedArm.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.refillSchedContext.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.refillSchedContext.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.refillSchedContext.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.schedContextUnbindReply.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.schedContextUnbindReply.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.schedContextUnbindReply.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.setConsumed.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.setConsumed.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.setConsumed.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.setYieldLink.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.setYieldLink.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.setYieldLink.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.unbindSchedContextNotification.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.unbindSchedContextNotification.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.unbindSchedContextNotification.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.IpcBufferValidation.setIPCBufferFrom.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.IpcBufferValidation.setIPCBufferFrom.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.IpcBufferValidation.setIPCBufferFrom.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.saveCapturedFrameImpl.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.saveCapturedFrameImpl.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.saveCapturedFrameImpl.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.stageCallerReturnWords.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.stageCallerReturnWords.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.stageCallerReturnWords.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeCallReturnWord.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeCallReturnWord.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeCallReturnWord.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeDeliveredFrameToTcb.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeDeliveredFrameToTcb.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeDeliveredFrameToTcb.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeFpContextToTcb.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeFpContextToTcb.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeFpContextToTcb.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeReturnFrameToTcb.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeReturnFrameToTcb.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeReturnFrameToTcb.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.clearPendingState.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.clearPendingState.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.clearPendingState.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.cutHeadFrameKeepingContext.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.cutHeadFrameKeepingContext.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.cutHeadFrameKeepingContext.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.restartThreadOnCore.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.restartThreadOnCore.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.restartThreadOnCore.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.restoreToReadyStaging.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.restoreToReadyStaging.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.restoreToReadyStaging.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.resumeReadyMidStateImpl.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.resumeReadyMidStateImpl.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.resumeReadyMidStateImpl.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.suspendThreadOnCore.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.suspendThreadOnCore.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Lifecycle.Suspend.suspendThreadOnCore.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.PriorityInheritance.updatePipBoostOnCoreImpl.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.PriorityInheritance.updatePipBoostOnCoreImpl.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.PriorityInheritance.updatePipBoostOnCoreImpl.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContextOps.schedContextBind.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContextOps.schedContextBind.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContextOps.schedContextBind.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContextOps.schedContextUnbind.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContextOps.schedContextUnbind.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContextOps.schedContextUnbind.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.auditReadPerform.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.auditReadPerform.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.auditReadPerform.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.cancelBoundDonationOnCore.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.cancelBoundDonationOnCore.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.cancelBoundDonationOnCore.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.cancelYieldTo.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.cancelYieldTo.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.cancelYieldTo.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.clearNtfnLinks.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.clearNtfnLinks.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.clearNtfnLinks.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.detachNtfnHeadCode.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.detachNtfnHeadCode.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.detachNtfnHeadCode.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.discardPendingFault.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.discardPendingFault.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.discardPendingFault.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReceiveDual.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReceiveDual.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReceiveDual.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReplyRecvCheckedArmGeneralR.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReplyRecvCheckedArmGeneralR.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReplyRecvCheckedArmGeneralR.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.faultAbandon.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.faultAbandon.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.faultAbandon.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.faultDeliverCheckedWords.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.faultDeliverCheckedWords.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.faultDeliverCheckedWords.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.faultDeliverHandledWords.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.faultDeliverHandledWords.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.faultDeliverHandledWords.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.finaliseReplyUnstash.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.finaliseReplyUnstash.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.finaliseReplyUnstash.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.finaliseThreadSuspend.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.finaliseThreadSuspend.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.finaliseThreadSuspend.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_1.spec_2.spec_3._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_1.spec_2.spec_3._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_1.spec_2.spec_3._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_3.spec_6.spec_9._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_3.spec_6.spec_9._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_3.spec_6.spec_9._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_5.spec_10.spec_15._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_5.spec_10.spec_15._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_5.spec_10.spec_15._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.maybeReturnSchedContext.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.maybeReturnSchedContext.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.maybeReturnSchedContext.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.performFaultAnswer.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.performFaultAnswer.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.performFaultAnswer.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.preemptCurrentOnCoreImpl.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.preemptCurrentOnCoreImpl.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.preemptCurrentOnCoreImpl.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.receiveResolvedArm.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.receiveResolvedArm.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.receiveResolvedArm.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.recordPendingFault.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.recordPendingFault.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.recordPendingFault.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.removeFromAllEndpointQueues.spec_1.spec_1.spec_2._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.removeFromAllEndpointQueues.spec_1.spec_1.spec_2._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.removeFromAllEndpointQueues.spec_1.spec_1.spec_2._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.removeFromAllEndpointQueues.spec_2.spec_3.spec_5._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.removeFromAllEndpointQueues.spec_2.spec_3.spec_5._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.removeFromAllEndpointQueues.spec_2.spec_3.spec_5._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.retirePendingFaultForResume.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.retirePendingFaultForResume.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.retirePendingFaultForResume.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.returnDonatedSchedContextInPlace.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.returnDonatedSchedContextInPlace.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.returnDonatedSchedContextInPlace.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.setAffinityPerform.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.setAffinityPerform.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.setAffinityPerform.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.setConsumed.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.setConsumed.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.setConsumed.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.setYieldLink.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.setYieldLink.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.setYieldLink.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.startInitialThreadOnCore.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.startInitialThreadOnCore.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.startInitialThreadOnCore.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeBindNotificationImpl.spec_1.spec_2.spec_3._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeBindNotificationImpl.spec_1.spec_2.spec_3._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeBindNotificationImpl.spec_1.spec_2.spec_3._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallBlock.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallBlock.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallBlock.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_3.spec_6.spec_9._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_3.spec_6.spec_9._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_3.spec_6.spec_9._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_4.spec_8.spec_12._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_4.spec_8.spec_12._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_4.spec_8.spec_12._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvousReady.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvousReady.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvousReady.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_1.spec_2.spec_3._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_1.spec_2.spec_3._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_1.spec_2.spec_3._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_3.spec_6.spec_8._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_3.spec_6.spec_8._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointBlockedCancelled.spec_3.spec_6.spec_8._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterFaulted.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterFaulted.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterFaulted.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_3.spec_6.spec_9._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_3.spec_6.spec_9._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeEndpointWaiterRestarted.spec_3.spec_6.spec_9._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeFaultReplyRendezvous.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeFaultReplyRendezvous.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeFaultReplyRendezvous.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_2.spec_4.spec_7._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_2.spec_4.spec_7._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_2.spec_4.spec_7._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_5.spec_9.spec_13._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_5.spec_9.spec_13._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeReceiveBlock.spec_5.spec_9.spec_13._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendBlock.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendBlock.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendBlock.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendBlock.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendBlock.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendBlock.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendBlock.spec_3.spec_6.spec_9._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendBlock.spec_3.spec_6.spec_9._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendBlock.spec_3.spec_6.spec_9._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvous.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvous.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvous.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvous.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvous.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvous.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvous.spec_3.spec_6.spec_9._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvous.spec_3.spec_6.spec_9._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvous.spec_3.spec_6.spec_9._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvousReady.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvousReady.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeSendRendezvousReady.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeWaitBlocked.spec_1.spec_2.spec_3._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeWaitBlocked.spec_1.spec_2.spec_3._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeWaitBlocked.spec_1.spec_2.spec_3._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeWaitBlocked.spec_2.spec_4.spec_6._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeWaitBlocked.spec_2.spec_4.spec_6._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeWaitBlocked.spec_2.spec_4.spec_6._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeWaitBlocked.spec_3.spec_6.spec_9._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeWaitBlocked.spec_3.spec_6.spec_9._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeWaitBlocked.spec_3.spec_6.spec_9._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.threadSpaceCellWritten.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.threadSpaceCellWritten.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.threadSpaceCellWritten.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.threadSpaceCellWritten.spec_0.spec_0.spec_1._redArg._lam_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.threadSpaceCellWritten.spec_0.spec_0.spec_1._redArg._lam_0",
      callee := "SeLe4n.Kernel.capabilityCellOver", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.unbindMaybeNotification.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.unbindMaybeNotification.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.unbindMaybeNotification.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.unlinkNtfnNeighbours.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.unlinkNtfnNeighbours.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.unlinkNtfnNeighbours.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.unlinkNtfnNeighbours.spec_1.spec_2.spec_4._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.unlinkNtfnNeighbours.spec_1.spec_2.spec_4._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.unlinkNtfnNeighbours.spec_1.spec_2.spec_4._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.writeFaultWordsToTcb.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.writeFaultWordsToTcb.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.writeFaultWordsToTcb.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Platform.FFI.writeFfiRegistersToTcbImpl.spec_0.spec_0.spec_1._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Platform.FFI.writeFfiRegistersToTcbImpl.spec_0.spec_0.spec_1._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Platform.FFI.writeFfiRegistersToTcbImpl.spec_0.spec_0.spec_1._redArg._lam_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyInPlace._at_.SeLe4n.Model.SystemState.modifyObjectInPlace._at_.SeLe4n.Kernel.handTableSlotCellImpl.spec_0.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyInPlace._at_.SeLe4n.Model.SystemState.modifyObjectInPlace._at_.SeLe4n.Kernel.handTableSlotCellImpl.spec_1.spec_2",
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
  , { kind := "alias", caller := "SeLe4n.Kernel.RunQueueEnds.appendImpl",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RunQueueEnds.prependImpl",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.RunQueueEnds.unlinkTo",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore",
      callee := "SeLe4n.Kernel.PriorityInheritance.repropagateFromWaiter", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore",
      callee := "SeLe4n.Kernel.SchedContext.PriorityManagement.migrateRunQueueBucketOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore",
      callee := "SeLe4n.Kernel.markKeyChangeParts", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0._redArg", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextBind",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextBind",
      callee := "SeLe4n.Kernel.SchedContext.releaseReadyHeadN", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextConfigure",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextUnbind",
      callee := "SeLe4n.Kernel.SchedContextOps.schedContextUnbindQueueStage", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextUnbind",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextUnbindNotificationObject",
      callee := "SeLe4n.Kernel.unbindSchedContextNotification", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedContextYieldToOnCore",
      callee := "SeLe4n.Kernel.SchedContextOps.yieldToBound", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedControlConfigure",
      callee := "SeLe4n.Kernel.SchedContextOps.configuredSchedContextFresh", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.SchedContextOps.schedControlConfigure",
      callee := "SeLe4n.Kernel.SchedContextOps.configuredSchedContextKept", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.abortPendingIpcOnEndpoint",
      callee := "SeLe4n.Model.TCB.withReturnFrame", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyCallDonationOnCore",
      callee := "SeLe4n.Kernel.callDonationSchedContext?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyReplyDonationOnCore",
      callee := "SeLe4n.Kernel.SchedContextOps.settleReturnedContext", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyReplyDonationOnCore",
      callee := "SeLe4n.Kernel.descheduleAtPlacement", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyReplyDonationOnCore",
      callee := "SeLe4n.Kernel.descheduleKeepingCurrentOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyReplyDonationOnCore",
      callee := "SeLe4n.Kernel.returnDonatedSchedContextResolved", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyReplyDonationOnCore",
      callee := "SeLe4n.Kernel.returnUnheldSchedContextInPlace", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.applyReplyDonationOnCore",
      callee := "SeLe4n.Kernel.returnUnheldSchedContextResolved", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.auditDrainPerform",
      callee := "SeLe4n.Kernel.AuditRing.dropFront", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.bindNotification",
      callee := "SeLe4n.Model.storeObjectImpl", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.callLongRoutedArm",
      callee := "SeLe4n.Kernel.performCallDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.callLongRoutedArm",
      callee := "SeLe4n.Kernel.performCallNoReplyDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.callRoutedArm",
      callee := "SeLe4n.Kernel.callDonatingStaged", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.callRoutedArm",
      callee := "SeLe4n.Kernel.callRendezvousStaged", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.callRoutedArm",
      callee := "SeLe4n.Kernel.performCallDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.callRoutedArm",
      callee := "SeLe4n.Kernel.performCallDonatingDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.callRoutedArm",
      callee := "SeLe4n.Kernel.performCallNoReplyDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.callerExtraCapsFault?",
      callee := "SeLe4n.Kernel.extraCapsLookupFault?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cancelHeadReplyCallerInPlace",
      callee := "SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_4", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cancelHeadReplyCallerInPlace",
      callee := "SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_6", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cancelIpcBlockingMigrated",
      callee := "SeLe4n.Kernel.SchedContextOps.settleReturnedContext", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.childListAdoptImpl",
      callee := "SeLe4n.Kernel.childListAdoptImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.childListAdoptImpl",
      callee := "SeLe4n.Kernel.childListRebase", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.chooseBestRunnableEffective",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cleanupPreReceiveDonationMigratedChecked",
      callee := "SeLe4n.Kernel.cleanupPreReceiveDonationChecked", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.completeShootdownRounds",
      callee := "ST.Prim.Ref.set", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.completeShootdownRounds",
      callee := "SeLe4n.Kernel.Architecture.shootdownCatchUpPerCoreInWindow", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.copyThreadSpaces",
      callee := "SeLe4n.Kernel.retireFinalObject", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.copyThreadSpacesZombie",
      callee := "SeLe4n.Kernel.retireFinalObject", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceCopyPerformAt",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.cspaceCopy.spec_4", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceCopyPerformAt",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceCopyPerformAt.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceDeleteSlotZombie",
      callee := "SeLe4n.Kernel.cspaceDeletePerformAt", count := 16 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceDeleteTeardownAt",
      callee := "SeLe4n.Kernel.finaliseFinalObject", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceDeleteTeardownAt",
      callee := "SeLe4n.Kernel.retireFinalObject", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceDeleteTeardownAtFrame",
      callee := "SeLe4n.Kernel.finaliseFinalObject", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceDeleteTeardownAtFrame",
      callee := "SeLe4n.Kernel.retireFinalObject", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceDeleteTeardownAtTable",
      callee := "SeLe4n.Kernel.finaliseFinalObject", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceDeleteTeardownAtTable",
      callee := "SeLe4n.Kernel.retireFinalObject", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceDeleteThreadSlotCore",
      callee := "SeLe4n.Kernel.threadSlotCleared", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMint",
      callee := "SeLe4n.Kernel.mintDerivedCap", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMint",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMint.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMintWithCdt",
      callee := "SeLe4n.Model.CapDerivationTree.addEdge._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceMove",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceDeleteSlot.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cspaceRevokeCdtFinalising",
      callee := "SeLe4n.Kernel.cspaceRevokePerformAt", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.cutReplyFrameStoresState",
      callee := "SeLe4n.Model.SystemState.withObjectStored", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.declassifySignalStoredPerform",
      callee := "SeLe4n.Kernel.ntfnSuccessor?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.detachPageTablesState",
      callee := "SeLe4n.Kernel.Architecture.detachWrites", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.detachPageTablesState",
      callee := "SeLe4n.Kernel.Architecture.recordPhysicalWrites", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.detachPageTablesState",
      callee := "SeLe4n.Model.SystemState.recordPhysicalWriteWords._redArg", count := 6 }
  , { kind := "alias", caller := "SeLe4n.Kernel.detachPageTablesState",
      callee := "SeLe4n.Model.VSpaceRoot.withoutTablesBeneath", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.detachTableAt",
      callee := "SeLe4n.Kernel.recordRemovedZeroPages", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.detachTableAt",
      callee := "SeLe4n.Model.SystemState.recordPhysicalWriteWords._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.dispatchInvocationBy",
      callee := "SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.dispatchInvocationBy",
      callee := "SeLe4n.Kernel.SchedContext.PriorityManagement.setPriorityOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.dispatchInvocationBy",
      callee := "SeLe4n.Kernel.lookupSlot", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.donateSchedContext",
      callee := "SeLe4n.Kernel.donationPushFrame?", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.donateSchedContext",
      callee := "SeLe4n.Kernel.storeDonationFramePush", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.donateSchedContextInPlace",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_3", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.donateSchedContextInPlace",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_4", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.donateSchedContextInPlace",
      callee := "SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_2", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.donateSchedContextR",
      callee := "SeLe4n.Kernel.donationPushFrame?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.donateSchedContextR",
      callee := "SeLe4n.Model.SystemState.withObjectStored", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointCallOnCore",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointCallWithCapsOnCore",
      callee := "SeLe4n.Kernel.endpointCallOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointCallWithCapsOnCore",
      callee := "SeLe4n.Kernel.receiveTransferCaps", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointCallWithCapsOnCore",
      callee := "SeLe4n.Kernel.receiverCapTarget?", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointQueuePopHead",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbQueueLinks.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointQueueRemove",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointQueueRemove",
      callee := "SeLe4n.Model.queueUnlinkPredecessorImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointQueueRemove",
      callee := "SeLe4n.Model.queueUnlinkSuccessorImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointQueueRemove",
      callee := "SeLe4n.Model.tcbWithQueueLinks", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointQueueRemoveDual",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbQueueLinks.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointQueueRemoveDual",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Kernel.endpointQueueEnqueue", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCore",
      callee := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbIpcStateAndMessage.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCoreChecked",
      callee := "SeLe4n.Kernel.blockedSenderMessage", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCoreChecked",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCoreChecked",
      callee := "SeLe4n.Kernel.storeReceiveBlock", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCoreChecked",
      callee := "SeLe4n.Model.SystemState.linkReplyWaiterImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCoreChecked",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.storeCallRendezvous.spec_2", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCoreChecked",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReceiveDual.spec_1", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCoreChecked",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCoreChecked",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_1", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCoreChecked",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvous.spec_3", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualOnCoreChecked",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.storeCallRendezvousReady.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked",
      callee := "SeLe4n.Kernel.endpointReceiveDualOnCoreChecked", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked",
      callee := "SeLe4n.Kernel.receiveCapRequest", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked",
      callee := "SeLe4n.Kernel.receiveTransferCaps", count := 6 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked",
      callee := "SeLe4n.Kernel.receiverCapTarget?", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.endpointReceiveDualWithCapsOnCoreChecked", count := 25 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.performReceiveCallNoLinkDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReceiveReturnedRendezvousR",
      callee := "SeLe4n.Kernel.performReceiveDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReplyCrossCoreDispatch._redArg",
      callee := "SeLe4n.Kernel.answeredReplyObject?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReplyOnCoreChecked._redArg",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReplyOnCoreChecked._redArg",
      callee := "SeLe4n.Kernel.storeTcbIpcStateAndMessageState", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointReplyRecvAnsweringBodyR",
      callee := "SeLe4n.Kernel.replyRecvNothingReceived", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointSendDualOnCoreImpl",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointSendDualWithCapsOnCore",
      callee := "SeLe4n.Kernel.endpointSendDualOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointSendDualWithCapsOnCore",
      callee := "SeLe4n.Kernel.receiveTransferCaps", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.endpointSendDualWithCapsOnCore",
      callee := "SeLe4n.Kernel.receiverCapTarget?", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultDeliverCheckedWords",
      callee := "SeLe4n.Kernel.faultDeliverHandledWords", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.faultDeliverHandledWords",
      callee := "SeLe4n.Kernel.performFaultCallBlock", count := 1 }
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
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseCutReplyCaller",
      callee := "SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseCutReplyCaller",
      callee := "SeLe4n.Kernel.cancelIpcBlockingReclaimed", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseCutReplyCaller",
      callee := "SeLe4n.Kernel.heldPopCommitsImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseDestroyedCapabilities",
      callee := "SeLe4n.Kernel.orphanedTableMappings", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseInstalledTableCells",
      callee := "SeLe4n.Kernel.detachTableAt", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseReplyImpl",
      callee := "SeLe4n.Kernel.Lifecycle.Suspend.cancelledCallerDonation?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseReplyImpl",
      callee := "SeLe4n.Kernel.SchedContextOps.settleReturnedContext", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseReplyImpl",
      callee := "SeLe4n.Kernel.cutReplyFrameStoresState", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseReplyImpl",
      callee := "SeLe4n.Kernel.finaliseReplyUnstash", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseReplyImpl",
      callee := "SeLe4n.Kernel.heldPopCommitsImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseReplyImpl",
      callee := "SeLe4n.Kernel.severReplyFrameBelowStoresState", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseReplyImpl",
      callee := "SeLe4n.Kernel.unheldReturnCommitsImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseReplyImpl",
      callee := "SeLe4n.Kernel.unheldSeverCommits", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseReplyImpl",
      callee := "SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_2", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseReplyImpl",
      callee := "SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_3", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseReplyImpl",
      callee := "SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_6", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseReplyImpl",
      callee := "SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_7", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseSchedContext",
      callee := "SeLe4n.Kernel.markCandidacyGainFor", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseSchedContext",
      callee := "SeLe4n.Kernel.markKeyChangeParts", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseSchedContext",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseSchedContext",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseThread",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseThread",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.finaliseThreadCancelImpl",
      callee := "SeLe4n.Kernel.finaliseReplyCallerCancel", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.fpAccessEntry",
      callee := "SeLe4n.Kernel.Architecture.fpAccessStateOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.fpAccessEntry",
      callee := "SeLe4n.Kernel.Architecture.saveCapturedTrapFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.fpAccessEntry",
      callee := "SeLe4n.Kernel.PriorityInheritance.dispatchVacatedCoreImpl", count := 1 }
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
      callee := "SeLe4n.Kernel.Architecture.saveCapturedTrapFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptEntry",
      callee := "SeLe4n.Kernel.activateThreadOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptEntry",
      callee := "SeLe4n.Kernel.interruptEntryStep", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptSignalGeneral",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptSignalGeneral",
      callee := "SeLe4n.Kernel.ntfnSuccessor?", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptSignalGeneral",
      callee := "SeLe4n.Kernel.storeSignalPending", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptSignalGeneral",
      callee := "SeLe4n.Kernel.storeSignalWoken", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.interruptSignalGeneral",
      callee := "SeLe4n.Model.SystemState.withObjectStored", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.PriorityInheritance.repropagateFromWaiter", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.SchedContext.PriorityManagement.migrateRunQueueBucketOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.SchedContextOps.schedContextUnbindQueueStage", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.cspaceDeletePerformAt", count := 8 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.markCandidacyGainFor", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.markKeyChangeParts", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Kernel.retireFinalObject", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.markReschedulePendingOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.releasePlaceImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceUnmapFrameCapPerformAt.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.storeReplyWith._at_.SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl.spec_8", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_3", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.maybeReturnSchedContext.spec_1", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotification",
      callee := "SeLe4n.Kernel.cspaceDeletePerformAt", count := 8 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotification",
      callee := "SeLe4n.Kernel.cspaceDeleteTeardownAtTable", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotification",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMovePerformAt.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotification",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_0", count := 6 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotificationBindAt",
      callee := "SeLe4n.Kernel.cspaceDeletePerformAt", count := 8 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotificationBindAt",
      callee := "SeLe4n.Kernel.cspaceDeleteTeardownAtTable", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotificationBindAt",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqHandlerSetNotificationBindAt.spec_0", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.irqHandlerSetNotificationFromCap",
      callee := "SeLe4n.Kernel.lookupSlot", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.keepDonatedSchedContext",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.keepDonatedSchedContextInPlace",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.returnDonatedSchedContextInPlace.spec_1", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.keepDonatedSchedContextInPlace",
      callee := "SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.keepDonatedSchedContextInPlace.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.keepDonatedSchedContextR",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.markCandidacyGainFor",
      callee := "SeLe4n.Kernel.markKeyFlagsOver", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.maybeDonateSchedContext",
      callee := "SeLe4n.Kernel.SchedContext.releaseReadyHeadN", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.maybeDonateSchedContext",
      callee := "SeLe4n.Model.SystemState.markReschedulePendingOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.maybeDonateSchedContext",
      callee := "SeLe4n.Model.SystemState.releasePlaceImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.maybeDonateSchedContextFast",
      callee := "SeLe4n.Kernel.SchedContext.releaseReadyHeadN", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.maybeDonateSchedContextFast",
      callee := "SeLe4n.Model.SystemState.markReschedulePendingOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.maybeDonateSchedContextFast",
      callee := "SeLe4n.Model.SystemState.releasePlaceImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.migrateRunQueueOnAffinityChange",
      callee := "SeLe4n.Model.SystemState.runRemoveOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.mintReplyCap",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.cspaceMint.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.mintReplyCapPerformAt",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.mintReplyCapPerformAt.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.modifyTcbOpt.spec_0",
      callee := "«a closure»", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.modifyTcbImpl._at_.SeLe4n.Kernel.storeTcbQueueLinks.spec_0",
      callee := "SeLe4n.Model.tcbWithQueueLinks", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedCrossCoreDispatch",
      callee := "SeLe4n.Kernel.donateToSignalled", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Kernel.declassifiedSignalPlan", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 8 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationWaitArmGeneralR",
      callee := "SeLe4n.Kernel.maybeDonateSchedContextFast", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.notificationWaitOnCoreImpl",
      callee := "SeLe4n.Kernel.storeTcbIpcStateAndMessage_fromTcb", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Kernel.SchedContextOps.configureResumeBound", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Kernel.cspaceCopyChecked", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Kernel.markCandidacyGainFor", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Model.SystemState.releasePlaceImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.overflowOneRoutedArm.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.SchedContextOps.configureResumeBound", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.cspaceCopyChecked", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Kernel.markCandidacyGainFor", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Model.SystemState.releasePlaceImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.overflowOneRoutedArm.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.pageTableMapPerformCells",
      callee := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.pageTableMapPerformCells.spec_1", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.pageTableUnmapPerformCells",
      callee := "SeLe4n.Kernel.handTableSlotCellImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.pageTableUnmapPerformCells",
      callee := "SeLe4n.Model.SystemState.recordPhysicalWriteWords._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.pageTableUnmapPerformCells",
      callee := "SeLe4n.Model.SystemState.storePageTableWith._at_.SeLe4n.Kernel.pageTableUnmapPerformAt.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.pageTableUnmapPerformCells",
      callee := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.pageTableUnmapPerformCells.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "ST.Prim.Ref.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "SeLe4n.Kernel.Architecture.clearIcacheMaintenanceCells", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "SeLe4n.Kernel.Architecture.saveCapturedTrapFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "SeLe4n.Kernel.activateThreadOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "SeLe4n.Kernel.perCoreRescheduleStepImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "Array.set", count := 1 }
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
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Model.SchedulerState.setActiveDomainOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Model.SchedulerState.setDomainScheduleIndexOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.perCoreTimerTickEntry",
      callee := "SeLe4n.Model.SchedulerState.setDomainTimeRemainingOnCore", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.popUnheldReplyHeadR",
      callee := "SeLe4n.Kernel.SchedContextOps.settleReturnedContext", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.popUnheldReplyHeadR",
      callee := "SeLe4n.Kernel.replyStackOuterCaller?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.popUnheldReplyHeadR",
      callee := "SeLe4n.Kernel.returnUnheldSchedContextInPlace", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.popUnheldReplyHeadR",
      callee := "SeLe4n.Kernel.returnUnheldSchedContextR", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.preemptCurrentOnCoreImpl",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.preemptCurrentOnCoreImpl.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveCapRequest",
      callee := "SeLe4n.Kernel.blockedSenderCapRequest", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receivePathSlot?",
      callee := "SeLe4n.Kernel.lookupSlotForCNodeOp", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.maybeDonateSchedContextFast", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Kernel.maybeReturnSchedContextFast", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiveRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReplyRecvCheckedArmGeneralR.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.receiverCapTarget?",
      callee := "SeLe4n.Kernel.receiveSlot?", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.recordDeclassifiedHopsFrom",
      callee := "SeLe4n.Kernel.recordDeclassificationChecked", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.recordRefusalSlots",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.recordRefusalSlots",
      callee := "SeLe4n.Kernel.RefusalSlot.overwrite", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.recordRefusalWords",
      callee := "SeLe4n.Kernel.recordRefusalSlots", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyCapRequest",
      callee := "SeLe4n.Kernel.senderFrameCapRequest", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.endpointReplyLongGeneralPlainR", count := 74 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyAnswerLong._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyDonatedAnswerLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyUnheldAnswerLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyUnlinkedAnswerLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyCapsDeliveredLong._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyDeliveredLong._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyDonatedCapsDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnheldCapsDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnlinkedCapsDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Kernel.SchedContextOps.settleReturnedContext", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
      callee := "SeLe4n.Model.SystemState.joinTaintScalarsAt", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvAnsweringReceiveLegR",
      callee := "SeLe4n.Kernel.replyRecvNothingReceived", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvCallFaultTakeAnswer._redArg",
      callee := "SeLe4n.Kernel.performReplyRecvArmCallFaultTakeLegs._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongCallFaultTakeAnswer._redArg",
      callee := "SeLe4n.Kernel.performReplyRecvArmCallFaultTakeLegsLong._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongCallTakeAnswer._redArg",
      callee := "SeLe4n.Kernel.performReplyRecvArmCallTakeCapsLegsLong._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.cancelReplyHolder._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.maybeDonateSchedContextFast", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.maybeReturnSchedContextFast", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmCapsDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmFaultAnswerLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmFaultTakeLegsLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmTakeCapsLegsLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmTakeLegsLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.receiveArmHolderCode", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvEntryRefusalStepW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvLongRendezvousR", count := 35 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvRoutedRefusalAtW", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvRoutedRefusalFlow", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvRoutedRefusalL", count := 7 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvRoutedRefusalW", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReplyRecvCheckedArmGeneralR.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvPopAdmitsCore",
      callee := "SeLe4n.Kernel.keptPopCommitsImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvPopAdmitsCore",
      callee := "SeLe4n.Kernel.keptPopOuterIsNot", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvPopDonationR",
      callee := "SeLe4n.Kernel.keepDonatedSchedContextResolvedR", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvPopDonationR",
      callee := "SeLe4n.Kernel.popUnheldReplyHeadR", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvPopDonationR",
      callee := "SeLe4n.Kernel.returnDonatedSchedContextResolvedR", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.cancelReplyHolder._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.maybeDonateSchedContextFast", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.maybeReturnSchedContextFast", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmCapsDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmFaultAnswer", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmFaultTakeLegs", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmTakeCapsLegs", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRecvArmTakeLegs", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.receiveArmHolderCode", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvEntryRefusalStepW", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvRendezvousR", count := 39 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvRoutedRefusalAtW", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvRoutedRefusalFlow", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvRoutedRefusalL", count := 7 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.replyRecvRoutedRefusalW", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReplyRecvCheckedArmGeneralR.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.endpointReplyCheckedArmRegsPlainR", count := 30 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyAnswer._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyDonatedAnswer", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyUnheldAnswer", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performFaultReplyUnlinkedAnswer", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performReplyCapsDelivered._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performReplyDelivered._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performReplyDonatedCapsDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performReplyDonatedDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performReplyHeldDelivered._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performReplyRendezvousRegs._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnheldCapsDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnheldDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnlinkedCapsDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyRoutedArm",
      callee := "SeLe4n.Kernel.performReplyUnlinkedDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyStackOuterCaller?",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.replyTransferCaps",
      callee := "SeLe4n.Kernel.receiverCapTarget?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.resolveCallerCapObject",
      callee := "SeLe4n.Kernel.lookupSlot", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.resolveIssuingSlotsAt",
      callee := "SeLe4n.Kernel.lookupSlot", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.resolveSetSpaceAt",
      callee := "SeLe4n.Kernel.lookupSlot", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.resolveVSpaceMapFrame",
      callee := "SeLe4n.Kernel.lookupSlot", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.resolveVSpaceMapFrame",
      callee := "SeLe4n.Kernel.syscallLookupCap", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.restoreIncomingContextOnCoreImpl",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.restoreIncomingContextOnCoreImpl",
      callee := "SeLe4n.RegisterFile.overwriteWith", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.retireCarvedObjectImpl",
      callee := "SeLe4n.Kernel.withObjectErased", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.retireRecordedObject",
      callee := "SeLe4n.Kernel.asidReleaseRoundImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.retireRecordedObject",
      callee := "SeLe4n.Kernel.retireCarvedObjectImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.retireRecordedObjectImpl",
      callee := "SeLe4n.Kernel.asidReleaseRoundImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.retireRecordedObjectImpl",
      callee := "SeLe4n.Kernel.retireCarvedObjectImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnDonatedSchedContext",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnDonatedSchedContextInPlace",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_4", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnDonatedSchedContextInPlace",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.returnDonatedSchedContextInPlace.spec_1", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnDonatedSchedContextInPlace",
      callee := "SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_2", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnDonatedSchedContextR",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnDonatedSchedContextR",
      callee := "SeLe4n.Model.SystemState.withObjectStored", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnUnheldSchedContext",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnUnheldSchedContextInPlace",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_4", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnUnheldSchedContextInPlace",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.returnDonatedSchedContextInPlace.spec_1", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnUnheldSchedContextInPlace",
      callee := "SeLe4n.Model.SystemState.updateSchedContextImpl._at_.SeLe4n.Kernel.donateSchedContextInPlace.spec_2", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.returnUnheldSchedContextR",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.revokeFirstChildLoop",
      callee := "SeLe4n.Kernel.cspaceDeletePerformAt", count := 8 }
  , { kind := "alias", caller := "SeLe4n.Kernel.revokeService",
      callee := "SeLe4n.Kernel.clearServiceRecordImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.schedContextBindNotification",
      callee := "SeLe4n.Kernel.bindNotificationSchedLink", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.schedContextConsumedOnCore",
      callee := "SeLe4n.Kernel.setConsumed", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.sendCapRequest",
      callee := "SeLe4n.Kernel.sendPayloadCapRequest", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.sendLongRoutedArm",
      callee := "SeLe4n.Kernel.performSendDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.sendLongRoutedArm",
      callee := "SeLe4n.Kernel.performSendDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.sendRoutedArm",
      callee := "SeLe4n.Kernel.performSendDelivered", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.sendRoutedArm",
      callee := "SeLe4n.Kernel.performSendDeliveredLong", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.senderFrameDecode",
      callee := "SeLe4n.Kernel.blockedSenderDecode", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.setAffinityPerformImpl",
      callee := "SeLe4n.Kernel.requeueVacatedOnNewHome", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.setThreadCpuAffinity",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0._redArg", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.setThreadCpuAffinityWithMigration",
      callee := "SeLe4n.Kernel.requeueVacatedOnNewHome", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.setThreadCpuAffinityWithMigration",
      callee := "SeLe4n.Kernel.setThreadCpuAffinity", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.setThreadCpuAffinityWithMigration",
      callee := "SeLe4n.Kernel.vacateForAffinityChange", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.severUnheldSchedContext._redArg",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.severUnheldSchedContextR",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 176 }
  , { kind := "alias", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.maybeDonateSchedContextFast", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.storeDonationHeadClearR",
      callee := "SeLe4n.Model.SystemState.withObjectStored", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.switchToThreadOnCore",
      callee := "SeLe4n.Kernel.preemptCurrentOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.switchToThreadOnCore",
      callee := "SeLe4n.Kernel.restoreIncomingContextOnCoreUnlessCurrentImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.switchToThreadOnCore",
      callee := "SeLe4n.Model.SystemState.runRemoveOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.Architecture.saveCapturedSyscallFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "SeLe4n.Kernel.activateThreadOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.syscallOperandLookup",
      callee := "SeLe4n.Kernel.callerExtraCapsFault?", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.tagFrameMapping",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0._redArg", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.tagFrameMapping",
      callee := "SeLe4n.Model.storeObjectImpl", count := 5 }
  , { kind := "alias", caller := "SeLe4n.Kernel.timeoutThread",
      callee := "SeLe4n.Kernel.enqueueRunnableOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.timerTickOnCore",
      callee := "SeLe4n.Kernel.markKeyChangeParts", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.timerTickOnCore",
      callee := "SeLe4n.Kernel.spendBudgetWrite", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.timerTickOnCore",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickBudgetOnCore.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.callRendezvousStaged", count := 4 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.performCallCapsDelivered", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.performCallCapsDeliveredLong", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.performCallDelivered", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.performCallNoReplyCapsDelivered", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.performCallNoReplyCapsDeliveredLong", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.performSendCapsDelivered", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.performSendCapsDeliveredLong", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.transferringRoutedArm",
      callee := "SeLe4n.Kernel.performSendDelivered", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unbindNotification",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Kernel.Architecture.saveCapturedSyscallFrameImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Kernel.PriorityInheritance.dispatchVacatedCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Kernel.faultDeliverCheckedWords", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unknownSyscallEntry._redArg",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.writeFaultWordsToTcb.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unmapPageState",
      callee := "SeLe4n.Kernel.Architecture.tlbRetireOpsOnCore", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unmapPageState",
      callee := "SeLe4n.Kernel.Architecture.unmapIcacheOperand", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unmapPageState",
      callee := "SeLe4n.Model.SystemState.recordPhysicalWriteWords._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unmapPageState",
      callee := "SeLe4n.Model.VSpaceRoot.unmapPage", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.unmapPageState",
      callee := "SeLe4n.Model.storeObjectImpl", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Kernel.untypedRetypePerformCode",
      callee := "SeLe4n.Kernel.untypedNextChild", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.vspaceMapPerformAt",
      callee := "SeLe4n.Model.SystemState.storeFrameWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_2", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.vspaceUnifyPerformAtCells",
      callee := "SeLe4n.Kernel.Architecture.icInvalidateBroadcast", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Kernel.vspaceUnmapFrameCap",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceUnmapFrameCap.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.vspaceUnmapPerformAtCells",
      callee := "SeLe4n.Kernel.vspaceUnmapWritesAt", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Kernel.maybeDonateSchedContextFast", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Kernel.maybeReturnSchedContextFast", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Model.SystemState.runDescheduleOnCoreImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.waitRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.endpointReplyRecvCheckedArmGeneralR.spec_0", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.writeConsumedToBank",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.writeConsumedToBank",
      callee := "SeLe4n.RegisterFile.withConsumedOwned", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Kernel.zombieDescend",
      callee := "SeLe4n.Kernel.cspaceDeletePerformAt", count := 8 }
  , { kind := "alias", caller := "SeLe4n.Model.CNode.clearMappingCells",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.CNode.insertFields",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.CNode.insertFields",
      callee := "SeLe4n.Model.Capability.overwrite", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.CNode.insertImpl",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.CNode.insertImpl",
      callee := "SeLe4n.Model.Capability.overwrite", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.CNode.recordMappingCells",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.CNode.remove",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.CNode.removeImpl",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.CNode.setFreeIndexCells",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.consumeReply",
      callee := "SeLe4n.Kernel.Reply.consumedImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.runAppendOnCoreImpl",
      callee := "Array.set", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.runAppendOnCoreImpl",
      callee := "SeLe4n.Kernel.RunQueueEnds.appendImpl", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.runPrependOnCoreImpl",
      callee := "Array.set", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.runPrependOnCoreImpl",
      callee := "SeLe4n.Kernel.RunQueueEnds.prependImpl", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.runRemoveOnCoreImpl",
      callee := "SeLe4n.Model.SystemState.runUnlinkEndsAt", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.runRemoveOnCoreImpl",
      callee := "SeLe4n.Model.SystemState.runUnlinkLinksImpl", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.runUnlinkEndsAt",
      callee := "Array.set", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.runUnlinkEndsAt",
      callee := "SeLe4n.Kernel.RunQueueEnds.unlinkTo", count := 3 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0",
      callee := "SeLe4n.Model.Capability.overwriteIrqHandler", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0",
      callee := "SeLe4n.Model.Capability.overwriteObject", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeTcbWith._at_.SeLe4n.Kernel.threadSlotCleared.spec_0",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1",
      callee := "Array.pop", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertCell._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_0._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_1",
      callee := "SeLe4n.Kernel.epochCellOver", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4",
      callee := "Array.pop", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insertCell._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_0._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.SystemState.storeVSpaceRootWith._at_.SeLe4n.Kernel.vspaceMapPerformAt.spec_4",
      callee := "SeLe4n.Kernel.mappingCellOver", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Model.storeObjectImpl",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.bootRootTablesPlaced",
      callee := "SeLe4n.Platform.Boot.configuredRootTableBases", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.createBootObject",
      callee := "SeLe4n.Model.Builder.createObject._redArg", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.createBootObject",
      callee := "SeLe4n.Platform.Boot.bootEntryAsidTable", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.installRootServerAt",
      callee := "List.foldl._at_.SeLe4n.Platform.Boot.createEntries.spec_0", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.installRootServerAt",
      callee := "SeLe4n.Platform.Boot.rootServerEntries._redArg", count := 2 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.installRootServerAt",
      callee := "SeLe4n.Platform.Boot.rootServerVSpace", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.Boot.installRootServerAt",
      callee := "SeLe4n.Platform.Boot.rootServerWrites", count := 1 }
  , { kind := "alias", caller := "SeLe4n.Platform.FFI.syscallCapFaultOfW",
      callee := "SeLe4n.Kernel.Architecture.RegisterDecode.mergeOverflowWords", count := 1 }
  , { kind := "alias", caller := "Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1._redArg",
      callee := "Std.DHashMap.Internal.Raw₀.expand._at_.Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1.spec_2._redArg", count := 1 }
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
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Kernel.Architecture.RegisterDecode.clampedFrameDecode.spec_0",
      callee := "Array.uset", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Kernel.Architecture.freshShootdownState.spec_0",
      callee := "Array.uset", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Kernel.AuditRing.fresh.spec_0",
      callee := "Array.uset", count := 4 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Kernel.RefusalLedger.fresh.spec_0",
      callee := "Array.uset", count := 2 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Kernel.RobinHood.RHTable.unshareImpl.spec_0._redArg",
      callee := "Array.uset", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Kernel.blockedSenderDecode.spec_0",
      callee := "Array.uset", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.KernelObject.unshareImpl.spec_0",
      callee := "Array.uset", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.KernelObject.unshareImpl.spec_1",
      callee := "Array.uset", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.KernelObject.unshareImpl.spec_2",
      callee := "Array.uset", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.KernelObject.unshareImpl.spec_3",
      callee := "Array.uset", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.SystemState.withFreshCoreCaches.spec_0",
      callee := "Array.uset", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.SystemState.withFreshCoreCaches.spec_1",
      callee := "Array.uset", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.SystemState.withFreshCoreCaches.spec_1",
      callee := "List.appendTR._redArg", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.SystemState.withFreshCoreCaches.spec_2",
      callee := "Array.uset", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.SystemState.withFreshPerCoreSlots.spec_0",
      callee := "Array.uset", count := 2 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.SystemState.withFreshPerCoreSlots.spec_1",
      callee := "Array.uset", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.SystemState.withFreshPerCoreSlots.spec_2",
      callee := "Array.uset", count := 2 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.SystemState.withFreshPerCoreSlots.spec_2",
      callee := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.SystemState.withFreshPerCoreSlots.spec_0", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.SystemState.withFreshPerCoreSlots.spec_3",
      callee := "Array.uset", count := 1 }
  , { kind := "alias", caller := "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.SeLe4n.Model.SystemState.withFreshPerCoreSlots.spec_4",
      callee := "Array.uset", count := 1 }
  , { kind := "alias", caller := "_private.SeLe4n.Platform.DeviceTree.0.SeLe4n.Platform.extractPeripheralsWalk",
      callee := "_private.SeLe4n.Platform.DeviceTree.0.SeLe4n.Platform.extractPeripheralsWalk", count := 1 }
  , { kind := "alias", caller := "_private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.Raw₀.expand.go._at_.Std.DHashMap.Internal.Raw₀.expand._at_.Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1.spec_2.spec_3._redArg",
      callee := "Array.set", count := 1 }
  , { kind := "alias", caller := "_private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.Raw₀.expand.go._at_.Std.DHashMap.Internal.Raw₀.expand._at_.Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1.spec_2.spec_3._redArg",
      callee := "Std.DHashMap.Internal.AssocList.foldlM._at_._private.Std.Data.DHashMap.Internal.Defs.0.Std.DHashMap.Internal.Raw₀.expand.go._at_.Std.DHashMap.Internal.Raw₀.expand._at_.Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1.spec_2.spec_3.spec_4._redArg", count := 1 }
  , { kind := "alias", caller := "mkPanicMessageWithDecl",
      callee := "String.Internal.append", count := 8 }
  , { kind := "field", caller := "List.filterTR.loop._at_.SeLe4n.Platform.Boot.untypedCapabilitiesUnique.spec_1",
      callee := "SeLe4n.Model.Capability.namedObject", count := 1 }
  , { kind := "field", caller := "List.filterTR.loop._at_.SeLe4n.Platform.RPi5.rpi5VariantsCoveredBy.spec_0",
      callee := "SeLe4n.Platform.RPi5.rpi5MachineConfigForVariant", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.Architecture.detachWrites",
      callee := "List.filterTR.loop._at_.SeLe4n.Kernel.Architecture.detachWrites.spec_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.Architecture.detachWrites",
      callee := "SeLe4n.Model.VSpaceRoot.withoutTablesBeneath", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.Architecture.pageTableUnmap",
      callee := "SeLe4n.Model.PageTableInstall.slotFor", count := 3 }
  , { kind := "field", caller := "SeLe4n.Kernel.Architecture.pageTableUnmap",
      callee := "SeLe4n.Model.VSpaceRoot.withoutTableSlot", count := 4 }
  , { kind := "field", caller := "SeLe4n.Kernel.Architecture.recordIcacheIvauCells",
      callee := "SeLe4n.Kernel.Architecture.ICacheInvalidation.ivauPageOver", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.Architecture.recordIcacheUnifyCells",
      callee := "SeLe4n.Kernel.Architecture.ICacheInvalidation.unifyPageOver", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.Architecture.vspaceUnifyInstructionPage",
      callee := "SeLe4n.Kernel.Architecture.recordIcacheMaintenance", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.AuditRing.append",
      callee := "Array.set", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.AuditRing.recordEvent",
      callee := "SeLe4n.Kernel.AuditRing.recordEventSlots", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.mapValueAtImpl._at_.SeLe4n.Kernel.Concurrency.releaseSwitchedFpOwnerOnCore.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0.spec_0.spec_1._redArg._lam_0",
      callee := "Array.set", count := 5 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0.spec_0.spec_1._redArg._lam_0",
      callee := "SeLe4n.Model.CNode.fillOccOf", count := 4 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0.spec_0.spec_1._redArg._lam_0",
      callee := "Array.set", count := 5 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0.spec_0.spec_1._redArg._lam_0",
      callee := "SeLe4n.Model.CNode.fillOccOf", count := 4 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeCallReturnWord.spec_0.spec_0.spec_1._redArg._lam_0",
      callee := "SeLe4n.Model.TCB.withReturnWords", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.auditReadPerform.spec_0.spec_0.spec_1._redArg._lam_0",
      callee := "SeLe4n.Model.TCB.withReturnWords", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.RobinHood.RHTable.modifyImpl._at_.SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.invocationRoutedArm.spec_5.spec_10.spec_15._redArg._lam_0",
      callee := "SeLe4n.Model.TCB.withReturnWords", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriorityOnCore",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0._redArg", count := 5 }
  , { kind := "field", caller := "SeLe4n.Kernel.SchedContextOps.schedContextConfigure",
      callee := "SeLe4n.Model.storeObjectImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.SchedContextOps.schedContextUnbind",
      callee := "Array.set", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.SchedContextOps.schedContextUnbind",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.SchedContextOps.schedContextUnbind",
      callee := "SeLe4n.Model.SchedulerState.markReschedulePendingOnCore", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.SchedContextOps.schedContextUnbind",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContextOps.schedContextUnbind.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.applyCallDonationOnCore",
      callee := "SeLe4n.Kernel.migrateSchedContextReplenishmentImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.cleanupPreReceiveDonationMigratedChecked",
      callee := "SeLe4n.Kernel.migrateSchedContextReplenishmentImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.cspaceCopyChecked",
      callee := "«a closure»", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.cspaceMintChecked",
      callee := "«a closure»", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.cspaceMove",
      callee := "SeLe4n.Model.CapDerivationTree.moveNode._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.cspaceMoveChecked",
      callee := "«a closure»", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.cspaceMovePerformAt",
      callee := "SeLe4n.Model.CapDerivationTree.moveNode._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.declassifyGeneralR",
      callee := "SeLe4n.Kernel.originateWindow", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.declassifyPerform",
      callee := "SeLe4n.Kernel.originateWindow", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.declassifySignalBoundPerform",
      callee := "SeLe4n.Kernel.seedWordsFrom._at_.SeLe4n.Kernel.declassifySignalBoundPerform.spec_1", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.declassifySignalStoredPerform",
      callee := "SeLe4n.Kernel.seedWordsFrom._at_.SeLe4n.Kernel.declassifySignalStoredPerform.spec_1", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.declassifySignalWokenPerform",
      callee := "SeLe4n.Kernel.seedWordsFrom._at_.SeLe4n.Kernel.declassifySignalWokenPerform.spec_1", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.detachPageTablesState",
      callee := "SeLe4n.Kernel.Architecture.detachWrites", count := 3 }
  , { kind := "field", caller := "SeLe4n.Kernel.detachPageTablesState",
      callee := "SeLe4n.Model.VSpaceRoot.withoutTablesBeneath", count := 3 }
  , { kind := "field", caller := "SeLe4n.Kernel.donateSchedContextR",
      callee := "SeLe4n.Model.SystemState.withObjectStored", count := 3 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointQueueRemove",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0._redArg", count := 3 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReplyCrossCoreDispatch._redArg",
      callee := "SeLe4n.Kernel.PriorityInheritance.propagatePipChainStateWalk", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReplyCrossCoreDispatch._redArg",
      callee := "SeLe4n.Kernel.answeredReplyObject?", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReplyCrossCoreDispatch._redArg",
      callee := "SeLe4n.Kernel.applyReplyDonationOnCore", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReplyCrossCoreDispatch._redArg",
      callee := "SeLe4n.Kernel.recordedReplyServer?", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.endpointReplyOnCoreChecked._redArg",
      callee := "SeLe4n.Kernel.storeTcbIpcStateAndMessageState", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.faultDeliverOnCore",
      callee := "SeLe4n.Kernel.endpointCallCrossCoreDispatch", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.finaliseCutReplyCaller",
      callee := "SeLe4n.Kernel.Lifecycle.Suspend.cancelIpcBlockingImpl", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.finaliseCutReplyCaller",
      callee := "SeLe4n.Kernel.cancelIpcBlockingReclaimed", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.fpAccessEntry",
      callee := "ST.Prim.Ref.set", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.fpAccessEntry",
      callee := "SeLe4n.Kernel.PriorityInheritance.settleResidencyOnCoreImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.interruptEntry",
      callee := "SeLe4n.Kernel.Architecture.clearPhysicalWrites", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.interruptEntry",
      callee := "SeLe4n.Kernel.PriorityInheritance.settleResidencyOnCoreImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.invocationRoutedArm",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.SchedContext.PriorityManagement.applyPriorityChangeOnCore.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.ipcUnwrapCapsLoop",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.ipcUnwrapCapsLoop.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.keepDonatedSchedContext",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.keepDonatedSchedContextR",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.notificationSignalDeclassifiedOnCore",
      callee := "SeLe4n.Kernel.ntfnSuccessor?", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.notificationWaitArmGeneralR",
      callee := "SeLe4n.Model.SystemState.updateTcbImpl._at_.SeLe4n.Kernel.Architecture.writeReturnFrameToTcb.spec_0", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.overflowOneRoutedArm",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.overflowedRoutedArm",
      callee := "SeLe4n.Model.SystemState.releaseRemoveAnywhere", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "SeLe4n.Kernel.Architecture.clearPhysicalWrites", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.perCoreRescheduleEntry",
      callee := "SeLe4n.Kernel.PriorityInheritance.settleResidencyOnCoreImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.receiveTransferCaps",
      callee := "SeLe4n.Kernel.resolveExtraCaps", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.recordDeclassifiedHopsFrom",
      callee := "SeLe4n.Kernel.recordDeclassificationChecked", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.recordUnmapIvauAt",
      callee := "SeLe4n.Kernel.Architecture.icInvalidateBroadcast", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvLongRoutedArm",
      callee := "SeLe4n.Kernel.receiveSlotEndpointRefused", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvReceiveEndpoint",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.replyRecvRoutedArm",
      callee := "SeLe4n.Kernel.receiveSlotEndpointRefused", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.returnDonatedSchedContext",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.returnDonatedSchedContextR",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.returnUnheldSchedContext",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.returnUnheldSchedContextR",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.rootWithoutMappingCells",
      callee := "Array.push", count := 3 }
  , { kind := "field", caller := "SeLe4n.Kernel.rootWithoutMappingCells",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.eraseAt._redArg", count := 3 }
  , { kind := "field", caller := "SeLe4n.Kernel.severUnheldSchedContext._redArg",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.severUnheldSchedContextR",
      callee := "SeLe4n.Kernel.donationHeadOf?", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.ntfnSuccessor?", count := 44 }
  , { kind := "field", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "SeLe4n.Kernel.signalWokenThread?", count := 22 }
  , { kind := "field", caller := "SeLe4n.Kernel.signalRoutedArm",
      callee := "«a closure»", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.syscallDispatchCrossCoreEntry",
      callee := "ST.Prim.Ref.set", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.tagFrameMapping",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.VSpaceRoot.mapPage.spec_0._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.timerTickOnCore",
      callee := "SeLe4n.Kernel.processReplenishmentsDueOnCore", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.timerTickOnCore",
      callee := "SeLe4n.Model.SystemState.modifyObject._at_.SeLe4n.Kernel.timerTickOnCore.spec_1", count := 2 }
  , { kind := "field", caller := "SeLe4n.Kernel.vacateForAffinityChange",
      callee := "Array.set", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.vacateForAffinityChange",
      callee := "SeLe4n.Model.SchedulerState.markReschedulePendingOnCore", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.vacateForAffinityChangeImpl",
      callee := "SeLe4n.Kernel.vacatedScheduler", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.vspaceMapFromFrameCap",
      callee := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.vspaceMapFromFrameCap.spec_0", count := 1 }
  , { kind := "field", caller := "SeLe4n.Kernel.vspaceUnifyPerformAtCells",
      callee := "SeLe4n.Kernel.Architecture.icInvalidateBroadcast", count := 2 }
  , { kind := "field", caller := "SeLe4n.MachineState.releaseFpOwnerOnCore",
      callee := "Array.set", count := 1 }
  , { kind := "field", caller := "SeLe4n.MachineState.releaseResidentOnCore",
      callee := "Array.set", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.Builder.createObject._redArg",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.CNode.insertFields",
      callee := "Array.set", count := 5 }
  , { kind := "field", caller := "SeLe4n.Model.CNode.insertFields",
      callee := "SeLe4n.Model.CNode.fillOccOf", count := 4 }
  , { kind := "field", caller := "SeLe4n.Model.CNode.insertImpl",
      callee := "Array.set", count := 5 }
  , { kind := "field", caller := "SeLe4n.Model.CNode.insertImpl",
      callee := "SeLe4n.Model.CNode.fillOccOf", count := 4 }
  , { kind := "field", caller := "SeLe4n.Model.CNode.removeImpl",
      callee := "Array.set", count := 2 }
  , { kind := "field", caller := "SeLe4n.Model.CNode.removeImpl",
      callee := "SeLe4n.Model.CNode.emptyOccOf", count := 1 }
  , { kind := "field", caller := "SeLe4n.Model.KernelObject.unshareImpl",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.unshareImpl._redArg", count := 6 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0",
      callee := "Array.set", count := 5 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.irqControlGetPerformAt.spec_0",
      callee := "SeLe4n.Model.CNode.fillOccOf", count := 4 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0",
      callee := "Array.set", count := 5 }
  , { kind := "field", caller := "SeLe4n.Model.SystemState.storeCNodeWith._at_.SeLe4n.Kernel.untypedRetypePerformCode.spec_0",
      callee := "SeLe4n.Model.CNode.fillOccOf", count := 4 }
  , { kind := "field", caller := "SeLe4n.Model.storeObjectImpl",
      callee := "SeLe4n.Kernel.RobinHood.RHTable.insert._at_.SeLe4n.Model.storeObject.spec_0._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.PlatformConfig.wellFormed",
      callee := "SeLe4n.Platform.Boot.objectIdsUnique", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootFromPlatformChecked",
      callee := "List.all._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootFromPlatformChecked",
      callee := "SeLe4n.MachineConfig.wellFormed", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootFromPlatformChecked",
      callee := "SeLe4n.Platform.Boot.bootFromPlatform", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootFromPlatformChecked",
      callee := "SeLe4n.Platform.Boot.bootVSpaceAsidsDistinct", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootFromPlatformCheckedStartedFor",
      callee := "SeLe4n.Platform.Boot.startInitialThreads", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "List.appendTR._redArg", count := 2 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "SeLe4n.Model.CapDerivationTree.appendRoot._redArg", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "SeLe4n.Model.Capability.namedObject", count := 3 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "SeLe4n.Model.SystemState.linkAppendRoot", count := 7 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootLinkSlot",
      callee := "SeLe4n.Platform.Boot.bootLinkSlot._lam_0._boxed", count := 2 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.bootSafeSchedContextCheck",
      callee := "SeLe4n.Kernel.SchedContext.refillTail", count := 4 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.createBootObject",
      callee := "SeLe4n.Model.KernelObject.unshareImpl", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.Boot.wellFormedConjuncts",
      callee := "SeLe4n.Platform.Boot.objectIdsUnique", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.DeviceTree.fromDtbFull",
      callee := "SeLe4n.Platform.DeviceTree.validate", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.DeviceTree.fromDtbFull",
      callee := "SeLe4n.Platform.extractPeripherals", count := 1 }
  , { kind := "field", caller := "SeLe4n.Platform.parseFdtNodes.parseNodeContents",
      callee := "SeLe4n.Platform.parseFdtNodes.parseNodeContents", count := 4 }
  , { kind := "field", caller := "Std.DHashMap.Internal.Raw₀.insertIfNew._at_._private.SeLe4n.Platform.Boot.0.SeLe4n.Platform.Boot.natKeysNoDup.go.spec_1._redArg",
      callee := "Array.uset", count := 1 }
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
