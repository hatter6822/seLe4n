/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.CrossCore.EndpointCall
import SeLe4n.Kernel.IPC.CrossCore.CancellationNI
import SeLe4n.Platform.DeviceTree
import SeLe4n.Kernel.Scheduler.PriorityInheritance.ChainFootprint
import SeLe4n.Kernel.Capability.CSpaceWalkFootprint
import SeLe4n.Kernel.Concurrency.Locks.LockSetForSyscall
import SeLe4n.Kernel.Concurrency.Locks.LockSetTransitions
import SeLe4n.Kernel.SyscallSeamCoverage
import SeLe4n.Kernel.KernelRecords.Dispatch
import SeLe4n.Kernel.MappingRecordStage.Dispatch
import SeLe4n.Kernel.ReschedulePendingArms.Dispatch
import SeLe4n.Kernel.IPC.Invariant.DispatchPayoff
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.SyscallReadiness
import SeLe4n.Kernel.RefusalCarryingReplyRecv
import SeLe4n.Kernel.InformationFlow.PerCoreSchedulerNonInterference
import SeLe4n.Kernel.SchedContext.Invariant.ContextLenders
import SeLe4n.Kernel.IPC.Invariant.ContextLenderSites
import SeLe4n.Kernel.IPC.Invariant.ContextLenderLinks
import SeLe4n.Kernel.ContextLenders.Entry
import SeLe4n.Kernel.ContextLenders.Interrupt
import SeLe4n.Kernel.ContextLenders.Fault
import SeLe4n.Kernel.ContextLenders.Notification
import SeLe4n.Kernel.ContextLenders.Cancel
import SeLe4n.Kernel.ContextLenders.Receive
import SeLe4n.Kernel.ContextLenders.Reply
import SeLe4n.Kernel.ContextLenders.Dispatch
import SeLe4n.Kernel.ContextLenders.ReplyRecv
import SeLe4n.Kernel.ContextLenders.Capability
import SeLe4n.Kernel.ContextLenders.SyscallDispatch
import SeLe4n.Kernel.ContextLenders.CapabilityOnly
import SeLe4n.Kernel.ContextLenders.CapabilityDispatch
import SeLe4n.Kernel.ContextLenders.SyscallEntry
import SeLe4n.Kernel.SyscallDispatchEntry
import SeLe4n.Kernel.Scheduler.Operations.Preservation
import SeLe4n.Kernel.Capability.Invariant.Preservation
import SeLe4n.Kernel.IPC.Invariant.EndpointPreservation
import SeLe4n.Kernel.Lifecycle.Invariant
import SeLe4n.Kernel.Service.Invariant
import SeLe4n.Kernel.Architecture.VSpaceInvariant
import SeLe4n.Kernel.InformationFlow.Invariant.Composition
import SeLe4n.Kernel.API
import SeLe4n.Kernel.SchedContext.Invariant
import SeLe4n.Kernel.Scheduler.Liveness
import SeLe4n.Kernel.SchedContext.ReplenishQueue
import SeLe4n.Kernel.Concurrency.Types
import SeLe4n.Kernel.Concurrency.Locks
import SeLe4n.Kernel.Concurrency.Locks.Kind
import SeLe4n.Kernel.Concurrency.Sgi
import SeLe4n.Kernel.Concurrency.Anchors
import SeLe4n.Kernel.Concurrency.Assumptions
import SeLe4n.Kernel.Concurrency.Runtime
import SeLe4n.Kernel.SecondaryEntry
import SeLe4n.Kernel.Architecture.Assumptions
import SeLe4n.Kernel.Architecture.TlbiForSharing
import SeLe4n.Platform.FFI
import SeLe4n.Platform.RPi5.Contract
import SeLe4n.Kernel.Concurrency.MemoryModel
import SeLe4n.Kernel.Concurrency.Locks.TicketLock
import SeLe4n.Kernel.Concurrency.Locks.RwLock
import SeLe4n.Kernel.Concurrency.Locks.RwLockRefinement
import SeLe4n.Kernel.Concurrency.LockBridge
import SeLe4n.Kernel.Concurrency.LockPrimitives
import SeLe4n.Kernel.Concurrency.PhaseTheoremManifest
import SeLe4n.Kernel.Concurrency.Locks.TicketLockRefinement
import SeLe4n.Kernel.Concurrency.Locks.QueuedRwLockRefinement
import SeLe4n.Model.FreezeProofs
import SeLe4n.Kernel.Concurrency.LockSet
import SeLe4n.Kernel.Concurrency.Locks.LockSet2PL
import SeLe4n.Kernel.Concurrency.Locks.DynamicChainExtension
import SeLe4n.Kernel.Concurrency.Locks.Refinement
import SeLe4n.Kernel.Concurrency.Locks.BracketSpec
import SeLe4n.Kernel.Concurrency.Locks.Deadlock
import SeLe4n.Kernel.Concurrency.Locks.DeadlockInventory
import SeLe4n.Kernel.Concurrency.Locks.Serializability
import SeLe4n.Kernel.Concurrency.Locks.SerializabilityInventory
import SeLe4n.Prelude
import SeLe4n.Platform.Sim.Contract
import SeLe4n.Model.State
import SeLe4n.Kernel.Scheduler.Invariant.PerCore
import SeLe4n.Kernel.Scheduler.Invariant.PerCorePreservation
import SeLe4n.Kernel.CrossSubsystemPerCorePreservation
import SeLe4n.Platform.RPi5.RuntimeContractPerCore
import SeLe4n.Kernel.Scheduler.Operations.PerCoreChooseThread
import SeLe4n.Kernel.Scheduler.Operations.PerCoreSwitchToThread
import SeLe4n.Kernel.PerCoreRescheduleEntry
import SeLe4n.Kernel.PerCoreTimerEntry
import SeLe4n.Kernel.FaultEntry
import SeLe4n.Kernel.Scheduler.Operations.PerCoreWake
import SeLe4n.Kernel.Scheduler.Operations.CrossCoreWakeInventory
import SeLe4n.Kernel.Scheduler.Operations.PerCoreTimerTick
import SeLe4n.Kernel.Scheduler.Operations.PerCoreRunLoop
import SeLe4n.Kernel.Scheduler.Operations.PerCoreTickCbsPreservation
import SeLe4n.Kernel.SchedLockBracket
import SeLe4n.Kernel.Scheduler.Operations.PerCoreIdle
import SeLe4n.Kernel.Scheduler.Operations.PerCoreIdleInventory
import SeLe4n.Kernel.Scheduler.Operations.PerCoreDispatch
import SeLe4n.Kernel.Scheduler.PriorityInheritance.PerCore
import SeLe4n.Kernel.Scheduler.PriorityInheritance.PerCoreInventory
import SeLe4n.Kernel.Scheduler.Operations.PerCoreDomain
import SeLe4n.Kernel.Scheduler.Operations.PerCoreDomainInventory
import SeLe4n.Kernel.Scheduler.Operations.PerCoreCbs
import SeLe4n.Kernel.Scheduler.Operations.PerCoreCbsInventory
import SeLe4n.Kernel.Scheduler.Operations.PerCoreTickCbsAffinity
import SeLe4n.Kernel.Scheduler.Invariant.PerCoreInvariantSuite
import SeLe4n.Kernel.Scheduler.Invariant.PerCoreInvariantSuiteInventory
import SeLe4n.Platform.Boot
import SeLe4n.Kernel.QueueLabels.Entry
import SeLe4n.Testing.TheoremLivenessWitnesses

/-!
# The Tier 3 Lean surface checks

The elaborated half of the Tier 3 invariant surface
(`scripts/test_tier3_invariant_surface.sh`): each section is the Lean check one
group of Tier 3 anchors carries, so a renamed or removed declaration, or a
statement that no longer has the shape a `#check` or `example` asks for, fails
this module's build.  Tier 3 builds it (`lake build tests.InvariantSurfaceChecks`)
and the theorem-liveness gate reads the names it uses as anchors, the same class
as the Tier 3 anchor lines, not as code roots (WS-SX SX47, D75).  Each
section's rationale is the comment above its group in the Tier 3 script, which
names the section.  A section is never left in a shell heredoc: a heredoc is
shell text that neither Lake nor the gate reads.
-/

/-! ## The gate's planted snippet witness

`snippetNamedWitness` is named here and nowhere else, so the theorem-liveness
gate must find it live only through this module (an anchor), never through a
code root. -/
section LivenessGateWitness
#check @SeLe4n.Testing.TheoremLivenessWitnesses.snippetNamedWitness
end LivenessGateWitness

/-! ## `EndpointCallFootprintFold` -/
section EndpointCallFootprintFold
open SeLe4n.Kernel.Concurrency
#check @SeLe4n.Kernel.lockSet_endpointCallWithCaps_eq_call_some
#check @SeLe4n.Kernel.endpointCallWithCaps_lockSet_correct
end EndpointCallFootprintFold

/-! ## `CrossCoreCancellationNI` -/
section CrossCoreCancellationNI
open SeLe4n.Kernel
#check @cancelIpcBlockingOnCore_cancellation_NI
#check @cancelIpcBlockingOnCore_cancellation_NI_smp
#check @cancelIpcBlocking_preserves_projection_high
#check @cancelIpcBlocking_preserves_projectionOnCore_high
end CrossCoreCancellationNI

/-! ## `ChainFootprint` -/
section ChainFootprint
#check @SeLe4n.Platform.FdtNode.statusIsOperational
#check @SeLe4n.Platform.FdtNode.isMemoryNode
#check @SeLe4n.Platform.memoryNodeReg?
#check @SeLe4n.Platform.translateThroughFdtRanges
#check @SeLe4n.Platform.FdtAddressContext.forChildren
#check @SeLe4n.Platform.findMemoryRegPropertyChecked_eq_memoryNodeReg?
#check @SeLe4n.Kernel.Concurrency.LockSet.lockAcquireSequence_ordered
#check @SeLe4n.Kernel.Concurrency.LockSet.lockAcquireSequence_eq_pairs_of_pairwise_le
end ChainFootprint

/-! ## `CSpaceWalkFootprint` -/
section CSpaceWalkFootprint
#check @SeLe4n.Kernel.declaredLockSetForCSpaceWalk_some_size_le
#check @SeLe4n.Kernel.declaredLockSetForCSpaceWalk_none_of_gt
#check @SeLe4n.Kernel.declaredLockSetForCSpaceWalk_single_level
#check @SeLe4n.Kernel.mem_cspaceWalkLockSet_missing
#check @SeLe4n.Kernel.cspaceWalkPath_no_root
#check @SeLe4n.Kernel.cspaceWalkPath_cons
#check @SeLe4n.Kernel.cspaceWalkPath_dropLast_cnode
#check @SeLe4n.Kernel.cspaceWalk_conflicts_with_delete
end CSpaceWalkFootprint

/-! ## `LockSetForSyscallOperands` -/
section LockSetForSyscallOperands
open SeLe4n.Kernel.Concurrency
#check @SyscallLockOperands
#check @SyscallLockOperands.ofThreadTarget
#check @SyscallLockOperands.ofObjectTarget
#check @lockSetForSyscall
#check @lockSetForSyscall_tcbSuspend
#check @lockSetForSyscall_tcbSuspend_ofThreadTarget
#check @lockSetForSyscall_tcbSuspend_no_target
#check @lockSetForSyscall_undeclared_none
end LockSetForSyscallOperands

/-! ## `LockSetTransitions` -/
section LockSetTransitions
open SeLe4n.Kernel.Concurrency
#check @lockSet_cspaceMint_stateLevel_write_mem
#check @lockSet_cspaceCopy_stateLevel_write_mem
#check @lockSet_cspaceMove_stateLevel_write_mem
#check @lockSet_cspaceDelete_stateLevel_write_mem
#check @lockSet_mintReplyCap_stateLevel_write_mem
#check @capabilityOps_footprints_share_serialization
end LockSetTransitions

/-! ## `IpcHotPathFootprints` -/
section IpcHotPathFootprints
open SeLe4n.Kernel.Concurrency
open SeLe4n.Kernel
#check @SyscallLockOperands.ofReplyTarget
#check @declaredFootprintSyscall
#check @declaredFootprintSyscall_declared_set
#check @lockSetForSyscall_ofThreadTarget_undeclared
#check @lockSetForSyscall_send
#check @lockSetForSyscall_call
#check @lockSetForSyscall_receive
#check @lockSetForSyscall_reply
#check @lockSetForSyscall_replyRecv
#check @lockSetForSyscall_notificationSignal
#check @lockSetForSyscall_notificationWait
#check @lockSetForSyscall_send_isSome_iff
#check @lockSetForSyscall_call_isSome_iff
#check @lockSetForSyscall_receive_isSome_iff
#check @lockSetForSyscall_reply_isSome_iff
#check @lockSetForSyscall_replyRecv_isSome_iff
#check @lockSetForSyscall_notificationSignal_isSome_iff
#check @lockSetForSyscall_notificationWait_isSome_iff
#check @lockSetForSyscall_isSome_implies_caller_resolves
#check @lockSetForSyscall_send_covers_writes
#check @lockSetForSyscall_send_covers_capsWrites
#check @lockSetForSyscall_call_covers_writes
#check @lockSetForSyscall_call_covers_capsWrites
#check @lockSetForSyscall_receive_covers_writes
#check @lockSetForSyscall_receive_covers_capsWrites
#check @lockSetForSyscall_reply_covers_writes
#check @lockSetForSyscall_replyRecv_covers_writes
#check @lockSetForSyscall_replyRecv_covers_capsWrites
#check @lockSetForSyscall_notificationSignal_covers_writes
#check @lockSetForSyscall_notificationSignal_covers_boundDelivery
#check @lockSetForSyscall_notificationWait_covers_writes
#check @lockSetForSyscall_send_object_writes_declared
#check @lockSetForSyscall_call_object_writes_declared
#check @lockSet_endpointReceiveOnCore
#check @lockSet_endpointReceiveOnCore_covers_cdt
#check @lockSet_endpointReceiveOnCore_covers_capsDestination
#check @lockSet_endpointReplyRecvOnCore_covers_cdt
#check @replyAnsweredCaller?
#check @lockSet_endpointReceive_stateLevel_write_mem
#check @lockSet_replyRecv_stateLevel_write_mem
#check @capsCarryingIpcArms_footprints_share_serialization
#check @lockSet_endpointSend_endpoint_write_mem
#check @lockSet_endpointCall_endpoint_write_mem
#check @lockSet_endpointReceive_endpoint_write_mem
#check @lockSet_replyRecv_endpoint_write_mem
#check @lockSet_notificationWait_notification_write_mem
end IpcHotPathFootprints

/-! ## `ReplyRecvBoundNotification` -/
section ReplyRecvBoundNotification
open SeLe4n.Kernel
open SeLe4n.Kernel.Concurrency
#check @replyRecvCompletesSignalArm
#check @replyRecvCompletesSignalArm_split
#check @replyRecvCompletesSignalArm_cases
#check @replyRecvCompletesSignalArm_mappingStage
#check @replyRecvCompletesSignalArm_stepCovers
#check @replyRecvCompletesSignalArm_recordsStage
#check @replyRecvCompletesSignalArm_runQueueEntryStage
#check @replyRecvCompletesSignalArm_readyKeptStage
#check @replyRecvCompletesSignalArm_preserves_ipcInvariantFull
#check @replyRecvCompletesSignalArm_coversWrites
#check @replyRecvCompletesSignalArm_completes
#check @replyTransferOnCoreChecked_keeps_receiveCompletesSignal
#check @notificationsAndBindingsKept.of_replyTransferOnCoreChecked
#check @replyTransferOnCore_preserves_ipcInvariantFull
#check @notificationWaitOnCore_consumed_runQueueStage
#check @schedLockSet_replyRecvArmOnCore
#check @schedLockSet_replyRecvTransferOnCore_subset_arm
#check @schedLockSet_replyRecvArmOnCore_coversTransfer
#check @lockSetForSyscall_replyRecv_covers_boundNotification
#check @lockSetForSyscall_replyRecv_covers_donationContext
#check @lockSetForSyscall_receive_covers_donationContext
#check @lockSetForSyscall_receive_covers_returnContext
#check @receiveReturnContext?
#check @receiveLegState_queues
#check @receiveReturnSchedContext_scheduler_frame
#check @maybeReturnSchedContextFast_eq
#check @receiveReturnSchedContextFast_eq
#check @replyTransferOnCoreChecked_homeCoresKept
#check @replyTransferOnCoreChecked_objects_invExt
#check @replyRecv_boundCode_of_completes
#check @replyRecvDonationCores_eq_home_of_completes
#check @replyRecvDonationContext_superset
#check @notificationsAndBindingsKept.of_replyRecvPopDonation
#check @notificationsAndBindingsKept.of_replyRecvBeforeReceive
#check @replyRecvReturnContext_superset
#check @lockSetForSyscall_replyRecv_covers_returnContext
#check @receiveReturnSchedContext_callDonationGuard
#check @ntfnContextsAgree.of_notificationsAndBindingsKept
#check @notificationContext?_congr
#check @notificationsBackward_of_kindPreservingAt
#check @cancelReplyHolder_ntfnContextsAgree
#check @cancelRecvBusyReply_ntfnContextsAgree
#check @cancelRecvBusyReply_signalDonationContext?
#check @signalDonationContext?_congr
#check @receiveCompletion_signalDonationContext?_eq
#check @cancelRecvBusyReply_boundNotificationCode
#check @cancelRecvBusyReply_receiverBoundNotification
#check @cancelRecvBusyReply_receiverBoundNotification?
#check @receiveCompletion_receiverBoundNotification?_eq
#check @lockSetForSyscall_receive_covers_completedNotification
#check @sendSignalOnCore
#check @signalWokenThread?
#check @donateToSignalled
#check @notificationContext?
#check @bindingLabelsEqual.notificationContext
#check @notificationLabelsAgree_signalWokenThread
#check @notificationWaitCrossCoreDispatchChecked_label_of_ok
#check @maybeDonateSchedContextFast_eq
#check @donateToSignalled_declassificationAuditLog_eq
#check @sendSignalOnCore_error_state
#check @OnContextStack
#check @contextLendersLabelsEqual
#check @contextLendersLabelsEqual_of_no_stacks
#check @schedLockSet_endpointCallOnCore_coversWrites
#check @schedLockSet_endpointReceiveOnCore_coversWrites
#check @receiveCallTakesInPlace_lendsNothing
#check @replyRecvRendezvousChainCores
#check @lendSchedContextInPlace
#check @applyRendezvousCallDonation_lendInPlace
#check @lendSchedContextInPlace_msg
#check @lendSchedContextInPlace_ipcStateCarried
#check @OnContextStack_iff_views
#check @contextLendersLabelsEqual_iff_views
#check @contextStacksShrink
#check @contextLendersLabelsEqual_of_shrink
#check @contextStackViewsAgree
#check @contextLendersLabelsEqual_of_viewsAgree
#check @contextStackViewsAgree_of_chainFrame
#check @contextStackLinksShrink
#check @contextLendersLabelsEqual_of_linksShrink
#check @contextLendersLabelsEqual_of_push
#check @not_onContextStack_of_next_none
#check @cutReplyFrameOut_preserves_lendingLabelsEqual
#check @removeCallerReplyFrame_preserves_lendingLabelsEqual
#check @returnDonatedSchedContext_preserves_lendingLabelsEqual
#check @donateSchedContext_preserves_lendingLabelsEqual
#check @donateSchedContextInPlace_preserves_lendingLabelsEqual
#check @returnUnheldSchedContext_preserves_lendingLabelsEqual
#check @severUnheldSchedContext_preserves_lendingLabelsEqual
#check @cutHeadFrameKeepingContext_preserves_lendingLabelsEqual
#check @schedContextUnbindReply_preserves_lendingLabelsEqual
#check @storeReplyLeg_preserves_lendingLabelsEqual
#check @linkReply_preserves_lendingLabelsEqual
#check @linkCallerReply_preserves_lendingLabelsEqual
#check @lendingLabelsEqual_of_linksShrinkOff
#check @chainObjectsKept.endpointQueuePopHead
#check @chainObjectsKept.endpointQueueEnqueue
#check @linkServerStashedReply_preserves_lendingLabelsEqual
#check @storeCallRendezvous_preserves_lendingLabelsEqual
#check @storeCallRendezvousReady_preserves_lendingLabelsEqual
#check @storeReceiveCallReady_preserves_lendingLabelsEqual
#check @receiveCallTakeState_preserves_lendingLabelsEqual
#check @endpointCall_preserves_lendingLabelsEqual
#check @endpointCallOnCore_preserves_lendingLabelsEqual
#check @endpointReceiveDual_preserves_lendingLabelsEqual
#check @endpointReceiveDualOnCore_preserves_lendingLabelsEqual
#check @cleanupPreReceiveDonationMigrated_preserves_lendingLabelsEqual
#check @LendersStage
#check @LendersPremises
#check @LendersStage.of_linksShrink
#check @LendersStage.entryTail
#check @contextStackViewsAgree_of_objectsAgreeOffYield
#check @chainObjectsKept.settleResidencyAt
#check @perCoreRescheduleEntryState_lendersStage
#check @fpAccessEntryState_lendersStage
#check @contextStackViewsAgree_insert
#check @LendersFrame.rewriteObject_schedContext
#check @LendersFrame.timeoutThread
#check @LendersFrame.timerTickOnCore
#check @perCoreTimerTickEntryState_lendersStage
#check @LendersStep.schedContextBindPerform
#check @LendersStep.sendSignalOnCore
#check @interruptEntryState_lendersStage
#check @chainObjectsKept.receiveTransferCaps
#check @chainObjectsKept.propagatePipChainCrossCore
#check @applyCallDonation_preserves_lendingLabelsEqual
#check @endpointCallWithCapsOnCore_preserves_lendingLabelsEqual
#check @endpointCallCrossCoreDispatch_preserves_lendingLabelsEqual
#check @endpointCallCrossCoreDispatchChecked_preserves_lendingLabelsEqual
#check @FaultLendPremises
#check @faultDeliverOnCoreChecked_preserves_lendingLabelsEqual
#check @faultEntryState_lendersStage
#check @unknownSyscallEntryState_lendersStage
#check @applyReceiveRendezvousHandoff_preserves_lendingLabelsEqual
#check @endpointReceiveDualWithCapsOnCore_preserves_lendingLabelsEqual
#check @chainObjectsKept.endpointSendDualOnCore
#check @endpointSendCrossCoreDispatchChecked_lendersStage
#check @LendersStep.notificationSignalBoundCrossCoreDispatchChecked
#check @LendersStep.notificationSignalDeclassifiedCrossCoreDispatch
#check @LendersStep.cancelIpcKeepingContexts
#check @LendersStep.suspendCancelRevert
#check @LendersStep.cancelReplyHolder
#check @chainObjectsKept.notificationWaitOnCore
#check @LendersFrame.notificationWaitCrossCoreDispatchChecked
#check @LendersStep.schedContextReturnPerform
#check @LendersStep.maybeReturnSchedContext
#check @LendersStep.receiveReturnSchedContext
#check @LendersStep.maybeDonateSchedContext_ofNotificationLabel
#check @LendersStep.completeSignalArm
#check @LendersStep.applyReplyDonationOnCore
#check @LendersFrame.endpointReplyOnCore
#check @LendersStep.endpointReplyCrossCoreDispatchChecked
#check @LendersStep.faultReplyOnCore
#check @LendersStep.replyTransferOnCoreChecked
#check @ReceiveLendersPremises
#check @receiveResolvedArm_lendersStage
#check @LendersStep.replyRecvCompletesSignalArm
#check @LendersStep.replyRecvPopDonation
#check @replyRecvPostReceiveDonation_preserves_lendingLabelsEqual
#check @ReplyRecvLendersPremises
#check @endpointReplyRecvAnsweringOnCore_lendersStage
#check @replyRecvTransferOnCore_lendersStage
#check @chainObjectsKept.cspaceMove
#check @LendersFrame.cspaceMintWithCdt
#check @LendersFrame.registerService
#check @LendersFrame.declassifyObjectFromCore
#check @LendersDispatchPremises
#check @clearStashStage_lendersStage
#check @dispatchWithCapChecked_lendersStage_of_capabilityOnly
#check @LendersFrame.yieldOnCore
#check @applySyscallTaint_lendersStage
#check @dispatchSyscallChecked_lendersStage_of_capabilityOnly
#check @chainObjectsKept.mintReplyCapWithCdt
#check @LendersFrame.setPriorityOnCore
#check @LendersFrame.schedContextYieldToOnCore
#check @LendersFrame.updateSchedContext_clearHead
#check @LendersFrame.schedContextUnbindReply
#check @LendersFrame.schedContextUnbindAllOnCore
#check @LendersFrame.schedContextConfigure
#check @LendersFrame.schedControlConfigure
#check @LendersFrame.setThreadCpuAffinityOnCore
#check @LendersFrame.vspaceMapOrRemapFromFrameCap
#check @LendersFrame.vspaceUnmapFrameCap
#check @LendersFrame.pageTableMap
#check @LendersFrame.pageTableUnmap
#check @LendersFrame.irqControlGetFromCap
#check @LendersStep.suspendThreadOnCore
#check @LendersFrame.resumeThreadOnCore
#check @LendersStep.restartThreadOnCore
#check @LendersFrame.untypedRetypeFromCap
#check @contextStackLinksShrink_of_finaliseWrite
#check @LendersStep.finaliseFinalObject
#check @LendersStep.retireFinalisedObject
#check @LendersStep.cspaceDeleteSlotZombie
#check @LendersStep.cspaceRevokeCdtFinalising
#check @LendersStep.copyThreadSpacesZombie
#check @LendersFrame.setIPCBufferOp
#check @LendersStep.irqHandlerSetNotification
#check @LendersStep.irqHandlerClear
#check @dispatchCapabilityOnly_lendersStep
#check @dispatchWithCapChecked_lendersStage
#check @dispatchSyscallChecked_lendersStage
#check @syscallEntryChecked_lendersStage
#check @syscallDispatchFromAbi_lendersStage
#check @syscallDispatchCrossCoreStep_lendersStage
#check @syscallDispatchEntryState_lendersStage
#check @sendSignalOnCore_snd
#check @sendSignalOnCore_induct
#check @sendSignalOnCore_preserves_ipcInvariantFull
#check @notificationSignalBoundOnCore_schedLinkFrame
#check @notificationSignalOnCore_schedLinkFrame
#check @SchedLinkFrame.endpointQueueRemoveDual
#check @schedContextBindPerform_preserves_objects_invExt
#check @maybeDonateSchedContext_preserves_objects_invExt
#check @signalWokenThread?_not_blockedOnReply
#check @notificationSignalBoundCrossCoreDispatchChecked_induct
#check @sendSignalOnCore_stepCovers
#check @sendSignalOnCore_runQueueStage
#check @sendSignalOnCore_mappingStage
#check @sendSignalOnCore_recordsStage
#check @sendSignalOnCore_savedRegsKept
#check @notificationSignalBoundOnCore_ntfnContextsAgree
#check @notificationSignalBoundOnCore_signalDonationCores_eq
#check @notificationSignalBoundOnCore_signalDonationContext?_eq
#check @signalWakeDonationCores
#check @signalWakeDonationContext?
#check @schedLockSet_sendSignalOnCore_coversWrites
#check @footprintCoversWrites_of_cores_subset
#check @interruptReplenishCores
#check @schedContextBindPerform_lowEquivalent
#check @schedContextBind_lowEquivalent
#check @maybeDonateSchedContext_lowEquivalent
#check @boundSignalHidden.woken
#check @sendSignalOnCore_lowEquivalent
#check @lockSetForSyscall_notificationSignal_covers_donationContext
#check @notificationSignalDeclassifiedCrossCoreDispatch_induct
#check @notificationSignalDeclassifiedCrossCoreDispatch_snd
#check @notificationSignalDeclassifiedCrossCoreDispatch_preserves_ipcInvariantFull
#check @notificationSignalDeclassifiedCrossCoreDispatch_stepCovers
#check @notificationSignalDeclassifiedCrossCoreDispatch_runQueueStage
#check @notificationSignalDeclassifiedCrossCoreDispatch_recordsStage
#check @notificationSignalDeclassifiedCrossCoreDispatch_mappingStage
#check @maybeDonateSchedContext_onlyObjectsSchedulerDiffer
#check @maybeDonateSchedContext_declassificationAuditLog_eq
#check @maybeDonateSchedContextFast_eq_code
#check @maybeReturnSchedContext
#check @maybeReturnSchedContextFast_eq
#check @maybeReturnSchedContext_cases
#check @maybeReturnSchedContext_induct
#check @maybeReturnSchedContext_of_guard_false
#check @maybeReturnSchedContext_objects
#check @maybeReturnSchedContext_objects_invExt
#check @maybeReturnSchedContext_scheduler_frame
#check @maybeReturnSchedContext_runSlots
#check @schedContextReturnAdmittedCodes
#check @schedContextReturnAdmitted_eq_codes
#check @signalReturnContext?_purgeCores
#check @signalReturnGuard_congr
#check @signalReturnReplenishCores
#check @signalReturnContext?
#check @notificationWaitOnCore_blocked_cases
#check @notificationWaitOnCore_blocked_frames
#check @notificationWaitOnCore_blocked_signalReturn_eq
#check @linkNtfnWaiter_schedFrames
#check @bindingLinksAgree.getTcb?_binding
#check @maybeReturnSchedContext_coversWrites
#check @waitReturnReplenishCores
#check @schedLockSet_notificationWaitOnCore_contains_return_writes
#check @maybeReturnSchedContext_preserves_ipcInvariantFull
#check @maybeReturnSchedContext_stepCovers
#check @maybeReturnSchedContext_runQueueEntryStage
#check @maybeReturnSchedContext_mappingStage
#check @maybeReturnSchedContext_recordsStage
#check @maybeReturnSchedContext_readyKeptStage
#check @notificationPending
#check @waitCompletionContext?
#check @notificationWaitOnCore_notificationPending
#check @completeSignalArm_consumed_waitCompletionContext?_eq
#check @notificationWaitOnCore_blocked_waitCompletionContext?_eq
#check @lockSetForSyscall_notificationWait_covers_completionContext
#check @endpointReplyRecvCheckedArmR_eq_general
#check @endpointReplyRecvLongCheckedArmR_eq_general
#check @replyRecvSignalArmR
#check @replyRecvSignalArmR_eq
#check @replyRecvLongSignalArmR
#check @replyRecvLongSignalArmR_eq
#check @replyRecvSignalLeg_eq
#check @resolveReplyRecvK_eq_of
#check @replyWordOr_regMessageRegs_body
#check @replyWordOr_extractMessageRegisters
#check @replyTransferOnCoreChecked_congr_words
#check @Architecture.decodeFaultReply_congr
#check @endpointReplyLongCheckedArmR_eq_general
#check @LendersStep
#check @LendersStep.of_frame
#check @LendersFrame.andThenStep
#check @LendersStep.of_insert
#check @LendersStep.updateTcb_grow
#check @LendersStep.rewriteObject_schedContext_grow
#check @calledFrame_labelEq
#check @answeredFrame_labelEq
#check @LendersStep.schedContextBind
#check @LendersStep.schedContextBindNotification
#check @LendersStep.finaliseReplyCancel
#check @LendersStep.finaliseReplyUnheldPop
#check @LendersFrame.of_finaliseFrame
#check @LendersStep.popUnheldReplyHead
#check @LendersStep.returnDonationToCancelledCaller
#check @LendersStep.cancelReceiveBusyReply
#check @LendersStep.endpointReplyCrossCoreDispatch
#check @LendersStep.maybeDonateSchedContext
#check @LendersStep.keepDonatedSchedContextResolved
#check @LendersStep.returnDonatedSchedContextResolved
#check @endpointReceiveDualWithCapsOnCore_dequeued_cases
#check @endpointReceiveDualWithCapsOnCore_dequeued_labelEq
#check @dispatchCapabilityOnlyChecked_bindLabels
#check @dispatchCapabilityOnlyChecked_lendersStep
end ReplyRecvBoundNotification

/-! ## `SyscallSeamBracket` -/
section SyscallSeamBracket
open SeLe4n.Kernel
#check @abiEntryPlan
#check @abiEntryPlan_dispatches
#check @abiEntryGate
#check @abiEntryPayload
#check @abiEntryLockOperands
#check @abiEntryLockOperands_caller
#check @abiEntryLockOperands_tcbSuspend_target_valid
#check @declaredLockSetForAbiEntry
#check @declaredLockSetForAbiEntry_binds_decode
#check @syscallDispatchCrossCoreStep
#check @syscallDispatchCrossCoreStep_coversWrites
#check @syscallDispatchBracket
#check @syscallDispatchCrossCoreBracketedStep
#check @syscallDispatchCrossCoreBracketedStep_run
end SyscallSeamBracket

/-! ## `CapsTransferFootprintClosure` -/
section CapsTransferFootprintClosure
open SeLe4n.Kernel
#check @rendezvousCapsDestination?
#check @endpointSendDualWithCaps_writes_destination
#check @endpointCallWithCaps_writes_destination
#check @lockSet_endpointSendOnCore
#check @lockSet_endpointSendOnCore_correct
#check @lockSet_endpointSendOnCore_covers_capsDestination
#check @lockSet_endpointSendOnCore_covers_cdt
#check @lockSet_endpointCallOnCore_covers_capsDestination
#check @lockSet_endpointCallOnCore_covers_cdt
#check @lockSet_endpointCallOnCore_capless
#check @endpointSendDualWithCaps_object_writes_declared
#check @endpointCallWithCaps_object_writes_declared
end CapsTransferFootprintClosure

/-! ## `CoreInvariantSurface` -/
section CoreInvariantSurface
#check @SeLe4n.Kernel.schedule_preserves_schedulerInvariantBundle
#check @SeLe4n.Kernel.timerTick_preserves_schedulerInvariantBundle
#check @SeLe4n.Kernel.cspaceMint_preserves_capabilityBundleOffCoverage
#check @SeLe4n.Kernel.cspaceRevoke_preserves_capabilityInvariantBundle
#check @SeLe4n.Kernel.untypedRetypeObject_preserves_capabilityInvariantBundle
#check @SeLe4n.Kernel.untypedRetypeFromCap_preserves_capabilityInvariantBundle
#check @SeLe4n.Kernel.endpointSendDual_preserves_ipcInvariant
#check @SeLe4n.Kernel.revokeService_preserves_registryInvariant
#check @SeLe4n.Kernel.Architecture.vspaceMapPage_success_preserves_vspaceInvariantBundle
#check @SeLe4n.Kernel.step_preserves_projection
#check @SeLe4n.Kernel.composedNonInterference_step
-- WS-J1-D: New decode/dispatch NI theorems
#check @SeLe4n.Kernel.Architecture.registerDecodeConsistent
#check @SeLe4n.Kernel.Architecture.registerDecodeConsistent_of_proofLayerInvariantBundle
#check @SeLe4n.Kernel.syscallEntryChecked_preserves_proofLayerInvariantBundle
#check @SeLe4n.Kernel.decodeSyscallArgs_preserves_lowEquivalent
#check @SeLe4n.Kernel.lookupThreadRegisterContext_preserves_lowEquivalent
#check @SeLe4n.Kernel.syscallLookupCap_preserves_projection
-- WS-K-A: Message register extraction theorems
-- W3: encodeMsgRegs and decodeMsgRegs_roundtrip removed (dead code — identity function)
#check @SeLe4n.Kernel.Architecture.RegisterDecode.decodeMsgRegs_length
#check @SeLe4n.Kernel.Architecture.RegisterDecode.decode_components_roundtrip
-- WS-K-B: Per-syscall argument decode structures, functions, and theorems
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.requireMsgReg
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.requireMsgReg_error_iff
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.requireMsgReg_ok_iff
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.CSpaceMintArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.CSpaceCopyArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.CSpaceMoveArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.CSpaceDeleteArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.VSpaceMapArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.VSpaceUnifyInstructionArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeCSpaceMintArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeCSpaceCopyArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeCSpaceMoveArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeCSpaceDeleteArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodePageMapArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeVSpaceUnifyInstructionArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeCSpaceMintArgs_error_iff
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeCSpaceCopyArgs_error_iff
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeCSpaceMoveArgs_error_iff
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeCSpaceDeleteArgs_error_iff
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodePageMapArgs_eq_by
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeVSpaceUnifyInstructionArgs_error_iff

-- WS-K-D: Lifecycle and VSpace dispatch helpers
-- W3: objectOfTypeTag_type and objectOfTypeTag_error_iff removed (dead code)
#check @SeLe4n.Model.PagePermissions.ofNat
#check @SeLe4n.Model.PagePermissions.toNat
#check @SeLe4n.Model.PagePermissions.ofNat_toNat_roundtrip
#check @SeLe4n.Kernel.lifecycleRetypeAuthority_of_target
#check @SeLe4n.Kernel.dispatchWithCapChecked_untypedRetype_delegates
#check @SeLe4n.Kernel.dispatchWithCapChecked_vspaceMap_delegates
#check @SeLe4n.Kernel.dispatchWithCapChecked_vspaceUnmap_delegates
-- WS-K-E/Q1: IPC message population (ServiceConfig, serviceStart/Stop dispatch removed in Q1)
#check @SeLe4n.Kernel.Architecture.RegisterDecode.extractMessageRegisters
#check @SeLe4n.Kernel.Architecture.RegisterDecode.extractMessageRegisters_length
#check @SeLe4n.Kernel.Architecture.RegisterDecode.extractMessageRegisters_ipc_bounded
#check @SeLe4n.Kernel.dispatchWithCapChecked_call_uses_crossCoreDispatch
#check @SeLe4n.Kernel.dispatchWithCapChecked_reply_populates_msg
-- WS-K-F1: Per-syscall encode functions
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.encodeCSpaceMintArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.encodeCSpaceCopyArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.encodeCSpaceMoveArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.encodeCSpaceDeleteArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.encodePageMapArgs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.encodeVSpaceUnifyInstructionArgs
-- WS-K-F2: Layer 2 round-trip proofs
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeCSpaceMintArgs_roundtrip
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeCSpaceCopyArgs_roundtrip
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeCSpaceMoveArgs_roundtrip
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeCSpaceDeleteArgs_roundtrip
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeUntypedRetypeArgs_roundtrip
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodePageMapArgs_roundtrip
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decodeVSpaceUnifyInstructionArgs_roundtrip
#check @SeLe4n.Kernel.Architecture.SyscallArgDecode.decode_layer2_roundtrip_all
-- WS-K-F3: Layer 1 extraction round-trip
#check @SeLe4n.Kernel.Architecture.RegisterDecode.extractMessageRegisters_roundtrip
-- WS-K-F4: Dispatch decode purity
#check @SeLe4n.Kernel.dispatchWithCapChecked_layer2_decode_pure
-- WS-K-F5: Lifecycle NI proofs
#check @SeLe4n.Kernel.retypeFromUntyped_preserves_lowEquivalent
-- WS-K-F6: NI coverage verification
#check @SeLe4n.Kernel.syscallNI_coverage_witness
-- WS-K-G (v0.16.7): Lifecycle NI composition
#check @SeLe4n.Kernel.cspaceRevoke_preserves_projection
-- WS-Z Phase Z2: CBS Budget Engine invariants and preservation
#check @SeLe4n.Kernel.budgetWithinBounds
#check @SeLe4n.Kernel.replenishmentListWellFormed
#check @SeLe4n.Kernel.replenishmentAmountsBounded
#check @SeLe4n.Kernel.schedContextWellFormed
#check @SeLe4n.Kernel.refillsConserved
#check @SeLe4n.Kernel.chargeBudget_preserves_schedContextWellFormed
#check @SeLe4n.Kernel.releaseReadyHead_preserves_schedContextWellFormed
#check @SeLe4n.Kernel.refillNew_schedContextWellFormed
#check @SeLe4n.Kernel.refillUpdate_schedContextWellFormed
#check @SeLe4n.Kernel.refill_window_bound
-- WS-Z Phase Z3: Replenishment Queue invariants and preservation
#check @SeLe4n.Kernel.replenishQueueSorted
#check @SeLe4n.Kernel.replenishQueueSizeConsistent
#check @SeLe4n.Kernel.replenishQueueConsistent
#check @SeLe4n.Kernel.insert_preserves_sorted
#check @SeLe4n.Kernel.popDue_preserves_sorted
#check @SeLe4n.Kernel.popDue_sizeConsistent
#check @SeLe4n.Kernel.remove_preserves_sorted
#check @SeLe4n.Kernel.filter_preserves_pairwiseSortedBy
#check @SeLe4n.Kernel.insertSorted_length
#check @SeLe4n.Kernel.insert_sizeConsistent
#check @SeLe4n.Kernel.remove_sizeConsistent
#check @SeLe4n.Kernel.empty_sorted
#check @SeLe4n.Kernel.empty_consistent
-- WS-Z Phase Z4: Scheduler Integration invariants, operations, and preservation
#check @SeLe4n.Kernel.budgetPositive
#check @SeLe4n.Kernel.currentBudgetPositive
#check @SeLe4n.Kernel.schedContextsWellFormed
#check @SeLe4n.Kernel.replenishQueueValid
#check @SeLe4n.Kernel.schedContextBindingConsistent
#check @SeLe4n.Kernel.effectiveParamsMatchRunQueue
#check @SeLe4n.Kernel.schedulerInvariantBundleExtended
-- WS-RC R5.C.1: effectivePriority retired (full deprecation); only
-- effectiveSchedParams remains as the canonical scheduling-param API.
#check @SeLe4n.Kernel.effectiveSchedParams
#check @SeLe4n.Kernel.hasSufficientBudget
#check @SeLe4n.Kernel.chooseThreadEffective
#check @SeLe4n.Kernel.timerTickBudget
#check @SeLe4n.Kernel.scheduleEffective
#check @SeLe4n.Kernel.handleYieldWithBudget
#check @SeLe4n.Kernel.chooseThreadEffective_state_unchanged
#check @SeLe4n.Kernel.budgetPositive_subset
#check @SeLe4n.Kernel.effectiveSchedParams_unbound_legacy
#check @SeLe4n.Kernel.hasSufficientBudget_unbound_legacy
-- D5: Bounded Latency Theorem surface anchors
#check @SeLe4n.Kernel.Liveness.WCRTHypotheses
#check @SeLe4n.Kernel.Liveness.wcrtBound
#check @SeLe4n.Kernel.Liveness.wcrtBound_unfold
#check @SeLe4n.Kernel.Liveness.countHigherOrEqual_mono_threshold
#check @SeLe4n.Kernel.Liveness.pip_enhanced_wcrt_le_base
#check @SeLe4n.Kernel.Liveness.domainRotationTotal_le_bound
#check @SeLe4n.Kernel.Liveness.fifoProgressBound
#check @SeLe4n.Kernel.Liveness.bandExhaustionBound
-- AF1: New theorems and renames
#check @SeLe4n.Kernel.PriorityInheritance.blockingChain_step
#check @SeLe4n.Kernel.PriorityInheritance.blockingChain_congr
#check @SeLe4n.Kernel.PriorityInheritance.blockingAcyclic_frame
#check @SeLe4n.Kernel.PriorityInheritance.pip_congruence
#check @SeLe4n.Kernel.PriorityInheritance.pip_revert_congruence
#check @SeLe4n.Kernel.crossSubsystemInvariant_to_blockingAcyclic
end CoreInvariantSurface

/-! ## `ConcurrencyFoundation` -/
section ConcurrencyFoundation
-- SM0.E — CoreId enumeration
#check @SeLe4n.Kernel.Concurrency.numCores
#check @SeLe4n.Kernel.Concurrency.CoreId
#check @SeLe4n.Kernel.Concurrency.bootCoreId
#check @SeLe4n.Kernel.Concurrency.allCores
#check @SeLe4n.Kernel.Concurrency.numCores_pos
#check @SeLe4n.Kernel.Concurrency.allCores_length
#check @SeLe4n.Kernel.Concurrency.allCores_nodup
#check @SeLe4n.Kernel.Concurrency.bootCoreId_valid
-- SM0.F — SharingDomain
#check @SeLe4n.Kernel.Concurrency.SharingDomain
#check @SeLe4n.Kernel.Concurrency.dsbForSharing
#check @SeLe4n.Kernel.Concurrency.dsbStForSharing
#check @SeLe4n.Kernel.Concurrency.dsbForSharing_injective
#check @SeLe4n.Kernel.Concurrency.dsbStForSharing_injective
-- SM0.H — SgiKind
#check @SeLe4n.Kernel.Concurrency.SgiKind
#check @SeLe4n.Kernel.Concurrency.SgiKind.toIntid
#check @SeLe4n.Kernel.Concurrency.SgiKind.toIntid_injective
#check @SeLe4n.Kernel.Concurrency.SgiKind.toIntid_in_range
-- SM0.I — LockKind / LockId / BklState
#check @SeLe4n.Kernel.Concurrency.LockKind
#check @SeLe4n.Kernel.Concurrency.LockKind.level
#check @SeLe4n.Kernel.Concurrency.LockKind.level_strictMono
#check @SeLe4n.Kernel.Concurrency.LockKind.level_surjective
#check @SeLe4n.Kernel.Concurrency.LockKind.level_bounded
#check @SeLe4n.Kernel.Concurrency.LockId
#check @SeLe4n.Kernel.Concurrency.LockId.le_total
#check @SeLe4n.Kernel.Concurrency.LockId.le_refl
#check @SeLe4n.Kernel.Concurrency.LockId.le_trans
#check @SeLe4n.Kernel.Concurrency.LockId.le_antisymm
#check @SeLe4n.Kernel.Concurrency.LockId.lt_trichotomy
-- SM3.D.3 — LockId strict-order helpers (irreflexive / transitive / asymmetric).
#check @SeLe4n.Kernel.Concurrency.LockId.lt_irrefl
#check @SeLe4n.Kernel.Concurrency.LockId.lt_trans
#check @SeLe4n.Kernel.Concurrency.LockId.lt_asymm
#check @SeLe4n.Kernel.Concurrency.BklState
#check @SeLe4n.Kernel.Concurrency.bklHeldBy
#check @SeLe4n.Kernel.Concurrency.bklState_unique_owner
-- SM0.A/B — ArchAssumption 6-way machinery
#check @SeLe4n.Kernel.Architecture.ArchAssumption
#check @SeLe4n.Kernel.Architecture.assumptionInventory_count
#check @SeLe4n.Kernel.Architecture.archAssumptionConsumer_distinct_6
#check @SeLe4n.Kernel.Architecture.architecture_assumptions_index_total_6
-- SM0.C/D — AN12-B inventory hardening
#check @SeLe4n.Kernel.Concurrency.smpLatentInventory_identifiers_nodup
#check @SeLe4n.Kernel.Concurrency.smpLatentInventory_sourceTheorems_nodup
-- SM4.E — single-core witness retirement + retirement ledger
#check @SeLe4n.Platform.Boot.bootFromPlatform_smp_witness
#check @SeLe4n.Platform.Boot.bootFromPlatform_smp_currentAllNone
#check @SeLe4n.Kernel.Concurrency.smpRetiredInventory_count
#check @SeLe4n.Kernel.Concurrency.smpRetiredInventory_covers_latent
#check @SeLe4n.Kernel.Concurrency.smpRetiredInventory_identifiers_nodup
#check @SeLe4n.Kernel.Concurrency.smpRetiredInventory_anchor_nodup
#check @SeLe4n.Kernel.Concurrency.smpRetiredInventory_pathARetired_count
#check @SeLe4n.Kernel.Concurrency.smpRetiredInventory_perCoreBracketGated_count
-- SM4.G — per-core idle-thread bootstrap
-- WS-SM SM5.E: idleThreadId (+ injectivity) moved to SeLe4n.Kernel.Scheduler.IdleThread.
#check @SeLe4n.Kernel.idleThreadId_injective
#check @SeLe4n.Platform.Boot.bootFromPlatformWithIdleThreads_all_cores_have_idle
#check @SeLe4n.Platform.Boot.bootFromPlatformWithIdleThreads_schedulerInvariantBundle
#check @SeLe4n.Platform.Boot.bootFromPlatformWithIdleThreads_schedulerInvariantBundleFull
#check @SeLe4n.Platform.Boot.bootFromPlatformWithIdleThreads_currentThreadInActiveDomain
#check @SeLe4n.Platform.Boot.bootFromPlatformWithIdleThreads_valid
#check @SeLe4n.Platform.Boot.idleSlotsFreshAt
#check @SeLe4n.Platform.Boot.bootFromPlatformWithIdleThreads_preserves_platform_objects
#check @SeLe4n.Platform.Boot.idleSlotsFreshAt_of_initialObjects_below_base
-- Boot-path fail-open closure, idle store rows: the production boot stores
-- every core idle thread without queueing or dispatching it, and the boot
-- scheduler is characterised exactly, so idle dispatchability and empty queues
-- are proved of the boot state rather than assumed of it.
#check @SeLe4n.Platform.Boot.storeIdleThread
#check @SeLe4n.Platform.Boot.foldl_storeIdleThread_installs
#check @SeLe4n.Platform.Boot.foldl_storeIdleThread_scheduler
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreads
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreads_map_ok
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreads_rejects_invalid
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreads_currentAllNone
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreads_idle_resident
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreads_preserves_platform_objects
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreads_scheduler_eq
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreads_runQueueOnCore_eq
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreads_not_mem_runQueueOnCore
-- Boot-path fail-open closure, labeling rows: the labeling context fails
-- closed. The exact guard, its admissibility predicate (sentinel and idle
-- threads excluded), the production context, and the platform binding that
-- carries its source, with admission and validity as theorems.
#check @SeLe4n.Kernel.separationWitnessAdmissible
#check @SeLe4n.Kernel.separationWitnessAdmissible_iff
#check @SeLe4n.Kernel.separationWitnessAdmissible_idleThreadId
#check @SeLe4n.Kernel.verifiesDeclaredSeparation
#check @SeLe4n.Kernel.isInsecureDefaultContext_false_implies_labelNonTriviality
#check @SeLe4n.Kernel.isInsecureDefaultContext_false_implies_real_witness
#check @SeLe4n.Kernel.isInsecureDefaultContext_false_implies_witness_not_idle
#check @SeLe4n.Kernel.isInsecureDefaultContext_defaultLabelingContext
#check @SeLe4n.Kernel.isInsecureDefaultContext_testLabelingContext
#check @SeLe4n.Kernel.DeploymentLabeling
#check @SeLe4n.Kernel.deploymentLabelingContext
#check @SeLe4n.Kernel.isInsecureDefaultContext_deploymentLabelingContext
#check @SeLe4n.Kernel.upperWitnessIndex
#check @SeLe4n.Kernel.separationWitnessAdmissible_upperWitnessIndex
#check @SeLe4n.Kernel.confinedLabelingContext
#check @SeLe4n.Kernel.isInsecureDefaultContext_confinedLabelingContext
#check @SeLe4n.Kernel.confinedLabelingContext_confines
#check @SeLe4n.Kernel.harnessLabelingContext
#check @SeLe4n.Kernel.isInsecureDefaultContext_harnessLabelingContext
#check @SeLe4n.Platform.PlatformBinding.labeling
#check @SeLe4n.Platform.PlatformBinding.labeling_admitted
#check @SeLe4n.Platform.PlatformBinding.labeling_valid
#check @SeLe4n.Kernel.capTargetsReservedKernelObject
#check @SeLe4n.Kernel.syscallResolveCap_ok_not_reserved
#check @SeLe4n.Platform.Boot.bootObjectReferencesReservedIdleSlot
#check @SeLe4n.Platform.Boot.idleSlotsReserved_no_idle_references
#check @SeLe4n.Kernel.deploymentLabelingContext_policy_fields
#check @SeLe4n.Kernel.threadInactiveFlagConsistent
#check @SeLe4n.Kernel.threadStateConsistent_implies_threadInactiveFlagConsistent
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreads_threadInactiveFlagConsistent
#check @SeLe4n.Platform.Boot.declaredWitnessesInstalled
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreadsFor_allCores
#check @SeLe4n.Platform.PlatformBinding.declaredCores_eq_allCores_of_full
#check @SeLe4n.Platform.RPi5.rpi5_cores_eq_allCores
#check @SeLe4n.Platform.FFI.bootAndInitialisePlatform_rpi5_all_cores
#check @SeLe4n.Kernel.confinedDeploymentLabeling
#check @SeLe4n.Kernel.harnessDeploymentLabeling
-- Review round: the enqueued idle TCB is the queued form and the production boot
-- state is thread-state consistent; the checked boot reserves the idle slots.
#check @SeLe4n.Kernel.readyIdleThread
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreads_idle_threadState
#check @SeLe4n.Platform.Boot.bootFromPlatformChecked_ok_threadStateConsistent
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreads_threadStateConsistent
#check @SeLe4n.Platform.Boot.idleSlotsReserved
-- PR #889 review round 5: the lower witness is a parameter of the family, held
-- off the boot VSpace root by an obligation on each binding; the declared core
-- count is bounded by the model; the idle slot of an undeclared core is absent
-- after the boot.  (No apostrophes, backticks or dollar signs here: this block
-- sits inside a single-quoted bash -lc argument.)
#check @SeLe4n.Kernel.indexPartitionedDeploymentLabeling_separatedThreads
#check @SeLe4n.Kernel.harnessLowerWitnessIndex
#check @SeLe4n.Kernel.harnessLowerWitnessIndex_admissible
#check @SeLe4n.Kernel.harnessLowerWitnessIndex_below_boundary
#check @SeLe4n.Kernel.harnessLabelingContext_separatedThreads
#check @SeLe4n.Platform.PlatformBinding.coreCountLe
#check @SeLe4n.Platform.PlatformBinding.witnessesOffBootVSpaceRoot
#check @SeLe4n.Platform.PlatformBinding.witnesses_ne_bootVSpaceRoot
#check @SeLe4n.Platform.PlatformBinding.labeling_separatedThreads
#check @SeLe4n.Platform.PlatformBinding.declaredCores_length
#check @SeLe4n.Platform.PlatformBinding.mem_declaredCores_iff
#check @SeLe4n.Platform.PlatformBinding.bootCoreModelId
#check @SeLe4n.Platform.PlatformBinding.bootCoreModelId_mem_declaredCores
#check @SeLe4n.Platform.RPi5.rpi5LowerWitnessIndex
#check @SeLe4n.Platform.RPi5.rpi5LowerWitnessIndex_admissible
#check @SeLe4n.Platform.RPi5.rpi5LowerWitnessIndex_below_boundary
#check @SeLe4n.Platform.RPi5.rpi5LowerWitnessIndex_ne_bootVSpaceRoot
#check @SeLe4n.Platform.RPi5.rpi5_deploymentLabeling_separatedThreads
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreadsFor_map_ok
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreadsFor_undeclared_idle_absent
-- PR #889 review round 15: a configured thread pinned to a core the binding
-- does not declare is refused before anything is committed, and every thread
-- of a successful boot is pinned to a declared core.
#check @SeLe4n.Platform.Boot.bootAffinitiesDeclared
#check @SeLe4n.Platform.Boot.tcbAffinityDeclared
#check @SeLe4n.Platform.Boot.bootAffinitiesDeclared_allCores
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreadsFor_undeclared_affinity_refused
#check @SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup
-- PR #889 review round 7: a boot TCB is stored under its own thread id; the
-- hardware entry is fixed at the RPi5 binding, which supplies the machine
-- configuration and the boot VSpace root.
#check @SeLe4n.Platform.Boot.tcbIdentitiesMatchSlots
#check @SeLe4n.Platform.Boot.PlatformConfig.wellFormed_tcbIdentitiesMatchSlots
#check @SeLe4n.Platform.Boot.tcbIdentitiesMatchSlots_tid_eq
#check @SeLe4n.Platform.Boot.idleSlotsReserved_no_idle_tid
#check @SeLe4n.Platform.FFI.bindPlatformConfig
#check @SeLe4n.Platform.FFI.bindPlatformConfig_machineConfig
#check @SeLe4n.Platform.FFI.bindPlatformConfig_bootVSpaceRoot
#check @SeLe4n.Platform.FFI.bindPlatformConfig_initialObjects
#check @SeLe4n.Platform.FFI.bootAndInitialiseRPi5
#check @SeLe4n.Platform.FFI.bootAndInitialiseRPi5_eq
#check @SeLe4n.Platform.FFI.bootAndInitialiseRPi5_bound_config
#check @SeLe4n.Platform.Boot.bootFromPlatformChecked_ok_shape
#check @SeLe4n.Platform.Boot.bootFromPlatformChecked_ok_idleSlotsFreshAt
-- PR #889 review round 8: the reservation reads every field of every kind by
-- constructor arity, the boot-safety check reads all three queue links, and the embedded
-- identities of SchedContexts and Replies are their slots.
#check @SeLe4n.Platform.Boot.endpointReferencesReservedIdleSlot
#check @SeLe4n.Platform.Boot.notificationReferencesReservedIdleSlot
#check @SeLe4n.Platform.Boot.cnodeReferencesReservedIdleSlot
#check @SeLe4n.Platform.Boot.tcbReferencesReservedIdleSlot
#check @SeLe4n.Platform.Boot.vspaceRootReferencesReservedIdleSlot
#check @SeLe4n.Platform.Boot.untypedReferencesReservedIdleSlot
#check @SeLe4n.Platform.Boot.schedContextReferencesReservedIdleSlot
#check @SeLe4n.Platform.Boot.replyReferencesReservedIdleSlot
#check @SeLe4n.Platform.Boot.bootSafeEndpointCheck
#check @SeLe4n.Platform.Boot.bootSafeNotificationCheck
#check @SeLe4n.Platform.Boot.bootSafeCnodeCheck
#check @SeLe4n.Platform.Boot.bootSafeTcbCheck
#check @SeLe4n.Platform.Boot.bootSafeUntypedCheck
#check @SeLe4n.Platform.Boot.bootSafeSchedContextCheck
#check @SeLe4n.Platform.Boot.bootSafeReplyCheck
#check @SeLe4n.Platform.Boot.idleSlotsReserved_no_idle_queuePPrev
#check @SeLe4n.Platform.Boot.embeddedIdentitiesMatchSlots
#check @SeLe4n.Platform.Boot.schedContextIdentitiesMatchSlots
#check @SeLe4n.Platform.Boot.replyIdentitiesMatchSlots
#check @SeLe4n.Platform.Boot.PlatformConfig.wellFormed_embeddedIdentitiesMatchSlots
#check @SeLe4n.Platform.Boot.PlatformConfig.wellFormed_schedContextIdentitiesMatchSlots
#check @SeLe4n.Platform.Boot.PlatformConfig.wellFormed_replyIdentitiesMatchSlots
#check @SeLe4n.Platform.Boot.schedContextIdentitiesMatchSlots_scId_eq
#check @SeLe4n.Platform.Boot.replyIdentitiesMatchSlots_replyId_eq
-- SM0.G — PlatformBinding extension
#check @SeLe4n.Platform.PlatformBinding.coreCount
#check @SeLe4n.Platform.PlatformBinding.bootCoreId
#check @SeLe4n.Platform.PlatformBinding.sharingDomain
#check @SeLe4n.Platform.RPi5.numCores_eq_rpi5_coreCount
#check @SeLe4n.Platform.RPi5.bootCoreId_val_eq_rpi5
#check @SeLe4n.Platform.RPi5.rpi5_sharingDomain
-- SM1.B.5 — Per-CPU core-id FFI wrapper (closes SMP-M4)
#check @SeLe4n.Platform.FFI.ffiCurrentCoreId
#check @SeLe4n.Kernel.Concurrency.currentCoreId
#check @SeLe4n.Kernel.Concurrency.currentCoreId_in_range_marker
#check @SeLe4n.Kernel.Concurrency.instInhabitedCoreId
-- SM1.C.6 — Secondary-core kernel entry (closes SMP-C2 Lean side;
-- bring-up is definitionally the first reschedule on the onlined core)
#check @SeLe4n.Kernel.secondaryKernelMain
#check @SeLe4n.Kernel.secondaryKernelMain_eq_perCoreRescheduleEntry
#check @SeLe4n.Kernel.secondaryKernelMain_def
#check @SeLe4n.Kernel.perCoreRescheduleEntry
#check @SeLe4n.Kernel.perCoreRescheduleEntry_def
#check @SeLe4n.Kernel.perCoreRescheduleStep
#check @SeLe4n.Kernel.perCoreRescheduleStep_invalid_core
#check @SeLe4n.Kernel.perCoreRescheduleStep_ok
#check @SeLe4n.Kernel.perCoreRescheduleStep_error
#check @SeLe4n.Kernel.perCoreRescheduleStep_preserves_objects_invExt
#check @SeLe4n.Kernel.perCoreRescheduleStep_switches_current
-- SM1.E.4 — Typed TLBI dispatcher wrapper (post-SM7 cross-core call sites)
#check @SeLe4n.Kernel.Architecture.TlbInvalidation
#check @SeLe4n.Kernel.Architecture.TlbInvalidation.toOpTag
#check @SeLe4n.Kernel.Architecture.TlbInvalidation.toAsid
#check @SeLe4n.Kernel.Architecture.TlbInvalidation.toVaddr
#check @SeLe4n.Kernel.Concurrency.SharingDomain.toTag
#check @SeLe4n.Kernel.Architecture.tlbiForSharing
#check @SeLe4n.Kernel.Concurrency.SharingDomain.toTag_injective
#check @SeLe4n.Kernel.Concurrency.SharingDomain.toTag_in_range
#check @SeLe4n.Kernel.Architecture.TlbInvalidation.toOpTag_in_range
#check @SeLe4n.Kernel.Architecture.TlbInvalidation.toOpTag_distinct_constructors
#check @SeLe4n.Kernel.Architecture.tlbiForSharing_total
#check @SeLe4n.Kernel.Architecture.tlbiForSharing_ffi_args_in_range
#check @SeLe4n.Platform.FFI.ffiTlbiForSharing
-- SM1.F.6 — SGI primitive FFI bindings
#check @SeLe4n.Platform.FFI.ffiSendSgi
#check @SeLe4n.Platform.FFI.ffiSendSgiToSelf
#check @SeLe4n.Platform.FFI.ffiSendSgiToAllButSelf
-- SM1.I.3 — Per-core IDLE thread FFI bindings + typed wrappers
#check @SeLe4n.Platform.FFI.ffiIdleWait
#check @SeLe4n.Platform.FFI.ffiIdleWaitBounded
#check @SeLe4n.Kernel.Concurrency.idleWait
#check @SeLe4n.Kernel.Concurrency.idleWaitBounded
-- SM1.I.4 — Per-core stats FFI bindings + typed wrappers
#check @SeLe4n.Platform.FFI.ffiPerCoreIrqCount
#check @SeLe4n.Platform.FFI.ffiPerCoreTimerTickCount
#check @SeLe4n.Platform.FFI.ffiPerCoreSgiCount
#check @SeLe4n.Platform.FFI.ffiPerCoreSyscallCount
#check @SeLe4n.Kernel.Concurrency.perCoreIrqCount
#check @SeLe4n.Kernel.Concurrency.perCoreTimerTickCount
#check @SeLe4n.Kernel.Concurrency.perCoreSgiCount
#check @SeLe4n.Kernel.Concurrency.perCoreSyscallCount
#check @SeLe4n.Kernel.Concurrency.perCoreIrqCount_returns_baseio_uint64_marker
#check @SeLe4n.Kernel.Concurrency.perCoreTimerTickCount_returns_baseio_uint64_marker
#check @SeLe4n.Kernel.Concurrency.perCoreSgiCount_returns_baseio_uint64_marker
#check @SeLe4n.Kernel.Concurrency.perCoreSyscallCount_returns_baseio_uint64_marker
#check @SeLe4n.Kernel.Concurrency.idleWait_returns_baseio_unit_marker
#check @SeLe4n.Kernel.Concurrency.idleWaitBounded_returns_baseio_uint64_marker
end ConcurrencyFoundation

/-! ## `MemoryModel` -/
section MemoryModel
-- SM2.A.1 — MemoryOrder
#check @SeLe4n.Kernel.Concurrency.MemoryOrder
#check @SeLe4n.Kernel.Concurrency.MemoryOrder.isAcquire
#check @SeLe4n.Kernel.Concurrency.MemoryOrder.isRelease
#check @SeLe4n.Kernel.Concurrency.MemoryOrder.acqRel_both
#check @SeLe4n.Kernel.Concurrency.MemoryOrder.seqCst_both
#check @SeLe4n.Kernel.Concurrency.MemoryOrder.relaxed_neither
-- SM2.A.2 — AtomicLocation
#check @SeLe4n.Kernel.Concurrency.AtomicLocation
#check @SeLe4n.Kernel.Concurrency.AtomicLocation.nextTicketOf
#check @SeLe4n.Kernel.Concurrency.AtomicLocation.servingOf
#check @SeLe4n.Kernel.Concurrency.AtomicLocation.rwLockStateOf
#check @SeLe4n.Kernel.Concurrency.AtomicLocation.ticketLock_fields_distinct
-- SM2.A.3 — MemoryEvent
#check @SeLe4n.Kernel.Concurrency.MemoryEvent
-- SM2.A.4 — MemoryTrace
#check @SeLe4n.Kernel.Concurrency.MemoryTrace
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.empty
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.append
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.empty_events
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.append_events
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.append_length
-- SM2.A.5 — wellFormed + eventPos
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.wellFormed
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.empty_wellFormed
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.eventPos
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.eventPos_lt_length
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.eventPos_eq_length_of_not_mem
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.eventPos_get_eq
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.eventPos_inj
-- SM2.A.6 — synchronizesWith
#check @SeLe4n.Kernel.Concurrency.synchronizesWith
#check @SeLe4n.Kernel.Concurrency.synchronizesWith_relaxed_load_rejected
#check @SeLe4n.Kernel.Concurrency.synchronizesWith_relaxed_store_rejected
-- SM2.A.7 — sequencedBefore + happensBefore
#check @SeLe4n.Kernel.Concurrency.sequencedBefore
#check @SeLe4n.Kernel.Concurrency.happensBefore
#check @SeLe4n.Kernel.Concurrency.happensBefore.seq
#check @SeLe4n.Kernel.Concurrency.happensBefore.sync
#check @SeLe4n.Kernel.Concurrency.happensBefore.trans
#check @SeLe4n.Kernel.Concurrency.happensBefore_in_trace
#check @SeLe4n.Kernel.Concurrency.happensBefore_strict_positional
-- SM2.A.8/.9/.10/.11 — Partial-order theorems (the four canonical witnesses)
#check @SeLe4n.Kernel.Concurrency.happensBefore_irreflexive
#check @SeLe4n.Kernel.Concurrency.happensBefore_transitive
#check @SeLe4n.Kernel.Concurrency.happensBefore_antisymmetric
#check @SeLe4n.Kernel.Concurrency.happens_before_partial_order
#check @SeLe4n.Kernel.Concurrency.happens_before_strict_partial_order
#check @SeLe4n.Kernel.Concurrency.happensBefore_no_cycle
-- SM2.A helper lifters for SM2.B/SM2.C consumers
#check @SeLe4n.Kernel.Concurrency.sequencedBefore_implies_happensBefore
#check @SeLe4n.Kernel.Concurrency.synchronizesWith_implies_happensBefore
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.wellFormed.nodup
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.wellFormed.pairwise
#check @SeLe4n.Kernel.Concurrency.happensBefore_eventPos_lt
#check @SeLe4n.Kernel.Concurrency.happensBefore_endpoints_in_trace_with_pos
-- SM2.A operational-semantics base case + inductive step
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.singleton_wellFormed
#check @SeLe4n.Kernel.Concurrency.MemoryTrace.wellFormed_append
end MemoryModel

/-! ## `TicketLock` -/
section TicketLock
-- SM2.B.1 — TicketLockState
#check @SeLe4n.Kernel.Concurrency.TicketLockState
#check @SeLe4n.Kernel.Concurrency.TicketLockState.nextTicket
#check @SeLe4n.Kernel.Concurrency.TicketLockState.serving
#check @SeLe4n.Kernel.Concurrency.TicketLockState.pending
#check @SeLe4n.Kernel.Concurrency.TicketLockState.held
-- SM2.B.2 — unheld + witnesses
#check @SeLe4n.Kernel.Concurrency.TicketLockState.unheld
#check @SeLe4n.Kernel.Concurrency.TicketLockState.unheld_nextTicket
#check @SeLe4n.Kernel.Concurrency.TicketLockState.unheld_serving
#check @SeLe4n.Kernel.Concurrency.TicketLockState.unheld_pending
#check @SeLe4n.Kernel.Concurrency.TicketLockState.unheld_held
-- SM2.B.3 — wf predicate + Bool helpers
#check @SeLe4n.Kernel.Concurrency.TicketLockState.pendingInRange
#check @SeLe4n.Kernel.Concurrency.TicketLockState.heldCount
#check @SeLe4n.Kernel.Concurrency.TicketLockState.holderTicketIsServing
#check @SeLe4n.Kernel.Concurrency.TicketLockState.holderTicketDisjointFromPending
#check @SeLe4n.Kernel.Concurrency.TicketLockState.holderCoreDisjointFromPending
#check @SeLe4n.Kernel.Concurrency.TicketLockState.wf
#check @SeLe4n.Kernel.Concurrency.TicketLockState.pendingInRange_iff
#check @SeLe4n.Kernel.Concurrency.TicketLockState.holderTicketIsServing_iff
#check @SeLe4n.Kernel.Concurrency.TicketLockState.holderTicketDisjointFromPending_iff
#check @SeLe4n.Kernel.Concurrency.TicketLockState.holderCoreDisjointFromPending_iff
-- SM2.B.4 — unheld_wf
#check @SeLe4n.Kernel.Concurrency.TicketLockState.unheld_wf
-- SM2.B.5 — TicketLockOp
#check @SeLe4n.Kernel.Concurrency.TicketLockOp
#check @SeLe4n.Kernel.Concurrency.TicketLockOp.tryAcquire
#check @SeLe4n.Kernel.Concurrency.TicketLockOp.release
#check @SeLe4n.Kernel.Concurrency.TicketLockOp.observeServing
-- SM2.B.6 — Operational semantics
#check @SeLe4n.Kernel.Concurrency.TicketLockState.observeServing
#check @SeLe4n.Kernel.Concurrency.TicketLockState.observeServing_eq_serving
#check @SeLe4n.Kernel.Concurrency.TicketLockState.applyOp
-- SM2.B.7 — promotePending + releaseAndPromote
#check @SeLe4n.Kernel.Concurrency.TicketLockState.promotePending
#check @SeLe4n.Kernel.Concurrency.TicketLockState.releaseAndPromote
-- SM2.B.8 — mutex
#check @SeLe4n.Kernel.Concurrency.ticketLock_mutex
-- SM2.B.9 — wf preservation (per-op + aggregate)
#check @SeLe4n.Kernel.Concurrency.TicketLockState.applyOp_release_cases
#check @SeLe4n.Kernel.Concurrency.ticketLock_observeServing_preserves_wf
#check @SeLe4n.Kernel.Concurrency.ticketLock_release_preserves_partial_wf
#check @SeLe4n.Kernel.Concurrency.ticketLock_tryAcquire_preserves_wf
#check @SeLe4n.Kernel.Concurrency.ticketLock_releaseAndPromote_preserves_wf
#check @SeLe4n.Kernel.Concurrency.ticketLock_wf_invariant
-- SM2.B.10 — FIFO
#check @SeLe4n.Kernel.Concurrency.TicketLockState.applyOp_nextTicket_monotone
#check @SeLe4n.Kernel.Concurrency.TicketLockState.applyOp_release_nextTicket_eq
#check @SeLe4n.Kernel.Concurrency.TicketLockState.promotePending_nextTicket_eq
#check @SeLe4n.Kernel.Concurrency.TicketLockState.releaseAndPromote_nextTicket_eq
#check @SeLe4n.Kernel.Concurrency.TicketLockState.applyOp_tryAcquire_captures
#check @SeLe4n.Kernel.Concurrency.ticketLock_fifo
#check @SeLe4n.Kernel.Concurrency.ticketLock_fifo_trace
#check @SeLe4n.Kernel.Concurrency.ticketLock_fifo_strict
-- SM2.B.11 — bounded wait
#check @SeLe4n.Kernel.Concurrency.ticketLock_bounded_wait
-- SM2.B.12 — release-acquire pairing
#check @SeLe4n.Kernel.Concurrency.ticketLock_release_acquire_pairing
#check @SeLe4n.Kernel.Concurrency.ticketLock_release_acquire_happensBefore
-- SM2.B.13 — reachability
#check @SeLe4n.Kernel.Concurrency.KernelStep
#check @SeLe4n.Kernel.Concurrency.KernelStep.acquire
#check @SeLe4n.Kernel.Concurrency.KernelStep.release
#check @SeLe4n.Kernel.Concurrency.KernelStep.observe
#check @SeLe4n.Kernel.Concurrency.Reachable
#check @SeLe4n.Kernel.Concurrency.Reachable.base
#check @SeLe4n.Kernel.Concurrency.Reachable.step
#check @SeLe4n.Kernel.Concurrency.ticketLock_reachability
-- SM2.B.14 — determinism
#check @SeLe4n.Kernel.Concurrency.ticketLock_applyOp_deterministic
#check @SeLe4n.Kernel.Concurrency.ticketLock_promotePending_deterministic
-- SM2.B.15 — closure-form preservation aliases
#check @SeLe4n.Kernel.Concurrency.ticketLock_acquire_preserves_wf
#check @SeLe4n.Kernel.Concurrency.ticketLock_release_preserves_wf
end TicketLock

/-! ## `RwLock` -/
section RwLock
-- SM2.C.1 — AccessMode + RwLockState
#check @SeLe4n.Kernel.Concurrency.AccessMode
#check @SeLe4n.Kernel.Concurrency.AccessMode.read
#check @SeLe4n.Kernel.Concurrency.AccessMode.write
#check @SeLe4n.Kernel.Concurrency.RwLockState
#check @SeLe4n.Kernel.Concurrency.RwLockState.writerHeld
#check @SeLe4n.Kernel.Concurrency.RwLockState.readers
#check @SeLe4n.Kernel.Concurrency.RwLockState.waiters
#check @SeLe4n.Kernel.Concurrency.RwLockState.unheld
#check @SeLe4n.Kernel.Concurrency.RwLockState.unheld_writerHeld
#check @SeLe4n.Kernel.Concurrency.RwLockState.unheld_readers
#check @SeLe4n.Kernel.Concurrency.RwLockState.unheld_waiters
-- SM2.C.2 — wf predicate + Bool helpers + iff bridges + decidability
#check @SeLe4n.Kernel.Concurrency.RwLockState.writerReadersExclusion
#check @SeLe4n.Kernel.Concurrency.RwLockState.waitersDisjointFromHolders
#check @SeLe4n.Kernel.Concurrency.RwLockState.fifoAdmissionDiscipline
#check @SeLe4n.Kernel.Concurrency.RwLockState.wf
#check @SeLe4n.Kernel.Concurrency.RwLockState.writerReadersExclusion_iff
#check @SeLe4n.Kernel.Concurrency.RwLockState.waitersDisjointFromHolders_iff
#check @SeLe4n.Kernel.Concurrency.RwLockState.fifoAdmissionDiscipline_iff
#check @SeLe4n.Kernel.Concurrency.RwLockState.unheld_wf
#check @SeLe4n.Kernel.Concurrency.RwLockState.wfPartial
#check @SeLe4n.Kernel.Concurrency.RwLockState.wf_implies_wfPartial
#check @SeLe4n.Kernel.Concurrency.RwLockState.wfPartial_to_wf
-- SM2.C.3 — RwLockOp
#check @SeLe4n.Kernel.Concurrency.RwLockOp
#check @SeLe4n.Kernel.Concurrency.RwLockOp.tryAcquireRead
#check @SeLe4n.Kernel.Concurrency.RwLockOp.releaseRead
#check @SeLe4n.Kernel.Concurrency.RwLockOp.tryAcquireWrite
#check @SeLe4n.Kernel.Concurrency.RwLockOp.releaseWrite
-- SM2.C.4 — Operational semantics
#check @SeLe4n.Kernel.Concurrency.RwLockState.coreInvolved
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp
#check @SeLe4n.Kernel.Concurrency.RwLockState.promoteWaitersOnWriterRelease
#check @SeLe4n.Kernel.Concurrency.RwLockState.promoteWaitersIfReadersEmpty
-- SM2.C.5..6 — Exclusion + reader multiplicity
#check @SeLe4n.Kernel.Concurrency.rwLock_writer_readers_exclusion
#check @SeLe4n.Kernel.Concurrency.rwLock_reader_multiplicity
-- SM2.C.7 — FIFO admission (substantive drop-prefix claim)
#check @SeLe4n.Kernel.Concurrency.rwLock_fifo_admission
#check @SeLe4n.Kernel.Concurrency.rwLock_fifo_admission_readers_empty
#check @SeLe4n.Kernel.Concurrency.rwLock_promote_subset_of_waiters
#check @SeLe4n.Kernel.Concurrency.rwLock_promote_is_sublist_of_waiters
#check @SeLe4n.Kernel.Concurrency.rwLock_promote_preserves_order
-- SM2.C.8..9 — Bounded wait
#check @SeLe4n.Kernel.Concurrency.rwLock_bounded_wait_read
#check @SeLe4n.Kernel.Concurrency.rwLock_bounded_wait_write
-- SM2.C.10..11 — Release-acquire pairing
#check @SeLe4n.Kernel.Concurrency.rwLock_release_acquire_pairing_read
#check @SeLe4n.Kernel.Concurrency.rwLock_release_acquire_pairing_write
#check @SeLe4n.Kernel.Concurrency.rwLock_release_acquire_happensBefore_read
-- SM2.C.12 — wf preservation (per-op + aggregate)
#check @SeLe4n.Kernel.Concurrency.rwLock_tryAcquireRead_preserves_wf
#check @SeLe4n.Kernel.Concurrency.rwLock_releaseRead_preserves_wf
#check @SeLe4n.Kernel.Concurrency.rwLock_tryAcquireWrite_preserves_wf
#check @SeLe4n.Kernel.Concurrency.rwLock_releaseWrite_preserves_wf
#check @SeLe4n.Kernel.Concurrency.rwLock_wf_invariant
#check @SeLe4n.Kernel.Concurrency.rwLock_promoteWaitersOnWriterRelease_preserves_wf
#check @SeLe4n.Kernel.Concurrency.rwLock_promoteWaitersIfReadersEmpty_preserves_wf
#check @SeLe4n.Kernel.Concurrency.rwLock_promoteWaitersOnWriterRelease_preserves_wf_partial
#check @SeLe4n.Kernel.Concurrency.rwLock_promoteWaitersIfReadersEmpty_preserves_wf_partial
-- SM2.C.13 — Reader batching (structural + strengthened bounds)
#check @SeLe4n.Kernel.Concurrency.rwLock_reader_batching
#check @SeLe4n.Kernel.Concurrency.rwLock_reader_batching_admits_at_least_one
#check @SeLe4n.Kernel.Concurrency.rwLock_reader_batching_exact_count
-- SM2.C.14 — Writer safety + determinism
#check @SeLe4n.Kernel.Concurrency.rwLock_writer_safety_under_reader_acquire
#check @SeLe4n.Kernel.Concurrency.rwLock_no_writer_starvation
#check @SeLe4n.Kernel.Concurrency.rwLock_applyOp_deterministic
#check @SeLe4n.Kernel.Concurrency.rwLock_promoteWaitersOnWriterRelease_deterministic
#check @SeLe4n.Kernel.Concurrency.rwLock_promoteWaitersIfReadersEmpty_deterministic
-- SM2.C.15 — Closure-form preservation aliases
#check @SeLe4n.Kernel.Concurrency.rwLock_tryAcquireRead_preserves_wf_alias
#check @SeLe4n.Kernel.Concurrency.rwLock_releaseRead_preserves_wf_alias
#check @SeLe4n.Kernel.Concurrency.rwLock_tryAcquireWrite_preserves_wf_alias
#check @SeLe4n.Kernel.Concurrency.rwLock_releaseWrite_preserves_wf_alias
-- SM2.C.16..18 — Bit-packed encoding
#check @SeLe4n.Kernel.Concurrency.RwLockEncoded
#check @SeLe4n.Kernel.Concurrency.writerBitPos
#check @SeLe4n.Kernel.Concurrency.writerBit
#check @SeLe4n.Kernel.Concurrency.readerMask
#check @SeLe4n.Kernel.Concurrency.encodeRwLock
#check @SeLe4n.Kernel.Concurrency.decodeRwLock
#check @SeLe4n.Kernel.Concurrency.rwLock_encode_decode_roundtrip
#check @SeLe4n.Kernel.Concurrency.rwLock_decode_encode_roundtrip
#check @SeLe4n.Kernel.Concurrency.rwLock_encode_writer_bit_set
#check @SeLe4n.Kernel.Concurrency.rwLock_encode_writer_bit_clear
#check @SeLe4n.Kernel.Concurrency.rwLock_reader_count_no_overflow_under_numCores
end RwLock

/-! ## `RwLockRefinement` -/
section RwLockRefinement
#check @SeLe4n.Kernel.Concurrency.rwLockSim
#check @SeLe4n.Kernel.Concurrency.rwLockSim_unheld
#check @SeLe4n.Kernel.Concurrency.rwLockSim_writer_only
#check @SeLe4n.Kernel.Concurrency.rwLockSim_readers_only
#check @SeLe4n.Kernel.Concurrency.rwLockSim_writer_bit_iff
#check @SeLe4n.Kernel.Concurrency.rwLockSim_reader_count_iff
#check @SeLe4n.Kernel.Concurrency.rwLock_refinement_preservation_noop

-- WS-SM SM2.C-defer D-1..D-4 deferred-completion surface anchors.
#check @SeLe4n.Kernel.Concurrency.RwLockKernelStep
#check @SeLe4n.Kernel.Concurrency.RwLockReachable
#check @SeLe4n.Kernel.Concurrency.RwLockReachable_implies_wf
#check @SeLe4n.Kernel.Concurrency.RwLockExecution
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.stateAt
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.stateAt_reachable
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.stateAt_wf
#check @SeLe4n.Kernel.Concurrency.writerWaitDepth
#check @SeLe4n.Kernel.Concurrency.writerWaitDepth_bounded
#check @SeLe4n.Kernel.Concurrency.writerWaitDepth_componentBounded
#check @SeLe4n.Kernel.Concurrency.rwLock_bounded_wait_write_distinct_weak
#check @SeLe4n.Kernel.Concurrency.tryAcquireRead_waiters_append_or_noop
#check @SeLe4n.Kernel.Concurrency.tryAcquireWrite_waiters_append_or_noop
#check @SeLe4n.Kernel.Concurrency.releaseRead_waiters_sublist
#check @SeLe4n.Kernel.Concurrency.releaseWrite_waiters_sublist
#check @SeLe4n.Kernel.Concurrency.applyOp_preserves_waiter_order
#check @SeLe4n.Kernel.Concurrency.rwLock_fifo_admission_temporal_structural
#check @SeLe4n.Kernel.Concurrency.writerWaitDepth_monotone_under_effective_release
#check @SeLe4n.Kernel.Concurrency.leave_waiters_implies_holder
#check @SeLe4n.Kernel.Concurrency.promote_prefix_inclusion
#check @SeLe4n.Kernel.Concurrency.c_in_waiters_through_admission
#check @SeLe4n.Kernel.Concurrency.rwLock_fifo_admission_temporal
#check @SeLe4n.Kernel.Concurrency.FairTrace
#check @SeLe4n.Kernel.Concurrency.MAX_RELEASE_DELAY
#check @SeLe4n.Kernel.Concurrency.writer_at_head_promoted
#check @SeLe4n.Kernel.Concurrency.reader_at_head_promoted
#check @SeLe4n.Kernel.Concurrency.ConcreteRwLockOp
#check @SeLe4n.Kernel.Concurrency.concreteApplyOp
#check @SeLe4n.Kernel.Concurrency.opCorresponds
#check @SeLe4n.Kernel.Concurrency.encodeRwLock_at_least_one_when_reader
#check @SeLe4n.Kernel.Concurrency.ListCorresponds
#check @SeLe4n.Kernel.Concurrency.rustImplementsRwLock
#check @SeLe4n.Kernel.Concurrency.concreteApplyOp_fetch_sub_no_underflow
#check @SeLe4n.Kernel.Concurrency.rwLockSim_preserved_by_direct_acquire_read
#check @SeLe4n.Kernel.Concurrency.rwLockSim_preserved_by_direct_acquire_write
#check @SeLe4n.Kernel.Concurrency.rwLockSim_preserved_by_noop_chain
-- D-3.6 strict-FIFO foundations and bound (NEW)
#check @SeLe4n.Kernel.Concurrency.writerWaitDepth_non_increase_step_queued
#check @SeLe4n.Kernel.Concurrency.writerWaitDepth_strict_decrease_under_effective_release
#check @SeLe4n.Kernel.Concurrency.queued_writer_persists_or_admitted
#check @SeLe4n.Kernel.Concurrency.rwLock_writer_liveness_existence
#check @SeLe4n.Kernel.Concurrency.rwLock_writer_liveness_count_bound
#check @SeLe4n.Kernel.Concurrency.rwLock_writer_liveness_bound_under_fairness
#check @SeLe4n.Kernel.Concurrency.queued_implies_holder_at_step
#check @SeLe4n.Kernel.Concurrency.fair_writer_release_witness
#check @SeLe4n.Kernel.Concurrency.fair_reader_release_witness
#check @SeLe4n.Kernel.Concurrency.fair_release_witness_in_window
#check @SeLe4n.Kernel.Concurrency.writerHeld_transition_implies_releaseWrite
#check @SeLe4n.Kernel.Concurrency.reader_transition_implies_releaseRead
#check @SeLe4n.Kernel.Concurrency.release_transition_implies_effective_release_at_step
#check @SeLe4n.Kernel.Concurrency.fair_progress_one_step
#check @SeLe4n.Kernel.Concurrency.rwLock_writer_liveness
#check @SeLe4n.Kernel.Concurrency.rwLock_writer_admissionStep_bounded
#check @SeLe4n.Kernel.Concurrency.FairTrace.decidable
-- D-3.2 bounded form + bridge (computable decidability)
#check @SeLe4n.Kernel.Concurrency.fairTraceReaderBody
#check @SeLe4n.Kernel.Concurrency.fairTraceWriterBody
#check @SeLe4n.Kernel.Concurrency.fairTraceBoundedProp
#check @SeLe4n.Kernel.Concurrency.fairTrace_iff_bounded
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.stateAt_of_ge_length
-- D-4.9 FULL bisim main theorem + per-block discharge lemmas (NEW)
#check @SeLe4n.Kernel.Concurrency.concreteFoldBlock
#check @SeLe4n.Kernel.Concurrency.blockBisim
#check @SeLe4n.Kernel.Concurrency.ListBlockBisim
#check @SeLe4n.Kernel.Concurrency.rust_rwLock_refines_lean
#check @SeLe4n.Kernel.Concurrency.rust_rwLock_refines_lean_via_rustImplementsRwLock
#check @SeLe4n.Kernel.Concurrency.blockBisim_of_noop
#check @SeLe4n.Kernel.Concurrency.blockBisim_tryRead_success
#check @SeLe4n.Kernel.Concurrency.blockBisim_tryRead_cas_fail_chain
#check @SeLe4n.Kernel.Concurrency.blockBisim_tryRead_park_retry_chain
#check @SeLe4n.Kernel.Concurrency.blockBisim_tryWrite_success
#check @SeLe4n.Kernel.Concurrency.blockBisim_releaseRead_no_promote
#check @SeLe4n.Kernel.Concurrency.blockBisim_releaseRead_no_promote_with_sev
#check @SeLe4n.Kernel.Concurrency.blockBisim_releaseWrite_no_sev_empty_queue
#check @SeLe4n.Kernel.Concurrency.blockBisim_releaseWrite_with_sev_empty_queue
-- The trace-shape predicate of the CAS-retry bridge, which DERIVES
-- ListBlockBisim, so the main theorem no longer takes its own conclusion.
#check @SeLe4n.Kernel.Concurrency.honestBlock
#check @SeLe4n.Kernel.Concurrency.honestBlock_opCorresponds
#check @SeLe4n.Kernel.Concurrency.honestBlock_blockBisim
#check @SeLe4n.Kernel.Concurrency.ListHonestBlocks
#check @SeLe4n.Kernel.Concurrency.listHonestBlocks_listBlockBisim
#check @SeLe4n.Kernel.Concurrency.listHonestBlocks_listCorresponds
#check @SeLe4n.Kernel.Concurrency.concreteFoldBlock_append
-- The promoting release: a release block carries the promoted
-- waiters re-acquisition, so the promoting discharges close.
#check @SeLe4n.Kernel.Concurrency.casPromoteReaderOps
#check @SeLe4n.Kernel.Concurrency.casPromoteOps
#check @SeLe4n.Kernel.Concurrency.casPromotePost
#check @SeLe4n.Kernel.Concurrency.casPromotePost_toNat
#check @SeLe4n.Kernel.Concurrency.casPromoteOps_preserves_rwLockSim
-- PR #890 review round 5: the CAS-retry bridge carries the reader run a
-- withdrawn head uncovers as a promoting release does, with readers holding.
#check @SeLe4n.Kernel.Concurrency.casPromoteReaderRun_preserves_rwLockSim
#check @SeLe4n.Kernel.Concurrency.honestBlock.cancel_promoting
#check @SeLe4n.Kernel.Concurrency.opCorresponds.cancel_promoting
#check @SeLe4n.Kernel.Concurrency.casPromoteOps_admissionSequence
-- The premise-free restatements (no ListBlockBisim hypothesis).
#check @SeLe4n.Kernel.Concurrency.rust_rwLock_refines_lean_honest
#check @SeLe4n.Kernel.Concurrency.rust_rwLock_refines_lean_via_rustImplementsRwLock_honest
#check @SeLe4n.Kernel.Concurrency.rust_rwLock_refines_lean_from_unheld
-- The writer bounded-wait statement over DISTINCT
-- admission steps, and the release-budget form a deployment can act on.
#check @SeLe4n.Kernel.Concurrency.AdmissionSequence
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.countEffectiveReleases_self
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.countEffectiveReleases_succ
#check @SeLe4n.Kernel.Concurrency.writerWaitDepth_release_count_bound_offset
#check @SeLe4n.Kernel.Concurrency.rwLock_bounded_wait_write_distinct
#check @SeLe4n.Kernel.Concurrency.rwLock_writer_admitted_within_release_budget
-- Shared helpers (used by both the honest and the queued bridge).
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_preserves_wf
-- The withdrawal operation: the fifth RwLockOp constructor, its frame
-- facts, its invariant preservation, and the window predicate the
-- becomes-the-holder liveness family is conditional on.
#check @SeLe4n.Kernel.Concurrency.RwLockOp.cancel
#check @SeLe4n.Kernel.Concurrency.RwLockOp.isCancel
#check @SeLe4n.Kernel.Concurrency.RwLockOp.isCancel_cancel
#check @SeLe4n.Kernel.Concurrency.RwLockKernelStep.cancel
#check @SeLe4n.Kernel.Concurrency.RwLockState.withdraw
#check @SeLe4n.Kernel.Concurrency.RwLockState.headIsReader
#check @SeLe4n.Kernel.Concurrency.RwLockState.cancelPromotes
#check @SeLe4n.Kernel.Concurrency.RwLockState.cancelPromotes_iff
#check @SeLe4n.Kernel.Concurrency.RwLockState.cancelRun
#check @SeLe4n.Kernel.Concurrency.RwLockState.cancelRun_ne_nil_of_promotes
#check @SeLe4n.Kernel.Concurrency.RwLockState.mem_cancelRun
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_cancel_of_promotes
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_cancel_of_not_promotes
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_cancel_readers
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_cancel_writerHeld
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_cancel_waiters
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_cancel_waiters_sublist_filter
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_cancel_waiters_sublist
#check @SeLe4n.Kernel.Concurrency.RwLockState.mem_applyOp_cancel_waiters
#check @SeLe4n.Kernel.Concurrency.RwLockState.not_mem_applyOp_cancel_waiters
#check @SeLe4n.Kernel.Concurrency.RwLockState.mem_readers_applyOp_cancel_of_mem
#check @SeLe4n.Kernel.Concurrency.rwLock_withdraw_preserves_wf
#check @SeLe4n.Kernel.Concurrency.rwLock_promoteReaderRun_preserves_wf
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_preserves_wf
-- The window predicate, and the two lemmas that say what an admission at a
-- withdrawal is: no hold ends there, and the admitted core was a queued reader
-- other than the withdrawer (PR #890 review round 5).
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.noCancelIn
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.noCancelIn.not_cancel_at
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.noCancelIn.mono
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.noCancelIn_self
-- The decidable whole-trace form a fixture discharges: noCancelIn quantifies
-- over an unbounded step index and cannot be decided by evaluation, so the two
-- coexist.
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.cancelFree
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.cancelFree.noCancelIn
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.holderAt_succ_of_cancel
#check @SeLe4n.Kernel.Concurrency.RwLockExecution.admitted_by_cancel
-- What a withdrawal buys, in the form a two-phase-locking unwind cites.
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_removes_request
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_leaves_other_requests
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_preserves_waiter_order
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_admits_only_the_head_reader_run
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_nonhead_admits_no_one
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_does_not_increase_wait_depth
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_not_effective_release
#check @SeLe4n.Kernel.Concurrency.promoteWaitersIfReadersEmpty_noop
#check @SeLe4n.Kernel.Concurrency.promoteIfReadersEmpty_eq_onWriterRelease
end RwLockRefinement

/-! ## `LockBridge` -/
section LockBridge
-- SM2.D pool dimensions
#check @SeLe4n.Kernel.Concurrency.staticTicketLockPoolSize
#check @SeLe4n.Kernel.Concurrency.staticRwLockPoolSize
#check @SeLe4n.Kernel.Concurrency.staticTicketLockPoolSize_pos
#check @SeLe4n.Kernel.Concurrency.staticRwLockPoolSize_pos
#check @SeLe4n.Kernel.Concurrency.staticTicketLockPoolSize_eq_numCores
#check @SeLe4n.Kernel.Concurrency.staticRwLockPoolSize_eq_numCores
-- SM2.D.1 — TicketLock typed handle + smart constructor
#check @SeLe4n.Kernel.Concurrency.TicketLockHandle
#check @SeLe4n.Kernel.Concurrency.TicketLockHandle.raw
#check @SeLe4n.Kernel.Concurrency.TicketLockHandle.isValid
#check @SeLe4n.Kernel.Concurrency.mkTicketLockHandle
#check @SeLe4n.Kernel.Concurrency.mkTicketLockHandle_raw_toNat
-- SM2.D.2 — RwLock typed handle + smart constructor
#check @SeLe4n.Kernel.Concurrency.RwLockHandle
#check @SeLe4n.Kernel.Concurrency.RwLockHandle.raw
#check @SeLe4n.Kernel.Concurrency.RwLockHandle.isValid
#check @SeLe4n.Kernel.Concurrency.mkRwLockHandle
#check @SeLe4n.Kernel.Concurrency.mkRwLockHandle_raw_toNat
-- SM2.D.1 — TicketLock typed FFI wrappers
#check @SeLe4n.Kernel.Concurrency.acquireTicketLock
#check @SeLe4n.Kernel.Concurrency.releaseTicketLock
#check @SeLe4n.Kernel.Concurrency.peekTicketLockHolder
#check @SeLe4n.Kernel.Concurrency.peekTicketLockNextTicket
#check @SeLe4n.Kernel.Concurrency.peekTicketLockServing
#check @SeLe4n.Kernel.Concurrency.ticketLockAcquireCount
#check @SeLe4n.Kernel.Concurrency.ticketLockReleaseCount
-- SM2.D.2 — RwLock typed FFI wrappers
#check @SeLe4n.Kernel.Concurrency.acquireReadLock
#check @SeLe4n.Kernel.Concurrency.releaseReadLock
#check @SeLe4n.Kernel.Concurrency.acquireWriteLock
#check @SeLe4n.Kernel.Concurrency.releaseWriteLock
#check @SeLe4n.Kernel.Concurrency.snapshotRwLock
#check @SeLe4n.Kernel.Concurrency.rwLockAcquireReadCount
#check @SeLe4n.Kernel.Concurrency.rwLockReleaseReadCount
#check @SeLe4n.Kernel.Concurrency.rwLockAcquireWriteCount
#check @SeLe4n.Kernel.Concurrency.rwLockReleaseWriteCount
-- SM2.D.3 — RAII combinators
#check @SeLe4n.Kernel.Concurrency.withTicketLock
#check @SeLe4n.Kernel.Concurrency.withReadLock
#check @SeLe4n.Kernel.Concurrency.withWriteLock
-- Marker theorems
#check @SeLe4n.Kernel.Concurrency.acquireTicketLock_eq_ffi
#check @SeLe4n.Kernel.Concurrency.releaseTicketLock_eq_ffi
#check @SeLe4n.Kernel.Concurrency.peekTicketLockHolder_eq_ffi
#check @SeLe4n.Kernel.Concurrency.acquireReadLock_eq_ffi
#check @SeLe4n.Kernel.Concurrency.releaseReadLock_eq_ffi
#check @SeLe4n.Kernel.Concurrency.acquireWriteLock_eq_ffi
#check @SeLe4n.Kernel.Concurrency.releaseWriteLock_eq_ffi
#check @SeLe4n.Kernel.Concurrency.snapshotRwLock_eq_ffi
#check @SeLe4n.Kernel.Concurrency.ticketLockAcquireCount_eq_ffi
#check @SeLe4n.Kernel.Concurrency.ticketLockReleaseCount_eq_ffi
#check @SeLe4n.Kernel.Concurrency.rwLockAcquireReadCount_eq_ffi
#check @SeLe4n.Kernel.Concurrency.rwLockReleaseReadCount_eq_ffi
#check @SeLe4n.Kernel.Concurrency.rwLockAcquireWriteCount_eq_ffi
#check @SeLe4n.Kernel.Concurrency.rwLockReleaseWriteCount_eq_ffi
#check @SeLe4n.Kernel.Concurrency.withTicketLock_unfold
#check @SeLe4n.Kernel.Concurrency.withReadLock_unfold
#check @SeLe4n.Kernel.Concurrency.withWriteLock_unfold
#check @SeLe4n.Kernel.Concurrency.peekTicketLockEncoding_roundtrip_u32_masked
#check @SeLe4n.Kernel.Concurrency.peekTicketLockNextTicket_is_high32
#check @SeLe4n.Kernel.Concurrency.peekTicketLockServing_is_low32
end LockBridge

/-! ## `LockPrimitives` -/
section LockPrimitives
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveCategory
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.memoryModel
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.ticketLock
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.rwLock
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveCategory.refinement
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveTheorem
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveTheorem.description
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveTheorem.identifier
#check @SeLe4n.Kernel.Concurrency.LockPrimitiveTheorem.category
#check @SeLe4n.Kernel.Concurrency.lockPrimitives
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_count
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_memoryModel_count
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_ticketLock_count
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_rwLock_count
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_refinement_count
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_partition_sum
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_identifiers_nodup
#check @SeLe4n.Kernel.Concurrency.lockPrimitives_descriptions_nodup
end LockPrimitives

/-! ## `PhaseTheoremManifest` -/
section PhaseTheoremManifest
#check @SeLe4n.Kernel.Concurrency.SmpCompletionPhase
#check @SeLe4n.Kernel.Concurrency.SmpCompletionPhase.all
#check @SeLe4n.Kernel.Concurrency.SmpCompletionPhase.mem_all
#check @SeLe4n.Kernel.Concurrency.SmpCompletionPhase.all_nodup
#check @SeLe4n.Kernel.Concurrency.SmpCompletionPhase.all_length
#check @SeLe4n.Kernel.Concurrency.PhaseInventoryKind
#check @SeLe4n.Kernel.Concurrency.PhaseInventoryKind.theoremInventory
#check @SeLe4n.Kernel.Concurrency.PhaseInventoryKind.assumptionLedger
#check @SeLe4n.Kernel.Concurrency.PhaseInventoryKind.unregistered
#check @SeLe4n.Kernel.Concurrency.PhaseTheoremEntry
#check @SeLe4n.Kernel.Concurrency.PhaseTheoremEntry.phase
#check @SeLe4n.Kernel.Concurrency.PhaseTheoremEntry.label
#check @SeLe4n.Kernel.Concurrency.PhaseTheoremEntry.kind
#check @SeLe4n.Kernel.Concurrency.PhaseTheoremEntry.inventories
#check @SeLe4n.Kernel.Concurrency.PhaseTheoremEntry.theoremCount
#check @SeLe4n.Kernel.Concurrency.smpPhaseTheoremManifest
#check @SeLe4n.Kernel.Concurrency.smpPhaseEntry?
#check @SeLe4n.Kernel.Concurrency.smpPhaseEntryCount
#check @SeLe4n.Kernel.Concurrency.smpPhaseTheoremCount
#check @SeLe4n.Kernel.Concurrency.smpInventoriedEntryCount
#check @SeLe4n.Kernel.Concurrency.smpInventoriedTheoremCount
#check @SeLe4n.Kernel.Concurrency.smpPhaseTheoremManifest_covers_all
#check @SeLe4n.Kernel.Concurrency.smpPhaseTheoremManifest_covers
#check @SeLe4n.Kernel.Concurrency.smpPhaseTheoremManifest_phases_nodup
#check @SeLe4n.Kernel.Concurrency.smpPhaseTheoremManifest_length
#check @SeLe4n.Kernel.Concurrency.smpPhase_verifiedLockPrimitives_entryCount_eq_inventories
#check @SeLe4n.Kernel.Concurrency.smpPhase_perObjectLocks_entryCount_eq_inventories
#check @SeLe4n.Kernel.Concurrency.smpPhase_perCoreScheduler_entryCount_eq_inventories
#check @SeLe4n.Kernel.Concurrency.smpPhase_foundations_theoremCount_zero
#check @SeLe4n.Kernel.Concurrency.smpPhase_perCoreState_theoremCount_zero
#check @SeLe4n.Kernel.Concurrency.smpPhase_unregistered_theoremCount_zero
#check @SeLe4n.Kernel.Concurrency.smp_inventoried_theorem_count
#check @SeLe4n.Kernel.Concurrency.smp_inventoried_entry_count
#check @SeLe4n.Kernel.Concurrency.smp_inventoried_theorem_count_lt_entry_count
#check @SeLe4n.Kernel.Concurrency.smp_inventoried_theorem_count_decomposition
#check @SeLe4n.Kernel.Concurrency.smp_inventoried_entry_count_decomposition
#check @SeLe4n.Kernel.Concurrency.censusCoversManifest
end PhaseTheoremManifest

/-! ## `TicketLockRefinement` -/
section TicketLockRefinement
#check @SeLe4n.Kernel.Concurrency.TicketLockConcrete
#check @SeLe4n.Kernel.Concurrency.TicketLockConcrete.nextTicket
#check @SeLe4n.Kernel.Concurrency.TicketLockConcrete.serving
#check @SeLe4n.Kernel.Concurrency.TicketLockConcrete.unheld
#check @SeLe4n.Kernel.Concurrency.ticketLockSim
#check @SeLe4n.Kernel.Concurrency.ticketLockSim_unheld
#check @SeLe4n.Kernel.Concurrency.ticketLockSim_preserved_by_tryAcquire
#check @SeLe4n.Kernel.Concurrency.ticketLockSim_preserved_by_release
#check @SeLe4n.Kernel.Concurrency.ticketLockSim_preserved_by_observeServing
#check @SeLe4n.Kernel.Concurrency.rust_ticketLock_refines_lean
-- The ticket lock bridge raised to the RwLock standard: an operational
-- concrete step function, a state-indexed block relation with a stutter
-- prefix for the unbounded now_serving spin, trace composition that does not
-- assume its own per-block conclusion, and a falsifiability witness in place
-- of the tautological fourth conjunct.
#check @SeLe4n.Kernel.Concurrency.ConcreteTicketLockOp
#check @SeLe4n.Kernel.Concurrency.TicketLockConcrete.applyOp
#check @SeLe4n.Kernel.Concurrency.ticketFoldBlock
#check @SeLe4n.Kernel.Concurrency.TicketStutter
#check @SeLe4n.Kernel.Concurrency.TicketLockState.tryAcquire_counters
#check @SeLe4n.Kernel.Concurrency.TicketLockState.tryAcquire_noop_of_pending
#check @SeLe4n.Kernel.Concurrency.TicketLockState.tryAcquire_noop_of_held
#check @SeLe4n.Kernel.Concurrency.TicketLockState.release_counters
#check @SeLe4n.Kernel.Concurrency.TicketLockState.release_noop
#check @SeLe4n.Kernel.Concurrency.TicketLockState.observeServing_noop
#check @SeLe4n.Kernel.Concurrency.ticketBlock
#check @SeLe4n.Kernel.Concurrency.ticketBlock_preserves_ticketLockSim
#check @SeLe4n.Kernel.Concurrency.ListTicketBlocks
#check @SeLe4n.Kernel.Concurrency.ticketTrace_preserves_ticketLockSim
-- PR #890 review round 4: the ticket bridge covers exactly the calls the
-- implementation defines.  A re-acquisition by a queued or holding core and
-- a release by a non-holder are spec no-ops with NO block shape; the contract
-- is a predicate every shape satisfies, and every admitted trace respects it.
#check @SeLe4n.Kernel.Concurrency.TicketLockState.callerContract
#check @SeLe4n.Kernel.Concurrency.ticketBlock_respects_contract
#check @SeLe4n.Kernel.Concurrency.TicketLockState.contractTrace
#check @SeLe4n.Kernel.Concurrency.ListTicketBlocks_contractTrace
example (abs : SeLe4n.Kernel.Concurrency.TicketLockState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (blk : List SeLe4n.Kernel.Concurrency.ConcreteTicketLockOp)
    (h : SeLe4n.Kernel.Concurrency.ticketBlock abs (.release c) blk) :
    abs.held.map Prod.fst = some c :=
  SeLe4n.Kernel.Concurrency.ticketBlock_respects_contract h
example (abs : SeLe4n.Kernel.Concurrency.TicketLockState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (blk : List SeLe4n.Kernel.Concurrency.ConcreteTicketLockOp)
    (h : SeLe4n.Kernel.Concurrency.ticketBlock abs (.tryAcquire c) blk) :
    c ∉ abs.pending.map Prod.fst :=
  (SeLe4n.Kernel.Concurrency.ticketBlock_respects_contract h).1
#check @SeLe4n.Kernel.Concurrency.ticketBlock_release_moves_serving
#check @SeLe4n.Kernel.Concurrency.ticketLockSim_not_universal
end TicketLockRefinement

/-! ## `QueuedRwLockRefinement` -/
section QueuedRwLockRefinement
-- The concrete state and its ticket-carrying operation alphabet.
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockOp
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockOp.isObservation
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete.applyOp
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete.opEnabled
#check @SeLe4n.Kernel.Concurrency.queuedFoldBlock
#check @SeLe4n.Kernel.Concurrency.QueuedStutter
-- The ticket protocol well-formedness, over the concrete model
-- alone: the mutual-exclusion argument, and what makes both spins terminate.
#check @SeLe4n.Kernel.Concurrency.ticketRange
#check @SeLe4n.Kernel.Concurrency.QueuedTicketWf
#check @SeLe4n.Kernel.Concurrency.QueuedTicketWf.preserved
#check @SeLe4n.Kernel.Concurrency.queued_entry_is_exclusive
#check @SeLe4n.Kernel.Concurrency.queued_no_reader_entry_while_served
#check @SeLe4n.Kernel.Concurrency.queued_release_read_strictly_decreases
#check @SeLe4n.Kernel.Concurrency.queued_await_turn_terminates
-- The simulation relation and its characterizations.
#check @SeLe4n.Kernel.Concurrency.queuedWriterOffset
#check @SeLe4n.Kernel.Concurrency.queuedLedgerCores
#check @SeLe4n.Kernel.Concurrency.queuedSim
#check @SeLe4n.Kernel.Concurrency.queuedSim_unheld
#check @SeLe4n.Kernel.Concurrency.queuedSim_outstanding
#check @SeLe4n.Kernel.Concurrency.queuedSim_writer_held
#check @SeLe4n.Kernel.Concurrency.queuedSim_head_waiter
#check @SeLe4n.Kernel.Concurrency.queuedSim_waiter_ticket
-- The per-entry-point block step relation.
#check @SeLe4n.Kernel.Concurrency.takeTicketOps
#check @SeLe4n.Kernel.Concurrency.readerEnterOps
#check @SeLe4n.Kernel.Concurrency.writerEnterOps
#check @SeLe4n.Kernel.Concurrency.releaseWriteOps
#check @SeLe4n.Kernel.Concurrency.readerAdmitFrom
#check @SeLe4n.Kernel.Concurrency.promoteFrom
#check @SeLe4n.Kernel.Concurrency.promoteFrom_preserves_queuedSim
#check @SeLe4n.Kernel.Concurrency.queuedBlock
#check @SeLe4n.Kernel.Concurrency.queuedBlock_preserves_queuedSim
-- Trace composition, stated so it does NOT take its own per-block
-- conclusion as a hypothesis (the defect the D-4 rows exist to remove).
#check @SeLe4n.Kernel.Concurrency.ListQueuedBlocks
#check @SeLe4n.Kernel.Concurrency.queuedTrace_preserves_queuedSim
-- The payoff: the deployed lock refines the Lean FIFO spec end to
-- end, and admits in the spec order.
-- The queued bridge carries the withdrawal: the tombstoned ledger, the live
-- projection, the skip loop, and the withdrawal blocks.
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete.liveLedger
#check @SeLe4n.Kernel.Concurrency.queuedHeadLive
#check @SeLe4n.Kernel.Concurrency.skipDeadOps
#check @SeLe4n.Kernel.Concurrency.skipDeadOps_spec
#check @SeLe4n.Kernel.Concurrency.readerAdmitFrom
#check @SeLe4n.Kernel.Concurrency.readerAdmitFrom_spec
#check @SeLe4n.Kernel.Concurrency.promoteFrom
#check @SeLe4n.Kernel.Concurrency.promoteFrom_preserves_queuedSim
#check @SeLe4n.Kernel.Concurrency.queuedBlock_step_cancel_noop
#check @SeLe4n.Kernel.Concurrency.queuedBlock_step_cancel_queued
-- The withdrawal slot as a precondition of the issue (WS-LC closure audit):
-- one outstanding ticket per core, so at most one withdrawal to publish per
-- core, so the unconditional store in cancel never overwrites, and the
-- enqueue blocks require the slot empty, as enqueue waits for it.
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete.holdsTicket
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete.withdrawalPending
#check @SeLe4n.Kernel.Concurrency.QueuedTicketWf.holder_ticket_unique
#check @SeLe4n.Kernel.Concurrency.QueuedTicketWf.publish_slot_empty
#check @SeLe4n.Kernel.Concurrency.queuedSim_not_holdsTicket
-- Relation anchors, not presence: the precondition of the issue HAS the
-- no-outstanding-ticket conjunct, the invariant HAS the one-ticket-per-core
-- conjunct, and the enqueue blocks REQUIRE the slot empty.  Deleting any of
-- the three keeps every name above and fails here.
example (s : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (h : s.opEnabled (.nextTicketFetchAdd c)) : ¬ s.holdsTicket c := h.2
example (s : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete)
    (h : SeLe4n.Kernel.Concurrency.QueuedTicketWf s) : (s.ledger.map Prod.snd).Nodup :=
  h.ledgerCoresNodup
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (spin : List SeLe4n.Kernel.Concurrency.QueuedRwLockOp)
    (h₁ : c ∉ conc.heldRead) (h₂ : c ∉ conc.heldWrite) (h₃ : ∀ t, (c, t) ∉ conc.requests)
    (h₄ : abs.writerHeld.isSome ∨ abs.waiters ≠ [])
    (h₅ : SeLe4n.Kernel.Concurrency.QueuedStutter spin)
    (h₆ : conc.nextTicket.toNat + 1 < UInt64.size) (h₇ : ¬ conc.withdrawalPending c) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.tryAcquireRead c)
      (.heldLoad c :: .requestLoad c
        :: (SeLe4n.Kernel.Concurrency.takeTicketOps c conc.nextTicket.toNat .read ++ spin)) :=
  .acquireRead_enqueue abs conc c spin h₁ h₂ h₃ h₄ h₅ h₆ h₇
-- PR #890 review round 2: the held words.  The relation has a fifth conjunct
-- that represents the holders, every acquire and release block opens with the
-- held-word load, and the no-op blocks are that load, derived from the
-- relation rather than assumed of a stutter no code path performed.
#check @SeLe4n.Kernel.Concurrency.queuedHeldSim
#check @SeLe4n.Kernel.Concurrency.queuedHeldSim.copy
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockOp.heldLoad
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockOp.heldStore
#check @SeLe4n.Kernel.Concurrency.releaseReadOps
#check @SeLe4n.Kernel.Concurrency.heldLoad_stutter
#check @SeLe4n.Kernel.Concurrency.queuedFoldBlock_heldLoad_cons
-- The class closure behind rounds 2 and 3: the request words.  The relation
-- has a sixth conjunct that represents the one live request of each core; the
-- issue records it; the entry of a reader, the release of the writer and the
-- withdrawal clear it; and the queued no-op blocks are the two loads.
#check @SeLe4n.Kernel.Concurrency.queuedRequestsSim
#check @SeLe4n.Kernel.Concurrency.queuedRequestsSim.copy
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockOp.requestLoad
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockOp.requestStore
#check @SeLe4n.Kernel.Concurrency.queuedSim_involved_of_request
#check @SeLe4n.Kernel.Concurrency.queuedSim_involved_of_held
#check @SeLe4n.Kernel.Concurrency.queuedSim_not_involved
#check @SeLe4n.Kernel.Concurrency.queuedRequestsSim_issue
#check @SeLe4n.Kernel.Concurrency.heldRequestLoads_stutter
-- Relation anchors: the fifth conjunct IS the held relation and the sixth IS
-- the request relation; every no-op block is decided by the words the
-- implementation reads, never by an abstract fact; the effective release
-- clears the word BEFORE the count moves; the issue records the request; and
-- the writer release clears it between the held clear and the bit clear.
-- Each keeps every name above and fails if its relation is broken.
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete)
    (h : SeLe4n.Kernel.Concurrency.queuedSim abs conc) :
    SeLe4n.Kernel.Concurrency.queuedHeldSim abs conc := h.2.2.2.2.1
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete)
    (h : SeLe4n.Kernel.Concurrency.queuedSim abs conc) :
    SeLe4n.Kernel.Concurrency.queuedRequestsSim conc := h.2.2.2.2.2.1
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (h : c ∉ conc.heldRead) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.releaseRead c) [.heldLoad c] :=
  .releaseRead_noop abs conc c h
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (h : c ∈ conc.heldRead ∨ c ∈ conc.heldWrite) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.tryAcquireRead c) [.heldLoad c] :=
  .acquireRead_holder abs conc c h
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (t : Nat) (h₁ : c ∉ conc.heldRead) (h₂ : c ∉ conc.heldWrite) (h₃ : (c, t) ∈ conc.requests) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.tryAcquireRead c)
      [.heldLoad c, .requestLoad c] :=
  .acquireRead_queued abs conc c t h₁ h₂ h₃
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (t : Nat) (h₁ : c ∉ conc.heldRead) (h₂ : c ∉ conc.heldWrite) (h₃ : (c, t) ∈ conc.requests) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.tryAcquireWrite c)
      [.heldLoad c, .requestLoad c] :=
  .acquireWrite_queued abs conc c t h₁ h₂ h₃
example (c : SeLe4n.Kernel.Concurrency.CoreId) :
    SeLe4n.Kernel.Concurrency.releaseReadOps c
      = [.heldLoad c, .heldStore c none, .stateFetchSubReader c, .sev c] := rfl
example (c : SeLe4n.Kernel.Concurrency.CoreId) (t : Nat) :
    SeLe4n.Kernel.Concurrency.releaseWriteOps c t
      = [.heldLoad c, .heldStore c none, .requestStore c none,
         .stateFetchAndReaderMask c, .nowServingFetchAdd c t, .sev c] := rfl
example (c : SeLe4n.Kernel.Concurrency.CoreId) (t : Nat)
    (m : SeLe4n.Kernel.Concurrency.AccessMode) :
    SeLe4n.Kernel.Concurrency.takeTicketOps c t m
      = [.nextTicketFetchAdd c, .requestModeStore c m, .requestStore c (some t),
         .lastEnqueuedStore c] := rfl
example (c : SeLe4n.Kernel.Concurrency.CoreId) (t : Nat) :
    SeLe4n.Kernel.Concurrency.readerEnterOps c t
      = [.nowServingLoad c, .stateLoad c, .stateFetchAddReader c t, .heldStore c (some .read),
         .requestStore c none, .nowServingFetchAdd c t, .sev c] := rfl
-- PR #890 review round 3: the publish of a withdrawal REQUIRES a core holding
-- nothing (a holder withdraws nothing, decided by the same word), and the
-- withdrawal block OPENS with that load, then the request load, and clears
-- the request BEFORE it publishes; a holder and a core with no request each
-- take a no-op shape decided by its own word.
example (s : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (t : Nat) (h : s.opEnabled (.cancelPublish c t)) :
    c ∉ s.heldRead ∧ c ∉ s.heldWrite := ⟨h.2.2.1, h.2.2.2⟩
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (t : Nat) (spin : List SeLe4n.Kernel.Concurrency.QueuedRwLockOp)
    (h₁ : c ∉ conc.heldRead) (h₂ : c ∉ conc.heldWrite) (h₃ : (c, t) ∈ conc.requests)
    (h₄ : SeLe4n.Kernel.Concurrency.QueuedStutter spin) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.cancel c)
      (SeLe4n.Kernel.Concurrency.withdrawOps c t spin conc
        ++ SeLe4n.Kernel.Concurrency.cancelPromoteFrom
            (SeLe4n.Kernel.Concurrency.queuedFoldBlock conc
              (SeLe4n.Kernel.Concurrency.withdrawOps c t spin conc)) abs c) :=
  .cancel_queued abs conc c t spin h₁ h₂ h₃ h₄
-- PR #890 review round 5: the withdrawal ops are the three loads, the request
-- clear, the publish, the stutter and the skip loop, in that order; the
-- promotion the withdrawal hands on is the reader-run admission exactly when
-- the spec promotes, and nothing otherwise; the queued bridge folds it and the
-- CAS-retry bridge carries the run as a promoting release does.
example (c : SeLe4n.Kernel.Concurrency.CoreId) (t : Nat)
    (spin : List SeLe4n.Kernel.Concurrency.QueuedRwLockOp)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) :
    SeLe4n.Kernel.Concurrency.withdrawOps c t spin conc
      = .heldLoad c :: .requestLoad c :: .nowServingLoad c :: .requestStore c none
        :: .cancelPublish c t
        :: spin ++ SeLe4n.Kernel.Concurrency.skipDeadOps (conc.cancelled ++ [t]) conc.ledger := rfl
example (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete)
    (abs : SeLe4n.Kernel.Concurrency.RwLockState) (c : SeLe4n.Kernel.Concurrency.CoreId) :
    SeLe4n.Kernel.Concurrency.cancelPromoteFrom conc abs c
      = (if abs.cancelPromotes c then
          SeLe4n.Kernel.Concurrency.readerAdmitFrom conc
            ((abs.withdraw c).waiters.takeWhile
              (fun w => w.2 = SeLe4n.Kernel.Concurrency.AccessMode.read)).length
         else []) := rfl
#check @SeLe4n.Kernel.Concurrency.withdrawOps
#check @SeLe4n.Kernel.Concurrency.cancelPromoteFrom
#check @SeLe4n.Kernel.Concurrency.queuedBlock_step_withdraw
#check @SeLe4n.Kernel.Concurrency.readerRun_preserves_queuedSim
#check @SeLe4n.Kernel.Concurrency.queuedBlock_step_cancel_queued
-- PR #890 review round 5: the mode words.  The relation has a seventh conjunct
-- that pins each live request to the mode the spec queued it in (write for the
-- held writer), the issue stores the mode BEFORE the request word, and the
-- promotion lemma takes the relation and the distinctness of the queued cores
-- that make the promoted writer a write request.
#check @SeLe4n.Kernel.Concurrency.queuedRequestModesSim
#check @SeLe4n.Kernel.Concurrency.specModeOf
#check @SeLe4n.Kernel.Concurrency.queuedRequestModesSim.transfer
#check @SeLe4n.Kernel.Concurrency.queuedRequestModesSim.issue
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockOp.requestModeStore
#check @SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete.requestModes_only_moves_by_mode_store
#check @SeLe4n.Kernel.Concurrency.queuedFoldBlock_requestModes_of_no_mode_store
#check @SeLe4n.Kernel.Concurrency.readerAdmitFrom_no_mode_store
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete)
    (h : SeLe4n.Kernel.Concurrency.queuedSim abs conc) :
    SeLe4n.Kernel.Concurrency.queuedRequestModesSim abs conc := h.2.2.2.2.2.2
example (abs : SeLe4n.Kernel.Concurrency.RwLockState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (m : SeLe4n.Kernel.Concurrency.AccessMode) :
    SeLe4n.Kernel.Concurrency.specModeOf abs c m
      = ((m = .write ∧ abs.writerHeld = some c) ∨ (c, m) ∈ abs.waiters) := rfl
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (h : c ∈ conc.heldRead ∨ c ∈ conc.heldWrite) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.cancel c) [.heldLoad c] :=
  .cancel_holder abs conc c h
example (abs : SeLe4n.Kernel.Concurrency.RwLockState)
    (conc : SeLe4n.Kernel.Concurrency.QueuedRwLockConcrete) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (h₁ : c ∉ conc.heldRead) (h₂ : c ∉ conc.heldWrite) (h₃ : ∀ t, (c, t) ∉ conc.requests) :
    SeLe4n.Kernel.Concurrency.queuedBlock abs conc (.cancel c) [.heldLoad c, .requestLoad c] :=
  .cancel_noRequest abs conc c h₁ h₂ h₃
#check @SeLe4n.Kernel.Concurrency.queuedRwLock_refines_rwLockSpec
#check @SeLe4n.Kernel.Concurrency.queuedRwLock_admits_in_spec_order
end QueuedRwLockRefinement

/-! ## `FfiDeclarations` -/
section FfiDeclarations
#check @SeLe4n.Platform.FFI.ffiTicketLockStaticHandle
#check @SeLe4n.Platform.FFI.ffiTicketLockAcquire
#check @SeLe4n.Platform.FFI.ffiTicketLockRelease
#check @SeLe4n.Platform.FFI.ffiTicketLockPeekHolder
#check @SeLe4n.Platform.FFI.ffiTicketLockAcquireCount
#check @SeLe4n.Platform.FFI.ffiTicketLockReleaseCount
#check @SeLe4n.Platform.FFI.ffiRwLockStaticHandle
#check @SeLe4n.Platform.FFI.ffiRwLockAcquireRead
#check @SeLe4n.Platform.FFI.ffiRwLockReleaseRead
#check @SeLe4n.Platform.FFI.ffiRwLockAcquireWrite
#check @SeLe4n.Platform.FFI.ffiRwLockReleaseWrite
#check @SeLe4n.Platform.FFI.ffiRwLockSnapshot
#check @SeLe4n.Platform.FFI.ffiRwLockAcquireReadCount
#check @SeLe4n.Platform.FFI.ffiRwLockReleaseReadCount
#check @SeLe4n.Platform.FFI.ffiRwLockAcquireWriteCount
#check @SeLe4n.Platform.FFI.ffiRwLockReleaseWriteCount
#check @SeLe4n.Platform.FFI.ffiRwLockEnqueue
#check @SeLe4n.Platform.FFI.ffiRwLockIsServed
#check @SeLe4n.Platform.FFI.ffiRwLockCompleteRead
#check @SeLe4n.Platform.FFI.ffiRwLockCompleteWrite
#check @SeLe4n.Platform.FFI.ffiRwLockCancel
#check @SeLe4n.Platform.FFI.ffiRwLockCancelCount
end FfiDeclarations

/-! ## `FreezeProofs` -/
section FreezeProofs
#check @SeLe4n.Model.get_some_of_toList_contains
#check @SeLe4n.Model.toList_all_iff_forall_get_some
end FreezeProofs

/-! ## `LockSet` -/
section LockSet
-- SM3.B.1: KernelObject.lockKind + per-variant simp lemmas.
-- SM3.B.1: LockId.fromObject + per-variant simp lemmas.
-- SM3.B.2: LockId.lookup + structural theorems.
-- SM3.B.5..B.8: LockSet structure + canonical sort + theorems.
#check @SeLe4n.Kernel.Concurrency.LockSet
#check @SeLe4n.Kernel.Concurrency.LockSet.empty
#check @SeLe4n.Kernel.Concurrency.LockSet.singleton
#check @SeLe4n.Kernel.Concurrency.LockSet.insertOrMerge
#check @SeLe4n.Kernel.Concurrency.LockSet.union
#check @SeLe4n.Kernel.Concurrency.LockSet.containsKey
#check @SeLe4n.Kernel.Concurrency.LockSet.size
#check @SeLe4n.Kernel.Concurrency.LockSet.lockAcquireSequence
#check @SeLe4n.Kernel.Concurrency.LockSet.lockAcquireSequence_ordered
#check @SeLe4n.Kernel.Concurrency.LockSet.lockAcquireSequence_complete
#check @SeLe4n.Kernel.Concurrency.LockSet.lockAcquireSequence_canonical
#check @SeLe4n.Kernel.Concurrency.LockSet.lockAcquireSequence_length
#check @SeLe4n.Kernel.Concurrency.LockSet.lockAcquireSequence_perm
#check @SeLe4n.Kernel.Concurrency.LockSet.fst_inj_at_pairs
#check @SeLe4n.Kernel.Concurrency.LockSet.insertOrMerge_mem
-- SM3.B AccessMode algebra.
#check @SeLe4n.Kernel.Concurrency.AccessMode.lub
#check @SeLe4n.Kernel.Concurrency.AccessMode.lub_idem
#check @SeLe4n.Kernel.Concurrency.AccessMode.lub_comm
#check @SeLe4n.Kernel.Concurrency.AccessMode.lub_assoc
#check @SeLe4n.Kernel.Concurrency.AccessMode.conflicts
#check @SeLe4n.Kernel.Concurrency.AccessMode.conflicts_symm
-- SM3.B LockSet structural helpers (audit-pass-1 additions).
#check @SeLe4n.Kernel.Concurrency.LockSet.union_mem_inv
#check @SeLe4n.Kernel.Concurrency.LockSet.union_empty
#check @SeLe4n.Kernel.Concurrency.LockSet.containsKey_iff
#check @SeLe4n.Kernel.Concurrency.LockSet.empty_pairs
#check @SeLe4n.Kernel.Concurrency.LockSet.singleton_pairs
-- SM3.B.3: Per-transition lockSet declarations.
#check @SeLe4n.Kernel.Concurrency.lockSet_endpointSend
#check @SeLe4n.Kernel.Concurrency.lockSet_endpointReceive
#check @SeLe4n.Kernel.Concurrency.lockSet_endpointCall
#check @SeLe4n.Kernel.Concurrency.lockSet_endpointReply
#check @SeLe4n.Kernel.Concurrency.lockSet_replyRecv
#check @SeLe4n.Kernel.Concurrency.lockSet_notificationSignal
#check @SeLe4n.Kernel.Concurrency.lockSet_notificationWait
#check @SeLe4n.Kernel.Concurrency.lockSet_cspaceMint
#check @SeLe4n.Kernel.Concurrency.lockSet_cspaceCopy
#check @SeLe4n.Kernel.Concurrency.lockSet_cspaceMove
#check @SeLe4n.Kernel.Concurrency.lockSet_cspaceDelete
#check @SeLe4n.Kernel.Concurrency.lockSet_untypedRetype
#check @SeLe4n.Kernel.Concurrency.lockSet_vspaceMap
#check @SeLe4n.Kernel.Concurrency.lockSet_vspaceUnmap
#check @SeLe4n.Kernel.Concurrency.lockSet_serviceRegister
#check @SeLe4n.Kernel.Concurrency.lockSet_serviceRevoke
#check @SeLe4n.Kernel.Concurrency.lockSet_serviceQuery
#check @SeLe4n.Kernel.Concurrency.lockSet_schedContextConfigure
#check @SeLe4n.Kernel.Concurrency.lockSet_schedContextBind
#check @SeLe4n.Kernel.Concurrency.lockSet_schedContextUnbind
#check @SeLe4n.Kernel.lockSet_tcbSuspendOnCore
#check @SeLe4n.Kernel.Concurrency.lockSet_tcbResume
#check @SeLe4n.Kernel.Concurrency.lockSet_tcbSetPriority
#check @SeLe4n.Kernel.Concurrency.lockSet_tcbSetMCPriority
#check @SeLe4n.Kernel.Concurrency.lockSet_tcbSetIPCBuffer
-- The capability-transfer destination is a declared member of the send and call
-- footprints, and the capless shape is definitionally what it was.  (Workstream
-- cite in the shell comment introducing this block -- a heredoc body is script
-- content to the identifier-naming gate, not prose.)
#check @SeLe4n.Kernel.Concurrency.lockSet_endpointSend_capless
#check @SeLe4n.Kernel.Concurrency.lockSet_endpointCall_capless_donationless
-- SM3.B.4: permittedKinds + per-transition lockSet_consistent_*.
#check @SeLe4n.Kernel.Concurrency.permittedKinds
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_send
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_receive
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_call
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_reply
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_replyRecv
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_notificationSignal
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_notificationWait
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_cspaceMint
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_cspaceCopy
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_cspaceMove
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_cspaceDelete
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_untypedRetype
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_vspaceMap
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_vspaceUnmap
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_serviceRegister
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_serviceRevoke
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_serviceQuery
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_schedContextConfigure
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_schedContextBind
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_schedContextUnbind
#check @SeLe4n.Kernel.lockSet_tcbSuspendOnCore_correct
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_tcbResume
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_tcbSetPriority
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_tcbSetMCPriority
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_tcbSetIPCBuffer
-- SM3.B.3 audit-pass-5 — PIP-chain-walk start markers (+ SM6.E suspend).
#check @SeLe4n.Kernel.Concurrency.pipChainStart_endpointCall
#check @SeLe4n.Kernel.Concurrency.pipChainStart_endpointReply
#check @SeLe4n.Kernel.Concurrency.pipChainStart_replyRecv
#check @SeLe4n.Kernel.Concurrency.pipChainStart_tcbSuspend
-- SM3.B Inventory aggregator.
#check @SeLe4n.Kernel.Concurrency.LockSetCategory
#check @SeLe4n.Kernel.Concurrency.LockSetTheorem
#check @SeLe4n.Kernel.Concurrency.lockSetTheorems
#check @SeLe4n.Kernel.Concurrency.lockSetTheorems_count
#check @SeLe4n.Kernel.Concurrency.lockSetTheorems_lockSet_count
#check @SeLe4n.Kernel.Concurrency.lockSetTheorems_consistency_count
#check @SeLe4n.Kernel.Concurrency.lockSetTheorems_acquireSort_count
#check @SeLe4n.Kernel.Concurrency.lockSetTheorems_algebra_count
#check @SeLe4n.Kernel.Concurrency.lockSetTheorems_chainStart_count
#check @SeLe4n.Kernel.Concurrency.lockSetTheorems_partition_sum
#check @SeLe4n.Kernel.Concurrency.lockSetTheorems_identifiers_nodup
#check @SeLe4n.Kernel.Concurrency.lockSetTheorems_descriptions_nodup
#check @SeLe4n.Kernel.Concurrency.lockSet_consistent_aggregate_covers_every_syscall
end LockSet

/-! ## `BracketSpec` -/
section BracketSpec
-- SM3.C.1: withLockSet combinator + unfolding lemmas.
#check @SeLe4n.Kernel.Concurrency.withLockSet
#check @SeLe4n.Kernel.Concurrency.withLockSet_empty
#check @SeLe4n.Kernel.Concurrency.withLockSet_eq_decomposition
#check @SeLe4n.Kernel.Concurrency.withLockSet_snd
-- SM3.C.1 helpers: AccessMode → RwLockOp; the store primitive the serializability model writes through.
#check @SeLe4n.Kernel.Concurrency.AccessMode.toAcquireOp
#check @SeLe4n.Kernel.Concurrency.AccessMode.toReleaseOp
#check @SeLe4n.Kernel.Concurrency.updateObjectAt
-- SM3.C.4: the per-lock holder predicate `LockState.held` reads.
#check @SeLe4n.Kernel.Concurrency.RwLockState.coreHolds
-- SM3.C.4 audit-pass-1 (Comments 3, 4): abstract acquire grants on available lock.
#check @SeLe4n.Kernel.Concurrency.RwLockState.unheld_acquire_grants
#check @SeLe4n.Kernel.Concurrency.RwLockState.unheld_acquire_release_roundtrip
-- SM3.C.5/C.6 ordering theorems.
#check @SeLe4n.Kernel.Concurrency.acquireOrder
#check @SeLe4n.Kernel.Concurrency.releaseOrder
#check @SeLe4n.Kernel.Concurrency.releaseOrder_eq_acquireOrder_reverse
#check @SeLe4n.Kernel.Concurrency.lockSet_acquired_in_order
#check @SeLe4n.Kernel.Concurrency.lockSet_released_in_reverse
-- SM3.C.7/C.8 atomicity/invariant-preservation theorems (ghost-bracket cut: over the pair).
#check @SeLe4n.Kernel.Concurrency.withLockSet_three_phase_decomposition
#check @SeLe4n.Kernel.Concurrency.lockSet_atomic_under_2pl
#check @SeLe4n.Kernel.Concurrency.withLockSet_invariant_preserved
-- SM3.C.8 audit-pass-1 (Comment 7): substantive acquire-grants theorems.
#check @SeLe4n.Kernel.Concurrency.withLockSet_satisfies_strict_2PL
#check @SeLe4n.Kernel.Concurrency.withLockSet_computation
-- SM3.C.7 (Group-B): observational atomicity — ghost-bracket cut: hypothesis-free over
-- the pair; the lock-insensitive-observer machinery it needed is gone.
#check @SeLe4n.Kernel.Concurrency.lockSet_observer_atomic
#check @SeLe4n.Kernel.Concurrency.threadIpcStateObserver
#check @SeLe4n.Kernel.Concurrency.notificationDeliveryObserver
-- The shrinking phase withdraws before it releases, and the payoff that
-- makes the old "released is not fully unwound" caveat false.
#check @SeLe4n.Kernel.Concurrency.AccessMode.toCancelOp
#check @SeLe4n.Kernel.Concurrency.rwLock_cancel_not_queued
#check @SeLe4n.Kernel.Concurrency.rwLock_release_preserves_not_queued
-- The ghost lock state (Locks/LockState.lean): its order, its folds and the refinement lift.
#check @SeLe4n.Kernel.Concurrency.LockKey
#check @SeLe4n.Kernel.Concurrency.LockKey.le_total
#check @SeLe4n.Kernel.Concurrency.LockKey.ofLockId_le_of_le
#check @SeLe4n.Kernel.Concurrency.lockAcquireSequence_ordered
#check @SeLe4n.Kernel.Concurrency.LockState
#check @SeLe4n.Kernel.Concurrency.LockState.applySeq_key
#check @SeLe4n.Kernel.Concurrency.LockState.acquireAll_unheld_held
#check @SeLe4n.Kernel.Concurrency.LockState.unwindAll_not_queued
#check @SeLe4n.Kernel.Concurrency.LockState.acquireAll_unwindAll_unheld
#check @SeLe4n.Kernel.Concurrency.LockState.applySeq_unheld_key_refines
-- The bracket as a specification over the ghost lock state (Locks/BracketSpec.lean).
#check @SeLe4n.Kernel.Concurrency.LockedSystemState
#check @SeLe4n.Kernel.Concurrency.LockState.bracket
#check @SeLe4n.Kernel.Concurrency.LockState.bracketDeclared
#check @SeLe4n.Kernel.Concurrency.LockState.bracket_unheld
#check @SeLe4n.Kernel.Concurrency.LockState.acquireAll_unheld_heldAll_pairs
#check @SeLe4n.Kernel.Concurrency.withLockSet
#check @SeLe4n.Kernel.Concurrency.withLockSet_eq_decomposition
#check @SeLe4n.Kernel.Concurrency.withLockSet_fst_kernel
#check @SeLe4n.Kernel.Concurrency.withLockSet_fst_locks
#check @SeLe4n.Kernel.Concurrency.withLockSet_snd
#check @SeLe4n.Kernel.Concurrency.withLockSet_empty
#check @SeLe4n.Kernel.Concurrency.withLockSet_locks_of_unheld
#check @SeLe4n.Kernel.Concurrency.BracketSpec
#check @SeLe4n.Kernel.Concurrency.BracketSpec.run
#check @SeLe4n.Kernel.Concurrency.BracketSpec.runGhost
#check @SeLe4n.Kernel.Concurrency.BracketSpec.runGhost_kernel
#check @SeLe4n.Kernel.Concurrency.BracketSpec.runGhost_fst
#check @SeLe4n.Kernel.Concurrency.BracketSpec.runGhost_locks
#check @SeLe4n.Kernel.Concurrency.BracketSpec.runGhost_undeclared
#check @SeLe4n.Kernel.Concurrency.BracketSpec.runGhost_declared
#check @SeLe4n.Kernel.Concurrency.BracketSpec.runGhost_eq_withLockSet
#check @SeLe4n.Kernel.Concurrency.BracketSpec.runGhost_locks_of_unheld
#check @SeLe4n.Kernel.Concurrency.BracketSpec.run_covers
#check @SeLe4n.Kernel.Concurrency.BracketSpec.guard
#check @SeLe4n.Kernel.Concurrency.BracketSpec.guard_of_unheld
#check @SeLe4n.Kernel.Concurrency.BracketSpec.not_guard_of_contended
#check @SeLe4n.Kernel.Concurrency.RwLockState.acquire_not_grants_of_writerHeld
#check @SeLe4n.Kernel.footprintCoversWrites
#check @SeLe4n.Kernel.footprintCoversWrites_refl
#check @SeLe4n.Kernel.footprintCoversWrites_clearReschedulePendingOnCore
#check @SeLe4n.Kernel.footprintCoversWrites_mono
#check @SeLe4n.Kernel.Concurrency.RwLockState.applyOp_cancel_of_not_queued
-- SM3.C.11 dynamic chain walker + deadlock-freedom witness.
#check @SeLe4n.Kernel.Concurrency.MAX_PIP_RETRIES
#check @SeLe4n.Kernel.Concurrency.MAX_PIP_RETRIES_pos
#check @SeLe4n.Kernel.Concurrency.PipChainPath
#check @SeLe4n.Kernel.Concurrency.PipChainPath.singleton
#check @SeLe4n.Kernel.Concurrency.PipChainPath.length
#check @SeLe4n.Kernel.Concurrency.WalkOutcome
#check @SeLe4n.Kernel.Concurrency.walkStep
#check @SeLe4n.Kernel.Concurrency.walkAndAcquire
-- WS-LS: the chain lock sequence; the runtime extension is deleted.
#check @SeLe4n.Kernel.Concurrency.chainLockSeq_keys_nodup
#check @SeLe4n.Kernel.Concurrency.chainLockSeq_sorted
#check @SeLe4n.Kernel.Concurrency.chainLockSeq_lockAcquireSequence
#check @SeLe4n.Kernel.Concurrency.LockSet.ofList?
#check @SeLe4n.Kernel.Concurrency.LockSet.ofList?_isSome_of_nodup
#check @SeLe4n.Kernel.Concurrency.LockSet.ofList?_none_of_dup
#check @SeLe4n.Kernel.PriorityInheritance.pipChainSchedFootprint_resolves
#check @SeLe4n.Kernel.Concurrency.chainFollowsBlockingServer
#check @SeLe4n.Kernel.Concurrency.walkStep_extended_increases_objId
#check @SeLe4n.Kernel.Concurrency.walkStep_extended_blockingServer
#check @SeLe4n.Kernel.Concurrency.walkAndAcquire_path_ascending_in_ObjId_if_terminated
#check @SeLe4n.Kernel.Concurrency.walkAndAcquire_terminated_followsChain
#check @SeLe4n.Kernel.Concurrency.walkAndAcquire_terminated_satisfies_path_structure
#check @SeLe4n.Kernel.Concurrency.walkAndAcquireAux_terminated_length_le
#check @SeLe4n.Kernel.Concurrency.walkAndAcquire_terminated_length_bounded
#check @SeLe4n.Kernel.Concurrency.walkAndAcquire_total
-- SM3.C.11.c (Group-B): conjunct-1 establishment over the ghost table.
#check @SeLe4n.Kernel.Concurrency.chainLockSeq
#check @SeLe4n.Kernel.Concurrency.chainLockSeq_acquire_establishes_pathHeld
-- SM3.C.11.d (Group-B): two-core deadlock-freedom.
#check @SeLe4n.Kernel.Concurrency.coreWaitsForLock
#check @SeLe4n.Kernel.Concurrency.dynamic_chain_deadlock_free
#check @SeLe4n.Kernel.Concurrency.dynamic_chain_no_mutual_wait
end BracketSpec

/-! ## `DeadlockInventory` -/
section DeadlockInventory
-- SM3.D.1: KernelExecution model + blockedAt / heldBy.
#check @SeLe4n.Kernel.Concurrency.KernelExecution
#check @SeLe4n.Kernel.Concurrency.blockedAt
#check @SeLe4n.Kernel.Concurrency.heldBy
-- SM3.D.4: hypotheses (per-core + execution-level) + ladder invariant.
#check @SeLe4n.Kernel.Concurrency.coreFollows2PL
#check @SeLe4n.Kernel.Concurrency.coreAcquiresInOrder
#check @SeLe4n.Kernel.Concurrency.executionFollows2PL
#check @SeLe4n.Kernel.Concurrency.executionAcquiresInLockKeyOrder
#check @SeLe4n.Kernel.Concurrency.ladder_of_2pl_and_order
-- SM3.D.3: lockOrder_strict, over LockKey since the lock-state separation.
#check @SeLe4n.Kernel.Concurrency.lockOrder_strict
#check @SeLe4n.Kernel.Concurrency.LockKey.lt_irrefl
#check @SeLe4n.Kernel.Concurrency.LockKey.lt_trans
#check @SeLe4n.Kernel.Concurrency.LockKey.lt_asymm
-- SM3.D.1 / SM3.D.4: noDeadlock + decidability + Theorem 2.1.9.
#check @SeLe4n.Kernel.Concurrency.noDeadlock
#check @SeLe4n.Kernel.Concurrency.mutualBlocked
#check @SeLe4n.Kernel.Concurrency.noDeadlockDec
#check @SeLe4n.Kernel.Concurrency.noDeadlock_iff_dec
#check @SeLe4n.Kernel.Concurrency.noDeadlock_definition_decidable
#check @SeLe4n.Kernel.Concurrency.deadlockFreedom_under_2pl_and_ordering
-- SM3.D.5: wait-graph acyclicity.
#check @SeLe4n.Kernel.Concurrency.waitsForCore
#check @SeLe4n.Kernel.Concurrency.blockedWaitsFor
#check @SeLe4n.Kernel.Concurrency.ReachesPlus
#check @SeLe4n.Kernel.Concurrency.Acyclic
#check @SeLe4n.Kernel.Concurrency.waitGraph
#check @SeLe4n.Kernel.Concurrency.blockedWaitsFor_wanted_lt
#check @SeLe4n.Kernel.Concurrency.reachesPlus_wanted_lt
#check @SeLe4n.Kernel.Concurrency.waitGraph_acyclic_under_2pl
#check @SeLe4n.Kernel.Concurrency.noDeadlock_of_waitGraph_acyclic
-- SM3.D.3 audit-pass: Irreflexive / Transitive (plan form).
#check @SeLe4n.Kernel.Concurrency.Irreflexive
#check @SeLe4n.Kernel.Concurrency.Transitive
#check @SeLe4n.Kernel.Concurrency.lockOrder_strict_classes
-- SM3.D.5b audit-pass: mode-aware (conflict) wait graph.
#check @SeLe4n.Kernel.Concurrency.ReachesPlus_mono
#check @SeLe4n.Kernel.Concurrency.Acyclic_mono
#check @SeLe4n.Kernel.Concurrency.conflictWaitsFor
#check @SeLe4n.Kernel.Concurrency.conflictWaitsFor_sub_blockedWaitsFor
#check @SeLe4n.Kernel.Concurrency.conflictWaitGraph_acyclic_under_2pl
-- SM3.D.6b audit-pass: static lock-set size bounds.
#check @SeLe4n.Kernel.Concurrency.insertOrMerge_size_le
#check @SeLe4n.Kernel.Concurrency.lockSetOfList_size_le
#check @SeLe4n.Kernel.Concurrency.lockSetExtendOpt_size_le
#check @SeLe4n.Kernel.Concurrency.size_le_1
#check @SeLe4n.Kernel.Concurrency.size_le_2
#check @SeLe4n.Kernel.Concurrency.size_le_3
#check @SeLe4n.Kernel.Concurrency.size_le_4
#check @SeLe4n.Kernel.Concurrency.lockSetTransitions_within_bound
-- SM3.D.6: bounded wait + KernelOperation + contention-sensitive WCRT.
#check @SeLe4n.Kernel.Concurrency.maxLockSetSize
#check @SeLe4n.Kernel.Concurrency.perLockWaitCost
#check @SeLe4n.Kernel.Concurrency.totalWaitCost
#check @SeLe4n.Kernel.Concurrency.sum_const_map
#check @SeLe4n.Kernel.Concurrency.totalWaitCost_eq
#check @SeLe4n.Kernel.Concurrency.totalWaitCost_le_bound
#check @SeLe4n.Kernel.Concurrency.KernelOperation
#check @SeLe4n.Kernel.Concurrency.KernelOperation.ofEndpointCall
#check @SeLe4n.Kernel.Concurrency.KernelOperation.ofReplyRecv
#check @SeLe4n.Kernel.KernelOperation.ofTcbSuspendOnCore
#check @SeLe4n.Kernel.Concurrency.otherCores
#check @SeLe4n.Kernel.Concurrency.otherCores_length_eq
#check @SeLe4n.Kernel.Concurrency.contendersAhead
#check @SeLe4n.Kernel.Concurrency.contendersAhead_le
#check @SeLe4n.Kernel.Concurrency.sum_le_length_mul
#check @SeLe4n.Kernel.Concurrency.sum_map_le_sum_map
#check @SeLe4n.Kernel.Concurrency.WCRT
#check @SeLe4n.Kernel.Concurrency.boundedWait_under_2pl
#check @SeLe4n.Kernel.Concurrency.WCRT_le_totalWaitCost
-- SM3.D §7: grounding bridge.
#check @SeLe4n.Kernel.Concurrency.acquireOrder_nodup
#check @SeLe4n.Kernel.Concurrency.CorePrefixOf
#check @SeLe4n.Kernel.Concurrency.coreFollows2PL_of_prefix
#check @SeLe4n.Kernel.Concurrency.coreAcquiresInOrder_of_prefix
#check @SeLe4n.Kernel.Concurrency.execution_satisfies_hypotheses_of_all_prefix
-- SM3.D §7b/§7c: model↔kernel bridge + twoCorePathScenario.
#check @SeLe4n.Kernel.Concurrency.executionOfHeld
#check @SeLe4n.Kernel.Concurrency.executionOfHeld_heldBy
#check @SeLe4n.Kernel.Concurrency.heldAll_realizes_heldBy
#check @SeLe4n.Kernel.Concurrency.twoCorePathScenario
-- SM3.D Inventory aggregator.
#check @SeLe4n.Kernel.Concurrency.DeadlockCategory
#check @SeLe4n.Kernel.Concurrency.DeadlockTheorem
#check @SeLe4n.Kernel.Concurrency.deadlockTheorems
#check @SeLe4n.Kernel.Concurrency.deadlockTheorems_count
#check @SeLe4n.Kernel.Concurrency.deadlockTheorems_model_count
#check @SeLe4n.Kernel.Concurrency.deadlockTheorems_hypotheses_count
#check @SeLe4n.Kernel.Concurrency.deadlockTheorems_order_count
#check @SeLe4n.Kernel.Concurrency.deadlockTheorems_deadlock_count
#check @SeLe4n.Kernel.Concurrency.deadlockTheorems_waitGraph_count
#check @SeLe4n.Kernel.Concurrency.deadlockTheorems_modeAware_count
#check @SeLe4n.Kernel.Concurrency.deadlockTheorems_sizeBound_count
#check @SeLe4n.Kernel.Concurrency.deadlockTheorems_boundedWait_count
#check @SeLe4n.Kernel.Concurrency.deadlockTheorems_grounding_count
#check @SeLe4n.Kernel.Concurrency.deadlockTheorems_partition_sum
#check @SeLe4n.Kernel.Concurrency.deadlockTheorems_identifiers_nodup
#check @SeLe4n.Kernel.Concurrency.deadlockTheorems_descriptions_nodup
end DeadlockInventory

/-! ## `SerializabilityInventory` -/
section SerializabilityInventory
-- SM3.E.2: KernelTransitionInstance model + applySequential.
#check @SeLe4n.Kernel.Concurrency.KernelTransitionInstance
#check @SeLe4n.Kernel.Concurrency.applySequential
#check @SeLe4n.Kernel.Concurrency.applySequential_cons
#check @SeLe4n.Kernel.Concurrency.applySequential_append
-- SM3.E.1: conflict relation + conflictOrder.
#check @SeLe4n.Kernel.Concurrency.ktiSharesConflictingLock
#check @SeLe4n.Kernel.Concurrency.ktiConflictsB
#check @SeLe4n.Kernel.Concurrency.ktiConflictsB_iff
#check @SeLe4n.Kernel.Concurrency.ktiSharesConflictingLock_symm
#check @SeLe4n.Kernel.Concurrency.conflictOrder
#check @SeLe4n.Kernel.Concurrency.conflictOrder_sharesConflictingLock
#check @SeLe4n.Kernel.Concurrency.conflictOrder_implies_conflictPrecedes
-- SM3.E.4: strict 2PL.
#check @SeLe4n.Kernel.Concurrency.KernelTransitionInstance.followsStrict2PL
#check @SeLe4n.Kernel.Concurrency.scheduleFollowsStrict2PL
#check @SeLe4n.Kernel.Concurrency.KernelTransitionInstance.ofWithLockSet
#check @SeLe4n.Kernel.Concurrency.strictly_2pl_preserved
#check @SeLe4n.Kernel.Concurrency.scheduleFollowsStrict2PL_of_ofWithLockSet
#check @SeLe4n.Kernel.Concurrency.conflictOrder_commit_le
-- SM3.E.5: commutativity lemmas.
#check @SeLe4n.Kernel.Concurrency.KernelTransitionInstance.actionsCommute
#check @SeLe4n.Kernel.Concurrency.KernelTransitionInstance.actionsCommute_symm
#check @SeLe4n.Kernel.Concurrency.KernelTransitionInstance.actionsCommute_of_action_id_left
#check @SeLe4n.Kernel.Concurrency.KernelTransitionInstance.actionsCommute_of_action_id_right
#check @SeLe4n.Kernel.Concurrency.applySequential_swap_adjacent
#check @SeLe4n.Kernel.Concurrency.CommutingReorder
#check @SeLe4n.Kernel.Concurrency.CommutingReorder.cons
#check @SeLe4n.Kernel.Concurrency.applySequential_eq_of_commutingReorder
#check @SeLe4n.Kernel.Concurrency.readOnlyInstance
#check @SeLe4n.Kernel.Concurrency.readOnlyInstance_action
#check @SeLe4n.Kernel.Concurrency.readOnlyInstance_actionsCommute
#check @SeLe4n.Kernel.Concurrency.readOnlyInstance_actionsCommute_readOnly
#check @SeLe4n.Kernel.Concurrency.setSchedulerAction
#check @SeLe4n.Kernel.Concurrency.disjointField_actionsCommute
#check @SeLe4n.Kernel.Concurrency.objStoreEquiv
#check @SeLe4n.Kernel.Concurrency.objStoreEquiv_refl
#check @SeLe4n.Kernel.Concurrency.objStoreEquiv_symm
#check @SeLe4n.Kernel.Concurrency.objStoreEquiv_trans
#check @SeLe4n.Kernel.Concurrency.updateObjectAt_preserves_invExt
#check @SeLe4n.Kernel.Concurrency.updateObjectAt_get?
#check @SeLe4n.Kernel.Concurrency.updateObjectAt_objStoreEquiv_comm
-- SM3.E.3: conflict-graph acyclicity (the acyclic conflict graph).
#check @SeLe4n.Kernel.Concurrency.conflictPrecedes
#check @SeLe4n.Kernel.Concurrency.conflictPrecedes_irreflexive
#check @SeLe4n.Kernel.Concurrency.conflictPrecedes_asymm
#check @SeLe4n.Kernel.Concurrency.ConflictReaches
#check @SeLe4n.Kernel.Concurrency.conflictReaches_commitTime_lt
#check @SeLe4n.Kernel.Concurrency.ConflictAcyclic
#check @SeLe4n.Kernel.Concurrency.conflictGraph_acyclic
#check @SeLe4n.Kernel.Concurrency.conflictPrecedes_total_of_distinct_commit
#check @SeLe4n.Kernel.Concurrency.conflictPrecedes_strict_total_of_distinct_commit
-- SM3.E.2/E.3: commit-sort serialization order + main theorem.
#check @SeLe4n.Kernel.Concurrency.insertByCommitTime
#check @SeLe4n.Kernel.Concurrency.commitSort
#check @SeLe4n.Kernel.Concurrency.insertByCommitTime_perm
#check @SeLe4n.Kernel.Concurrency.commitSort_perm
#check @SeLe4n.Kernel.Concurrency.insertByCommitTime_sorted
#check @SeLe4n.Kernel.Concurrency.commitSort_sorted
#check @SeLe4n.Kernel.Concurrency.commutesWithSmaller
#check @SeLe4n.Kernel.Concurrency.commutesWithSmaller_of_perm
#check @SeLe4n.Kernel.Concurrency.insertByCommitTime_commutingReorder
#check @SeLe4n.Kernel.Concurrency.outOfOrderCommute
#check @SeLe4n.Kernel.Concurrency.commitSort_commutingReorder
#check @SeLe4n.Kernel.Concurrency.serialEquivalent
#check @SeLe4n.Kernel.Concurrency.serialEquivalent_refl
#check @SeLe4n.Kernel.Concurrency.serializability_under_2pl
#check @SeLe4n.Kernel.Concurrency.serializability_under_2pl_exists
#check @SeLe4n.Kernel.Concurrency.outOfOrderCommute_of_forall_action_id
#check @SeLe4n.Kernel.Concurrency.serializability_of_readOnly_schedule
#check @SeLe4n.Kernel.Concurrency.commitSorted_respects_conflictPrecedes
#check @SeLe4n.Kernel.Concurrency.commitSorted_respects_conflictOrder
#check @SeLe4n.Kernel.Concurrency.conflictsCommitOrdered
#check @SeLe4n.Kernel.Concurrency.outOfOrderCommute_of_conflictsCommitOrdered
#check @SeLe4n.Kernel.Concurrency.serializability_under_2pl_of_conflicts_ordered
-- SM3.E.6: single-core proof preservation (Corollary 2.1.11).
#check @SeLe4n.Kernel.Concurrency.singleCore_invariant_preservation
#check @SeLe4n.Kernel.Concurrency.singleCore_proof_preservation
-- The atomicity bridge of the ghost-bracket cut: over the pair, hypothesis-free, and
-- as a kernel-state equality (`applySequentialWithLockSet_kernel`).
#check @SeLe4n.Kernel.Concurrency.withLockSet_observation_eq_action
#check @SeLe4n.Kernel.Concurrency.applySequentialWithLockSet
#check @SeLe4n.Kernel.Concurrency.applySequentialWithLockSet_nil
#check @SeLe4n.Kernel.Concurrency.applySequentialWithLockSet_cons
#check @SeLe4n.Kernel.Concurrency.applySequentialWithLockSet_kernel
#check @SeLe4n.Kernel.Concurrency.applySequentialWithLockSet_observation
#check @SeLe4n.Kernel.Concurrency.ActionObsCongr
#check @SeLe4n.Kernel.Concurrency.ActionPreservesInvExt
#check @SeLe4n.Kernel.Concurrency.KernelTransitionInstance.wellBehavedObs
#check @SeLe4n.Kernel.Concurrency.KernelTransitionInstance.actionsCommuteObs
#check @SeLe4n.Kernel.Concurrency.updateObjectAt_actionObsCongr
#check @SeLe4n.Kernel.Concurrency.updateObjectAt_actionPreservesInvExt
#check @SeLe4n.Kernel.Concurrency.updateObjectAt_wellBehavedObs
#check @SeLe4n.Kernel.Concurrency.applySequential_preservesInvExt
#check @SeLe4n.Kernel.Concurrency.applySequential_obsCongr
#check @SeLe4n.Kernel.Concurrency.applySequential_swap_front_obs
#check @SeLe4n.Kernel.Concurrency.applySequential_cons_obs
#check @SeLe4n.Kernel.Concurrency.outOfOrderCommuteObs
#check @SeLe4n.Kernel.Concurrency.insertByCommitTime_obs
#check @SeLe4n.Kernel.Concurrency.commitSort_obs
#check @SeLe4n.Kernel.Concurrency.serializability_under_2pl_obs
#check @SeLe4n.Kernel.Concurrency.objStoreWriteInstance
#check @SeLe4n.Kernel.Concurrency.objStoreWriteInstance_wellBehavedObs
#check @SeLe4n.Kernel.Concurrency.objStoreWriteInstance_actionsCommuteObs
-- SM3.E Inventory aggregator.
#check @SeLe4n.Kernel.Concurrency.SerializabilityCategory
#check @SeLe4n.Kernel.Concurrency.SerializabilityTheorem
#check @SeLe4n.Kernel.Concurrency.serializabilityTheorems
#check @SeLe4n.Kernel.Concurrency.serializabilityTheorems_count
#check @SeLe4n.Kernel.Concurrency.serializabilityTheorems_partition_sum
#check @SeLe4n.Kernel.Concurrency.serializabilityTheorems_identifiers_nodup
#check @SeLe4n.Kernel.Concurrency.serializabilityTheorems_descriptions_nodup
end SerializabilityInventory

/-! ## `CoreCountContract` -/
section CoreCountContract
-- SM4.A.1/A.2/A.3 — Per-core Vector helper surface.
#check @SeLe4n.PerCoreVector.get_eq_getElem
#check @SeLe4n.PerCoreVector.get_eq_toArray_getElem
#check @SeLe4n.PerCoreVector.get_set_eq
#check @SeLe4n.PerCoreVector.get_set_ne
#check @SeLe4n.PerCoreVector.toList_length
#check @SeLe4n.PerCoreVector.replicate_get
#check @SeLe4n.PerCoreVector.ext
#check @SeLe4n.PerCoreVector.nodup_of_finRange
-- SM4.A.4 — RPi5 coreCount pinning.
#check @SeLe4n.Platform.RPi5.numCores_eq_rpi5_coreCount
#check @SeLe4n.Platform.RPi5.bootCoreId_val_eq_rpi5
-- SM4.A.5 — Simulation bindings (single-core + 4-core SMP).
#check @SeLe4n.Platform.Sim.SimSingleCorePlatform
#check SeLe4n.Platform.Sim.simSingleCorePlatformBinding
#check SeLe4n.Platform.Sim.simPlatformBinding
#check SeLe4n.Platform.Sim.simRestrictivePlatformBinding
-- SM4.A.6/A.7/A.8 — CoreId / bootCoreId / allCores recap.
#check @SeLe4n.Kernel.Concurrency.CoreId
#check @SeLe4n.Kernel.Concurrency.bootCoreId
#check @SeLe4n.Kernel.Concurrency.allCores
#check @SeLe4n.Kernel.Concurrency.allCores_length
#check @SeLe4n.Kernel.Concurrency.allCores_nodup
end CoreCountContract

/-! ## `PerCoreSchedulerState` -/
section PerCoreSchedulerState
-- SM4.B.8 — the seven per-core accessors.
#check @SeLe4n.Model.SchedulerState.currentOnCore
#check @SeLe4n.Model.SchedulerState.runQueueOnCore
#check @SeLe4n.Model.SchedulerState.replenishQueueOnCore
#check @SeLe4n.Model.SchedulerState.activeDomainOnCore
#check @SeLe4n.Model.SchedulerState.domainTimeRemainingOnCore
#check @SeLe4n.Model.SchedulerState.domainScheduleIndexOnCore
#check @SeLe4n.Model.SchedulerState.lastTimeoutErrorsOnCore
-- SM4.B.phase-2 — the seven per-core setters (path-a write API).
#check @SeLe4n.Model.SchedulerState.setCurrentOnCore
#check @SeLe4n.Model.SchedulerState.setRunQueueOnCore
#check @SeLe4n.Model.SchedulerState.setReplenishQueueOnCore
#check @SeLe4n.Model.SchedulerState.setActiveDomainOnCore
#check @SeLe4n.Model.SchedulerState.setDomainTimeRemainingOnCore
#check @SeLe4n.Model.SchedulerState.setDomainScheduleIndexOnCore
#check @SeLe4n.Model.SchedulerState.setLastTimeoutErrorsOnCore
-- SM4.B.phase-2 — store/load algebra: 7 read-after-write _self lemmas +
-- representative cross-field and system-wide frame lemmas.
#check @SeLe4n.Model.SchedulerState.setCurrentOnCore_currentOnCore_self
#check @SeLe4n.Model.SchedulerState.setRunQueueOnCore_runQueueOnCore_self
#check @SeLe4n.Model.SchedulerState.setReplenishQueueOnCore_replenishQueueOnCore_self
#check @SeLe4n.Model.SchedulerState.setActiveDomainOnCore_activeDomainOnCore_self
#check @SeLe4n.Model.SchedulerState.setDomainTimeRemainingOnCore_domainTimeRemainingOnCore_self
#check @SeLe4n.Model.SchedulerState.setDomainScheduleIndexOnCore_domainScheduleIndexOnCore_self
#check @SeLe4n.Model.SchedulerState.setLastTimeoutErrorsOnCore_lastTimeoutErrorsOnCore_self
#check @SeLe4n.Model.SchedulerState.setRunQueueOnCore_currentOnCore
#check @SeLe4n.Model.SchedulerState.setRunQueueOnCore_domainSchedule
-- SM4.B.phase-2 — per-core independence: the seven same-field cross-core (_ne) frames.
#check @SeLe4n.Model.SchedulerState.setCurrentOnCore_currentOnCore_ne
#check @SeLe4n.Model.SchedulerState.setRunQueueOnCore_runQueueOnCore_ne
#check @SeLe4n.Model.SchedulerState.setReplenishQueueOnCore_replenishQueueOnCore_ne
#check @SeLe4n.Model.SchedulerState.setActiveDomainOnCore_activeDomainOnCore_ne
#check @SeLe4n.Model.SchedulerState.setDomainTimeRemainingOnCore_domainTimeRemainingOnCore_ne
#check @SeLe4n.Model.SchedulerState.setDomainScheduleIndexOnCore_domainScheduleIndexOnCore_ne
#check @SeLe4n.Model.SchedulerState.setLastTimeoutErrorsOnCore_lastTimeoutErrorsOnCore_ne
-- SM4.B.9 — default-state per-core initialisation.
#check @SeLe4n.Model.default_state_perCoreInitialized
-- SM4.B.10 — per-core extensionality.
#check @SeLe4n.Model.SchedulerState.ext_perCore
end PerCoreSchedulerState

/-! ## `PerCoreSchedulerInvariant` -/
section PerCoreSchedulerInvariant
open SeLe4n.Kernel

-- SM4.C §1 — 16 per-core predicate forms.
#check @queueCurrentConsistentOnCore
#check @runQueueUniqueOnCore
#check @currentThreadValidOnCore
#check @currentThreadInActiveDomainOnCore
#check @timeSlicePositiveOnCore
#check @currentTimeSlicePositiveOnCore
#check @edfCurrentHasEarliestDeadlineOnCore
#check @contextMatchesCurrentOnCore
#check @runnableThreadsAreTCBsOnCore
#check @schedulerPriorityMatchOnCore
#check @domainTimeRemainingPositiveOnCore
#check @currentBudgetPositiveOnCore
#check @budgetPositiveOnCore
#check @replenishmentPipelineOrderOnCore
#check @replenishQueueValidOnCore
#check @effectiveParamsMatchRunQueueOnCore
-- SM4.C §2 — 16 boot-core bridges.
#check @queueCurrentConsistentOnCore_bootCore_iff
#check @runQueueUniqueOnCore_bootCore_iff
#check @currentThreadValidOnCore_bootCore_iff
#check @currentThreadInActiveDomainOnCore_bootCore_iff
#check @timeSlicePositiveOnCore_bootCore_iff
#check @currentTimeSlicePositiveOnCore_bootCore_iff
#check @edfCurrentHasEarliestDeadlineOnCore_bootCore_iff
#check @contextMatchesCurrentOnCore_bootCore_iff
#check @runnableThreadsAreTCBsOnCore_bootCore_iff
#check @schedulerPriorityMatchOnCore_bootCore_iff
#check @domainTimeRemainingPositiveOnCore_bootCore_iff
#check @currentBudgetPositiveOnCore_bootCore_iff
#check @budgetPositiveOnCore_bootCore_iff
#check @replenishmentPipelineOrderOnCore_bootCore_iff
#check @replenishQueueValidOnCore_bootCore_iff
#check @effectiveParamsMatchRunQueueOnCore_bootCore_iff
-- SM4.C.29 — aggregate per-core + SMP forall + projections.
#check @schedulerInvariant_perCore
#check @schedulerInvariant_smp
#check @schedulerInvariant_perCore_aggregateForall
#check @schedulerInvariant_smp_at
#check @schedulerInvariant_perCore_to_queueCurrentConsistent
#check @schedulerInvariant_perCore_to_runQueueUnique
#check @schedulerInvariant_perCore_to_currentThreadValid
#check @schedulerInvariant_perCore_to_timeSlicePositive
#check @schedulerInvariant_perCore_to_currentTimeSlicePositive
#check @schedulerInvariant_perCore_to_edfCurrentHasEarliestDeadline
#check @schedulerInvariant_perCore_to_contextMatchesCurrent
#check @schedulerInvariant_perCore_to_runnableThreadsAreTCBs
#check @schedulerInvariant_perCore_to_schedulerPriorityMatch
#check @schedulerInvariant_perCore_to_domainTimeRemainingPositive
-- SM4.C §4 — bundle bridges to the live cross-subsystem surface.
#check @schedulerInvariantBundleFull_to_perCore_bootCore
#check @schedulerInvariant_perCore_bootCore_to_bundleFull
#check @schedulerInvariantBundleExtended_to_perCore_bootCore
-- SM4.C §5 — default-state.
#check @default_schedulerInvariant_perCore
#check @default_schedulerInvariant_smp
-- SM4.C.30 — frame + cross-core independence + SMP-preservation skeleton.
#check @schedulerInvariant_perCore_frame
#check @schedulerInvariant_perCore_frame_idle
#check @schedulerInvariant_perCore_independent_of_setCurrentOnCore
#check @schedulerInvariant_perCore_independent_of_setRunQueueOnCore
#check @schedulerInvariant_perCore_independent_of_setDomainTimeRemainingOnCore
#check @schedulerInvariant_perCore_independent_of_setReplenishQueueOnCore
#check @schedulerInvariant_perCore_independent_of_setActiveDomainOnCore
#check @schedulerInvariant_perCore_independent_of_setDomainScheduleIndexOnCore
#check @schedulerInvariant_perCore_independent_of_setLastTimeoutErrorsOnCore
#check @schedulerInvariant_perCore_pairwise
#check @schedulerInvariant_smp_of_bootCore_and_idle_frame
-- SM4.C plan §5.6 missing predicate.
-- SM4.C §5.5 per-conjunct frame lemmas (17 total).
#check @queueCurrentConsistentOnCore_frame
#check @runQueueUniqueOnCore_frame
#check @currentThreadValidOnCore_frame
#check @currentThreadInActiveDomainOnCore_frame
#check @timeSlicePositiveOnCore_frame
#check @currentTimeSlicePositiveOnCore_frame
#check @edfCurrentHasEarliestDeadlineOnCore_frame
#check @contextMatchesCurrentOnCore_frame
#check @runnableThreadsAreTCBsOnCore_frame
#check @schedulerPriorityMatchOnCore_frame
#check @domainTimeRemainingPositiveOnCore_frame
#check @currentBudgetPositiveOnCore_frame
#check @budgetPositiveOnCore_frame
#check @replenishmentPipelineOrderOnCore_frame
#check @replenishQueueValidOnCore_frame
#check @effectiveParamsMatchRunQueueOnCore_frame
-- SM4.C §3.5 extended per-core aggregate (mirrors schedulerInvariantBundleExtended).
#check @schedulerInvariant_perCore_extended
#check @schedulerInvariant_smp_extended
#check @schedulerInvariant_perCore_extended_aggregateForall
#check @schedulerInvariant_smp_extended_at
#check @schedulerInvariant_perCore_extended_to_base
#check @schedulerInvariant_perCore_extended_to_currentBudgetPositive
#check @schedulerInvariant_perCore_extended_to_budgetPositive
#check @schedulerInvariant_perCore_extended_to_replenishQueueValid
#check @schedulerInvariant_perCore_extended_to_effectiveParamsMatchRunQueue
-- SM4.C extended bundle bridges.
#check @schedulerInvariantBundleExtended_to_perCore_extended_bootCore
#check @schedulerInvariant_perCore_extended_bootCore_to_bundleExtended
-- SM4.C extended default-state.
#check @default_schedulerInvariant_perCore_extended
#check @default_schedulerInvariant_smp_extended
-- SM4.C §8 extended-aggregate frame + pairwise + SMP-preservation skeleton.
#check @schedulerInvariant_perCore_extended_frame
#check @schedulerInvariant_perCore_extended_frame_idle
#check @schedulerInvariant_perCore_extended_pairwise
#check @schedulerInvariant_smp_extended_of_bootCore_and_idle_frame
-- SM4.C §9 cross-subsystem per-core predicates (plan §5.6).
#check @schedContextRunQueueConsistent_perCore
#check @priorityInheritance_perCore
#check @activeDomainOnCore_isInDomainSchedule
#check @schedContextRunQueueConsistent_perCore_bootCore_iff
#check @priorityInheritance_perCore_iff
#check @default_schedContextRunQueueConsistent_perCore
#check @default_priorityInheritance_perCore
#check @default_activeDomainOnCore_isInDomainSchedule
#check @schedContextRunQueueConsistent_perCore_frame
#check @priorityInheritance_perCore_frame
#check @activeDomainOnCore_isInDomainSchedule_frame
-- SM4.C §10 cross-subsystem per-core aggregate + projections + bridge.
#check @schedulerInvariant_perCore_crossSubsystem
#check @schedulerInvariant_smp_crossSubsystem
#check @schedulerInvariant_perCore_crossSubsystem_aggregateForall
#check @schedulerInvariant_smp_crossSubsystem_at
#check @schedulerInvariant_perCore_crossSubsystem_to_extended
#check @schedulerInvariant_perCore_crossSubsystem_to_schedContextRunQueueConsistent
#check @schedulerInvariant_perCore_crossSubsystem_to_priorityInheritance
#check @schedulerInvariant_perCore_crossSubsystem_to_activeDomainOnCore_isInDomainSchedule
#check @crossSubsystemInvariant_to_perCore_crossSubsystem_bootCore
#check @default_schedulerInvariant_perCore_crossSubsystem
#check @default_schedulerInvariant_smp_crossSubsystem
-- SM4.C §11 "sufficient idle" + SMP-preservation composition.
#check @schedulerInvariant_perCore_holds_if_idle
#check @schedulerInvariant_perCore_idle_on_post_state
#check @schedulerInvariant_smp_of_bootCore_preservation
#check @schedulerInvariant_smp_extended_of_bootCore_preservation
end PerCoreSchedulerInvariant

/-! ## `PerCoreSchedulerPreservation` -/
section PerCoreSchedulerPreservation
open SeLe4n.Kernel

#check @schedule_preserves_schedulerInvariant_smp
#check @handleYield_preserves_schedulerInvariant_smp
#check @timerTick_preserves_schedulerInvariant_smp
#check @switchDomain_preserves_schedulerInvariant_smp
#check @scheduleDomain_preserves_schedulerInvariant_smp
-- audit-pass-9: chooseThread genuine per-core forms (single-core bundle
-- form lives in Scheduler/Operations/Preservation.lean and is already
-- surface-anchored).
#check @chooseThread_preserves_schedulerInvariantBase_perCore_bootCore
#check @chooseThread_preserves_schedulerInvariantBase_smp
#check @chooseThread_preserves_schedulerInvariant_smp
-- audit-pass-9: schedulerInvariantBase_perCore aggregate + projections + bridges
#check @schedulerInvariantBase_perCore
#check @schedulerInvariantBase_smp
#check @schedulerInvariantBase_perCore_aggregateForall
#check @schedulerInvariantBase_smp_at
#check @schedulerInvariantBase_perCore_to_queueCurrentConsistent
#check @schedulerInvariantBase_perCore_to_runQueueUnique
#check @schedulerInvariantBase_perCore_to_currentThreadValid
#check @schedulerInvariantBundle_to_perCoreBase_bootCore
#check @schedulerInvariantBase_perCore_bootCore_to_bundle
#check @schedulerInvariant_perCore_to_base
#check @schedulerInvariant_smp_to_base
#check @default_schedulerInvariantBase_perCore
#check @default_schedulerInvariantBase_smp
-- audit-pass-11: convenience wrapper taking runQueueOnCore = empty (stronger
-- structural hypothesis; derives toList-empty and wellFormed internally).
#check @schedulerInvariant_perCore_holds_if_idle_default
end PerCoreSchedulerPreservation

/-! ## `CrossSubsystemPerCorePreservation` -/
section CrossSubsystemPerCorePreservation
open SeLe4n.Kernel
open SeLe4n.Kernel.Architecture

-- SM4.D.1/.2 — IPC per-core predicate forms (12) + aggregates.
#check @runnableThreadIpcReady_perCore
#check @blockedOnSendNotRunnable_perCore
#check @blockedOnReceiveNotRunnable_perCore
#check @blockedOnCallNotRunnable_perCore
#check @blockedOnReplyNotRunnable_perCore
#check @blockedOnNotificationNotRunnable_perCore
#check @currentThreadIpcReady_perCore
#check @currentNotEndpointQueueHead_perCore
#check @currentNotOnNotificationWaitList_perCore
#check @ipcSchedulerContractPredicates_perCore
#check @currentThreadDequeueCoherent_perCore
-- SM4.D.1/.2 — IPC boot-core bridges.
#check @runnableThreadIpcReady_perCore_bootCore_iff
#check @blockedOnSendNotRunnable_perCore_bootCore_iff
#check @currentThreadIpcReady_perCore_bootCore_iff
#check @ipcSchedulerContractPredicates_perCore_bootCore_iff
#check @currentThreadDequeueCoherent_perCore_bootCore_iff
-- SM4.D.1/.2 — IPC frame lemmas.
#check @runnableThreadIpcReady_perCore_frame
#check @currentThreadIpcReady_perCore_frame
-- SM4.D.1/.2 — IPC defaults + SMP aggregates + extractors + projections.
#check @default_ipcSchedulerContractPredicates_perCore
#check @default_currentThreadDequeueCoherent_perCore
#check @ipcSchedulerContractPredicates_smp
#check @currentThreadDequeueCoherent_smp
#check @ipcSchedulerContractPredicates_smp_aggregateForall
#check @ipcSchedulerContractPredicates_smp_at
#check @ipcSchedulerContractPredicates_smp_to_singleCore
#check @currentThreadDequeueCoherent_smp_to_singleCore
#check @default_ipcSchedulerContractPredicates_smp
#check @default_currentThreadDequeueCoherent_smp
#check @ipcSchedulerContractPredicates_perCore_to_runnableThreadIpcReady
#check @ipcSchedulerContractPredicates_perCore_to_blockedOnNotificationNotRunnable
#check @currentThreadDequeueCoherent_perCore_to_currentThreadIpcReady
#check @currentThreadDequeueCoherent_perCore_to_currentNotOnNotificationWaitList
-- SM4.D.3/.4 — Capability per-core no-stale-scheduler-ref.
#check @cleanupNoStaleSchedRef_perCore
#check @cleanupHookDischarged_perCore
#check @cleanupNoStaleSchedRef_perCore_bootCore_iff
#check @cleanupHookDischarged_perCore_bootCore_iff
#check @cleanupNoStaleSchedRef_perCore_frame
#check @default_cleanupNoStaleSchedRef_perCore
#check @cleanupNoStaleSchedRef_smp
#check @cleanupNoStaleSchedRef_smp_aggregateForall
#check @cleanupNoStaleSchedRef_smp_at
#check @cleanupNoStaleSchedRef_smp_to_singleCore
#check @default_cleanupNoStaleSchedRef_smp
-- SM4.D.9 — Architecture per-core register-decode consistency.
#check @registerDecodeConsistent_perCore
#check @registerDecodeConsistent_perCore_bootCore_iff
#check @registerDecodeConsistent_perCore_frame
#check @default_registerDecodeConsistent_perCore
#check @registerDecodeConsistent_smp
#check @registerDecodeConsistent_smp_aggregateForall
#check @registerDecodeConsistent_smp_at
#check @registerDecodeConsistent_smp_to_singleCore
#check @default_registerDecodeConsistent_smp
-- SM4.D.12/.13/.14 — InformationFlow per-core projections.
#check @projectRunnableOnCore
#check @projectCurrentOnCore
#check @projectActiveDomainOnCore
#check @projectDomainTimeRemainingOnCore
#check @projectDomainScheduleIndexOnCore
#check @projectMachineRegsOnCore
#check @projectStateOnCore
#check @projectRunnableOnCore_bootCore
#check @projectCurrentOnCore_bootCore
#check @projectActiveDomainOnCore_bootCore
#check @projectDomainTimeRemainingOnCore_bootCore
#check @projectDomainScheduleIndexOnCore_bootCore
#check @projectMachineRegsOnCore_bootCore
#check @projectStateOnCore_bootCore
#check @projectRunnableOnCore_frame
#check @projectCurrentOnCore_frame
#check @projectActiveDomainOnCore_frame
#check @projectDomainTimeRemainingOnCore_frame
#check @projectDomainScheduleIndexOnCore_frame
#check @projectMachineRegsOnCore_frame
#check @projectStateOnCore_congr
-- SM4.D.19 — CrossSubsystem capstone aggregates.
#check @crossSubsystemInvariant_perCore
#check @crossSubsystemInvariant_perCore_bootCore_iff
#check @crossSubsystemInvariant_smp
#check @crossSubsystemInvariant_smp_aggregateForall
#check @crossSubsystemInvariant_smp_at
#check @crossSubsystemInvariant_smp_to_singleCore
#check @crossSubsystemInvariant_perCore_to_schedContextRunQueueConsistent
#check @default_crossSubsystemInvariant_perCore
#check @default_crossSubsystemInvariant_smp
#check @crossSubsystemSchedulerContract_perCore
#check @crossSubsystemSchedulerContract_perCore_bootCore_iff
#check @crossSubsystemSchedulerContract_smp
#check @crossSubsystemSchedulerContract_smp_aggregateForall
#check @crossSubsystemSchedulerContract_smp_at
#check @crossSubsystemSchedulerContract_perCore_to_ipcSchedulerContractPredicates
#check @crossSubsystemSchedulerContract_perCore_to_currentThreadDequeueCoherent
#check @crossSubsystemSchedulerContract_perCore_to_registerDecodeConsistent
#check @crossSubsystemSchedulerContract_perCore_to_schedContextRunQueueConsistent
#check @default_crossSubsystemSchedulerContract_perCore
#check @default_crossSubsystemSchedulerContract_smp
-- SM4.D audit-pass-1 additions:
-- per-core low-equivalence (SM4.D.13 NI substrate), full SMP cleanup-hook.
#check @lowEquivalentOnCore
#check @lowEquivalentOnCore_bootCore
#check @lowEquivalentOnCore_refl
#check @lowEquivalentOnCore_symm
#check @lowEquivalentOnCore_trans
#check @lowEquivalent_smp
#check @lowEquivalent_smp_aggregateForall
#check @lowEquivalent_smp_at
#check @lowEquivalent_smp_to_singleCore
#check @cleanupHookDischarged_smp
#check @cleanupHookDischarged_smp_to_singleCore
#check @cleanupHookDischarged_smp_to_noStaleSchedRef
-- SM4.D audit-pass-2: preservation layer + SMP retype-target consumer.
#check @ipcSchedulerContractPredicates_perCore_holds_if_idle
#check @currentThreadDequeueCoherent_perCore_holds_if_idle
#check @registerDecodeConsistent_perCore_holds_if_idle
#check @cleanupNoStaleSchedRef_perCore_holds_if_idle
#check @schedContextRunQueueConsistent_perCore_holds_if_idle
#check @ipcSchedulerContractPredicates_smp_of_singleCore_and_idle
#check @currentThreadDequeueCoherent_smp_of_singleCore_and_idle
#check @registerDecodeConsistent_smp_of_singleCore_and_idle
#check @schedContextRunQueueConsistent_smp_of_singleCore_and_idle
#check @cleanupNoStaleSchedRef_smp_of_singleCore_and_idle
#check @endpointSendDual_preserves_ipcSchedulerContractPredicates_smp
#check @endpointReceiveDual_preserves_ipcSchedulerContractPredicates_smp
#check @endpointCall_preserves_ipcSchedulerContractPredicates_smp
#check @endpointReply_preserves_ipcSchedulerContractPredicates_smp
#check @endpointReplyRecv_preserves_ipcSchedulerContractPredicates_smp
#check @notificationSignal_preserves_ipcSchedulerContractPredicates_smp
#check @notificationWait_preserves_ipcSchedulerContractPredicates_smp
#check @endpointQueueRemoveDual_preserves_ipcSchedulerContractPredicates_smp
#check @advanceTimerState_preserves_registerDecodeConsistent_smp
#check @writeRegisterState_preserves_registerDecodeConsistent_smp
#check @timerTick_preserves_schedContextRunQueueConsistent_smp
#check @RetypeTargetSmp
#check @mkRetypeTargetSmp
#check @RetypeTargetSmp.toRetypeTarget
end CrossSubsystemPerCorePreservation

/-! ## `RuntimeContractPerCore` -/
section RuntimeContractPerCore
open SeLe4n.Platform.RPi5
#check @registerContextStableCheckOnCore
#check @registerContextStablePredOnCore
#check @registerContextStableCheckOnCore_bootCore
#check @registerContextStablePredOnCore_bootCore_iff
#check @registerContextStableCheckOnCore_true_of_currentNone
#check @default_registerContextStableCheckOnCore
end RuntimeContractPerCore

/-! ## `PerCoreChooseThread` -/
section PerCoreChooseThread
open SeLe4n.Kernel

-- SM5.A.1 + SM5.A.5 — per-core selection + legacy-chooseThread migration bridge.
#check @chooseThreadOnCore
#check @chooseThread_eq_chooseThreadOnCore_bootCore

-- SM5.A.2 — the run-queue key and the one cross-domain order (LockKey, since
-- the lock-state separation) + the complete (object-store + run-queue) chooseThread lock-set.
#check @Concurrency.LockKey.runQueue
#check @Concurrency.LockKey
#check @Concurrency.LockKey.objStore
#check @Concurrency.LockKey.le
#check @Concurrency.LockKey.lt_iff
#check @Concurrency.LockKey.le_refl
#check @Concurrency.LockKey.le_trans
#check @Concurrency.LockKey.le_antisymm
#check @Concurrency.LockKey.le_total
#check @Concurrency.LockKey.lt_irrefl
#check @Concurrency.LockKey.lt_asymm
#check @Concurrency.LockKey.objStore_lt_runQueue
#check @Concurrency.LockKey.object_lt_runQueue
#check @chooseThreadOnCoreLockSet
#check @chooseThreadOnCoreLockSet_length
#check @chooseThreadOnCoreLockSet_read_only
#check @chooseThreadOnCoreLockSet_contains_objStore_read
#check @chooseThreadOnCoreLockSet_contains_runQueue_read
#check @chooseThreadOnCoreLockSet_object_before_runQueue
#check @chooseThreadOnCoreLockSet_keys_nodup

-- SM5.A.3 — per-core-independence frame + corollaries.
#check @chooseThreadOnCore_frame
#check @chooseThreadOnCore_perCore_independence
#check @chooseThreadOnCore_independent_of_setRunQueueOnCore
#check @chooseThreadOnCore_independent_of_setActiveDomainOnCore
#check @chooseThreadOnCore_independent_of_setCurrentOnCore
#check @chooseThreadOnCore_independent_of_write_off_lockSet

-- SM5.A.4 — idle-fallback completeness + schedulerInvariant_perCore corollary.
#check @chooseThreadOnCore_ok_of_runnableTCBs
#check @chooseThreadOnCore_none_no_eligible
#check @chooseThreadOnCore_some_of_eligible
#check @chooseThreadOnCore_ok_of_schedulerInvariant

-- SM5.A.6 — selection soundness + preservation form + invariant corollary.
#check @chooseThreadOnCore_some_mem_runQueueOnCore

-- SM5.A.7 — decidable selection predicates.
#check @chooseThreadOnCoreSelects
#check @chooseThreadOnCoreIdleFallback

-- SM5.A.3 — selection optimality (§3.1.1) + literal preserves-wellFormed anchor.
#check @chooseThreadOnCore_selects_highest

-- SM5.A.2 — run-queue-lock order within the arm + §4.4 level (the ladder
-- level of the runQueue kind since the lock-state separation).
#check @Concurrency.LockKey.runQueue_le_runQueue_iff
#check @Concurrency.LockKind.runQueue
#check @Concurrency.LockKind.level
#check @Concurrency.LockKind.level_strictMono

-- SM5.A §6 — budget-aware companion chooseThreadEffectiveOnCore.
#check @chooseThreadEffectiveOnCore
#check @chooseThreadEffective_eq_chooseThreadEffectiveOnCore_bootCore
#check @chooseThreadEffectiveOnCore_frame
#check @chooseThreadEffectiveOnCore_independent_of_setRunQueueOnCore
#check @chooseThreadEffectiveOnCore_ok_of_runnableTCBs
#check @chooseThreadEffectiveOnCore_some_mem_runQueueOnCore
#check @chooseThreadEffectiveOnCore_selected_has_budget
#check @chooseThreadEffectiveOnCore_none_no_eligible
#check @chooseThreadEffectiveOnCoreSelects
#check @chooseThreadEffectiveOnCoreIdleFallback

-- SM5.A §6 — budget selector complete footprint: object-store + run-queue.
#check @chooseThreadEffectiveOnCoreLockSet
#check @chooseThreadEffectiveOnCoreLockSet_eq
#check @chooseThreadEffectiveOnCoreLockSet_contains_objStore_read
#check @chooseThreadEffectiveOnCoreLockSet_contains_runQueue_read
#check @chooseThreadEffectiveOnCoreLockSet_read_only
end PerCoreChooseThread

/-! ## `PerCoreSwitchToThread` -/
section PerCoreSwitchToThread
open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Concurrency

-- SM5.B.4 foundation: the per-thread CPU-affinity field + reject-remote error.
#check @TCB.cpuAffinity
#check @SeLe4n.Model.KernelError.threadOnDifferentCore

-- SM5.B.1/.3/.4 production operations (Scheduler.Operations.Selection).
#check @affinityAdmitsCore
#check @affinityAdmitsCore_none
#check @affinityAdmitsCore_some
#check @preemptCurrentOnCore
#check @switchToThreadOnCore

-- SM5.B.2 cross-domain lock-set.
#check @switchToThreadOnCoreLockSet
#check @switchToThreadOnCoreLockSet_length
#check @switchToThreadOnCoreLockSet_write_only
#check @switchToThreadOnCoreLockSet_contains_objStore_write
#check @switchToThreadOnCoreLockSet_contains_runQueue_write
#check @switchToThreadOnCoreLockSet_object_before_runQueue
#check @switchToThreadOnCoreLockSet_keys_nodup

-- §2/§2b preempt frame + preservation + unreachability lemmas.
#check @preemptCurrentOnCore_currentOnCore
#check @preemptCurrentOnCore_runQueueOnCore_ne
#check @preemptCurrentOnCore_runQueueOnCore_self_active
#check @preemptCurrentOnCore_preserves_objects_invExt
#check @preemptCurrentOnCore_active_under_valid

-- SM5.B.1/.3/.4/.5/.6 switch-semantics theorems.
#check @switchToThreadOnCore_sets_current
#check @switchToThreadOnCore_preempts_previous
#check @switchToThreadOnCore_rejects_remote
#check @switchToThreadOnCore_ok_of_admits
#check @switchToThreadOnCore_runQueueOnCore_excludes_current
#check @switchToThreadOnCore_independent_of_other_core

-- §3b invariant preservation + object frame (structural foundations for SM5.I.8).
#check @switchToThreadOnCore_preserves_objects_invExt
#check @switchToThreadOnCore_establishes_queueCurrentConsistentOnCore
#check @switchToThreadOnCore_establishes_currentThreadValidOnCore
#check @preemptCurrentOnCore_getTcb?_incoming
#check @switchToThreadOnCore_objectsAgreeOffRunLinks_preempt

-- §3c acquisition-order completeness (SM5.B.2).
#check @switchToThreadOnCoreLockSet_pairwise_le

-- SM5.B.8 complete classification + decidability.
#check @switchToThreadOnCore_ok_iff
#check @switchToThreadOnCoreSucceeds
#check @switchToThreadOnCoreRejectsRemote

-- SM5.B.7 FFI seam: extern decls + typed wrappers + markers.
#check @SeLe4n.Platform.FFI.ffiSwitchToThread
#check @SeLe4n.Platform.FFI.ffiPerCoreCurrentThread
#check @switchToThreadHw
#check @perCoreCurrentThreadHw
#check @switchToThreadHw_returns_baseio_uint64_marker
#check @perCoreCurrentThreadHw_returns_baseio_uint64_marker
-- WS-SM SM5.B (PR #805 review P2-2): fail-closed ThreadId encodability guard.
#check @switchToThreadHwTidBound
#check @switchToThreadHwRejected
#check @switchToThreadHw_rejects_unencodable
-- The HAL context-switch seam has production callers: the three
-- state-committing per-core entries and the two fault entries record their
-- committed currentOnCore through these verbs.  (Workstream cite in the
-- shell comment above -- this text is a heredoc body, which the
-- identifier-naming gate reads as script content rather than as prose.
-- It carries no backticks either: the body sits inside a single-quoted
-- bash -lc argument, where shellcheck reads a backtick pair as a command
-- substitution the author meant to expand and reports SC2016.)
#check @noCurrentThreadHw
#check @clearCurrentThreadHw
#check @recordCurrentThreadHw
#check @recordCurrentThreadHw_some
#check @recordCurrentThreadHw_none
#check @noCurrentThreadHw_not_writable_as_thread
#check @coreIdOfUInt64?
#check @coreIdOfUInt64?_eq_some
#check @coreIdOfUInt64?_eq_none
#check @recordCommittedCurrentThreadHw
end PerCoreSwitchToThread

/-! ## `EntryRecordingVerb` -/
section EntryRecordingVerb
open SeLe4n.Kernel
#check @perCoreRescheduleEntry_def
#check @perCoreTimerTickEntry_def
#check @secondaryKernelMain_def
#check @syscallDispatchCrossCoreEntry_def
#check @faultEntry_def
end EntryRecordingVerb

/-! ## `DeviceTreePlatformBridge` -/
section DeviceTreePlatformBridge
open SeLe4n.Platform.Boot
open SeLe4n.Platform.FFI
#check @memoryRegionCovered
#check @memoryRegionCovered_of_mem
#check @deviceTreeCoversMachineConfig
#check @deviceTreeCoversMachineConfig_self
#check @deviceTreeCoversMmioRegions
#check @deviceTreeCoversMmioRegions_no_peripherals
#check @PlatformConfig.fromDeviceTree
#check @PlatformConfig.fromDeviceTree_machineConfig
#check @PlatformConfig.fromDeviceTree_deployment
#check @DeviceTreeBootRefusal
#check @rpi5PlatformConfigFromDtb
#check @rpi5PlatformConfigFromDtb_refuses_foreign_board
#check @rpi5PlatformConfigFromDtb_refuses_missing_mmio
#check @rpi5PlatformConfigFromDtb_ok_machineConfig
#check @rpi5PlatformConfigFromDtb_ok_eq_fromDeviceTree
#check @bootAndInitialiseRPi5FromDtbOrHalt
#check @bootAndInitialiseRPi5FromDtbOrHalt_unparseable
#check @bootAndInitialiseRPi5FromDtbOrHalt_accepted
-- PR #892 review round 2: "covered" is the UNION of same-kind entries, sound.
#check @coverStep
#check @coverStep_attained
#check @coverFrom
#check @coverFrom_sound
#check @memoryRegionCoveredByUnion
#check @memoryRegionCoveredByUnion_sound
#check @memoryRegionCovered_sound
#check @memoryRegionCovered_split_low_aperture
#check @memoryRegionCovered_gap_refused
#check @machineConfigCovers
#check @machineConfigCovers_self
#check @machineConfigCovers_sound
#check @deviceTreeCoversMachineConfig_eq
-- PR #892 review round 2: the binding installs the RAM variant of the board it boots on.
#check @SeLe4n.Platform.RPi5.rpi5Variants
#check @SeLe4n.Platform.RPi5.rpi5SmallestVariant
#check @SeLe4n.Platform.RPi5.rpi5Variants_ascending
#check @SeLe4n.Platform.RPi5.rpi5Variants_wellFormed
#check @SeLe4n.Platform.RPi5.rpi5MachineConfigForVariant
#check @SeLe4n.Platform.RPi5.rpi5MachineConfigForVariant_default
#check @SeLe4n.Platform.RPi5.rpi5MachineConfigForVariant_declaredCoreCount
#check @SeLe4n.Platform.RPi5.rpi5VariantsCoveredBy
#check @SeLe4n.Platform.RPi5.rpi5VariantFor
#check @SeLe4n.Platform.RPi5.rpi5BoundMachineConfig
#check @SeLe4n.Platform.RPi5.rpi5VariantFor_admissible
#check @SeLe4n.Platform.RPi5.rpi5RamVariantFor_mem
#check @SeLe4n.Platform.RPi5.rpi5BoundMachineConfig_mem_family
#check @SeLe4n.Platform.RPi5.rpi5RamVariantFor_of_uncovered
#check @SeLe4n.Platform.RPi5.rpi5BoundMachineConfig_covered_iff
#check @SeLe4n.Platform.RPi5.rpi5VariantFor_maximal
#check @SeLe4n.Platform.RPi5.rpi5VariantFor_rpi5MachineConfig
#check @SeLe4n.Platform.RPi5.rpi5BoundMachineConfig_rpi5MachineConfig
#check @SeLe4n.Platform.RPi5.rpi5VariantFor_defaultMachineConfig
#check @SeLe4n.Platform.RPi5.rpi5VariantFor_one_gib
#check @SeLe4n.Platform.RPi5.rpi5VariantFor_two_gib
#check @SeLe4n.Platform.RPi5.rpi5VariantFor_eight_gib_two_banks
#check @SeLe4n.Platform.RPi5.rpi5VariantFor_foreign_base
-- The first gigabyte RAM top is read off the firmware account.
#check @SeLe4n.Platform.RPi5.rpi5LowRamTopFor
#check @SeLe4n.Platform.RPi5.rpi5LowRamTopFor_admissible
#check @SeLe4n.Platform.RPi5.rpi5LowRamTopFor_le_prefix
#check @SeLe4n.Platform.RPi5.rpi5LowRamTop_covered
#check @SeLe4n.Platform.RPi5.rpi5VariantFor_rpi5_firmware_account
#check @SeLe4n.Platform.RPi5.rpi5VariantFor_cm5_firmware_account
#check @SeLe4n.Platform.RPi5.rpi5VariantFor_kernel_extent_not_ram
#check @SeLe4n.Platform.RPi5.rpi5MachineConfigForVariant_wellFormed
#check @ramReachFrom_sound
#check @memoryRegionCovered_of_le_coverReach
-- v0.36.36: declared RAM begins at the image origin (the ATF hole below it).
#check @SeLe4n.Platform.RPi5.rpi5RamOrigin
#check @SeLe4n.Platform.RPi5.rpi5VariantFor_rpi5_parsed_account
#check @SeLe4n.Platform.RPi5.rpi5VariantFor_origin_not_ram
#check @SeLe4n.MachineConfig.wellFormed_of_within
#check @SeLe4n.Platform.Boot.PlatformConfig.wellFormed_of_withoutExtents
#check @SeLe4n.Platform.RPi5.rpi5_bindMachineConfig
#check @SeLe4n.Platform.PlatformBinding.bindMachineConfig
#check @SeLe4n.Platform.PlatformBinding.bindMachineConfig_declaredCoreCount
#check @SeLe4n.Platform.PlatformBinding.boundConfig
#check @SeLe4n.Platform.PlatformBinding.boundConfig_declaredCoreCount
#check @bindPlatformConfig_declaredCoreCount
#check @bootAndInitialisePlatform_checked_declaredCoreCount
#check @bootAndInitialiseRPi5_bound_config_mem_family
#check @bootAndInitialiseRPi5_bound_config_canonical
#check @bootAndInitialiseRPi5_bound_config_declaredCoreCount
#check @rpi5PlatformConfigFromDtb_refuses_uncovered_family
#check @rpi5PlatformConfigFromDtb_ok_binds_detected_variant
end DeviceTreePlatformBridge

/-! ## `PerCoreWake` -/
section PerCoreWake
open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Concurrency

-- SM5.C.1/.2/.5/.8/.9 production transitions (Scheduler.Operations.Selection).
#check @enqueueRunnableOnCore
#check @determineTargetCore
#check @wakeThread
#check @handleRescheduleSgiOnCore
#check @setThreadCpuAffinity

-- SM5.C.3 cross-domain lock-sets.
#check @wakeThreadLockSet
#check @wakeThreadLockSet_length
#check @wakeThreadLockSet_write_only
#check @wakeThreadLockSet_contains_objStore_write
#check @wakeThreadLockSet_contains_runQueue_write
#check @wakeThreadLockSet_object_before_runQueue
#check @wakeThreadLockSet_keys_nodup
#check @wakeThreadLockSet_pairwise_le
#check @handleRescheduleSgiOnCoreLockSet
#check @handleRescheduleSgiOnCoreLockSet_eq

-- SM5.C.9 determine-target routing.
#check @determineTargetCore_bound_eq_affinity
#check @determineTargetCore_unbound_eq_bootCore
#check @determineTargetCore_no_tcb_eq_bootCore
#check @determineTargetCore_in_range
#check @determineTargetCore_admits_thread

-- SM5.C.1 enqueueRunnableOnCore lemmas.
#check @enqueueRunnableOnCore_preserves_objects_invExt
#check @enqueueRunnableOnCore_mem_runQueueOnCore
#check @enqueueRunnableOnCore_makes_ready
#check @enqueueRunnableOnCore_preserves_woken_thread_fields
#check @enqueueRunnableOnCore_runQueueOnCore_ne
#check @enqueueRunnableOnCore_currentOnCore
#check @enqueueRunnableOnCore_getTcb?_ne
#check @enqueueRunnableOnCore_no_tcb_noop
#check @enqueueRunnableOnCore_eq_self_of_runnable
#check @runnableOnSomeCore

-- SM5.C.2/.4/.10 wake-semantics theorems.
#check @wakeThread_state_eq_enqueue
#check @wakeThread_emits_sgi_if_remote
#check @wakeThread_no_sgi_if_local
#check @wakeThread_sgi_is_reschedule
#check @wakeThread_target_runQueue_contains
#check @wakeThread_target_admits_thread
#check @wakeThread_preserves_objects_invExt
#check @wakeThread_independent_of_other_core

-- SM5.C.6 losslessness.
#check @SchedStep
#check @SchedReachable
#check @SchedReachable.of_enqueue
#check @SchedReachable.trans
#check @wakeThread_lossless

-- SM5.C.5 SGI-handler theorems.
#check @handleRescheduleSgiOnCore_idle_when_none
#check @handleRescheduleSgiOnCore_eq_switch_of_choose_some
#check @handleRescheduleSgiOnCore_switches_current
#check @handleRescheduleSgiOnCore_preserves_objects_invExt
#check @handleRescheduleSgiOnCore_independent_of_other_core
#check @handleRescheduleSgiOnCore_keeps_current_when_outranked
#check @candidateOutranksCurrentOnCore
-- The preemption gate is the selector own strict-preference order over the
-- resolved effective parameters: higher resolved effective priority, or an
-- earlier resolved deadline at equal effective priority -- so a bound
-- thread SchedContext deadline orders the gate exactly as it orders
-- selection.
#check @candidateOutranksCurrentOnCore_eq_isBetterCandidate
#check @candidateOutranksCurrentOnCore_of_edf_earlier
-- The per-conjunct receiver-decision preservation ladder the round-7 tick
-- arms compose.
#check @handleRescheduleSgiOnCore_preserves_currentThreadValidOnCore
#check @handleRescheduleSgiOnCore_preserves_queueCurrentConsistentOnCore
#check @handleRescheduleSgiOnCore_preserves_contextMatchesCurrentOnCore
#check @handleRescheduleSgiOnCore_preserves_runnableThreadsAreTCBsOnCore
#check @handleRescheduleSgiOnCore_preserves_runQueueOnCore_nodup
#check @handleRescheduleSgiOnCore_preserves_currentThreadInActiveDomainOnCore
#check @handleRescheduleSgiOnCore_replenishQueueOnCore
#check @handleRescheduleSgiOnCore_machine_timer

-- SM5.C.11 SGI delivery latency bound.
#check @wakeSgiCount
#check @wakeThread_emits_at_most_one_sgi
#check @rescheduleSgi_intid_eq_zero
#check @rescheduleSgi_lowest_intid
#check @sgiDeliveryLatencyBound
#check @sgiDeliveryLatencyBound_eq_zero

-- SM5.C.8 affinity-control op.
#check @setThreadCpuAffinity_ok_of_tcb
#check @setThreadCpuAffinity_error_of_no_tcb
#check @setThreadCpuAffinity_sets_affinity
#check @setThreadCpuAffinity_preserves_objects_invExt
#check @setThreadCpuAffinity_preserves_scheduler
#check @setThreadCpuAffinity_getTcb?_ne
#check @setThreadCpuAffinity_affects_determineTargetCore

-- SM5.C decidability witnesses.
#check @handleRescheduleSgiOnCoreSucceeds
#check @setThreadCpuAffinitySucceeds

-- SM5.C.4 SGI-emission typed wrappers (Concurrency.Runtime).
#check @coreIdTargetMask
#check @sgiIntidU8
#check @sendSgiToCore
#check @sendRescheduleSgi
#check @emitWakeSgi
#check @sendSgiToCore_eq_ffi
#check @sendRescheduleSgi_eq
#check @emitWakeSgi_none
#check @emitWakeSgi_some
#check @sgiIntidU8_reschedule
#check @coreIdTargetMask_bootCore

-- WS-SM SM5.F.4: cross-core PIP wake dispatch + coalescing (Concurrency.Runtime).
#check @dedupCrossCoreSgis
#check @fireCrossCoreSgis
#check @dedupCrossCoreSgis_subset
#check @dedupCrossCoreSgis_nodup_cores

-- WS-SM SM5.C audit-pass-1: ghost-wake SGI guard (SM5.C.4).
#check @wakeThread_no_sgi_if_no_tcb

-- WS-SM SM5.C audit-pass-1 §10: invariant preservation (SM5.B-parity coverage).
#check @enqueueRunnableOnCore_getTcb?_isSome
#check @enqueueRunnableOnCore_preserves_currentThreadValidOnCore
#check @enqueueRunnableOnCore_preserves_queueCurrentConsistentOnCore_ne
#check @enqueueRunnableOnCore_preserves_queueCurrentConsistentOnCore_self
#check @enqueueRunnableOnCore_preserves_runnableThreadIpcReady
#check @enqueueRunnableOnCore_preserves_blockedOnSendNotRunnable
#check @enqueueRunnableOnCore_preserves_blockedOnReceiveNotRunnable
#check @enqueueRunnableOnCore_preserves_blockedOnCallNotRunnable
#check @enqueueRunnableOnCore_preserves_blockedOnReplyNotRunnable
#check @enqueueRunnableOnCore_preserves_blockedOnNotificationNotRunnable
#check @enqueueRunnableOnCore_preserves_ipcSchedulerContract
#check @wakeThread_preserves_currentThreadValidOnCore
#check @wakeThread_preserves_ipcSchedulerContract
#check @wakeThread_preserves_queueCurrentConsistentOnCore

-- WS-SM SM5.C audit-pass-1 §6b: multi-step wake→dispatch liveness.
#check @wakeThread_then_handle_dispatches_current
#check @wakeThread_roundtrip_reachable_current

-- WS-SM SM5.C audit-pass-1 SM5.C.11: honest latency-bound scoping.
#check @sgiDeliveryLatencyBound_counts_higher_priority_kernel_sgis

-- WS-SM SM5.C audit-pass-1 §11: memory-model happens-before (BKL ordering).
#check @SeLe4n.Kernel.Concurrency.wakeReleaseEvent
#check @SeLe4n.Kernel.Concurrency.wakeAcquireEvent
#check @SeLe4n.Kernel.Concurrency.wakeOrderingTrace
#check @SeLe4n.Kernel.Concurrency.wakeOrderingTrace_wellFormed
#check @SeLe4n.Kernel.Concurrency.wakeOrdering_synchronizesWith
#check @SeLe4n.Kernel.Concurrency.wakeOrdering_happensBefore

-- WS-SM SM5.C audit-pass-1 (gap m): the SM5.C theorem inventory.
#check @crossCoreWakeTheorems
#check @crossCoreWakeTheorems_count
#check @crossCoreWakeTheorems_lockSet_count
#check @crossCoreWakeTheorems_target_count
#check @crossCoreWakeTheorems_enqueue_count
#check @crossCoreWakeTheorems_wake_count
#check @crossCoreWakeTheorems_handler_count
#check @crossCoreWakeTheorems_preservation_count
#check @crossCoreWakeTheorems_latencyAffinityEmit_count
#check @crossCoreWakeTheorems_partition_sum
#check @crossCoreWakeTheorems_identifiers_nodup
#check @crossCoreWakeTheorems_descriptions_nodup
end PerCoreWake

/-! ## `PerCoreTimerTick` -/
section PerCoreTimerTick
open SeLe4n.Kernel
-- SM5.D.2/.4/.5/.6/.9 production transitions.
#check @timerTickOnCore
#check @timerTickBudgetOnCore
#check @processReplenishmentsDueOnCore
#check @processOneReplenishmentOnCore
#check @replenishWakeTarget
#check @decrementDomainTimeOnCore
#check @scheduleEffectiveOnCore
#check @saveOutgoingContextOnCore
#check @switchDomainOnCore
#check @scheduleDomainOnCore
#check @tcbBlockingInfo
-- SM5.D.3 lock-set + replenish-queue lock domain.
#check @Concurrency.LockKey.replenishQueue
#check @Concurrency.LockKey.replenishQueue_le_replenishQueue_iff
#check @Concurrency.LockKind.replenishQueue
#check @Concurrency.LockKey.objStore_lt_replenishQueue
#check @Concurrency.LockKey.object_lt_replenishQueue
#check @Concurrency.LockKey.runQueue_lt_replenishQueue
#check @timerTickOnCoreLockSet
#check @timerTickOnCoreLockSet_length
#check @timerTickOnCoreLockSet_write_only
#check @timerTickOnCoreLockSet_contains_objStore_write
#check @timerTickOnCoreLockSet_contains_runQueue_write
#check @timerTickOnCoreLockSet_contains_replenishQueue_write
#check @timerTickOnCoreLockSet_keys_nodup
#check @timerTickOnCoreLockSet_pairwise_le
#check @timerTickOnCoreLockSet_size_le_maxLockSetSize
-- SM5.D.6 domain accounting (audit-pass-2: pure non-boundary decrement).
#check @decrementDomainTimeOnCore_decrements
#check @decrementDomainTimeOnCore_activeDomainOnCore
#check @decrementDomainTimeOnCore_domainTimeRemainingOnCore_ne
#check @decrementDomainTimeOnCore_preserves_domainTimeRemainingPositiveOnCore
#check @decrementDomainTimeOnCore_objects_eq
-- SM5.D.4 CBS replenishment + cross-core wake.
#check @cbsReplenish_can_wake_remote_core
#check @runningOnSomeCore
-- The wakes report through the reschedule flags, the flag of the target
-- core whether local or remote, and the step reads its SGIs off them.
#check @processOneReplenishmentOnCore_of_no_target
#check @processOneReplenishmentOnCore_wake_eq
#check @processOneReplenishmentOnCore_reschedulePendingOnCore_mono
#check @processReplenishmentsDueOnCore_reschedulePendingOnCore_mono
#check @processReplenishmentsDueOnCore_flags_wake_target
#check @processOneReplenishmentOnCore_preserves_objects_invExt
#check @processReplenishmentsDueOnCore_preserves_objects_invExt
#check @processReplenishmentsDueOnCore_machine_eq
-- SM5.D.5 budget tick + IPC-timeout objects preservation chain.
#check @timerTickBudgetOnCore_unbound_not_preempted
#check @timerTickBudgetOnCore_unbound_preempts
#check @timerTickBudgetOnCore_preserves_objects_invExt
#check @revertPriorityInheritance_preserves_objects_invExt
#check @timeoutThread_preserves_objects_invExt
#check @timeoutBlockedThreads_preserves_objects_invExt
#check @scheduleEffectiveOnCore_preserves_objects_invExt
-- SM5.D.2 headlines + preservation.
#check @timerTickOnCore_eq_prepared
#check @timerTickOnCorePrepared
#check @timerTickOnCore_cases
#check @timerTickOnCore_of
#check @rescheduleIfPendingOnCore
#check @timerTickOnCore_idle
#check @timerTickOnCore_idle_local_wake_reschedules
#check @timerTickOnCore_cannot_dispatch_vacated_core
#check @timerTickOnCore_advances_per_core
#check @timerTickOnCore_clears_lastTimeoutErrors
#check @timerTickOnCore_preempts_local
#check @timerTickOnCore_preserves_objects_invExt
-- SM5.D.6 audit-pass-2 capstone: the budget-only tick preserves currentThreadInActiveDomain.
#check @timerTickOnCore_preserves_currentThreadInActiveDomainOnCore
#check @scheduleEffectiveOnCore_establishes_currentThreadInActiveDomainOnCore
#check @scheduleEffectiveOnCore_getTcb?_domain
#check @timerTickBudgetOnCore_notPreempted_getTcb?_domain
-- SM5.D.8 decidability.
#check @timerTickBudgetOnCorePreempts
-- SM5.I per-core run-loop step + the live timer-entry driver.
#check @perCoreTimerTickStep
#check @perCoreTimerTickStep_invalid_core
#check @perCoreTimerTickStep_valid_core
#check @perCoreTimerTickStep_raised_get
#check @perCoreTimerTickStep_preserves_objects_invExt
#check @perCoreTimerTickStep_currentThreadValidOnCore
#check @tickClockedState
#check @tickClockedState_objects
#check @tickClockedState_scheduler
#check @tickClockedState_bootCore_timer
#check @tickClockedState_nonBoot
-- Commit-coupled shadow clock: the flagged step + its definitional delta pin
-- and fail-closed falsity reductions (the entry advances the HAL shadow iff
-- the committed step advanced the model clock).
#check @perCoreTimerTickStepWithClockAdvance
#check @perCoreTimerTickStepWithClockAdvance_state
#check @perCoreTimerTickStepWithClockAdvance_raised
#check @perCoreTimerTickStepWithClockAdvance_flag_def
#check @perCoreTimerTickStepWithClockAdvance_flag_iff
#check @perCoreTimerTickStepWithClockAdvance_flag_invalid_core
#check @scheduleDomainOnCore_preserves_currentThreadValidOnCore
#check @perCoreTimerTickEntry
#check @perCoreTimerTickEntry_def
-- SM5.D.6 full per-core domain re-dispatch (§4b).
#check @switchDomainOnCore_singleDomain_noop
#check @switchDomainOnCore_preserves_objects_invExt
#check @switchDomainOnCore_sets_currentOnCore_none
#check @switchDomainOnCore_rotates
#check @scheduleDomainOnCore_decrements
#check @scheduleDomainOnCore_preserves_objects_invExt
-- Single-domain mode is inert: with no domain schedule there is no boundary,
-- so the domain layer provably cannot perturb the budget-tick time slice.
#check @scheduleDomainOnCore_singleDomain_inert
-- Clock-advance honesty: the boot advance makes nothing strictly overdue on
-- any core, and each core re-establishes strict pipeline order on its own
-- queue at its own next committed step.
#check @tickClockedState_bootCore_replenish_ge
#check @switchDomainOnCore_replenishQueueOnCore
#check @switchDomainOnCore_machine
#check @scheduleDomainOnCore_preserves_replenishmentPipelineOrderOnCore
#check @timerTickOnCore_establishes_replenishmentPipelineOrderOnCore_self
#check @perCoreTimerTickStep_establishes_replenishmentPipelineOrderOnCore_self
-- SM5.D.5/.6 per-core invariant preservation (§7 B1/B2/B3).
#check @decrementDomainTimeOnCore_preserves_currentThreadValidOnCore
#check @decrementDomainTimeOnCore_preserves_queueCurrentConsistentOnCore
#check @decrementDomainTimeOnCore_preserves_runnableThreadsAreTCBsOnCore
#check @saveOutgoingContextOnCore_scheduler_eq
#check @saveOutgoingContextOnCore_getTcb?_isSome
#check @scheduleEffectiveOnCore_establishes_currentThreadValidOnCore
#check @scheduleEffectiveOnCore_establishes_queueCurrentConsistentOnCore
#check @scheduleEffectiveOnCore_preserves_runnableThreadsAreTCBsOnCore
#check @timerTickBudgetOnCore_notPreempted_scheduler_eq
#check @timerTickBudgetOnCore_notPreempted_getTcb?_tid
#check @timerTickOnCore_preserves_currentThreadValidOnCore
#check @timerTickOnCore_preserves_queueCurrentConsistentOnCore
end PerCoreTimerTick

/-! ## `SchedLockDomain` -/
section SchedLockDomain
open SeLe4n.Kernel
#check @Concurrency.LockSet
#check @Concurrency.LockState.acquireAll
#check @Concurrency.LockState.unwindAll
#check @Concurrency.LockState.held
#check @Concurrency.LockSet.ofList?
#check @Concurrency.LockSet.ofList?_none_of_dup
#check @Concurrency.LockState.bracket
#check @declaredLockSetForTimerTick
#check @declaredLockSetForReschedule
#check @declaredLockSetForTimerTick_invalid_core
#check @declaredLockSetForTimerTick_state_independent
#check @timerTickBracket
#check @rescheduleBracket
#check @timerTickBracket_run
#check @rescheduleBracket_run
#check @timerTickBracket_runGhost_locks
#check @footprintCoversWrites
#check @perCoreRescheduleStep_coversWrites
#check @perCoreTimerTickStep_coversWrites
#check @allCoreRunQueueLockSegment
#check @timerTickOnCoreCompleteLockSet_serialises_pairwise
end SchedLockDomain

/-! ## `PerCoreIdle` -/
section PerCoreIdle
open SeLe4n.Kernel
-- SM5.E.1/.2/.5 idle definitions + field lemmas (in Scheduler/IdleThread.lean).
#check @idleThreadId
#check @createIdleThread
#check @idleThread_priority_zero
#check @createIdleThread_domain_zero
#check @createIdleThread_cpuAffinity
#check @createIdleThread_tid
-- SM5.E.3 store op + frames / preservation.
#check @storeIdleThreadOnCore
#check @storeIdleThreadOnCore_scheduler
#check @storeIdleThreadOnCore_runQueueOnCore
#check @storeIdleThreadOnCore_activeDomainOnCore
#check @storeIdleThreadOnCore_currentOnCore
#check @storeIdleThreadOnCore_objects_self
#check @storeIdleThreadOnCore_objects_ne
#check @storeIdleThreadOnCore_getTcb?_self
#check @storeIdleThreadOnCore_getTcb?_ne
#check @storeIdleThreadOnCore_runQueueRefined
#check @storeIdleThreadOnCore_preserves_objects_invExt
#check @storeIdleThreadOnCore_preserves_runnableThreadsAreTCBsOnCore
-- SM5.E.6 no stall: a scheduling point always leaves a current thread.
#check @idleDispatchableOnCore_saveOutgoingContextOnCore
#check @scheduleEffectiveOnCore_current_isSome
#check @scheduleEffectiveOnCore_idle_only_when_none
#check @storeIdleThreadOnCore_idleDispatchableOnCore
-- The production boot state discharges the keystone on every core with no
-- hypothesis beyond the boot.
#check @bootFromPlatformCheckedWithIdleThreads_idleDispatchableOnCore
#check @bootFromPlatformCheckedWithIdleThreads_scheduleEffectiveOnCore_current_isSome
example (config : SeLe4n.Platform.Boot.PlatformConfig) (ist : SeLe4n.Model.IntermediateState)
    (h : SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreads config = .ok ist)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    idleDispatchableOnCore ist.state c = true :=
  bootFromPlatformCheckedWithIdleThreads_idleDispatchableOnCore config ist h c
-- SM5.E.4 core locality.
#check @runQueueAffinityConsistentOnCore
#check @idleTcbResidentOnCore
#check @idleThread_core_locality
#check @idleThread_core_locality_of_store
#check @idleThread_core_locality_forall
#check @storeIdleThreadOnCore_preserves_runQueueAffinityConsistentOnCore_self
#check @storeIdleThreadOnCore_selection_inputs_framed
-- SM5.E.3 per-core invariant preservation (SM5.I consumption surface).
#check @storeIdleThreadOnCore_preserves_currentThreadValidOnCore
#check @storeIdleThreadOnCore_preserves_queueCurrentConsistentOnCore
#check @storeIdleThreadOnCore_preserves_currentThreadInActiveDomainOnCore
#check @storeIdleThreadOnCore_idleTcbResidentOnCore
-- SM5.E.3 lock-set footprint.
#check @storeIdleThreadOnCoreLockSet
#check @storeIdleThreadOnCoreLockSet_write_only
#check @storeIdleThreadOnCoreLockSet_contains_objStore_write
#check @storeIdleThreadOnCoreLockSet_pairwise_le
-- SM5.E idle-aware dispatcher (SM5.I seed): production defs + establishment.
-- Post-fold: idle dispatch lives in scheduleEffectiveOnCore none branch
-- (idleFallbackOnCore); scheduleOrIdleOnCore is the SM5.E name for it.
#check @idleDispatchableOnCore
#check @dispatchIdleOnCore
#check @idleFallbackOnCore
#check @scheduleOrIdleOnCore
#check @scheduleOrIdleOnCore_runs_idle
#check @scheduleOrIdleOnCore_preserves_objects_invExt
#check @scheduleOrIdleOnCore_establishes_currentThreadValidOnCore
#check @scheduleOrIdleOnCore_establishes_queueCurrentConsistentOnCore
#check @scheduleOrIdleOnCore_establishes_currentThreadInActiveDomainOnCore
#check @scheduleOrIdleOnCore_preserves_runnableThreadsAreTCBsOnCore
#check @dispatchIdleOnCore_currentOnCore
#check @dispatchIdleOnCore_objectsAgreeOffRunLinks
#check @dispatchIdleOnCore_runQueueOnCore
#check @scheduleEffectiveOnCore_currentNone_imp_chooseEffectiveNone
#check @scheduleOrIdleOnCore_idle_starves_no_eligible_thread
#check @scheduleDomainOnCore_runs_idle
-- SM5.E inventory witnesses.
#check @perCoreIdleTheorems_count
#check @perCoreIdleTheorems_partition_sum
#check @perCoreIdleTheorems_identifiers_nodup
end PerCoreIdle

/-! ## `PriorityInheritancePerCore` -/
section PriorityInheritancePerCore
open SeLe4n.Kernel.PriorityInheritance
open SeLe4n.Kernel.Lifecycle.Suspend (restoreToReadyOnCore restoreToReadyWithWake)
-- SM5.F.1 computeMaxWaiterPriorityOnCore + decomposition + frame.
#check @computeMaxWaiterPriorityOnCore
#check @optPriorityVal
#check @computeMaxWaiterPriorityOnCore_no_waiters
#check @computeMaxWaiterPriorityOnCore_le_global
#check @computeMaxWaiterPriorityOnCore_frame
-- SM5.F.2 updatePipBoostOnCore + bridge / frame / preservation.
#check @updatePipBoostOnCore
#check @updatePipBoost_eq_updatePipBoostOnCore_bootCore
#check @updatePipBoostOnCore_preserves_objects_invExt
#check @updatePipBoostOnCore_objects_ne
#check @updatePipBoostOnCore_preserves_objectIndex
#check @updatePipBoostOnCore_preserves_blockingServer
#check @updatePipBoostOnCore_preserves_blockingAcyclic
#check @updatePipBoostOnCore_runQueueOnCore_ne
#check @updatePipBoostOnCore_currentOnCore
#check @updatePipBoostOnCore_getTcb?_pipBoost
-- SM5.F.3 pipBoost_perCore_consistent.
#check @optPriorityVal_pipBoost_le_effectiveSchedParams
#check @pipBoost_perCore_consistent
-- SM5.F.2 pipBoostWithWake (cross-core PIP wake).
#check @pipBoostWithWake
#check @pipBoostWithWake_state
#check @pipBoostWithWake_no_sgi_if_local
#check @pipBoostWithWake_emits_sgi_if_remote
#check @pipBoostWithWake_no_sgi_if_noop
#check @pipBoostWithWake_sgi_is_reschedule
#check @pipBoostWithWake_emits_at_most_one_sgi
#check @pipBoostWithWake_preserves_objects_invExt
#check @pipBoostWithWake_preserves_blockingAcyclic
#check @pipBoostWithWake_bootCore_unbound
-- SM5.F.4 propagatePipChainCrossCore (donation chain across cores).
#check @propagatePipChainCrossCore
#check @propagatePipChainCrossCore_zero
#check @propagatePipChainCrossCore_step
#check @propagatePipChainCrossCoreState
#check @propagatePipChainCrossCoreState_step
#check @propagatePipChainCrossCore_preserves_objects_invExt
#check @propagatePipChainCrossCore_preserves_blockingAcyclic
#check @propagatePipChainCrossCore_zero_sgis
#check @propagatePipChainCrossCore_no_sgis_head_terminal
#check @propagatePipChainCrossCore_head_sgi_remote
-- SM5.F.5/.6 restoreToReadyOnCore / restoreToReadyWithWake.
#check @restoreToReadyOnCore
#check @restoreToReadyWithWake
#check @restoreToReady_objects_invExt
#check @restoreToReadyOnCore_preserves_objects_invExt
#check @restoreToReadyOnCore_currentOnCore
#check @restoreToReadyOnCore_runQueueOnCore_ne
#check @restoreToReadyOnCore_pipBoost_recomputed
#check @restoreToReadyWithWake_state
#check @restoreToReadyWithWake_no_sgi_if_local
#check @restoreToReadyWithWake_emits_sgi_if_remote
#check @restoreToReadyWithWake_sgi_is_reschedule
#check @restoreToReadyWithWake_preserves_objects_invExt
-- SM5.F.7/.8 per-core blocking graph.
#check @blockingServerOnCore
#check @blockingServerOnCore_eq_global_of_onCore
#check @blockingServerOnCore_none_of_offCore
#check @blockingServerOnCore_implies_global
#check @blockingServerOnCore_subgraph
#check @blockingGraphOnCore_consistent
#check @blockingChainOnCore
#check @blockingChainOnCore_subset
#check @blockingAcyclicOnCore
#check @blockingAcyclic_perCore
-- SM5.F.9 aggregate witness + inventory witnesses.
#check @priorityInheritance_perCore_witness
#check @perCorePipTheorems_count
#check @perCorePipTheorems_partition_sum
#check @perCorePipTheorems_identifiers_nodup
-- SM5.F completion pass: B5 full decomposition, B6 dominance, B7 home-core
-- stability + chain SGI completeness, C9 runnability gate, B8 full witness,
-- D11 memory-model HB, F13 complete resume, and the cross-core wake dispatch.
#check @computeMaxWaiterPriority_eq_sup_perCore
#check @computeMaxWaiterPriority_value
#check @computeMaxWaiterPriorityOnCore_value
#check @updatePipBoostOnCore_getTcb?_cpuAffinity
#check @updatePipBoostOnCore_eq_self_of_getTcb?_none
#check @updatePipBoostOnCore_preserves_determineTargetCore
#check @updatePipBoostOnCore_establishes_perCore_dominance
#check @pipBoostWithWake_no_sgi_if_not_runnable
#check @propagatePipChainCrossCore_head_emission_mem
#check @propagatePipChainCrossCore_tail_sgis_mem
#check @propagatePipChainCrossCore_sgis_all_reschedule
#check @propagatePipChainCrossCore_sgi_length_le_fuel
#check @propagatePipChainCrossCore_second_link_sgi_remote
#check @propagatePipChainCrossCore_singleCore_no_sgis
#check @propagatePipChainCrossCoreState_singleCore_eq_propagate
#check @pipBoostOrdering_synchronizesWith
#check @pipBoostOrdering_happensBefore
#check @resumeReadyMidState_getTcb?_restart
#check @resumeReadyMidState_objects_invExt
#check @resumeReadyMidState_scheduler_eq
#check @SeLe4n.Kernel.preemptCurrentOnCore_getTcb?_ne_current
#check @SeLe4n.Kernel.switchToThreadOnCore_getTcb?_ne_current
#check @SeLe4n.Kernel.handleRescheduleSgiOnCore_getTcb?_ne_current
#check @resumeThreadOnCore_sets_threadState
#check @resumeThreadOnCore_preserves_objects_invExt
#check @resumeThreadOnCore_rejects_non_inactive
#check @resumeThreadOnCore_rejects_non_tcb
#check @resumeThreadOnCore_local_no_sgi
#check @resumeThreadOnCore_remote_sgi
#check @restoreToReadyWithWake_sets_threadState
#check @priorityInheritance_perCore_witness_full
#check @computeCrossCoreSgis
#check @computeCrossCoreSgis_all_reschedule
#check @computeCrossCoreSgis_nil_single_core
#check @emitBoostWakeSgi
#check @perCorePipTheorems_memoryModel_count
#check @perCorePipTheorems_dispatch_count
end PriorityInheritancePerCore

/-! ## `PerCoreDomain` -/
section PerCoreDomain
open SeLe4n.Kernel
-- SM5.G.2 rotation + frames + single-step.
#check @advanceDomainOnCore
#check @advanceDomainOnCore_empty
#check @advanceDomainOnCore_objects
#check @advanceDomainOnCore_getTcb?
#check @advanceDomainOnCore_domainSchedule
#check @advanceDomainOnCore_runQueueOnCore
#check @advanceDomainOnCore_currentOnCore
#check @advanceDomainOnCore_activeDomainOnCore_ne
#check @advanceDomainOnCore_domainTimeRemainingOnCore_ne
#check @advanceDomainOnCore_domainScheduleIndexOnCore_ne
#check @advanceDomainOnCore_rotates
#check @advanceDomainOnCore_domainTimeRemainingOnCore_self
#check @advanceDomainOnCore_domainScheduleIndexOnCore_self
#check @advanceDomainOnCore_index_lt
-- SM5.G.2 cyclic.
#check @advanceDomainOnCoreN
#check @advanceDomainOnCoreN_zero
#check @advanceDomainOnCoreN_succ
#check @advanceDomainOnCoreN_domainSchedule
#check @advanceDomainOnCoreN_index
#check @advanceDomainOnCore_cyclic
-- SM5.G.2 bridge to production.
#check @switchDomainOnCore_activeDomain_eq_advanceDomainOnCore
-- SM5.G.3 isInDomainSchedule (Thm 3.7.1).
#check @advanceDomainOnCore_establishes_activeDomainOnCore_isInDomainSchedule
#check @advanceDomainOnCore_preserves_activeDomainOnCore_isInDomainSchedule_ne
#check @advanceDomainOnCore_preserves_isInDomainSchedule_smp
#check @activeDomainOnCore_isInDomainSchedule_mem
#check @activeDomainOnCore_isInDomainSchedule_mem_of_smp
#check @advanceDomainOnCore_activeDomain_mem
-- SM5.G.4 respects_activeDomain.
#check @chooseBestRunnableBy_result_eligible
#check @chooseBestInBucket_result_eligible
#check @chooseThreadOnCore_respects_activeDomain
#check @chooseThreadEffectiveOnCore_respects_activeDomain
-- SM5.G.5 cross-core independence + footprint.
#check @advanceDomainOnCore_independent_of_other_core
#check @advanceDomainOnCore_perCore_independence
#check @advanceDomainOnCoreLockSet
#check @advanceDomainOnCoreLockSet_length
#check @advanceDomainOnCoreLockSet_write_only
#check @advanceDomainOnCoreLockSet_contains_runQueue_write
#check @advanceDomainOnCoreLockSet_keys_nodup
#check @advanceDomainOnCoreLockSet_disjoint_of_ne
-- SM5.G completion (audit-pass): query accessor, full bridge, invariants, live preservation.
#check @SeLe4n.Model.SystemState.activeDomainOnCore
#check @activeDomainOnCore_systemState_mem
#check @switchDomainOnCore_domainTriple_eq_advanceDomainOnCore
#check @switchDomainOnCore_domainScheduleIndexOnCore_self
#check @switchDomainOnCore_domainTimeRemainingOnCore_self
#check @advanceDomainOnCoreLockSet_pairwise_le
#check @advanceDomainOnCore_frames_outside_core
#check @domainScheduleIndexInBoundsOnCore
#check @advanceDomainOnCore_establishes_domainScheduleIndexInBoundsOnCore
#check @advanceDomainOnCore_cyclic_of_inBounds
#check @domainConsistentOnCore
#check @advanceDomainOnCore_establishes_domainConsistentOnCore
#check @advanceDomainOnCore_cyclic_activeDomain
#check @scheduleEffectiveOnCore_activeDomainOnCore
#check @scheduleEffectiveOnCore_domainSchedule
#check @switchDomainOnCore_domainSchedule
#check @switchDomainOnCore_preserves_activeDomainOnCore_isInDomainSchedule
#check @switchDomainOnCore_preserves_domainScheduleIndexInBoundsOnCore
#check @scheduleDomainOnCore_preserves_activeDomainOnCore_isInDomainSchedule
#check @chooseThreadEffectiveOnCore_respects_activeDomain
-- SM5.G §11 deep-audit: the SM5.G invariants maintained by the live domain tick.
#check @domainScheduleIndexInBoundsOnCore_frame
#check @domainConsistentOnCore_frame
#check @scheduleEffectiveOnCore_domainScheduleIndexOnCore
#check @decrementDomainTimeOnCore_domainScheduleIndexOnCore
#check @scheduleDomainOnCore_preserves_domainScheduleIndexInBoundsOnCore
#check @switchDomainOnCore_preserves_domainConsistentOnCore
#check @scheduleDomainOnCore_preserves_domainConsistentOnCore
#check @perCoreDomainTheorems_count
#check @perCoreDomainTheorems_partition_sum
#check @perCoreDomainTheorems_query_count
#check @perCoreDomainTheorems_invariant_count
#check @perCoreDomainTheorems_livePreservation_count
end PerCoreDomain

/-! ## `PerCoreCbs` -/
section PerCoreCbs
open SeLe4n.Kernel
-- SM5.H.1 / .5 the affinity-consistency invariant.
#check @replenishQueueAffinityConsistentOnCore
#check @replenishQueueAffinityConsistent_smp
#check @replenishQueueAffinityConsistent_smp_at
#check @default_replenishQueueAffinityConsistentOnCore
#check @default_replenishQueueAffinityConsistent_smp
#check @replenishQueueAffinityConsistentOnCore_frame
-- SM5.H.2 the replenishOnCore primitive + frames.
#check @replenishOnCore
#check @replenishOnCore_agree
#check @replenishOnCore_releaseOnlyWrite
#check @replenishOnCore_machine
#check @replenishOnCore_getTcb?
#check @replenishOnCore_boundThread
#check @replenishOnCore_determineTargetCore
#check @replenishOnCore_replenishQueueOnCore_self
#check @replenishOnCore_replenishQueueOnCore_ne
#check @replenishOnCore_runQueueOnCore
#check @replenishOnCore_currentOnCore
#check @replenishOnCore_activeDomainOnCore
#check @replenishOnCore_mem
-- SM5.H.3 / .6 / .5 replenishOnCore preservation.
#check @replenishOnCore_preserves_replenishQueueValidOnCore
#check @replenishOnCore_preserves_replenishQueueValidOnCore_ne
#check @replenishOnCore_preserves_replenishQueueValid_smp
#check @replenishOnCore_preserves_replenishmentPipelineOrderOnCore
#check @replenishOnCore_preserves_replenishmentPipelineOrderOnCore_ne
#check @replenishOnCore_preserves_replenishQueueAffinityConsistentOnCore
-- SM5.H.4 the migration operation + frames + structural + validity/pipeline.
#check @migrateSchedContextReplenishment
#check @migrateSchedContextReplenishment_noop
#check @migrateSchedContextReplenishment_agree
#check @migrateSchedContextReplenishment_machine
#check @migrateSchedContextReplenishment_getSchedContext?
#check @migrateSchedContextReplenishment_determineTargetCore
#check @migrateSchedContextReplenishment_replenishQueueOnCore_to
#check @migrateSchedContextReplenishment_replenishQueueOnCore_from
#check @migrateSchedContextReplenishment_replenishQueueOnCore_other
#check @migrateSchedContextReplenishment_fromCore_excludes_scId
#check @migrateSchedContextReplenishment_mem_toCore
#check @migrateSchedContextReplenishment_preserves_replenishQueueValid_smp
#check @migrateSchedContextReplenishment_preserves_replenishmentPipelineOrder_smp
-- SM5.H.4 affinity-write helpers.
#check @determineTargetCore_congr_getTcb?
#check @setThreadCpuAffinity_determineTargetCore_ne
#check @setThreadCpuAffinity_getSchedContext?
-- SM5.H.4 / .5 migration affinity behaviour + composite + headline.
#check @migrateSchedContextReplenishment_establishes_affinityConsistentOnCore_to
#check @migrateSchedContextReplenishment_establishes_affinityConsistentOnCore_from
#check @migrateSchedContextReplenishment_preserves_affinityConsistentOnCore_other
#check @setThreadCpuAffinityWithMigration
#check @setThreadCpuAffinityWithMigration_error_of_no_tcb
#check @setThreadCpuAffinityWithMigration_bound_state_eq
#check @setThreadCpuAffinityWithMigration_unbound_state_eq
#check @schedContextMigration_consistent
-- SM5.H.7 per-core CBS invariant + budget accounting.
#check @perCoreCbsInvariant
#check @default_perCoreCbsInvariant
#check @replenishOnCore_preserves_perCoreCbsInvariant
#check @SchedContext.chargeBudget_refillTotal
#check @SchedContext.releaseReadyHead_refillTotal
#check @SchedContext.chargeBudget_refillsFit
-- SM5.H.4 (§6c/§11) the full-thread-migration run-queue move + scheduler preservation.
#check @migrateRunQueueOnAffinityChange
#check @migrateSchedContextReplenishment_runQueueOnCore
#check @migrateRunQueueOnAffinityChange_preserves_schedContextRunQueueConsistent_perCore
-- SM5.H.4 (§9) object-store invariant preservation.
#check @replenishOnCore_preserves_objects_invExt
#check @setThreadCpuAffinityWithMigration_preserves_objects_invExt
-- SM5.H.4 (§12 B7) the binding-uniqueness grounding + grounded headline.
#check @schedContextBindingConsistent_boundThread_unique
#check @schedContextMigration_consistent_of_bindingConsistent
-- SM5.H.4 (§13 A5) the composite per-core CBS invariant preservation.
#check @setThreadCpuAffinityWithMigration_preserves_replenishQueueValid_smp
#check @setThreadCpuAffinityWithMigration_preserves_replenishmentPipelineOrder_smp
#check @setThreadCpuAffinityWithMigration_preserves_perCoreCbsInvariant_smp
-- SM5.H.4 (§10) the cross-domain lock-set footprints.
#check @replenishOnCoreLockSet
#check @migrateSchedContextReplenishmentLockSet
#check @migrateRunQueueOnAffinityChangeLockSet
#check @setThreadCpuAffinityWithMigrationLockSet
#check @setThreadCpuAffinityWithMigrationLockSet_pairwise_le_of_core_le
-- Codex review safety items pulled forward: #5 (unconditional ascending lock order,
-- no reverse-direction migration deadlock) + #2 (reject rebinding a running thread to
-- a core its new affinity forbids).
#check @setThreadCpuAffinityWithMigrationLockSet_pairwise_le
#check @setThreadCpuAffinityWithMigration_rejects_running_off_home
-- SM5.H.2 (A2/A4, §14) the live-tick CBS bridge.
#check @timeoutBlockedThreads_replenishQueueOnCore
#check @timerTickBudgetOnCore_bound_exhausted_replenish_eq
#check @timerTickBudgetOnCore_preserves_replenishQueueValidOnCore
-- SM5.H.4 (C10, the migration cross-core memory-model HB).
#check @affinityMigrationOrdering_synchronizesWith
#check @affinityMigrationOrdering_happensBefore
-- SM5.H.4 audit-pass-2 (D15 composite, §17): the full affinity composite preserves
-- SM4.C run-queue↔budget consistency on every core.
#check @setThreadCpuAffinity_getTcb?_self
#check @setThreadCpuAffinity_preserves_schedContextRunQueueConsistent_perCore
#check @migrateSchedContextReplenishment_preserves_schedContextRunQueueConsistent_perCore
#check @setThreadCpuAffinityWithMigration_preserves_schedContextRunQueueConsistent_perCore
-- SM5.H.4 audit-pass-2 (B8/SGI + C10 tightened, §18): the composite cross-core
-- .reschedule SGI characterisation, pinned to the memory-model happens-before.
#check @setThreadCpuAffinityWithMigration_sgi_eq
#check @setThreadCpuAffinityWithMigration_no_sgi_if_local
#check @setThreadCpuAffinityWithMigration_emits_reschedule_of_remote_runnable
#check @setThreadCpuAffinityWithMigration_sgi_happensBefore
-- SM5.H.4 the tcbSetAffinity syscall wiring (production-reached).
#check @setThreadCpuAffinityOp
#check @decodeAffinity
-- SM5.H inventory.
#check @perCoreCbsTheorems_count
#check @perCoreCbsTheorems_partition_sum
#check @perCoreCbsTheorems_identifiers_nodup
#check @perCoreCbsTheorems_lockSet_count
#check @perCoreCbsTheorems_liveTick_count
#check @perCoreCbsTheorems_memoryModel_count
end PerCoreCbs

/-! ## `PerCoreTickCbs` -/
section PerCoreTickCbs
open SeLe4n.Kernel
-- validity (unconditional) + pipeline-order (positive periods) conjuncts.
#check @timerTickOnCore_preserves_replenishQueueValidOnCore
#check @timerTickOnCore_preserves_replenishmentPipelineOrderOnCore
-- the machine-timer chain (the tick reads but never advances the global timer).
#check @timerTickOnCore_machine_timer_eq
#check @timerTickBudgetOnCore_machine
#check @timeoutBlockedThreads_machine
#check @scheduleEffectiveOnCore_machine_timer
-- the supporting replenish-queue + pipeline frames.
#check @processReplenishmentsDueOnCore_preserves_replenishQueueValidOnCore
#check @processReplenishmentsDueOnCore_preserves_replenishmentPipelineOrderOnCore
end PerCoreTickCbs

/-! ## `PerCoreTickCbsAffinity` -/
section PerCoreTickCbsAffinity
open SeLe4n.Kernel
-- foundation: object-store insert atoms + the affinity-transfer keystone.
#check @affinityConsistent_transfer
#check @determineTargetCore_insert_tcb
#check @getSchedContext?_insert_tcb_eq
#check @getTcb?_insert_schedContext_eq
#check @getSchedContext?_boundThread_insert_schedContext
-- per-op determineTargetCore + boundThread frames.
#check @enqueueRunnableOnCore_determineTargetCore_eq
#check @refillSchedContext_boundThread
#check @scheduleEffectiveOnCore_determineTargetCore
#check @processReplenishmentsDueOnCore_determineTargetCore
#check @processReplenishmentsDueOnCore_boundThread
-- the proven prepared + schedule per-phase affinity preservation.
#check @timerTickOnCorePrepared_preserves_replenishQueueAffinityConsistentOnCore
#check @scheduleEffectiveOnCore_preserves_replenishQueueAffinityConsistentOnCore
-- the budget phase: every write keeps homes and bound threads; the one new entry is homed.
#check @abortPendingIpcOnEndpoint_homeBindFrame
#check @timeoutThread_homeBindFrame
#check @timeoutBlockedThreads_homeBindFrame
#check @budgetExhaustOnCore_preserves_replenishQueueAffinityConsistentOnCore
#check @timerTickBudgetOnCore_preserves_replenishQueueAffinityConsistentOnCore
-- the requeue is on the link core of the context itself.
#check @releaseFreeFor_of_boundHome
#check @spendBudget_requeue_releaseFreeFor
-- the headline + the strengthened aggregate (affinity DERIVED in every phase).
#check @timerTickOnCore_preserves_replenishQueueAffinityConsistentOnCore
#check @timerTickOnCore_preserves_perCoreCbsInvariant_discharged
end PerCoreTickCbsAffinity

/-! ## `PerCoreInvariantSuite` -/
section PerCoreInvariantSuite
open SeLe4n.Kernel
-- §1 structural invariant + engine (SM5.I.5/I.7).
#check @schedulerInvariantStructural_perCore
#check @schedulerInvariantStructural_smp
#check @schedulerInvariantStructural_perCore_to_queueCurrentConsistent
#check @schedulerInvariantStructural_perCore_to_currentThreadValid
#check @schedulerInvariantStructural_perCore_to_runnableThreadsAreTCBs
#check @schedulerInvariantStructural_perCore_aggregateForall
#check @schedulerInvariantStructural_smp_at
#check @schedulerInvariant_perCore_to_structural
#check @schedulerInvariant_smp_to_structural
#check @default_schedulerInvariantStructural_perCore
#check @default_schedulerInvariantStructural_smp
#check @schedulerInvariantStructural_perCore_frame
#check @schedulerInvariantStructural_smp_of_establish_and_frame
-- §3 preservation by every transition (SM5.I.8).
#check @advanceDomainOnCore_preserves_schedulerInvariantStructural_smp
#check @enqueueRunnableOnCore_preserves_runnableThreadsAreTCBsOnCore
#check @enqueueRunnableOnCore_preserves_schedulerInvariantStructural_smp
#check @wakeThread_preserves_schedulerInvariantStructural_smp
#check @idleFallbackOnCore_currentOnCore_ne
#check @idleFallbackOnCore_runQueueOnCore_ne
#check @scheduleEffectiveOnCore_independent_of_other_core
#check @scheduleEffectiveOnCore_preserves_schedulerInvariantStructural_smp
#check @scheduleOrIdleOnCore_preserves_schedulerInvariantStructural_smp
#check @preemptCurrentOnCore_getTcb?_isSome
#check @preemptCurrentOnCore_runQueue_resolves
#check @switchToThreadOnCore_getTcb?_isSome
#check @switchToThreadOnCore_preserves_runnableThreadsAreTCBsOnCore
#check @switchToThreadOnCore_preserves_schedulerInvariantStructural_smp
#check @handleRescheduleSgiOnCore_preserves_schedulerInvariantStructural_smp
#check @storeIdleThreadOnCore_preserves_schedulerInvariantStructural_smp
#check @replenishOnCore_preserves_schedulerInvariantStructural_smp
#check @decrementDomainTimeOnCore_preserves_schedulerInvariantStructural_smp
-- §4 suite index (SM5.I.1–I.4/I.6/I.9).
#check @currentOnCore_validThreadIfSome
#check @schedContextRunQueueConsistent_perCore_of_crossSubsystem
#check @priorityInheritance_perCore_iff_blockingAcyclic
#check @schedulerInvariant_smp_dominates_structural
#check @schedulerInvariantStructural_perCore_pairwise
#check @crossSubsystemInvariant_smp_dominates_structural
-- SM5.I.8 / SM5.F budget-tick closure: the qcc-free run-queue safety sub-bundle
-- preserved through timerTickBudgetOnCore (incl. the bound-budget-exhausted
-- timeoutBlockedThreads path) + the FULLY CLOSED per-core timer-tick capstone.
#check @runQueueSafetyOnCore
#check @schedulerInvariantStructuralRegNodup_perCore_to_runQueueSafety
#check @ensureRunnable_preserves_runQueueSafetyOnCore
#check @updatePipBoost_preserves_runQueueSafetyOnCore
#check @revertPriorityInheritance_preserves_runQueueSafetyOnCore
-- PR #880 round 8: the timeout wake is the cross-core wake — run-queue
-- safety through the target-core enqueue (every core, unconditional), and the
-- every-core current frames (timeout atom + the PIP walk it composes).
#check @enqueueRunnableOnCore_preserves_runQueueSafetyOnCore
#check @wakeThread_preserves_runQueueSafetyOnCore
#check @timeoutThread_currentOnCore_eq
#check @SeLe4n.Kernel.PriorityInheritance.updatePipBoost_currentOnCore_eq
#check @SeLe4n.Kernel.PriorityInheritance.propagate_currentOnCore_eq
#check @SeLe4n.Kernel.PriorityInheritance.revert_currentOnCore_eq
#check @timeoutThread_preserves_runQueueSafetyOnCore
#check @timeoutBlockedThreads_preserves_runQueueSafetyOnCore
#check @replenishOnCore_preserves_runQueueSafetyOnCore
#check @timerTickBudgetOnCore_preserves_runQueueSafetyOnCore
#check @timerTickOnCorePrepared_preserves_runQueueSafetyOnCore
#check @timerTickOnCore_preserves_schedulerInvariantStructuralRegNodup_perCore
#check @timerTickOnCore_preserves_schedulerInvariantStructuralRegNodup_perCore_of_pre
#check @timerTickOnCore_preserves_schedulerInvariantStructuralRegNodup_perCore_closed
-- SM5.I inventory witnesses.
#check @perCoreInvariantSuiteTheorems_count
#check @perCoreInvariantSuiteTheorems_partition_sum
#check @perCoreInvariantSuiteTheorems_budgetClosure_count
#check @perCoreInvariantSuiteTheorems_identifiers_nodup
-- §5 global slice-invariant strengthening (allThreadsTimeSlicePositive) + the
-- Strong SMP invariant + the AK2-B priority carrier (PR-A) / alignment (PR-C).
#check @allThreadsTimeSlicePositive
#check @timeSlicePositiveOnCore_of_allThreads
#check @currentTimeSlicePositiveOnCore_of_allThreads
#check @default_allThreadsTimeSlicePositive
#check @enqueueRunnableOnCore_preserves_allThreadsTimeSlicePositive
#check @wakeThread_preserves_allThreadsTimeSlicePositive
#check @updatePipBoost_preserves_allThreadsTimeSlicePositive
#check @revertPriorityInheritance_preserves_allThreadsTimeSlicePositive
#check @endpointQueueRemove_preserves_allThreadsTimeSlicePositive
#check @timeoutThread_preserves_allThreadsTimeSlicePositive
#check @timeoutBlockedThreads_preserves_allThreadsTimeSlicePositive
#check @timerTickBudgetOnCore_preserves_allThreadsTimeSlicePositive
#check @processReplenishmentsDueOnCore_preserves_allThreadsTimeSlicePositive
#check @timerTickOnCorePrepared_preserves_allThreadsTimeSlicePositive
#check @saveOutgoingContextOnCore_preserves_allThreadsTimeSlicePositive
#check @scheduleEffectiveOnCore_preserves_allThreadsTimeSlicePositive
#check @timerTickOnCore_preserves_allThreadsTimeSlicePositive
#check @preemptCurrentOnCore_preserves_allThreadsTimeSlicePositive
#check @switchToThreadOnCore_preserves_allThreadsTimeSlicePositive
#check @handleRescheduleSgiOnCore_preserves_allThreadsTimeSlicePositive
#check @storeIdleThreadOnCore_preserves_allThreadsTimeSlicePositive
#check @switchDomainOnCore_preserves_allThreadsTimeSlicePositive
#check @scheduleDomainOnCore_preserves_allThreadsTimeSlicePositive
#check @scheduleOrIdleOnCore_preserves_allThreadsTimeSlicePositive
-- the Strong SMP invariant (RegNodup + global slice → 8 of 11 conjuncts).
#check @schedulerInvariantStrong_smp
#check @schedulerInvariantStrong_smp_to_regNodup_smp
#check @schedulerInvariantStrong_smp_to_allThreads
#check @schedulerInvariantStrong_smp_to_timeSlicePositive
#check @schedulerInvariantStrong_smp_to_currentTimeSlicePositive
#check @schedulerInvariant_smp_and_allThreads_to_strong
#check @default_schedulerInvariantStrong_smp
#check @advanceDomainOnCore_preserves_schedulerInvariantStrong_smp
#check @replenishOnCore_preserves_schedulerInvariantStrong_smp
#check @decrementDomainTimeOnCore_preserves_schedulerInvariantStrong_smp
#check @enqueueRunnableOnCore_preserves_schedulerInvariantStrong_smp
#check @wakeThread_preserves_schedulerInvariantStrong_smp
#check @scheduleEffectiveOnCore_preserves_schedulerInvariantStrong_smp
#check @scheduleOrIdleOnCore_preserves_schedulerInvariantStrong_smp
#check @switchToThreadOnCore_preserves_schedulerInvariantStrong_smp
#check @handleRescheduleSgiOnCore_preserves_schedulerInvariantStrong_smp
#check @storeIdleThreadOnCore_preserves_schedulerInvariantStrong_smp
#check @switchDomainOnCore_preserves_schedulerInvariantStrong_smp
#check @scheduleDomainOnCore_preserves_schedulerInvariantStrong_smp
-- AK2-B priority carrier (PR-A) + the SC↔TCB priority alignment (PR-C).
#check @resolveEffectivePrioDeadline_fst_eq_boostedPriority
end PerCoreInvariantSuite

/-! ## `DeviceTreeBoundedView` -/
section DeviceTreeBoundedView
open SeLe4n.Platform
#check @SeLe4n.Platform.FdtBlob.of?
#check @SeLe4n.Platform.FdtBlob.structBE32?
#check @SeLe4n.Platform.FdtBlob.structCString?
#check @SeLe4n.Platform.FdtBlob.structExtract?
#check @SeLe4n.Platform.FdtBlob.stringsName?
#check @SeLe4n.Platform.readCStringWithin
#check @SeLe4n.Platform.fdtRoot?
end DeviceTreeBoundedView

/-! ## `MmioIdentity` -/
section MmioIdentity
open SeLe4n.Platform
#check @SeLe4n.Platform.fdtWholeEntryCount
#check @SeLe4n.Platform.FdtNode.compatibleStrings
#check @SeLe4n.Platform.Boot.RequiredMmioWindow
#check @SeLe4n.Platform.RPi5.requiredMmioWindows
#check @SeLe4n.Platform.RPi5.requiredMmioWindows_regions_eq
#check @SeLe4n.Platform.RPi5.requiredMmioWindows_compatible_nonempty
end MmioIdentity

/-! ## `ReservedMemory` -/
section ReservedMemory
open SeLe4n.Platform
#check @SeLe4n.Platform.fdtParserVersion
#check @SeLe4n.Platform.fdtReservedRanges
#check @SeLe4n.Platform.fdtRegionMinus
#check @SeLe4n.Platform.subtractReservations
#check @SeLe4n.Platform.FdtBlob.reservations
end ReservedMemory

/-! ## `QueueLabelsEntry` -/
section QueueLabelsEntry
open SeLe4n.Kernel
#check @perCoreTimerTickEntryState_queueLabelsStage
#check @perCoreRescheduleEntryState_queueLabelsStage
#check @fpAccessEntryState_queueLabelsStage
#check @interruptEntryState_queueLabelsStage
#check @faultEntryState_queueLabelsStage
#check @unknownSyscallEntryState_queueLabelsStage
#check @syscallDispatchEntryState_queueLabelsStage
#check @dispatchSyscallChecked_queueLabelsStage
#check @dispatchCapabilityOnly_queueLabelsFrame
end QueueLabelsEntry
