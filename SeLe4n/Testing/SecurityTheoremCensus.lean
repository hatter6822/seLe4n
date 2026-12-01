/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import Lean.Elab.Command
import SeLe4n
import SeLe4n.Platform.Staged
import SeLe4n.Testing.TheoremLiveness

/-!
# The kernel's security theorems, by name

A theorem that states a security property is a claim the project makes, not a
lemma kept for a proof's sake: when nothing names it yet, it has no root, not no
use.  WS-SX SX48 deleted the theorems no root reached, and the security results
among them were restored and listed here; so are the ones the theorem-liveness
gate found unrooted once it stopped crediting the `.ilean`'s collapsed locals.
WS-SX SX49 added the security results that only a Tier 3 anchor kept alive: an
anchor that pins a theorem nothing else uses is no root, and a security result
is not deleted for want of one.

The registry names each theorem with a double-backtick name, so the build fails
the day one is renamed or deleted, and the check below requires of each entry:

* it is a theorem, not a definition that merely shares the name;
* the registry names it once;
* its proof rests on no axiom beyond `propext`, `Quot.sound` and
  `Classical.choice`, so no entry rests on an unproved hole or a new axiom.

Every constant of a `SeLe4n.Testing` module is a root of the theorem-liveness
gate (`tests/TheoremLivenessGate.lean`), so each entry is live through this
registry.  Runs at elaboration: `lake build SeLe4n.Testing.SecurityTheoremCensus`,
wired into `scripts/test_tier1_build.sh` beside the other censuses.
-/

namespace SeLe4n.Testing.SecurityTheoremCensus

open Lean Elab Command

/-- Non-interference: two low-equivalent runs stay low-equivalent, and an operation on what an observer cannot see leaves its projection unchanged. -/
def noninterferenceTheorems : List Name := [
  ``SeLe4n.Kernel.updatePipBoost_preserves_projection,
  ``SeLe4n.Kernel.clearReschedulePendingOnCore_preserves_projection,
  ``SeLe4n.Kernel.composedNI_withSwitchDomain,
  ``SeLe4n.Kernel.cspaceCopyChecked_NI,
  ``SeLe4n.Kernel.cspaceCopy_preserves_lowEquivalent,
  ``SeLe4n.Kernel.cspaceDeleteSlot_preserves_lowEquivalent,
  ``SeLe4n.Kernel.cspaceMove_preserves_lowEquivalent,
  ``SeLe4n.Kernel.endpointCallWithDonation_preserves_lowEquivalent,
  ``SeLe4n.Kernel.endpointCall_preserves_lowEquivalent,
  ``SeLe4n.Kernel.endpointReceiveDual_preserves_lowEquivalent,
  ``SeLe4n.Kernel.endpointReplyRecv_preserves_lowEquivalent,
  ``SeLe4n.Kernel.endpointReplyWithReversion_preserves_lowEquivalent,
  ``SeLe4n.Kernel.endpointReply_preserves_lowEquivalent,
  ``SeLe4n.Kernel.handleYield_preserves_lowEquivalent,
  ``SeLe4n.Kernel.lookupServiceByRecordedRegistration_answer_lowEquivalent,
  ``SeLe4n.Kernel.lookupThreadRegisterContext_preserves_projection,
  ``SeLe4n.Kernel.lowEquivalent_refl,
  ``SeLe4n.Kernel.lowEquivalent_smp_of_projection_and_confinement_eq_atCore,
  ``SeLe4n.Kernel.lowEquivalent_symm,
  ``SeLe4n.Kernel.markCandidacyGainFor_preserves_projection,
  ``SeLe4n.Kernel.migrateRunQueueBucket_preserves_projection,
  ``SeLe4n.Kernel.pendingPhysicalWrites_write_preserves_projection,
  ``SeLe4n.Kernel.projPreserving_preserves_lowEquivalent,
  ``SeLe4n.Kernel.projectKernelObject_erases_cross_domain_ipc,
  ``SeLe4n.Kernel.projectKernelObject_erases_pendingReceiveReply,
  ``SeLe4n.Kernel.projectKernelObject_erases_replyObject,
  ``SeLe4n.Kernel.projectKernelObject_erases_reply_caller,
  ``SeLe4n.Kernel.projectKernelObject_erases_reply_next,
  ``SeLe4n.Kernel.projectKernelObject_erases_reply_prev,
  ``SeLe4n.Kernel.projectKernelObject_erases_timeout_signal,
  ``SeLe4n.Kernel.projectKernelObject_normalizes_reply_replyId,
  ``SeLe4n.Kernel.projectMemory_no_ownership,
  ``SeLe4n.Kernel.projectState_scheduler_current_cleared_when_high,
  ``SeLe4n.Kernel.reschedulePending_write_preserves_projection,
  ``SeLe4n.Kernel.resumeThread_preserves_projection,
  ``SeLe4n.Kernel.runQueue_insert_preserves_projection_at_high,
  ``SeLe4n.Kernel.runQueue_remove_insert_preserves_projection_at_high,
  ``SeLe4n.Kernel.runQueue_remove_preserves_projection_at_high,
  ``SeLe4n.Kernel.schedContextConfigure_preserves_projection,
  ``SeLe4n.Kernel.schedContextUnbind_preserves_projection,
  ``SeLe4n.Kernel.serviceQueryStaged_answer_lowEquivalent,
  ``SeLe4n.Kernel.setIPCBufferOp_preserves_projection,
  ``SeLe4n.Kernel.setMCPriorityOp_preserves_projection,
  ``SeLe4n.Kernel.setPriorityOp_preserves_projection,
  ``SeLe4n.Kernel.storeTcbPendingMessage_preserves_projection,
  ``SeLe4n.Kernel.suspendThread_preserves_projection,
  ``SeLe4n.Kernel.timerTick_preserves_lowEquivalent,
  ``SeLe4n.Kernel.vspaceLookup_preserves_lowEquivalent,
  ``SeLe4n.Kernel.vspaceMapPage_preserves_lowEquivalent,
  ``SeLe4n.Kernel.vspaceMapPage_preserves_lowEquivalent_memoryOwnedHigh,
  ``SeLe4n.Kernel.vspaceUnmapPageWithFlush_preserves_projection,
  ``SeLe4n.Kernel.vspaceUnmapPage_preserves_lowEquivalent,
  ``SeLe4n.Kernel.vspaceUnmapPage_preserves_lowEquivalent_memoryOwnedHigh,
  ``SeLe4n.Kernel.abortPendingIpcOnEndpoint_preserves_projection,
  ``SeLe4n.Kernel.bindTail_lowEquivalent_pair,
  ``SeLe4n.Kernel.cancelBoundDonationOnCore_hidden,
  ``SeLe4n.Kernel.cancelDonatedDonationOnCore_hidden,
  ``SeLe4n.Kernel.cancelIpcBlockingMigrated_preserves_projection,
  ``SeLe4n.Kernel.cancelIpcBlockingMigrated_preserves_projectionOnCore,
  ``SeLe4n.Kernel.cancelIpcBlocking_blockedOnReply_preserves_projection,
  ``SeLe4n.Kernel.cancelIpcBlocking_notificationHead_hidden,
  ``SeLe4n.Kernel.cancelIpcBlocking_preserves_projectionOnCore_high,
  ``SeLe4n.Kernel.composedNonInterference_trace,
  ``SeLe4n.Kernel.consumeReplyLink_preserves_projection_high,
  ``SeLe4n.Kernel.cspaceInsertSlot_preserves_lowEquivalent,
  ``SeLe4n.Kernel.cspaceMintChecked_NI,
  ``SeLe4n.Kernel.cspaceMint_preserves_lowEquivalent,
  ``SeLe4n.Kernel.cutCancelledCallerHead_hidden,
  ``SeLe4n.Kernel.cutThreadReplyFrameOut_preserves_projection,
  ``SeLe4n.Kernel.decodeSyscallArgs_preserves_lowEquivalent,
  ``SeLe4n.Kernel.descheduleAtPlacement_preserves_projection,
  ``SeLe4n.Kernel.descheduleAtPlacement_preserves_projectionOnCore,
  ``SeLe4n.Kernel.descheduleUnboundHolder_preserves_projection,
  ``SeLe4n.Kernel.descheduleUnboundHolder_preserves_projectionOnCore,
  ``SeLe4n.Kernel.dispatchSyscallArmChecked_preserves_projection,
  ``SeLe4n.Kernel.endpointQueueRemove_preserves_projection,
  ``SeLe4n.Kernel.endpointQueueRemove_preserves_projection_and_invExt,
  ``SeLe4n.Kernel.endpointSendDualChecked_NI,
  ``SeLe4n.Kernel.finaliseReplyUnheldPop_hidden,
  ``SeLe4n.Kernel.finaliseReplyUnheld_hidden,
  ``SeLe4n.Kernel.finaliseSchedContextCleanupImpl_hidden,
  ``SeLe4n.Kernel.finaliseSchedContextUnbind_hidden,
  ``SeLe4n.Kernel.finaliseThreadCancel_hidden,
  ``SeLe4n.Kernel.finaliseThreadReleaseCores_hidden,
  ``SeLe4n.Kernel.finaliseThreadSuspend_hidden,
  ``SeLe4n.Kernel.finaliseThreadUnbindNotification_hidden,
  ``SeLe4n.Kernel.finaliseThreadUnbindSchedContext_hidden,
  ``SeLe4n.Kernel.hiddenObjectsWrite.projection,
  ``SeLe4n.Kernel.lookupThreadRegisterContext_preserves_lowEquivalent,
  ``SeLe4n.Kernel.lowEquivalent_smp_pair_of_storeAndQueueWrite,
  ``SeLe4n.Kernel.lowEquivalent_trans,
  ``SeLe4n.Kernel.markReschedulePendingOnCore_lowEquivalent_pair,
  ``SeLe4n.Kernel.maybeDonateSchedContext_lowEquivalent_hidden,
  ``SeLe4n.Kernel.niStepCoverage_operational,
  ``SeLe4n.Kernel.nonInterferenceStep_of_notificationWaitChecked,
  ``SeLe4n.Kernel.notificationWait_preserves_lowEquivalent,
  ``SeLe4n.Kernel.notificationWaiterCancel_hidden,
  ``SeLe4n.Kernel.orphanReplyWaiter_hidden,
  ``SeLe4n.Kernel.projectKernelObject_idempotent,
  ``SeLe4n.Kernel.propagatePIP_preserves_projection,
  ``SeLe4n.Kernel.queueNeighbourPatch_preserves_projection_high,
  ``SeLe4n.Kernel.receiveCompletesSignal_lowEquivalent,
  ``SeLe4n.Kernel.releasePlace_lowEquivalent_pair,
  ``SeLe4n.Kernel.removeFromBlockingEndpoint_preserves_projection_high,
  ``SeLe4n.Kernel.removeFromNotificationWaitQueue_preserves_projection_high,
  ``SeLe4n.Kernel.restoreToReadyCancelled_preserves_projection_high,
  ``SeLe4n.Kernel.restoreToReadyStaging_preserves_projection_high,
  ``SeLe4n.Kernel.retireFinalisedObject_preserves_projection,
  ``SeLe4n.Kernel.returnDonationToCancelledCaller_preserves_projection,
  ``SeLe4n.Kernel.returnUnheldSchedContext_preserves_projection,
  ``SeLe4n.Kernel.retypeFromUntyped_preserves_lowEquivalent,
  ``SeLe4n.Kernel.revertPIP_preserves_projection,
  ``SeLe4n.Kernel.rewriteObject_lowEquivalent_pair,
  ``SeLe4n.Kernel.runEnqueueOnCore_lowEquivalent_pair,
  ``SeLe4n.Kernel.schedContextBindPerform_lowEquivalent_pair,
  ``SeLe4n.Kernel.schedContextBind_lowEquivalent,
  ``SeLe4n.Kernel.schedContextBind_preserves_projection,
  ``SeLe4n.Kernel.schedContextUnbindReply_hidden,
  ``SeLe4n.Kernel.setIrqLineSignal_preserves_projection,
  ``SeLe4n.Kernel.settleReturnedContext_preserves_projection,
  ``SeLe4n.Kernel.settleReturnedContext_preserves_projectionOnCore,
  ``SeLe4n.Kernel.severUnheldSchedContext_preserves_projection,
  ``SeLe4n.Kernel.spliceOutMidQueueNode_preserves_projection_high,
  ``SeLe4n.Kernel.stageDeliveredMessage_preserves_projection,
  ``SeLe4n.Kernel.stageWokenDelivery_preserves_projection,
  ``SeLe4n.Kernel.storeDonationFramePush_preserves_projection,
  ``SeLe4n.Kernel.storeEndpointBlockedCancelled_hidden,
  ``SeLe4n.Kernel.storeEndpointWaiterCancelled_hidden,
  ``SeLe4n.Kernel.storeNotificationBlockedCancelled_hidden,
  ``SeLe4n.Kernel.storeObject_at_unobservable_preserves_lowEquivalent,
  ``SeLe4n.Kernel.storeUnbindNotification_hidden,
  ``SeLe4n.Kernel.syscallEntryChecked_error_yields_NI_step,
  ``SeLe4n.Kernel.syscallLookupCap_preserves_projection,
  ``SeLe4n.Kernel.syscallNI_coverage_witness,
  ``SeLe4n.Kernel.unlinkNtfnNeighbours_hidden,
  ``SeLe4n.Kernel.unlinkNtfnNeighbours_preserves_projection_high,
  ``SeLe4n.Kernel.updateTcb_lowEquivalent_pair,
  ``SeLe4n.Kernel.updateTcb_preserves_projection_high,
  ``SeLe4n.Kernel.writeDeliveredFrameToTcb_preserves_projection,
  ``SeLe4n.Kernel.activateThreadOnCore_preserves_projection,
  ``SeLe4n.Kernel.applyCallDonation_preserves_projection,
  ``SeLe4n.Kernel.cancelIpcBlockingOnCore_cancellation_NI,
  ``SeLe4n.Kernel.cancelIpcBlockingOnCore_cancellation_NI_smp,
  ``SeLe4n.Kernel.cancelIpcBlockingOnCore_ready_cancellation_NI,
  ``SeLe4n.Kernel.cancelIpcBlockingOnCore_ready_cancellation_NI_smp,
  ``SeLe4n.Kernel.chainArchivedVerdict_names_iff,
  ``SeLe4n.Kernel.chooseThread_preserves_lowEquivalent,
  ``SeLe4n.Kernel.copyThreadSpaces_preserves_projection,
  ``SeLe4n.Kernel.cspaceRevoke_preserves_lowEquivalent,
  ``SeLe4n.Kernel.descheduleThread_cancellation_NI_smp,
  ``SeLe4n.Kernel.dispatchSyscallChecked_preserves_projection,
  ``SeLe4n.Kernel.interruptEntry_commits,
  ``SeLe4n.Kernel.lockContention_elapsed_at_unit_cost,
  ``SeLe4n.Kernel.maybeDonateSchedContext_lowEquivalent_pair_deployment,
  ``SeLe4n.Kernel.notificationWaitChecked_NI,
  ``SeLe4n.Kernel.projectActiveDomainOnCore_bootCore,
  ``SeLe4n.Kernel.projectDomainScheduleIndexOnCore_bootCore,
  ``SeLe4n.Kernel.projectDomainTimeRemainingOnCore_bootCore,
  ``SeLe4n.Kernel.projectKernelObject_schedContext_boundThread_invariant,
  ``SeLe4n.Kernel.restoreToReady_preserves_projection_high,
  ``SeLe4n.Kernel.resumeThread_frame_insert,
  ``SeLe4n.Kernel.revokeServiceChecked_NI,
  ``SeLe4n.Kernel.schedContextBind_frame_runQueue_rebucket,
  ``SeLe4n.Kernel.sendDropsMessage_lowEquivalent,
  ``SeLe4n.Kernel.serviceQueryStaged_NI]

/-- Enforcement: a checked operation refuses the flows the policy forbids, leaves the state untouched when it does, and is the unchecked operation when the flow is allowed. -/
def enforcementTheorems : List Name := [
  ``SeLe4n.Kernel.bindNotificationChecked_denied_preserves_state,
  ``SeLe4n.Kernel.checkedDispatch_receive_flow_denied,
  ``SeLe4n.Kernel.checkedDispatch_replyRecv_recv_flow_denied,
  ``SeLe4n.Kernel.checkedDispatch_reply_flow_denied_collapses,
  ``SeLe4n.Kernel.cspaceCopyChecked_denied_preserves_state,
  ``SeLe4n.Kernel.cspaceCopyChecked_eq_cspaceCopy_when_allowed,
  ``SeLe4n.Kernel.cspaceCopyChecked_flowDenied,
  ``SeLe4n.Kernel.cspaceMoveChecked_NI,
  ``SeLe4n.Kernel.cspaceMoveChecked_denied_preserves_state,
  ``SeLe4n.Kernel.cspaceMoveChecked_eq_cspaceMove_when_allowed,
  ``SeLe4n.Kernel.declassifyStore_denied_no_state_change,
  ``SeLe4n.Kernel.declassifyStore_error_when_declass_denied,
  ``SeLe4n.Kernel.endpointReceiveDualChecked_NI,
  ``SeLe4n.Kernel.endpointReceiveDualChecked_denied_preserves_state,
  ``SeLe4n.Kernel.endpointReceiveDualChecked_eq_endpointReceiveDual_when_allowed,
  ``SeLe4n.Kernel.endpointReceiveDualChecked_flowDenied,
  ``SeLe4n.Kernel.endpointReplyCrossCoreDispatchChecked_eq_unchecked_of_flow,
  ``SeLe4n.Kernel.enforcementSoundness_bindNotificationChecked,
  ``SeLe4n.Kernel.enforcementSoundness_cspaceCopyChecked,
  ``SeLe4n.Kernel.enforcement_sufficiency_bindNotification,
  ``SeLe4n.Kernel.enforcement_sufficiency_cspaceCopy,
  ``SeLe4n.Kernel.enforcement_sufficiency_cspaceMint,
  ``SeLe4n.Kernel.enforcement_sufficiency_cspaceMove,
  ``SeLe4n.Kernel.enforcement_sufficiency_endpointReceiveDual,
  ``SeLe4n.Kernel.enforcement_sufficiency_endpointSendDual,
  ``SeLe4n.Kernel.enforcement_sufficiency_lookupService,
  ``SeLe4n.Kernel.enforcement_sufficiency_notificationSignal,
  ``SeLe4n.Kernel.enforcement_sufficiency_registerService,
  ``SeLe4n.Kernel.enforcement_sufficiency_revokeService,
  ``SeLe4n.Kernel.faultDeliverOnCoreChecked_delivered_flows,
  ``SeLe4n.Kernel.lookupServiceChecked_answer_lowEquivalent,
  ``SeLe4n.Kernel.lookupServiceChecked_eq_lookup_when_allowed,
  ``SeLe4n.Kernel.notificationSignalChecked_NI,
  ``SeLe4n.Kernel.notificationSignalChecked_denied_preserves_state,
  ``SeLe4n.Kernel.notificationSignalChecked_eq_notificationSignal_when_allowed,
  ``SeLe4n.Kernel.registerServiceChecked_NI,
  ``SeLe4n.Kernel.registerServiceChecked_denied_preserves_state,
  ``SeLe4n.Kernel.revokeServiceChecked_denied_preserves_state,
  ``SeLe4n.Kernel.vspaceMapPageCheckedWithFlushFromState_preserves_projection,
  ``SeLe4n.Kernel.bindNotificationChecked_flowDenied_of_threadAbove,
  ``SeLe4n.Kernel.chainArchivedVerdict_denied_for_non_monitor,
  ``SeLe4n.Kernel.cspaceMintChecked_denied_preserves_state,
  ``SeLe4n.Kernel.cspaceMintChecked_flowDenied,
  ``SeLe4n.Kernel.declassifyStoreOnCore_state_log_independent,
  ``SeLe4n.Kernel.dispatchSyscallChecked_applies_taint_plan,
  ``SeLe4n.Kernel.endpointAdmissionRefusesMixedLabels,
  ``SeLe4n.Kernel.endpointFlowGate_false_of_dstFlowsToSrc_false,
  ``SeLe4n.Kernel.endpointFlowGate_implies_dstFlowsToSrc,
  ``SeLe4n.Kernel.endpointFlowGate_implies_twoWay,
  ``SeLe4n.Kernel.endpointReceiveDualChecked_flowDenied_of_receiverAbove,
  ``SeLe4n.Kernel.endpointSendDualChecked_denied_preserves_state,
  ``SeLe4n.Kernel.endpointSendDualChecked_flowDenied,
  ``SeLe4n.Kernel.enforcementSoundness_cspaceMintChecked,
  ``SeLe4n.Kernel.enforcementSoundness_endpointCallChecked,
  ``SeLe4n.Kernel.enforcementSoundness_endpointReceiveDualChecked,
  ``SeLe4n.Kernel.enforcementSoundness_endpointReplyChecked,
  ``SeLe4n.Kernel.enforcementSoundness_endpointReplyRecvChecked,
  ``SeLe4n.Kernel.enforcementSoundness_endpointSendDualChecked,
  ``SeLe4n.Kernel.enforcementSoundness_lookupServiceChecked,
  ``SeLe4n.Kernel.enforcementSoundness_notificationSignalChecked,
  ``SeLe4n.Kernel.enforcementSoundness_notificationWaitChecked,
  ``SeLe4n.Kernel.notificationFlowGate_backward,
  ``SeLe4n.Kernel.notificationFlowGate_forward,
  ``SeLe4n.Kernel.notificationWaitChecked_flowDenied_of_waiterAbove,
  ``SeLe4n.Kernel.receiveCompletesSignal_false_of_flowDenied,
  ``SeLe4n.Kernel.retireFinalObject_target_taint_empty,
  ``SeLe4n.Kernel.sendDropsMessage_false_of_flowDenied,
  ``SeLe4n.Kernel.syscallRecordsDeclassification_iff,
  ``SeLe4n.Kernel.taintPerKeyStore_blocks_fineLockDiscipline,
  ``SeLe4n.Kernel.twoWayLabelGate_false_of_backward_false,
  ``SeLe4n.Kernel.checkedDispatch_flowDenied_preserves_state,
  ``SeLe4n.Kernel.checkedDispatch_receive_flow_denied_of_receiverAbove,
  ``SeLe4n.Kernel.donationFlowFromBlockedDonor,
  ``SeLe4n.Kernel.endpointSendDualChecked_flowDenied_of_endpointAbove]

/-- The flow policy and the labelings: the lattice laws, the endpoint and two-way label gates, declassification authorisation, and the shipped labeling contexts. -/
def policyTheorems : List Name := [
  ``SeLe4n.Kernel.DeclassificationPolicy.isDeclassificationAuthorized_not_reflexive,
  ``SeLe4n.Kernel.blockedSenderEndpointObjectHigh,
  ``SeLe4n.Kernel.confidentialityFlowsTo_antisymm,
  ``SeLe4n.Kernel.confinedLabelingContext_valid,
  ``SeLe4n.Kernel.declassificationEventOnCore_actor,
  ``SeLe4n.Kernel.declassificationTrailWellFormed_of_epoch_zero,
  ``SeLe4n.Kernel.declassifiedSignalPlan_declassified,
  ``SeLe4n.Kernel.declassifiedSignalPlan_refused,
  ``SeLe4n.Kernel.declassifyStoreEvent_singleHop_actor_domain_eq_src,
  ``SeLe4n.Kernel.declassifyStore_error_when_normal_allowed,
  ``SeLe4n.Kernel.defaultLabelingContext_separates_no_threads,
  ``SeLe4n.Kernel.domainFlowsTo_refl,
  ``SeLe4n.Kernel.domainFlowsTo_trans,
  ``SeLe4n.Kernel.endpointFlowCheck_fallback,
  ``SeLe4n.Kernel.endpointFlowCheck_override,
  ``SeLe4n.Kernel.endpointFlowCheck_reflexive,
  ``SeLe4n.Kernel.endpointFlowCheck_transitive,
  ``SeLe4n.Kernel.harnessLabelingContext_threadLabel_public,
  ``SeLe4n.Kernel.integrityFlowsTo_antisymm,
  ``SeLe4n.Kernel.ipcReachableUnder.donationFlow,
  ``SeLe4n.Kernel.isInsecureDefaultContext_uniformFixtureLabelingContext,
  ``SeLe4n.Kernel.kernelTransition_preserves_ifConfigInvariant,
  ``SeLe4n.Kernel.labelingContextValid_is_deployment_requirement,
  ``SeLe4n.Kernel.labelingContextValid_provides_coherence,
  ``SeLe4n.Kernel.schedContextBindLabelAdmits_holderFlows,
  ``SeLe4n.Kernel.securityFlowsTo_antisymm,
  ``SeLe4n.Kernel.securityFlowsTo_lattice_verified,
  ``SeLe4n.Kernel.securityLattice_transitive,
  ``SeLe4n.Kernel.signalDelivery_agrees_with_receiver,
  ``SeLe4n.Kernel.testLabelingContext_separates_no_real_threads,
  ``SeLe4n.Kernel.twoWayLabelGate_comm,
  ``SeLe4n.Kernel.twoWayLabelGate_of,
  ``SeLe4n.Kernel.twoWayLabelGate_refl,
  ``SeLe4n.Kernel.applyCallDonationOnCore_preserves_donationOwnerFlowsToHolder,
  ``SeLe4n.Kernel.confinedLabelingContext_confines,
  ``SeLe4n.Kernel.descheduledHolderHigh_of_donationOwnerFlowsToHolder,
  ``SeLe4n.Kernel.donationHolderHigh_of_donorHigh,
  ``SeLe4n.Kernel.donationOwnerFlowsToHolder_of_sameSchedContextBindings,
  ``SeLe4n.Kernel.endpointCallCrossCoreDispatchChecked_preserves_donationOwnerFlowsToHolder,
  ``SeLe4n.Kernel.endpointCallCrossCoreDispatch_preserves_donationOwnerFlowsToHolder,
  ``SeLe4n.Kernel.endpointSendCrossCoreDispatchChecked_preserves_donationOwnerFlowsToHolder,
  ``SeLe4n.Kernel.indexPartitionedDeploymentLabeling_separatedThreads,
  ``SeLe4n.Kernel.isInsecureDefaultContext_confinedLabelingContext,
  ``SeLe4n.Kernel.isInsecureDefaultContext_false_implies_real_witness,
  ``SeLe4n.Kernel.securityLattice_reflexive,
  ``SeLe4n.Kernel.separationWitnessAdmissible_not_idle,
  ``SeLe4n.Platform.Boot.bootFromPlatformCheckedWithIdleThreadsFor_donationOwnerFlowsToHolder,
  ``SeLe4n.Kernel.Concurrency.lockSet_declassifySignal_originationKeys_write_mem,
  ``SeLe4n.Kernel.Concurrency.lockSet_declassify_nonTarget_kinds,
  ``SeLe4n.Kernel.Concurrency.lockSet_declassify_originationKeys_write_mem,
  ``SeLe4n.Kernel.activateThreadOnCore_declassificationTaint,
  ``SeLe4n.Kernel.checkedArmTaint_capacity,
  ``SeLe4n.Kernel.checkedArmTaint_size,
  ``SeLe4n.Kernel.declassifyBypassedTarget_of_untracked_kind,
  ``SeLe4n.Kernel.declassifyStore_NI,
  ``SeLe4n.Kernel.dispatchWithCapChecked_declassifySignal_badge_of_cap,
  ``SeLe4n.Kernel.newlyRecordedEvents_auditDrain,
  ``SeLe4n.Kernel.notificationSignalDeclassifiedCrossCoreDispatch_snd,
  ``SeLe4n.Kernel.planOriginationTags_eq_of_no_events,
  ``SeLe4n.Kernel.replyRecvOperandArmThenTaintR_refuses_unchanged,
  ``SeLe4n.Kernel.retireFinalObject_taint_cleared,
  ``SeLe4n.Kernel.spliceOutMidQueueNode_sameTaintWords,
  ``SeLe4n.Kernel.syscallTaintPlan_originates,
  ``SeLe4n.Kernel.taintWordsSaturate_over_approximates,
  ``SeLe4n.Kernel.taintWriteKeys_disjoint_order_independent,
  ``SeLe4n.Model.KernelError.ofDiscriminant?_retired_declassificationDeniedAtReceiver,
  ``SeLe4n.Model.SystemState.objectsAgreeOffRunLinks.declassificationTaint]

/-- Authority: a priority or MCP write never exceeds the caller's MCP, a registration needs the write right, and capability operations keep the capability invariant bundle. -/
def authorityTheorems : List Name := [
  ``SeLe4n.Kernel.SchedContext.PriorityManagement.setMCPriority_authority_bounded,
  ``SeLe4n.Kernel.SchedContext.PriorityManagement.setPriority_authority_bounded,
  ``SeLe4n.Kernel.SchedContext.PriorityManagement.validatePriorityAuthority_ok_bounded,
  ``SeLe4n.Kernel.capabilityInvariantBundle_of_cdt_update,
  ``SeLe4n.Kernel.cdtShrinkingOps_preserve_acyclicity,
  ``SeLe4n.Kernel.cspaceLookupSlot_preserves_capabilityInvariantBundle,
  ``SeLe4n.Kernel.recordUnwrappedBadge_preserves_capabilityInvariantBundle,
  ``SeLe4n.Kernel.registerService_error_no_write_right,
  ``SeLe4n.Kernel.lifecycleAuthorityMonotonicity_holds,
  ``SeLe4n.Kernel.mintDerivedCap_rights_attenuated_with_badge_override,
  ``SeLe4n.Kernel.queueOwnership_respected_by_tcbSetSpace,
  ``SeLe4n.Kernel.retypeFromUntyped_authority_untyped,
  ``SeLe4n.Kernel.retypeFromUntyped_lookupSlotCap_authority,
  ``SeLe4n.Kernel.syscallLookupCap_illegalAuthority_of_resolved,
  ``SeLe4n.Kernel.endpointReplyCrossCoreDispatch_preserves_capabilityInvariantBundle]

/-- Address-space isolation: ASID reuse flushes, distinct ASIDs never share a translation, flushes restore TLB consistency, and a mapping is W^X. -/
def addressSpaceTheorems : List Name := [
  ``SeLe4n.Kernel.Architecture.AsidPool.allocate_reuse_requires_flush,
  ``SeLe4n.Kernel.Architecture.AsidPool.allocate_rollover_requires_flush,
  ``SeLe4n.Kernel.Architecture.VSpaceRoot_mapPage_wxCompliant,
  ``SeLe4n.Kernel.Architecture.adapterFlushTlbByAsidHw_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.adapterFlushTlbByAsid_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.adapterFlushTlbHw_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.adapterFlushTlbHw_safe,
  ``SeLe4n.Kernel.Architecture.adapterFlushTlb_restores_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.asidPoolUnique_allocate_fresh,
  ``SeLe4n.Kernel.Architecture.asidPoolUnique_free,
  ``SeLe4n.Kernel.Architecture.asidPoolUnique_preserved_by_allocate,
  ``SeLe4n.Kernel.Architecture.cross_asid_tlb_isolation,
  ``SeLe4n.Kernel.Architecture.pageTableUpdate_full_coherency_default,
  ``SeLe4n.Kernel.Architecture.sequential_modifications_then_flush_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.vspaceMapPageCheckedWithFlush_default_is_readOnly,
  ``SeLe4n.Kernel.Architecture.vspaceMapPageWithFlush_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.vspaceMapPage_then_flush_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.vspaceMapPage_wxCompliant_of_ok,
  ``SeLe4n.Kernel.Architecture.vspaceUnmapPageWithFlush_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.vspaceUnmapPage_fullFlush_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.vspaceUnmapPage_then_flush_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.wxInvariant_fourLayer_defense,
  ``SeLe4n.Kernel.Architecture.hwDescriptor_wxCompliant_bridge,
  ``SeLe4n.Kernel.Architecture.pageTableUnmap_preserves_tlbConsistent,
  ``SeLe4n.Kernel.Architecture.tlbConsistent_of_objects_eq]

/-- Observational atomicity: a cross-core operation under its declared lock footprint is invisible to an observer until it commits. -/
def atomicityTheorems : List Name := [
  ``SeLe4n.Kernel.endpointReplyOnCore_observer_atomic,
  ``SeLe4n.Kernel.notificationSignalOnCore_observer_atomic,
  ``SeLe4n.Kernel.notificationWaitOnCore_observer_atomic,
  ``SeLe4n.Kernel.notificationWaitOnCore_thread_observer_atomic,
  ``SeLe4n.Kernel.endpointReplyRecvOnCore_observer_atomic]

/-- Every entry, with the property it is listed under. -/
def securityTheorems : List (String × Name) :=
  (noninterferenceTheorems.map ("non-interference", ·)) ++
  (enforcementTheorems.map ("enforcement", ·)) ++
  (policyTheorems.map ("flow policy", ·)) ++
  (authorityTheorems.map ("authority", ·)) ++
  (addressSpaceTheorems.map ("address-space isolation", ·)) ++
  (atomicityTheorems.map ("observational atomicity", ·))

/-- The axioms a security theorem may rest on: Lean's own three. -/
def permittedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

run_cmd do
  let env ← getEnv
  let entries := securityTheorems
  if entries.isEmpty then
    throwError "security-theorem census: the registry is empty; the census would pass vacuously."
  let mut seen : NameSet := {}
  for (_, n) in entries do
    if seen.contains n then
      throwError "security-theorem census: `{n}` is listed twice."
    seen := seen.insert n
    let some ci := env.find? n
      | throwError "security-theorem census: `{n}` is not in the environment."
    unless TheoremLiveness.isTheoremInfo ci do
      throwError "security-theorem census: `{n}` is not a theorem."
  for (prop, n) in entries do
    let axs ← liftCoreM (collectAxioms n)
    for a in axs do
      unless permittedAxioms.contains a do
        throwError "security-theorem census: the {prop} theorem `{n}` rests on `{a}`, \
          which is not one of Lean's three axioms."
  logInfo s!"security-theorem census: {entries.length} theorems, each a theorem resting \
    on Lean's three axioms at most."

end SeLe4n.Testing.SecurityTheoremCensus
