/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Testing.ClaimSubject

/-!
# Every listed claim states its subject

A census or an inventory lists a theorem as a claim about something: an
operation, an entry point, a handler, a lock or a model function.  The claim is
only as good as its statement, and a statement can fail to mention the thing it
is listed as being about.  WS-SX SX50 found such theorems: per-operation
non-interference theorems whose statement takes the projection equality for an
arbitrary post-state, so no operation appears in it, and lock "pairing"
theorems whose statement is the generic synchronizes-with definition at a lock
location, with no lock operation in it.  Their names claimed more than their
types state.

This census checks, for every theorem the claim registries list — the security
census, the kernel-guarantee census, and every typed theorem inventory the SMP
phase manifest claims, with the assumption ledgers' anchor theorems — that its
**subject** is among the constants of its **type** (not its proof), with no
definition unfolded.

## Where the subject comes from

The code determines it wherever it can, and a hand-written subject is pinned
only where it cannot:

1. **The inventory category**, where the category names a constant
   (`LockPrimitiveCategory.subject?`: the lock's state, or happens-before).
2. **The theorem's name**, read the way Lean reads a name: the words of its
   last component, after the logical connectives Lean's naming grammar opens
   with (`mem`, `not`, `of`, …), are the subject word.  The longest `_`-joined
   run of words that Lean's own resolution finds from the theorem's namespace
   names the subject (`storeTcbIpcState_fromTcb_…`).  Failing that, the
   namespace itself when it is a constant (`RHTable.mem_insert` is about
   `RHTable`); failing that, every constant whose last component is the word
   (or the word capitalised, for a structure predicate), and every constant in
   the theorem's namespace whose name starts with it.  Any one of those in the
   type is the subject stated.
3. **A pin** (`pinnedSubjects`), for a name that puts its subject after a
   property word (`enforcementSoundness_cspaceCopyChecked`).  A pin names an
   operation or model function — never a `Prop`-valued predicate, which is the
   claim's property, not its subject — and a pin whose entry the code already
   derives is stale and fails.

A subject constant is a definition, inductive, constructor or opaque of the
project's own; a theorem never is, nor is machinery Lean generated.  A field
written by a structure update elaborates to the structure's constructor, so a
projection subject is stated when its constructor is.

## Fail closed

An entry with no subject — none derived and none pinned — fails.  An entry whose
subject is absent from its type fails unless the ledger (`unstatedSubjects`)
records it, with its class:

* `(a)` the statement quantifies over an arbitrary state the operation should
  produce;
* `(b)` the statement is an instance of a generic definition;
* `(c)` the listing describes a bound the statement does not state;
* `(d)` other — chiefly a statement that spells out the composition its name
  abbreviates, with no constant naming it.

The ledger only shrinks: an entry it names that now passes fails as stale, and
an entry is added only by a recorded decision.  Each class is owned by a row of
`docs/planning/SEL4_ABI_FIDELITY_PLAN.md`; the ledger's groups cite theirs.

Runs at elaboration: `lake build SeLe4n.Testing.ClaimSubjectCensus`, wired into
`scripts/test_tier1_build.sh` beside the other censuses.
-/

namespace SeLe4n.Testing.ClaimSubjectCensus

open Lean Elab Command Meta SeLe4n.Testing.ClaimSubject

/-- Hand-written subjects, for a name that puts its subject after a property
word.  Each pin names an operation or model function the statement mentions. -/
def pinnedSubjects : List (Name × Name) := [
  (``SeLe4n.CPtr.toNat_guardWord, ``SeLe4n.CPtr.guardWord),
  (``SeLe4n.Kernel.Architecture.foldlM_enqueueShootdown_preserves_ackBounded, ``SeLe4n.Kernel.Architecture.enqueueShootdown),
  (``SeLe4n.Kernel.Architecture.foldl_enqueueShootdownOrCoalesce_preserves_ackBounded, ``SeLe4n.Kernel.Architecture.enqueueShootdownOrCoalesce),
  (``SeLe4n.Kernel.Architecture.foldl_handleTlbShootdownReqOnCorePerCoreInWindow_preserves_ackBounded, ``SeLe4n.Kernel.Architecture.handleTlbShootdownReqOnCorePerCoreInWindow),
  (``SeLe4n.Kernel.Architecture.length_decodeLedger, ``SeLe4n.Kernel.Architecture.decodeLedger),
  (``SeLe4n.Kernel.Architecture.mem_pending_of_mem_drainShootdownsInWindow_fst, ``SeLe4n.Kernel.Architecture.drainShootdownsInWindow),
  (``SeLe4n.Kernel.Concurrency.rwLock_queued_admissionStepAfter_bounded_write, ``SeLe4n.Kernel.Concurrency.RwLockExecution.admissionStepAfter),
  (``SeLe4n.Kernel.Concurrency.rwLock_reader_admissionStepAfter_bounded, ``SeLe4n.Kernel.Concurrency.RwLockExecution.admissionStepAfter),
  (``SeLe4n.Kernel.RunQueue.queued_unlinkLinks, ``SeLe4n.Kernel.RunQueue.unlinkLinks),
  (``SeLe4n.Kernel.activeDomainOnCore_isInDomainSchedule_mem_of_smp, ``SeLe4n.Model.SchedulerState.activeDomainOnCore),
  (``SeLe4n.Kernel.enforcementSoundness_bindNotificationChecked, ``SeLe4n.Kernel.bindNotificationChecked),
  (``SeLe4n.Kernel.enforcementSoundness_cspaceCopyChecked, ``SeLe4n.Kernel.cspaceCopyChecked),
  (``SeLe4n.Kernel.enforcementSoundness_cspaceMintChecked, ``SeLe4n.Kernel.cspaceMintChecked),
  (``SeLe4n.Kernel.enforcementSoundness_endpointCallChecked, ``SeLe4n.Kernel.endpointCallChecked),
  (``SeLe4n.Kernel.enforcementSoundness_endpointReceiveDualChecked, ``SeLe4n.Kernel.endpointReceiveDualChecked),
  (``SeLe4n.Kernel.enforcementSoundness_endpointReplyChecked, ``SeLe4n.Kernel.endpointReplyChecked),
  (``SeLe4n.Kernel.enforcementSoundness_endpointReplyRecvChecked, ``SeLe4n.Kernel.endpointReplyRecvChecked),
  (``SeLe4n.Kernel.enforcementSoundness_endpointSendDualChecked, ``SeLe4n.Kernel.endpointSendDualChecked),
  (``SeLe4n.Kernel.enforcementSoundness_lookupServiceChecked, ``SeLe4n.Kernel.lookupServiceChecked),
  (``SeLe4n.Kernel.enforcementSoundness_notificationSignalChecked, ``SeLe4n.Kernel.notificationSignalChecked),
  (``SeLe4n.Kernel.enforcementSoundness_notificationWaitChecked, ``SeLe4n.Kernel.notificationWaitChecked),
  (``SeLe4n.Kernel.enforcement_sufficiency_bindNotification, ``SeLe4n.Kernel.bindNotification),
  (``SeLe4n.Kernel.enforcement_sufficiency_cspaceCopy, ``SeLe4n.Kernel.cspaceCopy),
  (``SeLe4n.Kernel.enforcement_sufficiency_cspaceMint, ``SeLe4n.Kernel.cspaceMintChecked),
  (``SeLe4n.Kernel.enforcement_sufficiency_cspaceMove, ``SeLe4n.Kernel.cspaceMove),
  (``SeLe4n.Kernel.enforcement_sufficiency_endpointReceiveDual, ``SeLe4n.Kernel.endpointReceiveDual),
  (``SeLe4n.Kernel.enforcement_sufficiency_endpointSendDual, ``SeLe4n.Kernel.endpointSendDualChecked),
  (``SeLe4n.Kernel.enforcement_sufficiency_lookupService, ``SeLe4n.Kernel.lookupServiceChecked),
  (``SeLe4n.Kernel.enforcement_sufficiency_notificationSignal, ``SeLe4n.Kernel.notificationSignal),
  (``SeLe4n.Kernel.enforcement_sufficiency_registerService, ``SeLe4n.Kernel.registerService),
  (``SeLe4n.Kernel.enforcement_sufficiency_revokeService, ``SeLe4n.Kernel.revokeServiceChecked),
  (``SeLe4n.Kernel.executingCore_mem_endpointCallWriteSet, ``SeLe4n.Kernel.endpointCallWriteSet),
  (``SeLe4n.Kernel.kernelWait_le_WCRT_lockSet_of_length_eq, ``SeLe4n.Kernel.WCRT_lockSet),
  (``SeLe4n.Kernel.lockSet_endpointReceive_capsInstall_write_mem, ``SeLe4n.Kernel.Concurrency.lockSet_endpointReceive),
  (``SeLe4n.Kernel.lockSet_replyRecv_capsInstall_write_mem, ``SeLe4n.Kernel.Concurrency.lockSet_replyRecv),
  (``SeLe4n.Kernel.pendingPhysicalWrites_write_preserves_projection, ``SeLe4n.Model.SystemState.physicalWrites),
  (``SeLe4n.Kernel.propagatePIP_preserves_projection, ``SeLe4n.Kernel.PriorityInheritance.propagatePriorityInheritance),
  (``SeLe4n.Kernel.revertPIP_preserves_projection, ``SeLe4n.Kernel.PriorityInheritance.revertPriorityInheritance),
  (``SeLe4n.Kernel.runQueue_insert_preserves_projection_at_high, ``SeLe4n.Kernel.RunQueue.insert),
  (``SeLe4n.Kernel.runQueue_remove_insert_preserves_projection_at_high, ``SeLe4n.Kernel.RunQueue.remove),
  (``SeLe4n.Kernel.runQueue_remove_preserves_projection_at_high, ``SeLe4n.Kernel.RunQueue.remove),
  (``SeLe4n.Kernel.severFrameBelow_mem_answeredReplyFrameBelow?, ``SeLe4n.Kernel.answeredReplyFrameBelow?),
  (``SeLe4n.Kernel.severFrameBelow_mem_cancelCutFrameBelow?, ``SeLe4n.Kernel.cancelCutFrameBelow?),
  (``SeLe4n.Kernel.severFrameBelow_mem_replyFrameBelow?, ``SeLe4n.Kernel.replyFrameBelow?),
  (``SeLe4n.Kernel.suspendDonationArm_eq_cancelDonationArmOnCore, ``SeLe4n.Kernel.cancelDonationArmOnCore),
  (``SeLe4n.Model.KernelObjectType.ofNat_toNat, ``SeLe4n.Model.KernelObjectType.toNat),
  (``SeLe4n.Model.SlotList.head_drop, ``SeLe4n.Model.SlotList.drop),
  (``SeLe4n.Model.ThreadFaultWords.kindCode_ne_zero, ``SeLe4n.Model.Fault.kindCode),
  (``SeLe4n.Platform.Boot.foldl_storeIdleThread_activeDomainOnCore, ``SeLe4n.Platform.Boot.storeIdleThread),
  (``SeLe4n.Platform.RPi5.rpi5Production_adapterAdvanceTimer_preserves, ``SeLe4n.Kernel.Architecture.adapterAdvanceTimer),
  (``SeLe4n.Platform.RPi5.rpi5Production_adapterContextSwitch_preserves, ``SeLe4n.Kernel.Architecture.adapterContextSwitch),
  (``SeLe4n.Platform.RPi5.rpi5Production_adapterWriteRegister_preserves, ``SeLe4n.Kernel.Architecture.adapterWriteRegister),
  (``SeLe4n.Platform.RPi5.rpi5Restrictive_adapterAdvanceTimer_preserves, ``SeLe4n.Kernel.Architecture.adapterAdvanceTimer),
  (``SeLe4n.Platform.RPi5.rpi5Restrictive_adapterContextSwitch_preserves, ``SeLe4n.Kernel.Architecture.adapterContextSwitch),
  (``SeLe4n.Platform.RPi5.rpi5Restrictive_adapterReadMemory_preserves, ``SeLe4n.Kernel.Architecture.adapterReadMemory),
  (``SeLe4n.Platform.RPi5.rpi5Restrictive_adapterWriteRegister_preserves, ``SeLe4n.Kernel.Architecture.adapterWriteRegister),
  (``SeLe4n.Platform.Sim.simRestrictive_adapterAdvanceTimer_preserves, ``SeLe4n.Kernel.Architecture.adapterAdvanceTimer),
  (``SeLe4n.Platform.Sim.simRestrictive_adapterReadMemory_preserves, ``SeLe4n.Kernel.Architecture.adapterReadMemory),
  (``SeLe4n.Platform.Sim.simRestrictive_adapterWriteRegister_preserves, ``SeLe4n.Kernel.Architecture.adapterWriteRegister),
  (``SeLe4n.Platform.Sim.simSubstantive_adapterAdvanceTimer_preserves, ``SeLe4n.Kernel.Architecture.adapterAdvanceTimer),
  (``SeLe4n.Platform.Sim.simSubstantive_adapterReadMemory_preserves, ``SeLe4n.Kernel.Architecture.adapterReadMemory),
  (``SeLe4n.Platform.Sim.simSubstantive_adapterWriteRegister_preserves, ``SeLe4n.Kernel.Architecture.adapterWriteRegister),
  (``SeLe4n.Platform.parseFdtHeader_fromDtbFull_ok, ``SeLe4n.Platform.DeviceTree.fromDtbFull),
  (``SeLe4n.Kernel.nonInterference_perCore_handleInterrupt, ``SeLe4n.Kernel.Architecture.handleInterrupt)]

/-- Class (a): named for an operation, stated over a post-state the operation should produce but the statement leaves arbitrary — a projection-equality hypothesis stands in for the operation's step.  WS-SX SX52 discharges the dispatch and entry hypotheses and restates these over the operation (D78, D80). -/
def operationOverArbitraryState : List (Name × String) := [
  (``SeLe4n.Kernel.endpointCallWithDonation_preserves_lowEquivalent, "(a)"),
  (``SeLe4n.Kernel.nonInterference_perCore_syscallDispatch, "(a)"),
  (``SeLe4n.Kernel.nonInterference_perCore_endpointCallWithDonation, "(a)"),
  (``SeLe4n.Kernel.nonInterference_perCore_endpointReplyWithReversion, "(a)"),
  (``SeLe4n.Kernel.nonInterference_perCore_handleInterrupt, "(a)")]

/-- Class (b): a lock-named statement that is an instance of the generic synchronizes-with definition at the lock's location, with no lock operation in it.  WS-SX SX53 proves the lock's real ordering guarantee and retires them (D80). -/
def genericDefinitionInstances : List (Name × String) := [
  (``SeLe4n.Kernel.Concurrency.rwLock_release_acquire_pairing_read, "(b)"),
  (``SeLe4n.Kernel.Concurrency.ticketLock_release_acquire_pairing, "(b)")]

/-- Class (d): a statement about a kernel entry's committed state that spells the composition out, with no constant naming it (the `…EntryState` and `…EntryCommitted` families and the settle-and-activate tail).  WS-SX SX54 gives each entry's committed state a definition and restates them over it. -/
def committedStateSpelledOut : List (Name × String) := [
  (``SeLe4n.Kernel.fpAccessEntryState_lendersStage, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryState_lendersStage, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_lendersStage, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryState_lendersStage, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_lendersStage, "(d)"),
  (``SeLe4n.Kernel.syscallDispatchEntryState_lendersStage, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_lendersStage, "(d)"),
  (``SeLe4n.Kernel.fpAccessEntryCommitted_eq, "(d)"),
  (``SeLe4n.Kernel.faultEntryCommitted_eq, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryCommitted_eq, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryState_preserves_blockedNotResident, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_preserves_blockedNotResident, "(d)"),
  (``SeLe4n.Kernel.fpAccessEntryState_preserves_blockedNotResident, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_preserves_blockedNotResident, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_preserves_blockedNotResident, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryState_preserves_blockedNotResident, "(d)"),
  (``SeLe4n.Kernel.settleThenActivateAt_currentNotResidentElsewhere, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_preserves_currentNotResidentElsewhere, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryState_preserves_currentNotResidentElsewhere, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_preserves_currentNotResidentElsewhere, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_preserves_currentNotResidentElsewhere, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryState_preserves_currentNotResidentElsewhere, "(d)"),
  (``SeLe4n.Kernel.fpAccessEntryState_preserves_currentNotResidentElsewhere, "(d)"),
  (``SeLe4n.Kernel.syscallDispatchEntryState_preserves_currentNotResidentElsewhere, "(d)"),
  (``SeLe4n.Kernel.syscallDispatchEntryState_preserves_yieldLinkedNotResident, "(d)"),
  (``SeLe4n.Kernel.syscallDispatchEntryState_preserves_refillsSound, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_preserves_refillsSound, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryState_preserves_refillsSound, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_preserves_refillsSound, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryState_preserves_refillsSound, "(d)"),
  (``SeLe4n.Kernel.fpAccessEntryState_preserves_refillsSound, "(d)"),
  (``SeLe4n.Kernel.syscallDispatchEntryState_preserves_yieldLinksAgree, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_preserves_yieldLinksAgree, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryState_preserves_yieldLinksAgree, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_preserves_yieldLinksAgree, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryState_preserves_yieldLinksAgree, "(d)"),
  (``SeLe4n.Kernel.fpAccessEntryState_preserves_yieldLinksAgree, "(d)"),
  (``SeLe4n.Kernel.syscallDispatchEntryState_preserves_notificationLinksAgree, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_preserves_notificationLinksAgree, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryState_preserves_notificationLinksAgree, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_preserves_notificationLinksAgree, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryState_preserves_notificationLinksAgree, "(d)"),
  (``SeLe4n.Kernel.fpAccessEntryState_preserves_notificationLinksAgree, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_runQueueEntryStage, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_preserves_refillsSound, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_preserves_yieldLinksAgree, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_preserves_notificationLinksAgree, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryState_preserves_contextMatchesCurrentOnCore, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_preserves_contextMatchesCurrentOnCore, "(d)"),
  (``SeLe4n.Kernel.fpAccessEntryState_preserves_contextMatchesCurrentOnCore, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_preserves_contextMatchesCurrentOnCore, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryState_preserves_contextMatchesCurrentOnCore, "(d)"),
  (``SeLe4n.Kernel.syscallDispatchEntryState_preserves_contextMatchesCurrentEveryCore, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryState_preserves_contextMatchesCurrentOffCore, "(d)"),
  (``SeLe4n.Kernel.fpAccessEntryState_preserves_contextMatchesCurrentOffCore, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_preserves_contextMatchesCurrentOffCore, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_preserves_contextMatchesCurrentOnCore, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_preserves_contextMatchesCurrentOffCore, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryState_preserves_contextMatchesCurrentOffCore, "(d)"),
  (``SeLe4n.Kernel.entryTailAt_holdsOnlyCurrentOn, "(d)"),
  (``SeLe4n.Kernel.entryTailAt_cleared_holdsOnlyCurrentOn, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_holdsOnlyCurrentOn, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryState_holdsOnlyCurrentOn, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_holdsOnlyCurrentOn, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_holdsOnlyCurrentOn, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryState_holdsOnlyCurrentOn, "(d)"),
  (``SeLe4n.Kernel.fpAccessEntryState_holdsOnlyCurrentOn, "(d)"),
  (``SeLe4n.Kernel.syscallDispatchEntryState_holdsOnlyCurrentOn, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_preserves_residentsHaveTcbs, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryState_preserves_residentsHaveTcbs, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_preserves_residentsHaveTcbs, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_preserves_residentsHaveTcbs, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryState_preserves_residentsHaveTcbs, "(d)"),
  (``SeLe4n.Kernel.fpAccessEntryState_preserves_residentsHaveTcbs, "(d)"),
  (``SeLe4n.Kernel.syscallDispatchEntryState_preserves_residentsHaveTcbs, "(d)"),
  (``SeLe4n.Kernel.syscallDispatchEntryState_preserves_blockedNotResident, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_preserves_contextMatchesCurrentOffCore, "(d)"),
  (``SeLe4n.Kernel.settleThenActivateOnCore_currentsRecordUnlinked, "(d)"),
  (``SeLe4n.Kernel.settleThenActivateAt_currentsRecordUnlinked, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_preserves_yieldLinkedNotResident, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryState_preserves_yieldLinkedNotResident, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_preserves_yieldLinkedNotResident, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_preserves_yieldLinkedNotResident, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryState_preserves_yieldLinkedNotResident, "(d)"),
  (``SeLe4n.Kernel.fpAccessEntryState_preserves_yieldLinkedNotResident, "(d)"),
  (``SeLe4n.Kernel.interruptEntryCommitted_eq, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_recordsStage, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryState_recordsStage, "(d)"),
  (``SeLe4n.Kernel.fpAccessEntryState_recordsStage, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_recordsStage, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_recordsStage, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryState_recordsStage, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_preserves_kernelRecordsSound, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryState_preserves_kernelRecordsSound, "(d)"),
  (``SeLe4n.Kernel.fpAccessEntryState_preserves_kernelRecordsSound, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_preserves_kernelRecordsSound, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_preserves_kernelRecordsSound, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryState_preserves_kernelRecordsSound, "(d)"),
  (``SeLe4n.Kernel.syscallDispatchEntryState_preserves_kernelRecordsSound, "(d)"),
  (``SeLe4n.Kernel.syscallDispatchEntryState_preserves_liveMappingsRecorded, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_mappingStage, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_mappingStage, "(d)"),
  (``SeLe4n.Kernel.syscallDispatchEntryState_preserves_bookkeepingAgrees, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_preserves_bookkeepingAgrees, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryState_preserves_bookkeepingAgrees, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_preserves_bookkeepingAgrees, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_preserves_bookkeepingAgrees, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryState_preserves_bookkeepingAgrees, "(d)"),
  (``SeLe4n.Kernel.fpAccessEntryState_preserves_bookkeepingAgrees, "(d)"),
  (``SeLe4n.Kernel.interruptEntryState_queueLabelsStage, "(d)"),
  (``SeLe4n.Kernel.faultEntryState_queueLabelsStage, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntryState_queueLabelsStage, "(d)"),
  (``SeLe4n.Kernel.syscallDispatchEntryState_queueLabelsStage, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryState_queueLabelsStage, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryState_queueLabelsStage, "(d)"),
  (``SeLe4n.Kernel.fpAccessEntryState_queueLabelsStage, "(d)")]

/-- Class (d): lock theorems whose statement does not mention the lock their name gives.  WS-SX SX53 restates them. -/
def lockStatementsUnstated : List (Name × String) := [
  (``SeLe4n.Kernel.Concurrency.lockSetTransitions_within_bound, "(d)"),
  (``SeLe4n.Kernel.Concurrency.ladder_of_2pl_and_order, "(d)"),
  (``SeLe4n.Kernel.Concurrency.boundedWait_under_2pl, "(d)"),
  (``SeLe4n.Kernel.Concurrency.lockOrder_strict, "(d)"),
  (``SeLe4n.Kernel.Concurrency.lockOrder_strict_classes, "(d)"),
  (``SeLe4n.Kernel.Concurrency.deadlockFreedom_under_2pl_and_ordering, "(d)"),
  (``SeLe4n.Kernel.Concurrency.conflictWaitGraph_acyclic_under_2pl, "(d)"),
  (``SeLe4n.Kernel.Concurrency.walkAndAcquire_path_ascending_in_ObjId_if_terminated, "(d)"),
  (``SeLe4n.Kernel.Concurrency.walkAndAcquire_total, "(d)"),
  (``SeLe4n.Kernel.Concurrency.walkAndAcquire_terminated_followsChain, "(d)"),
  (``SeLe4n.Kernel.Concurrency.walkAndAcquire_terminated_satisfies_path_structure, "(d)"),
  (``SeLe4n.Kernel.Concurrency.dynamic_chain_no_mutual_wait, "(d)"),
  (``SeLe4n.Kernel.Concurrency.withLockSet_satisfies_strict_2PL, "(d)"),
  (``SeLe4n.Kernel.Concurrency.lockSetForSyscall_replyRecv_delegated_covers_server, "(d)"),
  (``SeLe4n.Kernel.Concurrency.vspaceMap_capabilityOps_share_serialization, "(d)"),
  (``SeLe4n.Kernel.Concurrency.capabilityOps_footprints_share_serialization, "(d)"),
  (``SeLe4n.Kernel.Concurrency.capsCarryingIpcArms_footprints_share_serialization, "(d)"),
  (``SeLe4n.Kernel.Concurrency.queued_writer_admission_requires_empty_state, "(d)"),
  (``SeLe4n.Kernel.Concurrency.stutter_no_mode_store, "(d)"),
  (``SeLe4n.Kernel.Concurrency.queuedRwLock_refines_rwLockSpec, "(d)"),
  (``SeLe4n.Kernel.Concurrency.queuedRwLock_admits_in_spec_order, "(d)"),
  (``SeLe4n.Kernel.Concurrency.releaseBudgetTicks_rpi5_phase_witness, "(d)"),
  (``SeLe4n.Kernel.Concurrency.promote_readers_empty_writer_head, "(d)"),
  (``SeLe4n.Kernel.Concurrency.writer_at_head_admitted_by_writer_release, "(d)"),
  (``SeLe4n.Kernel.Concurrency.rwLock_reader_liveness, "(d)"),
  (``SeLe4n.Kernel.Concurrency.rust_rwLock_refines_lean_honest, "(d)"),
  (``SeLe4n.Kernel.Concurrency.disjointField_actionsCommute, "(d)"),
  (``SeLe4n.Kernel.Concurrency.singleCore_proof_preservation, "(d)"),
  (``SeLe4n.Kernel.Concurrency.serializability_under_2pl_obs, "(d)"),
  (``SeLe4n.Kernel.Concurrency.strictly_2pl_preserved, "(d)"),
  (``SeLe4n.Kernel.Concurrency.conflictGraph_acyclic, "(d)"),
  (``SeLe4n.Kernel.Concurrency.serializability_under_2pl, "(d)"),
  (``SeLe4n.Kernel.Concurrency.serializability_under_2pl_exists, "(d)"),
  (``SeLe4n.Kernel.Concurrency.serializability_of_readOnly_schedule, "(d)"),
  (``SeLe4n.Kernel.Concurrency.commitSorted_respects_conflictPrecedes, "(d)"),
  (``SeLe4n.Kernel.Concurrency.commitSorted_respects_conflictOrder, "(d)"),
  (``SeLe4n.Kernel.Concurrency.serializability_under_2pl_of_conflicts_ordered, "(d)"),
  (``SeLe4n.Kernel.Concurrency.rust_ticketLock_refines_lean, "(d)")]

/-- Class (d): a statement that does not mention the operation or function its name gives — the name abbreviates it, or the statement is about a neighbouring definition.  WS-SX SX54 restates or renames each. -/
def otherStatementsUnstated : List (Name × String) := [
  (``SeLe4n.Kernel.dispatchWithCapChecked_layer2_decode_pure, "(d)"),
  (``SeLe4n.Kernel.checkedDispatch_reply_flow_denied_collapses, "(d)"),
  (``SeLe4n.Kernel.checkedDispatch_receive_flow_denied, "(d)"),
  (``SeLe4n.Kernel.checkedDispatch_receive_flow_denied_of_receiverAbove, "(d)"),
  (``SeLe4n.Kernel.checkedDispatch_replyRecv_recv_flow_denied, "(d)"),
  (``SeLe4n.Kernel.dispatchWithCapChecked_wildcard_unreachable, "(d)"),
  (``SeLe4n.Kernel.Architecture.pageTableUpdate_icache_coherent_under_sequence, "(d)"),
  (``SeLe4n.Kernel.Architecture.IpcBufferValidation.ipcBuffer_within_page, "(d)"),
  (``SeLe4n.Kernel.Architecture.hwDescriptor_wxCompliant_bridge, "(d)"),
  (``SeLe4n.Kernel.Architecture.pageTableWalk_depth_bound, "(d)"),
  (``SeLe4n.Kernel.Architecture.RegisterDecode.decodeMsgRegs_length, "(d)"),
  (``SeLe4n.Kernel.Architecture.kernelErrorFitsLabel, "(d)"),
  (``SeLe4n.Kernel.Architecture.returnFrame_message_window, "(d)"),
  (``SeLe4n.Kernel.Architecture.pageTableUpdate_full_coherency_default, "(d)"),
  (``SeLe4n.Kernel.Architecture.vaddrFlush_after_asidFlush_no_asid_entries, "(d)"),
  (``SeLe4n.Kernel.Architecture.cross_asid_tlb_isolation, "(d)"),
  (``SeLe4n.Kernel.Architecture.hardwareFlushAll_equiv_modelFlush, "(d)"),
  (``SeLe4n.Kernel.Architecture.hardwareFlushByAsid_equiv_modelFlush, "(d)"),
  (``SeLe4n.Kernel.Architecture.hardwareFlushByVAddr_equiv_modelFlush, "(d)"),
  (``SeLe4n.Kernel.Architecture.checkedMapWrappers_reject_unaligned, "(d)"),
  (``SeLe4n.Kernel.Architecture.vspaceProperty_transfer, "(d)"),
  (``SeLe4n.Kernel.Architecture.wxInvariant_fourLayer_defense, "(d)"),
  (``SeLe4n.Kernel.retireFinalObject_target_taint_empty, "(d)"),
  (``SeLe4n.Kernel.slots_foldl_and_false, "(d)"),
  (``SeLe4n.Kernel.slots_foldl_preserves_of_and, "(d)"),
  (``SeLe4n.Kernel.cdtPredicates_through_reply_path, "(d)"),
  (``SeLe4n.Kernel.cdtShrinkingOps_preserve_acyclicity, "(d)"),
  (``SeLe4n.Kernel.Concurrency.smpPhaseTheoremManifest_covers, "(d)"),
  (``SeLe4n.Kernel.predicateFramedByDisjointWrites, "(d)"),
  (``SeLe4n.Kernel.collectQueueMembers_fuel_sufficiency_documented, "(d)"),
  (``SeLe4n.Kernel.collectQueueMembers_length_bounded, "(d)"),
  (``SeLe4n.Kernel.sharingPair1_objects_frame, "(d)"),
  (``SeLe4n.Kernel.sharingPair23_objects_frame, "(d)"),
  (``SeLe4n.Kernel.schedule_preserves_schedContextPredicates, "(d)"),
  (``SeLe4n.Kernel.unknownSyscallEntry_sgis_eq_raised, "(d)"),
  (``SeLe4n.Kernel.syscallCapFault_not_dispatchable, "(d)"),
  (``SeLe4n.Kernel.faultEntry_sgis_eq_raised, "(d)"),
  (``SeLe4n.Kernel.cancelSuspendDonation_ipcInvariantStage, "(d)"),
  (``SeLe4n.Kernel.cancelSuspendDonation_threadPlacedOnSomeCore, "(d)"),
  (``SeLe4n.Kernel.endpointReply_donation_chain_length_bounded, "(d)"),
  (``SeLe4n.Kernel.endpointReplyRecvOnCore_replenishQueueOnCore_of_no_donation, "(d)"),
  (``SeLe4n.Kernel.donation_perCore_consistent, "(d)"),
  (``SeLe4n.Kernel.queueRemove_predecessor_exists, "(d)"),
  (``SeLe4n.Kernel.queueRemove_successor_exists, "(d)"),
  (``SeLe4n.Kernel.FinaliseBindingShrink.unstackWrite, "(d)"),
  (``SeLe4n.Kernel.donationChain_no_extension, "(d)"),
  (``SeLe4n.Kernel.notificationBindingReciprocal.codes_of_single_write, "(d)"),
  (``SeLe4n.Kernel.passiveServerHoldsDonatedContext_onCore, "(d)"),
  (``SeLe4n.Kernel.middleRemoval_atCallDepthThree_severs, "(d)"),
  (``SeLe4n.Kernel.notificationWake_pendingMessage_was_none, "(d)"),
  (``SeLe4n.Kernel.endpointQueueLinksOnlyBlocked.queuePrev_none, "(d)"),
  (``SeLe4n.Kernel.notificationWait_runtime_check_implies_not_queued, "(d)"),
  (``SeLe4n.Kernel.receiveCompletion_signalDonationContext?_eq, "(d)"),
  (``SeLe4n.Kernel.completeSignalArm_consumed_waitCompletionContext?_eq, "(d)"),
  (``SeLe4n.Kernel.replyCancelTail_ntfnContextsAgree, "(d)"),
  (``SeLe4n.Kernel.replyDelivery_tcb_frame, "(d)"),
  (``SeLe4n.Kernel.endpointQueuePopHead_sender_exists, "(d)"),
  (``SeLe4n.Kernel.endpointReceiveDual_sender_exists, "(d)"),
  (``SeLe4n.Kernel.endpointQueuePopHead_link_safe, "(d)"),
  (``SeLe4n.Kernel.chainArchivedVerdict_names_iff, "(d)"),
  (``SeLe4n.Kernel.chainArchivedVerdict_denied_for_non_monitor, "(d)"),
  (``SeLe4n.Kernel.enforcementBridge_to_NonInterferenceStep, "(d)"),
  (``SeLe4n.Kernel.kernelTransition_preserves_ifConfigInvariant, "(d)"),
  (``SeLe4n.Kernel.checkedDispatch_flowDenied_preserves_state, "(d)"),
  (``SeLe4n.Kernel.taintPerKeyStore_blocks_fineLockDiscipline, "(d)"),
  (``SeLe4n.Kernel.donationHolderHigh_of_donorHigh, "(d)"),
  (``SeLe4n.Kernel.blockedSenderEndpointObjectHigh, "(d)"),
  (``SeLe4n.Kernel.donationFlowFromBlockedDonor, "(d)"),
  (``SeLe4n.Kernel.compose_preservesLowEquivalence, "(d)"),
  (``SeLe4n.Kernel.errorAction_preserves_lowEquiv, "(d)"),
  (``SeLe4n.Kernel.syscallNI_coverage_witness, "(d)"),
  (``SeLe4n.Kernel.niStepCoverage_operational, "(d)"),
  (``SeLe4n.Kernel.niStepCoverage_injective, "(d)"),
  (``SeLe4n.Kernel.composedNonInterference_trace, "(d)"),
  (``SeLe4n.Kernel.composedNI_withSwitchDomain, "(d)"),
  (``SeLe4n.Kernel.composedNI_two_steps, "(d)"),
  (``SeLe4n.Kernel.endpointObjectHigh_of_admittedReceiverHigh, "(d)"),
  (``SeLe4n.Kernel.resumeThread_frame_insert, "(d)"),
  (``SeLe4n.Kernel.bindTail_lowEquivalent_pair, "(d)"),
  (``SeLe4n.Kernel.endpointAdmissionUniform, "(d)"),
  (``SeLe4n.Kernel.endpointAdmissionRefusesMixedLabels, "(d)"),
  (``SeLe4n.Kernel.acceptedCovertChannel_scheduling, "(d)"),
  (``SeLe4n.Kernel.schedulingCovertChannel_bounded_width, "(d)"),
  (``SeLe4n.Kernel.taintWordsSaturate_over_approximates, "(d)"),
  (``SeLe4n.Kernel.RecordsFrame.erasure_links, "(d)"),
  (``SeLe4n.Kernel.RecordsStep.rootViews_of_kindPreservingWrite, "(d)"),
  (``SeLe4n.Kernel.RecordsStep.rootViews_of_mappingFactsKept, "(d)"),
  (``SeLe4n.Kernel.untypedRetypeOfChecked_heapRefused, "(d)"),
  (``SeLe4n.Kernel.untypedRetypeWindow_admitsEveryCarve, "(d)"),
  (``SeLe4n.Kernel.notificationLabelsAgree.tcb_entry, "(d)"),
  (``SeLe4n.Kernel.RadixTree.foldl_countSome_eq, "(d)"),
  (``SeLe4n.Kernel.RadixTree.collectEntries_keys_ge, "(d)"),
  (``SeLe4n.Kernel.RadixTree.collectEntries_noDup, "(d)"),
  (``SeLe4n.Kernel.replyRecvEntryRefusalStep_self, "(d)"),
  (``SeLe4n.Kernel.RobinHood.RHTable.mk_invExtK, "(d)"),
  (``SeLe4n.Kernel.RobinHood.cnode_capacity_always_ge4, "(d)"),
  (``SeLe4n.Kernel.RobinHood.RHTable_BEq_requires_lawfulBEq_of_value, "(d)"),
  (``SeLe4n.Kernel.SchedContextOps.schedContextBind_output_bidirectional, "(d)"),
  (``SeLe4n.Kernel.SchedContextOps.schedContextUnbind_output_cleared, "(d)"),
  (``SeLe4n.Kernel.SchedContextOps.schedContextConfigure_admission_excludes_eq, "(d)"),
  (``SeLe4n.Kernel.SchedContextOps.bindPlacesParkedThread_budget_eq_hasSufficientBudget, "(d)"),
  (``SeLe4n.Kernel.SchedContextOps.bindWrites_runQueueRefined, "(d)"),
  (``SeLe4n.Kernel.idleThread_priority_zero, "(d)"),
  (``SeLe4n.Kernel.objects_frame_preserves_runQueueSafetyOnCore, "(d)"),
  (``SeLe4n.Kernel.crossSubsystemInvariant_smp_dominates_structural, "(d)"),
  (``SeLe4n.Kernel.Liveness.selectedAt_implies_not_in_runQueue, "(d)"),
  (``SeLe4n.Kernel.Liveness.countHigherOrEqualOnCore_empty, "(d)"),
  (``SeLe4n.Kernel.Liveness.wcrtBound_stable_domain_schedule, "(d)"),
  (``SeLe4n.Kernel.schedContextMigration_consistent_of_bindingConsistent, "(d)"),
  (``SeLe4n.Kernel.schedContextReplMigration_consistent, "(d)"),
  (``SeLe4n.Kernel.schedContextMigration_consistent, "(d)"),
  (``SeLe4n.Kernel.advanceDomainOnCore_cyclic, "(d)"),
  (``SeLe4n.Kernel.advanceDomainOnCore_cyclic_of_inBounds, "(d)"),
  (``SeLe4n.Kernel.advanceDomainOnCore_cyclic_activeDomain, "(d)"),
  (``SeLe4n.Kernel.cbsReplenish_can_wake_remote_core, "(d)"),
  (``SeLe4n.Kernel.rescheduleSgi_lowest_intid, "(d)"),
  (``SeLe4n.Kernel.wakeThread_target_admits_thread, "(d)"),
  (``SeLe4n.Kernel.rpi5OtherCoreCount, "(d)"),
  (``SeLe4n.Kernel.wcrt_bound_rpi5_smp, "(d)"),
  (``SeLe4n.Kernel.wcrt_smp_bound_rpi5, "(d)"),
  (``SeLe4n.Kernel.wcrt_op_bounded_of_size, "(d)"),
  (``SeLe4n.Kernel.wcrt_chooseThreadOnCore_eq, "(d)"),
  (``SeLe4n.Kernel.wcrt_chooseThreadOnCore_bounded, "(d)"),
  (``SeLe4n.Kernel.wcrt_switchToThreadOnCore_eq, "(d)"),
  (``SeLe4n.Kernel.wcrt_switchToThreadOnCore_bounded, "(d)"),
  (``SeLe4n.Kernel.wcrt_wakeThread_eq, "(d)"),
  (``SeLe4n.Kernel.wcrt_wakeThread_bounded, "(d)"),
  (``SeLe4n.Kernel.wcrt_timerTickOnCore_eq, "(d)"),
  (``SeLe4n.Kernel.wcrt_timerTickOnCore_bounded, "(d)"),
  (``SeLe4n.Kernel.wcrt_replenishOnCore_eq, "(d)"),
  (``SeLe4n.Kernel.wcrt_replenishOnCore_bounded, "(d)"),
  (``SeLe4n.Kernel.wcrt_advanceDomainOnCore_bounded, "(d)"),
  (``SeLe4n.Kernel.wcrt_handleRescheduleSgiOnCore_bounded, "(d)"),
  (``SeLe4n.Kernel.wcrt_timerTickOnCoreComplete_bounded, "(d)"),
  (``SeLe4n.Kernel.schedulerNoStall_smp, "(d)"),
  (``SeLe4n.Kernel.boundedKernelWait_smp, "(d)"),
  (``SeLe4n.Kernel.thread_eventually_scheduled_onCore, "(d)"),
  (``SeLe4n.Kernel.thread_eventually_scheduled_within_smp_bound, "(d)"),
  (``SeLe4n.Kernel.no_starvation_under_smp, "(d)"),
  (``SeLe4n.Kernel.r5_latency_within_smp_bound, "(d)"),
  (``SeLe4n.Kernel.saveOutgoingContext_always_succeeds_under_currentThreadValid, "(d)"),
  (``SeLe4n.Kernel.PriorityInheritance.sliceBody_mono, "(d)"),
  (``SeLe4n.Kernel.PriorityInheritance.blockingGraphOnCore_consistent, "(d)"),
  (``SeLe4n.Kernel.PriorityInheritance.priorityInheritance_perCore_witness, "(d)"),
  (``SeLe4n.Kernel.PriorityInheritance.priorityInheritance_perCore_witness_full, "(d)"),
  (``SeLe4n.Kernel.RunQueue.foldl_insert_get_key, "(d)"),
  (``SeLe4n.Kernel.vacatedCore_next_syscall_rejected, "(d)"),
  (``SeLe4n.Kernel.syscallEntrySpill_contextMatchesCurrentOnCore, "(d)"),
  (``SeLe4n.Kernel.perCoreTimerTickEntryTail_coversWrites, "(d)"),
  (``SeLe4n.Kernel.perCoreRescheduleEntryTail_coversWrites, "(d)"),
  (``SeLe4n.Kernel.interruptEntryTail_coversWrites, "(d)"),
  (``SeLe4n.Kernel.replyRecvDonationContext_superset, "(d)"),
  (``SeLe4n.Model.CapDerivationTree.foldl_insert_contains, "(d)"),
  (``SeLe4n.Model.CapDerivationTree.sync_after_extend, "(d)"),
  (``SeLe4n.Model.CapDerivationTree.descendantsOf_fuel_bound, "(d)"),
  (``SeLe4n.Model.AccessRightSet.mem_bit_bounded, "(d)"),
  (``SeLe4n.Model.SystemState.kindPreservingWrite.present, "(d)"),
  (``SeLe4n.Platform.Boot.installIrqNodes_interfaceRegistry, "(d)"),
  (``SeLe4n.Platform.Boot.installIrqNodes_threadStateConsistent, "(d)"),
  (``SeLe4n.Platform.Boot.installRootServer_slotCapAt_of_some, "(d)"),
  (``SeLe4n.Platform.Boot.installRootServer_interfaceRegistry, "(d)"),
  (``SeLe4n.Platform.Boot.installRootServer_threadStateConsistent, "(d)"),
  (``SeLe4n.Platform.Boot.wellFormedDiagnostic_reports_a_fault, "(d)"),
  (``SeLe4n.Platform.Boot.installBootVSpaceRoot_asidTable_lookup, "(d)"),
  (``SeLe4n.Platform.Boot.bootToRuntime_invariantBridge_empty, "(d)"),
  (``SeLe4n.Platform.extractPeripheralsWalk_zero_fuel, "(d)"),
  (``SeLe4n.Platform.extractPeripherals_fuel_sufficient_for_BCM2712, "(d)"),
  (``SeLe4n.Platform.FFI.bootAndInitialisePlatform_checked_declaredCoreCount, "(d)"),
  (``SeLe4n.Platform.FFI.bootAndInitialisePlatform_checked_interruptLineCount, "(d)"),
  (``SeLe4n.Platform.FFI.bootAndInitialisePlatform_rpi5_all_cores, "(d)"),
  (``SeLe4n.Platform.FFI.bootAndInitialiseRPi5_bound_config, "(d)"),
  (``SeLe4n.Platform.FFI.bootAndInitialiseRPi5_bound_config_mem_family, "(d)"),
  (``SeLe4n.Platform.FFI.bootAndInitialiseRPi5_bound_config_canonical, "(d)"),
  (``SeLe4n.Platform.FFI.bootAndInitialiseRPi5_bound_config_declaredCoreCount, "(d)"),
  (``SeLe4n.Platform.FFI.bootAndInitialiseRPi5_bound_config_interruptLineCount, "(d)"),
  (``SeLe4n.Platform.FFI.blockingArm_returns_no_frame, "(d)"),
  (``SeLe4n.Platform.FFI.syscallDispatchFromAbi_resumes_frame, "(d)"),
  (``SeLe4n.Platform.QemuVirt.qemuVirtRegionMap_layout, "(d)"),
  (``SeLe4n.Platform.QemuVirt.qemuVirtExerciserRootServer_layout, "(d)"),
  (``SeLe4n.Platform.QemuVirt.kernelMain_installs_invariantBundle, "(d)"),
  (``SeLe4n.Platform.RPi5.rpi5VariantFor_origin_not_ram, "(d)"),
  (``SeLe4n.Platform.RPi5.rpi5VariantFor_kernel_extent_not_ram, "(d)"),
  (``SeLe4n.Platform.RPi5.kernelMain_installs_invariantBundle, "(d)"),
  (``SeLe4n.Platform.RPi5.memoryRead_idempotent_nonMmio, "(d)"),
  (``SeLe4n.Platform.RPi5.dsb_isb_guarantees_tlb_visibility, "(d)"),
  (``SeLe4n.Platform.RPi5.dmb_guarantees_mmio_ordering, "(d)"),
  (``SeLe4n.Platform.RPi5.dsb_guarantees_mmio_completion, "(d)"),
  (``SeLe4n.Platform.RPi5.mmioAccess_ram_kind_disjoint, "(d)"),
  (``SeLe4n.HashSet_contains_insert_iff, "(d)")]

/-- The listed claims whose statement does not state their subject, with the
class each falls in.  Shrinks only: an entry that comes to state its subject
fails as stale, and an entry is added only by a recorded decision. -/
def unstatedSubjects : List (Name × String) :=
  operationOverArbitraryState ++ genericDefinitionInstances ++ committedStateSpelledOut ++
    lockStatementsUnstated ++ otherStatementsUnstated

run_cmd liftTermElabM do
  let (failures, claims, definitions) ← censusFailures pinnedSubjects unstatedSubjects
  unless failures.isEmpty do
    throwError "claim-subject census: {failures.size} failures\n{"\n".intercalate failures.toList}"
  logInfo s!"claim-subject census: {claims} listed claims, each stating its subject \
    ({pinnedSubjects.length} through a pin) or in the ledger with its class \
    ({unstatedSubjects.length}); {definitions} inventory entries are definitions, not claims."

end SeLe4n.Testing.ClaimSubjectCensus
