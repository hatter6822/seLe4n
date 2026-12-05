-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Platform.Boot
import SeLe4n.Platform.Boot.CapabilityLinks
import SeLe4n.Platform.Boot.IrqNodes
import SeLe4n.Platform.Boot.RootServer
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement

/-!
# WS-BP BP7.11 — the boot starts its designated threads

The checked, idle-storing boot (`bootFromPlatformCheckedWithIdleThreadsFor`)
installs every configured thread `.Inactive` and queues nothing (each declared
core's idle thread is stored, never queued), so until this stage no deployment
thread ever ran:
nothing held a capability to either initial thread's TCB outside that thread's
own CSpace, and nothing resumed it.  This module is the stage after the idle
store that **starts** the threads a configuration names
(`PlatformConfig.initialThreads`) — each through the kernel model's own start
(`Kernel.startInitialThreadOnCore`), so it is `.Ready` and queued on its home
core, and each core's first scheduling point dispatches it; idle runs only
when its core's queue is empty.  A platform binding names the threads its hardware boot starts
(`Platform.FFI.bindPlatformConfig`): the labeling's two separation witnesses,
one per domain, so the witnesses the labeling guard is decided on are threads
that run.

Three things it establishes, each over the stage rather than one config:

* **it refuses rather than skips** — a named thread the boot cannot start
  (absent, not `.Inactive`, already queued, a zero time slice, an inherited
  boost) refuses the boot, and a thread named twice is refused at its second
  occurrence;
* **the bundle** — the started state is of boot shape
  (`bootStartShape`), so the proof-layer bundle and the frozen bundle hold of
  it by the same argument as the idle boot's, and of the drained state every
  boot entry installs (`bootToRuntime_invariantBridge_installed`);
* **the classification** — the full thread-state classification survives every
  start (`Kernel.startInitialThreadOnCore_preserves_threadStateConsistent`), and
  every named thread is queued and stored `.Ready`
  (`startInitialThreads_ok_started`).

With no named thread the stage is the identity
(`bootFromPlatformCheckedStartedFor_of_nil`), so every theorem about the idle
boot is a theorem about the started boot of a configuration that names none.
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Concurrency (bootCoreId)

-- ============================================================================
-- §1  The stage
-- ============================================================================

/-- **WS-BP BP7.11**: start `tid` on a boot `IntermediateState` — the kernel
model's start on the state, and its four structural witnesses carried by that
operation's own preservation theorems (the shape `storeIdleThread` takes). -/
def startInitialThread (ist : IntermediateState) (tid : SeLe4n.ThreadId) :
    IntermediateState where
  state := startInitialThreadOnCore ist.state tid
  hAllTables := startInitialThreadOnCore_preserves_allTablesInvExtK ist.state tid ist.hAllTables
  hPerObjectSlots := startInitialThreadOnCore_preserves_perObjectSlotsInvariant ist.state tid
    ist.hAllTables.objects.1 ist.hPerObjectSlots
  hPerObjectMappings := startInitialThreadOnCore_preserves_perObjectMappingsInvariant ist.state tid
    ist.hAllTables.objects.1 ist.hPerObjectMappings
  hLifecycleConsistent := startInitialThreadOnCore_preserves_bookkeepingAgreesUnbounded
    ist.state tid ist.hAllTables.objects.1 ist.hLifecycleConsistent

/-- **WS-BP BP7.11** (the derivation, pinned): the boot's start *is* the kernel
model's, on the intermediate state's `state`. -/
theorem startInitialThread_state (ist : IntermediateState) (tid : SeLe4n.ThreadId) :
    (startInitialThread ist tid).state = startInitialThreadOnCore ist.state tid := rfl

/-- **WS-BP BP7.11**: the boot error for a named thread the boot cannot start. -/
def unstartableInitialThreadBootError : String :=
  "boot: a designated initial thread is not a stored, inactive, unqueued thread " ++
  "with a positive time slice and no inherited boost (WS-BP BP7.11)"

/-- **WS-BP BP7.11**: start each named thread in order, refusing the boot at the
first that `initialThreadStartable` does not admit. -/
def startInitialThreads : List SeLe4n.ThreadId → IntermediateState →
    Except String IntermediateState
  | [], ist => .ok ist
  | tid :: rest, ist =>
      if initialThreadStartable ist.state tid then
        startInitialThreads rest (startInitialThread ist tid)
      else
        .error unstartableInitialThreadBootError

/-- **WS-BP BP7.11**: the boot's started stage over a declared core list — the
idle-storing boot, then the configuration's named threads started, then
(WS-ZA ZA5.4) the configuration's capabilities linked into the derivation tree
(`linkBootCapabilities`), with (WS-ZA ZA6.32) the board's interrupt nodes
installed before the linking (`installIrqNodes`, seL4's `init_irqs` creating
`intStateIRQNode`), at ids no configured object holds (`irqNodeIdsReserved`, a
`wellFormed` conjunct; `bootFromPlatformCheckedStartedFor_irqNodesFresh`), and
(WS-SX SX5.3) the root task's IPC buffer built after them (`installRootServer`,
seL4's `create_ipcbuf_frame_cap` and `create_it_pt_cap`). -/
def bootFromPlatformCheckedStartedFor
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig) :
    Except String IntermediateState :=
  (bootFromPlatformCheckedWithIdleThreadsFor cores config).bind fun base =>
    (startInitialThreads config.initialThreads base).map fun started =>
      linkBootCapabilities config
        (installRootServer config (installIrqNodes (irqNodeLineCount config) started))

-- ============================================================================
-- §2  The stage's shape
-- ============================================================================

/-- **WS-BP BP7.11**: a property every start keeps is a property of the stage. -/
theorem startInitialThreads_induct (P : IntermediateState → Prop)
    (hStep : ∀ ist tid, initialThreadStartable ist.state tid = true → P ist →
      P (startInitialThread ist tid)) :
    ∀ (L : List SeLe4n.ThreadId) (ist ist' : IntermediateState),
      startInitialThreads L ist = .ok ist' → P ist → P ist' := by
  intro L
  induction L with
  | nil => intro ist ist' h hP; cases h; exact hP
  | cons tid rest ih =>
    intro ist ist' h hP
    unfold startInitialThreads at h
    split at h
    · exact ih _ _ h (hStep ist tid (by assumption) hP)
    · cases h

/-- **WS-BP BP7.11**: with no named thread the stage is the idle boot with the
interrupt nodes installed and its capabilities linked. -/
theorem bootFromPlatformCheckedStartedFor_of_nil
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (h : config.initialThreads = []) :
    bootFromPlatformCheckedStartedFor cores config =
      (bootFromPlatformCheckedWithIdleThreadsFor cores config).map fun base =>
        linkBootCapabilities config
          (installRootServer config (installIrqNodes (irqNodeLineCount config) base)) := by
  unfold bootFromPlatformCheckedStartedFor
  rw [h]
  cases bootFromPlatformCheckedWithIdleThreadsFor cores config <;> rfl

/-- **WS-BP BP7.11**: the stage rejects everything the checked boot rejects. -/
theorem bootFromPlatformCheckedStartedFor_rejects_invalid
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig) (e : String)
    (h : bootFromPlatformChecked config = .error e) :
    bootFromPlatformCheckedStartedFor cores config = .error e := by
  unfold bootFromPlatformCheckedStartedFor
  rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config e h]
  rfl

/-- **WS-BP BP7.11**: after a successful idle boot, the stage is the starts, the
node install and the linking — stated over variables, so a concrete
configuration rewrites with it instead of unfolding the bind against its own
boot state. -/
theorem bootFromPlatformCheckedStartedFor_of_idle
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (base : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok base) :
    bootFromPlatformCheckedStartedFor cores config =
      (startInitialThreads config.initialThreads base).map fun started =>
        linkBootCapabilities config
          (installRootServer config (installIrqNodes (irqNodeLineCount config) started)) := by
  unfold bootFromPlatformCheckedStartedFor
  rw [h]
  rfl

/-- **WS-BP BP7.11**: a successful stage is a successful idle boot followed by a
successful start of every named thread, the interrupt nodes then installed and
its capabilities linked. -/
theorem bootFromPlatformCheckedStartedFor_ok
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ∃ base started, bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok base ∧
      startInitialThreads config.initialThreads base = .ok started ∧
      ist = linkBootCapabilities config
        (installRootServer config (installIrqNodes (irqNodeLineCount config) started)) := by
  unfold bootFromPlatformCheckedStartedFor at h
  cases hB : bootFromPlatformCheckedWithIdleThreadsFor cores config with
  | error e => rw [hB] at h; cases h
  | ok base =>
    rw [hB] at h
    change Except.map _ (startInitialThreads config.initialThreads base) = _ at h
    cases hS : startInitialThreads config.initialThreads base with
    | error e => rw [hS] at h; cases h
    | ok started =>
      rw [hS] at h
      cases h
      exact ⟨base, started, rfl, hS, rfl⟩

/-- **The starts store no object where the idle boot stored none**: each
writes only at a key that held a thread. -/
theorem startInitialThreads_objects_none (L : List SeLe4n.ThreadId)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (k : SeLe4n.ObjId) (hk : ist.state.objects[k]? = none) : ist'.state.objects[k]? = none :=
  startInitialThreads_induct (fun i => i.state.objects[k]? = none)
    (fun i tid _ hP => by
      cases hO : (startInitialThreadOnCore i.state tid).objects[k]? with
      | none => exact hO
      | some obj =>
        exfalso
        rcases startInitialThreadOnCore_objects_cases i.state tid i.hAllTables.objects.1 k obj hO
          with e | ⟨t, -, e, -⟩
        · rw [hP] at e; cases e
        · rw [hP] at e; cases e)
    L ist ist' h hk

/-- **WS-ZA ZA6.32: the started state leaves every interrupt node's id free**:
the configuration places no object there (`irqNodeIdsReserved`, a `wellFormed`
conjunct), no idle thread's slot is one, and the starts store only at a thread. -/
theorem bootFromPlatformCheckedStartedFor_irqNodesFresh
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (base started : IntermediateState)
    (hBase : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok base)
    (hStart : startInitialThreads config.initialThreads base = .ok started) :
    irqNodesFresh (irqNodeLineCount config) started.state = true := by
  unfold irqNodesFresh
  rw [List.all_eq_true]
  intro l hl
  have hl' : l < InterruptLineSet.capacity := by
    have := List.mem_range.mp hl; unfold irqNodeLineCount at this; omega
  show (started.state.objects[irqNodeId l]?).isNone = true
  rw [startInitialThreads_objects_none _ _ _ hStart _
    (bootFromPlatformCheckedWithIdleThreadsFor_irqNode_none cores config base hBase hl')]
  rfl

-- ============================================================================
-- §3  The bundle
-- ============================================================================

/-- WS-ZA ZA4.6: a slot's reply-waiter link codes — the four TCB fields the
start never writes (its flag, its `.ready` mark and its run-queue links leave
them). -/
def replyLinkCodes : Option ReplyView → Option (Nat × Nat × Nat × Nat) :=
  Option.map fun v => (v.prevCode, v.nextCode, v.headCode, v.count)

/-- WS-ZA ZA4.6: overwriting a TCB with one of the same link codes keeps every
slot's link codes. -/
theorem replyLinkCodes_insert_tcb (st : SystemState) (hInv : st.objects.invExt)
    {k : SeLe4n.ObjId} {t t' : TCB} (hOld : st.objects[k]? = some (.tcb t))
    (hc : replyLinkCodes (some t'.replyView) = replyLinkCodes (some t.replyView))
    (j : SeLe4n.ObjId) :
    replyLinkCodes (objReplyView (st.objects.insert k (.tcb t'))[j]?) =
      replyLinkCodes (st.replyViews j) := by
  unfold SystemState.replyViews SystemState.getObject?
  by_cases h : k = j
  · subst h
    change replyLinkCodes (objReplyView ((st.objects.insert k _).get? k)) = _
    rw [SeLe4n.Kernel.RobinHood.RHTable.get_after_insert_eq _ _ _ hInv, hOld]; exact hc
  · change replyLinkCodes (objReplyView ((st.objects.insert k _).get? j)) = _
    rw [SeLe4n.Kernel.RobinHood.RHTable.get_after_insert_ne _ _ _ _ (by simpa using h) hInv]; rfl

/-- WS-ZA ZA4.6: the start keeps every slot's reply-waiter link codes. -/
theorem startInitialThreadOnCore_replyLinkCodes (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) (j : SeLe4n.ObjId) :
    replyLinkCodes ((startInitialThreadOnCore st tid).replyViews j) =
      replyLinkCodes (st.replyViews j) := by
  have hU : ∀ j, replyLinkCodes ((st.updateTcb tid fun t =>
      { t with threadState := .Ready }).replyViews j) = replyLinkCodes (st.replyViews j) := by
    intro j
    cases hT : st.getTcb? tid with
    | none => rw [SystemState.updateTcb_eq_self_of_none hT]
    | some t =>
      rw [SystemState.updateTcb_eq_of_some hT]
      exact replyLinkCodes_insert_tcb st hInv (t' := { t with threadState := .Ready })
        ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) rfl j
  have hInv1 := SystemState.updateTcb_preserves_objects_invExt st tid
    (fun t => { t with threadState := .Ready }) hInv
  unfold startInitialThreadOnCore enqueueRunnableOnCore
  generalize st.updateTcb tid (fun t => { t with threadState := .Ready }) = s1 at hU hInv1
  split
  · rename_i tcb h _
    split
    · exact hU j
    · show replyLinkCodes ((SystemState.runEnqueueAdmitted _ _ tid _).replyViews j) = _
      rw [SystemState.runEnqueueAdmitted_replyViews_eq, ← hU j]
      exact replyLinkCodes_insert_tcb s1 hInv1 (t' := (tcb.setIpcState .ready))
        ((SystemState.getTcb?_eq_some_iff _ _ _).mp h) rfl j
  · exact hU j

/-- WS-ZA ZA5.4 part 27: overwriting a TCB with one of the same
bound-notification code keeps every slot's binding codes. -/
theorem sameNotificationBindings_insert_tcb (st : SystemState) (hInv : st.objects.invExt)
    {k : SeLe4n.ObjId} {t t' : TCB} (hOld : st.objects[k]? = some (.tcb t))
    (hc : t'.boundNotificationCode = t.boundNotificationCode) :
    sameNotificationBindings st { st with objects := st.objects.insert k (.tcb t') } := by
  intro j
  by_cases h : k = j
  · subst h
    show notificationBindingCodes ((st.objects.insert k _).get? k) = _
    rw [SeLe4n.Kernel.RobinHood.RHTable.get_after_insert_eq _ _ _ hInv, hOld]
    simp only [notificationBindingCodes, KernelObject.bindingCodes, hc]
  · show notificationBindingCodes ((st.objects.insert k _).get? j) = _
    rw [SeLe4n.Kernel.RobinHood.RHTable.get_after_insert_ne _ _ _ _ (by simpa using h) hInv]; rfl

/-- WS-ZA ZA5.4 part 27: the start keeps every slot's notification-binding
codes — it writes the thread's state, its IPC state and its run links. -/
theorem startInitialThreadOnCore_sameNotificationBindings (st : SystemState)
    (tid : SeLe4n.ThreadId) (hInv : st.objects.invExt) :
    sameNotificationBindings st (startInitialThreadOnCore st tid) := by
  have hU : sameNotificationBindings st
      (st.updateTcb tid fun t => { t with threadState := .Ready }) := by
    cases hT : st.getTcb? tid with
    | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact .refl _
    | some t =>
      rw [SystemState.updateTcb_eq_of_some hT]
      exact sameNotificationBindings_insert_tcb st hInv (t' := { t with threadState := .Ready })
        ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) rfl
  have hInv1 := SystemState.updateTcb_preserves_objects_invExt st tid
    (fun t => { t with threadState := .Ready }) hInv
  unfold startInitialThreadOnCore enqueueRunnableOnCore
  generalize st.updateTcb tid (fun t => { t with threadState := .Ready }) = s1 at hU hInv1
  split
  · rename_i tcb h _
    split
    · exact hU
    · refine hU.trans ((sameNotificationBindings_insert_tcb s1 hInv1
        (t' := tcb.setIpcState .ready) ((SystemState.getTcb?_eq_some_iff _ _ _).mp h) rfl).trans
        (.of_objectsAgreeOffRunLinks (SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks _ _ _ _)))
  · exact hU

/-- **WS-SX SX5.3: a start keeps every object's mapping facts**: it rewrites one
thread off its run links, keeping its space slots, and moves no root and no
frame. -/
theorem startInitialThreadOnCore_mappingFactsKept (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) : st.mappingFactsKept (startInitialThreadOnCore st tid) := by
  intro k
  cases hA : (startInitialThreadOnCore st tid).objects[k]? with
  | none =>
    left
    cases hB : st.objects[k]? with
    | none => rfl
    | some o => exact absurd hA (startInitialThreadOnCore_objects_ne_none st tid hInv k (by rw [hB]; simp))
  | some obj =>
    rcases startInitialThreadOnCore_objects_cases st tid hInv k obj hA with hB | ⟨t, t', hT, rfl, hw⟩
    · exact .inl hB.symm
    · refine .inr ⟨_, _, hT, rfl, rfl, by simp [KernelObject.objectType], ?_, rfl⟩
      have hc : t'.spaceCells = t.spaceCells ∧ t'.spaceLinks = t.spaceLinks := by
        rcases hw with hw | hw | hw <;>
        exact ⟨TCB.proj_eq_of_withoutRunLinks_eq TCB.spaceCells hw,
          TCB.proj_eq_of_withoutRunLinks_eq TCB.spaceLinks hw⟩
      simp only [KernelObject.tcbSlots, hc.1, hc.2]

/-- **WS-BP BP7.11**: **a start keeps the boot shape.**  The written TCB was
boot-shaped and the start moves only its flag and its IPC state to `.ready`;
nothing else in the object store moves, so the ASID table, the untypeds and
the quiescent fields are as they were; the scheduler gains one run-queue
member; and the boot core's queue stays boot-sound
(`Kernel.startInitialThreadOnCore_preserves_runQueueBootSound`). -/
theorem startInitialThread_preserves_bootStartShape (ist : IntermediateState)
    (tid : SeLe4n.ThreadId) (hStart : initialThreadStartable ist.state tid = true)
    (h : bootStartShape ist) : bootStartShape (startInitialThread ist tid) := by
  have hInv := ist.hAllTables.objects.1
  obtain ⟨hShape, hFields, hAsid, hUntyped, ⟨rq, re, rp, hSch⟩, hRun, hQueue, hBindings,
    hMaps⟩ := h
  have hFrame := startInitialThreadOnCore_frame ist.state tid
  refine ⟨?_, ?_, ?_, ?_, ?_, startInitialThreadOnCore_runQueueRefined ist.state tid hInv hRun, ?_,
    .of_codes (startInitialThreadOnCore_sameNotificationBindings ist.state tid hInv) hBindings,
    SystemState.liveMappingsRecorded.of_mappingFactsKept
      (startInitialThreadOnCore_mappingFactsKept ist.state tid hInv) hMaps⟩
  · intro oid obj hObj
    rcases startInitialThreadOnCore_objects_cases ist.state tid hInv oid obj hObj with
      hB | ⟨t, t', hT, rfl, he⟩
    · exact hShape oid obj hB
    · obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, -, -⟩, -, hC⟩ := hShape oid _ hT
      refine ⟨⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e),
        fun x hx => ?_, fun _ e => (by cases e), fun _ e => (by cases e), fun _ e => (by cases e),
        fun _ e => (by cases e), fun _ e => (by cases e)⟩,
        fun _ e => (by cases e), fun x hx => ?_⟩ <;> cases hx
      rotate_left
      · rcases he with he | he | he <;>
        exact (TCB.proj_eq_of_withoutRunLinks_eq TCB.spaceLinksClear he).trans (hC t rfl)
      obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15⟩ := h4 t rfl
      -- The start writes the thread's state, its IPC state (to `.ready`) and
      -- its run-queue links; every shape field reads past all three, and the
      -- reply-waiter link codes are untouched (`startInitialThreadOnCore_replyLinkCodes`).
      have hc := startInitialThreadOnCore_replyLinkCodes ist.state tid hInv oid
      rw [SystemState.replyViews, SystemState.replyViews, SystemState.getObject?, SystemState.getObject?, show (startInitialThreadOnCore ist.state tid).objects[oid]? = _ from hObj, hT] at hc
      simp only [objReplyView_tcb, replyLinkCodes, Option.map_some, Option.some.injEq,
        Prod.mk.injEq, TCB.replyView] at hc
      obtain ⟨c1, c2, c3, c4⟩ := hc
      have r1 : t'.replyWaiterPrev = none := by
        simp only [TCB.replyWaiterPrev, c1]; exact t12
      have r2 : t'.replyWaiterNext = none := by
        simp only [TCB.replyWaiterNext, c2]; exact t13
      have r3 : t'.replyWaitersHead = none := by
        simp only [TCB.replyWaitersHead, c3]; exact t14
      have r4 : t'.replyWaitersCount = 0 := c4.trans t15.1
      rcases he with he | he | he <;>
      exact ⟨(TCB.proj_eq_of_withoutRunLinks_eq TCB.pendingMessage he).trans t1,
        (TCB.proj_eq_of_withoutRunLinks_eq TCB.ipcState he).trans (by first | exact t2 | rfl),
        (TCB.proj_eq_of_withoutRunLinks_eq TCB.queueNext he).trans t3,
        (TCB.proj_eq_of_withoutRunLinks_eq TCB.queuePrev he).trans t4,
        (TCB.proj_eq_of_withoutRunLinks_eq TCB.queuePPrev he).trans t5,
        (TCB.proj_eq_of_withoutRunLinks_eq TCB.timeoutBudget he).trans t6,
        (TCB.proj_eq_of_withoutRunLinks_eq TCB.schedContextBinding he).trans t7,
        (TCB.proj_eq_of_withoutRunLinks_eq TCB.replyObject he).trans t8,
        (TCB.proj_eq_of_withoutRunLinks_eq TCB.pendingReceiveReply he).trans t9,
        (TCB.proj_eq_of_withoutRunLinks_eq TCB.ntfnPrev he).trans t10,
        (TCB.proj_eq_of_withoutRunLinks_eq TCB.ntfnNext he).trans t11, r1, r2, r3, r4,
        bootSpaceSlotCapsSafe_of_cells_eq (TCB.proj_eq_of_withoutRunLinks_eq TCB.spaceCells he)
          t15.2.1, (TCB.proj_eq_of_withoutRunLinks_eq TCB.yieldToCode he).trans t15.2.2.1,
          (TCB.proj_eq_of_withoutRunLinks_eq TCB.pendingFault he).trans t15.2.2.2⟩
  · show bootQuiescentFields (startInitialThreadOnCore ist.state tid)
    rw [hFrame]; exact hFields
  · show Architecture.asidBindingsConsistent (startInitialThreadOnCore ist.state tid) ∧
      Architecture.vspaceAsidRootsUnique (startInitialThreadOnCore ist.state tid)
    refine asidShape_of_rootsKept (by rw [hFrame])
      (fun oid root hRoot => startInitialThreadOnCore_objects_of_nonTcb _ _ hInv _ _
        (fun t hc => by cases hc) hRoot) (fun oid root hRoot => ?_) hAsid
    rcases startInitialThreadOnCore_objects_cases ist.state tid hInv oid _ hRoot with
      hB | ⟨_, _, _, hc, _⟩
    · exact hB
    · cases hc
  · show Kernel.untypedRegionsDisjoint (startInitialThreadOnCore ist.state tid)
    refine untypedRegionsDisjoint_of_untyped_subset hUntyped ?_
    intro oid ut hObj
    rcases startInitialThreadOnCore_objects_cases ist.state tid hInv oid _ hObj with
      hB | ⟨_, _, _, hc, _⟩
    · exact hB
    · cases hc
  · obtain ⟨rq', re', rp', hrq'⟩ :=
      startInitialThreadOnCore_scheduler_runQueueOnly ist.state tid
    refine ⟨rq', re', rp', ?_⟩
    show (startInitialThreadOnCore ist.state tid).scheduler = _
    rw [hrq', hSch]
  · exact startInitialThreadOnCore_preserves_runQueueBootSound hStart hInv hRun bootCoreId hQueue

/-- **WS-ZA ZA5.4**: a start writes no capability slot: the thread it writes
keeps its space slots, so a slot holding a capability after it held the same
one before. -/
theorem startInitialThreadOnCore_slotCapAt_of_ne_none (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (r : SlotRef)
    (h : (startInitialThreadOnCore st tid).slotCapAt r ≠ none) :
    (startInitialThreadOnCore st tid).slotCapAt r = st.slotCapAt r := by
  rw [SystemState.slotCapAt_eq_bind] at h ⊢
  rw [SystemState.slotCapAt_eq_bind]
  cases hO : (startInitialThreadOnCore st tid).objects[r.cnode]? with
  | none => rw [hO] at h; exact absurd rfl h
  | some o =>
    rcases startInitialThreadOnCore_objects_cases st tid hInv r.cnode o hO with
      hB | ⟨t, t', hT, rfl, hw⟩
    · rw [hB]
    · rw [hT]
      have hc : t'.spaceCells = t.spaceCells := by
        rcases hw with hw | hw | hw
        · exact TCB.proj_eq_of_withoutRunLinks_eq TCB.spaceCells hw
        · exact TCB.proj_eq_of_withoutRunLinks_eq TCB.spaceCells hw
        · exact TCB.proj_eq_of_withoutRunLinks_eq TCB.spaceCells hw
      simp only [Option.bind_some, KernelObject.slotCap, TCB.spaceSlotCap, hc]

theorem startInitialThreadOnCore_slotCapAt_ne_none (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (r : SlotRef)
    (h : (startInitialThreadOnCore st tid).slotCapAt r ≠ none) : st.slotCapAt r ≠ none := by
  rw [← startInitialThreadOnCore_slotCapAt_of_ne_none st tid hInv r h]; exact h

/-- A start keeps the capability tree: it writes a thread and a run queue. -/
theorem startInitialThreadOnCore_cdt (st : SystemState) (tid : SeLe4n.ThreadId) :
    (startInitialThreadOnCore st tid).cdt = st.cdt := by
  unfold startInitialThreadOnCore
  rw [enqueueRunnableOnCore_cdt, SystemState.updateTcb_cdt]

/-- **WS-ZA ZA5.4 part 18**: a start removes no object. -/
theorem startInitialThreadOnCore_objectPresent (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (k : SeLe4n.ObjId) (h : st.objectPresent k) :
    (startInitialThreadOnCore st tid).objectPresent k :=
  ⟨startInitialThreadOnCore_objects_ne_none st tid hInv k h.1,
    SystemState.irqNodeIssued_of_lines (SystemState.irqSignalLines_of_cdt
      (startInitialThreadOnCore_cdt st tid)) k h.2⟩


/-- **WS-ZA ZA5.4 part 18**: the starts keep every capability naming a live
object: they write no capability slot and remove no object. -/
theorem startInitialThreads_capabilitiesLive (L : List SeLe4n.ThreadId)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (hL : ∀ r o, SystemState.namesAt ist.state.slotCapAt r o → ist.state.objectPresent o) :
    ∀ r o, SystemState.namesAt ist'.state.slotCapAt r o → ist'.state.objectPresent o :=
  startInitialThreads_induct
    (fun i => ∀ r o, SystemState.namesAt i.state.slotCapAt r o → i.state.objectPresent o)
    (fun i tid _ hP r o hN => by
      have hInv := i.hAllTables.objects.1
      rw [startInitialThread_state] at hN ⊢
      rw [SystemState.namesAt_of_eq (startInitialThreadOnCore_slotCapAt_of_ne_none i.state tid
        hInv r (SystemState.namesAt_occupied hN))] at hN
      exact startInitialThreadOnCore_objectPresent i.state tid hInv o (hP r o hN))
    L ist ist' h hL

/-- A start keeps every capability's target kind backed: it writes a thread over
a thread, removes no object and adds no capability. -/
theorem startInitialThreadOnCore_capTargetKindBacked (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (h : capTargetKindBacked st) :
    capTargetKindBacked (startInitialThreadOnCore st tid) := by
  -- an object that is not a thread is where it was
  have hKeep : ∀ (k : SeLe4n.ObjId) (o : SeLe4n.Model.KernelObject), st.objects[k]? = some o → (∀ t, o ≠ .tcb t) →
      (startInitialThreadOnCore st tid).objects[k]? = some o := by
    intro k o hO hNT
    obtain ⟨o', hO'⟩ := Option.ne_none_iff_exists'.mp
      (startInitialThreadOnCore_objects_ne_none st tid hInv k (by rw [hO]; simp))
    rcases startInitialThreadOnCore_objects_cases st tid hInv k o' hO' with hB | ⟨t, _, hT, _⟩
    · rw [hO', ← hB, hO]
    · rw [hO] at hT; cases hT; exact absurd rfl (hNT t)
  intro oid o slot c hO hc
  have hS : (startInitialThreadOnCore st tid).slotCapAt ⟨oid, slot⟩ = some c := by
    rw [SystemState.slotCapAt_of_object hO]; exact hc
  rw [startInitialThreadOnCore_slotCapAt_of_ne_none st tid hInv ⟨oid, slot⟩
    (by rw [hS]; exact Option.some_ne_none _)] at hS
  refine capTargetKindBackedAt_mono (fun rid hR => ?_) (fun cn hC => ?_) _ (h.slotCapAt hS)
  · unfold SystemState.getReply? at hR ⊢
    cases e : st.objects[rid.toObjId]? with
    | none => rw [e] at hR; exact absurd rfl hR
    | some o0 =>
      cases o0 with
      | reply r => rw [hKeep _ _ e (fun _ h => by cases h)]; simp
      | _ => rw [e] at hR; exact absurd rfl hR
  · unfold SystemState.getCNode? at hC ⊢
    cases e : st.objects[cn]? with
    | none => rw [e] at hC; exact absurd rfl hC
    | some o0 =>
      cases o0 with
      | cnode c0 => rw [hKeep _ _ e (fun _ h => by cases h)]; simp
      | _ => rw [e] at hC; exact absurd rfl hC

/-- The starts keep every capability's target kind backed. -/
theorem startInitialThreads_capTargetKindBacked (L : List SeLe4n.ThreadId)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (hK : capTargetKindBacked ist.state) : capTargetKindBacked ist'.state :=
  startInitialThreads_induct (fun i => capTargetKindBacked i.state)
    (fun i tid _ hP => by
      show capTargetKindBacked (startInitialThread i tid).state
      rw [startInitialThread_state]
      exact startInitialThreadOnCore_capTargetKindBacked i.state tid i.hAllTables.objects.1 hP)
    L ist ist' h hK

/-- A start keeps every capability's CNode geometry (`cnodeCapGeometry`): its
capabilities are the ones it held, and it writes a thread over a thread, so
every CNode is where it was. -/
theorem startInitialThreadOnCore_cnodeCapGeometry (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (h : cnodeCapGeometry st) :
    cnodeCapGeometry (startInitialThreadOnCore st tid) := by
  intro oid o slot c hO hc
  have hS : (startInitialThreadOnCore st tid).slotCapAt ⟨oid, slot⟩ = some c := by
    rw [SystemState.slotCapAt_of_object hO]; exact hc
  rw [startInitialThreadOnCore_slotCapAt_of_ne_none st tid hInv ⟨oid, slot⟩
    (by rw [hS]; exact Option.some_ne_none _)] at hS
  refine cnodeCapGeometryAt_mono (fun k cn' hC => ⟨cn', ?_, rfl⟩) _ (h.slotCapAt hS)
  have hO' := (SystemState.getCNode?_eq_some_iff _ _ _).mp hC
  rcases startInitialThreadOnCore_objects_cases st tid hInv k _ hO' with hB | ⟨_, _, _, hT, _⟩
  · exact (SystemState.getCNode?_eq_some_iff _ _ _).mpr hB
  · cases hT

/-- The starts keep every capability's CNode geometry. -/
theorem startInitialThreads_cnodeCapGeometry (L : List SeLe4n.ThreadId)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (hK : cnodeCapGeometry ist.state) : cnodeCapGeometry ist'.state :=
  startInitialThreads_induct (fun i => cnodeCapGeometry i.state)
    (fun i tid _ hP => by
      show cnodeCapGeometry (startInitialThread i tid).state
      rw [startInitialThread_state]
      exact startInitialThreadOnCore_cnodeCapGeometry i.state tid i.hAllTables.objects.1 hP)
    L ist ist' h hK

/-- **WS-ZA ZA5.4 part 19**: a start keeps every untyped record: it writes a
thread over a thread and removes no object. -/
theorem startInitialThreadOnCore_getUntyped? (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) :
    (startInitialThreadOnCore st tid).getUntyped? = st.getUntyped? := by
  funext k
  rw [SystemState.getUntyped?_eq_bind, SystemState.getUntyped?_eq_bind]
  cases hO : (startInitialThreadOnCore st tid).objects[k]? with
  | none =>
    cases hP : st.objects[k]? with
    | none => rfl
    | some o =>
      exact absurd hO (startInitialThreadOnCore_objects_ne_none st tid hInv k
        (show st.objects[k]? ≠ none by rw [hP]; simp))
  | some o =>
    rcases startInitialThreadOnCore_objects_cases st tid hInv k o hO with hB | ⟨_, _, hT, rfl, _⟩
    · rw [hB]
    · rw [hT]; rfl

/-- **WS-ZA ZA5.4 part 19**: the starts keep each untyped named from one slot at
most and recording no child: they write no capability slot and no untyped. -/
theorem startInitialThreads_untypedsSole (L : List SeLe4n.ThreadId)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (hL : (∀ u r r', SystemState.untypedCapAt ist.state.slotCapAt ist.state.getUntyped? r u →
        SystemState.untypedCapAt ist.state.slotCapAt ist.state.getUntyped? r' u → r = r') ∧
      ∀ u U, ist.state.getUntyped? u = some U → U.children = []) :
    (∀ u r r', SystemState.untypedCapAt ist'.state.slotCapAt ist'.state.getUntyped? r u →
        SystemState.untypedCapAt ist'.state.slotCapAt ist'.state.getUntyped? r' u → r = r') ∧
      ∀ u U, ist'.state.getUntyped? u = some U → U.children = [] :=
  startInitialThreads_induct
    (fun i => (∀ u r r', SystemState.untypedCapAt i.state.slotCapAt i.state.getUntyped? r u →
        SystemState.untypedCapAt i.state.slotCapAt i.state.getUntyped? r' u → r = r') ∧
      ∀ u U, i.state.getUntyped? u = some U → U.children = [])
    (fun i tid _ hP => by
      have hInv := i.hAllTables.objects.1
      show (∀ u r r', SystemState.untypedCapAt (startInitialThreadOnCore i.state tid).slotCapAt
          (startInitialThreadOnCore i.state tid).getUntyped? r u →
          SystemState.untypedCapAt (startInitialThreadOnCore i.state tid).slotCapAt
          (startInitialThreadOnCore i.state tid).getUntyped? r' u → r = r') ∧
        ∀ u U, (startInitialThreadOnCore i.state tid).getUntyped? u = some U → U.children = []
      rw [startInitialThreadOnCore_getUntyped? i.state tid hInv]
      have hBack : ∀ {r u}, SystemState.untypedCapAt (startInitialThreadOnCore i.state tid).slotCapAt
          i.state.getUntyped? r u → SystemState.untypedCapAt i.state.slotCapAt i.state.getUntyped? r u :=
        fun {r _} ⟨c, hc, ht, hu⟩ => ⟨c, (startInitialThreadOnCore_slotCapAt_of_ne_none i.state tid
          hInv r (by rw [hc]; exact Option.some_ne_none _)).symm.trans hc, ht, hu⟩
      exact ⟨fun u r r' hr hr' => hP.1 u r r' (hBack hr) (hBack hr'), hP.2⟩)
    L ist ist' h hL

/-- **WS-ZA ZA5.4 part 20**: the starts keep every capability naming an untyped
an untyped capability: they write no capability slot and no untyped. -/
theorem startInitialThreads_untypedNamed (L : List SeLe4n.ThreadId)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (hL : ∀ r u, SystemState.namesAt ist.state.slotCapAt r u → ist.state.getUntyped? u ≠ none →
      SystemState.untypedCapAt ist.state.slotCapAt ist.state.getUntyped? r u) :
    ∀ r u, SystemState.namesAt ist'.state.slotCapAt r u → ist'.state.getUntyped? u ≠ none →
      SystemState.untypedCapAt ist'.state.slotCapAt ist'.state.getUntyped? r u :=
  startInitialThreads_induct
    (fun i => ∀ r u, SystemState.namesAt i.state.slotCapAt r u → i.state.getUntyped? u ≠ none →
      SystemState.untypedCapAt i.state.slotCapAt i.state.getUntyped? r u)
    (fun i tid _ hP => by
      have hInv := i.hAllTables.objects.1
      show ∀ r u, SystemState.namesAt (startInitialThreadOnCore i.state tid).slotCapAt r u →
          (startInitialThreadOnCore i.state tid).getUntyped? u ≠ none →
          SystemState.untypedCapAt (startInitialThreadOnCore i.state tid).slotCapAt
            (startInitialThreadOnCore i.state tid).getUntyped? r u
      rw [startInitialThreadOnCore_getUntyped? i.state tid hInv]
      intro r u hr hu
      have hEq := startInitialThreadOnCore_slotCapAt_of_ne_none i.state tid hInv r
        (SystemState.namesAt_occupied hr)
      obtain ⟨c, hc, ht, hu'⟩ := hP r u ((SystemState.namesAt_of_eq hEq).mp hr) hu
      exact ⟨c, hEq.trans hc, ht, hu'⟩)
    L ist ist' h hL

/-- **WS-ZA ZA5.4**: the checked, idle-storing boot lists every slot holding a
capability among the configuration's boot capability slots: each such slot is
a configured object's (`bootFromPlatformCheckedWithIdleThreadsFor_ok_capObject_of_config`). -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_bootSlotsListed
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    bootSlotsListed (bootCapabilitySlots config.initialObjects) ist.state := by
  intro r hr
  rw [SystemState.slotCapAt_eq_bind] at hr
  cases hO : ist.state.objects[r.cnode]? with
  | none => rw [hO] at hr; exact absurd rfl hr
  | some o =>
    rw [hO, Option.bind_some] at hr
    obtain ⟨e, he, hId, hObj⟩ :=
      bootFromPlatformCheckedWithIdleThreadsFor_ok_capObject_of_config cores config ist h
        r.cnode o hO r.slot hr
    have hm := mem_bootCapabilitySlots he (s := r.slot) (by rw [hObj]; exact hr)
    rw [hId] at hm
    exact hm

/-- **WS-ZA ZA5.4**: the starts keep every capability slot listed. -/
theorem startInitialThreads_bootSlotsListed (rs : List SlotRef) (L : List SeLe4n.ThreadId)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (hL : bootSlotsListed rs ist.state) : bootSlotsListed rs ist'.state :=
  startInitialThreads_induct (fun i => bootSlotsListed rs i.state)
    (fun i tid _ hP r hr => hP r
      (startInitialThreadOnCore_slotCapAt_ne_none i.state tid i.hAllTables.objects.1 r hr))
    L ist ist' h hL

/-- **WS-BP BP7.11**: the started stage leaves a state of linked boot shape:
the starts keep the boot shape, and the linking takes it to the linked one
(`linkBootCapabilities_bootLinkedShape`). -/
theorem bootFromPlatformCheckedStartedFor_bootLinkedShape
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    bootLinkedShape ist := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hFresh := bootFromPlatformCheckedStartedFor_irqNodesFresh cores config base started hBase hStart
  have hSole := startInitialThreads_untypedsSole _ _ _ hStart
    ⟨bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedCapUnique cores config base hBase,
      bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedsUncarved cores config base hBase⟩
  obtain ⟨hListed0, hLive0, hUnique0, hUncarved0, hNamedU0⟩ := installIrqNodes_linkInputs hFresh _
    (startInitialThreads_bootSlotsListed _ _ _ _ hStart
      (bootFromPlatformCheckedWithIdleThreadsFor_bootSlotsListed cores config base hBase))
    (startInitialThreads_capabilitiesLive _ _ _ hStart
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_capabilitiesLive cores config base hBase))
    hSole.1 hSole.2
    (startInitialThreads_untypedNamed _ _ _ hStart
      (bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedNamed cores config base hBase))
  obtain ⟨hListed, hLive, hUnique, hUncarved, hNamedU⟩ :=
    installRootServer_linkInputs config _ hListed0 hLive0 hUnique0 hUncarved0 hNamedU0
  exact linkBootCapabilities_bootLinkedShape config _
    (installRootServer_bootStartShape config _
      (installIrqNodes_bootStartShape hFresh (startInitialThreads_induct bootStartShape
        (fun ist tid hs hP => startInitialThread_preserves_bootStartShape ist tid hs hP)
        _ _ _ hStart
        (bootFromPlatformCheckedWithIdleThreadsFor_bootStartShape cores config base hBase))))
    hListed hLive hUnique hUncarved hNamedU
    (installRootServer_capTargetKindBacked config _
      (installIrqNodes_capTargetKindBacked hFresh (startInitialThreads_capTargetKindBacked _ _ _ hStart
        (bootFromPlatformCheckedWithIdleThreadsFor_ok_capTargetKindBacked cores config base hBase))))
    (installRootServer_cnodeCapGeometry config _
      (installIrqNodes_cnodeCapGeometry hFresh
        (startInitialThreads_capabilitiesLive _ _ _ hStart
          (bootFromPlatformCheckedWithIdleThreadsFor_ok_capabilitiesLive cores config base hBase))
        (startInitialThreads_cnodeCapGeometry _ _ _ hStart
          (bootFromPlatformCheckedWithIdleThreadsFor_ok_cnodeCapGeometry cores config base hBase))))

/-- **The started boot keeps the object index within `maxObjects`**: the starts
and the linking keep the index, and the node install adds one entry per line,
at most `InterruptLineSet.capacity`, which the idle boot left room for
(`bootFromPlatformCheckedWithIdleThreadsFor_objectIndex_room`). -/
theorem bootFromPlatformCheckedStartedFor_objectIndex_length_le
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (hNodup : cores.Nodup)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.objectIndex.length ≤ maxObjects := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hCores : cores.length ≤ SeLe4n.Kernel.Concurrency.numCores := by
    have := SeLe4n.Kernel.RobinHood.List.length_le_of_nodup_subset hNodup
      (m := SeLe4n.Kernel.Concurrency.allCores)
      (fun a _ => SeLe4n.Kernel.Concurrency.mem_allCores a)
    rwa [SeLe4n.Kernel.Concurrency.allCores_length] at this
  have hRoom := bootFromPlatformCheckedWithIdleThreadsFor_objectIndex_room cores config base
    hCores hBase
  have hS : started.state.objectIndex = base.state.objectIndex :=
    startInitialThreads_induct (fun i => i.state.objectIndex = base.state.objectIndex)
      (fun i tid _ hP => by
        show (startInitialThreadOnCore i.state tid).objectIndex = _
        rw [startInitialThreadOnCore_frame i.state tid]
        exact hP)
      _ _ _ hStart rfl
  have hI := foldObjects_objectIndex_length_le (irqNodeEntries (irqNodeLineCount config)) started
  have hN : (irqNodeEntries (irqNodeLineCount config)).length ≤ InterruptLineSet.capacity := by
    simp only [irqNodeEntries, List.length_map, List.length_range, irqNodeLineCount]
    exact Nat.min_le_right _ _
  have hL : (linkBootCapabilities config
      (installRootServer config (installIrqNodes (irqNodeLineCount config) started))).state.objectIndex =
      (installRootServer config (installIrqNodes (irqNodeLineCount config) started)).state.objectIndex := by
    rw [linkBootCapabilities_fields]
  have hR := installRootServer_objectIndex_length_le config
    (installIrqNodes (irqNodeLineCount config) started)
  rw [hL]
  unfold installIrqNodes at hR ⊢
  rw [hS] at hI
  omega

/-- The checked idle boot's configuration is well formed. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_wellFormed
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    config.wellFormed = true := by
  unfold bootFromPlatformCheckedWithIdleThreadsFor at h
  cases hBase : bootFromPlatformChecked config with
  | error e => rw [hBase] at h; simp [Except.bind] at h
  | ok base => exact (bootFromPlatformChecked_ok_shape config base hBase).1

/-- **WS-SX SX53.1 (D87): the started boot's id pools are sound** — every free
id is held by no object and the ranges are placed, from the configuration's
placed ranges (`PlatformConfig.wellFormed_objIdRangesPlaced`). -/
theorem bootFromPlatformCheckedStartedFor_idPoolsSound
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.idPoolsFresh ∧ idPoolsPlaced ist.state.idPools := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  exact linkBootCapabilities_idPoolsSound config _ (config.wellFormed_objIdRangesPlaced
    (bootFromPlatformCheckedWithIdleThreadsFor_wellFormed cores config base hBase))

/-- **WS-SX SX53.2 (D84): the started boot's ASID pools.**  The booted state's
pool table holds a pool in exactly the configured slots, each a slot of the
table, and every address space the configuration installs for a thread has a
valid ASID in the pool of a taken slot — as seL4's initial thread's address
space takes its ASID from pool `0`. -/
theorem bootFromPlatformCheckedStartedFor_asidsPooled
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    (∀ k, ist.state.asidPools.taken k =
      (decide (k < asidPoolCount) && config.bootAsidPools.contains k)) ∧
    (∀ k ∈ config.bootAsidPools, k < asidPoolCount) ∧
    (∀ e ∈ config.initialObjects, ∀ r : VSpaceRoot,
      e.obj = .vspaceRoot r → r.asid ≠ SeLe4n.ASID.invalid ∧
        ist.state.asidPools.taken r.asid.poolSlot = true) := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hP := bootAsidsPooled_sound (config.wellFormed_bootAsidsPooled
    (bootFromPlatformCheckedWithIdleThreadsFor_wellFormed cores config base hBase))
  have hS : started.state.asidPools = base.state.asidPools :=
    startInitialThreads_induct (fun i => i.state.asidPools = base.state.asidPools)
      (fun i tid _ hQ => by
        show (startInitialThreadOnCore i.state tid).asidPools = _
        rw [startInitialThreadOnCore_asidPools]; exact hQ) _ _ _ hStart rfl
  have hT : ∀ k, (linkBootCapabilities config (installRootServer config
      (installIrqNodes (irqNodeLineCount config) started))).state.asidPools.taken k =
      (decide (k < asidPoolCount) && config.bootAsidPools.contains k) := by
    intro k
    rw [linkBootCapabilities_fields]
    simp only [installRootServer_asidPools, installIrqNodes_asidPools, hS]
    exact bootFromPlatformCheckedWithIdleThreadsFor_asidPoolTaken cores config base hBase k
  refine ⟨hT, hP.1, fun e he r hr => ?_⟩
  obtain ⟨hV, hM⟩ := hP.2.1 e he r hr
  refine ⟨hV, ?_⟩
  rw [hT]
  simp [hP.1 _ hM, hM]

/-- **WS-SX SX53.2 (D88): the started boot's address spaces carry their pools'
labels** — l4v's `pasASIDAbs` agreeing with `pasObjectAbs` at the initial
state.  Under a labeling constant on the configuration's id ranges whose slot
ranges carry their id ranges' labels (a binding's `asidLabelsAgree`), every
address space the boot installs for a thread has an ASID whose pool slot is
labelled as the address space itself, through the twentieth well-formedness
conjunct (`bootAsidSlotsLabelled`). -/
theorem bootFromPlatformCheckedStartedFor_asidsLabelled
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist)
    {d : SeLe4n.Kernel.DeploymentLabeling}
    (hL : labelingConstantOnRanges d config.objIdRanges)
    (hA : asidSlotLabelsAgree d config.objIdRanges config.asidSlotRanges)
    (hNe : config.asidSlotRanges ≠ []) :
    ∀ e ∈ config.initialObjects, ∀ r : VSpaceRoot, e.obj = .vspaceRoot r →
      ∀ p ∈ config.objIdRanges.zip config.asidSlotRanges, objIdInRange p.1 e.id.val = true →
        d.asidPoolLabelOf r.asid.poolSlot = d.entityLabelOf e.id.val := by
  obtain ⟨base, _, hBase, _, _⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  intro e he r hr p hp hIn
  exact bootRootAsidLabel_eq (config.wellFormed_bootAsidSlotsLabelled
    (bootFromPlatformCheckedWithIdleThreadsFor_wellFormed cores config base hBase))
    hL hA hNe he hr hp hIn

/-! ### The started boot's objects and free ids fit the table -/

/-- An or-filter keeps no more than its two filters together. -/
theorem filter_or_length_le {α : Type} (f g : α → Bool) :
    ∀ l : List α,
      (l.filter fun x => f x || g x).length ≤ (l.filter f).length + (l.filter g).length
  | [] => by simp
  | a :: l => by
    have ih := filter_or_length_le f g l
    simp only [List.filter_cons]
    cases f a <;> cases g a <;> simp <;> omega

/-- **A pool's free ids and the listed ids its range holds fit its range**,
when no free id is listed. -/
theorem ObjIdPool.free_add_held_le (p : ObjIdPool) {L : List SeLe4n.ObjId} (hL : L.Nodup)
    (hF : ∀ x ∈ p.free.toList, x ∉ L) :
    p.free.size + (L.filter p.holds).length ≤ p.size := by
  have hN : (p.free.toList ++ L.filter p.holds).Nodup := by
    rw [List.nodup_append]
    exact ⟨p.nodup, hL.filter _, fun a ha b hb e => hF a ha (e ▸ (List.mem_filter.mp hb).1)⟩
  have hS : ∀ a ∈ p.free.toList ++ L.filter p.holds,
      a ∈ (List.range' p.base p.size).map SeLe4n.ObjId.ofNat := by
    intro a ha
    have hR : p.base ≤ a.toNat ∧ a.toNat < p.base + p.size := by
      rcases List.mem_append.mp ha with h | h
      · exact p.inRange a h
      · have := (List.mem_filter.mp h).2
        simpa only [ObjIdPool.holds, Bool.and_eq_true, decide_eq_true_eq] using this
    exact List.mem_map.mpr ⟨a.toNat, List.mem_range'_1.mpr hR, SeLe4n.ObjId.ofNat_toNat a⟩
  have := SeLe4n.Kernel.RobinHood.List.length_le_of_nodup_subset hN hS
  simpa using this

/-- **Pools' free ids and the listed ids their ranges hold fit the ranges**,
when no free id is listed: each pool's do (`ObjIdPool.free_add_held_le`). -/
theorem idPools_free_add_held_le : ∀ (ps : List ObjIdPool) {L : List SeLe4n.ObjId}, L.Nodup →
    (∀ p ∈ ps, ∀ x ∈ p.free.toList, x ∉ L) →
    (ps.map fun p => p.free.size).sum + (L.filter fun x => ps.any (·.holds x)).length ≤
      (ps.map (·.size)).sum
  | [], _, _, _ => by simp
  | p :: ps, L, hL, hF => by
    have h1 := ObjIdPool.free_add_held_le p hL (hF p (List.mem_cons_self ..))
    have h2 := idPools_free_add_held_le ps hL fun q hq => hF q (List.mem_cons_of_mem _ hq)
    have h3 := filter_or_length_le p.holds (fun x => ps.any (·.holds x)) L
    simp only [List.map_cons, List.sum_cons, List.any_cons]
    omega

/-- The extents' sizes added up are their sizes' sum. -/
theorem extentsTotalSize_eq_sum : ∀ rs : List (Nat × Nat),
    extentsTotalSize rs = (rs.map (·.2)).sum
  | [] => rfl
  | r :: rs => by simp [extentsTotalSize, extentsTotalSize_eq_sum rs]

/-- A filter and its complement split a list. -/
theorem length_filter_add_not {α : Type} (f : α → Bool) :
    ∀ l : List α, (l.filter f).length + (l.filter fun x => !f x).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_add_not f l
    simp only [List.filter_cons]
    cases f a <;> simp <;> omega

/-- A boot pool holds the ids of its range. -/
theorem bootIdPool_holds (slotsOf : Nat × Nat → Nat × Nat) (st : SystemState) (r : Nat × Nat)
    (x : SeLe4n.ObjId) :
    (bootIdPool slotsOf st r).holds x = objIdInRange r x.toNat := rfl

/-- The boot's pools are the pools of its ranges, in order. -/
theorem bootIdPools_toList (ranges asidRanges : List (Nat × Nat)) (st : SystemState) :
    (bootIdPools ranges asidRanges st).toList =
      ranges.map (bootIdPool (bootAsidSlotsOf ranges asidRanges) st) := by
  rw [bootIdPools, bootIdPoolsInto_eq]; simp

/-- **Every object the checked boot holds is a configured object or the boot
VSpace root.** -/
theorem bootFromPlatformChecked_ok_objId_cases (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformChecked config = .ok ist) (x : SeLe4n.ObjId)
    (hx : ist.state.objects[x]? ≠ none) :
    (∃ e ∈ config.initialObjects, e.id = x) ∨ ∃ v, config.bootVSpaceRoot = some v ∧ v.id = x := by
  obtain ⟨_, _, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  have hBase : (bootFromPlatform config).state.objects[x]? ≠ none →
      ∃ e ∈ config.initialObjects, e.id = x := fun hb => by
    cases hc : (bootFromPlatform config).state.objects[x]? with
    | none => exact absurd hc hb
    | some o =>
      obtain ⟨e, he, hid, -⟩ := bootFromPlatform_objects_of_config config x o hc
      exact ⟨e, he, hid⟩
  rcases hShape with ⟨_, rfl⟩ | ⟨entry, hE, rfl⟩
  · rw [bootEnableInterruptsOp_objects_eq] at hx; exact .inl (hBase hx)
  · rw [bootEnableInterruptsOp_objects_eq] at hx
    by_cases hEq : entry.id = x
    · exact .inr ⟨entry, hE, hEq⟩
    · rw [installBootVSpaceRoot_objects_ne _ _ _ _ _ hEq] at hx
      exact .inl (hBase hx)

/-- A successful idle boot is the checked boot with the idle threads stored. -/
theorem bootFromPlatformCheckedWithIdleThreadsFor_ok_fold
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok ist) :
    ∃ base, bootFromPlatformChecked config = .ok base ∧ ist = cores.foldl storeIdleThread base := by
  have hNd := bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config ist h
  unfold bootFromPlatformCheckedWithIdleThreadsFor at h
  cases hBase : bootFromPlatformChecked config with
  | error e => rw [hBase] at h; simp [Except.bind] at h
  | ok base =>
      rw [hBase] at h
      simp only [Except.bind] at h
      by_cases hAff : bootAffinitiesDeclared cores config
      · simp only [hAff, if_true, if_pos hNd] at h
        exact ⟨base, rfl, by simpa using h.symm⟩
      · simp [hAff] at h

/-- **Every object the started boot holds, before its links, is one the boot
gives a label, an idle thread, an interrupt node or the boot VSpace root**:
the checked boot stores the configured objects and the boot root, the idle
fold the idle threads, the starts no object, the node install the nodes, and
the root-server stage its pages at its own ids. -/
theorem bootFromPlatformCheckedStartedFor_objId_cases
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (base started : IntermediateState)
    (hBase : bootFromPlatformCheckedWithIdleThreadsFor cores config = .ok base)
    (hStart : startInitialThreads config.initialThreads base = .ok started) (x : SeLe4n.ObjId)
    (hx : (installRootServer config
      (installIrqNodes (irqNodeLineCount config) started)).state.objects[x]? ≠ none) :
    x.toNat ∈ labelledBootObjIds config ∨ (∃ c, (idleThreadId c).toObjId = x) ∨
      isIrqNodeObjId InterruptLineSet.capacity x = true ∨
      ∃ v, config.bootVSpaceRoot = some v ∧ v.id = x := by
  have hRoot : (installIrqNodes (irqNodeLineCount config) started).state.objects[x]? ≠ none ∨
      x.toNat ∈ labelledBootObjIds config := by
    cases hr : config.rootServer with
    | none => simp only [installRootServer, hr] at hx; exact .inl hx
    | some r =>
      simp only [installRootServer, hr] at hx
      rcases installRootServerAt_cases r (installIrqNodes (irqNodeLineCount config) started) with
        e | ⟨t, cn, vs, hvs, hT, hC, hV, -, e⟩
      · rw [e] at hx; exact .inl hx
      · by_cases hk : ∃ i, i < rootServerPages ∧ r.objId i = x
        · obtain ⟨i, hi, rfl⟩ := hk
          refine .inr ?_
          unfold labelledBootObjIds
          rw [hr]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
        · refine .inl fun hp => hx ?_
          rw [e, recordBootPhysicalWrites_objects, createEntries_objects_ne _ _ _ ?_]
          · exact hp
          intro en hen hEq
          simp only [rootServerEntries, List.mem_cons, List.not_mem_nil, or_false] at hen
          rcases hen with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hk ⟨0, by decide, hEq⟩
          · exact hk ⟨1, by decide, hEq⟩
          · exact hk ⟨2, by decide, hEq⟩
          · exact hk ⟨3, by decide, hEq⟩
          · simp only at hEq; subst hEq; rw [hV] at hp; cases hp
          · simp only at hEq; subst hEq; rw [hC] at hp; cases hp
          · simp only at hEq; subst hEq; rw [hT] at hp; cases hp
  rcases hRoot with hI | hl
  · rw [installIrqNodes_objects] at hI
    split at hI
    · next hq =>
      refine .inr (.inr (.inl ?_))
      have hn : irqNodeLineCount config ≤ InterruptLineSet.capacity := by
        unfold irqNodeLineCount; exact Nat.min_le_right _ _
      simp only [isIrqNodeObjId, Bool.and_eq_true, decide_eq_true_eq] at hq ⊢
      omega
    · have hS : started.state.objectIndex = base.state.objectIndex :=
        startInitialThreads_induct (fun i => i.state.objectIndex = base.state.objectIndex)
          (fun i tid _ hP => by
            show (startInitialThreadOnCore i.state tid).objectIndex = _
            rw [startInitialThreadOnCore_frame i.state tid]
            exact hP)
          _ _ _ hStart rfl
      have hB : base.state.objects[x]? ≠ none :=
        (base.hLifecycleConsistent.index x).mp
          (hS ▸ (started.hLifecycleConsistent.index x).mpr hI)
      obtain ⟨B, hChecked, rfl⟩ := bootFromPlatformCheckedWithIdleThreadsFor_ok_fold cores config
        base hBase
      by_cases hIdle : ∃ c ∈ cores, (idleThreadId c).toObjId = x
      · obtain ⟨c, -, hc⟩ := hIdle
        exact .inr (.inl ⟨c, hc⟩)
      · rw [foldl_storeIdleThread_objects_frame_of_not_idle cores B x
          (fun c hc e => hIdle ⟨c, hc, e⟩)] at hB
        rcases bootFromPlatformChecked_ok_objId_cases config B hChecked x hB with
          ⟨e, he, rfl⟩ | hv
        · refine .inl ?_
          unfold labelledBootObjIds
          exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
        · exact .inr (.inr (.inr hv))
  · exact .inl hl

/-- **WS-SX SX53.1 part 3 (D87): the started boot's objects and free ids fit
the table** (`SystemState.idPoolsCounted`), from the configuration's placed
ranges (`objIdRangesPlaced`).  Each range's free ids and the objects inside it
fit the range; every object outside every range is an idle thread, an
interrupt node or the boot VSpace root, since every object the boot gives a
label lies in a range; and the ranges, the idle threads, the nodes and the
root together fit `maxObjects`.  With no range there is no free id, and the
object count is the budget's (`bootFromPlatformCheckedStartedFor_objectIndex_length_le`). -/
theorem bootFromPlatformCheckedStartedFor_idPoolsCounted
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (hNodup : cores.Nodup)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.idPoolsCounted := by
  have hLen := bootFromPlatformCheckedStartedFor_objectIndex_length_le cores hNodup config ist h
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hPl := config.wellFormed_objIdRangesPlaced
    (bootFromPlatformCheckedWithIdleThreadsFor_wellFormed cores config base hBase)
  have hPools : (linkBootCapabilities config (installRootServer config
      (installIrqNodes (irqNodeLineCount config) started))).state.idPools =
      bootIdPools config.objIdRanges config.asidSlotRanges (installRootServer config
        (installIrqNodes (irqNodeLineCount config) started)).state := by
    rw [linkBootCapabilities_state]
  have hIdx : (linkBootCapabilities config (installRootServer config
      (installIrqNodes (irqNodeLineCount config) started))).state.objectIndex =
      (installRootServer config (installIrqNodes (irqNodeLineCount config) started)).state.objectIndex := by
    rw [linkBootCapabilities_fields]
  unfold SystemState.idPoolsCounted idPoolsFreeCount
  rw [hPools, bootIdPools_toList]
  by_cases hE : config.objIdRanges = []
  · rw [hE]; simpa using hLen
  rw [hIdx]
  generalize hSt : installRootServer config (installIrqNodes (irqNodeLineCount config) started) = S
    at hIdx ⊢
  have hL : S.state.objectIndex.Nodup := S.hLifecycleConsistent.nodup
  have hF : ∀ p ∈ config.objIdRanges.map (bootIdPool (bootAsidSlotsOf config.objIdRanges config.asidSlotRanges) S.state), ∀ x ∈ p.free.toList,
      x ∉ S.state.objectIndex := by
    intro p hp x hx hxL
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    exact (S.hLifecycleConsistent.index x).mp hxL (mem_bootIdPool_free hx)
  have hMain := idPools_free_add_held_le _ hL hF
  have hSizes : ((config.objIdRanges.map (bootIdPool (bootAsidSlotsOf config.objIdRanges config.asidSlotRanges) S.state)).map (·.size)).sum =
      extentsTotalSize config.objIdRanges := by
    rw [extentsTotalSize_eq_sum, List.map_map]; rfl
  unfold objIdRangesPlaced at hPl
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.isEmpty_iff] at hPl
  obtain ⟨⟨⟨-, hTot⟩, -⟩, hLab⟩ := hPl
  have hLab' : ∀ x ∈ labelledBootObjIds config,
      config.objIdRanges.any (fun r => objIdInRange r x) = true := by
    rcases hLab with h0 | h0
    · exact absurd h0 hE
    · exact h0
  have hOut : ∀ x ∈ S.state.objectIndex.filter
      (fun x => !(config.objIdRanges.map (bootIdPool (bootAsidSlotsOf config.objIdRanges config.asidSlotRanges) S.state)).any (·.holds x)),
      x ∈ SeLe4n.Kernel.Concurrency.allCores.map (fun c => (idleThreadId c).toObjId) ++
        (List.range InterruptLineSet.capacity).map irqNodeId ++
        (config.bootVSpaceRoot.map (·.id)).toList := by
    intro x hx
    obtain ⟨hxL, hn⟩ := List.mem_filter.mp hx
    have hP := (S.hLifecycleConsistent.index x).mp hxL
    rw [← hSt] at hP
    rcases bootFromPlatformCheckedStartedFor_objId_cases cores config base started hBase hStart x hP
      with hl | ⟨c, rfl⟩ | hq | ⟨v, hv, rfl⟩
    · exfalso
      have hA := hLab' _ hl
      simp only [List.any_map, Function.comp_def, bootIdPool_holds, hA, Bool.not_true,
        Bool.false_eq_true] at hn
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨c, SeLe4n.Kernel.Concurrency.mem_allCores c, rfl⟩))
    · obtain ⟨hl, hk⟩ := irqNodeId_of_isIrqNodeObjId hq
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, List.mem_range.mpr hl, hk⟩))
    · exact List.mem_append_right _ (by simp [hv])
  have hOutLen := SeLe4n.Kernel.RobinHood.List.length_le_of_nodup_subset (hL.filter _) hOut
  have hO : (SeLe4n.Kernel.Concurrency.allCores.map (fun c => (idleThreadId c).toObjId) ++
      (List.range InterruptLineSet.capacity).map irqNodeId ++
      (config.bootVSpaceRoot.map (·.id)).toList).length ≤
      SeLe4n.Kernel.Concurrency.numCores + InterruptLineSet.capacity + 1 := by
    simp only [List.length_append, List.length_map, List.length_range,
      SeLe4n.Kernel.Concurrency.allCores_length]
    cases config.bootVSpaceRoot <;> simp
  have hSplit := length_filter_add_not
    (fun x => (config.objIdRanges.map (bootIdPool (bootAsidSlotsOf config.objIdRanges config.asidSlotRanges) S.state)).any (·.holds x)) S.state.objectIndex
  omega

/-- **WS-SX SX53.1 (D87): every boot untyped draws from a pool** — where ranges
are configured, each boot untyped's id lies in the range of one of the started
boot's pools, its label's (`PlatformConfig.wellFormed_bootUntypedsLabelled`),
so a retype from it draws its ids there and never finds no range. -/
theorem bootFromPlatformCheckedStartedFor_untypedsPooled
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist)
    (hRanges : config.objIdRanges ≠ []) :
    ∀ e ∈ config.initialObjects, ∀ ut, e.obj = .untyped ut →
      ∃ (k : Nat) (p : ObjIdPool), ist.state.idPools[k]? = some p ∧ p.holds e.id = true := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hL := config.wellFormed_bootUntypedsLabelled
    (bootFromPlatformCheckedWithIdleThreadsFor_wellFormed cores config base hBase)
  intro e he ut hu
  unfold bootUntypedsLabelled at hL
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true] at hL
  rcases hL.2 with hE | hAll
  · exact absurd hE hRanges
  have hE := hAll e he
  simp only [hu, untypedLabelled, List.any_eq_true, Bool.and_eq_true] at hE
  obtain ⟨rp, hrp, hIn, -⟩ := hE
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (List.of_mem_zip hrp).1
  refine ⟨k, bootIdPool (bootAsidSlotsOf config.objIdRanges config.asidSlotRanges)
    (installRootServer config (installIrqNodes (irqNodeLineCount config) started)).state rp.1,
    ?_, ?_⟩
  · rw [linkBootCapabilities_state]
    show (bootIdPools config.objIdRanges config.asidSlotRanges _)[k]? = _
    rw [bootIdPools_getElem?, hk]; rfl
  · simpa [ObjIdPool.holds, bootIdPool, ObjIdPool.ofRangeWith, objIdInRange] using hIn

/-- **WS-SX SX53.2 part 6 (D88): a boot pool's range is a configured range, and
its ASID slots are none or the slot range aligned with it.** -/
theorem bootIdPools_extents (ranges slotRanges : List (Nat × Nat)) (st : SystemState)
    (k : Nat) (p : ObjIdPool) (hp : (bootIdPools ranges slotRanges st)[k]? = some p) :
    (p.base, p.size) ∈ ranges ∧
      (p.asidSlotCount = 0 ∨
        ((p.base, p.size), (p.asidSlotBase, p.asidSlotCount)) ∈ ranges.zip slotRanges) := by
  rw [bootIdPools_getElem?] at hp
  cases hr : ranges[k]? with
  | none => rw [hr] at hp; cases hp
  | some r =>
    rw [hr] at hp
    simp only [Option.map_some, Option.some.injEq] at hp
    subst hp
    simp only [bootIdPool, ObjIdPool.ofRangeWith]
    refine ⟨List.mem_of_getElem? hr, ?_⟩
    rcases bootAsidSlotsOf_cases ranges slotRanges r with h0 | hm
    · left; rw [h0]
    · right; exact hm

/-- **WS-SX SX53.2 part 6 (D88): the started boot's pools are labelled** under
a labeling constant on the configuration's id ranges whose slot ranges carry
their id ranges' labels (a binding's `labelingConstant` and `asidLabelsAgree`):
every id a range holds carries its first id's label, and so does every slot of
the ASID pool table the range's label owns, so a pool MakePool makes there
carries its untyped's label. -/
theorem bootFromPlatformCheckedStartedFor_idPoolsLabelled
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist)
    {d : SeLe4n.Kernel.DeploymentLabeling}
    (hL : labelingConstantOnRanges d config.objIdRanges)
    (hA : asidSlotLabelsAgree d config.objIdRanges config.asidSlotRanges) :
    SeLe4n.Kernel.idPoolsLabelled (SeLe4n.Kernel.deploymentLabelingContext d) ist.state := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  refine SeLe4n.Kernel.idPoolsLabelled_deployment (ranges := config.objIdRanges)
    (slotRanges := config.asidSlotRanges) (fun r hr x h1 h2 => (hL r hr x h1 h2).1)
    (fun p hp j h1 h2 => hA p hp j h1 h2) (fun k p hp => ?_)
  rw [linkBootCapabilities_state] at hp
  exact bootIdPools_extents _ _ _ k p hp

/-- **WS-BP BP7.11**: **the state the started boot installs satisfies the
proof-layer invariant bundle** — the idle boot's argument, applied to the state
after the starts and the linking, because the starts keep what it reads and the
linking leaves a sound tree. -/
theorem bootFromPlatformCheckedStartedFor_proofLayerInvariantBundle
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (hNodup : cores.Nodup)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    Architecture.proofLayerInvariantBundle ist.state :=
  proofLayerInvariantBundle_of_bootLinkedShape ist
    (bootFromPlatformCheckedStartedFor_bootLinkedShape cores config ist h)
    (bootFromPlatformCheckedStartedFor_idPoolsSound cores config ist h).1
    (bootFromPlatformCheckedStartedFor_idPoolsSound cores config ist h).2
    (bootFromPlatformCheckedStartedFor_idPoolsCounted cores hNodup config ist h)

/-- **An object of boot shape holds no binding word**: a boot thread is unbound,
a boot context bound to no thread and a boot notification to no context. -/
theorem bindingFreeObject_of_bootObjectShapeOffLinks {o : KernelObject}
    (h : bootObjectShapeOffLinks o) : bindingFreeObject o := by
  cases o with
  | tcb t =>
    have hU := ((h.2.2.2.1 t rfl).2.2.2.2.2.2.1 : t.schedContextBinding = .unbound)
    show t.scBindingScCode = 0
    unfold TCB.schedContextBinding SchedContextBinding.ofCodes at hU
    split at hU
    · assumption
    · split at hU <;> cases hU
  | schedContext sc =>
    have hB := ((h.2.2.2.2.2.1 sc rfl).2.1 : sc.boundThread = none)
    show sc.boundThreadCode = 0
    unfold SchedContext.boundThread SeLe4n.ThreadId.ofOptCode at hB
    split at hB
    · assumption
    · cases hB
  | notification n => exact (h.2.1 n rfl).2.2.2.2
  | _ => trivial

/-- WS-SX SX10.1: **the state the started boot installs has equal binding
labels under every labelling** — the base case of the equal-binding-labels
invariant.  The checked boot refuses a configured thread bound or lent a
context, a configured context bound to a thread and a configured notification
bound to a context (`bootSafeObjectCheck`), and builds none of the three: the
idle threads, the started threads, the interrupt nodes and the root server
are unbound.  So the installed state holds no binding pair, and no labelling
can make one unequal. -/
theorem bootFromPlatformCheckedStartedFor_bindingLabelsEqual
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) (ctx : LabelingContext) :
    bindingLabelsEqual ctx ist.state :=
  bindingLabelsEqual_of_unbound (fun k o hk => bindingFreeObject_of_bootObjectShapeOffLinks
    ((bootFromPlatformCheckedStartedFor_bootLinkedShape cores config ist h).1 k o hk)) ctx

/-- WS-SX SX11.1: **the state the started boot installs blocks no thread**, so
under every labelling each thread blocked on an endpoint has the endpoint's
label — the base case of `endpointWaitersLabelsEqual`.  Every boot thread is of
boot shape, whose IPC state is `.ready` (`bootTcbShape`): the configured
threads (`bootSafeTcbCheck`), the idle threads and the started threads alike,
so the predicate's antecedent is empty. -/
theorem bootFromPlatformCheckedStartedFor_endpointWaitersLabelsEqual
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) (ctx : LabelingContext) :
    endpointWaitersLabelsEqual ctx ist.state := by
  have hReady : ∀ tid t, lookupTcb ist.state tid = some t → t.ipcState = .ready :=
    fun tid t hLook => (((bootFromPlatformCheckedStartedFor_bootLinkedShape cores config
      ist h).1 _ _ (lookupTcb_some_objects _ tid t hLook)).2.2.2.1 t rfl).2.1
  refine ⟨blockedSenderLabelsEqual_of_none_blocked fun tid t epId hL => ?_,
    blockedReceiverLabelsEqual_of_none_blocked fun tid t epId hL => ?_⟩
  · rw [hReady tid t hL]; exact ⟨by simp, by simp⟩
  · rw [hReady tid t hL]; simp

/-- WS-SX SX24 (D46): **the state the started boot installs links no thread
into an endpoint queue**, so under every labelling every endpoint queue's ends
and every thread's endpoint-queue neighbours carry the label the agreement asks
for — the base case of `endpointQueueLabelsAgree`, the third part of
`QueueLabelsStage`'s domain.  Every boot endpoint's queues are empty and every
boot thread's endpoint-queue links are clear (`bootObjectShapeOffLinks`), so
each clause's antecedent is empty. -/
theorem bootFromPlatformCheckedStartedFor_endpointQueueLabelsAgree
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) (ctx : LabelingContext) :
    endpointQueueLabelsAgree ctx ist.state := fun k o hk => by
  have hS := (bootFromPlatformCheckedStartedFor_bootLinkedShape cores config ist h).1 k o hk
  cases o with
  | endpoint ep =>
    obtain ⟨hSH, hST, hRH, hRT, -⟩ := hS.1 ep rfl
    exact ⟨⟨fun t ht => (by rw [hSH] at ht; cases ht), fun t ht => (by rw [hST] at ht; cases ht)⟩,
      ⟨fun t ht => (by rw [hRH] at ht; cases ht), fun t ht => (by rw [hRT] at ht; cases ht)⟩⟩
  | tcb t =>
    have hT := hS.2.2.2.1 t rfl
    exact ⟨fun u hu => (by rw [hT.2.2.2.1] at hu; cases hu),
      fun u hu => (by rw [hT.2.2.1] at hu; cases hu)⟩
  | _ => trivial

/-- WS-ZA ZA6.8: **the state the started boot installs keeps no linked thread
current or resident** — the first entry's precondition for
`syscallDispatchEntryState_preserves_yieldLinkedNotResident` and its siblings. -/
theorem bootFromPlatformCheckedStartedFor_yieldLinkedNotResident
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.yieldLinkedNotResident :=
  yieldLinkedNotResident_of_bootLinkedShape ist
    (bootFromPlatformCheckedStartedFor_bootLinkedShape cores config ist h)

/-- WS-ZA ZA6.37: **the state the started boot installs satisfies
`faultRecordParked`**: no thread it holds carries a fault record (the boot refuses
a configured one, `bootSafeTcbCheck`), so the first entry starts from a state the
invariant holds of. -/
theorem bootFromPlatformCheckedStartedFor_faultRecordParked
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ist.state.faultRecordParked :=
  faultRecordParked_of_bootLinkedShape ist
    (bootFromPlatformCheckedStartedFor_bootLinkedShape cores config ist h)

/-- WS-ZA ZA5.4 part 36: **the state the started boot installs satisfies the
untyped memory invariant.**  Every capability is a configured one at free index
0 (`bootFromPlatformCheckedWithIdleThreadsFor_ok_freeIndexZero`), no untyped
records a child and none is named from two slots
(`bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedsUncarved`,
`…_ok_untypedCapUnique`); the starts write no capability slot and no untyped,
and the linking writes derivation links and the tree alone. -/
theorem bootFromPlatformCheckedStartedFor_untypedMemoryInvariant
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    untypedMemoryInvariant ist.state := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hSole := startInitialThreads_untypedsSole _ _ _ hStart
    ⟨bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedCapUnique cores config base hBase,
      bootFromPlatformCheckedWithIdleThreadsFor_ok_untypedsUncarved cores config base hBase⟩
  have hIdx : ∀ r c, started.state.slotCapAt r = some c → c.freeIndex = 0 :=
    startInitialThreads_induct (fun i => ∀ r c, i.state.slotCapAt r = some c → c.freeIndex = 0)
      (fun i tid _ hP r c hc => by
        have hc' : (startInitialThreadOnCore i.state tid).slotCapAt r = some c := hc
        exact hP r c ((startInitialThreadOnCore_slotCapAt_of_ne_none i.state tid i.hAllTables.objects.1 r
          (by rw [hc']; exact Option.some_ne_none _)).symm.trans hc'))
      _ _ _ hStart (bootFromPlatformCheckedWithIdleThreadsFor_ok_freeIndexZero cores config base hBase)
  have hFresh := bootFromPlatformCheckedStartedFor_irqNodesFresh cores config base started hBase hStart
  have hCI : ∀ r, (installIrqNodes (irqNodeLineCount config) started).state.slotCapAt r =
      started.state.slotCapAt r := fun r => congrFun (installIrqNodes_slotCapAt hFresh) r
  have hUI := installIrqNodes_getUntyped? hFresh (n := irqNodeLineCount config) (ist := started)
  have hA := linkBootCapabilities_agree config
    (installRootServer config (installIrqNodes (irqNodeLineCount config) started))
  have hIdxM := installRootServer_freeIndexZero config (installIrqNodes (irqNodeLineCount config) started)
    (fun r c hc => hIdx r c ((hCI r).symm.trans hc))
  have hUtM := installRootServer_getUntyped? config (installIrqNodes (irqNodeLineCount config) started)
  have hBack : ∀ {r u}, SystemState.untypedCapAt
      (linkBootCapabilities config (installRootServer config
        (installIrqNodes (irqNodeLineCount config) started))).state.slotCapAt
      (linkBootCapabilities config (installRootServer config
        (installIrqNodes (irqNodeLineCount config) started))).state.getUntyped? r u →
      SystemState.untypedCapAt started.state.slotCapAt started.state.getUntyped? r u :=
    fun {r u} ⟨c, hc, ht, hu⟩ => by
      obtain ⟨c', hc', ht', hu'⟩ := installRootServer_untypedCapAt config _ r u
        ⟨c, (hA.slotCapAt r).symm.trans hc, ht, hA.getUntyped? ▸ hu⟩
      exact ⟨c', (hCI r).symm.trans hc', ht', hUI ▸ hu'⟩
  exact untypedMemoryInvariant_of_pristine
    (fun r c hc => hIdxM r c ((hA.slotCapAt r).symm.trans hc))
    (fun u U hU => hSole.2 u U (by rw [← hUI, ← hUtM, ← hA.getUntyped?]; exact hU))
    (fun u r r' hr hr' => hSole.1 u r r' (hBack hr) (hBack hr'))

/-- **WS-SX SX5.3 (D15): the end-to-end bridge for the state the boot entry
installs** — the started boot's state with the physical writes it owes
performed and its ledger drained (`drainBootPhysicalWrites`,
`Platform.FFI.bootAndInitialiseFromPlatformOn`): the bundle, and the frozen
bundle of its freeze. -/
theorem bootToRuntime_invariantBridge_installed
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (hNodup : cores.Nodup)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    Architecture.proofLayerInvariantBundle (drainBootPhysicalWrites ist).state ∧
    SeLe4n.Model.apiInvariantBundle_frozen (SeLe4n.Model.freeze (drainBootPhysicalWrites ist)) :=
  let hBundle := proofLayerInvariantBundle_drainBootPhysicalWrites ist
    (bootFromPlatformCheckedStartedFor_proofLayerInvariantBundle cores hNodup config ist h)
  ⟨hBundle, SeLe4n.Model.freeze_preserves_invariants _ hBundle⟩

/-- **WS-BP BP7.11**: the started boot dispatches nothing — every core's current
slot is still `none`, so each core's first scheduling point is what selects. -/
theorem bootFromPlatformCheckedStartedFor_currentOnCore
    (cores : List SeLe4n.Kernel.Concurrency.CoreId)
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist)
    (c : SeLe4n.Kernel.Concurrency.CoreId) :
    ist.state.scheduler.currentOnCore c = none := by
  obtain ⟨_, _, _, _, ⟨rq, re, rp, hSch⟩, _⟩ :=
    bootFromPlatformCheckedStartedFor_bootLinkedShape cores config ist h
  rw [hSch]
  exact (default_state_perCoreInitialized c).1

-- ============================================================================
-- §4  The classification, the started threads, and what the stage frames
-- ============================================================================

/-- **WS-BP BP7.11**: **every named thread is started** — queued on some core
and stored `.Ready` — on the state a successful stage leaves.  Each start
starts its own thread (`Kernel.startInitialThreadOnCore_threadStarted`) and
leaves every earlier one started
(`Kernel.startInitialThreadOnCore_preserves_threadStarted`). -/
theorem startInitialThreads_ok_started :
    ∀ (L : List SeLe4n.ThreadId) (ist ist' : IntermediateState),
      ist.state.runQueueRefined →
      startInitialThreads L ist = .ok ist' → ∀ tid ∈ L, threadStarted ist'.state tid := by
  intro L
  induction L with
  | nil => intro _ _ _ _ tid hMem; cases hMem
  | cons tid rest ih =>
    intro ist ist' hR h tid' hMem
    unfold startInitialThreads at h
    split at h
    · rename_i hStart
      rcases List.mem_cons.mp hMem with rfl | hRest
      · exact startInitialThreads_induct (fun i => threadStarted i.state tid')
          (fun i t hs hP => startInitialThreadOnCore_preserves_threadStarted hs i.hAllTables.objects.1 hP)
          rest _ _ h (startInitialThreadOnCore_threadStarted hStart ist.hAllTables.objects.1 hR)
      · exact ih _ _ (startInitialThreadOnCore_runQueueRefined _ _ ist.hAllTables.objects.1 hR) h tid' hRest
    · cases h

/-- **WS-BP BP7.11**: ...on the started boot, every thread the configuration
names. -/
theorem bootFromPlatformCheckedStartedFor_started
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    ∀ tid ∈ config.initialThreads, threadStarted ist.state tid := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  obtain ⟨_, _, _, _, _, hRun, _⟩ := bootFromPlatformCheckedWithIdleThreadsFor_bootStartShape cores
    config base hBase
  have hFresh := bootFromPlatformCheckedStartedFor_irqNodesFresh cores config base started hBase hStart
  exact fun tid hT => threadStarted_of_agree (linkBootCapabilities_agree config _)
    (installRootServer_threadStarted
      (installIrqNodes_threadStarted hFresh (startInitialThreads_ok_started _ _ _ hRun hStart tid hT)))

/-- **WS-BP BP7.11**: **the started boot keeps the full thread-state
classification** — the idle boot's (`bootFromPlatformCheckedWithIdleThreads_threadStateConsistent`)
carried across every start, which stores a started thread `.Ready` exactly as
it queues it. -/
theorem bootFromPlatformCheckedStartedFor_allCores_threadStateConsistent
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor SeLe4n.Kernel.Concurrency.allCores config = .ok ist) :
    threadStateConsistent ist.state := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok _ config ist h
  obtain ⟨_, _, _, _, _, hRun, _⟩ := bootFromPlatformCheckedWithIdleThreadsFor_bootStartShape _
    config base hBase
  have hFresh := bootFromPlatformCheckedStartedFor_irqNodesFresh _ config base started hBase hStart
  rw [bootFromPlatformCheckedWithIdleThreadsFor_allCores] at hBase
  refine threadStateConsistent_of_agree (linkBootCapabilities_agree config _)
    (linkBootCapabilities_scheduler config _)
    (installRootServer_threadStateConsistent (installIrqNodes_threadStateConsistent hFresh ?_))
  exact (startInitialThreads_induct (fun i => i.state.runQueueRefined ∧ threadStateConsistent i.state)
    (fun i t hs hP => ⟨startInitialThreadOnCore_runQueueRefined _ _ i.hAllTables.objects.1 hP.1,
      startInitialThreadOnCore_preserves_threadStateConsistent hs i.hAllTables.objects.1 hP.1 hP.2⟩)
    _ _ _ hStart ⟨hRun, bootFromPlatformCheckedWithIdleThreads_threadStateConsistent config base hBase⟩).2

/-- **WS-BP BP7.11**: ...and with it the inactive-flag relation the live
decisions read. -/
theorem bootFromPlatformCheckedStartedFor_allCores_threadInactiveFlagConsistent
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor SeLe4n.Kernel.Concurrency.allCores config = .ok ist) :
    threadInactiveFlagConsistent ist.state :=
  threadStateConsistent_implies_threadInactiveFlagConsistent _
    (bootFromPlatformCheckedStartedFor_allCores_threadStateConsistent config ist h)

/-- **The start of a startable thread is a run-queue stage off the contexts it
holds** (WS-ZA ZA6.33): the `.Ready` mark leaves its run links alone, and the
wake that follows queues a thread no core runs, now active.  The mark
unsuspends the thread, so a context it holds has its refill obligations read
anew (`RunQueueFrameStage.updateTcb_heldBy`). -/
theorem startInitialThreadOnCore_runQueueStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (hs : initialThreadStartable st tid = true) :
    SystemState.RunQueueFrameStage (SystemState.HeldBy st tid) st
      (startInitialThreadOnCore st tid) :=
  SystemState.RunQueueFrameStage.of_invExt fun hInv => by
    obtain ⟨tcb, hT, -, -, -, -, hRun⟩ := initialThreadStartable_spec hs
    unfold startInitialThreadOnCore
    refine (SystemState.RunQueueFrameStage.updateTcb_heldBy st tid
      (f := fun t => { t with threadState := .Ready }) (fun _ _ => rfl)).trans
      ((enqueueRunnableOnCore_runQueueStage _ _ tid ?_ ?_
        (fun x hx => by
          rw [SystemState.updateTcb_getTcb?_self _ _ _ hInv, hT] at hx
          cases hx; exact homedOn_determineTargetCore st tid tcb hT)).toFrame _)
    · have h0 : st.currentNowhere tid := fun c hc => by
        simp only [runningOnSomeCore, SeLe4n.Kernel.Concurrency.allCores,
          List.any_eq_false] at hRun
        exact hRun c (List.mem_finRange c) (by simp [hc])
      exact SystemState.currentNowhere.of_scheduler_eq
        (by rw [SystemState.updateTcb_scheduler]) h0
    · refine ⟨{ tcb with threadState := .Ready }, ?_, by simp [TCB.Active]⟩
      rw [SystemState.updateTcb_getTcb?_self _ _ _ hInv, hT]; rfl

/-- **The started boot keeps every current thread off the run queues** — the
idle boot's `currentDequeuedUnique`
(`bootFromPlatformCheckedWithIdleThreads_currentDequeuedUnique`) carried across
every start, each a run-queue stage. -/
theorem bootFromPlatformCheckedStartedFor_allCores_currentDequeuedUnique
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedStartedFor SeLe4n.Kernel.Concurrency.allCores config = .ok ist) :
    ist.state.runQueueRefined ∧ ist.state.currentDequeuedUnique := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok _ config ist h
  obtain ⟨_, _, _, _, _, hRun, _⟩ := bootFromPlatformCheckedWithIdleThreadsFor_bootStartShape _
    config base hBase
  have hFresh := bootFromPlatformCheckedStartedFor_irqNodesFresh _ config base started hBase hStart
  rw [bootFromPlatformCheckedWithIdleThreadsFor_allCores] at hBase
  have hA := linkBootCapabilities_agree config
    (installRootServer config (installIrqNodes (irqNodeLineCount config) started))
  have hSch : (linkBootCapabilities config (installRootServer config
      (installIrqNodes (irqNodeLineCount config) started))).state.scheduler = started.state.scheduler :=
    (linkBootCapabilities_scheduler config _).trans
      ((installRootServer_scheduler _ _).trans (installIrqNodes_scheduler _ _))
  have hTcb := installIrqNodes_getTcb? hFresh
  have hRL : ∀ c t, (linkBootCapabilities config (installRootServer config
      (installIrqNodes (irqNodeLineCount config) started))).state.runLinkOn c t =
      started.state.runLinkOn c t := fun c t =>
    (runLinkOn_of_agree hA c t).trans ((installRootServer_runLinkOn _ _ c t).trans
      (SystemState.runLinkOn_of_getTcb? (hTcb t) c))
  suffices hP : started.state.runQueueRefined ∧ started.state.currentDequeuedUnique from
    ⟨SystemState.runQueueRefined_of_frame hRL (by rw [hSch]) (by rw [hSch]) hP.1,
     SystemState.currentDequeuedUniqueExcept_of_eq (by rw [hSch]) hRL
      (((SystemState.StateMono.of_getTcb hTcb).trans (installRootServer_stateMono _ _)).trans
        (stateMono_of_agree hA)) hP.2⟩
  exact startInitialThreads_induct
    (fun i => i.state.runQueueRefined ∧ i.state.currentDequeuedUnique)
    (fun i t hs hP => by
      have hS := startInitialThreadOnCore_runQueueStage _ _ hs
      have hR' := (hS.1.links i.hAllTables.objects.1 hP.1).2
      exact ⟨hR', hS.2.1 none i.hAllTables.objects.1 hP.1 hR' hP.2⟩)
    _ _ _ hStart
    ⟨hRun, bootFromPlatformCheckedWithIdleThreads_currentDequeuedUnique config base hBase⟩

/-- **WS-BP BP7.11** (frame): the starts write the object store and the
scheduler, and nothing else — the machine the boot configured is the machine it
installs. -/
theorem startInitialThreads_machine :
    ∀ (L : List SeLe4n.ThreadId) (ist ist' : IntermediateState),
      startInitialThreads L ist = .ok ist' → ist'.state.machine = ist.state.machine := by
  intro L ist ist' h
  exact startInitialThreads_induct (fun i => i.state.machine = ist.state.machine)
    (fun i t _ hP => by
      show (startInitialThreadOnCore i.state t).machine = _
      rw [startInitialThreadOnCore_frame i.state t]; exact hP)
    L ist ist' h rfl

/-- **WS-BP BP7.11** (frame): every object that is not a TCB is where the idle
boot put it. -/
theorem startInitialThreads_objects_of_nonTcb (L : List SeLe4n.ThreadId)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (k : SeLe4n.ObjId) (obj : KernelObject) (hNot : ∀ t, obj ≠ .tcb t)
    (hObj : ist.state.objects[k]? = some obj) :
    ist'.state.objects[k]? = some obj :=
  startInitialThreads_induct (fun i => i.state.objects[k]? = some obj)
    (fun i _ _ hP => startInitialThreadOnCore_objects_of_nonTcb _ _ i.hAllTables.objects.1 _ _ hNot hP)
    L ist ist' h hObj

/-- **WS-BP BP7.11** (frame): every thread that resolved still resolves. -/
theorem startInitialThreads_getTcb?_isSome (L : List SeLe4n.ThreadId)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (t : SeLe4n.ThreadId) (hT : (ist.state.getTcb? t).isSome = true) :
    (ist'.state.getTcb? t).isSome = true :=
  startInitialThreads_induct (fun i => (i.state.getTcb? t).isSome = true)
    (fun i _ _ hP => startInitialThreadOnCore_getTcb?_isSome _ _ _ i.hAllTables.objects.1 hP)
    L ist ist' h hT

/-- **WS-BP BP7.11**: the labeling's declared witnesses, installed on the idle
boot, are installed on the started one. -/
theorem startInitialThreads_preserves_declaredWitnessesInstalled (L : List SeLe4n.ThreadId)
    (ist ist' : IntermediateState) (h : startInitialThreads L ist = .ok ist')
    (ctx : LabelingContext) (hW : declaredWitnessesInstalled ist.state ctx = true) :
    declaredWitnessesInstalled ist'.state ctx = true := by
  unfold declaredWitnessesInstalled at hW ⊢
  cases hSep : ctx.separatedThreads with
  | none => rw [hSep] at hW; exact hW
  | some p =>
    rw [hSep] at hW
    simp only [Bool.and_eq_true] at hW ⊢
    exact ⟨startInitialThreads_getTcb?_isSome L ist ist' h _ hW.1,
      startInitialThreads_getTcb?_isSome L ist ist' h _ hW.2⟩

/-- **WS-BP BP7.11**: a list of distinct threads, each startable on the state
the stage begins from, is started in full — the stage is the fold of the start,
with no refusal. -/
theorem startInitialThreads_eq_foldl :
    ∀ (L : List SeLe4n.ThreadId) (ist : IntermediateState), L.Nodup →
      (∀ tid ∈ L, initialThreadStartable ist.state tid = true) →
      startInitialThreads L ist = .ok (L.foldl startInitialThread ist) := by
  intro L
  induction L with
  | nil => intro _ _ _; rfl
  | cons tid rest ih =>
    intro ist hNodup hAll
    have hHead := hAll tid (List.mem_cons_self ..)
    unfold startInitialThreads
    rw [if_pos hHead, List.foldl_cons]
    apply ih _ (List.nodup_cons.mp hNodup).2
    intro tid' hMem
    have hNe : tid' ≠ tid := fun hEq => (List.nodup_cons.mp hNodup).1 (hEq ▸ hMem)
    exact initialThreadStartable_of_start_ne hNe ist.hAllTables.objects.1
      (hAll tid' (List.mem_cons_of_mem _ hMem))

/-- **WS-BP BP7.11**: **on the all-cores idle boot, a configured thread is
startable** exactly when its own record allows it — a positive time slice and no
inherited boost.  Everything else is the boot's: the thread resolves, it is on no
queue (the idle boot queues nothing) and on no current slot, and the idle boot's classification makes it
`.Inactive` because it is unplaced and `.ready`. -/
theorem bootFromPlatformCheckedWithIdleThreads_initialThreadStartable
    (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformCheckedWithIdleThreads config = .ok ist)
    (tid : SeLe4n.ThreadId) (tcb : TCB) (hT : ist.state.getTcb? tid = some tcb)
    (hNotIdle : ∀ c, tid ≠ idleThreadId c)
    (hSlice : 0 < tcb.timeSlice) (hBoost : tcb.pipBoost = none) :
    initialThreadStartable ist.state tid = true := by
  have hRun : runningOnSomeCore ist.state tid = false := by
    unfold runningOnSomeCore
    rw [List.any_eq_false]
    intro c _
    rw [bootFromPlatformCheckedWithIdleThreads_currentAllNone config ist h c]
    simp
  have hQ : runnableOnSomeCore ist.state tid = false := by
    unfold runnableOnSomeCore
    rw [List.any_eq_false]
    intro c _ hMem
    rw [(bootFromPlatformCheckedWithIdleThreads_runQueueRefined config ist h c).queuedOn] at hMem
    exact bootFromPlatformCheckedWithIdleThreads_not_mem_runQueueOnCore config ist h c tid
      ((SeLe4n.Kernel.RunQueue.mem_toList_iff_mem _ _).mpr hMem)
  have hI : isIdleThreadId tid = false := by
    cases hI : isIdleThreadId tid
    · rfl
    · obtain ⟨c, hc⟩ := (isIdleThreadId_iff tid).mp hI
      exact absurd hc (hNotIdle c)
  have hObj := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  have hCons := bootFromPlatformCheckedWithIdleThreads_threadStateConsistent config ist h _ _ hObj
  rw [← bootFromPlatformCheckedWithIdleThreadsFor_allCores] at h
  have hIpc := (bootFromPlatformCheckedWithIdleThreadsFor_ok_tcb_quiescent _ config ist h _ _ hObj).1
  have hInactive : tcb.threadState = .Inactive := by
    rw [hCons]
    unfold inferThreadState threadRunningOnSomeCore threadQueuedOnSomeCore
    have hEta : (⟨tid.toObjId.toNat⟩ : SeLe4n.ThreadId) = tid := rfl
    rw [hEta, hRun, hQ, hI, hIpc]
    rfl
  unfold initialThreadStartable
  rw [hT, hRun, hQ, hI]
  simp [hInactive, hBoost, hSlice]

end SeLe4n.Platform.Boot
