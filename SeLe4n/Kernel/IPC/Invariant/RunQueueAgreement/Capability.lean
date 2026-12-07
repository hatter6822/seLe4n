/-
Copyright (c) 2026 seLe4n contributors. All rights reserved.
Released under GPL-3.0-or-later license as described in the file LICENSE.
-/
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Endpoint
import SeLe4n.Kernel.API
import SeLe4n.Kernel.IPC.Invariant.DispatchArmPreservation
import SeLe4n.Kernel.SlotConfinement.MemoryArms
import SeLe4n.Kernel.SchedContext.NotificationLink

/-!
# Capability, VSpace, untyped and service arms keep the run-queue link agreement

WS-ZA ZA4.5 part 2.  These arms write CNodes, the derivation tree, VSpace roots,
frames, untyped objects and the service registry, and at most a pending
message of a blocked thread: no run queue, no queue end and no thread's
run-queue entry.  Each is a `RunQueueStage` (`SystemState.RunQueueStage`).
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Model.SystemState (RunQueueStage)

/-- A step whose every object slot gives the run-queue entries it gave and is
rewritten monotonely, and which writes no run queue and no end. -/
theorem _root_.SeLe4n.Model.SystemState.RunQueueStage.of_slots {st st' : SystemState}
    (h : st.objects.invExt → st'.objects.invExt ∧
      (∀ (oid : SeLe4n.ObjId) (c : Concurrency.CoreId), SystemState.objRunLinkOn st'.objects[oid]? c =
        SystemState.objRunLinkOn st.objects[oid]? c) ∧
      (∀ oid : SeLe4n.ObjId, SystemState.slotStateMono st.objects[oid]? st'.objects[oid]?) ∧
      st'.scheduler = st.scheduler)
    (hR : st.objects.invExt → ∀ (oid : SeLe4n.ObjId) (c : Concurrency.CoreId),
      SystemState.objReleaseLinkOn st'.objects[oid]? c = SystemState.objReleaseLinkOn st.objects[oid]? c)
    (hV : st.objects.invExt → ∀ oid : SeLe4n.ObjId,
      objRefillView st'.objects[oid]? = objRefillView st.objects[oid]?)
    (hY : st.objects.invExt → ∀ oid : SeLe4n.ObjId,
      objYieldCodes st'.objects[oid]? = objYieldCodes st.objects[oid]?)
    (hN : st.objects.invExt → NotificationLinksKept st' st)
    (hRes : st'.machine.residentCode = st.machine.residentCode) :
    RunQueueStage st st' :=
  have hL : st.objects.invExt → ∀ c t, st'.runLinkOn c t = st.runLinkOn c t := fun hInv c t => by
    rw [SystemState.runLinkOn_eq_objRunLinkOn, SystemState.runLinkOn_eq_objRunLinkOn]
    exact (h hInv).2.1 _ c
  ⟨.of_frames (fun hInv r => ⟨(h hInv).1,
      SystemState.runQueueRefined_of_frame (hL hInv) (by rw [(h hInv).2.2.2])
        (by rw [(h hInv).2.2.2]) r⟩)
      (fun hInv => ⟨.of_objReleaseLinkOn (hR hInv), by rw [(h hInv).2.2.2]⟩)
      (fun hInv => .of_eq (hV hInv)) hY hN hRes,
    fun _ hInv _ _ d => SystemState.currentDequeuedUniqueExcept_of_eq (by rw [(h hInv).2.2.2])
      (hL hInv) (SystemState.StateMono.of_slots (h hInv).2.2.1) d,
    fun hInv _ => SystemState.StateMono.of_slots (h hInv).2.2.1⟩

/-- A write confined to VSpace roots and page tables moves no thread's run-queue
entry. -/
theorem vspaceObjectOnlyWrite_runQueueStage {st st' : SystemState}
    (h : st.objects.invExt →
      st'.objects.invExt ∧ vspaceObjectOnlyWrite st st' ∧ st'.scheduler = st.scheduler)
    (hRes : st'.machine.residentCode = st.machine.residentCode) :
    RunQueueStage st st' :=
  RunQueueStage.of_slots (fun hInv =>
    have ⟨hI, hW, hS⟩ := h hInv
    ⟨hI, fun oid c => by
      rcases hW oid with e | ⟨⟨r, h1⟩, ⟨r', h2⟩⟩ | ⟨_, _, h1, h2, -⟩
      · rw [e]
      · rw [h1, h2]; rfl
      · rw [h1, h2]; rfl, fun oid => by
      rcases hW oid with e | ⟨⟨r, h1⟩, ⟨r', h2⟩⟩ | ⟨_, _, h1, h2, -⟩
      · exact SystemState.slotStateMono.of_eq e
      · exact SystemState.slotStateMono.of_obj h2
          (SystemState.objStateMono_nonTcb (by rw [h1]; rfl) rfl)
      · exact SystemState.slotStateMono.of_obj h2
          (SystemState.objStateMono_nonTcb (by rw [h1]; rfl) rfl), hS⟩)
    (fun hInv oid c => by
      rcases (h hInv).2.1 oid with e | ⟨⟨r, h1⟩, ⟨r', h2⟩⟩ | ⟨_, _, h1, h2, -⟩
      · rw [e]
      · rw [h1, h2]; rfl
      · rw [h1, h2]; rfl)
    (fun hInv oid => by
      rcases (h hInv).2.1 oid with e | ⟨⟨r, h1⟩, ⟨r', h2⟩⟩ | ⟨_, _, h1, h2, -⟩
      · rw [e]
      · rw [h1, h2]; rfl
      · rw [h1, h2]; rfl)
    (fun hInv oid => by
      rcases (h hInv).2.1 oid with e | ⟨⟨r, h1⟩, ⟨r', h2⟩⟩ | ⟨_, _, h1, h2, -⟩
      · rw [e]
      · rw [h1, h2]; rfl
      · rw [h1, h2]; rfl)
    (fun hInv oid => by
      rcases (h hInv).2.1 oid with e | ⟨⟨r, h1⟩, ⟨r', h2⟩⟩ | ⟨_, _, h1, h2, -⟩
      · rw [e]
      · rw [h1, h2]; rfl
      · rw [h1, h2]; rfl) hRes

/-- A write confined to VSpace roots moves no thread's run-queue entry. -/
theorem vspaceRootOnlyWrite_runQueueStage {st st' : SystemState}
    (h : st.objects.invExt →
      st'.objects.invExt ∧ vspaceRootOnlyWrite st st' ∧ st'.scheduler = st.scheduler)
    (hRes : st'.machine.residentCode = st.machine.residentCode) :
    RunQueueStage st st' :=
  vspaceObjectOnlyWrite_runQueueStage (fun hInv =>
    ⟨(h hInv).1, .of_vspaceRootOnlyWrite (h hInv).2.1, (h hInv).2.2⟩) hRes

/-- A write of the derivation tree alone. -/
theorem withCdt_runQueueStage (st : SystemState) (cdt : CapDerivationTree) :
    RunQueueStage st { st with cdt := cdt } :=
  RunQueueStage.of_frame rfl rfl rfl

/-- One slot-link write rewrites a CNode, which holds no run-queue state, or a
thread's slot-link words, which are not run-queue state. -/
theorem _root_.SeLe4n.Model.SystemState.RunQueueStage.setSlotLinkWords (st : SystemState)
    (o : SeLe4n.ObjId) (s : SeLe4n.Slot) (f : SeLe4n.Model.LinkField) (c w : Nat) :
    RunQueueStage st (st.setSlotLinkWords o s f c w) := by
  cases hcn : st.objects[o]? with
  | none =>
    exact RunQueueStage.of_eq
      (SystemState.setSlotLinkWords_of_not_slots (fun _ h => by rw [hcn] at h; cases h) s f c w)
  | some ob =>
    cases ob with
    | cnode cn =>
      rw [SystemState.setSlotLinkWords_of_cnode hcn]
      exact RunQueueStage.insert rfl rfl rfl (fun _ => by rw [hcn]; rfl)
        (by rw [hcn]; exact ⟨fun _ hx => by simp [SystemState.objTcb?] at hx,
          fun _ hx _ => by simp [SystemState.objTcb?] at hx,
          fun _ _ hx => by simp [SystemState.objTcb?] at hx⟩)
    | tcb t =>
      rw [SystemState.setSlotLinkWords_of_tcb hcn]
      exact RunQueueStage.insert rfl rfl rfl (fun _ => by rw [hcn]; rfl)
        (by rw [hcn]; exact SystemState.objStateMono_tcb ⟨id, id, rfl⟩)
    | _ =>
      exact RunQueueStage.of_eq
        (SystemState.setSlotLinkWords_of_not_slots (fun _ h => by
          rw [hcn] at h; cases h; rfl) s f c w)

/-- A run of slot-link writes is a run-queue stage. -/
theorem _root_.SeLe4n.Model.SystemState.RunQueueStage.of_linkReach {st₀ st : SystemState}
    (h : SystemState.linkReach st₀ st) : RunQueueStage st₀ st := by
  induction h with
  | refl => exact RunQueueStage.refl _
  | step _ o s f c w ih => exact ih.trans (RunQueueStage.setSlotLinkWords _ o s f c w)

theorem cdtRecord_runQueueStage (stM : SystemState) (src dst : CSpaceAddr)
    (kind : DerivationOp) :
    RunQueueStage stM (stM.cdtAddChild src dst kind) :=
  (withCdt_runQueueStage _ _).trans
    (RunQueueStage.of_linkReach (SystemState.cdtAddChild_reach stM src dst kind))

theorem cspaceLookupSlot_runQueueStage {st st' : SystemState} {addr : CSpaceAddr}
    {cap : Capability} (h : cspaceLookupSlot addr st = .ok (cap, st')) : RunQueueStage st st' :=
  RunQueueStage.of_eq (cspaceLookupSlot_state_eq st st' addr cap h)

macro_rules | `(tactic| run_queue_stage_step) => `(tactic|
  refine RunQueueStage.trans ?_ (cspaceLookupSlot_runQueueStage (by with_reducible assumption)))

/-- Peel a stage off an `.ok` equation `h`: split its matches, close the
refusing branches, and run `run_queue_stage` on the rest. -/
macro "run_queue_stage_at " h:ident : tactic => `(tactic|
  (repeat' (first | split at $h:ident | dsimp only at $h:ident)
   all_goals first
     | contradiction
     | (run_queue_stage; done)
     | (cases $h:ident; done)
     | (cases $h:ident; run_queue_stage; done)))

theorem cspaceInsertSlot_runQueueStage {st st' : SystemState} {addr : CSpaceAddr}
    {cap : Capability} (h : cspaceInsertSlot addr cap st = .ok ((), st')) :
    RunQueueStage st st' := by
  unfold cspaceInsertSlot at h; run_queue_stage_at h

macro_rules | `(tactic| run_queue_stage_step) => `(tactic|
  refine RunQueueStage.trans ?_ (cspaceInsertSlot_runQueueStage (by with_reducible assumption)))

theorem cspaceMint_runQueueStage {st st' : SystemState} {src dst : CSpaceAddr}
    {rights : AccessRightSet} {badge : Option SeLe4n.Badge}
    (h : cspaceMint src dst rights badge st = .ok ((), st')) : RunQueueStage st st' := by
  unfold cspaceMint at h; run_queue_stage_at h

macro_rules | `(tactic| run_queue_stage_step) => `(tactic|
  refine RunQueueStage.trans ?_ (cspaceMint_runQueueStage (by with_reducible assumption)))

/-- WS-ZA ZA5.4: a free-index write stores a CNode over a CNode, or writes
nothing. -/
theorem setCapFreeIndex_runQueueStage (st : SystemState) (addr : CSpaceAddr) (idx : Nat) :
    RunQueueStage st (setCapFreeIndex st addr idx) := by
  cases hO : st.objects[addr.cnode]? with
  | some o =>
    cases o with
    | cnode cn =>
      exact RunQueueStage.storeObject_nonTcb (setCapFreeIndex_eq_storeObject hO) hO
        (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h)
    | _ => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]; exact RunQueueStage.refl _
  | none => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]; exact RunQueueStage.refl _

theorem untypedSourceSetFull_runQueueStage (st : SystemState) (src : CSpaceAddr)
    (cap : Capability) : RunQueueStage st (untypedSourceSetFull st src cap) :=
  untypedSourceSetFull_of (P := RunQueueStage st) (RunQueueStage.refl _)
    fun idx => setCapFreeIndex_runQueueStage st src idx

theorem cspaceMintWithCdt_runQueueStage {st st' : SystemState} {src dst : CSpaceAddr}
    {rights : AccessRightSet} {badge : Option SeLe4n.Badge}
    (h : cspaceMintWithCdt src dst rights badge st = .ok ((), st')) : RunQueueStage st st' := by
  obtain ⟨_, stM, hMint, -, -, rfl⟩ := cspaceMintWithCdt_ok_decompose h
  exact ((cspaceMint_runQueueStage hMint).trans (cdtRecord_runQueueStage stM src dst .mint)).trans
    (untypedSourceSetFull_runQueueStage _ _ _)

theorem cspaceCopy_runQueueStage {st st' : SystemState} {src dst : CSpaceAddr} {mask : AccessRightSet}
    (h : cspaceCopy src dst mask st = .ok ((), st')) : RunQueueStage st st' := by
  obtain ⟨_, st2, -, -, hIns, -, rfl⟩ := cspaceCopy_ok_decompose h
  exact ((cspaceInsertSlot_runQueueStage hIns).trans (cdtRecord_runQueueStage st2 src dst .copy)).trans
    (untypedSourceSetFull_runQueueStage _ _ _)

/-- A store of `f` of the CNode at `id` is a store of a CNode over a CNode, or
nothing. -/
theorem storeCNodeWith_runQueueStage (st : SystemState) (id : SeLe4n.ObjId)
    (f : CNode → CNode) : RunQueueStage st (st.storeCNodeWith id f) := by
  rcases SystemState.storeCNodeWith_cases st id f with ⟨_, hPre, hS⟩ | e
  · exact RunQueueStage.storeObject_nonTcb hS hPre (fun _ e => by cases e) (fun _ e => by cases e)
  · rw [e]; exact RunQueueStage.refl _

/-- The copy's writes: the slot's store, the edge, and the untyped source set
full. -/
theorem cspaceCopyPerform_runQueueStage (src dst : CSpaceAddr) (mask : AccessRightSet) (st : SystemState) :
    RunQueueStage st (cspaceCopyPerform src dst mask st) := by
  unfold cspaceCopyPerform cspaceInstallPerform
  split
  · exact ((storeCNodeWith_runQueueStage _ _ _).trans (cdtRecord_runQueueStage _ src dst .copy)).trans
      (untypedSourceSetFull_runQueueStage _ _ _)
  · exact RunQueueStage.refl _

theorem cspaceDeleteSlotCore_runQueueStage {st st' : SystemState} {addr : CSpaceAddr}
    (h : cspaceDeleteSlotCore addr st = .ok ((), st')) : RunQueueStage st st' := by
  rcases cspaceDeleteSlotCore_ok_cases h with ⟨cn, hPre, hS⟩ | ⟨t, hPre, hS⟩
  · exact RunQueueStage.storeObject_nonTcb hS hPre (fun _ e => by cases e) (fun _ e => by cases e)
  · exact storeObject_tcbOver_runQueueStage (tid := SeLe4n.ThreadId.ofObjId addr.cnode) (old := t)
      ((SystemState.getTcb?_eq_some_iff st _ t).mpr hPre) hS (fun _ => rfl)

macro_rules | `(tactic| run_queue_stage_step) => `(tactic|
  refine RunQueueStage.trans ?_ (cspaceDeleteSlotCore_runQueueStage (by with_reducible assumption)))

theorem cspaceMove_runQueueStage {st st' : SystemState} {src dst : CSpaceAddr}
    (h : cspaceMove src dst st = .ok ((), st')) : RunQueueStage st st' := by
  unfold cspaceMove at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i cap stL hLk
      split at h
      · contradiction
      · rename_i capNN hNN
        split at h
        · contradiction
        · rename_i st2 hIns
          split at h
          · contradiction
          · rename_i st3 hDel
            cases h
            exact ((cspaceLookupSlot_runQueueStage hLk).trans
              (cspaceInsertSlot_runQueueStage hIns)).trans
              ((cspaceDeleteSlotCore_runQueueStage hDel).trans ((withCdt_runQueueStage _ _).trans
                (RunQueueStage.of_linkReach (SystemState.cdtMove_reach st3 src dst))))

theorem mintReplyCapWithCdt_runQueueStage {st st' : SystemState} {src dst : CSpaceAddr}
    (h : mintReplyCapWithCdt src dst st = .ok ((), st')) : RunQueueStage st st' := by
  unfold mintReplyCapWithCdt at h
  split at h
  · contradiction
  · rename_i stM hMint
    cases h
    have hM : RunQueueStage st stM := by
      unfold mintReplyCap at hMint; run_queue_stage_at hMint
    exact hM.trans (cdtRecord_runQueueStage stM src dst .mint)

theorem cspaceDeleteSlot_runQueueStage {st st' : SystemState} {addr : CSpaceAddr}
    (h : cspaceDeleteSlot addr st = .ok ((), st')) : RunQueueStage st st' := by
  obtain ⟨stC, hCore, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  exact (cspaceDeleteSlotCore_runQueueStage hCore).trans ((withCdt_runQueueStage _ _).trans
    (RunQueueStage.of_linkReach (spliceDeletedCdtNode_reach stC addr)))

/-- **A write of the kinds a retire touches is a run-queue stage**: no key it
changes holds a TCB on either side (`retireTouched`), and it frames the
scheduler.  The final-delete retire is such a write. -/
theorem RunQueueStage.of_retireTouched {st st' : SystemState}
    (h : st.objects.invExt → st'.objects.invExt ∧ st'.scheduler = st.scheduler ∧
      ∀ oid : SeLe4n.ObjId, st'.objects[oid]? = st.objects[oid]? ∨
        (retireTouched st.objects[oid]? ∧ retireTouched st'.objects[oid]?))
    (hN : st.objects.invExt → NotificationLinksKept st' st)
    (hRes : st'.machine.residentCode = st.machine.residentCode) :
    RunQueueStage st st' := by
  have hRT : ∀ o : Option KernelObject, retireTouched o → ∀ c,
      SystemState.objReleaseLinkOn o c = none := by
    intro o h c
    cases o with
    | none => rfl
    | some obj => cases obj <;> first | rfl | exact absurd h (by simp [retireTouched])
  have hVT : ∀ o : Option KernelObject, retireTouched o → objRefillView o = none := by
    intro o h
    cases o with
    | none => rfl
    | some obj => cases obj <;> first | rfl | exact absurd h (by simp [retireTouched])
  refine RunQueueStage.of_slots (fun hInv => ?_) (fun hInv oid c => by
    rcases (h hInv).2.2 oid with e | ⟨t1, t2⟩
    · rw [e]
    · rw [hRT _ t1, hRT _ t2]) (fun hInv oid => by
    rcases (h hInv).2.2 oid with e | ⟨t1, t2⟩
    · rw [e]
    · rw [hVT _ t1, hVT _ t2]) (fun hInv oid => by
    rcases (h hInv).2.2 oid with e | ⟨t1, t2⟩
    · rw [e]
    · rw [objYieldCodes_of_retireTouched t1, objYieldCodes_of_retireTouched t2]) hN hRes
  obtain ⟨hExt, hS1, hW⟩ := h hInv
  have hT : ∀ o : Option KernelObject, retireTouched o → ∀ c, SystemState.objRunLinkOn o c = RunQueue.RunQueueLink.none := by
    intro o h c
    cases o with
    | none => rfl
    | some obj => cases obj <;> first | rfl | exact absurd h (by simp [retireTouched])
  have hN : ∀ o : Option KernelObject, retireTouched o → SystemState.objTcb? o = none := by
    intro o h
    cases o with
    | none => rfl
    | some obj => cases obj <;> first | rfl | exact absurd h (by simp [retireTouched])
  refine ⟨hExt, fun oid c => ?_, fun oid => ?_, hS1⟩
  · rcases hW oid with e | ⟨t1, t2⟩
    · rw [e]
    · rw [hT _ t1, hT _ t2]
  · rcases hW oid with e | ⟨t1, t2⟩
    · exact SystemState.slotStateMono.of_eq e
    · refine ⟨fun x hx => ?_, fun x' hx' => ?_, fun _ x' hx' => ?_⟩
      · first | (rw [hN _ t1] at hx; cases hx) | (rw [hN _ t2] at hx; cases hx)
      · first | (rw [hN _ t1] at hx'; cases hx') | (rw [hN _ t2] at hx'; cases hx')
      · first | (rw [hN _ t1] at hx'; cases hx') | (rw [hN _ t2] at hx'; cases hx')

/-- **The final-delete retire is a run-queue stage.** -/
theorem retireFinalObject_runQueueStage (ec : Concurrency.CoreId) (target recorder : Nat)
    (st : SystemState) : RunQueueStage st (retireFinalObject ec target recorder st) :=
  have hS := (retireFinalObject_fields ec target recorder st).2.1
  have hL := fun hInv c t => retireFinalObject_runLinkOn ec target recorder (st := st) hInv c t
  ⟨⟨fun hInv r => ⟨(retireFinalObject_frame ec target recorder st hInv).1,
      SystemState.runQueueRefined_of_frame (hL hInv) (by rw [hS]) (by rw [hS]) r⟩,
      fun hInv _ hR => (retireFinalObject_releaseStateAgree ec target recorder st hInv).refined hR,
      fun _ hInv _ hR x => SystemState.refillsSoundExcept_of_kept
        (.of_schedContexts_backward (fun _ _ hp => retireFinalObject_back ec target recorder st hInv hp
          (fun _ h => KernelObject.noConfusion h))
          (fun _ t hp hA => ⟨t, retireFinalObject_back ec target recorder st hInv hp
            (fun _ h => KernelObject.noConfusion h), hA⟩))
        (fun c => by rw [(retireFinalObject_releaseStateAgree ec target recorder st hInv).replenishQueueOnCore c])
        ((retireFinalObject_releaseStateAgree ec target recorder st hInv).refined hR) x,
      fun hInv _ hY => SystemState.yieldLinksAgree_of_kept
        (retireFinalObject_yieldLinksKept ec target recorder st hInv) hY,
      fun hInv _ hN => notificationLinksAgree_of_kept
        (retireFinalObject_notificationLinksKept ec target recorder st hInv) hN,
      fun hInv _ => .of_kept (retireFinalObject_yieldLinksKept ec target recorder st hInv)
        (by rw [(retireFinalObject_fields ec target recorder st).2.2])⟩,
    fun _ hInv _ _ d => SystemState.currentDequeuedUniqueExcept_of_eq (by rw [hS]) (hL hInv)
      (retireFinalObject_stateMono ec target recorder hInv) d,
    fun hInv _ => retireFinalObject_stateMono ec target recorder hInv⟩

theorem finaliseDestroyedCapabilities_runQueueStage {ec : Concurrency.CoreId} {named : List SeLe4n.ObjId}
    {pages : List MappedPage} {st st' : SystemState}
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) : RunQueueStage st st' :=
  vspaceObjectOnlyWrite_runQueueStage (fun hInv =>
    finaliseDestroyedCapabilities_ok_frame ec named pages st st' hInv h)
    (congrArg MachineState.residentCode (finaliseDestroyedCapabilities_framed ec named pages st st' h).2)

/-- A store whose slot holds no TCB on either side. -/
theorem storeObject_inert_runQueueStage {st st' : SystemState} {oid : SeLe4n.ObjId}
    {obj old : KernelObject} (hStore : storeObject oid obj st = .ok ((), st'))
    (hPre : st.objects[oid]? = some old) (hOld : ∀ t, old ≠ .tcb t)
    (hObj : ∀ t, obj ≠ .tcb t)
    (hR : ∀ c, SystemState.objReleaseLinkOn (some obj) c =
      SystemState.objReleaseLinkOn (some old) c := by release_links)
    (hV : objRefillView (some obj) = objRefillView (some old) := by refill_view)
    (hY : objYieldCodes (some obj) = objYieldCodes (some old) := by yield_codes)
    (hN : objNotificationLinkCodes (some obj) = objNotificationLinkCodes (some old) := by
      ntfn_link_codes) :
    RunQueueStage st st' :=
  RunQueueStage.storeObject_nonTcb hStore hPre hObj hOld hR hV hY hN

theorem tagFrameMapping_runQueueStage {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {frameId : SeLe4n.ObjId} {perms : PagePermissions} {st st' : SystemState} {e : Nat}
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) : RunQueueStage st st' := by
  obtain ⟨f, rootId, root, st1, hF, hR, -, h1, h2⟩ := tagFrameMapping_ok asid vaddr frameId st st' e h
  have hRootPre := (Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hR).2.1
  have hFramePre := (SystemState.getFrame?_eq_some_iff st frameId f).mp hF
  refine RunQueueStage.of_invExt fun hInv => ?_
  have hNe : frameId ≠ rootId := by
    intro hEq; rw [hEq, hRootPre] at hFramePre; cases hFramePre
  have hFrame1 : st1.objects[frameId]? = some (.frame f) := by
    rw [storeObject_objects_ne st st1 _ _ _ hNe hInv h1]; exact hFramePre
  exact (storeObject_inert_runQueueStage h1 hRootPre (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h)).trans
    (storeObject_inert_runQueueStage h2 hFrame1 (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h))

theorem cspaceRecordFrameMapping_runQueueStage {addr : CSpaceAddr} {m : FrameMapping}
    {st st' : SystemState} (h : cspaceRecordFrameMapping addr m st = .ok ((), st')) :
    RunQueueStage st st' := by
  obtain ⟨cn, cap, hCn, -, hStore⟩ := cspaceRecordFrameMapping_ok_decompose addr m st st' h
  exact storeObject_inert_runQueueStage hStore
    ((SystemState.getCNode?_eq_some_iff st addr.cnode cn).mp hCn) (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h)

theorem vspaceMapFromFrameCap_runQueueStage {tid : SeLe4n.ThreadId} {ec : Concurrency.CoreId}
    {args : Architecture.SyscallArgDecode.VSpaceMapArgs} {st st' : SystemState}
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) : RunQueueStage st st' := by
  obtain ⟨_, _, _, st1, _, _, _, _, _, hMap, epoch, st2, hT, hRec⟩ :=
    vspaceMapFromFrameCap_ok tid ec args st st' h
  exact ((vspaceRootOnlyWrite_runQueueStage (fun hInv =>
      vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_frame _ _ _ _ _ st st1 hInv hMap)
      (congrArg MachineState.residentCode
        (vspaceMapPageCheckedWithShootdownFromStatePerCore_framed _ _ _ _ _ st st1 hMap).2)).trans
    (tagFrameMapping_runQueueStage hT)).trans (cspaceRecordFrameMapping_runQueueStage hRec)

theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_runQueueStage {ec : Concurrency.CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : RunQueueStage st st' :=
  vspaceRootOnlyWrite_runQueueStage (fun hInv =>
    vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_frame ec asid vaddr st st' hInv h)
    (congrArg MachineState.residentCode
      (vspaceUnmapPageWithShootdownAndIcacheBroadcast_framed ec asid vaddr st st' h).2)

theorem cspaceClearFrameMapping_runQueueStage {addr : CSpaceAddr}
    {st st' : SystemState} (h : cspaceClearFrameMapping addr st = .ok ((), st')) :
    RunQueueStage st st' := by
  obtain ⟨cn, cap, hCn, -, hStore⟩ := cspaceClearFrameMapping_ok_decompose addr st st' h
  exact storeObject_inert_runQueueStage hStore
    ((SystemState.getCNode?_eq_some_iff st addr.cnode cn).mp hCn) (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h)

/-- `Page_Unmap`: the teardown writes roots alone and the record clear one
CNode, so each keeps the stage. -/
theorem vspaceUnmapFrameCap_runQueueStage {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st st' : SystemState} (h : vspaceUnmapFrameCap ec addr st = .ok ((), st')) :
    RunQueueStage st st' :=
  vspaceUnmapFrameCap_closed RunQueueStage
    (fun _ _ hU => vspaceRootOnlyWrite_runQueueStage
      (fun hInv => unmapLivePages_ok_frame ec _ _ _ hInv hU)
      (congrArg MachineState.residentCode (unmapLivePages_framed ec _ _ _ hU).2))
    (fun _ _ hC => cspaceClearFrameMapping_runQueueStage hC)
    (fun _ _ _ h₁ h₂ => h₁.trans h₂) h

/-- A map or seL4's remap of a frame capability: the unmap and the fresh map
each keep the stage. -/
theorem vspaceMapOrRemapFromFrameCap_runQueueStage {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {args : Architecture.SyscallArgDecode.VSpaceMapArgs}
    {st st' : SystemState}
    (h : vspaceMapOrRemapFromFrameCap tid ec args st = .ok ((), st')) : RunQueueStage st st' :=
  vspaceMapOrRemapFromFrameCap_closed RunQueueStage
    (fun _ _ hM => vspaceMapFromFrameCap_runQueueStage hM)
    (fun _ _ hU => vspaceUnmapPageWithShootdownAndIcacheBroadcast_runQueueStage hU)
    (fun _ _ _ h₁ h₂ => h₁.trans h₂) h

theorem vspaceUnifyInstructionPage_runQueueStage {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (h : Architecture.vspaceUnifyInstructionPage asid vaddr st = .ok ((), st')) :
    RunQueueStage st st' :=
  have hF := Architecture.vspaceUnifyInstructionPage_frame h
  RunQueueStage.of_frame hF.1 (by rw [hF.2.2.1]) (by rw [hF.2.2.1]) (by rw [hF.2.2.1])

/-- The registry's one object write — an endpoint's `serviceRegistered` — moves no
run-queue link: the endpoint holds none, before or after. -/
theorem serviceRecordRewrite_runQueueStage {st st' : SystemState}
    (hW : ServiceRecordRewrite st.objects st'.objects)
    (hS : st'.scheduler = st.scheduler)
    (hM : st'.machine = st.machine) :
    RunQueueStage st st' := by
  rcases hW with h | ⟨e, ep, c, hE0, h⟩
  · exact RunQueueStage.of_frame h (by rw [hS]) (by rw [hS]) (by rw [hS]) (by rw [hS])
      (hRes := by rw [hM])
  · exact RunQueueStage.insert h (by rw [hS]) (by rw [hS]) (fun _ => by rw [hE0]; rfl)
      (SystemState.objStateMono_nonTcb (by rw [hE0]; rfl) rfl) (by rw [hS]) (hS := by rw [hS])
      (hRes := by rw [hM])

/-- The revocation writes the registry and its endpoint's back-link. -/
theorem revokeService_runQueueStage {sid : ServiceId} {st st' : SystemState}
    (h : revokeService sid st = .ok ((), st')) : RunQueueStage st st' :=
  serviceRecordRewrite_runQueueStage (revokeService_serviceRecordRewrite h)
    (revokeService_preserves_scheduler st st' sid h)
    (revokeService_preserves_machine st st' sid h)

/-- The registration writes the registry and its endpoint's back-link. -/
theorem registerService_runQueueStage {reg : ServiceRegistration} {st st' : SystemState}
    (h : registerService reg st = .ok ((), st')) : RunQueueStage st st' :=
  serviceRecordRewrite_runQueueStage (registerService_serviceRecordRewrite h)
    (registerService_preserves_scheduler st st' reg h)
    (registerService_preserves_machine st st' reg h)

/-- WS-ZA ZA5.5: the release of a final endpoint's registration is a revocation
or nothing (`releaseFinalRegistration_cases`). -/
theorem releaseFinalRegistration_runQueueStage (target : Nat) (st : SystemState) :
    RunQueueStage st (releaseFinalRegistration target st) :=
  releaseFinalRegistration_closed (RunQueueStage st)
    (fun _ _ _ hQ hR => hQ.trans (revokeService_runQueueStage hR)) target st
    (RunQueueStage.refl st)

theorem lookupServiceByRecordedRegistration_runQueueStage {epId : SeLe4n.ObjId} {st st' : SystemState}
    {reg : ServiceRegistration} (h : lookupServiceByRecordedRegistration epId st = .ok (reg, st')) :
    RunQueueStage st st' :=
  RunQueueStage.of_eq (lookupServiceByRecordedRegistration_preserves_state epId st reg st' h)

/-! ### One-field TCB rewrites -/

/-- The raw-insert form of a TCB rewrite that keeps the run-queue fields. -/
theorem insertTcb_runQueueStage {st : SystemState} {tid : SeLe4n.ThreadId} {tcb tcb' : TCB}
    (hPre : st.objects[tid.toObjId]? = some (.tcb tcb))
    (h : ∀ c, tcb'.runLinkOn c = tcb.runLinkOn c) (hm : TCB.StepMono tcb tcb' := by exact ⟨id, id, by first | rfl | simp_all⟩)
    (hY : tcb'.yieldToCode = tcb.yieldToCode := by first | rfl | simp_all)
    (hA : tcb'.threadState = tcb.threadState := by first | rfl | simp_all) :
    RunQueueStage st { st with objects := st.objects.insert tid.toObjId (.tcb tcb') } :=
  RunQueueStage.insert rfl rfl rfl (fun c => by rw [hPre]; exact h c)
    (by rw [hPre]; exact SystemState.objStateMono_tcb hm)
    (hV := by rw [hPre]; simp only [objRefillView, tcbRefillView, hA])
    (hY := by rw [hPre]; simp only [objYieldCodes, hY])

/-- A thread slot's copy: the delete, then a thread record rewritten in its
space slot alone, then link writes. -/
theorem threadSlotCopied_runQueueStage {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (hT : st.getTcb? tid = some t) (slot : SeLe4n.Slot) (srcCNode : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) :
    RunQueueStage st (threadSlotCopied st tid slot srcCNode srcSlot rights data) := by
  have hD := cspaceDeleteSlot_runQueueStage (copyIntoThreadSlot_delete hT slot)
  rcases threadSlotCopied_cases st tid slot srcCNode srcSlot rights data with ⟨-, e⟩ | ⟨cap, -, e⟩
  · rw [e]; exact hD
  · rw [e]
    refine hD.trans (RunQueueStage.trans ?_ (cdtRecord_runQueueStage _ _ _ _))
    cases hU : (spliceDeletedCdtNode (threadSlotCleared tid.toObjId slot st)
        { cnode := tid.toObjId, slot := slot }).getTcb? tid with
    | none => rw [SystemState.updateTcb_eq_self_of_none hU]; exact RunQueueStage.refl _
    | some u =>
      rw [SystemState.updateTcb_eq_of_some hU]
      exact insertTcb_runQueueStage ((SystemState.getTcb?_eq_some_iff _ _ _).mp hU) (fun _ => rfl)

/-- A thread space slot's set is a run-queue stage: the copy, then the retire. -/
theorem threadSlotSet_runQueueStage (ec : Concurrency.CoreId) {st : SystemState}
    {tid : SeLe4n.ThreadId} {t : TCB} (hT : st.getTcb? tid = some t) (slot : SeLe4n.Slot)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) :
    RunQueueStage st (threadSlotSet ec st tid slot srcCNode srcSlot rights data) := by
  unfold threadSlotSet
  exact (threadSlotCopied_runQueueStage hT _ _ _ _ _).trans (retireFinalObject_runQueueStage ec _ _ _)

/-- A buffer-address write is a run-queue stage: a thread record rewritten in a
field the stage does not read. -/
theorem updateTcb_ipcBuffer_runQueueStage (st : SystemState) (tid : SeLe4n.ThreadId)
    (addr : SeLe4n.VAddr) :
    RunQueueStage st (st.updateTcb tid (fun t => { t with ipcBuffer := addr })) := by
  cases hU : st.getTcb? tid with
  | none => rw [SystemState.updateTcb_eq_self_of_none hU]; exact RunQueueStage.refl _
  | some u =>
    rw [SystemState.updateTcb_eq_of_some hU]
    exact insertTcb_runQueueStage ((SystemState.getTcb?_eq_some_iff _ _ _).mp hU) (fun _ => rfl)

/-- WS-SX SX6.6: a buffer change is a run-queue stage: the buffer slot's set,
then the address write. -/
theorem setIPCBufferOp_runQueueStage {ec : Concurrency.CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {callerTid : SeLe4n.ThreadId} {bufferCap? : Option SeLe4n.CPtr}
    {addr : SeLe4n.VAddr}
    (h : Architecture.IpcBufferValidation.setIPCBufferOp ec st vtid callerTid bufferCap? addr
      = .ok st') :
    RunQueueStage st st' := by
  obtain ⟨c, s, t, hT, -, rfl⟩ := Architecture.IpcBufferValidation.setIPCBufferOp_ok_perform h
  exact (threadSlotSet_runQueueStage ec hT _ _ _ _ _).trans
    (updateTcb_ipcBuffer_runQueueStage _ _ _)

theorem copyThreadSpaces_runQueueStage {ec : Concurrency.CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId}
    {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr} (h : copyThreadSpaces ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    RunQueueStage st st' := by
  refine RunQueueStage.of_invExt fun hInv => ?_
  obtain ⟨tcb, t1, t2, hT, -, -, -, hT1, -, hT2, -, rfl⟩ := copyThreadSpaces_ok_steps hInv h
  exact ((threadSlotSet_runQueueStage ec hT _ _ _ _ _).trans
    (threadSlotSet_runQueueStage ec hT1 _ _ _ _ _)).trans
    (threadSlotSet_runQueueStage ec hT2 _ _ _ _ _)

theorem bindNotification_runQueueStage {st st' : SystemState} {nid : SeLe4n.ObjId}
    {tcbId : SeLe4n.ThreadId} (h : bindNotification nid tcbId st = .ok ((), st')) :
    RunQueueStage st st' := by
  refine RunQueueStage.of_invExt fun hInv => ?_
  unfold bindNotification at h
  split at h
  · rename_i ntfn hN
    split at h
    · contradiction
    · rename_i tcb hT
      split at h
      · contradiction
      · split at h
        · contradiction
        · rename_i hStore1
          split at h
          · contradiction
          · rename_i hStore2
            cases h
            have hNraw := (SystemState.getNotification?_eq_some_iff st nid ntfn).mp hN
            have hTraw := lookupTcb_some_objects st tcbId tcb hT
            have hNeIds : tcbId.toObjId ≠ nid := by
              intro hEq
              rw [hEq, hNraw] at hTraw
              exact absurd (Option.some.inj hTraw) (fun hx => KernelObject.noConfusion hx)
            have hPre1 := storeObject_objects_ne st _ nid tcbId.toObjId _ hNeIds hInv hStore1
            exact (storeObject_inert_runQueueStage hStore1 hNraw (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h)).trans
              (RunQueueStage.storeObject_tcb hStore2 (hPre1.trans hTraw) (fun _ => rfl))
  · split at h <;> contradiction

theorem unbindNotification_runQueueStage {st st' : SystemState} {tcbId : SeLe4n.ThreadId}
    (h : unbindNotification tcbId st = .ok ((), st')) : RunQueueStage st st' := by
  refine RunQueueStage.of_invExt fun hInv => ?_
  unfold unbindNotification at h
  split at h
  · contradiction
  · rename_i tcb hT
    split at h
    · contradiction
    · rename_i nid hBound
      split at h
      · contradiction
      · rename_i hStore1
        have k1 := RunQueueStage.storeObject_tcb hStore1 (lookupTcb_some_objects st tcbId tcb hT)
          (fun _ => rfl)
        split at h
        · rename_i ntfn hN1
          split at h
          · contradiction
          · rename_i hStore2
            cases h
            exact k1.trans (storeObject_inert_runQueueStage hStore2
              ((SystemState.getNotification?_eq_some_iff _ nid ntfn).mp hN1) (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h))
        · cases h; exact k1

/-! ### The finalisation of a final delete's object -/

/-- **A cancelled waiter's wake is a stage**: the walk asked that no core runs
the thread (`cancelledWaiterWakeable`), and the thread is active. -/
theorem wakeCancelledWaiter_runQueueStage (st : SystemState) (t : SeLe4n.ThreadId)
    (hRun : runningOnSomeCore st t = false) (hA : st.activeAt t) :
    RunQueueStage st (wakeCancelledWaiter st t) :=
  enqueueRunnableOnCore_runQueueStage st _ t
    (fun c => runningOnSomeCore_eq_false_currentOnCore_ne hRun c) hA (homedOn_determineTargetCore _ _)

/-- **An endpoint waiter's cancel is a stage**: the head pop
(`endpointQueuePopHead_runQueueStage`, through `popHead_inPlace`), the waiter's
TCB rewritten with its run-queue links and its activity kept and its IPC state
made `.ready`, and the wake of a thread no core runs. -/
theorem storeEndpointWaiterRestarted_runQueueStage (st : SystemState)
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (ep : Endpoint) (t : SeLe4n.ThreadId)
    (tcb : TCB) (hE : st.getEndpoint? endpointId = some ep)
    (hH : (endpointWaitQueue ep isReceiveQ).head = some t) (hT : st.getTcb? t = some tcb)
    (hC : endpointWaiterCancellable st endpointId t tcb = true) :
    RunQueueStage st (storeEndpointWaiterRestarted st endpointId isReceiveQ t tcb.queueNext) := by
  refine RunQueueStage.of_invExt fun hInv => ?_
  obtain ⟨hW, -, hG⟩ := endpointWaiterCancellable_parts hC
  simp only [cancelledWaiterWakeable, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hW
  have hEo := (SystemState.getEndpoint?_eq_some_iff st endpointId ep).mp hE
  have hTo := (SystemState.getTcb?_eq_some_iff st t tcb).mp hT
  have hH' : (if isReceiveQ then ep.receiveQ else ep.sendQ).head = some t := hH
  obtain ⟨hPop, hFr⟩ := popHead_inPlace st endpointId isReceiveQ ep t tcb hEo hH' hTo hG
  have hS1 := endpointQueuePopHead_scheduler_eq endpointId isReceiveQ st _ t hPop
  have hI1 :=
    endpointQueuePopHead_preserves_objects_invExt endpointId isReceiveQ st _ t tcb hInv hPop
  unfold storeEndpointWaiterRestarted wakeCancelledWaiter
  generalize storePopHead st endpointId isReceiveQ t tcb.queueNext = s1 at hPop hFr hS1 hI1 ⊢
  have hM : TCB.StateMono cancelledEndpointWaiterTcb := fun x =>
    ⟨fun _ => TCB.ipcState_setIpcState
      { x with pendingMessage := none, pendingReceiveReplyCode := 0 } .ready,
      fun h => (TCB.restartState_ne_inactive_iff x).2 h, rfl⟩
  refine ((endpointQueuePopHead_runQueueStage hPop).trans
    (RunQueueStage.updateTcb s1 t (f := cancelledEndpointWaiterTcb) (fun _ _ => rfl) hM
      (hA := fun x h => (TCB.restartState_ne_inactive_iff x).1 h))).trans
    (enqueueRunnableOnCore_runQueueStage _ _ t (fun c => ?_) ?_ (homedOn_determineTargetCore _ _))
  · have hR : runningOnSomeCore (s1.updateTcb t cancelledEndpointWaiterTcb) t =
        runningOnSomeCore st t := by
      unfold runningOnSomeCore; rw [SystemState.updateTcb_scheduler, hS1]
    exact runningOnSomeCore_eq_false_currentOnCore_ne (hR.trans hW.2) c
  · exact ⟨cancelledEndpointWaiterTcb (tcbOffQueue tcb),
      by rw [SystemState.updateTcb_getTcb?_self _ _ _ hI1, hFr.head_tcb]; rfl,
      (TCB.restartState_ne_inactive_iff _).2 hW.1⟩

/-- **A cancellable waiter's head pop is a stage** (`endpointQueuePopHead_runQueueStage`,
through `popHead_inPlace`). -/
theorem storePopHead_runQueueStage_of_cancellable (st : SystemState)
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (ep : Endpoint) (t : SeLe4n.ThreadId)
    (tcb : TCB) (hE : st.getEndpoint? endpointId = some ep)
    (hH : (endpointWaitQueue ep isReceiveQ).head = some t) (hT : st.getTcb? t = some tcb)
    (hC : endpointWaiterCancellable st endpointId t tcb = true) :
    RunQueueStage st (storePopHead st endpointId isReceiveQ t tcb.queueNext) := by
  obtain ⟨-, -, hG⟩ := endpointWaiterCancellable_parts hC
  have hH' : (if isReceiveQ then ep.receiveQ else ep.sendQ).head = some t := hH
  exact endpointQueuePopHead_runQueueStage (popHead_inPlace st endpointId isReceiveQ ep t tcb
    ((SystemState.getEndpoint?_eq_some_iff st endpointId ep).mp hE) hH'
    ((SystemState.getTcb?_eq_some_iff st t tcb).mp hT) hG).1

/-- **A faulted endpoint waiter's cancel is a kernel entry's worth of run-queue
steps**: the head pop, a stage, then the waiter left `Inactive` with its fault.
It is no stage, since the waiter was active and is not after it; it is the
deschedule-style write of a thread placed nowhere: the walk asked that no core
runs it and that it is blocked, so it is on no run queue
(`currentDequeuedUniqueExcept.queuedRunnable`) and is no idle thread
(`idleRunnable`). -/
theorem storeEndpointWaiterFaulted_runQueueEntryStage (st : SystemState)
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (ep : Endpoint) (t : SeLe4n.ThreadId)
    (tcb : TCB) (hE : st.getEndpoint? endpointId = some ep)
    (hH : (endpointWaitQueue ep isReceiveQ).head = some t) (hT : st.getTcb? t = some tcb)
    (hC : endpointWaiterCancellable st endpointId t tcb = true) :
    SystemState.RunQueueEntryStage st (storeEndpointWaiterFaulted st endpointId isReceiveQ t tcb.queueNext) := by
  obtain ⟨hW, -, hG⟩ := endpointWaiterCancellable_parts hC
  have hBlk := endpointWaiterCancellable_blocked hC
  simp only [cancelledWaiterWakeable, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hW
  have hEo := (SystemState.getEndpoint?_eq_some_iff st endpointId ep).mp hE
  have hTo := (SystemState.getTcb?_eq_some_iff st t tcb).mp hT
  have hH' : (if isReceiveQ then ep.receiveQ else ep.sendQ).head = some t := hH
  obtain ⟨hPop, hFr⟩ := popHead_inPlace st endpointId isReceiveQ ep t tcb hEo hH' hTo hG
  have hS1 := endpointQueuePopHead_scheduler_eq endpointId isReceiveQ st _ t hPop
  have P := endpointQueuePopHead_runQueueStage hPop
  unfold storeEndpointWaiterFaulted
  generalize storePopHead st endpointId isReceiveQ t tcb.queueNext = s1 at hPop hFr hS1 P ⊢
  refine P.entry.trans ⟨SystemState.RunQueueLinkStage.updateTcb s1 t (f := faultedEndpointWaiterTcb)
    (fun _ _ => rfl), fun hInv _ _ d => ?_⟩
  have hNotRunnable : ¬ s1.runnable t := fun ⟨x, hx, hr⟩ => by
    rw [hFr.head_tcb] at hx; cases hx; exact hBlk hr.1
  refine SystemState.currentDequeuedUniqueExcept_updateTcb_offWrite hInv d (fun c => ?_)
    (fun c => ?_) ?_ (fun _ _ => rfl) (fun x _ => .inl (faultedEndpointWaiterTcb_ipcState x))
  · have hR : runningOnSomeCore s1 t = runningOnSomeCore st t := by
      unfold runningOnSomeCore; rw [hS1]
    exact runningOnSomeCore_eq_false_currentOnCore_ne (hR.trans hW.2) c
  · cases hq : s1.queuedOn c t
    · rfl
    · exact absurd (d.queuedRunnable c t hq) hNotRunnable
  · cases hI : isIdleThreadId t
    · rfl
    · obtain ⟨c, rfl⟩ := (isIdleThreadId_iff t).mp hI
      exact absurd (d.idleRunnable c) hNotRunnable

/-- **An endpoint waiter's cancel is a kernel entry's worth of run-queue steps**:
the restart and wake of a waiter with no fault, a stage
(`storeEndpointWaiterRestarted_runQueueStage`), or the faulted waiter's
`Inactive` write (`storeEndpointWaiterFaulted_runQueueEntryStage`). -/
theorem storeEndpointWaiterCancelled_runQueueEntryStage (st : SystemState)
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (ep : Endpoint) (t : SeLe4n.ThreadId)
    (tcb : TCB) (hE : st.getEndpoint? endpointId = some ep)
    (hH : (endpointWaitQueue ep isReceiveQ).head = some t) (hT : st.getTcb? t = some tcb)
    (hC : endpointWaiterCancellable st endpointId t tcb = true) (faulted : Bool) :
    SystemState.RunQueueEntryStage st
      (storeEndpointWaiterCancelled st endpointId isReceiveQ t tcb.queueNext faulted) := by
  unfold storeEndpointWaiterCancelled
  split
  · exact storeEndpointWaiterFaulted_runQueueEntryStage st endpointId isReceiveQ ep t tcb hE hH hT hC
  · exact (storeEndpointWaiterRestarted_runQueueStage st endpointId isReceiveQ ep t tcb hE hH hT
      hC).entry

/-- The guarded removal of a thread from an endpoint queue: endpoint stores and
queue-link writes. -/
theorem endpointQueueRemoveDual_runQueueStage {endpointId : SeLe4n.ObjId} {isReceiveQ : Bool}
    {tid : SeLe4n.ThreadId} {st st' : SystemState}
    (h : endpointQueueRemoveDual endpointId isReceiveQ tid st = .ok ((), st')) :
    RunQueueStage st st' := by
  refine RunQueueStage.of_invExt fun hInv => ?_
  cases endpointQueueRemoveDual_shape st st' endpointId isReceiveQ tid h with
  | headLast ep tcb s1 s2 hEp _ _ _ _ _ _ hS1 hS2 hClear =>
    exact ((storeObject_endpoint_runQueueStage hEp hS1).trans
      (storeObject_endpoint_runQueueStage
        (storeObject_objects_eq _ _ _ _ hInv hS1) hS2)).trans
      (storeTcbQueueLinks_runQueueStage hClear)
  | headMore ep tcb nextTcb nextTid s1 s2 s3 hEp _ _ _ _ _ _ hS1 _ hRelink hS2 hClear =>
    have i1 := storeObject_preserves_objects_invExt _ _ _ _ hInv hS1
    have hEp2 := storeTcbQueueLinks_endpoint_eq i1 hRelink
      (storeObject_objects_eq _ _ _ _ hInv hS1)
    exact (((storeObject_endpoint_runQueueStage hEp hS1).trans
      (storeTcbQueueLinks_runQueueStage hRelink)).trans
      (storeObject_endpoint_runQueueStage hEp2 hS2)).trans
      (storeTcbQueueLinks_runQueueStage hClear)
  | midLast ep tcb prevTcb prevTid s1 s2 hEp _ _ _ _ _ _ _ _ _ hRelink hS hClear =>
    have hEp1 := storeTcbQueueLinks_endpoint_eq hInv hRelink hEp
    exact ((storeTcbQueueLinks_runQueueStage hRelink).trans
      (storeObject_endpoint_runQueueStage hEp1 hS)).trans
      (storeTcbQueueLinks_runQueueStage hClear)
  | midMore ep tcb prevTcb nextTcb prevTid nextTid s1 s2 s3 hEp _ _ _ _ _ _ _ _ _
      hRelinkPrev _ hRelinkNext hS hClear =>
    have i1 := storeTcbQueueLinks_preserves_objects_invExt _ _ _ _ _ _ hInv hRelinkPrev
    have hEp1 := storeTcbQueueLinks_endpoint_eq hInv hRelinkPrev hEp
    have hEp2 := storeTcbQueueLinks_endpoint_eq i1 hRelinkNext hEp1
    exact (((storeTcbQueueLinks_runQueueStage hRelinkPrev).trans
      (storeTcbQueueLinks_runQueueStage hRelinkNext)).trans
      (storeObject_endpoint_runQueueStage hEp2 hS)).trans
      (storeTcbQueueLinks_runQueueStage hClear)

/-- **A thread's endpoint cancel is a stage**: the removal
(`endpointQueueRemoveDual_runQueueStage`, through `queueRemove_inPlace`), then
the thread's TCB rewritten with its run-queue links and its activity kept and its
IPC state made `.ready`. -/
theorem storeEndpointBlockedCancelled_runQueueStage (st : SystemState) (e : SeLe4n.ObjId)
    (q : Bool) (t : SeLe4n.ThreadId) (ep : Endpoint) (tcb : TCB)
    (hT : st.getTcb? t = some tcb) (hE : st.getEndpoint? e = some ep)
    (hC : endpointBlockedCancellable st e q t ep tcb = true) :
    RunQueueStage st (storeEndpointBlockedCancelled st e q t ep tcb) := by
  obtain ⟨-, -, hG, -⟩ := endpointBlockedCancellable_parts hC
  obtain ⟨hRem, -⟩ := queueRemove_inPlace st e q t ep tcb
    ((SystemState.getEndpoint?_eq_some_iff st e ep).mp hE)
    ((SystemState.getTcb?_eq_some_iff st t tcb).mp hT) hG
  have hM : TCB.StateMono cancelledEndpointWaiterTcb := fun x =>
    ⟨fun _ => TCB.ipcState_setIpcState
      { x with pendingMessage := none, pendingReceiveReplyCode := 0 } .ready,
      fun h => (TCB.restartState_ne_inactive_iff x).2 h, rfl⟩
  unfold storeEndpointBlockedCancelled
  exact (endpointQueueRemoveDual_runQueueStage hRem).trans
    (RunQueueStage.updateTcb _ t (f := cancelledEndpointWaiterTcb) (fun _ _ => rfl) hM
      (hA := fun x h => (TCB.restartState_ne_inactive_iff x).1 h))

/-- **A notification waiter's cancel is a stage**: the cancellation
(`cancelIpcBlocking_runQueueStage`) keeps the thread active
(`cancelIpcBlocking_stateMono`) and moves no core's current thread, then the
wake. -/
theorem notificationWaiterCancel_runQueueStage (st : SystemState)
    (notificationId : SeLe4n.ObjId) (t : SeLe4n.ThreadId) (tcb : TCB)
    (hT : st.getTcb? t = some tcb)
    (hC : notificationWaiterCancellable st notificationId t tcb = true) :
    RunQueueStage st (wakeCancelledWaiter (Lifecycle.Suspend.cancelIpcBlocking st t tcb) t) := by
  refine RunQueueStage.of_invExt fun hInv => ?_
  obtain ⟨-, hB, -, -, hW⟩ := notificationWaiterCancellable_parts hC
  simp only [cancelledWaiterWakeable, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hW
  refine (cancelIpcBlocking_runQueueStage st t tcb
      (by unfold Lifecycle.Suspend.cancelledCallerDonation?; rw [hB])).trans
    (wakeCancelledWaiter_runQueueStage _ t ?_
      ((cancelIpcBlocking_stateMono st t tcb hInv).activeAt ⟨tcb, hT, hW.1⟩))
  unfold runningOnSomeCore
  rw [Lifecycle.Suspend.cancelIpcBlocking_scheduler_eq]
  exact hW.2

/-- **A finalised thread's suspend is a kernel entry's worth of run-queue
steps**: a ready thread, no core's idle thread, taken off whichever core holds
it — queued there or current there — and marked `.Inactive`
(`descheduleAtPlacedThenOffWrite_runQueueEntryStage`).  It is no stage: the
thread was runnable and is not after it, which is what a suspend is. -/
theorem finaliseSuspend_runQueueEntryStage (st : SystemState) (t : SeLe4n.ThreadId) (tcb : TCB)
    (hT : st.getTcb? t = some tcb) (hS : tcb.ipcStateCode = 0) (hO : tcb.ipcObjectCode = 0)
    (hId : isIdleThreadId t = false) :
    SystemState.RunQueueEntryStage st
      ((descheduleAtPlacement st t).updateTcb t finalisedSuspendMark) :=
  descheduleAtPlacedThenOffWrite_runQueueEntryStage st t
    (fun _ x hx => by
      rw [hT] at hx; cases hx
      unfold TCB.ipcState; rw [hS, hO]; rfl)
    hId (fun _ _ => rfl) (fun _ h => h)

/-- A scheduling context rewritten in its slot is a run-queue stage: it writes
no thread and no scheduler field. -/
theorem updateSchedContext_runQueueStage (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SchedContext → SchedContext)
    (hf : ∀ sc, (f sc).releaseNextCode = sc.releaseNextCode ∧
      (f sc).releaseCoreCode = sc.releaseCoreCode ∧ (f sc).releaseAt = sc.releaseAt := by
        intro _; exact ⟨rfl, rfl, rfl⟩)
    (hv : ∀ sc, (f sc).refillView = sc.refillView := by intro _; rfl)
    (hy : ∀ sc, (f sc).yieldFromCode = sc.yieldFromCode := by intro _; first | rfl | simp)
    (hn : ∀ sc, (f sc).notificationCode = sc.notificationCode := by intro _; first | rfl | simp) :
    SystemState.RunQueueStage st (st.updateSchedContext scId f) := by
  have hU := SystemState.updateSchedContext_scheduler st scId f
  apply SystemState.RunQueueStage.of_placement
  · exact fun hInv => SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hInv
  · show (st.updateSchedContext scId _).scheduler.runQueue = _
    rw [hU]
  · show (st.updateSchedContext scId _).scheduler.runQueueEnds = _
    rw [hU]
  · intro hInv x
    exact congrArg (Option.map TCB.placement)
      (SystemState.updateSchedContext_getTcb? st scId _ hInv x)
  · exact fun hInv => SystemState.StateMono.of_getTcb
      (SystemState.updateSchedContext_getTcb? st scId _ hInv)
  · exact fun hInv => .updateSchedContext st scId f hInv hf
  · exact fun hInv => .updateSchedContext st scId f hInv hv
  · exact fun hInv => Kernel.YieldLinksKept.updateSchedContext st scId f hInv hy
  · exact fun hInv => Kernel.NotificationLinksKept.updateSchedContext st scId f hInv hn
  · show (st.updateSchedContext scId _).scheduler.currentCode = _
    rw [hU]
  · exact congrArg MachineState.residentCode (SystemState.updateSchedContext_machine st scId _)

/-- WS-ZA ZA6.4: **a context update that may write its refills is a frame stage
off that context** — the drain's refill, whose placement closes it. -/
theorem updateSchedContext_runQueueFrameStage (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SchedContext → SchedContext)
    (hf : ∀ sc, (f sc).releaseNextCode = sc.releaseNextCode ∧
      (f sc).releaseCoreCode = sc.releaseCoreCode ∧ (f sc).releaseAt = sc.releaseAt)
    (hy : ∀ sc, (f sc).yieldFromCode = sc.yieldFromCode := by intro _; first | rfl | simp)
    (hn : ∀ sc, (f sc).notificationCode = sc.notificationCode := by intro _; first | rfl | simp) :
    SystemState.RunQueueFrameStage (· = scId) st (st.updateSchedContext scId f) := by
  have hU := SystemState.updateSchedContext_scheduler st scId f
  apply SystemState.RunQueueFrameStage.of_placement
  · exact fun hInv => SystemState.updateSchedContext_preserves_objects_invExt _ _ _ hInv
  · show (st.updateSchedContext scId _).scheduler.runQueue = _
    rw [hU]
  · show (st.updateSchedContext scId _).scheduler.runQueueEnds = _
    rw [hU]
  · intro hInv x
    exact congrArg (Option.map TCB.placement)
      (SystemState.updateSchedContext_getTcb? st scId _ hInv x)
  · exact fun hInv => SystemState.StateMono.of_getTcb
      (SystemState.updateSchedContext_getTcb? st scId _ hInv)
  · exact fun hInv => .updateSchedContext st scId f hInv hf
  · exact fun hInv => SystemState.RefillsKeptOff.updateSchedContext st scId f hInv
  · exact fun hInv => Kernel.YieldLinksKept.updateSchedContext st scId f hInv hy
  · exact fun hInv => Kernel.NotificationLinksKept.updateSchedContext st scId f hInv hn
  · show (st.updateSchedContext scId _).scheduler.currentCode = _
    rw [hU]
  · exact congrArg MachineState.residentCode (SystemState.updateSchedContext_machine st scId _)

/-- The revert of a finalised reply's caller's boost is a run-queue stage
(`propagatePipChainCrossCore_runQueueStage`). -/
theorem finaliseReplyRevert_runQueueStage (st : SystemState) (server? : Option SeLe4n.ThreadId) :
    SystemState.RunQueueStage st (finaliseReplyRevert st server?) := by
  cases server? with
  | none => exact .refl st
  | some s => exact PriorityInheritance.propagatePipChainCrossCore_runQueueStage st s _ _

/-- The finalisation's notification unbind is a run-queue stage. -/
theorem finaliseUnbindStep_runQueueEntryStage (st : SystemState) :
    FinaliseUnbindStep (SystemState.RunQueueEntryStage st) :=
  fun n s _ t h _ _ hCode hIn => by
    have hSpec := unbindNotification_of_inPlace s t hIn
    rw [hCode, Nat.add_sub_cancel] at hSpec
    exact h.trans (unbindNotification_runQueueStage hSpec).entry

/-- The finalisation's notification cancel is a run-queue stage. -/
theorem finaliseNotificationCancelStep_runQueueEntryStage (st : SystemState) :
    FinaliseNotificationCancelStep (SystemState.RunQueueEntryStage st) :=
  fun s _ t tcb _ h _ hB _ _ => h.trans (cancelIpcBlocking_runQueueStage s t tcb
    (by unfold Lifecycle.Suspend.cancelledCallerDonation?; rw [hB])).entry

/-- The finalisation's endpoint cancel is a run-queue stage. -/
theorem finaliseEndpointCancelStep_runQueueEntryStage (st : SystemState) :
    FinaliseEndpointCancelStep (SystemState.RunQueueEntryStage st) :=
  fun s e q t ep tcb h hT hE hC =>
    h.trans (storeEndpointBlockedCancelled_runQueueStage s e q t ep tcb hT hE hC).entry

/-- The finalisation's suspend is a kernel entry's worth of run-queue steps. -/
theorem finaliseSuspendStep_runQueueEntryStage (st : SystemState) :
    FinaliseSuspendStep (SystemState.RunQueueEntryStage st) :=
  fun s t tcb h hT hS hO _ hId => h.trans (finaliseSuspend_runQueueEntryStage s t tcb hT hS hO hId)

/-- The release of the cores' holds writes no object and no queue. -/
theorem finaliseReleaseStep_runQueueEntryStage (st : SystemState) :
    FinaliseReleaseStep (SystemState.RunQueueEntryStage st) :=
  fun s t h => h.trans (SystemState.RunQueueStage.of_frameLive (st' := finaliseThreadReleaseCores s t)
    (finaliseThreadReleaseCores_objects s t)
    (by rw [finaliseThreadReleaseCores_scheduler]) (by rw [finaliseThreadReleaseCores_scheduler])
    (fun c u hU => by
      rw [finaliseThreadReleaseCores_machine] at hU
      unfold MachineState.releaseThread at hU
      rw [MachineState.releaseThreadOnCores_residentOnCore] at hU
      split at hU
      · cases hU
      · exact Or.inl hU)
    (by rw [finaliseThreadReleaseCores_scheduler])
    (by rw [finaliseThreadReleaseCores_scheduler])).entry

/-- A context's release of its thread is a run-queue stage. -/
theorem finaliseScReleaseStep_runQueueEntryStage (st : SystemState) :
    FinaliseScReleaseStep (SystemState.RunQueueEntryStage st) :=
  fun _ _ _ _ _ _ h _ _ _ _ hOk => h.trans (cancelBoundDonationOnCore_runQueueStage hOk).entry

/-- A reply-blocked caller's cancel with its boost reverted is a run-queue stage. -/
theorem finaliseReplyStep_runQueueEntryStage (st : SystemState) :
    FinaliseReplyStep (SystemState.RunQueueEntryStage st) :=
  fun s _ _ c t h _ _ _ _ =>
    h.trans ((cancelIpcBlockingReclaimed_runQueueStage s c t).trans
      (finaliseReplyRevert_runQueueStage _ _)).entry

/-- WS-ZA ZA6.33: **the head cut is a run-queue stage**: a reply stored over
itself, a context's head cleared (no refill field), and a holder's
owner code cleared under the key hook. -/
theorem cutCancelledCallerHead_runQueueStage (st : SystemState) (tcb : TCB) :
    RunQueueStage st (Lifecycle.Suspend.cutCancelledCallerHead st tcb) :=
  Lifecycle.Suspend.cutCancelledCallerHead_closed (RunQueueStage st)
    (fun _ s1 _ _ scId h _ hR hS => (h.trans (storeObject_replyOver_runQueueStage hR hS)).trans
      (updateSchedContext_runQueueStage s1 scId _))
    (fun s _ holder _ _ h _ _ _ =>
      (h.trans (RunQueueStage.updateTcb s holder
        (f := fun t => { t with scBindingOwnerCode := 0 }) (fun _ _ => rfl))).trans
        (markKeyChangeFrom_runQueueStage _ _ holder))
    st tcb (RunQueueStage.refl st)

/-- An object with its notification-link word cleared: a context's
notification code and a notification's context code; every other object as it
is. -/
def _root_.SeLe4n.Model.KernelObject.withoutNotificationLinks : KernelObject → KernelObject
  | .schedContext sc => .schedContext { sc with notificationCode := 0 }
  | .notification n => .notification { n with schedContextCode := 0 }
  | o => o

/-- **Two stores agreeing off the notification links**: every slot holds the
same object once its notification-link word is cleared. -/
def objectsAgreeOffNotificationLinks (st' st : SystemState) : Prop :=
  ∀ x : SeLe4n.ObjId, (st'.objects[x]?).map KernelObject.withoutNotificationLinks =
    (st.objects[x]?).map KernelObject.withoutNotificationLinks

namespace objectsAgreeOffNotificationLinks

theorem trans {a b c : SystemState} (h₂ : objectsAgreeOffNotificationLinks c b)
    (h₁ : objectsAgreeOffNotificationLinks b a) : objectsAgreeOffNotificationLinks c a :=
  fun x => (h₂ x).trans (h₁ x)

/-- A thread holds no notification-link word, so every thread reads as before. -/
theorem getTcb? {st st' : SystemState} (h : objectsAgreeOffNotificationLinks st' st)
    (t : SeLe4n.ThreadId) : st'.getTcb? t = st.getTcb? t := by
  have e := h t.toObjId
  unfold SystemState.getTcb?
  revert e
  cases st'.objects[t.toObjId]? <;> cases st.objects[t.toObjId]? <;> intro e
  · rfl
  · rename_i o; cases o <;> cases e
  · rename_i o; cases o <;> cases e
  · rename_i a b
    simp only [Option.map_some, Option.some.injEq] at e
    cases a <;> cases b <;>
      simp only [KernelObject.withoutNotificationLinks, reduceCtorEq, KernelObject.tcb.injEq,
        KernelObject.schedContext.injEq, KernelObject.notification.injEq] at e ⊢ <;>
      first | rfl | rw [e]

/-- A one-object write whose object agrees with the slot's off the link word. -/
theorem insert {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (hO : st'.objects = st.objects.insert k o)
    (h : some (KernelObject.withoutNotificationLinks o) =
      (st.objects[k]?).map KernelObject.withoutNotificationLinks) :
    objectsAgreeOffNotificationLinks st' st := fun x => by
  rw [hO]
  by_cases hx : x = k
  · subst hx
    have e : (st.objects.insert x o)[x]? = some o :=
      RobinHood.RHTable.get_after_insert_eq st.objects x o hInv
    rw [e]; exact h
  · have e : (st.objects.insert k o)[x]? = st.objects[x]? :=
      RobinHood.RHTable.get_after_insert_ne st.objects k x o
        (by intro h'; exact hx (eq_of_beq h').symm) hInv
    rw [e]

/-- A context's notification code rewritten. -/
theorem notificationCodeWrite {st : SystemState} {s : SeLe4n.SchedContextId}
    {sc : SchedContext} (hS : st.getSchedContext? s = some sc) (c : Nat) (hInv : st.objects.invExt) :
    objectsAgreeOffNotificationLinks
      (st.updateSchedContext s (fun sc => { sc with notificationCode := c })) st :=
  .insert hInv (congrArg SystemState.objects (SystemState.updateSchedContext_eq_of_some hS _))
    (by rw [(SystemState.getSchedContext?_eq_some_iff st s sc).mp hS]; rfl)

/-- A notification's context code rewritten. -/
theorem notificationLinkInsert {st : SystemState} {n : SeLe4n.ObjId}
    {ntfn : Notification} (h1 : st.objects[n]? = some (.notification ntfn)) (c : Nat)
    (hInv : st.objects.invExt) :
    objectsAgreeOffNotificationLinks
      { st with objects := st.objects.insert n (.notification { ntfn with schedContextCode := c }) } st :=
  .insert hInv rfl (by rw [h1]; rfl)

end objectsAgreeOffNotificationLinks

/-- **A step that writes only notification-link words and no scheduler field is
a run-queue stage**: every thread, release link, refill view and yield code
reads as before; the link agreement is the step's own (`hN`). -/
theorem runQueueStage_of_objectsAgreeOffNotificationLinks {st st' : SystemState}
    (hA : st.objects.invExt → objectsAgreeOffNotificationLinks st' st)
    (hS : st.objects.invExt → st'.scheduler = st.scheduler)
    (hM' : st.objects.invExt → st'.machine = st.machine)
    (hI : st.objects.invExt → st'.objects.invExt)
    (hN : st.objects.invExt → notificationLinksAgree st → notificationLinksAgree st') :
    RunQueueStage st st' := by
  refine RunQueueStage.of_invExt fun hInv => ?_
  have hS := hS hInv
  have hM' := hM' hInv
  have hT := (hA hInv).getTcb?
  have hL : ∀ c t, st'.runLinkOn c t = st.runLinkOn c t := by
    intro c t; unfold SystemState.runLinkOn; rw [hT t]
  have hM : SystemState.StateMono st st' := SystemState.StateMono.of_stateFields (fun t => by rw [hT t])
  have hRel : SystemState.releaseStateAgree st' st :=
    ⟨.of_map KernelObject.withoutNotificationLinks (fun o _ => by cases o <;> rfl) (hA hInv),
      by rw [hS]⟩
  have hV : RefillViewsKept st' st :=
    RefillViewsKept.of_map KernelObject.withoutNotificationLinks (fun o => by cases o <;> rfl) (hA hInv)
  have hY : YieldLinksKept st' st :=
    YieldLinksKept.of_map KernelObject.withoutNotificationLinks (fun o => by cases o <;> rfl) (hA hInv)
  exact ⟨⟨fun _ r => ⟨hI hInv, SystemState.runQueueRefined_of_frame hL (by rw [hS]) (by rw [hS]) r⟩,
      fun _ _ r => hRel.refined r,
      fun _ _ _ q s => SystemState.refillsSoundExcept_of_kept hV
        (fun c => by rw [hRel.replenishQueueOnCore c]) (hRel.refined q) s,
      fun _ _ y => SystemState.yieldLinksAgree_of_kept hY y,
      fun h _ n => hN h n,
      fun _ _ => .of_kept hY (by rw [hM'])⟩,
    fun _ _ _ _ d => SystemState.currentDequeuedUniqueExcept_of_eq (by rw [hS]) hL hM d,
    fun _ _ => hM⟩

/-- **A context's reply-stack unlink is a run-queue stage** (seL4's
`schedContext_unbindReply`): a Reply stored over itself with its upward link
cleared, then the context's head, neither a scheduling link. -/
theorem schedContextUnbindReply_runQueueStage (st : SystemState) (x : SeLe4n.ObjId) :
    SystemState.RunQueueStage st (schedContextUnbindReply st x) :=
  schedContextUnbindReply_induct (fun a b => SystemState.RunQueueStage a b) st x
    (SystemState.RunQueueStage.refl st)
    (fun _ _ _ _ _ _ hR _ hS => (storeObject_replyOver_runQueueStage hR hS).trans
      (updateSchedContext_runQueueStage _ _ _))

/-- **The notification unbind read from the context's end is a run-queue
stage**: two link words written, both ends cleared together
(`unbindSchedContextNotification_preserves_notificationLinksAgree`). -/
theorem unbindSchedContextNotification_runQueueStage (st : SystemState)
    (s : SeLe4n.SchedContextId) : SystemState.RunQueueStage st (unbindSchedContextNotification st s) := by
  refine runQueueStage_of_objectsAgreeOffNotificationLinks (fun hInv => ?_)
    (fun _ => unbindSchedContextNotification_scheduler st s)
    (fun _ => unbindSchedContextNotification_machine st s) (fun hInv => ?_)
    (unbindSchedContextNotification_preserves_notificationLinksAgree st s)
  · rcases unbindSchedContextNotification_shape st s hInv with h | ⟨sc, hS, h | ⟨n, ntfn, h1, h⟩⟩
    · rw [h]; exact fun _ => rfl
    · rw [h]; exact .notificationCodeWrite hS 0 hInv
    · rw [h]
      have hI1 := SystemState.updateSchedContext_preserves_objects_invExt st s
        (fun c => { c with notificationCode := 0 }) hInv
      exact (objectsAgreeOffNotificationLinks.notificationLinkInsert h1 0 hI1).trans
        (.notificationCodeWrite hS 0 hInv)
  · have hI1 := SystemState.updateSchedContext_preserves_objects_invExt st s
      (fun c => { c with notificationCode := 0 }) hInv
    rcases unbindSchedContextNotification_shape st s hInv with h | ⟨sc, hS, h | ⟨n, ntfn, h1, h⟩⟩
    · rw [h]; exact hInv
    · rw [h]; exact hI1
    · rw [h]; exact RobinHood.RHTable.insert_preserves_invExt _ _ _ hI1

/-- **The finalisation is a kernel entry's worth of run-queue steps**, every
step of it (`finaliseFinalObject_closed`): each cancel's and each unbind's
stage, a context's dequeue of its holder (`descheduleAt_runQueueStage`), a
finalised thread's suspend (`finaliseSuspend_runQueueEntryStage`), the
release of the cores' holds on it, which writes no object and no queue, a
context's reply-stack unlink (a reply and a context rewritten), a reply's
caller cancel (a head reply's with its loan returned and its holder
descheduled: `cancelIpcBlockingReclaimed_runQueueStage`) with its boost
reverted, a stashed reply's unlink (a stash
field rewritten, off the run links), the yield steps (the yield-link
codes, a context's consumed count and a yielder's return registers), and a
reply's pop off an unheld context with its settle
(`finaliseReplyUnheldPop_runQueueStage`), and the notification unbind, two
link words off every run-queue view
(`unbindSchedContextNotification_runQueueStage`). -/
theorem finaliseFinalObject_runQueueEntryStage (target : Nat) (st : SystemState) :
    SystemState.RunQueueEntryStage st (finaliseFinalObject target st) :=
  finaliseFinalObject_closed (SystemState.RunQueueEntryStage st)
    (fun e q s ep t tcb h hE hH hT hC =>
      h.trans (storeEndpointWaiterCancelled_runQueueEntryStage s e q ep t tcb hE hH hT hC _))
    (fun n s _ t tcb h _ _ hT hC =>
      h.trans (notificationWaiterCancel_runQueueStage s n t tcb hT hC).entry)
    (finaliseUnbindStep_runQueueEntryStage st)
    (fun s t _ h _ _ _ _ => h.trans (descheduleAt_runQueueStage s t _).entry)
    (finaliseScReleaseStep_runQueueEntryStage st)
    (finaliseNotificationCancelStep_runQueueEntryStage st)
    (finaliseEndpointCancelStep_runQueueEntryStage st)
    (finaliseSuspendStep_runQueueEntryStage st)
    (finaliseReleaseStep_runQueueEntryStage st)
    (fun _ s1 x _ _ _ h _ _ hR _ hS _ _ _ _ =>
      h.trans ((storeObject_replyOver_runQueueStage hR hS).trans
        (updateSchedContext_runQueueStage s1 ⟨x.val⟩ _)).entry)
    (finaliseReplyStep_runQueueEntryStage st)
    (fun s _ _ tid _ h _ _ e => e ▸ h.trans
      (RunQueueStage.updateTcb s tid (f := TCB.stashCleared) (fun _ _ => rfl)).entry)
    ⟨fun s t h => h.trans (SystemState.cancelYieldTo_runQueueStage s t).entry,
     fun s c h => h.trans (SystemState.completeYieldFrom_runQueueStage s c).entry⟩
    (fun _ _ _ _ h hT _ hS => h.trans (orphanReplyWaiter_runQueueStage hT hS).entry)
    (fun s _ r c _ h _ _ _ _ => h.trans (finaliseReplyUnheldPop_runQueueStage s r c).entry)
    (fun s _ _ _ t h _ _ _ _ => h.trans (cutCancelledCallerHead_runQueueStage s t).entry)
    (fun s c h => h.trans (unbindSchedContextNotification_runQueueStage s c).entry)
    target st ⟨SystemState.RunQueueLinkStage.refl st, fun _ _ _ d => d⟩

/-- A line's state change writes the tree's issued lines and the mask alone. -/
theorem setIrqLineSignal_runQueueStage (st : SystemState) (line : Nat) (signal : Bool) :
    RunQueueStage st (Architecture.setIrqLineSignal st line signal) :=
  RunQueueStage.of_frame (Architecture.setIrqLineSignal_objects st _ _)
    (by rw [Architecture.setIrqLineSignal_scheduler])
    (by rw [Architecture.setIrqLineSignal_scheduler])
    (by rw [Architecture.setIrqLineSignal_scheduler])

/-- A node's retire writes the tree's issued lines and the mask alone (stated
through the line's state change: the frame tactics on the retire's own form
recurse too deep in the kernel). -/
theorem retireIrqNode_runQueueStage (st : SystemState) (x : SeLe4n.ObjId) :
    RunQueueStage st (retireIrqNode st x) :=
  setIrqLineSignal_runQueueStage st _ false

/-- The retire keeps the run queues in agreement: a node's retire writes the
tree's issued lines and the mask alone, any other target's is the release, the
finalisation and `retireFinalObject`. -/
theorem retireFinalisedObject_runQueueEntryStage (ec : Concurrency.CoreId)
    (target recorder : Nat) (st : SystemState) :
    SystemState.RunQueueEntryStage st (retireFinalisedObject ec target recorder st) := by
  rcases retireFinalisedObject_cases ec target recorder st with ⟨-, hE⟩ | ⟨-, hE⟩
  · exact hE ▸ (retireIrqNode_runQueueStage st _).entry
  · rw [hE]
    exact ((releaseFinalRegistration_runQueueStage _ st).entry.trans
      (finaliseFinalObject_runQueueEntryStage _ _)).trans
      (retireFinalObject_runQueueStage ec _ _ _).entry

theorem cspaceDeleteSlotFinalising_runQueueEntryStage {ec : Concurrency.CoreId}
    {addr : CSpaceAddr} {st st' : SystemState}
    (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    SystemState.RunQueueEntryStage st st' := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  exact ((cspaceDeleteSlot_runQueueStage hD).trans
    (finaliseDestroyedCapabilities_runQueueStage hF)).entry.trans
    (retireFinalisedObject_runQueueEntryStage ec _ _ st2)

theorem cspaceRevokeCdtFinalising_runQueueEntryStage {ec : Concurrency.CoreId}
    {addr : CSpaceAddr} {st st' : SystemState}
    (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    SystemState.RunQueueEntryStage st st' :=
  cspaceRevokeCdtFinalising_closed (SystemState.RunQueueEntryStage st)
    (fun _ _ _ hQ hD => hQ.trans (cspaceDeleteSlotFinalising_runQueueEntryStage hD))
    (fun d s hQ => hQ.trans (finaliseFinalObject_runQueueEntryStage d s))
    ⟨SystemState.RunQueueLinkStage.refl st, fun _ _ _ d => d⟩ h

/-- `.tcbSetSpace` through the zombie delete keeps the run queues in agreement:
the loop's passes are finalising deletes and finalisations, and the plain space
change after them is a run-queue stage (`copyThreadSpaces_runQueueStage`). -/
theorem copyThreadSpacesZombie_runQueueEntryStage {ec : Concurrency.CoreId}
    {st st' : SystemState} {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr}
    (h : copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    SystemState.RunQueueEntryStage st st' :=
  copyThreadSpacesZombie_closed (SystemState.RunQueueEntryStage st)
    (fun _ _ _ hQ hD => hQ.trans (cspaceDeleteSlotFinalising_runQueueEntryStage hD))
    (fun d s hQ => hQ.trans (finaliseFinalObject_runQueueEntryStage d s))
    (fun _ _ hQ hS => hQ.trans (RunQueueStage.entry (copyThreadSpaces_runQueueStage hS)))
    ⟨SystemState.RunQueueLinkStage.refl st, fun _ _ _ d => d⟩ h

theorem cspaceDeleteSlotZombie_runQueueEntryStage {ec : Concurrency.CoreId}
    {addr : CSpaceAddr} {st st' : SystemState}
    (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    SystemState.RunQueueEntryStage st st' :=
  cspaceDeleteSlotZombie_closed (SystemState.RunQueueEntryStage st)
    (fun _ _ _ hQ hD => hQ.trans (cspaceDeleteSlotFinalising_runQueueEntryStage hD))
    (fun d s hQ => hQ.trans (finaliseFinalObject_runQueueEntryStage d s))
    ⟨SystemState.RunQueueLinkStage.refl st, fun _ _ _ d => d⟩ h

/-! ### Page tables and the untyped carve -/

/-- An ASID invalidation writes the TLB views alone. -/
theorem tlbInvalidateAsidBroadcast_runQueueStage (st : SystemState) (asid : SeLe4n.ASID) :
    RunQueueStage st (Architecture.tlbInvalidateAsidBroadcast st asid) :=
  RunQueueStage.of_frame (Architecture.tlbInvalidateAsidBroadcast_objects _ _)
    (by rw [Architecture.tlbInvalidateAsidBroadcast_scheduler])
    (by rw [Architecture.tlbInvalidateAsidBroadcast_scheduler])

/-- WS-SX SX53.3 part 3.3: **the parent-entry write keeps the run queues in
agreement**: it stores a root over a root or a table over a table. -/
theorem writeSlotEntry_runQueueStage {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState}
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st')) :
    RunQueueStage st st' :=
  Architecture.writeSlotEntry_stage (RunQueueStage.refl _)
    (fun _ _ _ ho hs => storeObject_inert_runQueueStage hs ho
      (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h))
    (fun _ _ _ ho hs => storeObject_inert_runQueueStage hs ho
      (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h)) h

theorem pageTableMap_runQueueStage {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (h : Architecture.pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    RunQueueStage st st' := by
  refine RunQueueStage.of_invExt fun hInv => ?_
  obtain ⟨table, root, level, st1, st2, hT, hR, -, -, -, -, hS1, hS2, hW⟩ :=
    Architecture.pageTableMap_ok tableId rootId vaddr st st' h
  have hT' := (SystemState.getPageTable?_eq_some_iff st tableId table).mp hT
  have hR' := (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).mp hR
  have hNe : rootId ≠ tableId := by
    intro hEq; subst hEq; rw [hT'] at hR'; cases hR'
  have hR1 : ∀ ws, (Architecture.recordPhysicalWrites st1 ws).objects[rootId]? =
      some (.vspaceRoot root) := fun _ => by
    rw [Architecture.recordPhysicalWrites_objects, storeObject_objects_ne _ _ _ _ _ hNe hInv hS1]
    exact hR'
  exact ((storeObject_inert_runQueueStage hS1 hT' (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h)).trans
    (recordPhysicalWrites_runQueueStage _ _)).trans
    (storeObject_inert_runQueueStage hS2 (hR1 _) (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h))
    |>.trans (writeSlotEntry_runQueueStage hW)

/-- WS-SX SX53.2 part 8: **an ASID entry write keeps the run queues in
agreement**: it rewrites one ASID pool's array in place, and a pool is no
thread, holds no release, refill, yield or notification link, and the write
touches neither the scheduler nor the machine. -/
theorem withAsidEntry_runQueueStage (st : SystemState) (a : SeLe4n.ASID) (w : Nat) :
    RunQueueStage st (st.withAsidEntry a w) := by
  have hEq := SystemState.withAsidEntry_eq_objects st a w
  have hProj : ∀ {β : Type} (F : Option KernelObject → β),
      (∀ p q, F (some (.asidPool p)) = F (some (.asidPool q))) →
      ∀ x : SeLe4n.ObjId, F (st.withAsidEntry a w).objects[x]? = F st.objects[x]? := by
    intro β F hF x
    rcases SystemState.withAsidEntry_objects st a w x with e | ⟨⟨p, hp⟩, ⟨p', hp'⟩⟩
    · rw [e]
    · rw [hp, hp']; exact hF _ _
  have hG : ∀ t, (st.withAsidEntry a w).getTcb? t = st.getTcb? t := fun t =>
    hProj (fun o => match o with | some (.tcb t) => some t | _ => none) (fun _ _ => rfl) _
  have hRel : SystemState.releaseStateAgree (st.withAsidEntry a w) st :=
    ⟨.of_objReleaseLinkOn fun k c => hProj (SystemState.objReleaseLinkOn · c) (fun _ _ => rfl) k,
      by rw [hEq]⟩
  have hV : RefillViewsKept (st.withAsidEntry a w) st := fun k v h => by
    rwa [hProj objRefillView (fun _ _ => rfl) k] at h
  exact RunQueueStage.of_tcbFrame hG (SystemState.withAsidEntry_objects_invExt a w)
    (by rw [hEq]) (by rw [hEq]) (by rw [hEq]) (fun _ q => hRel.refined q)
    (fun _ _ q s => SystemState.refillsSoundExcept_of_kept hV
      (fun c => by rw [hRel.replenishQueueOnCore c]) (hRel.refined q) s)
    (fun _ k => hProj objYieldCodes (fun _ _ => rfl) k)
    (fun _ k => hProj Kernel.objNotificationLinkCodes (fun _ _ => rfl) k)
    (by rw [hEq])

/-- WS-SX SX53.2 part 3: **the ASID assign keeps the run queues in agreement**:
(part 8) it writes its pool's entry (`withAsidEntry_runQueueStage`), then
stores an address space over an address space. -/
theorem asidPoolAssign_runQueueStage {pool : SeLe4n.ObjId} {rootId : SeLe4n.ObjId}
    {st st' : SystemState} (h : Architecture.asidPoolAssign pool rootId st = .ok ((), st')) :
    RunQueueStage st st' := by
  obtain ⟨root, a, hC, hS⟩ := Architecture.asidPoolAssign_ok h
  exact (withAsidEntry_runQueueStage st a _).trans
    (storeObject_inert_runQueueStage hS
      (Architecture.withAsidBound_objects_of_kind a rootId (Architecture.asidPoolAssignChecks_ok hC).1)
      (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h))

theorem pageTableUnmap_runQueueStage {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (h : Architecture.pageTableUnmap tableId st = .ok ((), st')) : RunQueueStage st st' := by
  refine RunQueueStage.of_invExt fun hInv => ?_
  unfold Architecture.pageTableUnmap at h
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at h; cases h
  | some table =>
    rw [hT] at h
    have hT' := (SystemState.getPageTable?_eq_some_iff st tableId table).mp hT
    simp only at h
    cases hI : table.installedIn with
    | none => rw [hI] at h; cases h; exact RunQueueStage.refl _
    | some inst =>
      rw [hI] at h
      simp only at h
      cases hR : st.getVSpaceRoot? inst.root with
      | none =>
        rw [hR] at h
        exact (recordPhysicalWrites_runQueueStage _ _).trans
          (storeObject_inert_runQueueStage h
            (by rw [Architecture.recordPhysicalWrites_objects]; exact hT')
            (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h))
      | some root =>
        rw [hR] at h
        have hR' := (SystemState.getVSpaceRoot?_eq_some_iff st inst.root root).mp hR
        simp only at h
        split at h
        · cases hS1 : storeObject tableId _ st with
          | error e => rw [hS1] at h; cases h
          | ok p =>
            obtain ⟨⟨⟩, st1⟩ := p
            rw [hS1] at h
            have hNe : inst.root ≠ tableId := by
              intro hEq; rw [hEq, hT'] at hR'; cases hR'
            dsimp only at h
            have hR1 : (Architecture.performDetachWrites st1 root inst tableId).objects[inst.root]? =
                some (.vspaceRoot root) := by
              rw [Architecture.performDetachWrites_objects,
                storeObject_objects_ne _ _ _ _ _ hNe hInv hS1]
              exact hR'
            have hP : RunQueueStage st1 (Architecture.performDetachWrites st1 root inst tableId) := by
              unfold Architecture.performDetachWrites
              split
              · exact (recordPhysicalWrites_runQueueStage _ _).trans
                  (tlbInvalidateAsidBroadcast_runQueueStage _ _)
              · exact recordPhysicalWrites_runQueueStage _ _
            cases hS2 : storeObject inst.root (.vspaceRoot (root.withoutSubtree inst tableId))
                (Architecture.performDetachWrites st1 root inst tableId) with
            | error e => rw [hS2] at h; cases h
            | ok p2 =>
              obtain ⟨⟨⟩, st2⟩ := p2
              rw [hS2] at h
              exact (((storeObject_inert_runQueueStage hS1 hT' (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h)).trans
                hP).trans
                (storeObject_inert_runQueueStage hS2 hR1 (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h))).trans
                (writeSlotEntry_runQueueStage h)
        · exact (recordPhysicalWrites_runQueueStage _ _).trans
            (storeObject_inert_runQueueStage h
              (by rw [Architecture.recordPhysicalWrites_objects]; exact hT')
              (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h))

theorem untypedRetypeObject_runQueueStage {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState}
    (hIdFresh : carveIdFresh st src childId)
    (h : untypedRetypeObject src childId dst req st = .ok ((), st')) : RunQueueStage st st' := by
  refine RunQueueStage.of_invExt fun hInv => ?_
  obtain ⟨utCap, untypedId, ut, st1, st2, _, _, _, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hIdFresh h
  have hFresh := untypedStage_childId_fresh src untypedId childId _ _ st st1 hRt
  obtain ⟨ut₀, ut', cap, stUt, _, stCh, cn, hUt, _, _, _, _, _, _, _, _, _, hStUt, hStCh, hOCh,
    hStIdx⟩ := untypedStage_ok_stores st st1 src untypedId childId _ _ hInv hRt
  have hNe : childId ≠ untypedId := by
    intro h; rw [h, hUt] at hFresh; simp at hFresh
  have hChildNone : stUt.objects[childId]? = none := by
    rw [storeObject_objects_ne _ _ _ _ _ hNe hInv hStUt]
    cases h : st.objects[childId]? with
    | none => rfl
    | some _ => rw [h] at hFresh; simp at hFresh
  have k1 := storeObject_inert_runQueueStage hStUt hUt (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h)
  have k2 : RunQueueStage stUt stCh := by
   cases req with
   | schedContext _ =>
    unfold storeObject at hStCh; cases hStCh
    exact RunQueueStage.insert_freshContext rfl rfl rfl hChildNone rfl
      (schedContextWellFormed_empty _) rfl
      (fun c => by rw [hChildNone]; simp [SystemState.objReleaseLinkOn, SchedContext.releaseLinkOn,
        SeLe4n.Kernel.SchedContext.empty])
   | _ =>
    exact RunQueueStage.storeObject hStCh (fun c => by rw [hChildNone]; rfl)
      (by
        rw [hChildNone]
        first
        | exact SystemState.objStateMono_nonTcb rfl rfl
        | (refine ⟨fun _ h => ?_, fun _ h _ => ?_, fun _ _ h => ?_⟩
           · cases h
           · cases h; exact .inl rfl
           · cases h; rfl))
      (fun c => by rw [hChildNone]; rfl) (by rw [hChildNone]; rfl)
  have k3 := storeObject_inert_runQueueStage hStIdx hOCh (fun _ h => KernelObject.noConfusion h) (fun _ h => KernelObject.noConfusion h)
  have kZ : RunQueueStage st1 (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))) :=
    RunQueueStage.of_frame (CarveRequest.scrub_objects _ _ _ _)
      (by rw [CarveRequest.scrub_scheduler]) (by rw [CarveRequest.scrub_scheduler]) (by rw [CarveRequest.scrub_scheduler])
      (by rw [CarveRequest.scrub_scheduler]) (CarveRequest.scrub_residentCode _ _ _ _)
  exact ((((k1.trans k2).trans k3).trans kZ).trans (cspaceInsertSlot_runQueueStage hIns)).trans
    (cdtRecord_runQueueStage _ _ _ _)

end SeLe4n.Kernel
