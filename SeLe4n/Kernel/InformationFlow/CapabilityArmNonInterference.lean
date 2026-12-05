-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.API
import SeLe4n.Kernel.InformationFlow.PerCoreSchedulerNonInterference

/-!
# Nine dispatch arms under the projection

The operations of the seven dispatch arms that had no projection theorem
(WS-SX SX52, D78/D80), of the ASID-pool assign (SX53.2 part 3) and of the
ASID control's MakePool (SX53.2 part 6), each stated over the operation's
step:

* `.irqHandlerAck` (`Architecture.irqHandlerAck`) and `.vspaceUnifyInstruction`
  (`Architecture.vspaceUnifyInstructionPage`) write only the controller's mask
  and the cache-maintenance ledgers, which no view shows, so neither takes a
  hiddenness premise;
* `.pageTableMap` and `.pageTableUnmap` write the table and the address space
  it is installed in;
* `.mintReplyCap` (`mintReplyCapWithCdt`) writes the destination CNode and the
  derivation tree;
* `.irqControlGet` (`irqControlGetFromCap`) writes the line's state, which the
  projection shows through the line's interrupt node, the destination CNode
  and the derivation tree;
* `.asidPoolAssign` (`Architecture.asidPoolAssign`, WS-SX SX53.2 part 3) writes
  the address space it assigns, whose label its flow gate holds to the pool's
  (D89);
* `.asidControlMakePool` (`Architecture.asidControlMakePool`, WS-SX SX53.2
  part 6) writes the untyped capability's CNode, the destination CNode, the
  derivation tree and the ASID table's first free slot, whose label is the
  ASID-control holder's (`asidControlConfined`), so a hidden holder hides the
  pool;
* `.declassifySignal` (`notificationSignalDeclassifiedCrossCoreDispatch`) is
  the ordinary bound-aware signal, the audit record and the donation; it is
  stated on every core's view, as `sendSignalOnCore_lowEquivalent` is.

The capability-only arms run no flow gate, so each theorem but the first two
takes the objects the arm writes hidden.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

section CapabilityArmProjection

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **`.irqHandlerAck` is invisible to every observer**: the acknowledge
writes only the controller's mask word for the line, which no view shows. -/
theorem irqHandlerAck_preserves_projection {st st' : SystemState} {line : Nat}
    (hStep : Architecture.irqHandlerAck line st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold Architecture.irqHandlerAck at hStep
  split at hStep
  · cases hStep; rfl
  · cases hStep

/-- **`.vspaceUnifyInstruction` is invisible to every observer**: it writes
only the per-core instruction-cache views and the maintenance ledger, which
no view shows. -/
theorem vspaceUnifyInstructionPage_preserves_projection {st st' : SystemState}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    (hStep : Architecture.vspaceUnifyInstructionPage asid vaddr st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold Architecture.vspaceUnifyInstructionPage at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · cases hStep
    · cases hStep; rfl

/-- **`.pageTableMap` is invisible** when the table and the address space it is
installed in are hidden: the install stores the table's record, then the root
with its new slot, beside a physical-write record no view shows. -/
theorem pageTableMap_preserves_projection {st st' : SystemState}
    {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    (hTableHigh : objectObservable ctx observer tableId = false)
    (hRootHigh : objectObservable ctx observer rootId = false)
    (hObjInv : st.objects.invExt)
    (hStep : Architecture.pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨table, root, level, st1, -, -, -, -, -, -, hS1, hS2⟩ :=
    Architecture.pageTableMap_ok tableId rootId vaddr st st' hStep
  have h1 := storeObject_preserves_projection ctx observer st st1 _ _ hTableHigh hObjInv hS1
  have hInv1 := storeObject_preserves_objects_invExt' st _ _ _ hObjInv hS1
  exact (storeObject_preserves_projection ctx observer (Architecture.recordPhysicalWrites st1 _)
    st' rootId _ hRootHigh hInv1 hS2).trans h1

/-- The detach's writes (the write ledger, the scalar TLB view and every
core's) are no view's. -/
theorem performDetachWrites_preserves_projection (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    projectState ctx observer (Architecture.performDetachWrites st root inst table) =
      projectState ctx observer st := by
  unfold Architecture.performDetachWrites
  rw [Architecture.tlbInvalidateAsidBroadcast_eq_with]
  rfl

/-- **`.pageTableUnmap` is invisible** when the table is hidden and so is the
address space its record says it is installed in: the unmap clears the
table's record, then writes that root without the table's subtree, beside the
detach's ledger and TLB writes, which no view shows. -/
theorem pageTableUnmap_preserves_projection {st st' : SystemState} {tableId : SeLe4n.ObjId}
    (hTableHigh : objectObservable ctx observer tableId = false)
    (hRootHigh : ∀ table inst, st.getPageTable? tableId = some table →
      table.installedIn = some inst → objectObservable ctx observer inst.root = false)
    (hObjInv : st.objects.invExt)
    (hStep : Architecture.pageTableUnmap tableId st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold Architecture.pageTableUnmap at hStep
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at hStep; cases hStep
  | some table =>
    rw [hT] at hStep
    simp only at hStep
    cases hI : table.installedIn with
    | none => rw [hI] at hStep; cases hStep; rfl
    | some inst =>
      rw [hI] at hStep
      simp only at hStep
      cases hR : st.getVSpaceRoot? inst.root with
      | none =>
        rw [hR] at hStep
        exact storeObject_preserves_projection ctx observer st st' _ _ hTableHigh hObjInv hStep
      | some root =>
        rw [hR] at hStep
        simp only at hStep
        split at hStep
        · cases hS1 : storeObject tableId _ st with
          | error e => rw [hS1] at hStep; cases hStep
          | ok p =>
            obtain ⟨⟨⟩, st1⟩ := p
            rw [hS1] at hStep
            have h1 := storeObject_preserves_projection ctx observer st st1 _ _ hTableHigh
              hObjInv hS1
            have hInv1 := storeObject_preserves_objects_invExt' st _ _ _ hObjInv hS1
            have hInvD : (Architecture.performDetachWrites st1 root inst tableId).objects.invExt := by
              unfold Architecture.performDetachWrites
              rw [Architecture.tlbInvalidateAsidBroadcast_objects]
              exact hInv1
            rw [storeObject_preserves_projection ctx observer _ st' inst.root _
              (hRootHigh table inst hT hI) hInvD hStep,
              performDetachWrites_preserves_projection, h1]
        · exact storeObject_preserves_projection ctx observer st st' _ _ hTableHigh hObjInv hStep

/-- **`.mintReplyCap` is invisible** when the destination CNode is hidden: the
mint reads the source slot, inserts the reply capability at the destination,
and records the derivation edge, which writes only the tree and links. -/
theorem mintReplyCapWithCdt_preserves_projection {st st' : SystemState}
    {src dst : CSpaceAddr}
    (hDstHigh : objectObservable ctx observer dst.cnode = false)
    (hObjInv : st.objects.invExt)
    (hStep : mintReplyCapWithCdt src dst st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold mintReplyCapWithCdt at hStep
  cases hM : mintReplyCap src dst st with
  | error e => rw [hM] at hStep; cases hStep
  | ok p =>
    obtain ⟨⟨⟩, st1⟩ := p
    rw [hM] at hStep
    cases hStep
    have hIns : ∃ cap, cspaceInsertSlot dst cap st = .ok ((), st1) := by
      unfold mintReplyCap at hM
      cases hL : cspaceLookupSlot src st with
      | error e => rw [hL] at hM; cases hM
      | ok q =>
        obtain ⟨parent, stL⟩ := q
        have hEq := cspaceLookupSlot_state_eq st stL src parent hL
        subst hEq
        rw [hL] at hM
        simp only at hM
        split at hM
        · split at hM
          · exact ⟨_, hM⟩
          · cases hM
        · cases hM
    obtain ⟨cap, hI⟩ := hIns
    have hInv1 := cspaceInsertSlot_preserves_objects_invExt st st1 dst cap hObjInv hI
    obtain ⟨_cn, -, -, -, hS⟩ := cspaceInsertSlot_ok_decompose st st1 dst cap hI
    rw [projectState_cdtAddChild ctx observer _ _ _ _ hInv1]
    exact storeObject_preserves_projection ctx observer st st1 _ _ hDstHigh hObjInv hS

/-- **`irqControlGet` is invisible** when the line's interrupt node and the
destination CNode are hidden: the line's state is shown only through its node
(`setIrqLineSignal_preserves_projection`), the handler capability lands in the
destination CNode, and the derivation edge writes only the tree and links. -/
theorem irqControlGet_preserves_projection {st st' : SystemState}
    {control dst : CSpaceAddr} {line : Nat}
    (hNodeHigh : objectObservable ctx observer (irqNodeId line) = false)
    (hDstHigh : objectObservable ctx observer dst.cnode = false)
    (hObjInv : st.objects.invExt)
    (hStep : irqControlGet control dst line st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold irqControlGet at hStep
  split at hStep
  · cases hStep
  · cases hI : cspaceInsertSlot dst (Capability.irqHandlerOf line)
        (Architecture.setIrqLineSignal st line true) with
    | error e => rw [hI] at hStep; cases hStep
    | ok p =>
      obtain ⟨⟨⟩, st1⟩ := p
      rw [hI] at hStep
      cases hStep
      have hInv0 : (Architecture.setIrqLineSignal st line true).objects.invExt := hObjInv
      have hInv1 := cspaceInsertSlot_preserves_objects_invExt _ st1 dst _ hInv0 hI
      obtain ⟨_cn, -, -, -, hS⟩ := cspaceInsertSlot_ok_decompose _ st1 dst _ hI
      rw [projectState_cdtAddChild ctx observer _ _ _ _ hInv1,
        storeObject_preserves_projection ctx observer _ st1 _ _ hDstHigh hInv0 hS]
      exact setIrqLineSignal_preserves_projection ctx observer st line true hNodeHigh

/-- **The live `.irqControlGet` arm's transition is invisible** when the line
it names has a hidden interrupt node and the destination slot it resolves lies
in a hidden CNode: the decode, the line's refusal and the slot resolution read
only, then `irqControlGet` runs. -/
theorem irqControlGetFromCap_preserves_projection {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr}
    {args? : Except KernelError Architecture.SyscallArgDecode.IrqControlGetArgs}
    (hNodeHigh : ∀ args, args? = .ok args →
      objectObservable ctx observer (irqNodeId args.line) = false)
    (hDstHigh : ∀ args rootAddr control dst, args? = .ok args → root? = some rootAddr →
      resolveIssuingSlotsAt tid srcAddr rootAddr args.dstIndex args.dstDepth st =
        .ok (control, dst) →
      objectObservable ctx observer dst.cnode = false)
    (hObjInv : st.objects.invExt)
    (hStep : irqControlGetFromCap tid srcAddr root? args? st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold irqControlGetFromCap at hStep
  cases hA : args? with
  | error e => rw [hA] at hStep; cases hStep
  | ok args =>
    rw [hA] at hStep
    cases hR : root? with
    | none => rw [hR] at hStep; cases hStep
    | some rootAddr =>
      rw [hR] at hStep
      simp only at hStep
      split at hStep
      · cases hStep
      · cases hS : resolveIssuingSlotsAt tid srcAddr rootAddr args.dstIndex args.dstDepth st with
        | error e => rw [hS] at hStep; cases hStep
        | ok q =>
          obtain ⟨control, dst⟩ := q
          rw [hS] at hStep
          exact irqControlGet_preserves_projection (hNodeHigh args hA)
            (hDstHigh args rootAddr control dst hA hR hS) hObjInv hStep

/-- The declassifying signal on its core is the ordinary bound-aware signal's
state followed by an audit record, or its input state on a refusal. -/
theorem notificationSignalDeclassifiedOnCore_fst_cases (gctx : GenericLabelingContext)
    (declPolicy : DeclassificationPolicy) (n : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (c : CoreId) (st : SystemState) :
    (notificationSignalDeclassifiedOnCore gctx declPolicy n badge c st).1 = st ∨
      ∃ st1, (notificationSignalBoundOnCore n badge c st).1 = st1 ∧
        (notificationSignalDeclassifiedOnCore gctx declPolicy n badge c st).1 =
          { st1 with declassificationAudit :=
            (notificationSignalDeclassifiedOnCore gctx declPolicy n badge c st).1.declassificationAudit } := by
  unfold notificationSignalDeclassifiedOnCore
  cases hC : st.scheduler.currentOnCore c with
  | none => exact Or.inl rfl
  | some signaler =>
    dsimp only
    cases hN : st.getNotification? n with
    | none => dsimp only; split <;> exact Or.inl rfl
    | some _ =>
      dsimp only
      cases hP : declassifiedSignalPlan gctx declPolicy n
          (declassificationActorOf gctx signaler).domain with
      | error e => exact Or.inl rfl
      | ok records =>
        dsimp only
        cases hS : notificationSignalBoundOnCore n badge c st with
        | mk st1 r =>
          cases r with
          | error e => exact Or.inl rfl
          | ok sgi =>
            dsimp only
            cases hR : recordDeclassifiedHops c (declassificationActorOf gctx signaler) records st1 with
            | none => exact Or.inl rfl
            | some st2 =>
              exact Or.inr ⟨st1, rfl, recordDeclassifiedHops_frame _ _ _ st1 st2 hR⟩

/-- **The live `.declassifySignal` arm's transition is invisible on every
core** when what the ordinary signal writes is hidden (`boundSignalHidden`):
the declassifying signal performs the ordinary bound-aware signal's writes
(`notificationSignalBoundOnCore_lowEquivalent`), then appends to the audit
trail, which no view shows, then donates the notification's context to the
thread the signal woke (`maybeDonateSchedContext_lowEquivalent`), as the
ordinary `sendSignal` does.  The declassification downgrades the signal's
hop; the projection theorem is the ordinary signal's, so an observer that
cannot see the notification learns nothing from the downgrade. -/
theorem notificationSignalDeclassifiedCrossCoreDispatch_lowEquivalent
    (gctx : GenericLabelingContext) (declPolicy : DeclassificationPolicy) (n : SeLe4n.ObjId)
    (badge : SeLe4n.Badge) (c : CoreId) (st : SystemState) (hInv : st.objects.invExt)
    (h : boundSignalHidden ctx observer st n) :
    lowEquivalent_smp ctx observer
      (notificationSignalDeclassifiedCrossCoreDispatch gctx declPolicy n badge c st).1 st := by
  have hSigL := notificationSignalBoundOnCore_lowEquivalent ctx observer n badge c st hInv h
  have hSigI := notificationSignalBoundOnCore_preserves_objects_invExt n badge c st hInv
  have hSigC := notificationSignalBoundOnCore_ntfnContextsAgree n badge c st hInv
  -- what the declassifying signal leaves: its input state, or the ordinary
  -- signal's with the trail written
  have hOn : lowEquivalent_smp ctx observer
        (notificationSignalDeclassifiedOnCore gctx declPolicy n badge c st).1 st ∧
      (notificationSignalDeclassifiedOnCore gctx declPolicy n badge c st).1.objects.invExt ∧
      ntfnContextsAgree st (notificationSignalDeclassifiedOnCore gctx declPolicy n badge c st).1 := by
    rcases notificationSignalDeclassifiedOnCore_fst_cases gctx declPolicy n badge c st with
      hE | ⟨st1, hS1, hE⟩
    · rw [hE]; exact ⟨lowEquivalent_smp_refl st, hInv, ntfnContextsAgree.refl st⟩
    · rw [hE]
      subst hS1
      exact ⟨fun c' => hSigL c', hSigI, hSigC⟩
  refine notificationSignalDeclassifiedCrossCoreDispatch_induct
    (fun s => lowEquivalent_smp ctx observer s st) gctx declPolicy n badge c st hOn.1
    (fun t _ hW _ => ?_)
  obtain ⟨hTh, hTo⟩ := h.woken hW
  refine lowEquivalent_smp_trans (maybeDonateSchedContext_lowEquivalent _ n t hOn.2.1 hTh hTo ?_)
    hOn.1
  intro s hs
  rw [notificationContext?_congr hOn.2.2] at hs
  exact h.context s hs

/-- The boot core's reading of the declassifying dispatch's every-core
statement. -/
theorem notificationSignalDeclassifiedCrossCoreDispatch_preserves_projection
    (gctx : GenericLabelingContext) (declPolicy : DeclassificationPolicy) (n : SeLe4n.ObjId)
    (badge : SeLe4n.Badge) (c : CoreId) (st : SystemState) (hInv : st.objects.invExt)
    (h : boundSignalHidden ctx observer st n) :
    projectState ctx observer
        (notificationSignalDeclassifiedCrossCoreDispatch gctx declPolicy n badge c st).1 =
      projectState ctx observer st :=
  notificationSignalDeclassifiedCrossCoreDispatch_lowEquivalent gctx declPolicy n badge c st
    hInv h bootCoreId

/-- **WS-SX SX53.2 part 3: `.asidPoolAssign` is invisible** when the address
space it assigns and the pool it names are hidden: the assign stores the root
with its new ASID, and the binding writes an entry of that pool, which the
projection shows only to an observer the pool's label flows to (part 5).  The
label gate makes the two hidden together
(`asidPoolAssign_rootHidden_of_poolHidden`). -/
theorem asidPoolAssign_preserves_projection {st st' : SystemState} {slot : Nat}
    {rootId : SeLe4n.ObjId}
    (hRootHigh : objectObservable ctx observer rootId = false)
    (hPoolHigh : securityFlowsTo (ctx.asidPoolLabelOf slot) observer.clearance = false)
    (hObjInv : st.objects.invExt)
    (hStep : Architecture.asidPoolAssign slot rootId st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨root, a, hC, hS⟩ := Architecture.asidPoolAssign_ok hStep
  obtain ⟨-, -, -, hFree⟩ := Architecture.asidPoolAssignChecks_ok hC
  obtain ⟨-, -, hSlot⟩ := Architecture.asidPoolFreeAsid?_spec hFree
  refine (storeObject_preserves_projection ctx observer (Architecture.withAsidBound st a rootId) st'
    rootId _ hRootHigh hObjInv hS).trans ?_
  have hA : projectAsidPools ctx observer (Architecture.withAsidBound st a rootId) =
      projectAsidPools ctx observer st :=
    projectAsidPools_writeEntry_hidden ctx observer (a := a) (by rw [hSlot]; exact hPoolHigh) rfl
  unfold projectState
  rw [hA]
  rfl

/-- **WS-SX SX53.2 part 6: `.asidControlMakePool` is invisible** when the
untyped's capability's CNode, the destination's CNode and a CNode holding an
ASID-control capability are hidden: the pool capability lands in the
destination CNode, the derivation edge writes only the tree and links, the free
index is written in the untyped capability's CNode, and the pool goes into the
table's first free slot, whose label is the ASID-control holder's under
`asidControlConfined` (`pas_refined`'s ASID-control clause), so the observer
sees none of it. -/
theorem asidControlMakePool_preserves_projection {st st' : SystemState}
    {parent : CSpaceAddr} {rootCap? : Option Capability} {index : SeLe4n.CPtr} {depth : Nat}
    {ctl : SlotRef} {ctlCap : Capability} {code : Nat}
    (hParentHigh : objectObservable ctx observer parent.cnode = false)
    (hDstHigh : ∀ dst, Architecture.asidControlDstSlot rootCap? index depth st = .ok dst →
      objectObservable ctx observer dst.cnode = false)
    (hConfined : asidControlConfined ctx st)
    (hCtl : st.lookupSlotCap ctl = some ctlCap) (hCtlT : ctlCap.target = .asidControl code)
    (hCtlHigh : objectObservable ctx observer ctl.cnode = false)
    (hObjInv : st.objects.invExt)
    (hStep : Architecture.asidControlMakePool parent rootCap? index depth st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨-, -, -, dst, k, st1, -, -, -, -, -, -, hD, -, -, hLt, -, hI, rfl⟩ :=
    Architecture.asidControlMakePool_ok_decompose hStep
  have hPoolHigh : securityFlowsTo (ctx.asidPoolLabelOf k) observer.clearance = false := by
    rw [hConfined ctl ctlCap code hCtl hCtlT k hLt]
    exact hCtlHigh
  have hInv1 := cspaceInsertSlot_preserves_objects_invExt st st1 dst _ hObjInv hI
  obtain ⟨_cn, -, -, -, hS⟩ := cspaceInsertSlot_ok_decompose st st1 dst _ hI
  have hA : projectAsidPools ctx observer (Architecture.withAsidPoolMade
      (setCapFreeIndex (st1.cdtAddChild parent dst .retype) parent asidPoolBytes) k) =
      projectAsidPools ctx observer
        (setCapFreeIndex (st1.cdtAddChild parent dst .retype) parent asidPoolBytes) :=
    projectAsidPools_makePool_hidden ctx observer hPoolHigh rfl
  have hRest : projectState ctx observer (Architecture.withAsidPoolMade
      (setCapFreeIndex (st1.cdtAddChild parent dst .retype) parent asidPoolBytes) k) =
      projectState ctx observer
        (setCapFreeIndex (st1.cdtAddChild parent dst .retype) parent asidPoolBytes) := by
    unfold projectState
    rw [hA]
    rfl
  rw [hRest, setCapFreeIndex_preserves_projection ctx observer _ parent asidPoolBytes hParentHigh
      ((SystemState.cdtAddChild_reach st1 parent dst .retype).invExt hInv1),
    projectState_cdtAddChild ctx observer _ _ _ _ hInv1]
  exact storeObject_preserves_projection ctx observer st st1 _ _ (hDstHigh dst hD) hObjInv hS

/-- **WS-SX SX53.2 part 3 (D89): the gate hides the root with the pool.**  An
assign the label gate let past seL4's checks names a root whose label is the
pool's (`asidPoolAssignLabelGate_admits`), so an observer the pool's label
does not flow to sees neither. -/
theorem asidPoolAssign_rootHidden_of_poolHidden {xc : Nat} {tid : SeLe4n.ThreadId}
    {slot : Nat} {k : Kernel Unit} {st : SystemState} {r : Unit × SystemState}
    {rootCPtr : SeLe4n.CPtr} {cap : Capability} {rootId : SeLe4n.ObjId}
    {p : VSpaceRoot × SeLe4n.ASID}
    (hPoolHigh : securityFlowsTo (ctx.asidPoolLabelOf slot) observer.clearance = false)
    (h : asidPoolAssignLabelGate ctx xc tid slot k st = .ok r)
    (hX : callerExtraCapAddr? st tid xc 0 = some rootCPtr)
    (hR : resolveCallerCapObject tid rootCPtr (some .write) st = .ok (cap, rootId))
    (hC : Architecture.asidPoolAssignChecks slot rootId st = .ok p) :
    objectObservable ctx observer rootId = false := by
  unfold objectObservable
  rw [asidPoolAssignLabelAdmits_eq (asidPoolAssignLabelGate_admits h hX hR hC)]
  exact hPoolHigh

end CapabilityArmProjection

end SeLe4n.Kernel
