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

/-- A table a hidden root holds is hidden, when tables follow their roots'
labels. -/
theorem tableLabelsFollowRoots.hidden {st : SystemState} (hL : tableLabelsFollowRoots ctx st)
    {rootId : SeLe4n.ObjId} {root : VSpaceRoot} (hR : st.objects[rootId]? = some (.vspaceRoot root))
    (hHigh : objectObservable ctx observer rootId = false) {s : PageTableSlot}
    (hs : s ∈ root.tables) : objectObservable ctx observer s.table = false := by
  unfold objectObservable at hHigh ⊢
  rw [hL rootId root s hR hs]; exact hHigh

/-- **A step whose roots hold only tables they held before keeps every table
labelled as its root**: each root after it was the same id's root before it. -/
theorem tableLabelsFollowRoots.of_vspaceRootsShrink {st st' : SystemState}
    (hL : tableLabelsFollowRoots ctx st) (hS : vspaceRootsShrink st st') :
    tableLabelsFollowRoots ctx st' := fun rootId root' s hR hs => by
  obtain ⟨root, h0, -, -, -, hT, -⟩ := hS rootId root' hR
  exact hL rootId root s h0 (hT s hs)

/-- **The table install keeps every table labelled as its root** when the table
and the root share a label, which `pasRefined` (WS-SX SX53.7) gives from the
PageTable and VSpace capabilities the install reads: it stores the table's
record, adds the one slot naming the table to the root, and writes the parent
entry, a root's top level or a table, adding no slot. -/
theorem pageTableMap_preserves_tableLabelsFollowRoots {st st' : SystemState}
    {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    (hL : tableLabelsFollowRoots ctx st)
    (hSame : ctx.objectLabelOf tableId = ctx.objectLabelOf rootId)
    (hObjInv : st.objects.invExt)
    (hStep : Architecture.pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    tableLabelsFollowRoots ctx st' := by
  obtain ⟨table, root, level, st1, st2, hT, hR, -, -, -, -, hS1, hS2, hW⟩ :=
    Architecture.pageTableMap_ok tableId rootId vaddr st st' hStep
  have hRo := (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).1 hR
  have hTo := (SystemState.getPageTable?_eq_some_iff st tableId table).1 hT
  have hInv1 := storeObject_preserves_objects_invExt' st _ _ _ hObjInv hS1
  have hInvR : (Architecture.recordPhysicalWrites st1 (Architecture.slotStore? st1
      (root.withTableSlot level (PageTableSlot.indexOf level vaddr) tableId) level
      (PageTableSlot.indexOf level vaddr)).toList).objects.invExt := by
    rw [Architecture.recordPhysicalWrites_objects]; exact hInv1
  have hInv2 := storeObject_preserves_objects_invExt _ _ _ _ hInvR hS2
  have hL2 : tableLabelsFollowRoots ctx st2 := by
    intro x r s hx hs
    by_cases hK : x = rootId
    · subst hK
      rw [storeObject_objects_eq _ _ _ _ hInvR hS2] at hx
      cases hx
      simp only [VSpaceRoot.withTableSlot, List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · exact hL _ root s hRo hs
      · exact hSame
    · rw [storeObject_objects_ne _ _ _ _ _ hK hInvR hS2,
        Architecture.recordPhysicalWrites_objects] at hx
      by_cases hX : x = tableId
      · subst hX
        rw [storeObject_objects_eq st st1 _ _ hObjInv hS1] at hx
        cases hx
      · rw [storeObject_objects_ne st st1 _ _ _ hX hObjInv hS1] at hx
        exact hL _ _ s hx hs
  exact hL2.of_vspaceRootsShrink (writeSlotEntry_vspaceRootsShrink hInv2 hW)

/-- WS-SX SX53.3 part 3.3: **the parent-entry write is invisible** when the root
and every table it holds are hidden: it stores the root's top level or one of
those tables. -/
theorem writeSlotEntry_preserves_projection {st st' : SystemState} {rootId : SeLe4n.ObjId}
    {level index : Nat} {d e : UInt64} (hObjInv : st.objects.invExt)
    (hRootHigh : objectObservable ctx observer rootId = false)
    (hTabs : ∀ root, st.objects[rootId]? = some (.vspaceRoot root) → ∀ s ∈ root.tables,
      objectObservable ctx observer s.table = false)
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  rcases Architecture.writeSlotEntry_cases h with hE | ⟨r, -, -, hs⟩ | ⟨t, -, hP, -, hs⟩
  · rw [hE]
  · exact storeObject_preserves_projection ctx observer _ _ _ _ hRootHigh hObjInv hs
  · obtain ⟨root, s, hR, hm, he⟩ := Architecture.parentSlotTable_mem hP
    rw [← he] at hs
    exact storeObject_preserves_projection ctx observer _ _ _ _ (hTabs root hR s hm) hObjInv hs

/-- **`.pageTableMap` is invisible** when the table and the address space it is
installed in are hidden: the install stores the table's record, then the root
with its new slot, beside a physical-write record no view shows. -/
theorem pageTableMap_preserves_projection {st st' : SystemState}
    {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    (hTableHigh : objectObservable ctx observer tableId = false)
    (hRootHigh : objectObservable ctx observer rootId = false)
    (hLabels : tableLabelsFollowRoots ctx st)
    (hObjInv : st.objects.invExt)
    (hStep : Architecture.pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨table, root, level, st1, st2, hT, hR, -, -, -, -, hS1, hS2, hW⟩ :=
    Architecture.pageTableMap_ok tableId rootId vaddr st st' hStep
  have hTo := (SystemState.getPageTable?_eq_some_iff st tableId table).1 hT
  have hRo := (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).1 hR
  have h1 := storeObject_preserves_projection ctx observer st st1 _ _ hTableHigh hObjInv hS1
  have hInv1 := storeObject_preserves_objects_invExt' st _ _ _ hObjInv hS1
  have h2 := storeObject_preserves_projection ctx observer (Architecture.recordPhysicalWrites st1 _)
    st2 rootId _ hRootHigh hInv1 hS2
  have hInvR : (Architecture.recordPhysicalWrites st1 (Architecture.slotStore? st1
      (root.withTableSlot level (PageTableSlot.indexOf level vaddr) tableId) level
      (PageTableSlot.indexOf level vaddr)).toList).objects.invExt := by
    rw [Architecture.recordPhysicalWrites_objects]; exact hInv1
  have hInv2 := storeObject_preserves_objects_invExt _ _ _ _ hInvR hS2
  have hR2 := storeObject_objects_eq _ _ _ _ hInvR hS2
  refine (writeSlotEntry_preserves_projection hInv2 hRootHigh (fun r hr s hs => ?_) hW).trans
    (h2.trans h1)
  rw [hR2] at hr; cases hr
  simp only [VSpaceRoot.withTableSlot, List.mem_append, List.mem_singleton] at hs
  rcases hs with hs | rfl
  · exact hLabels.hidden hRo hRootHigh hs
  · exact hTableHigh

/-- The detach's writes (the write ledger, the scalar TLB view and every
core's) are no view's. -/
theorem performDetachWrites_preserves_projection (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    projectState ctx observer (Architecture.performDetachWrites st root inst table) =
      projectState ctx observer st := by
  unfold Architecture.performDetachWrites
  split
  · rw [Architecture.tlbInvalidateAsidBroadcast_eq_with]
    rfl
  · rfl

/-- **`.pageTableUnmap` is invisible** when the table is hidden and so is the
address space its record says it is installed in: the unmap clears the
table's record, then writes that root without the table's subtree, beside the
detach's ledger and TLB writes, which no view shows. -/
theorem pageTableUnmap_preserves_projection {st st' : SystemState} {tableId : SeLe4n.ObjId}
    (hTableHigh : objectObservable ctx observer tableId = false)
    (hRootHigh : ∀ table inst, st.getPageTable? tableId = some table →
      table.installedIn = some inst → objectObservable ctx observer inst.root = false)
    (hLabels : tableLabelsFollowRoots ctx st)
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
        rw [storeObject_preserves_projection ctx observer _ st' _ _ hTableHigh
          (by rw [Architecture.recordPhysicalWrites_objects]; exact hObjInv) hStep]
        rfl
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
              rw [Architecture.performDetachWrites_objects]
              exact hInv1
            dsimp only at hStep
            split at hStep
            · cases hStep
            next st2 hS2 =>
            have hRH := hRootHigh table inst hT hI
            have hRo := (SystemState.getVSpaceRoot?_eq_some_iff st inst.root root).1 hR
            have hInv2 := storeObject_preserves_objects_invExt _ _ _ _ hInvD hS2
            rw [writeSlotEntry_preserves_projection hInv2 hRH (fun r hr s hs => ?_) hStep,
              storeObject_preserves_projection ctx observer _ st2 inst.root _ hRH hInvD hS2,
              performDetachWrites_preserves_projection, h1]
            rw [storeObject_objects_eq _ _ _ _ hInvD hS2] at hr; cases hr
            exact hLabels.hidden hRo hRH (Architecture.withoutSubtree_tables_sub hs)
        · rw [storeObject_preserves_projection ctx observer _ st' _ _ hTableHigh
            (by rw [Architecture.recordPhysicalWrites_objects]; exact hObjInv) hStep]
          rfl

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

/-- **WS-SX SX53.2 part 3, part 8, part 9: `.asidPoolAssign` is invisible**
when the address space it assigns and the pool object its capability names are
hidden: the assign stores the root with its new ASID, and the binding writes an
entry of that pool's object, which seL4's checks found the table names at the
pool's base, so the projection shows it only to an observer that sees the
object (`asidPoolObservable`).  The label gate makes the two hidden together
(`asidPoolAssign_rootHidden_of_poolHidden`). -/
theorem asidPoolAssign_preserves_projection {st st' : SystemState} {pool : SeLe4n.ObjId}
    {rootId : SeLe4n.ObjId}
    (hRootHigh : objectObservable ctx observer rootId = false)
    (hPoolHigh : objectObservable ctx observer pool = false)
    (hObjInv : st.objects.invExt)
    (hStep : Architecture.asidPoolAssign pool rootId st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨root, a, hC, hS⟩ := Architecture.asidPoolAssign_ok hStep
  obtain ⟨-, -, -, hFree, hN⟩ := Architecture.asidPoolAssignChecks_ok hC
  obtain ⟨-, -, hSlot⟩ := Architecture.asidPoolFreeAsid?_spec hFree
  have hSlotHigh : asidPoolObservable ctx observer st a.poolSlot = false := by
    unfold asidPoolObservable
    rw [hSlot, (Architecture.asidPoolNamedAt_iff _ _ _).1 hN]
    exact hPoolHigh
  refine (storeObject_preserves_projection ctx observer (Architecture.withAsidBound st a rootId) st'
    rootId _ hRootHigh (SystemState.withAsidEntry_objects_invExt _ _ hObjInv) hS).trans ?_
  exact projectState_withAsidEntry_hidden ctx observer hSlotHigh

/-- **WS-SX SX53.2 part 3 (D89), part 9: the gate hides the root with the
pool.**  An assign the label gate let past seL4's checks names a root whose
label is the label of the pool object the capability names
(`asidPoolAssignLabelGate_admits`), so an observer that object's label does
not flow to sees neither. -/
theorem asidPoolAssign_rootHidden_of_poolHidden {xc : Nat} {tid : SeLe4n.ThreadId}
    {pool : SeLe4n.ObjId} {k : Kernel Unit} {st : SystemState} {r : Unit × SystemState}
    {rootCPtr : SeLe4n.CPtr} {cap : Capability} {rootId : SeLe4n.ObjId}
    {p : VSpaceRoot × SeLe4n.ASID}
    (hPoolHigh : objectObservable ctx observer pool = false)
    (h : asidPoolAssignLabelGate ctx xc tid pool k st = .ok r)
    (hX : callerExtraCapAddr? st tid xc 0 = some rootCPtr)
    (hR : resolveCallerCapObject tid rootCPtr (some .write) st = .ok (cap, rootId))
    (hC : Architecture.asidPoolAssignChecks pool rootId st = .ok p) :
    objectObservable ctx observer rootId = false := by
  have hA := asidPoolAssignLabelGate_admits h hX hR hC
  unfold asidPoolAssignLabelAdmits at hA
  unfold objectObservable at hPoolHigh ⊢
  rw [(twoWayLabelGate_iff_eq _ _).1 hA]
  exact hPoolHigh

end CapabilityArmProjection

end SeLe4n.Kernel
