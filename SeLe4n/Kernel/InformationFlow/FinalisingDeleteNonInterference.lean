-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.OperationLiftNonInterference
import SeLe4n.Kernel.IPC.Invariant.DeleteReachability
import SeLe4n.Kernel.InformationFlow.CapabilityArmNonInterference

/-!
# The finalising delete, stated over its operation

The projection of one finalising delete (`cspaceDeleteSlotFinalising`, seL4's
`cteDelete` of a slot whose capability is a leaf), the step that `.cspaceDelete`,
`.cspaceRevoke` and `.tcbSetSpace` all run (WS-SX SX52, D78/D80):

* **The teardown** (`finaliseDestroyedCapabilities`): the table detach stores
  each orphaned table's root and clears the entry that named the table, in the
  root's top level or in a table the root holds, and the page teardown stores
  each recorded page's root (`unmapPageState`); each root is hidden, each table
  a root holds carries its label (`tableLabelsFollowRoots`, the page-table
  clause of `pasRefined`, a premise discharged by WS-SX SX53.7), and the
  shootdown, the ledger and the instruction-cache writes are no view's.  The roots are named at the state
  before the delete and carried across it: every root after a step was a root
  before it, under the same ASID (`vspaceRootsShrink`).
* **The retire** (`retireFinalisedObject`): `retireFinalisedObject_preserves_projection`
  at the state after the teardown, its premises read at the state before the
  delete and carried across the delete and the teardown, which write only
  CNodes, the space slots of threads, roots and page tables (`spaceRootWrite`).
* **The delete itself** stores the hidden CNode and splices the derivation tree.

The capability-only arms run no flow gate on their target, so the theorem takes
the objects the delete writes hidden (D81).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

section FinalisingDeleteProjection

variable {ctx : LabelingContext} {observer : IfObserver}

-- ============================================================================
-- §1  The teardown
-- ============================================================================

/-- **A root an ASID resolves to after a shrinking step is the one it resolved
to before it**: the roots keep their ASIDs, and a well-formed table names each
root under its own. -/
theorem resolveAsidRoot_back_of_shrink {st s : SystemState} (hW : teardownWellFormed st)
    (hS : vspaceRootsShrink st s) {asid : SeLe4n.ASID} {rid : SeLe4n.ObjId} {r' : VSpaceRoot}
    (h : Architecture.resolveAsidRoot s asid = some (rid, r')) :
    ∃ r, Architecture.resolveAsidRoot st asid = some (rid, r) := by
  obtain ⟨hL', hObj', hAsid'⟩ := Architecture.resolveAsidRoot_some_implies_obj s asid rid r' h
  obtain ⟨r, hObj, hAsid, -, -, -, hBk⟩ := hS rid r' hObj'
  have hR0 := resolveAsidRoot_of_root hW hObj (hBk (by rw [hAsid']; exact hL'))
  rw [← hAsid, hAsid'] at hR0
  exact ⟨r, hR0⟩

/-- **The page teardown is invisible** when the root each listed page's ASID
resolves to is hidden and every table a root holds carries the root's label:
each unmap stores its hidden root and invalidates the page's leaf entry in a
table that root holds (`unmapPageState_preserves_projection`), the roots each
later page's ASID resolves to were those roots before the earlier unmaps, and
the labels follow the shrunken roots (`tableLabelsFollowRoots.of_vspaceRootsShrink`). -/
theorem unmapLivePagesState_preserves_projection (ec : CoreId) :
    ∀ (ps : List MappedPage) (st : SystemState), teardownWellFormed st →
      tableLabelsFollowRoots ctx st →
      (∀ p ∈ ps, ∀ rid r, Architecture.resolveAsidRoot st p.asid = some (rid, r) →
        objectObservable ctx observer rid = false) →
      projectState ctx observer (unmapLivePagesState ec ps st) = projectState ctx observer st
  | [], _, _, _, _ => rfl
  | p :: rest, st, hW, hLb, hP => by
    unfold unmapLivePagesState
    split
    · next hL =>
      obtain ⟨rid, root, root', hR, hU⟩ := mappedPageLive_unmapPage hL
      obtain ⟨hW1, hS1, -⟩ := unmapPageState_wellFormed (ec := ec) hW hR hU
      refine (unmapLivePagesState_preserves_projection ec rest _ hW1
          (hLb.of_vspaceRootsShrink hS1) ?_).trans
        (unmapPageState_preserves_projection ec p.asid p.vaddr st hW.1
          (hP p List.mem_cons_self) hLb)
      intro q hq rid' r' hR'
      obtain ⟨r, hR0⟩ := resolveAsidRoot_back_of_shrink hW hS1 hR'
      exact hP q (List.mem_cons_of_mem _ hq) rid' r hR0
    · exact unmapLivePagesState_preserves_projection ec rest st hW hLb
        (fun q hq => hP q (List.mem_cons_of_mem _ hq))

/-- **The table detach is invisible** when each orphan's root is hidden and
every table a root holds carries the root's label (`tableLabelsFollowRoots`, the
page-table clause of `pasRefined`, WS-SX SX53.7): per orphan, one store to its
root over the physical-write ledger no view shows, then the write of the entry
that named the orphan, in that root's top level or in a table the root holds,
which the clause hides with the root (`writeSlotEntry_preserves_projection`). -/
theorem detachPageTablesState_preserves_projection :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState), teardownWellFormed st →
      tableLabelsFollowRoots ctx st →
      (∀ o ∈ os, objectObservable ctx observer o.2.root = false) →
      projectState ctx observer (detachPageTablesState os st) = projectState ctx observer st
  | [], _, _, _, _ => rfl
  | o :: rest, st, hW, hL, hO => by
    have hOne := detachPageTablesState_wellFormed [o] st hW
    unfold detachPageTablesState
    split
    · exact detachPageTablesState_preserves_projection rest st hW hL
        (fun q hq => hO q (List.mem_cons_of_mem _ hq))
    · next root hG =>
      have hObj := (SystemState.getVSpaceRoot?_eq_some_iff st _ root).mp hG
      have hInvR : (Architecture.recordPhysicalWrites st
          (Architecture.detachWrites st root o.2 o.1)).objects.invExt := by
        rw [Architecture.recordPhysicalWrites_objects]; exact hW.1
      have hStore := storeObject_eq_storeObjectState o.2.root
        (.vspaceRoot (detachedRoot st o.2.root root o.2 o.1))
        (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root o.2 o.1))
      have hS := storeObject_preserves_projection ctx observer _ _ o.2.root
        (.vspaceRoot (detachedRoot st o.2.root root o.2 o.1)) (hO o List.mem_cons_self) hInvR hStore
      have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInvR hStore
      have hObjS := storeObject_objects_eq _ _ _ _ hInvR hStore
      have hE := writeSlotEntry_preserves_projection hInv1 (hO o List.mem_cons_self)
        (fun r hr s hs => by
          rw [hObjS] at hr
          cases hr
          simp only [detachedRoot_tables, VSpaceRoot.withoutTablesBeneath, List.mem_filter] at hs
          exact hL.hidden hObj (hO o List.mem_cons_self) hs.1)
        (Architecture.writeSlotEntry_eq_state o.2.root o.2.level o.2.index 0 0 _)
      have hStep : detachPageTablesState [o] st =
          Architecture.writeSlotEntryState o.2.root o.2.level o.2.index 0 0
            (storeObjectState o.2.root (.vspaceRoot (detachedRoot st o.2.root root o.2 o.1))
              (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root o.2 o.1))) := by
        unfold detachPageTablesState; rw [hG]; rfl
      obtain ⟨hW1, hS1, -⟩ := hOne
      rw [hStep] at hW1 hS1
      exact (detachPageTablesState_preserves_projection rest _ hW1 (hL.of_vspaceRootsShrink hS1)
        (fun q hq => hO q (List.mem_cons_of_mem _ hq))).trans (hE.trans (hS.trans rfl))

-- ============================================================================
-- §2  What the delete and the teardown write
-- ============================================================================

/-- **A write of CNodes, the space slots of threads, roots and page tables**: the
object index kept, and each key keeps its object, or holds a CNode, a thread, a
root or a page table before and after, a thread differing only in its space
slots and their links.  What the slot delete and the page teardown write
(`spaceRootWrite.cspaceDeleteSlot`, `spaceRootWrite.finaliseDestroyedCapabilities`). -/
def spaceRootWrite (st st' : SystemState) : Prop :=
  st'.objectIndexSet = st.objectIndexSet ∧
  ∀ oid : SeLe4n.ObjId, st'.objects[oid]? = st.objects[oid]? ∨
    (∃ cn cn' : CNode, st.objects[oid]? = some (.cnode cn) ∧
      st'.objects[oid]? = some (.cnode cn')) ∨
    (∃ t t' : TCB, st.objects[oid]? = some (.tcb t) ∧ st'.objects[oid]? = some (.tcb t') ∧
      t' = { t with spaceCells := t'.spaceCells, spaceLinks := t'.spaceLinks }) ∨
    (∃ r r' : VSpaceRoot, st.objects[oid]? = some (.vspaceRoot r) ∧
      st'.objects[oid]? = some (.vspaceRoot r')) ∨
    (∃ t t' : PageTableObject, st.objects[oid]? = some (.pageTable t) ∧
      st'.objects[oid]? = some (.pageTable t'))

/-- **A space-root write keeps every ASID pool object**: it writes CNodes,
threads, VSpace roots and page tables alone. -/
theorem spaceRootWrite.asidPoolAt? {st st' : SystemState} (h : spaceRootWrite st st')
    (oid : SeLe4n.ObjId) : st'.asidPoolAt? oid = st.asidPoolAt? oid := by
  unfold SystemState.asidPoolAt?
  rcases h.2 oid with e | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2, -⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
  · rw [e]
  all_goals rw [h1, h2]

/-- A thread whose links alone differ from another's differs in its space
slots alone. -/
theorem TCB.eq_withSpaces_of_withoutLinks {t t' : TCB} (h : t'.withoutLinks = t.withoutLinks) :
    t' = { t with spaceCells := t'.spaceCells, spaceLinks := t'.spaceLinks } := by
  have hC : t'.spaceCells = t.spaceCells := by
    rw [← TCB.withoutLinks_spaceCells t', h, TCB.withoutLinks_spaceCells]
  calc t' = { t'.withoutLinks with spaceLinks := t'.spaceLinks } := rfl
    _ = { t.withoutLinks with spaceLinks := t'.spaceLinks } := by rw [h]
    _ = { t with spaceCells := t'.spaceCells, spaceLinks := t'.spaceLinks } := by rw [hC]; rfl

/-- **A page table after a slot delete is the one before it**: the delete
stores a CNode or a thread over itself and splices derivation links. -/
theorem cspaceDeleteSlot_pageTable_back {addr : CSpaceAddr} {st st' : SystemState}
    (hInv : st.objects.invExt) (h : SeLe4n.Kernel.cspaceDeleteSlot addr st = .ok ((), st'))
    {k : SeLe4n.ObjId} {t : PageTableObject} (hk : st'.objects[k]? = some (.pageTable t)) :
    st.objects[k]? = some (.pageTable t) := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  obtain ⟨o, hO, hH, hS⟩ := cspaceDeleteSlotCore_ok hC
  have hIC := storeObject_preserves_objects_invExt _ _ _ _ hInv hS
  have hkC : stC.objects[k]? = some (.pageTable t) := by
    rcases (spliceDeletedCdtNode_agree hIC addr).1 k with e | ⟨_, _, -, q, -⟩ | ⟨_, _, -, q, -⟩
    · rw [← e]; exact hk
    · rw [q] at hk; cases hk
    · rw [q] at hk; cases hk
  by_cases hK : k = addr.cnode
  · subst hK
    rw [storeObject_objects_eq st _ _ _ hInv hS] at hkC
    cases o <;> simp [KernelObject.holdsSlots, KernelObject.removeSlotCap] at hH hkC
  · rw [storeObject_objects_ne st _ _ k _ hK hInv hS] at hkC
    exact hkC

namespace spaceRootWrite

theorem trans {a b c : SystemState} (h₁ : spaceRootWrite a b) (h₂ : spaceRootWrite b c) :
    spaceRootWrite a c := by
  refine ⟨h₂.1.trans h₁.1, fun oid => ?_⟩
  rcases h₂.2 oid with e₂ | ⟨cn, cn', p₂, q₂⟩ | ⟨t, t', p₂, q₂, w₂⟩ | ⟨r, r', p₂, q₂⟩ |
      ⟨g, g', p₂, q₂⟩ <;>
    rcases h₁.2 oid with e₁ | ⟨dn, dn', p₁, q₁⟩ | ⟨u, u', p₁, q₁, w₁⟩ | ⟨s, s', p₁, q₁⟩ |
      ⟨f, f', p₁, q₁⟩
  -- the second step keeps the object
  · exact .inl (e₂.trans e₁)
  · exact .inr (.inl ⟨_, _, p₁, by rw [e₂]; exact q₁⟩)
  · exact .inr (.inr (.inl ⟨_, _, p₁, by rw [e₂]; exact q₁, w₁⟩))
  · exact .inr (.inr (.inr (.inl ⟨_, _, p₁, by rw [e₂]; exact q₁⟩)))
  · exact .inr (.inr (.inr (.inr ⟨_, _, p₁, by rw [e₂]; exact q₁⟩)))
  -- a CNode
  · exact .inr (.inl ⟨_, _, by rw [← e₁]; exact p₂, q₂⟩)
  · exact .inr (.inl ⟨_, _, p₁, q₂⟩)
  all_goals first
    | (rw [q₁] at p₂; cases p₂; done)
    | skip
  -- a thread
  · exact .inr (.inr (.inl ⟨_, _, by rw [← e₁]; exact p₂, q₂, w₂⟩))
  · rw [q₁] at p₂; cases p₂
    exact .inr (.inr (.inl ⟨_, _, p₁, q₂, w₂.trans (by rw [w₁])⟩))
  -- a root
  · exact .inr (.inr (.inr (.inl ⟨_, _, by rw [← e₁]; exact p₂, q₂⟩)))
  · exact .inr (.inr (.inr (.inl ⟨_, _, p₁, q₂⟩)))
  -- a table
  · exact .inr (.inr (.inr (.inr ⟨_, _, by rw [← e₁]; exact p₂, q₂⟩)))
  · exact .inr (.inr (.inr (.inr ⟨_, _, p₁, q₂⟩)))

/-- A thread after the write is the thread before it, but for its space slots. -/
theorem tcb_back {st st' : SystemState} (h : spaceRootWrite st st') {k : SeLe4n.ObjId}
    {t' : TCB} (hk : st'.objects[k]? = some (.tcb t')) :
    ∃ t, st.objects[k]? = some (.tcb t) ∧
      t' = { t with spaceCells := t'.spaceCells, spaceLinks := t'.spaceLinks } := by
  rcases h.2 k with e | ⟨cn, cn', -, q⟩ | ⟨t, t'', p, q, w⟩ | ⟨r, r', -, q⟩ | ⟨g, g', -, q⟩
  · exact ⟨t', by rw [← e]; exact hk, rfl⟩
  · rw [q] at hk; cases hk
  · rw [q] at hk; cases hk; exact ⟨t, p, w⟩
  · rw [q] at hk; cases hk
  · rw [q] at hk; cases hk

/-- Any object after the write that is not a CNode, a thread, a root or a page
table is the one before it. -/
theorem back {st st' : SystemState} (h : spaceRootWrite st st') {k : SeLe4n.ObjId}
    {o : KernelObject} (hk : st'.objects[k]? = some o)
    (hN : ∀ cn, o ≠ .cnode cn) (hT : ∀ t, o ≠ .tcb t) (hR : ∀ r, o ≠ .vspaceRoot r)
    (hP : ∀ t, o ≠ .pageTable t := by exact fun _ e => by cases e) :
    st.objects[k]? = some o := by
  rcases h.2 k with e | ⟨cn, cn', -, q⟩ | ⟨t, t', -, q, -⟩ | ⟨r, r', -, q⟩ | ⟨g, g', -, q⟩
  · rw [← e]; exact hk
  · rw [q] at hk; cases hk; exact absurd rfl (hN _)
  · rw [q] at hk; cases hk; exact absurd rfl (hT _)
  · rw [q] at hk; cases hk; exact absurd rfl (hR _)
  · rw [q] at hk; cases hk; exact absurd rfl (hP _)

/-- A key present after the write was present before it. -/
theorem present {st st' : SystemState} (h : spaceRootWrite st st') {k : SeLe4n.ObjId}
    (hk : st'.objects[k]? ≠ none) : st.objects[k]? ≠ none := by
  rcases h.2 k with e | ⟨cn, cn', p, -⟩ | ⟨t, t', p, -, -⟩ | ⟨r, r', p, -⟩ | ⟨g, g', p, -⟩
  · rwa [← e]
  all_goals (rw [p]; exact fun h => by cases h)

/-- A link write is one. -/
theorem of_agree {st st' : SystemState} (hA : SystemState.objectsAgreeOffDerivationLinks st' st)
    (hS : st'.objectIndexSet = st.objectIndexSet) : spaceRootWrite st st' := by
  refine ⟨hS, fun oid => ?_⟩
  rcases hA oid with e | ⟨cn, cn', p, q, -⟩ | ⟨t, t', p, q, w⟩
  · exact .inl e
  · exact .inr (.inl ⟨cn, cn', p, q⟩)
  · exact .inr (.inr (.inl ⟨t, t', p, q, TCB.eq_withSpaces_of_withoutLinks w⟩))

/-- A write of roots and page-table entries alone that keeps the ghosts is one. -/
theorem of_vspaceObjectOnlyWrite {st st' : SystemState} (hW : vspaceObjectOnlyWrite st st')
    (hS : st'.objectIndexSet = st.objectIndexSet) : spaceRootWrite st st' := by
  refine ⟨hS, fun oid => ?_⟩
  rcases hW oid with e | ⟨⟨r, p⟩, ⟨r', q⟩⟩ | ⟨t, t', p, q, -⟩
  · exact .inl e
  · exact .inr (.inr (.inr (.inl ⟨r, r', p, q⟩)))
  · exact .inr (.inr (.inr (.inr ⟨t, t', p, q⟩)))

/-- **The slot delete is one**: the slot emptied in its CNode or thread, then
the derivation links spliced. -/
theorem cspaceDeleteSlot {addr : CSpaceAddr} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.cspaceDeleteSlot addr st = .ok ((), st')) : spaceRootWrite st st' := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  obtain ⟨o, hO, hH, hS⟩ := cspaceDeleteSlotCore_ok hC
  have hIC := storeObject_preserves_objects_invExt _ _ _ _ hInv hS
  have hCore : spaceRootWrite st stC := by
    refine ⟨by rw [storeObject_objectIndexSet hS, hO]; rfl, fun oid => ?_⟩
    by_cases hK : oid = addr.cnode
    · subst hK
      rw [storeObject_objects_eq st _ _ _ hInv hS, hO]
      cases o with
      | cnode cn => exact .inr (.inl ⟨cn, _, rfl, rfl⟩)
      | tcb t => exact .inr (.inr (.inl ⟨t, _, rfl, rfl, rfl⟩))
      | _ => simp [KernelObject.holdsSlots] at hH
    · exact .inl (storeObject_objects_ne st _ _ oid _ hK hInv hS)
  have hSp := spliceDeletedCdtNode_agree hIC addr
  have hIdx : (spliceDeletedCdtNode stC addr).objectIndexSet = stC.objectIndexSet := by
    rw [spliceDeletedCdtNode_fields]
  exact hCore.trans (of_agree hSp.1 hIdx)

/-- **The teardown is one**: it writes roots as roots, tables as tables, and
keeps the ghosts. -/
theorem finaliseDestroyedCapabilities {ec : CoreId} {named : List SeLe4n.ObjId}
    {pages : List MappedPage} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    spaceRootWrite st st' := by
  obtain ⟨-, hW, -⟩ := finaliseDestroyedCapabilities_ok_frame ec named pages st st' hInv h
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  refine of_vspaceObjectOnlyWrite hW ?_
  unfold finaliseDestroyedCapabilitiesState
  exact ((unmapLivePagesState_ghostsKept ec _ _).trans
    (detachPageTablesState_ghostsKept _ st)).indexSet

end spaceRootWrite

-- ============================================================================
-- §3  The tables and pages the teardown reaches
-- ============================================================================

/-- Every page beneath an install is a page of the install's root's ASID. -/
theorem asid_of_mem_pageTableMappingsBeneath {root : VSpaceRoot} {inst : PageTableInstall}
    {p : MappedPage} (h : p ∈ Architecture.pageTableMappingsBeneath root inst) :
    p.asid = root.asid := by
  unfold Architecture.pageTableMappingsBeneath at h
  split at h
  · exact Architecture.asid_of_mem_mappingsBeneathFrom _ _ h
  exact SeLe4n.Kernel.RobinHood.RHTable.fold_preserves root.mappings []
    (fun acc vaddr e => if PageTableSlot.indexOf inst.level vaddr == inst.index then
      { asid := root.asid, vaddr := vaddr, paddr := e.1 } :: acc else acc)
    (fun acc => ∀ q ∈ acc, q.asid = root.asid) (fun _ h => by cases h)
    (fun acc k v hA => by
      dsimp only
      split
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · rfl
        · exact hA q hq
      · exact hA) p h

/-- **The teardown after a slot delete is invisible** when the roots it writes
are hidden: each table the deleted capability named, installed, has its
install's root hidden, and so does the root each recorded page's ASID resolves
to, all read at the state before the delete; and every table a root holds
carries the root's label (`tableLabelsFollowRoots`, the page-table clause of
`pasRefined`, whose preservation is WS-SX SX53.7's obligation), so the table
whose entry named a detached table is hidden with its root. -/
theorem cspaceDeleteSlotTeardown_preserves_projection {ec : CoreId} {addr : CSpaceAddr}
    {named : List SeLe4n.ObjId} {pages : List MappedPage} {st st1 st2 : SystemState}
    (hW : teardownWellFormed st)
    (hTables : ∀ id ∈ named, ∀ pt inst, st.getPageTable? id = some pt →
      pt.installedIn = some inst → objectObservable ctx observer inst.root = false)
    (hPages : ∀ p ∈ pages, ∀ rid r, Architecture.resolveAsidRoot st p.asid = some (rid, r) →
      objectObservable ctx observer rid = false)
    (hLabels : tableLabelsFollowRoots ctx st)
    (hD : cspaceDeleteSlot addr st = .ok ((), st1))
    (hF : finaliseDestroyedCapabilities ec named pages st1 = .ok ((), st2)) :
    projectState ctx observer st2 = projectState ctx observer st1 := by
  have hW1 := cspaceDeleteSlot_preserves_teardownWellFormed hW hD
  have hS1 := cspaceDeleteSlot_shrinks hW hD
  rw [finaliseDestroyedCapabilities_eq_ok_state] at hF
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hF
  subst hF
  unfold finaliseDestroyedCapabilitiesState
  dsimp only
  -- Each orphan's root is hidden: an orphan is a named table whose record, the
  -- delete's, is the pre-state's.
  have hOrph : ∀ o ∈ pageTablesOrphaned named st1, objectObservable ctx observer o.2.root = false := by
    intro o ho
    obtain ⟨hn, pt, hpt, hi⟩ := mem_pageTablesOrphaned ho
    refine hTables o.1 hn pt o.2 ?_ hi
    rw [SystemState.getPageTable?_eq_some_iff] at hpt ⊢
    exact cspaceDeleteSlot_pageTable_back hW.1 hD hpt
  obtain ⟨hWd, hSd, -⟩ := detachPageTablesState_wellFormed (pageTablesOrphaned named st1) st1 hW1
  refine (unmapLivePagesState_preserves_projection ec _ _ hWd
      ((hLabels.of_vspaceRootsShrink hS1).of_vspaceRootsShrink hSd) ?_).trans
    (detachPageTablesState_preserves_projection _ st1 hW1 (hLabels.of_vspaceRootsShrink hS1) hOrph)
  intro p hp rid r hR
  obtain ⟨r0, hR0⟩ := resolveAsidRoot_back_of_shrink hW (hS1.trans hSd) hR
  rcases List.mem_append.mp hp with hp | hp
  · exact hPages p hp rid r0 hR0
  · unfold orphanedTableMappings at hp
    obtain ⟨o, ho, hpo⟩ := List.mem_flatMap.mp hp
    split at hpo
    · next root hRoot =>
      split at hpo
      case isFalse => cases hpo
      next hLive =>
      have hA := asid_of_mem_pageTableMappingsBeneath hpo
      have hR1 := resolveAsidRoot_of_root hW1
        ((SystemState.getVSpaceRoot?_eq_some_iff _ _ _).mp hRoot)
        (Architecture.asidLookup_of_rootAsidLive hLive)
      obtain ⟨r1, hR1'⟩ := resolveAsidRoot_back_of_shrink hW hS1 hR1
      rw [← hA, hR0] at hR1'
      cases hR1'
      exact hOrph o ho
    · cases hpo

-- ============================================================================
-- §4  The retire's premises, carried across the delete and the teardown
-- ============================================================================

/-- **What the retire of a final capability's object writes is hidden**
(`retireFinalisedObject_preserves_projection`'s premises, for `target`): the
object, the threads waiting on it, the thread a notification is bound to, what
a thread's, a context's or a reply's finalisation writes, and the untypeds
recording the object and the children it records. -/
def retireHidden (ctx : LabelingContext) (observer : IfObserver) (st : SystemState)
    (target : Nat) : Prop :=
  target ≠ 0 →
    objectObservable ctx observer (SeLe4n.ObjId.ofNat (target - 1)) = false ∧
    waitersHidden ctx observer (SeLe4n.ObjId.ofNat (target - 1)) st ∧
    (∀ (ntfn : Notification) (t : SeLe4n.ThreadId),
      st.getNotification? (SeLe4n.ObjId.ofNat (target - 1)) = some ntfn →
      ntfn.boundTCB = some t → objectObservable ctx observer t.toObjId = false) ∧
    threadFinaliseHidden ctx observer st (SeLe4n.ObjId.ofNat (target - 1)) ∧
    schedContextFinaliseHidden ctx observer st (SeLe4n.ObjId.ofNat (target - 1)) ∧
    replyFinaliseHidden ctx observer st (SeLe4n.ObjId.ofNat (target - 1)) ∧
    (∀ w, untypedRecordsChild st w (SeLe4n.ObjId.ofNat (target - 1)) = true →
      objectObservable ctx observer w = false) ∧
    (∀ y, untypedRecordsChild st (SeLe4n.ObjId.ofNat (target - 1)) y = true →
      objectObservable ctx observer y = false)

namespace spaceRootWrite

variable {st s : SystemState}

theorem getUntyped? (h : spaceRootWrite st s) (w : SeLe4n.ObjId) :
    s.getUntyped? w = st.getUntyped? w := by
  rw [SystemState.getUntyped?_eq_bind, SystemState.getUntyped?_eq_bind]
  rcases h.2 w with e | ⟨c1, c2, p1, q1⟩ | ⟨u1, u2, p2, q2, -⟩ | ⟨r1, r2, p3, q3⟩ |
      ⟨g1, g2, p4, q4⟩
  · rw [e]
  · rw [p1, q1]; rfl
  · rw [p2, q2]; rfl
  · rw [p3, q3]; rfl
  · rw [p4, q4]; rfl

theorem untypedRecordsChild (h : spaceRootWrite st s) (w x : SeLe4n.ObjId) :
    SeLe4n.Kernel.untypedRecordsChild s w x = SeLe4n.Kernel.untypedRecordsChild st w x := by
  unfold SeLe4n.Kernel.untypedRecordsChild; rw [h.getUntyped? w]

theorem waitersHidden (h : spaceRootWrite st s) {x : SeLe4n.ObjId}
    (hW : SeLe4n.Kernel.waitersHidden ctx observer x st) :
    SeLe4n.Kernel.waitersHidden ctx observer x s := by
  intro t tcb ht hw
  obtain ⟨t0, h0, hE⟩ := h.tcb_back ht
  have e : tcb.ipcState = t0.ipcState := by rw [hE]
  exact hW t t0 h0 (e ▸ hw)

theorem threadFinaliseHidden (h : spaceRootWrite st s) {x : SeLe4n.ObjId}
    (hT : SeLe4n.Kernel.threadFinaliseHidden ctx observer st x) :
    SeLe4n.Kernel.threadFinaliseHidden ctx observer s x := by
  intro t ht
  rw [SystemState.getObject?_eq_getElem] at ht
  obtain ⟨t0, h0, hE⟩ := h.tcb_back ht
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
    hT t0 (by rw [SystemState.getObject?_eq_getElem]; exact h0)
  rw [hE]
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, fun r sc hr hn => a10 r sc ?_ hn⟩
  rw [SystemState.getObject?_eq_getElem] at hr ⊢
  exact h.back hr (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)

theorem schedContextFinaliseHidden (h : spaceRootWrite st s) {x : SeLe4n.ObjId}
    (hS : SeLe4n.Kernel.schedContextFinaliseHidden ctx observer st x) :
    SeLe4n.Kernel.schedContextFinaliseHidden ctx observer s x := by
  intro sc hs h0
  rw [SystemState.getObject?_eq_getElem] at hs
  exact hS sc (by
    rw [SystemState.getObject?_eq_getElem]
    exact h.back hs (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)) h0

theorem replyFinaliseHidden (h : spaceRootWrite st s) {x : SeLe4n.ObjId}
    (hR : SeLe4n.Kernel.replyFinaliseHidden ctx observer st x) :
    SeLe4n.Kernel.replyFinaliseHidden ctx observer s x := by
  have hBack : ∀ k r, s.getObject? k = some (.reply r) → st.getObject? k = some (.reply r) :=
    fun k r hr => by
      rw [SystemState.getObject?_eq_getElem] at hr ⊢
      exact h.back hr (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)
  refine ⟨fun r hr hc => hR.1 r (hBack _ r hr) hc, fun tid t ht hp => ?_,
    fun r sc hr hn => hR.2.2 r sc (hBack _ r hr) hn⟩
  rw [SystemState.getTcb?_eq_some_iff] at ht
  obtain ⟨t0, h0, hE⟩ := h.tcb_back ht
  have e : t.pendingReceiveReplyCode = t0.pendingReceiveReplyCode := by rw [hE]
  exact hR.2.1 tid t0 ((SystemState.getTcb?_eq_some_iff _ _ _).mpr h0) (e ▸ hp)

theorem retireHidden (h : spaceRootWrite st s) {target : Nat}
    (hH : SeLe4n.Kernel.retireHidden ctx observer st target) :
    SeLe4n.Kernel.retireHidden ctx observer s target := by
  intro h0
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hH h0
  refine ⟨b1, h.waitersHidden b2, fun ntfn t hN hB => b3 ntfn t ?_ hB,
    h.threadFinaliseHidden b4, h.schedContextFinaliseHidden b5, h.replyFinaliseHidden b6,
    fun w hw => b7 w (by rw [← h.untypedRecordsChild]; exact hw),
    fun y hy => b8 y (by rw [← h.untypedRecordsChild]; exact hy)⟩
  rw [SystemState.getNotification?_eq_some_iff] at hN ⊢
  exact h.back hN (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)

theorem donationOwnerFlowsToHolder (h : spaceRootWrite st s)
    (hF : SeLe4n.Kernel.donationOwnerFlowsToHolder ctx st) :
    SeLe4n.Kernel.donationOwnerFlowsToHolder ctx s := by
  intro holder owner scId hD
  refine hF holder owner scId ?_
  unfold replyDonationReturn? at hD ⊢
  cases hl : lookupTcb s holder with
  | none => rw [hl] at hD; cases hD
  | some t =>
    rw [hl] at hD
    unfold lookupTcb at hl
    split at hl
    · cases hl
    · next hr =>
      obtain ⟨t0, h0, hE⟩ := h.tcb_back ((SystemState.getTcb?_eq_some_iff _ _ _).mp hl)
      have hl0 : lookupTcb st holder = some t0 := by
        unfold lookupTcb; rw [if_neg hr]; exact (SystemState.getTcb?_eq_some_iff _ _ _).mpr h0
      rw [hl0]
      have e : t.schedContextBinding = t0.schedContextBinding := by rw [hE]
      simp only at hD ⊢
      rw [← e]; exact hD

theorem objectIndexFacts (h : spaceRootWrite st s) (hIdx : SeLe4n.Model.objectIndexSetComplete st)
    (hSet : st.objectIndexSet.table.invExt) :
    SeLe4n.Model.objectIndexSetComplete s ∧ s.objectIndexSet.table.invExt :=
  ⟨fun k hk => by rw [h.1]; exact hIdx k (h.present hk), by rw [h.1]; exact hSet⟩

end spaceRootWrite

-- ============================================================================
-- §5  The finalising delete
-- ============================================================================

/-- **One finalising delete is invisible** (`cspaceDeleteSlotFinalising`, the
step `.cspaceDelete`, `.cspaceRevoke` and `.tcbSetSpace` run) when what it writes
is hidden: the CNode holding the slot; the root of each table the capability
named, installed, and of each page it recorded (the teardown,
`cspaceDeleteSlotTeardown_preserves_projection`); and what the retire of the
object it was the final capability to writes (`retireHidden`, carried to the
retire across the delete and the teardown, which write only CNodes, the space
slots of threads, roots and page tables, `spaceRootWrite`).  The kernel
invariants are the delete chain's own (`reachableDeleteBundle`,
`teardownWellFormed`), the object index, and the donation flow the
finalisations read.  The table detach clears the entry that named each detached
table, in its root's top level or in a table the root holds, so the theorem
takes `tableLabelsFollowRoots` (the page-table clause of `pasRefined`), whose
preservation is the obligation of the `pasRefined` row (WS-SX SX53.7). -/
theorem cspaceDeleteSlotFinalising_preserves_projection {ec : CoreId} {addr : CSpaceAddr}
    {st st' : SystemState}
    (hCNodeHigh : objectObservable ctx observer addr.cnode = false)
    (hTables : ∀ id ∈ slotPageTables st addr, ∀ pt inst, st.getPageTable? id = some pt →
      pt.installedIn = some inst → objectObservable ctx observer inst.root = false)
    (hPages : ∀ p ∈ slotMappedPages st addr, ∀ rid r,
      Architecture.resolveAsidRoot st p.asid = some (rid, r) →
        objectObservable ctx observer rid = false)
    (hRet : retireHidden ctx observer st (slotRetireTarget st addr.cnode addr.slot))
    (hW : teardownWellFormed st) (hB : reachableDeleteBundle st)
    (hFlow : donationOwnerFlowsToHolder ctx st) (hValid : LabelingContextValid ctx)
    (hIdx : SeLe4n.Model.objectIndexSetComplete st) (hSet : st.objectIndexSet.table.invExt)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hStep : cspaceDeleteSlotFinalising ec addr st = .ok ((), st'))
    (hLabelled : idPoolsLabelled ctx st) (hBL : asidBindingsLabelled ctx st)
    (hTableLabels : tableLabelsFollowRoots ctx st) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' hStep
  have hI1 := cspaceDeleteSlot_preserves_objects_invExt st st1 addr hW.1 hD
  have hFr := (spaceRootWrite.cspaceDeleteSlot hW.1 hD).trans
    (spaceRootWrite.finaliseDestroyedCapabilities hI1 hF)
  have hB2 := cspaceDeleteSlotTeardown_preserves_reachableDeleteBundle hB hD hF
  have hR2 := hFr.retireHidden hRet
  obtain ⟨hIdx2, hSet2⟩ := hFr.objectIndexFacts hIdx hSet
  have hW2 := finaliseDestroyedCapabilities_ok_wellFormed ec _ _ _ st2
    (cspaceDeleteSlot_preserves_teardownWellFormed hW hD) hF
  have hP2 : st2.asidPools = st.asidPools :=
    (finaliseDestroyedCapabilities_asidPools _ _ _ hF).trans (cspaceDeleteSlot_asidPools hD)
  have hBL2 : asidBindingsLabelled ctx st2 :=
    hBL.of_eq hP2 (SystemState.asidPoolView_congr hP2 hFr.asidPoolAt?)
  rw [retireFinalisedObject_preserves_projection ctx observer ec _ _ hB2.1 hB2.2.1.2.2
      (fun h0 => (hR2 h0).1) (fun h0 => (hR2 h0).2.1) (fun h0 => (hR2 h0).2.2.1)
      (fun h0 => (hR2 h0).2.2.2.1) (fun h0 => (hR2 h0).2.2.2.2.1)
      (fun h0 => (hR2 h0).2.2.2.2.2.1) (hFr.donationOwnerFlowsToHolder hFlow) hValid hIdx2 hSet2
      hBlockingChainHigh (fun h0 => (hR2 h0).2.2.2.2.2.2.1) (fun h0 => (hR2 h0).2.2.2.2.2.2.2)
      (idPoolsLabelled_of_idPools_eq hLabelled
        ((finaliseDestroyedCapabilities_idPools _ _ _ hF).trans (cspaceDeleteSlot_idPools hD)))
      (fun h0 => retiredRootPoolHidden_of_bindings hBL2 (hR2 h0).1),
    cspaceDeleteSlotTeardown_preserves_projection hW hTables hPages hTableLabels hD hF]
  exact cspaceDeleteSlot_preserves_projection ctx observer addr st st1 hCNodeHigh hW.1 hD

/-- **The `.cspaceDelete` arm's zombie delete of a leaf is invisible**: when the
slot names no object left holding a capability (`zombieSlotClass` is `0`: the
capability is not final, or what it retires holds no capability), the zombie
loop makes no pass and the arm is one finalising delete
(`cspaceDeleteSlotZombie_of_class_zero`).  It takes `tableLabelsFollowRoots`
as the finalising delete does, discharged by the `pasRefined` row (WS-SX SX53.7). -/
theorem cspaceDeleteSlotZombie_leaf_preserves_projection {ec : CoreId} {addr : CSpaceAddr}
    {st st' : SystemState}
    (hLeaf : zombieSlotClass st addr.cnode addr.slot addr.cnode addr.slot = 0)
    (hCNodeHigh : objectObservable ctx observer addr.cnode = false)
    (hTables : ∀ id ∈ slotPageTables st addr, ∀ pt inst, st.getPageTable? id = some pt →
      pt.installedIn = some inst → objectObservable ctx observer inst.root = false)
    (hPages : ∀ p ∈ slotMappedPages st addr, ∀ rid r,
      Architecture.resolveAsidRoot st p.asid = some (rid, r) →
        objectObservable ctx observer rid = false)
    (hRet : retireHidden ctx observer st (slotRetireTarget st addr.cnode addr.slot))
    (hW : teardownWellFormed st) (hB : reachableDeleteBundle st)
    (hFlow : donationOwnerFlowsToHolder ctx st) (hValid : LabelingContextValid ctx)
    (hIdx : SeLe4n.Model.objectIndexSetComplete st) (hSet : st.objectIndexSet.table.invExt)
    (hBlockingChainHigh : ∀ (s : SystemState) (t server : SeLe4n.ThreadId),
      threadObservable ctx observer t = false →
      PriorityInheritance.blockingServer s t = some server →
      threadObservable ctx observer server = false)
    (hStep : cspaceDeleteSlotZombie ec addr st = .ok ((), st'))
    (hLabelled : idPoolsLabelled ctx st) (hBL : asidBindingsLabelled ctx st)
    (hTableLabels : tableLabelsFollowRoots ctx st) :
    projectState ctx observer st' = projectState ctx observer st := by
  rw [cspaceDeleteSlotZombie_of_class_zero hLeaf] at hStep
  exact cspaceDeleteSlotFinalising_preserves_projection hCNodeHigh hTables hPages hRet hW hB hFlow
    hValid hIdx hSet hBlockingChainHigh hStep hLabelled hBL hTableLabels

end FinalisingDeleteProjection

end SeLe4n.Kernel
