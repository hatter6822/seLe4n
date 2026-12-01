-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Capability.Invariant.Preservation.Insert

/-!
AN4-F.3 (CAP-M03) child module extracted from
`SeLe4n.Kernel.Capability.Invariant.Preservation`. Contains compositional
preservation theorems for capability deletion operations
(`cspaceDeleteSlotCore`, `cspaceDeleteSlot`) and the core
`cspaceRevoke` primitive that loops delete over all derived children.
`capabilityInvariantBundle_of_cdt_update` (a CDT-only update keeps the
bundle when the new tree is acyclic and names no new slot) sits here for the
delete's splice and the revocation sweep alike.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- The capability bundle with the tree's completeness relaxed at the slots
`gone` names (`cdtCompletenessOff`): what a destroyer leaves between emptying
slots and taking them out of the tree.  An emptied slot stays in its CNode, so
every slot the tree names still has link words, and the links still agree. -/
def capabilityInvariantBundleOff (st : SystemState) (gone : SlotRef → Prop) : Prop :=
  cspaceLookupSound st ∧
    cdtCompletenessOff st gone ∧ cdtAcyclicity st ∧
    cnodeCapGeometry st ∧ st.objects.invExt ∧ capTargetKindBacked st ∧
    cdtLinksAgree st ∧ ∀ r, st.cdt.mentions r → st.slotInObject r

theorem capabilityBundleOffCoverage.off {st : SystemState} (h : capabilityBundleOffCoverage st)
    (gone : SlotRef → Prop) : capabilityInvariantBundleOff st gone :=
  ⟨h.1.1, h.1.2.1.off gone, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2,
    h.2.1, fun _ hM => h.1.2.1.slotInObject hM⟩

theorem capabilityInvariantBundle.off {st : SystemState} (h : capabilityInvariantBundle st)
    (gone : SlotRef → Prop) : capabilityInvariantBundleOff st gone :=
  h.offCoverage.off gone

/-- A slot the tree names holds a capability. -/
theorem cdtCompleteness.slotCapAt_ne_none {st : SystemState} (h : cdtCompleteness st)
    {r : SlotRef} (hM : st.cdt.mentions r) : st.slotCapAt r ≠ none := by
  obtain ⟨o, hO, hL⟩ := h r hM
  rw [SystemState.slotCapAt_of_object hO]; exact hL

/-- A slot with children holds a capability. -/
theorem cdtCompleteness.slotCapAt_of_children {st : SystemState} (h : cdtCompleteness st)
    {r : SlotRef} (hC : st.cdt.childrenOf r ≠ []) : st.slotCapAt r ≠ none :=
  h.slotCapAt_ne_none ((CapDerivationTree.mentions_iff st.cdt r).mpr (.inr (.inl hC)))

/-- The core delete keeps every object in the store. -/
theorem cspaceDeleteSlotCore_objectPresent {st st' : SystemState} {addr : SlotRef}
    (hObjInv : st.objects.invExt) (hStep : cspaceDeleteSlotCore addr st = .ok ((), st'))
    (o : SeLe4n.ObjId) (hp : st.objectPresent o) : st'.objectPresent o := by
  obtain ⟨_, -, -, hStore⟩ := cspaceDeleteSlotCore_ok hStep
  exact SystemState.objectPresent_storeObject hObjInv hStore o hp

/-- The core delete keeps every untyped record: it empties a slot. -/
theorem cspaceDeleteSlotCore_getUntyped? {st st' : SystemState} {addr : SlotRef}
    (hObjInv : st.objects.invExt) (hStep : cspaceDeleteSlotCore addr st = .ok ((), st')) :
    st'.getUntyped? = st.getUntyped? := by
  obtain ⟨o, hPre, -, hStore⟩ := cspaceDeleteSlotCore_ok hStep
  exact SystemState.getUntyped?_storeObject hObjInv hStore (by rw [hPre]; cases o <;> rfl)

/-- The core delete empties its slot and keeps every other slot's capability. -/
theorem cspaceDeleteSlotCore_slotCapAt {st st' : SystemState} {addr : SlotRef}
    (hObjInv : st.objects.invExt) (hStep : cspaceDeleteSlotCore addr st = .ok ((), st')) :
    st'.slotCapAt addr = none ∧ ∀ r, r ≠ addr → st'.slotCapAt r = st.slotCapAt r := by
  obtain ⟨o, hPre, -, hStore⟩ := cspaceDeleteSlotCore_ok hStep
  refine ⟨?_, fun r hr => SystemState.slotCapAt_storeObject_ne hObjInv hPre hStore
    (fun s' hs => KernelObject.slotCap_removeSlotCap_ne o hs) r hr⟩
  rw [SystemState.slotCapAt_storeObject hObjInv hStore, if_pos rfl,
    KernelObject.slotCap_removeSlotCap_self]

/-- Core preservation theorem for `cspaceDeleteSlotCore` (no CDT guard): the
emptied slot is still in the tree, so completeness holds everywhere else.  Used
by internal callers (cspaceMove), which take the slot out of the tree next, and by the `cspaceDeleteSlot` wrapper. -/
theorem cspaceDeleteSlotCore_preserves_capabilityInvariantBundleOff
    (st st' : SystemState)
    (addr : CSpaceAddr)
    (hInv : capabilityBundleOffCoverage st)
    (hStep : cspaceDeleteSlotCore addr st = .ok ((), st')) :
    capabilityInvariantBundleOff st' (· = addr) := by
  rcases hInv with ⟨⟨_hSound, hComp, hAcyclic, hDepthPre, hObjInv, hRCPV⟩, hLinks, -⟩
  obtain ⟨o, hPre, hH, hStore⟩ := cspaceDeleteSlotCore_ok hStep
  have hCdt := storeObject_cdt_eq st st' addr.cnode _ hStore
  have hAt := storeObject_objects_eq st st' addr.cnode _ hObjInv hStore
  have hNe : ∀ oid, oid ≠ addr.cnode → st'.objects[oid]? = st.objects[oid]? :=
    fun oid h => storeObject_objects_ne st st' addr.cnode oid _ h hObjInv hStore
  have hComp' : cdtCompletenessOff st' (· = addr) := by
    rintro ⟨c, s⟩ hM hNG
    rw [hCdt] at hM
    by_cases hEq : c = addr.cnode
    · subst hEq
      obtain ⟨o₀, hO, hL⟩ := hComp ⟨addr.cnode, s⟩ hM
      rw [hPre] at hO; cases hO
      have hs : s ≠ addr.slot := fun h => hNG (by cases addr; simp_all)
      exact ⟨_, hAt, by rw [KernelObject.slotCap_removeSlotCap_ne _ hs]; exact hL⟩
    · rw [hNe c hEq]; exact hComp ⟨c, s⟩ hM
  have hDepth' : cnodeCapGeometry st' :=
    cnodeCapGeometry_of_storeObject_slotsBack st st' addr.cnode o _ hDepthPre hObjInv hPre hStore
      (fun _ _ h => KernelObject.slotCap_removeSlotCap_back h)
      (fun _ h => KernelObject.removeSlotCap_cnode h)
  have hLinksEq := SystemState.slotLinkAt_storeObject_of_links hObjInv hPre
    (KernelObject.linkWords_removeSlotCap o addr.slot) hStore
  exact ⟨cspaceLookupSound_holds st', hComp',
    cdtAcyclicity_of_cdt_eq st st' hAcyclic hCdt, hDepth',
    storeObject_preserves_objects_invExt st st' addr.cnode _ hObjInv hStore,
    cspaceDeleteSlotCore_preserves_capTargetKindBacked st st' addr hRCPV hObjInv hStep,
    cdtLinksAgree_of_eq hLinks hCdt hLinksEq,
    fun r hM => (SystemState.slotInObject_storeObject_of_hasSlot hObjInv hPre
      (KernelObject.hasSlot_removeSlotCap o addr.slot) hStore r).mpr
        (hComp.slotInObject (hCdt ▸ hM))⟩

/-- The core delete keeps every other slot's capability. -/
theorem cspaceDeleteSlotCore_keeps_other_slot (st st' : SystemState) (addr ref : SlotRef)
    (hObjInv : st.objects.invExt) (hNe : ref ≠ addr)
    (hStep : cspaceDeleteSlotCore addr st = .ok ((), st'))
    (hOcc : ∃ cn, st.objects[ref.cnode]? = some (.cnode cn) ∧ cn.lookup ref.slot ≠ none) :
    ∃ cn, st'.objects[ref.cnode]? = some (.cnode cn) ∧ cn.lookup ref.slot ≠ none := by
  obtain ⟨o, hPre, _, hStore⟩ := cspaceDeleteSlotCore_ok hStep
  obtain ⟨cn, hCn, hL⟩ := hOcc
  by_cases hc : ref.cnode = addr.cnode
  · rw [hc, hPre] at hCn; cases hCn
    have hs : ref.slot ≠ addr.slot := fun h => hNe (by cases ref; cases addr; simp_all)
    refine ⟨cn.remove addr.slot, ?_, ?_⟩
    · rw [hc]; exact storeObject_objects_eq st st' _ _ hObjInv hStore
    · rw [CNode.lookup_remove_ne _ _ _ (Ne.symm hs) (CNode.slotsUnique_holds _)]; exact hL
  · exact ⟨cn, by rw [storeObject_objects_ne st st' addr.cnode ref.cnode _ hc hObjInv hStore]; exact hCn, hL⟩

/-- The core delete clears a slot in place: every slot keeps its links and
stays inside or outside its CNode. -/
theorem cspaceDeleteSlotCore_links (st st' : SystemState) (addr : SlotRef)
    (hObjInv : st.objects.invExt) (hStep : cspaceDeleteSlotCore addr st = .ok ((), st')) :
    st'.slotLinkAt = st.slotLinkAt ∧ ∀ r, st'.slotInObject r ↔ st.slotInObject r := by
  obtain ⟨o, hPre, _, hStore⟩ := cspaceDeleteSlotCore_ok hStep
  exact ⟨SystemState.slotLinkAt_storeObject_of_links hObjInv hPre
      (KernelObject.linkWords_removeSlotCap o addr.slot) hStore,
    SystemState.slotInObject_storeObject_of_hasSlot hObjInv hPre
      (KernelObject.hasSlot_removeSlotCap o addr.slot) hStore⟩

/-- A tree update that keeps the tree acyclic, names no new slot and none of
the slots `gone` names restores the full bundle. -/
theorem capabilityInvariantBundle_of_off_cdt_update
    (st : SystemState) (gone : SlotRef → Prop) (cdt' : CapDerivationTree)
    (hInv : capabilityInvariantBundleOff st gone)
    (hAcyclic' : cdt'.edgeWellFounded)
    (hSub : ∀ ref, cdt'.mentions ref → st.cdt.mentions ref)
    (hGone : ∀ ref, gone ref → ¬ cdt'.mentions ref) :
    capabilityBundleOffLinks { st with cdt := cdt' } := by
  rcases hInv with ⟨_, hComp, _, hDepthPre, hObjInvPre, hRCPV, -, -⟩
  have hObjEq : ({ st with cdt := cdt' } : SystemState).objects = st.objects := rfl
  exact ⟨cspaceLookupSound_holds _, (hComp.of_cdt cdt' hSub).complete hGone, hAcyclic',
    cnodeCapGeometry_of_objects_eq st _ hDepthPre hObjEq,
    hObjEq ▸ hObjInvPre, capTargetKindBacked_of_objects_eq hObjEq hRCPV⟩

/-- Helper: CDT-only state updates preserve capabilityInvariantBundle,
given that the new CDT is acyclic and names no slot the old one did not. -/
theorem capabilityInvariantBundle_of_cdt_update
    (st : SystemState) (cdt' : CapDerivationTree)
    (hInv : capabilityInvariantBundle st)
    (hAcyclic' : cdt'.edgeWellFounded)
    (hSub : ∀ ref, cdt'.mentions ref → st.cdt.mentions ref) :
    capabilityBundleOffLinks { st with cdt := cdt' } :=
  capabilityInvariantBundle_of_off_cdt_update st (fun _ => False) cdt'
    (hInv.off _) hAcyclic' hSub fun _ h => h.elim

/-- WS-E2 / H-01: Compositional preservation of `cspaceDeleteSlot`.
Delegates to `cspaceDeleteSlotCore_preserves_capabilityInvariantBundleOff`, then
the splice takes the emptied slot out of the tree and keeps it acyclic. -/
theorem cspaceDeleteSlot_preserves_capabilityInvariantBundle
    (st st' : SystemState)
    (addr : CSpaceAddr)
    (hInv : capabilityInvariantBundle st)
    (hStep : cspaceDeleteSlot addr st = .ok ((), st')) :
    capabilityInvariantBundle st' := by
  obtain ⟨stC, hCore, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' hStep
  have hInvC := cspaceDeleteSlotCore_preserves_capabilityInvariantBundleOff
    st stC addr hInv.offCoverage hCore
  have hTree := capabilityInvariantBundle_of_off_cdt_update stC _ _ hInvC
    (CapDerivationTree.spliceNode_edgeWellFounded _ addr hInvC.2.2.1)
    (CapDerivationTree.spliceNode_mentions stC.cdt addr)
    fun ref hEq => by
      subst hEq; exact CapDerivationTree.spliceNode_not_mentions_self _ _ hInvC.2.2.1
  obtain ⟨hA, hI⟩ := spliceDeletedCdtNode_agree hInvC.2.2.2.2.1 addr
  have hL := hInv.linksAgree
  have hE := cspaceDeleteSlotCore_slotCapAt hInv.2.2.2.2.1 hCore
  exact capabilityInvariantBundle_of_agree hTree hA (spliceDeletedCdtNode_reach stC addr).cdt hI
    (SystemState.cdtSplice_agree hInvC.2.2.2.2.1 hInvC.2.2.2.2.2.2.1
      hInvC.2.2.2.2.2.2.2 hInvC.2.2.1 addr)
    (hInv.treeShape.splice (st' := { stC with cdt := stC.cdt.spliceNode addr })
      hL.childrenUnique hL.rootsParentless
      (hL.parentOf_ne_self_of_wf hInv.2.2.1 addr)
      (by show stC.cdt.spliceNode addr = _; rw [cspaceDeleteSlotCore_cdt_eq st stC addr hCore])
      hE.1 hE.2 (fun o hp => cspaceDeleteSlotCore_objectPresent (st' := stC) hInv.2.2.2.2.1 hCore o hp)
      (cspaceDeleteSlotCore_getUntyped? (st' := stC) hInv.2.2.2.2.1 hCore)
      hInv.cdtCompleteness.slotCapAt_of_children)

/-- The slots of `cn` (stored at `cnodeId`) the local revoke empties: every
occupied slot `revokeTargetLocalKeeps` drops. -/
def revokedLocalSlot (cnodeId : SeLe4n.ObjId) (cn : CNode) (sourceSlot : SeLe4n.Slot)
    (target : CapTarget) (ref : SlotRef) : Prop :=
  ref.cnode = cnodeId ∧ ∃ c, cn.lookup ref.slot = some c ∧
    CNode.revokeTargetLocalKeeps sourceSlot target ref.slot c = false

end SeLe4n.Kernel
