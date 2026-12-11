-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Capability.Invariant.Preservation.BadgeIpcCapsAndCdtMaps
import SeLe4n.Kernel.Capability.FrameFinalise

/-!
# The finalising delete and revocation keep the capability invariants

WS-ZA ZA5.3 part 8.  `.cspaceDelete` and `.cspaceRevoke` run the finalising
delete (`cspaceDeleteSlotFinalising`): the delete, whose preservation is
`cspaceDeleteSlot_preserves_capabilityInvariantBundle`, then the teardown of
what the destroyed capability named, which writes address-space roots and
hardware ledgers only.  The revocation is seL4's `cteRevoke`, a run of those
deletes (`FinalisingDeleteChain`), so it keeps the bundle too
(`cspaceRevokeCdtFinalising_preserves_capabilityInvariantBundle`).

The revocation's completeness, a run the delete loop does not stop leaving the
source childless, is proved with the loop's own claims
(`cspaceRevokeCdtFinalising_ok_childless`, `Preservation.ZombieTermination`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- §0  The finalising delete reads finality from the links
-- ============================================================================

/-- **The table a finalising delete owes a teardown is the one no other slot
names**: under the capability bundle, `slotPageTables` (which reads finality
off the slot's four derivation links, `SystemState.capIsFinal`) lists a table
exactly when the slot's capability names it and no other slot names the object
that capability names (`SystemState.capFinalSpec`), as seL4's `finaliseCap`
tears down a page table only on its final capability. -/
theorem mem_slotPageTables_iff_of_bundle {st : SystemState} (h : capabilityInvariantBundle st)
    (addr : CSpaceAddr) (id : SeLe4n.ObjId) :
    id ∈ slotPageTables st addr ↔
      (st.slotCapAt addr).bind (capabilityPageTable st) = some id ∧ st.capFinalSpec addr := by
  rw [← capIsFinal_iff_capFinalSpec h addr]
  unfold slotPageTables
  cases (st.slotCapAt addr).bind (capabilityPageTable st) with
  | none => simp
  | some t => cases st.capIsFinal addr.cnode addr.slot <;> simp [eq_comm]

-- ============================================================================
-- §1  The teardown writes no derivation edge
-- ============================================================================

theorem storeObjectState_cdt (id : SeLe4n.ObjId) (obj : KernelObject) (st : SystemState) :
    (storeObjectState id obj st).cdt = st.cdt :=
  storeObject_cdt_eq st _ id obj (storeObject_eq_storeObjectState id obj st)

/-- One page's unmap writes a VSpace root, its leaf table and the hardware
ledgers, never the tree. -/
theorem unmapPageState_cdt (ec : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (st : SystemState) :
    (unmapPageState ec asid vaddr st).cdt = st.cdt := by
  unfold unmapPageState
  split
  · rfl
  · next rootId root _ =>
    split
    · rfl
    · next root' _ =>
      dsimp only
      have hW : (Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr) 0 0
          (storeObjectState rootId (.vspaceRoot root') (Architecture.recordPhysicalWrites st
            (Architecture.mappingStore? st root' vaddr).toList))).cdt = st.cdt := by
        rw [writeSlotEntryState_eq_with]
        exact storeObjectState_cdt rootId (.vspaceRoot root') (Architecture.recordPhysicalWrites st
          (Architecture.mappingStore? st root' vaddr).toList)
      generalize Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr) 0 0 _ = X at hW ⊢
      split <;> exact hW

theorem unmapLivePagesState_cdt (ec : Concurrency.CoreId) :
    ∀ (ps : List MappedPage) (st : SystemState), (unmapLivePagesState ec ps st).cdt = st.cdt
  | [], _ => rfl
  | p :: rest, st => by
    unfold unmapLivePagesState
    split
    · rw [unmapLivePagesState_cdt ec rest, unmapPageState_cdt]
    · exact unmapLivePagesState_cdt ec rest st

theorem detachPageTablesState_cdt :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState),
      (detachPageTablesState os st).cdt = st.cdt
  | [], _ => rfl
  | o :: rest, st => by
    unfold detachPageTablesState
    split
    · exact detachPageTablesState_cdt rest st
    · rw [detachPageTablesState_cdt rest, writeSlotEntryState_eq_with]
      dsimp only
      rw [storeObjectState_cdt]; rfl

/-- **The teardown writes no derivation edge.** -/
theorem finaliseDestroyedCapabilitiesState_cdt (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) (st : SystemState) :
    (finaliseDestroyedCapabilitiesState ec named pages st).cdt = st.cdt := by
  unfold finaliseDestroyedCapabilitiesState
  rw [unmapLivePagesState_cdt, detachPageTablesState_cdt]

-- ============================================================================
-- §2  The finalising delete and revocation keep the bundle
-- ============================================================================

/-- **The teardown writes no slot and no untyped**: it writes address-space
roots and page tables' entries, which hold neither. -/
theorem finaliseDestroyedCapabilities_slots (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    st'.objects.invExt ∧ st'.cdt = st.cdt ∧ (∀ r, st'.slotCapAt r = st.slotCapAt r) ∧
      st'.getUntyped? = st.getUntyped? ∧ vspaceObjectOnlyWrite st st' := by
  obtain ⟨hI', hW, -⟩ := finaliseDestroyedCapabilities_ok_frame ec _ _ st st' hObjInv h
  have hCdt : st'.cdt = st.cdt := by
    rw [finaliseDestroyedCapabilities_eq_ok_state] at h
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    exact finaliseDestroyedCapabilitiesState_cdt ec _ _ st
  refine ⟨hI', hCdt, fun r => ?_, ?_, hW⟩
  · rw [SystemState.slotCapAt_eq_bind, SystemState.slotCapAt_eq_bind]
    rcases hW r.cnode with e | ⟨⟨q, hq⟩, ⟨q', hq'⟩⟩ | ⟨_, _, hq, hq', -⟩
    · rw [e]
    · rw [hq, hq']; rfl
    · rw [hq, hq']; rfl
  · funext o
    rw [SystemState.getUntyped?_eq_bind, SystemState.getUntyped?_eq_bind]
    rcases hW o with e | ⟨⟨q, hq⟩, ⟨q', hq'⟩⟩ | ⟨_, _, hq, hq', -⟩
    · rw [e]
    · rw [hq, hq']; rfl
    · rw [hq, hq']; rfl

/-- **The teardown keeps the capability invariants**: it writes neither the
tree nor any CNode or reply object (`finaliseDestroyedCapabilities_ok_frame`,
`finaliseDestroyedCapabilitiesState_cdt`). -/
theorem finaliseDestroyedCapabilities_preserves_capabilityInvariantBundle
    (ec : Concurrency.CoreId) (named : List SeLe4n.ObjId) (pages : List MappedPage)
    (st1 st' : SystemState) (h1 : capabilityInvariantBundle st1)
    (hF : finaliseDestroyedCapabilities ec named pages st1 = .ok ((), st')) :
    capabilityInvariantBundle st' := by
  obtain ⟨hI', hCdt, -, hUt, hW⟩ := finaliseDestroyedCapabilities_slots ec _ _ st1 st' h1.2.2.2.2.1 hF
  refine capabilityInvariantBundle_of_frame h1 hCdt ?_ ?_ ?_ ?_ hI' ?_ hUt
  · intro oid cn hC
    rcases hW oid with e | ⟨-, ⟨r, hr⟩⟩ | ⟨_, _, -, hr, -⟩
    · rwa [← e]
    · rw [hr] at hC; cases hC
    · rw [hr] at hC; cases hC
  · intro oid cn hC
    rcases hW oid with e | ⟨⟨r, hr⟩, -⟩ | ⟨_, _, hr, -, -⟩
    · rwa [e]
    · rw [hr] at hC; cases hC
    · rw [hr] at hC; cases hC
  · intro oid
    rcases hW oid with e | ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩ | ⟨_, _, hr, hr', -⟩
    · rw [e]
    · rw [hr, hr']; rfl
    · rw [hr, hr']; rfl
  · intro rid hR
    unfold SystemState.getReply? at hR ⊢
    rcases hW rid.toObjId with e | ⟨⟨r, hr⟩, -⟩ | ⟨_, _, hr, -, -⟩
    · rwa [e]
    · rw [hr] at hR; exact absurd rfl hR
    · rw [hr] at hR; exact absurd rfl hR
  · intro o hp
    rcases hW o with e | ⟨-, ⟨r, hr⟩⟩ | ⟨_, _, -, hr, -⟩
    · exact ⟨by rw [e]; exact hp.1, SystemState.irqNodeIssued_of_lines (SystemState.irqSignalLines_of_cdt hCdt) o hp.2⟩
    · exact ⟨by rw [hr]; exact Option.some_ne_none _, SystemState.irqNodeIssued_of_lines (SystemState.irqSignalLines_of_cdt hCdt) o hp.2⟩
    · exact ⟨by rw [hr]; exact Option.some_ne_none _, SystemState.irqNodeIssued_of_lines (SystemState.irqSignalLines_of_cdt hCdt) o hp.2⟩

/-- Whether an untyped records a child reads the untyped records alone. -/
theorem untypedRecordsChild_congr {st st' : SystemState} (h : st'.getUntyped? = st.getUntyped?)
    (w x : SeLe4n.ObjId) : untypedRecordsChild st' w x = untypedRecordsChild st w x := by
  unfold untypedRecordsChild
  rw [h]

/-- **The retire keeps the capability invariants** when no slot names its target
and its recorder word answers truly.  It writes no slot and no edge; it takes
the target, which no slot names, out of the store and out of the one untyped
that recorded it (`retireFinalObject_frame`, `retireFinalObject_unrecorded`),
and that keeps the tree's shape (`TreeShapeOver.retire`). -/
theorem retireFinalObject_preserves_capabilityInvariantBundle (ec : Concurrency.CoreId)
    (target recorder : Nat) (st : SystemState) (h : capabilityInvariantBundle st)
    (hNamed : target ≠ 0 →
      ∀ r, ¬ SystemState.namesAt st.slotCapAt r (SeLe4n.ObjId.ofNat (target - 1)))
    (hRec : target ≠ 0 →
      (recorder ≠ 0 → untypedRecordsChild st (SeLe4n.ObjId.ofNat (recorder - 1))
        (SeLe4n.ObjId.ofNat (target - 1)) = true) ∧
      (recorder = 0 → ∀ w, untypedRecordsChild st w (SeLe4n.ObjId.ofNat (target - 1)) = false)) :
    capabilityInvariantBundle (retireFinalObject ec target recorder st) := by
  by_cases hT : target = 0
  · subst hT; rw [retireFinalObject_zero]; exact h
  have hShape := h.2.2.2.2.2.2.2
  have hUniq : ∀ u v, untypedRecordsChild st u (SeLe4n.ObjId.ofNat (target - 1)) = true →
      untypedRecordsChild st v (SeLe4n.ObjId.ofNat (target - 1)) = true → u = v := by
    intro u v hu hv
    obtain ⟨U, hU, ch, hch, hc⟩ := (untypedRecordsChild_iff st u _).mp hu
    obtain ⟨V, hV, ch', hch', hc'⟩ := (untypedRecordsChild_iff st v _).mp hv
    exact hShape.childUnique u v U V hU hV ch hch ch' hch' (hc.trans hc'.symm)
  rcases retireFinalObject_unrecorded ec target recorder st h.2.2.2.2.1 hRec hUniq with hE | hUn
  · rw [hE]; exact h
  rcases retireFinalObject_admitted ec target recorder st with hE | hAdm
  · rw [hE]; exact h
  rcases retireFinalObject_target_gone ec target recorder st h.2.2.2.2.1 with hE | hGone
  · rw [hE]; exact h
  generalize hX : SeLe4n.ObjId.ofNat (target - 1) = x at hUn hNamed hAdm hGone
  have hx := hNamed hT
  obtain ⟨hI', -, -, hCdt, hW⟩ := retireFinalObject_frame ec target recorder st h.2.2.2.2.1
  rw [hX] at hW
  generalize retireFinalObject ec target recorder st = st' at hUn hI' hCdt hW hGone ⊢
  -- every key the retire changes holds no capability on either side, and
  -- after it is absent, an untyped or a pool
  have hKey : ∀ oid : SeLe4n.ObjId, st'.objects[oid]? = st.objects[oid]? ∨
      ((∀ o, st.objects[oid]? = some o → ∀ s, o.slotCap s = none) ∧
        (st'.objects[oid]? = none ∨ (∃ U, st'.objects[oid]? = some (.untyped U)) ∨
          ∃ p, st'.objects[oid]? = some (.asidPool p))) := by
    intro oid
    rcases hW oid with e | ⟨hxo, hcp, hn⟩ | ⟨U, U', -, hU, hU', -⟩ | ⟨_, p, p', -, -, -, hP, hP', -⟩
    · exact .inl e
    · refine .inr ⟨fun o hO s => ?_, .inl hn⟩
      rcases hcp with (⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨p, hp⟩) | hp
      · rw [hf] at hO; cases hO; rfl
      · rw [hu] at hO; cases hO; rfl
      · rw [hr] at hO; cases hO; rfl
      · rw [hp] at hO; cases hO; rfl
      · subst hxo
        exact finalRetireAdmitted.slotCap hAdm hp o hO s
    · exact .inr ⟨fun o hO s => by rw [hU] at hO; cases hO; rfl, .inr (.inl ⟨_, hU'⟩)⟩
    · exact .inr ⟨fun o hO s => by rw [hP] at hO; cases hO; rfl, .inr (.inr ⟨_, hP'⟩)⟩
  have hAfter : ∀ oid : SeLe4n.ObjId, (st'.objects[oid]? = none ∨
      (∃ U, st'.objects[oid]? = some (.untyped U)) ∨
        ∃ p, st'.objects[oid]? = some (.asidPool p)) → ∀ o, st'.objects[oid]? = some o →
      ∀ s, o.slotCap s = none := by
    rintro oid (hn | ⟨U, hU⟩ | ⟨p, hP⟩) o hO s
    · rw [hn] at hO; cases hO
    · rw [hU] at hO; cases hO; rfl
    · rw [hP] at hO; cases hO; rfl
  have hCap : ∀ r, st'.slotCapAt r = st.slotCapAt r := fun r => by
    rw [SystemState.slotCapAt_eq_bind, SystemState.slotCapAt_eq_bind]
    rcases hKey r.cnode with e | ⟨hb, ha⟩
    · rw [e]
    · have l : (st'.objects[r.cnode]?).bind (fun o => o.slotCap r.slot) = none := by
        cases hs : st'.objects[r.cnode]? with
        | none => rfl
        | some o => exact hAfter _ ha o hs r.slot
      have r' : (st.objects[r.cnode]?).bind (fun o => o.slotCap r.slot) = none := by
        cases hs : st.objects[r.cnode]? with
        | none => rfl
        | some o => exact hb o hs r.slot
      rw [l, r']
  have hCnB : ∀ (oid : SeLe4n.ObjId) (cn : CNode),
      st'.objects[oid]? = some (.cnode cn) → st.objects[oid]? = some (.cnode cn) := by
    intro oid cn hC
    rcases hKey oid with e | ⟨-, hn | ⟨U, hU⟩ | ⟨p, hP⟩⟩
    · rwa [← e]
    · rw [hn] at hC; cases hC
    · rw [hU] at hC; cases hC
    · rw [hP] at hC; cases hC
  -- a slot the tree names holds a capability, so its key is unchanged
  have hNamedKey : ∀ r : SlotRef, st.cdt.mentions r → st'.objects[r.cnode]? = st.objects[r.cnode]? := by
    intro r hm
    obtain ⟨o, hO, hL⟩ := h.2.1 r hm
    rcases hKey r.cnode with e | ⟨hb, -⟩
    · exact e
    · exact absurd (hb o hO r.slot) hL
  have hComp' : cdtCompleteness st' := by
    intro ref hRef
    rw [hCdt] at hRef
    obtain ⟨o, hO, hL⟩ := h.2.1 ref hRef
    exact ⟨o, by rw [hNamedKey ref hRef]; exact hO, hL⟩
  have hRCPV' : capTargetKindBacked st' := by
    intro oid o' slot cap hO' hL
    have hS : st.slotCapAt ⟨oid, slot⟩ = some cap := by
      rw [← hCap, SystemState.slotCapAt_of_object (r := ⟨oid, slot⟩) hO']; exact hL
    have hK := h.targetKindBacked.slotCapAt hS
    -- the retired object is named by no slot, so a capability's Reply or CNode
    -- is not it, and a key the retire turned into an untyped held an untyped
    cases hTg : cap.target with
    | replyCap rid =>
      rw [hTg] at hK
      change st.getReply? rid ≠ none at hK
      show st'.getReply? rid ≠ none
      unfold SystemState.getReply? at hK ⊢
      rcases hW rid.toObjId with e | ⟨hxo, -, -⟩ | ⟨U, -, -, hU, -⟩ | ⟨_, _, _, -, -, -, hP, -, -⟩
      · rwa [e]
      · exact absurd ⟨cap, hS, by unfold Capability.namedObject; rw [hTg]; exact congrArg some hxo⟩ (hx ⟨oid, slot⟩)
      · rw [hU] at hK; exact absurd rfl hK
      · rw [hP] at hK; exact absurd rfl hK
    | cnodeSlotWord w =>
      rw [hTg] at hK
      change st.getCNode? (CapTarget.wordCnode w) ≠ none at hK
      show st'.getCNode? (CapTarget.wordCnode w) ≠ none
      unfold SystemState.getCNode? at hK ⊢
      rcases hW (CapTarget.wordCnode w) with e | ⟨hxo, -, -⟩ | ⟨U, -, -, hU, -⟩ | ⟨_, _, _, -, -, -, hP, -, -⟩
      · rwa [e]
      · exact absurd ⟨cap, hS, by unfold Capability.namedObject; rw [hTg]; exact congrArg some hxo⟩ (hx ⟨oid, slot⟩)
      · rw [hU] at hK; exact absurd rfl hK
      · rw [hP] at hK; exact absurd rfl hK
    | _ => trivial
  have hL : cdtLinksAgree st' := by
    refine cdtLinksAgree_of_named h.2.2.2.2.2.2.1 hCdt (fun r f hm => ?_) (fun r f hm => ?_)
    · rw [SystemState.slotLinkAt_def, SystemState.slotLinkAt_def, hNamedKey r hm]
    · have hNone := LinksAgree.none_of_not_mentions h.2.2.2.2.2.2.1 hm f
      rcases hKey r.cnode with e | ⟨-, hn | ⟨U, hU⟩ | ⟨p, hP⟩⟩
      · rw [SystemState.slotLinkAt_def, e, ← SystemState.slotLinkAt_def]; exact hNone
      · rw [SystemState.slotLinkAt_def, hn]
      · rw [SystemState.slotLinkAt_def, hU]; rfl
      · rw [SystemState.slotLinkAt_def, hP]; rfl
  refine ⟨cspaceLookupSound_holds st', hComp', ?_, fun oid o' slot cap hO' hL' => by
      have hS : st.slotCapAt ⟨oid, slot⟩ = some cap := by
        rw [← hCap, SystemState.slotCapAt_of_object (r := ⟨oid, slot⟩) hO']; exact hL'
      exact cnodeCapGeometryAt_mono (fun id cn' hC => ⟨cn', (SystemState.getCNode?_eq_some_iff _ _ _).mpr
          (hCnB id cn' ((SystemState.getCNode?_eq_some_iff _ _ _).mp hC)), rfl⟩) _
        (h.capGeometry.slotCapAt hS),
    hI', hRCPV', hL, (hShape.retire hx (fun o hp ho => ?_) (fun u U' hu => ?_) ?_).of_readers
      hCdt hCap (fun _ hp => hp) rfl⟩
  · have hA := h.2.2.1; unfold cdtAcyclicity at hA ⊢; rw [hCdt]; exact hA
  · rcases hW o with e | ⟨he, -, -⟩ | ⟨U, U', -, -, hU', -⟩ | ⟨_, _, _, -, -, -, -, hP', -⟩
    · exact ⟨by rw [e]; exact hp.1, SystemState.irqNodeIssued_of_lines (SystemState.irqSignalLines_of_cdt hCdt) o hp.2⟩
    · exact absurd he ho
    · exact ⟨by rw [hU']; exact Option.some_ne_none _, SystemState.irqNodeIssued_of_lines (SystemState.irqSignalLines_of_cdt hCdt) o hp.2⟩
    · exact ⟨by rw [hP']; exact Option.some_ne_none _, SystemState.irqNodeIssued_of_lines (SystemState.irqSignalLines_of_cdt hCdt) o hp.2⟩
  · have hu' := (SystemState.getUntyped?_eq_some_iff st' u U').mp hu
    rcases hW u with e | ⟨-, -, hn⟩ | ⟨U, U'', -, hU, hU', -, hSz, -, hch, -⟩ |
        ⟨_, _, _, -, -, -, -, hP', -⟩
    · refine ⟨U', (SystemState.getUntyped?_eq_some_iff st u U').mpr (e ▸ hu'), rfl,
        fun ch hc => ⟨hUn u U' hu' ch hc, .inl ⟨ch, hc, rfl⟩⟩⟩
    · rw [hn] at hu'; cases hu'
    rotate_left
    · rw [hP'] at hu'; cases hu'
    · have e2 : U'' = U' := by rw [hU'] at hu'; simpa using hu'
      subst e2
      have hu0 := (SystemState.getUntyped?_eq_some_iff st u U).mpr hU
      refine ⟨U, hu0, hSz, fun ch hc => ⟨hUn u U'' hU' ch hc, ?_⟩⟩
      rcases hch with e | e
      · rw [e] at hc; exact .inl ⟨ch, hc, rfl⟩
      · rw [e] at hc
        rcases (mem_childListAdopt hc).2 with hm | ⟨hr, c0, hc0, he⟩
        · exact .inl ⟨ch, hm, rfl⟩
        · refine .inr ⟨⟨U, hu0, (childListRecords_iff _ _).mp hr⟩, ?_⟩
          have := mem_retiredChildren hc0
          rw [he] at this
          exact (untypedRecordsChild_iff st _ _).mp this
  · cases hg : st'.getUntyped? x with
    | none => rfl
    | some X' => exact absurd ((SystemState.getUntyped?_eq_some_iff st' x X').mp hg) (hGone X')

theorem objId_ofNat_succ_sub_one (x : SeLe4n.ObjId) : SeLe4n.ObjId.ofNat (x.val + 1 - 1) = x := by
  simp [SeLe4n.ObjId.ofNat]

/-- WS-ZA ZA6.32: **clearing a line no capability's node is keeps the
capability invariants**: of the state it changes the tree's issued lines
alone, which no conjunct but the presence and tree-shape ones reads. -/
theorem capabilityInvariantBundle_withIrqLineCleared (st : SystemState) (l : Nat)
    (h : capabilityInvariantBundle st)
    (hN : ∀ r, ¬ SystemState.namesAt st.slotCapAt r (irqNodeId l)) :
    capabilityInvariantBundle { st with cdt := st.cdt.withIrqLineIssued l false } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, fun r hm => h2 r hm, h3, fun c cn hc => h4 c cn hc, h5, ?_,
      SystemState.CapTreeShape.linksAgree_withIrqLineIssued.mpr h7,
      SystemState.CapTreeShape.withIrqLineCleared h8 _ hN⟩
  · exact h1
  · exact h6

/-- WS-ZA ZA6.32: **the line retire of a node no capability names keeps the
capability invariants** (`deletedIRQHandler` after the handler's last
capability is deleted): it writes no object and, of the tree, the issued
lines alone, and the line it deactivates is one no capability's node is. -/
theorem retireIrqNode_preserves_capabilityInvariantBundle (st : SystemState) (target : Nat)
    (h : capabilityInvariantBundle st) (hNode : retireTargetsIrqNode target = true)
    (hNamed : ∀ r, ¬ SystemState.namesAt st.slotCapAt r (SeLe4n.ObjId.ofNat (target - 1))) :
    capabilityInvariantBundle (retireIrqNode st (SeLe4n.ObjId.ofNat (target - 1))) :=
  capabilityInvariantBundle_of_objects_and_cdt_eq
    (capabilityInvariantBundle_withIrqLineCleared st _ h
      (fun r => (retireTargetsIrqNode_irqNodeId hNode).symm ▸ hNamed r))
    (retireIrqNode_objects _ _) (retireIrqNode_cdt _ _)

/-- **What a nonzero retire word names**: the slot's capability names the
target (`Capability.namedObject`: by `.object`, as a reply capability's reply,
as a CNode-slot capability's CNode or as an ASID pool capability's pool
object), and the capability is final as the
store reads it (`SystemState.capIsFinal`). -/
theorem slotRetireTarget_names {st : SystemState} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    (hT : slotRetireTarget st cnode slot ≠ 0) :
    ∃ c, st.slotCapAt ⟨cnode, slot⟩ = some c ∧
      c.namedObject = some (SeLe4n.ObjId.ofNat (slotRetireTarget st cnode slot - 1)) ∧
      st.capIsFinal cnode slot = true := by
  unfold slotRetireTarget at hT ⊢
  cases hL : st.slotCapAt ⟨cnode, slot⟩ with
  | none => rw [hL] at hT; exact absurd rfl hT
  | some c =>
    rw [hL] at hT
    dsimp only at hT ⊢
    cases hTg : c.target with
    | object x =>
      rw [hTg] at hT
      dsimp only at hT ⊢
      split at hT
      · next hc =>
        rw [if_pos hc]
        simp only [Bool.and_eq_true] at hc
        exact ⟨c, rfl, by unfold Capability.namedObject; rw [hTg, objId_ofNat_succ_sub_one], hc.2⟩
      · exact absurd rfl hT
    | replyCap r =>
      rw [hTg] at hT
      dsimp only at hT ⊢
      split at hT
      · next hc =>
        rw [if_pos hc]
        simp only [Bool.and_eq_true] at hc
        exact ⟨c, rfl, by unfold Capability.namedObject; rw [hTg, objId_ofNat_succ_sub_one], hc.2⟩
      · exact absurd rfl hT
    | cnodeSlotWord _ =>
      rw [hTg] at hT
      dsimp only at hT ⊢
      split at hT
      · next hc =>
        rw [if_pos hc]
        simp only [Bool.and_eq_true] at hc
        exact ⟨c, rfl, by unfold Capability.namedObject; rw [hTg, objId_ofNat_succ_sub_one], hc.2⟩
      · exact absurd rfl hT
    | auditTrail _ => rw [hTg] at hT; exact absurd rfl hT
    | schedControl _ => rw [hTg] at hT; exact absurd rfl hT
    | irqControl _ => rw [hTg] at hT; exact absurd rfl hT
    | asidControl _ => rw [hTg] at hT; exact absurd rfl hT
    | asidPool _ =>
      rw [hTg] at hT
      dsimp only at hT ⊢
      split at hT
      · next hc =>
        rw [if_pos hc]
        simp only [Bool.and_eq_true] at hc
        exact ⟨c, rfl, by unfold Capability.namedObject; rw [hTg, objId_ofNat_succ_sub_one], hc.2⟩
      · exact absurd rfl hT
    | serviceRegistry _ => rw [hTg] at hT; exact absurd rfl hT
    | irqHandler l =>
      rw [hTg] at hT
      dsimp only at hT ⊢
      split at hT
      · next hc =>
        rw [if_pos hc]
        simp only [Bool.and_eq_true] at hc
        exact ⟨c, rfl, by unfold Capability.namedObject; rw [hTg, objId_ofNat_succ_sub_one], hc.2⟩
      · exact absurd rfl hT

/-- **What a nonzero retire word names, under the capability bundle**: the
target's final capability (`slotRetireTarget_names`, `capIsFinal_iff_capFinalSpec`). -/
theorem slotRetireTarget_spec {st : SystemState} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    (h : capabilityInvariantBundle st) (hT : slotRetireTarget st cnode slot ≠ 0) :
    ∃ c, st.slotCapAt ⟨cnode, slot⟩ = some c ∧
      c.namedObject = some (SeLe4n.ObjId.ofNat (slotRetireTarget st cnode slot - 1)) ∧
      st.capFinalSpec ⟨cnode, slot⟩ := by
  obtain ⟨c, hc, hn, hf⟩ := slotRetireTarget_names hT
  exact ⟨c, hc, hn, (capIsFinal_iff_capFinalSpec h ⟨cnode, slot⟩).mp hf⟩

/-- **The delete empties its slot and keeps every other slot and every untyped
record.** -/
theorem cspaceDeleteSlot_slots {addr : CSpaceAddr} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (h : cspaceDeleteSlot addr st = .ok ((), st')) :
    st'.slotCapAt addr = none ∧ (∀ r, r ≠ addr → st'.slotCapAt r = st.slotCapAt r) ∧
      st'.getUntyped? = st.getUntyped? := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  obtain ⟨o, -, -, hStore⟩ := cspaceDeleteSlotCore_ok hC
  have hInvC := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hStore
  have hF : SystemState.SlotTreeFrame { stC with cdt := stC.cdt.spliceNode addr }
      (spliceDeletedCdtNode stC addr) :=
    .of_linkReach (spliceDeletedCdtNode_reach stC addr) hInvC
  obtain ⟨hSelf, hOther⟩ := cspaceDeleteSlotCore_slotCapAt hObjInv hC
  have hUC : stC.getUntyped? = st.getUntyped? := cspaceDeleteSlotCore_getUntyped? hObjInv hC
  exact ⟨(hF.slotCapAt addr).trans hSelf, fun r hr => (hF.slotCapAt r).trans (hOther r hr),
    hF.untyped.trans hUC⟩

/-- **The finalisation keeps the capability invariants**: it writes threads,
endpoints, notifications, replies and scheduling contexts only, each keeping its
kind and slots, and no edge (`finaliseFinalObject_frame`). -/
theorem finaliseFinalObject_preserves_capabilityInvariantBundle (target : Nat) (st : SystemState)
    (h : capabilityInvariantBundle st) : capabilityInvariantBundle (finaliseFinalObject target st) :=
  have hFr := finaliseFinalObject_frame target st h.2.2.2.2.1
  capabilityInvariantBundle_of_kindPreservingUpToBindings h hFr.cdt hFr.invExt hFr.kind

/-- **The finalising delete keeps the capability invariants**: the delete keeps
them (`cspaceDeleteSlot_preserves_capabilityInvariantBundle`), the teardown
after it writes neither the tree nor any slot
(`finaliseDestroyedCapabilities_preserves_capabilityInvariantBundle`), the
finalisation writes threads, endpoints and notifications only, each keeping its
kind and slots (`finaliseFinalObject_frame`), and the
retire takes out an object whose final capability the delete destroyed, so no
slot names it any more, from the one untyped the recorder word read before the
delete names (`recorderWord_spec`). -/
theorem cspaceDeleteSlotFinalising_preserves_capabilityInvariantBundle
    (ec : Concurrency.CoreId) (addr : CSpaceAddr) (st st' : SystemState)
    (hInv : capabilityInvariantBundle st)
    (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    capabilityInvariantBundle st' := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  have h1 := cspaceDeleteSlot_preserves_capabilityInvariantBundle st st1 addr hInv hD
  have h2 := finaliseDestroyedCapabilities_preserves_capabilityInvariantBundle ec _ _ st1 st2 h1 hF
  obtain ⟨-, -, hC2, hU2, -⟩ := finaliseDestroyedCapabilities_slots ec _ _ st1 st2 h1.2.2.2.2.1 hF
  obtain ⟨hC1n, hC1, hU1⟩ := cspaceDeleteSlot_slots hInv.2.2.2.2.1 hD
  -- WS-ZA ZA6.32: no slot of the state after the delete names the target, whose
  -- final capability the delete destroyed.
  have hGoneNamed : slotRetireTarget st addr.cnode addr.slot ≠ 0 → ∀ r,
      ¬ SystemState.namesAt st2.slotCapAt r
        (SeLe4n.ObjId.ofNat (slotRetireTarget st addr.cnode addr.slot - 1)) := by
    intro hT r hr
    obtain ⟨c, hc, ht, hFin⟩ := slotRetireTarget_spec hInv hT
    have hAddr : SystemState.namesAt st.slotCapAt ⟨addr.cnode, addr.slot⟩
        (SeLe4n.ObjId.ofNat (slotRetireTarget st addr.cnode addr.slot - 1)) := ⟨c, hc, ht⟩
    rw [SystemState.namesAt_of_eq (hC2 r)] at hr
    by_cases hra : r = addr
    · subst hra
      obtain ⟨c', hc', -⟩ := hr
      rw [hC1n] at hc'; cases hc'
    · rw [SystemState.namesAt_of_eq (hC1 r hra)] at hr
      exact hFin _ hAddr r hra hr
  -- WS-ZA ZA6.32: an interrupt node's retire is its line's (`retireIrqNode`).
  rcases retireFinalisedObject_cases ec (slotRetireTarget st addr.cnode addr.slot)
      (slotRetireRecorder st addr.cnode addr.slot) st2 with ⟨hNode, hR⟩ | ⟨_, hR⟩
  · rw [hR]
    have hT : slotRetireTarget st addr.cnode addr.slot ≠ 0 := by
      intro h0; rw [h0] at hNode; cases hNode
    exact retireIrqNode_preserves_capabilityInvariantBundle st2 _ h2 hNode (hGoneNamed hT)
  rw [hR]
  -- The finalisation writes threads, endpoints and notifications only, each
  -- keeping its kind and slots (`FinaliseFrame`).
  -- The release of an endpoint's registration first (`releaseFinalRegistration`)
  -- writes one endpoint's `serviceRegistered` and the registry, which is one more such
  -- write (`finaliseReleased_frame`).
  have hFr := finaliseReleased_frame (slotRetireTarget st addr.cnode addr.slot) st2
    h2.2.2.2.2.1
  have h3 := capabilityInvariantBundle_of_kindPreservingUpToBindings h2 hFr.cdt hFr.invExt
    hFr.kind
  refine retireFinalObject_preserves_capabilityInvariantBundle ec _ _ _ h3
    (fun hT r hr => ?_) (fun hT => ?_)
  · obtain ⟨c, hc, ht, hFin⟩ := slotRetireTarget_spec hInv hT
    have hAddr : SystemState.namesAt st.slotCapAt ⟨addr.cnode, addr.slot⟩
        (SeLe4n.ObjId.ofNat (slotRetireTarget st addr.cnode addr.slot - 1)) := ⟨c, hc, ht⟩
    rw [SystemState.namesAt_of_eq (hFr.slotCapAt r), SystemState.namesAt_of_eq (hC2 r)] at hr
    by_cases hra : r = addr
    · subst hra
      obtain ⟨c', hc', -⟩ := hr
      rw [hC1n] at hc'; cases hc'
    · rw [SystemState.namesAt_of_eq (hC1 r hra)] at hr
      exact hFin _ hAddr r hra hr
  · have hU := hFr.getUntyped?.trans (hU2.trans hU1)
    obtain ⟨hS1, hS0⟩ := recorderWord_spec st
      (SeLe4n.ObjId.ofNat (slotRetireTarget st addr.cnode addr.slot - 1)) addr.cnode addr.slot
      hInv.2.2.2.2.1
    unfold slotRetireRecorder recorderFor
    rw [if_neg hT]
    refine ⟨fun hne => ?_, fun h0 w => ?_⟩
    · rw [untypedRecordsChild_congr hU]; exact hS1 hne
    · rw [untypedRecordsChild_congr hU]; exact hS0 h0 w

/-- **The finalising revocation keeps the capability invariants**: it is a run
of finalising deletes (`cspaceRevokeCdtFinalising_closed`). -/
theorem cspaceRevokeCdtFinalising_preserves_capabilityInvariantBundle
    (ec : Concurrency.CoreId) (addr : CSpaceAddr) (st st' : SystemState)
    (hInv : capabilityInvariantBundle st)
    (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    capabilityInvariantBundle st' :=
  cspaceRevokeCdtFinalising_closed capabilityInvariantBundle
    (fun c s s' hs hD => cspaceDeleteSlotFinalising_preserves_capabilityInvariantBundle ec c s s' hs hD)
    (fun d s hs => finaliseFinalObject_preserves_capabilityInvariantBundle d s hs)
    hInv h

/-- **The zombie delete keeps the capability invariants**: it is a chain of
finalising deletes and finalisations (`cspaceDeleteSlotZombie_closed`). -/
theorem cspaceDeleteSlotZombie_preserves_capabilityInvariantBundle
    (ec : Concurrency.CoreId) (addr : CSpaceAddr) (st st' : SystemState)
    (hInv : capabilityInvariantBundle st)
    (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    capabilityInvariantBundle st' :=
  cspaceDeleteSlotZombie_closed capabilityInvariantBundle
    (fun c s s' hs hD => cspaceDeleteSlotFinalising_preserves_capabilityInvariantBundle ec c s s' hs hD)
    (fun d s hs => finaliseFinalObject_preserves_capabilityInvariantBundle d s hs)
    hInv h

-- ============================================================================
-- §3  The revocation's links, read
-- ============================================================================

/-- A slot's link, read as the loop reads it: its two words, decoded. -/
theorem slotLinkAt_eq_decodeLink (st : SystemState) (o : SeLe4n.ObjId) (s : SeLe4n.Slot)
    (f : LinkField) :
    st.slotLinkAt ⟨o, s⟩ f = decodeLink (st.slotLinkNodeWord o s f) (st.slotLinkSlotWord o s f) := by
  unfold SystemState.slotLinkAt SystemState.slotLinkNodeWord SystemState.slotLinkSlotWord
    SystemState.getObject?
  cases st.objects[o]? with
  | none => simp [decodeLink]
  | some ob => exact KernelObject.linkAt_eq_decode ob s f

end SeLe4n.Kernel
