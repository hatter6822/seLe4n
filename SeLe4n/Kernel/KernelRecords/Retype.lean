-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.KernelRecords.SetSpace
import SeLe4n.Kernel.MappingRecordStage.Retype

/-!
# The carve keeps the records

WS-ZA ZA6.37.  A carve writes its untyped's watermark, stores its child at an
id no object held, sets the authority capability's free index, scrubs the
child's memory, inserts the child's capability and records the derivation
edge.  Only the child's store adds an object: a carved thread is unlinked from
every reply-waiter queue and carries no fault (`ReplyViews.consistent_of_added`),
and a carved address space holds no ASID until an `ASIDPool_Assign` names it,
and no translation (`teardownWellFormed_storeFreshRoot`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The queues stay consistent when an unlinked view is added** at a slot that
held none: no queue reaches it and no waiter names it, since its server would
have needed a view. -/
theorem ReplyViews.consistent_of_added {V V' : ReplyViews}
    (h : ∀ k, V' k = V k ∨ (V k = none ∧ V' k = some ReplyView.idle))
    (hc : V.consistent) : V'.consistent := by
  have hBack : ∀ k v, V k = some v → V' k = some v := fun k v hv => by
    rcases h k with e | ⟨hn, -⟩
    · rw [e]; exact hv
    · rw [hn] at hv; cases hv
  have hWait : ∀ w s, V'.waiterOf w s ↔ V.waiterOf w s := fun w s => by
    refine ⟨fun ⟨v, hv, hs⟩ => ?_, fun ⟨v, hv, hs⟩ => ⟨v, hBack _ _ hv, hs⟩⟩
    rcases h w.toObjId with e | ⟨-, hi⟩
    · exact ⟨v, e ▸ hv, hs⟩
    · rw [hi] at hv; cases hv; cases hs
  have hChain : ∀ (l : List ThreadId) (p c : Option ThreadId), V.chain p c l → V'.chain p c l := by
    intro l
    induction l with
    | nil => intro p c hc'; exact hc'
    | cons w l ih =>
      intro p c hc'
      obtain ⟨hcur, v, hv, hp, hrest⟩ := hc'
      exact ⟨hcur, v, hBack _ _ hv, hp, ih _ _ hrest⟩
  refine ⟨fun s vs hs => ?_, fun w vw s hw hs => ?_, fun w vw hw hn => ?_, fun w vw hw => ?_⟩
  · rcases h s.toObjId with e | ⟨hn, hi⟩
    · obtain ⟨l, hCh, hLen, hNd, hMem⟩ := hc.1 s vs (e ▸ hs)
      exact ⟨l, hChain l _ _ hCh, hLen, hNd, fun w => (hMem w).trans (hWait w s).symm⟩
    · rw [hi] at hs; cases hs
      refine ⟨[], rfl, rfl, List.nodup_nil, fun w => ⟨fun hm => absurd hm List.not_mem_nil, ?_⟩⟩
      intro hW
      obtain ⟨v, hv, hsv⟩ := (hWait w s).mp hW
      obtain ⟨vs, hvs⟩ := hc.2.1 w v s hv hsv
      rw [hn] at hvs; cases hvs
  · rcases h w.toObjId with e | ⟨-, hi⟩
    · obtain ⟨vs, hvs⟩ := hc.2.1 w vw s (e ▸ hw) hs
      exact ⟨vs, hBack _ _ hvs⟩
    · rw [hi] at hw; cases hw; cases hs
  · rcases h w.toObjId with e | ⟨-, hi⟩
    · exact hc.2.2.1 w vw (e ▸ hw) hn
    · rw [hi] at hw; cases hw; exact ⟨rfl, rfl⟩
  · rcases h w.toObjId with e | ⟨-, hi⟩
    · exact hc.2.2.2 w vw (e ▸ hw)
    · rw [hi] at hw; cases hw; intro hs; cases hs

/-- **A new unassigned address space stored at an id no object held, with no
translation, keeps the state well formed.**  A carved root holds no ASID
(`ASID.invalid`) until an `ASIDPool_Assign` names it, so the store leaves the
ASID lookup as it is (`storeObject_asidLookup`), and the unassigned root holds
no mapping epochs and no tables. -/
theorem teardownWellFormed_storeFreshRoot {st st' : SystemState} {k : SeLe4n.ObjId}
    {r : VSpaceRoot} (hT : teardownWellFormed st) (hNone : st.objects[k]? = none)
    (hUnassigned : r.asid = SeLe4n.ASID.invalid)
    (hEmpty : ∀ v : SeLe4n.VAddr, r.mappings[v]? = none)
    (hEpochs : ∀ v : SeLe4n.VAddr, r.mappingEpochs[v]? = none)
    (hTables : r.tables = [])
    (hWF : r.mappings.invExtK ∧ r.mappingEpochs.invExtK)
    (hS : storeObject k (.vspaceRoot r) st = .ok ((), st')) : teardownWellFormed st' := by
  obtain ⟨hI, hB⟩ := hT
  have hEq : st'.objects[k]? = some (.vspaceRoot r) := storeObject_objects_eq st st' _ _ hI hS
  have hNe : ∀ oid, oid ≠ k → st'.objects[oid]? = st.objects[oid]? :=
    fun oid h => storeObject_objects_ne st st' k oid _ h hI hS
  have hA : st'.asidLookup = st.asidLookup :=
    storeObject_asidLookup hS hI (SystemState.asidPoolAt?_of_none hNone)
  have hBack : ∀ (oid : SeLe4n.ObjId) (q : VSpaceRoot), st'.objects[oid]? = some (.vspaceRoot q) →
      (oid = k ∧ q = r) ∨ (oid ≠ k ∧ st.objects[oid]? = some (.vspaceRoot q)) := fun oid q h => by
    by_cases hk : oid = k
    · subst hk; rw [hEq] at h; cases h; exact .inl ⟨rfl, rfl⟩
    · rw [hNe oid hk] at h; exact .inr ⟨hk, h⟩
  have hMapBack : ∀ (oid : SeLe4n.ObjId) (q : VSpaceRoot) (v : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions),
      st'.objects[oid]? = some (.vspaceRoot q) → q.mappings[v]? = some e →
        st.objects[oid]? = some (.vspaceRoot q) := fun oid q v e h hm => by
    rcases hBack oid q h with ⟨-, rfl⟩ | ⟨-, h0⟩
    · rw [hEmpty v] at hm; cases hm
    · exact h0
  refine ⟨storeObject_preserves_objects_invExt st st' _ _ hI hS, ?_⟩
  unfold Architecture.vspaceInvariantBundle Architecture.vspaceAsidRootsUnique
    Architecture.vspaceRootNonOverlap Architecture.asidBindingsConsistent
    Architecture.wxExclusiveInvariant Architecture.boundedAddressTranslation
    Architecture.vspaceCrossAsidIsolation Architecture.canonicalAddressInvariant
    Architecture.vspaceMappingsWellFormed at hB ⊢
  obtain ⟨-, -, ⟨c3a, -, c3c⟩, c4, c5, -, c7, c8⟩ := hB
  refine ⟨Architecture.vspaceAsidRootsUnique_holds _,
    fun o q _ => VSpaceRoot.noVirtualOverlap_trivial q, ⟨?_, SystemState.asidLookup_invalid _, ?_⟩,
    ?_, ?_, Architecture.vspaceCrossAsidIsolation_holds _, ?_, ?_⟩
  · intro a o hL
    rw [hA] at hL
    obtain ⟨q, hq, hqa⟩ := c3a a o hL
    have hok : o ≠ k := fun e => by rw [e, hNone] at hq; cases hq
    exact ⟨q, (hNe o hok).trans hq, hqa⟩
  · intro o q h hv
    rcases hBack o q h with ⟨rfl, rfl⟩ | ⟨-, h0⟩
    · exact ⟨hEpochs, hTables⟩
    · exact c3c o q h0 hv
  · intro o q v p pm h hm; exact c4 o q v p pm (hMapBack o q v _ h hm) hm
  · intro o q v p pm h hm; exact c5 o q v p pm (hMapBack o q v _ h hm) hm
  · intro o q v p pm h hm; exact c7 o q v p pm (hMapBack o q v _ h hm) hm
  · intro o q h
    rcases hBack o q h with ⟨-, rfl⟩ | ⟨-, h0⟩
    · exact hWF
    · exact c8 o q h0

/-- **A pool that binds no ASID, stored at an id that held no pool, binds
nothing**: the table is kept and every other pool object with it, and the one
pool object added binds no entry, so every ASID is bound as before (seL4: a
pool carved by MakePool binds no ASID until an assign). -/
theorem SystemState.asidLookup_of_emptyPoolStored {st st' : SystemState} {k : SeLe4n.ObjId}
    (hT : st'.asidPools = st.asidPools)
    (hP : ∀ oid, oid ≠ k → st'.asidPoolAt? oid = st.asidPoolAt? oid)
    (hOld : st.asidPoolAt? k = none)
    (hNew : ∀ p, st'.asidPoolAt? k = some p → ∀ a, p.entries.root? a = none) :
    st'.asidLookup = st.asidLookup := by
  funext a
  unfold SystemState.asidLookup
  split
  · rfl
  unfold SystemState.asidPoolView
  rw [hT]
  cases st.asidPools.poolAt? a.poolSlot with
  | none => rfl
  | some o =>
    dsimp only
    by_cases ho : o = k
    · subst ho
      rw [hOld]
      cases hp : st'.asidPoolAt? o with
      | none => rfl
      | some p =>
        dsimp only
        by_cases hs : p.slot = a.poolSlot
        · rw [if_pos hs]; exact hNew p hp a
        · rw [if_neg hs]
    · rw [hP o ho]

namespace RecordsStage

/-- **An object stored at an id no object held**: a thread unlinked and
carrying no fault, an unassigned address space with no translation, a pool
that binds no ASID, or an object no record reads. -/
theorem storeFresh {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hNone : st.objects[k]? = none)
    (hTcb : ∀ t, o = .tcb t → t.replyView = ReplyView.idle ∧ t.pendingFault = none)
    (hRoot : ∀ r, o = .vspaceRoot r → r.asid = SeLe4n.ASID.invalid ∧
      (∀ v : SeLe4n.VAddr, r.mappings[v]? = none) ∧ (∀ v : SeLe4n.VAddr, r.mappingEpochs[v]? = none) ∧
      r.tables = [] ∧ r.mappings.invExtK ∧ r.mappingEpochs.invExtK)
    (hPool : ∀ p, o = .asidPool p → ∀ a, p.entries.root? a = none)
    (hS : storeObject k o st = .ok ((), st')) : RecordsStage st st' := by
  intro hK
  have hI := KernelRecords.objects_invExt hK
  have hEq : st'.objects[k]? = some o := storeObject_objects_eq st st' _ _ hI hS
  have hNe : ∀ oid, oid ≠ k → st'.objects[oid]? = st.objects[oid]? :=
    fun oid h => storeObject_objects_ne st st' k oid _ h hI hS
  have hT' : teardownWellFormed st' := by
    by_cases hR : ∃ r, o = .vspaceRoot r
    · obtain ⟨r, rfl⟩ := hR
      obtain ⟨hV, hM, hE, hTb, hW1, hW2⟩ := hRoot r rfl
      exact teardownWellFormed_storeFreshRoot hK.1 hNone hV hM hE hTb ⟨hW1, hW2⟩ hS
    · have hNR : ∀ r, o ≠ .vspaceRoot r := fun r e => hR ⟨r, e⟩
      refine teardownWellFormed_of_roots_eq (storeObject_preserves_objects_invExt _ _ _ _ hI hS)
        ?_ (fun oid r => ?_) hK.1
      · refine SystemState.asidLookup_of_emptyPoolStored (storeObject_asidPools hS)
          (fun oid h => by unfold SystemState.asidPoolAt?; rw [hNe oid h])
          (SystemState.asidPoolAt?_of_none hNone) (fun p hp a => ?_)
        unfold SystemState.asidPoolAt? at hp
        rw [hEq] at hp
        cases o with
        | asidPool q => cases hp; exact hPool _ rfl a
        | _ => cases hp
      · by_cases hk : oid = k
        · subst hk
          rw [hEq, hNone]
          exact ⟨fun e => absurd (Option.some.inj e) (hNR r), fun e => by cases e⟩
        · rw [hNe oid hk]
  have hRV : ∀ x, st'.replyViews x = st.replyViews x ∨
      (st.replyViews x = none ∧ st'.replyViews x = some ReplyView.idle) := fun x => by
    by_cases hk : x = k
    · subst hk
      unfold SystemState.replyViews SystemState.getObject?
      rw [hEq, hNone]
      cases o with
      | tcb t => exact .inr ⟨rfl, by rw [objReplyView_tcb, (hTcb t rfl).1]⟩
      | _ => exact .inl rfl
    · left
      unfold SystemState.replyViews SystemState.getObject?
      rw [hNe x hk]
  refine ⟨hT', ReplyViews.consistent_of_added hRV hK.2.1, ?_,
    hK.2.2.2.of_eq (by rw [storeObject_machine_eq st st' _ _ hS])⟩
  refine FaultsStayParked.preserves (fun t tcb' hT hF H => ?_) hK.2.2.1
  have hO := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  by_cases hk : t.toObjId = k
  · rw [hk, hEq] at hO
    cases hO
    rw [(hTcb tcb' rfl).2] at hF; cases hF
  · rw [hNe _ hk] at hO
    exact H tcb' ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hO) hF

end RecordsStage

namespace RecordsStage

/-- **The carve keeps the records**: the watermark, the fresh child, the free
index, the scrub, the capability insert and the derivation edge. -/
theorem untypedRetypeObject {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState}
    (hIdFresh : carveIdFresh st src childId)
    (h : _root_.SeLe4n.Kernel.untypedRetypeObject src childId dst req st = .ok ((), st')) :
    RecordsStage st st' := by
  intro hK
  have hInv := KernelRecords.objects_invExt hK
  obtain ⟨utCap, untypedId, ut, st1, st2, _, _, _, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hIdFresh h
  have hFresh := untypedStage_childId_fresh src untypedId childId _ _ st st1 hRt
  obtain ⟨ut₀, ut', cap, stUt, _, stCh, cn, hUt, _, _, _, _, _, _, hLk, _, _, hStUt, hStCh, hOCh,
    hStIdx⟩ := untypedStage_ok_stores st st1 src untypedId childId _ _ hInv hRt
  have hNe : childId ≠ untypedId := by
    intro h; rw [h, hUt] at hFresh; simp at hFresh
  have hChildNone : stUt.objects[childId]? = none := by
    rw [storeObject_objects_ne _ _ _ _ _ hNe hInv hStUt]
    cases h : st.objects[childId]? with
    | none => rfl
    | some _ => rw [h] at hFresh; simp at hFresh
  have k1 := (RecordsFrame.storeObject hInv hStUt (by rw [hUt]; rfl)).preserves hK
  have k2 := storeFresh (hS := hStCh) hChildNone
    (fun t ht => by
      cases req <;> simp only [CarveRequest.object, KernelObject.tcb.injEq, reduceCtorEq] at ht
      subst ht; exact ⟨rfl, rfl⟩)
    (fun r hr => by
      cases req <;> simp only [CarveRequest.object, KernelObject.vspaceRoot.injEq,
        reduceCtorEq] at hr
      subst hr
      refine ⟨rfl, fun v => ?_, fun v => ?_, rfl, RobinHood.RHTable.empty_invExtK 16 (by omega),
        RobinHood.RHTable.empty_invExtK 16 (by omega)⟩ <;>
      simp only [untypedNextVSpaceRoot, RHTable_getElem?_eq_get?] <;>
      exact RobinHood.RHTable.getElem?_empty _ _ v)
    (fun p hp a => by
      cases req <;> simp only [CarveRequest.object, KernelObject.asidPool.injEq,
        reduceCtorEq] at hp
      subst hp; exact AsidPoolEntries.root?_fresh a) k1
  have k3 := (RecordsFrame.storeObject (KernelRecords.objects_invExt k2) hStIdx (by rw [hOCh]; rfl)).preserves k2
  have k4 := (RecordsFrame.of_objects_eq (KernelRecords.objects_invExt k3)
    (CarveRequest.scrub_objects st1 ut _ req) (CarveRequest.scrub_asidPools st1 ut _ req)
    (CarveRequest.scrub_physicalAddressWidth st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))
      req)).preserves k3
  have k5 := (RecordsFrame.cspaceInsertSlot (KernelRecords.objects_invExt k4) hIns).preserves k4
  exact (RecordsFrame.cdtAddChild st2 _ _ _ (KernelRecords.objects_invExt k5)).preserves k5

/-- The live `.untypedRetype` arm: the carve. -/
theorem untypedRetypeFromCap {tid : SeLe4n.ThreadId} {ec : Concurrency.CoreId}
    {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr}
    {args? : Except KernelError SeLe4n.Kernel.Architecture.SyscallArgDecode.UntypedRetypeArgs}
    {st st' : SystemState}
    (hReady : st.retypeReady)
    (h : _root_.SeLe4n.Kernel.untypedRetypeFromCap tid ec srcAddr root? args? st = .ok ((), st')) :
    RecordsStage st st' :=
  (untypedRetypeFromCap_chain hReady h).rel (P := fun _ => True) RecordsStage.refl
    (fun h1 h2 => h1.trans h2) (fun _ _ _ => trivial)
    (fun _ hF hC => untypedRetypeObject hF hC)
    (fun {s} _ _ => RecordsStage.refl s) trivial

/-- WS-SX SX53.2 part 6, part 8: **the MakePool**: its carve of the pool object
is a retype window's, whose every carve carries the records, as the
`.untypedRetype` arm's do; then a fresh pool named in a free slot of the table,
which binds no ASID (`SystemState.asidLookup_of_freshPoolMade`) and writes no
object. -/
theorem asidControlMakePool {parent : CSpaceAddr} {rootCap? : Option Capability}
    {index : SeLe4n.CPtr} {depth : Nat} {st st' : SystemState} (hReady : st.retypeReady)
    (h : Architecture.asidControlMakePool parent rootCap? index depth st = .ok ((), st')) :
    RecordsStage st st' := by
  obtain ⟨-, -, -, dst, k, -, -, -, -, -, -, -, -, -, -, hFree, hW, rfl⟩ :=
    Architecture.asidControlMakePool_ok_decompose h
  obtain ⟨hT, -, hMade, -⟩ := Architecture.asidPoolWindow_poolMade hReady hW
  have hLk := SystemState.asidLookup_of_freshPoolMade
    (st' := Architecture.withAsidPoolMade (untypedRetypeWindowResult parent dst (.asidPool k) 1 st)
      k (Architecture.asidControlPoolObjId st parent))
    (by rw [hT]; exact hFree) rfl rfl hMade
  refine RecordsStage.trans
    ((untypedRetypeWindowResult_steps hReady hW).rel (P := fun _ => True) RecordsStage.refl
      (fun h1 h2 => RecordsStage.trans h1 h2) (fun _ _ _ => trivial)
      (fun _ hF hC => untypedRetypeObject hF hC)
      (fun {s} _ _ => RecordsStage.refl s) trivial) fun hK =>
    ⟨teardownWellFormed_of_rootViews_lookup hK.1.1 hLk (fun _ => rfl) hK.1,
      hK.2.1, hK.2.2.1, hK.2.2.2⟩

end RecordsStage

end SeLe4n.Kernel
