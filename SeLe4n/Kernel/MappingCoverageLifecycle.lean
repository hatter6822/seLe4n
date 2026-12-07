-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.MappingCoveragePreservation
import SeLe4n.Kernel.Capability.FrameFinalise

/-!
# The retype and the delete keep every mapping's tables

WS-SX SX53.3 part 3.2: the carve and the finalising delete keep
`Architecture.mappingsCovered` and `Architecture.tableRefsRecorded`.  A carve
stores its child at an id no object held: a root with no translation and no
slot, or a table no slot names; its other writes are CNodes, the untyped and
link words.  The delete's finalisation is covered already
(`finaliseDestroyedCapabilities_preserves_mappingsCovered`); its retire erases
the destroyed object, and a page table only through its own final capability
(`slotRetireTarget_pageTable`), which the finalisation has detached from its
root, so no slot names the table it erases.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

/-- **A store over no page table, of no root with a slot, keeps every slot
recorded.** -/
theorem tableRefsRecorded_store {st st' : SystemState} {oid : SeLe4n.ObjId} {obj : KernelObject}
    (hInv : tableRefsRecorded st) (hObjInv : st.objects.invExt)
    (hOld : ∀ pt, st.objects[oid]? ≠ some (.pageTable pt))
    (hObj : ∀ r, obj = .vspaceRoot r → r.tables = [])
    (hStore : storeObject oid obj st = .ok ((), st')) : tableRefsRecorded st' := by
  intro r R s hr hs
  by_cases hEq : r = oid
  · subst hEq
    rw [storeObject_objects_eq _ _ _ _ hObjInv hStore] at hr
    rw [hObj R (Option.some.inj hr)] at hs
    cases hs
  · rw [storeObject_objects_ne _ _ _ _ _ hEq hObjInv hStore] at hr
    obtain ⟨pt, hpt, hi⟩ := hInv r R s hr hs
    have hNe : s.table ≠ oid := fun e => hOld pt (e ▸ hpt)
    exact ⟨pt, by rw [storeObject_objects_ne _ _ _ _ _ hNe hObjInv hStore]; exact hpt, hi⟩

/-- **Objects agreeing off the derivation links hold the same roots and page
tables**, so both facts carry across. -/
theorem coverage_of_agree {st st' : SystemState}
    (h : SystemState.objectsAgreeOffDerivationLinks st' st) :
    (mappingsCovered st → mappingsCovered st') ∧
      (tableRefsRecorded st → tableRefsRecorded st') := by
  have hPT : ∀ (oid : SeLe4n.ObjId) (pt : PageTableObject),
      st.objects[oid]? = some (.pageTable pt) → st'.objects[oid]? = some (.pageTable pt) := by
    intro oid pt hp
    rcases h oid with hE | ⟨cn, cn', h1, h2, -⟩ | ⟨t, t', h1, h2, -⟩
    · rw [hE]; exact hp
    · first | (rw [h1] at hp; cases hp) | (rw [h2] at hp; cases hp)
    · first | (rw [h1] at hp; cases hp) | (rw [h2] at hp; cases hp)
  have hR := fun oid r => (vspaceRoot_iff_of_agree h oid r).1
  exact ⟨fun hC => mappingsCovered_of_frame hC hR,
    fun hT => tableRefsRecorded_of_frame hT hR hPT⟩

/-- **A store over no page table, of no root with a translation or a slot,
keeps both facts.** -/
theorem coverage_store {st st' : SystemState} {oid : SeLe4n.ObjId} {obj : KernelObject}
    (hObjInv : st.objects.invExt)
    (hOld : ∀ pt, st.objects[oid]? ≠ some (.pageTable pt))
    (hObj : ∀ r, obj = .vspaceRoot r → r.tables = [] ∧ ∀ v : SeLe4n.VAddr, r.mappings[v]? = none)
    (hStore : storeObject oid obj st = .ok ((), st')) :
    (mappingsCovered st → mappingsCovered st') ∧
      (tableRefsRecorded st → tableRefsRecorded st') :=
  ⟨fun hC => mappingsCovered_store hC hObjInv
    (fun r hr _ v e hv => by rw [(hObj r hr).2 v] at hv; cases hv) hStore,
   fun hT => tableRefsRecorded_store hT hObjInv hOld (fun r hr => (hObj r hr).1) hStore⟩

/-- **The carve keeps every mapping's tables and every slot's record**: its
untyped's watermark, its child at an id no object held (a root with no
translation and no slot, or an object no slot names), the free index and the
capability insert in CNodes, the scrub of memory alone, and the derivation
edge's link words. -/
theorem untypedRetypeObject_preserves_coverage {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState} (hInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (h : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    (mappingsCovered st → mappingsCovered st') ∧
      (tableRefsRecorded st → tableRefsRecorded st') := by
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
  have hInvUt := storeObject_preserves_objects_invExt _ _ _ _ hInv hStUt
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hInvUt hStCh
  have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInvCh hStIdx
  have k1 := coverage_store hInv (fun pt e => by rw [hUt] at e; cases e)
    (fun r hr => by cases hr) hStUt
  have k2 := coverage_store hInvUt (fun pt e => by rw [hChildNone] at e; cases e)
    (fun r hr => by
      cases req <;> simp only [CarveRequest.object, KernelObject.vspaceRoot.injEq,
        reduceCtorEq] at hr
      subst hr
      refine ⟨rfl, fun v => ?_⟩
      simp only [untypedNextVSpaceRoot, RHTable_getElem?_eq_get?]
      exact RobinHood.RHTable.getElem?_empty _ _ v) hStCh
  have k3 := coverage_store hInvCh (fun pt e => by rw [hOCh] at e; cases e)
    (fun r hr => by cases hr) hStIdx
  have hZ := CarveRequest.scrub_objects st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap)) req
  have hInvZ : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).objects.invExt := by
    rw [hZ]; exact hInv1
  obtain ⟨cnI, hCn, _, _, hS⟩ := cspaceInsertSlot_ok_decompose _ _ dst _ hIns
  have hCnO := (SystemState.getCNode?_eq_some_iff _ _ cnI).mp hCn
  have k4 := coverage_store hInvZ (fun pt e => by rw [hCnO] at e; cases e)
    (fun r hr => by cases hr) hS
  have hInv2 := storeObject_preserves_objects_invExt _ _ _ _ hInvZ hS
  have k5 := coverage_of_agree (SystemState.cdtAddChild_agreeObjects hInv2 src dst .retype).1
  have kZ : (mappingsCovered st1 → mappingsCovered
        (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap)))) ∧
      (tableRefsRecorded st1 → tableRefsRecorded
        (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap)))) := by
    unfold mappingsCovered tableRefsRecorded; rw [hZ]; exact ⟨id, id⟩
  exact ⟨fun hC => k5.1 (k4.1 (kZ.1 (k3.1 (k2.1 (k1.1 hC))))),
    fun hT => k5.2 (k4.2 (kZ.2 (k3.2 (k2.2 (k1.2 hT)))))⟩

/-- **The live `.untypedRetype` arm keeps every mapping's tables.** -/
theorem untypedRetypeFromCap_preserves_mappingsCovered {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr}
    {args? : Except KernelError SeLe4n.Kernel.Architecture.SyscallArgDecode.UntypedRetypeArgs}
    {st st' : SystemState} (hReady : st.retypeReady) (hInv : st.objects.invExt)
    (hC : mappingsCovered st)
    (h : untypedRetypeFromCap tid ec srcAddr root? args? st = .ok ((), st')) :
    mappingsCovered st' :=
  ((untypedRetypeFromCap_chain hReady h).preserves
    (P := fun s => s.objects.invExt ∧ mappingsCovered s)
    (fun hP hF hS => ⟨untypedRetypeObject_preserves_objects_invExt hP.1 hF hS,
      (untypedRetypeObject_preserves_coverage hP.1 hF hS).1 hP.2⟩)
    (fun _ hP => hP) ⟨hInv, hC⟩).2

/-- **The live `.untypedRetype` arm keeps every slot's table recorded.** -/
theorem untypedRetypeFromCap_preserves_tableRefsRecorded {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr}
    {args? : Except KernelError SeLe4n.Kernel.Architecture.SyscallArgDecode.UntypedRetypeArgs}
    {st st' : SystemState} (hReady : st.retypeReady) (hInv : st.objects.invExt)
    (hT : tableRefsRecorded st)
    (h : untypedRetypeFromCap tid ec srcAddr root? args? st = .ok ((), st')) :
    tableRefsRecorded st' :=
  ((untypedRetypeFromCap_chain hReady h).preserves
    (P := fun s => s.objects.invExt ∧ tableRefsRecorded s)
    (fun hP hF hS => ⟨untypedRetypeObject_preserves_objects_invExt hP.1 hF hS,
      (untypedRetypeObject_preserves_coverage hP.1 hF hS).2 hP.2⟩)
    (fun _ hP => hP) ⟨hInv, hT⟩).2

/-- **A named table installed live in its root is an orphan.** -/
theorem pageTablesOrphaned_complete {named : List SeLe4n.ObjId} {s : SystemState}
    {x : SeLe4n.ObjId} {p : PageTableObject} {inst : PageTableInstall} (hx : x ∈ named)
    (hp : s.getPageTable? x = some p) (hi : p.installedIn = some inst)
    (hL : Architecture.pageTableInstallLive s x = true) :
    ∃ q ∈ pageTablesOrphaned named s, q.1 = x := by
  unfold pageTablesOrphaned
  suffices hS : ∀ (l : List SeLe4n.ObjId) (acc : List (SeLe4n.ObjId × PageTableInstall)),
      (x ∈ l ∨ ∃ q ∈ acc, q.1 = x) →
      ∃ q ∈ l.foldl (fun acc id =>
        if acc.any (·.1 == id) then acc
        else
          match s.getPageTable? id with
          | some p =>
            match p.installedIn with
            | some inst => if Architecture.pageTableInstallLive s id then (id, inst) :: acc else acc
            | none => acc
          | none => acc) acc, q.1 = x from hS named [] (.inl hx)
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons id rest ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    by_cases hId : id = x
    · subst hId
      right
      split
      · next hA =>
        obtain ⟨q, hq, hq1⟩ := List.any_eq_true.mp hA
        exact ⟨q, hq, beq_iff_eq.mp hq1⟩
      · rw [hp]; simp only [hi]
        exact ⟨_, List.mem_cons_self, rfl⟩
    · rcases h with h | ⟨q, hq, hq1⟩
      · rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hId
        · exact .inl h
      · right
        refine ⟨q, ?_, hq1⟩
        split
        · exact hq
        · split
          · split
            · split
              · exact List.mem_cons_of_mem _ hq
              · exact hq
            · exact hq
          · exact hq

/-- **A table the finalisation names is named by no slot after it**: a slot
naming it was the slot its record names, so the table was installed live and is
an orphan (`pageTablesOrphaned_complete`), and the detach took that slot out of
its root, which the unmap pass after it only shrinks (seL4's `finaliseCap` on a
mapped page-table capability runs `unmapPageTable`). -/
theorem finaliseDestroyedCapabilities_unnames (ec : Concurrency.CoreId)
    {named : List SeLe4n.ObjId} {pages : List MappedPage} {st st' : SystemState}
    (hW : teardownWellFormed st) (hT : tableRefsRecorded st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st'))
    {x : SeLe4n.ObjId} (hx : x ∈ named) :
    ∀ (r : SeLe4n.ObjId) (R' : VSpaceRoot) (s : PageTableSlot),
      st'.objects[r]? = some (.vspaceRoot R') → s ∈ R'.tables → s.table ≠ x := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  intro r R' s hR' hs hEq
  unfold finaliseDestroyedCapabilitiesState at hR'
  obtain ⟨hW1, hS1, hD1⟩ := detachPageTablesState_wellFormed (pageTablesOrphaned named st) st hW
  obtain ⟨-, hSF, -⟩ := unmapLivePagesState_clears ec
    (pages ++ orphanedTableMappings st (pageTablesOrphaned named st)) _ hW1
  obtain ⟨R1, hR1, -, -, -, hT1, -⟩ := hSF r R' hR'
  obtain ⟨R, hR, -, -, -, hT0, -⟩ := hS1 r R1 hR1
  have hs0 := hT0 s (hT1 s hs)
  obtain ⟨pt, hpt, hi⟩ := hT r R s hR hs0
  have hSlot : (⟨r, s.level, s.index⟩ : PageTableInstall).slotFor x = s := by
    cases s; simp only [PageTableInstall.slotFor] at hEq ⊢; rw [hEq]
  have hpt' : st.getPageTable? x = some pt := by
    rw [SystemState.getPageTable?_eq_some_iff, ← hEq]; exact hpt
  have hLive : Architecture.pageTableInstallLive st x = true := by
    unfold Architecture.pageTableInstallLive
    rw [hpt']
    simp only [hi]
    rw [(SystemState.getVSpaceRoot?_eq_some_iff st r R).2 hR, hSlot]
    simp [hs0]
  obtain ⟨q, hq, hq1⟩ := pageTablesOrphaned_complete hx hpt' hi hLive
  obtain ⟨-, pt', hpt'', hi'⟩ := mem_pageTablesOrphaned hq
  rw [hq1, hpt'] at hpt''
  cases hpt''
  rw [hi] at hi'
  cases q with
  | mk q1 q2 =>
  simp only at hq1 hi'
  subst hq1
  cases hi'
  exact ((hD1 _ hq R1 hR1).1 s (hT1 s hs)).1 hSlot.symm

/-- A page table is no object a finalisation writes. -/
theorem not_finaliseWritableAny_pageTable (pt : PageTableObject) :
    ¬ finaliseWritableAny (.pageTable pt) := by
  simp [finaliseWritableAny, finaliseWritable, KernelObject.objectType]

/-- **The retire keeps every mapping's tables**: an interrupt node's retire
writes no object, the release and the finalisation write no root, and the
object retire keeps every root it does not erase. -/
theorem retireFinalisedObject_preserves_mappingsCovered (ec : Concurrency.CoreId)
    (target recorder : Nat) (st : SystemState) (hInv : st.objects.invExt)
    (hC : mappingsCovered st) : mappingsCovered (retireFinalisedObject ec target recorder st) := by
  rcases retireFinalisedObject_cases ec target recorder st with ⟨-, hR⟩ | ⟨-, hR⟩ <;> rw [hR]
  · unfold mappingsCovered at hC ⊢
    rw [retireIrqNode_objects]; exact hC
  have hFr := finaliseReleased_frame target st hInv
  generalize finaliseFinalObject target (releaseFinalRegistration target st) = sf at hFr ⊢
  exact mappingsCovered_of_frame hC fun oid R h =>
    (hFr.write.roots_iff oid R).1 (retireFinalObject_back ec target recorder sf hFr.invExt h
      (fun _ e => KernelObject.noConfusion e))

/-- **The retire keeps both facts when no slot names what it retires**: an
interrupt node's retire writes no object; the release and the finalisation
write no root and no page table; the object retire keeps every root it does not
erase, and erases a page table only at its target. -/
theorem retireFinalisedObject_preserves_coverage (ec : Concurrency.CoreId) (target recorder : Nat)
    (st : SystemState) (hInv : st.objects.invExt)
    (hX : retireTargetsIrqNode target = false → target ≠ 0 →
      ∀ (r : SeLe4n.ObjId) (R : VSpaceRoot) (s : PageTableSlot),
        st.objects[r]? = some (.vspaceRoot R) → s ∈ R.tables →
        s.table ≠ SeLe4n.ObjId.ofNat (target - 1)) :
    (mappingsCovered st → mappingsCovered (retireFinalisedObject ec target recorder st)) ∧
      (tableRefsRecorded st → tableRefsRecorded (retireFinalisedObject ec target recorder st)) := by
  rcases retireFinalisedObject_cases ec target recorder st with ⟨-, hR⟩ | ⟨hIrq, hR⟩ <;> rw [hR]
  · unfold mappingsCovered tableRefsRecorded
    rw [retireIrqNode_objects]; exact ⟨id, id⟩
  have hFr := finaliseReleased_frame target st hInv
  generalize finaliseFinalObject target (releaseFinalRegistration target st) = sf at hFr ⊢
  have hRoot := hFr.write.roots_iff
  have hPT : ∀ (oid : SeLe4n.ObjId) (pt : PageTableObject),
      st.objects[oid]? = some (.pageTable pt) → sf.objects[oid]? = some (.pageTable pt) :=
    fun oid pt hp => hFr.write.keeps hp (not_finaliseWritableAny_pageTable pt)
  have hBack : ∀ (oid : SeLe4n.ObjId) (R : VSpaceRoot),
      (retireFinalObject ec target recorder sf).objects[oid]? = some (.vspaceRoot R) →
      st.objects[oid]? = some (.vspaceRoot R) := fun oid R h =>
    (hRoot oid R).1 (retireFinalObject_back ec target recorder sf hFr.invExt h
      (fun _ e => KernelObject.noConfusion e))
  refine ⟨fun hC => mappingsCovered_of_frame hC hBack, fun hT => ?_⟩
  intro r R s hr hs
  have hr0 := hBack r R hr
  obtain ⟨pt, hpt, hi⟩ := hT r R s hr0 hs
  refine ⟨pt, ?_, hi⟩
  have hpf := hPT _ pt hpt
  by_cases h0 : target = 0
  · subst h0; rw [retireFinalObject_zero]; exact hpf
  rcases (retireFinalObject_frame ec target recorder sf hFr.invExt).2.2.2.2 s.table with
    e | ⟨hx, -, -⟩ | ⟨U, U', -, hU, -, -⟩ | ⟨_, p, -, -, -, -, hp, -, -⟩
  · rw [e]; exact hpf
  · exact absurd hx (hX hIrq h0 r R s hr0 hs)
  · rw [hpf] at hU; cases hU
  · rw [hpf] at hp; cases hp

/-- **The slot delete keeps both facts and moves no page table**: it writes a
CNode or a thread where one stands, then derivation links. -/
theorem cspaceDeleteSlot_coverage {addr : CSpaceAddr} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (h : cspaceDeleteSlot addr st = .ok ((), st')) :
    (mappingsCovered st → mappingsCovered st') ∧
      (tableRefsRecorded st → tableRefsRecorded st') ∧
      ∀ (oid : SeLe4n.ObjId) (pt : PageTableObject),
        st'.objects[oid]? = some (.pageTable pt) → st.objects[oid]? = some (.pageTable pt) := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  obtain ⟨o, hO, hH, hS⟩ := cspaceDeleteSlotCore_ok hC
  have hNR : ∀ r, o.removeSlotCap addr.slot ≠ .vspaceRoot r := by
    intro r h; cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap]
  have hNP : ∀ pt, o.removeSlotCap addr.slot ≠ .pageTable pt := by
    intro pt h; cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap]
  have k1 := coverage_store hObjInv
    (fun pt e => by rw [hO] at e; cases e; simp [KernelObject.holdsSlots] at hH)
    (fun r hr => absurd hr (hNR r)) hS
  have hInvC := storeObject_preserves_objects_invExt st _ _ _ hObjInv hS
  have hAg := (spliceDeletedCdtNode_reach stC addr).agree hInvC
  have k2 := coverage_of_agree hAg
  refine ⟨fun hc => k2.1 (k1.1 hc), fun ht => k2.2 (k1.2 ht), fun oid pt hp => ?_⟩
  have hpC : stC.objects[oid]? = some (.pageTable pt) := by
    rcases hAg oid with hE | ⟨cn, cn', h1, h2, -⟩ | ⟨t, t', h1, h2, -⟩
    · rw [← hE]; exact hp
    all_goals first | (rw [h1] at hp; cases hp) | (rw [h2] at hp; cases hp)
  by_cases hK : oid = addr.cnode
  · subst hK
    rw [storeObject_objects_eq _ _ _ _ hObjInv hS] at hpC
    exact absurd (Option.some.inj hpC) (hNP pt)
  · rwa [storeObject_objects_ne st _ _ oid _ hK hObjInv hS] at hpC

/-- **No slot names the page table the delete retires**: the retire erases a
page table only through the final `.object` capability the delete destroyed
(`slotRetireTarget_pageTable`), which named the table to the finalisation,
whose detach took its slot out of its root
(`finaliseDestroyedCapabilities_unnames`). -/
theorem finaliseDestroyedCapabilities_retireUnnamed (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    {st st1 st2 : SystemState} (hW : teardownWellFormed st) (hT : tableRefsRecorded st)
    (hD : cspaceDeleteSlot addr st = .ok ((), st1))
    (hF : finaliseDestroyedCapabilities ec (slotPageTables st addr) (slotMappedPages st addr)
      st1 = .ok ((), st2)) :
    retireTargetsIrqNode (slotRetireTarget st addr.cnode addr.slot) = false →
      slotRetireTarget st addr.cnode addr.slot ≠ 0 →
      ∀ (r : SeLe4n.ObjId) (R : VSpaceRoot) (s : PageTableSlot),
        st2.objects[r]? = some (.vspaceRoot R) → s ∈ R.tables →
        s.table ≠ SeLe4n.ObjId.ofNat (slotRetireTarget st addr.cnode addr.slot - 1) := by
  obtain ⟨-, k1T, k1P⟩ := cspaceDeleteSlot_coverage hW.1 hD
  have hW1 := cspaceDeleteSlot_preserves_teardownWellFormed hW hD
  obtain ⟨-, hOnly, -⟩ := finaliseDestroyedCapabilities_ok_frame ec _ _ st1 st2 hW1.1 hF
  have hT1 := k1T hT
  intro hIrq h0 r R s hr hs hEq
  have hT2 := finaliseDestroyedCapabilities_preserves_tableRefsRecorded ec _ _ hW1 hT1 hF
  obtain ⟨pt, hpt, -⟩ := hT2 r R s hr hs
  rw [hEq] at hpt
  obtain ⟨pt1, hpt1, -⟩ := hOnly.pageTable_back hpt
  have hpt0 := k1P _ pt1 hpt1
  have hN : isIrqNodeObjId InterruptLineSet.capacity
      (SeLe4n.ObjId.ofNat (slotRetireTarget st addr.cnode addr.slot - 1)) = false := by
    unfold retireTargetsIrqNode at hIrq
    simpa [h0] using hIrq
  obtain ⟨c, hc, hFin, hTg⟩ := slotRetireTarget_pageTable h0 hpt0 hN
  have hNamed : SeLe4n.ObjId.ofNat (slotRetireTarget st addr.cnode addr.slot - 1) ∈
      slotPageTables st addr := by
    have hG : (st.getPageTable? (SeLe4n.ObjId.ofNat
        (slotRetireTarget st addr.cnode addr.slot - 1))).isSome = true := by
      rw [(SystemState.getPageTable?_eq_some_iff _ _ pt1).2 hpt0]; rfl
    unfold slotPageTables
    rw [show st.slotCapAt addr = some c from hc]
    simp [capabilityPageTable, hTg, hG, hFin]
  exact finaliseDestroyedCapabilities_unnames ec hW1 hT1 hF hNamed r R s hr hs hEq

/-- **`.cspaceDelete` keeps every mapping's tables and every slot's record**:
the slot delete writes a CNode or a thread, the finalisation keeps both facts,
and the retire erases a page table only where no slot names it
(`finaliseDestroyedCapabilities_retireUnnamed`). -/
theorem cspaceDeleteSlotFinalising_preserves_coverage (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    {st st' : SystemState} (hW : teardownWellFormed st)
    (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    (mappingsCovered st → mappingsCovered st') ∧
      (tableRefsRecorded st → tableRefsRecorded st') := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  obtain ⟨k1C, k1T, -⟩ := cspaceDeleteSlot_coverage hW.1 hD
  have hW1 := cspaceDeleteSlot_preserves_teardownWellFormed hW hD
  obtain ⟨hI2, -, -⟩ := finaliseDestroyedCapabilities_ok_frame ec _ _ st1 st2 hW1.1 hF
  refine ⟨fun hC => ?_, fun hT => ?_⟩
  · exact retireFinalisedObject_preserves_mappingsCovered ec _ _ st2 hI2
      (finaliseDestroyedCapabilities_preserves_mappingsCovered ec _ _ hW1 (k1C hC) hF)
  · exact (retireFinalisedObject_preserves_coverage ec _ _ st2 hI2
      (finaliseDestroyedCapabilities_retireUnnamed ec addr hW hT hD hF)).2
      (finaliseDestroyedCapabilities_preserves_tableRefsRecorded ec _ _ hW1 (k1T hT) hF)

/-- The finalisation of one object alone keeps both facts: it writes no root
and no page table. -/
theorem finaliseFinalObject_preserves_coverage (target : Nat) (st : SystemState)
    (hInv : st.objects.invExt) :
    (mappingsCovered st → mappingsCovered (finaliseFinalObject target st)) ∧
      (tableRefsRecorded st → tableRefsRecorded (finaliseFinalObject target st)) := by
  have hFr := finaliseFinalObject_frame target st hInv
  exact ⟨fun hC => mappingsCovered_of_frame hC fun oid R h => (hFr.write.roots_iff oid R).1 h,
    fun hT => tableRefsRecorded_of_frame hT (fun oid R h => (hFr.write.roots_iff oid R).1 h)
      fun oid pt hp => hFr.write.keeps hp (not_finaliseWritableAny_pageTable pt)⟩

/-- What the delete loops carry: the teardown's well-formedness with both
facts. -/
private def coverageCarried (s : SystemState) : Prop :=
  teardownWellFormed s ∧ mappingsCovered s ∧ tableRefsRecorded s

private theorem coverageCarried_delete (ec : Concurrency.CoreId) (c : CSpaceAddr)
    (s s' : SystemState) (hQ : coverageCarried s)
    (hD : cspaceDeleteSlotFinalising ec c s = .ok ((), s')) : coverageCarried s' :=
  let k := cspaceDeleteSlotFinalising_preserves_coverage ec c hQ.1 hD
  ⟨cspaceDeleteSlotFinalising_preserves_teardownWellFormed ec hQ.1 hD, k.1 hQ.2.1, k.2 hQ.2.2⟩

private theorem coverageCarried_finalise (target : Nat) (s : SystemState)
    (hQ : coverageCarried s) : coverageCarried (finaliseFinalObject target s) :=
  let k := finaliseFinalObject_preserves_coverage target s hQ.1.1
  ⟨(finaliseFinalObject_preserves_teardownWellFormed target s hQ.1).1, k.1 hQ.2.1, k.2 hQ.2.2⟩

/-- **The zombie delete keeps every mapping's tables and every slot's
record**: each of its steps is a finalising delete or an object's
finalisation. -/
theorem cspaceDeleteSlotZombie_preserves_coverage (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    {st st' : SystemState} (hW : teardownWellFormed st) (hC : mappingsCovered st)
    (hT : tableRefsRecorded st) (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    mappingsCovered st' ∧ tableRefsRecorded st' :=
  (cspaceDeleteSlotZombie_closed coverageCarried (coverageCarried_delete ec)
    coverageCarried_finalise ⟨hW, hC, hT⟩ h).2

/-- **The finalising revocation keeps every mapping's tables and every slot's
record**: each of its steps is a finalising delete or an object's
finalisation. -/
theorem cspaceRevokeCdtFinalising_preserves_coverage (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    {st st' : SystemState} (hW : teardownWellFormed st) (hC : mappingsCovered st)
    (hT : tableRefsRecorded st) (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    mappingsCovered st' ∧ tableRefsRecorded st' :=
  (cspaceRevokeCdtFinalising_closed coverageCarried (coverageCarried_delete ec)
    coverageCarried_finalise ⟨hW, hC, hT⟩ h).2

/-- **The live `.vspaceUnmap` arm keeps every mapping's tables**: its objects
are those of the page-table erase (`vspaceUnmapPage`), which removes a
translation and no slot; the flush, the shootdown and the cache broadcast write
no object. -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_mappingsCovered
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    {st st' : SystemState} (hW : teardownWellFormed st) (hC : mappingsCovered st)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : mappingsCovered st' := by
  obtain ⟨stU, hU, hO⟩ := vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_objects ec asid vaddr
    st st' h
  have hCU := vspaceUnmapPage_preserves_mappingsCovered hW.1 hC
    (fun oid root hr => (hW.2.2.2.2.2.2.2.2 oid root hr).1) hU
  intro r R hr; exact hCU r R (hO ▸ hr)

/-- **The live `.vspaceMap` arm, map or remap, keeps every mapping's tables**:
a remap is the unmap of the address the frame capability records, which keeps
the state well formed, then a fresh map from the state it leaves, which maps
only where the walk is complete. -/
theorem vspaceMapOrRemapFromFrameCap_preserves_mappingsCovered {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {args : Architecture.SyscallArgDecode.VSpaceMapArgs}
    {st st' : SystemState} (hW : teardownWellFormed st) (hC : mappingsCovered st)
    (h : vspaceMapOrRemapFromFrameCap tid ec args st = .ok ((), st')) : mappingsCovered st' := by
  have hExt : ∀ (s : SystemState), teardownWellFormed s → ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      s.objects[oid]? = some (.vspaceRoot root) → root.mappings.invExt := fun s hWell oid root hr =>
    RobinHood.RHTable.invExtK_invExt (hWell.2.2.2.2.2.2.2.2 oid root hr).1
  rcases vspaceMapOrRemapFromFrameCap_cases h with hM | ⟨st0, hU, hM⟩
  · exact vspaceMapFromFrameCap_preserves_mappingsCovered tid ec args hW.1 hC (hExt st hW) hM
  · have hW0 := vspaceUnmap_preserves_teardownWellFormed hW hU
    exact vspaceMapFromFrameCap_preserves_mappingsCovered tid ec args hW0.1
      (vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_mappingsCovered ec _ _ hW hC hU)
      (hExt st0 hW0) hM

/-- **A store over no page table, of a root holding only slots the root it
replaces held, or of anything else, keeps every slot recorded.** -/
theorem tableRefsRecorded_storeKeepingSlots {st st' : SystemState} {oid : SeLe4n.ObjId}
    {obj : KernelObject} (hInv : tableRefsRecorded st) (hObjInv : st.objects.invExt)
    (hOld : ∀ pt, st.objects[oid]? ≠ some (.pageTable pt))
    (hObj : ∀ R', obj = .vspaceRoot R' →
      ∃ R, st.objects[oid]? = some (.vspaceRoot R) ∧ ∀ s ∈ R'.tables, s ∈ R.tables)
    (hStore : storeObject oid obj st = .ok ((), st')) : tableRefsRecorded st' := by
  intro r R' s hr hs
  have hKeep : ∀ (k : SeLe4n.ObjId) (pt : PageTableObject),
      st.objects[k]? = some (.pageTable pt) → st'.objects[k]? = some (.pageTable pt) := by
    intro k pt hp
    have hNe : k ≠ oid := fun e => hOld pt (e ▸ hp)
    rw [storeObject_objects_ne _ _ _ _ _ hNe hObjInv hStore]; exact hp
  by_cases hEq : r = oid
  · subst hEq
    rw [storeObject_objects_eq _ _ _ _ hObjInv hStore] at hr
    obtain ⟨R, hR, hSub⟩ := hObj R' (Option.some.inj hr)
    obtain ⟨pt, hpt, hi⟩ := hInv r R s hR (hSub s hs)
    exact ⟨pt, hKeep _ pt hpt, hi⟩
  · rw [storeObject_objects_ne _ _ _ _ _ hEq hObjInv hStore] at hr
    obtain ⟨pt, hpt, hi⟩ := hInv r R' s hr hs
    exact ⟨pt, hKeep _ pt hpt, hi⟩

/-- **The map keeps every slot recorded**: it rewrites the root's translations
and no slot. -/
theorem vspaceMapPage_preserves_tableRefsRecorded {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hInv : tableRefsRecorded st)
    (h : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) : tableRefsRecorded st' := by
  unfold vspaceMapPage at h
  cases hRes : resolveAsidRoot st asid with
  | none => rw [hRes] at h; cases h
  | some p =>
  obtain ⟨rootId, root⟩ := p
  rw [hRes] at h
  simp only at h
  obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st asid rootId root hRes
  split at h
  · cases h
  · split at h
    · cases h
    · cases hM : root.mapPage vaddr paddr perms with
      | none => rw [hM] at h; cases h
      | some root' =>
        rw [hM] at h
        have hT : root'.tables = root.tables := by
          unfold VSpaceRoot.mapPage at hM
          split at hM
          · cases hM
          · split at hM
            · cases hM
            · split at hM
              · cases hM
              · cases hM; rfl
        have hInv0 : (recordPhysicalWrites st (mappingStore? st root' vaddr).toList).objects.invExt := by
          rw [recordPhysicalWrites_objects]; exact hObjInv
        simp only at h
        obtain ⟨s1, hS, hWE⟩ := storeThenWriteEntry_ok h
        exact tableRefsRecorded_writeSlotEntry
          (storeObject_preserves_objects_invExt _ _ _ _ hInv0 hS)
          (tableRefsRecorded_storeKeepingSlots (st := recordPhysicalWrites st _)
            (by unfold tableRefsRecorded; rw [recordPhysicalWrites_objects]; exact hInv) hInv0
            (fun pt e => by rw [recordPhysicalWrites_objects, hObj] at e; cases e)
            (fun R' hR' => ⟨root, by rw [recordPhysicalWrites_objects]; exact hObj, by
              cases hR'; rw [hT]; exact fun s hs => hs⟩) hS) hWE

/-- **The unmap keeps every slot recorded**: it removes a translation and no
slot. -/
theorem vspaceUnmapPage_preserves_tableRefsRecorded {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hInv : tableRefsRecorded st)
    (h : vspaceUnmapPage asid vaddr st = .ok ((), st')) : tableRefsRecorded st' := by
  unfold vspaceUnmapPage at h
  cases hRes : resolveAsidRoot st asid with
  | none => rw [hRes] at h; cases h
  | some p =>
  obtain ⟨rootId, root⟩ := p
  rw [hRes] at h
  simp only at h
  obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st asid rootId root hRes
  cases hU : root.unmapPage vaddr with
  | none => rw [hU] at h; cases h
  | some root' =>
    rw [hU] at h
    have hT : root'.tables = root.tables := by
      unfold VSpaceRoot.unmapPage at hU
      split at hU
      · cases hU
      · cases hU; rfl
    have hInv0 : (recordPhysicalWrites st (mappingStore? st root' vaddr).toList).objects.invExt := by
      rw [recordPhysicalWrites_objects]; exact hObjInv
    simp only at h
    obtain ⟨s1, hS, hWE⟩ := storeThenWriteEntry_ok h
    exact tableRefsRecorded_writeSlotEntry
      (storeObject_preserves_objects_invExt _ _ _ _ hInv0 hS)
      (tableRefsRecorded_storeKeepingSlots (st := recordPhysicalWrites st _)
        (by unfold tableRefsRecorded; rw [recordPhysicalWrites_objects]; exact hInv) hInv0
        (fun pt e => by rw [recordPhysicalWrites_objects, hObj] at e; cases e)
        (fun R' hR' => ⟨root, by rw [recordPhysicalWrites_objects]; exact hObj, by
          cases hR'; rw [hT]; exact fun s hs => hs⟩) hS) hWE

/-- **The live frame map keeps every slot recorded**: the map writes the page's
leaf entry and no slot (WS-SX SX53.3 part 3.5.2), and the epoch tag (the root's
epochs and the frame) and the capability's record write no slot and no page
table. -/
theorem vspaceMapFromFrameCap_preserves_tableRefsRecorded (tid : SeLe4n.ThreadId)
    (ec : Concurrency.CoreId) (args : Architecture.SyscallArgDecode.VSpaceMapArgs)
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hInv : tableRefsRecorded st)
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) : tableRefsRecorded st' := by
  obtain ⟨frameSlot, frameCap, frame, st1, -, -, -, -, -, hMap, epoch, st2, hT, hRec⟩ :=
    vspaceMapFromFrameCap_ok tid ec args st st' h
  obtain ⟨stB, hB, hO1⟩ :=
    vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_objects _ _ _ _ _ st st1 hMap
  have hCB := vspaceMapPage_preserves_tableRefsRecorded hObjInv hInv hB
  have hIB : stB.objects.invExt := by
    unfold vspaceMapPage at hB
    split at hB
    · cases hB
    · split at hB
      · cases hB
      · split at hB
        · cases hB
        · split at hB
          · cases hB
          · obtain ⟨s1, hS, hWE⟩ := storeThenWriteEntry_ok hB
            exact writeSlotEntry_preserves_objects_invExt
              (storeObject_preserves_objects_invExt _ _ _ _
                ((recordPhysicalWrites_objects _ _).symm ▸ hObjInv) hS) hWE
  have hC1 : tableRefsRecorded st1 := by unfold tableRefsRecorded; rw [hO1]; exact hCB
  have hI1 : st1.objects.invExt := hO1 ▸ hIB
  obtain ⟨f, rootId, root, stT, hF, hRes, -, h1, h2⟩ := tagFrameMapping_ok _ _ _ st1 st2 epoch hT
  obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st1 _ rootId root hRes
  have hFo := (SystemState.getFrame?_eq_some_iff _ _ f).1 hF
  have hCT := tableRefsRecorded_storeKeepingSlots hC1 hI1
    (fun pt e => by rw [hObj] at e; cases e)
    (fun R' hR' => ⟨root, hObj, by cases hR'; exact fun s hs => hs⟩) h1
  have hIT := storeObject_preserves_objects_invExt _ _ _ _ hI1 h1
  have hNoPT : ∀ (k : SeLe4n.ObjId) (fr : FrameObject), st1.objects[k]? = some (.frame fr) →
      ∀ pt, stT.objects[k]? ≠ some (.pageTable pt) := by
    intro k fr hk pt e
    by_cases hk' : k = rootId
    · rw [hk', storeObject_objects_eq _ _ _ _ hI1 h1] at e; cases e
    · rw [storeObject_objects_ne _ _ _ _ _ hk' hI1 h1, hk] at e; cases e
  have hC2 := tableRefsRecorded_storeKeepingSlots hCT hIT (hNoPT _ f hFo)
    (fun R' hR' => by cases hR') h2
  have hI2 := storeObject_preserves_objects_invExt _ _ _ _ hIT h2
  obtain ⟨cn, cap, hCn, -, h3⟩ := cspaceRecordFrameMapping_ok_decompose _ _ st2 st' hRec
  have hCno := (SystemState.getCNode?_eq_some_iff _ _ cn).1 hCn
  exact tableRefsRecorded_storeKeepingSlots hC2 hI2
    (fun pt e => by rw [hCno] at e; cases e) (fun R' hR' => by cases hR') h3

/-- **The live `.vspaceUnmap` arm keeps every slot recorded.** -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_tableRefsRecorded
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hT : tableRefsRecorded st)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : tableRefsRecorded st' := by
  obtain ⟨stU, hU, hO⟩ := vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_objects ec asid vaddr
    st st' h
  have hTU := vspaceUnmapPage_preserves_tableRefsRecorded hObjInv hT hU
  unfold tableRefsRecorded at hTU ⊢; rw [hO]; exact hTU

/-- **The live `.vspaceMap` arm, map or remap, keeps every slot recorded.** -/
theorem vspaceMapOrRemapFromFrameCap_preserves_tableRefsRecorded {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {args : Architecture.SyscallArgDecode.VSpaceMapArgs}
    {st st' : SystemState} (hW : teardownWellFormed st) (hT : tableRefsRecorded st)
    (h : vspaceMapOrRemapFromFrameCap tid ec args st = .ok ((), st')) : tableRefsRecorded st' := by
  rcases vspaceMapOrRemapFromFrameCap_cases h with hM | ⟨st0, hU, hM⟩
  · exact vspaceMapFromFrameCap_preserves_tableRefsRecorded tid ec args hW.1 hT hM
  · exact vspaceMapFromFrameCap_preserves_tableRefsRecorded tid ec args
      (vspaceUnmap_preserves_teardownWellFormed hW hU).1
      (vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_tableRefsRecorded ec _ _ hW.1 hT hU)
      hM

end SeLe4n.Kernel
