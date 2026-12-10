-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.PageTeardown
import SeLe4n.Kernel.Architecture.VSpaceInvariant

/-!
# The teardown clears what it lists

WS-ZA ZA5.3: the finalising teardown's results, proven.  The teardown unmaps
the pages a destroyed capability recorded (`unmapLivePagesState`) and takes the
page tables it orphaned out of their roots; seL4's `finaliseCap` cannot fail,
and neither can these steps, so what they achieve is a theorem over well-formed
states (`teardownWellFormed`) rather than a check run after the writes.

Every write the teardown makes stores a VSpace root that only lost entries or
tables (`vspaceRootsShrink`), which keeps the VSpace bundle
(`storeObject_shrunkRoot_preserves_vspaceInvariantBundle`) and can only make a
page stop being live (`mappedPageLive_of_shrink`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- §1  What the results rest on
-- ============================================================================

/-- **The states the teardown's results hold over**: the object table well
formed, and the VSpace bundle — every root resolved by its own
ASID, every mapping table well formed (`vspaceMappingsWellFormed`).  Boot
establishes it and the VSpace operations and teardowns keep it; carrying it
across every kernel transition is a row of `docs/REGISTERED_DEBT.md` table C
("The finalising delete's and revoke's payoffs take the teardown's
well-formedness as a premise"). -/
def teardownWellFormed (st : SystemState) : Prop :=
  st.objects.invExt ∧ Architecture.vspaceInvariantBundle st

/-- A state whose object and ASID pool tables are another's is well formed with
it. -/
theorem teardownWellFormed_of_tables_eq {st st' : SystemState}
    (hO : st'.objects = st.objects) (hA : st'.asidPools = st.asidPools)
    (h : teardownWellFormed st) : teardownWellFormed st' := by
  obtain ⟨h1, h3⟩ := h
  refine ⟨hO ▸ h1, ?_⟩
  unfold Architecture.vspaceInvariantBundle Architecture.vspaceAsidRootsUnique
    Architecture.vspaceRootNonOverlap Architecture.asidBindingsConsistent
    Architecture.wxExclusiveInvariant Architecture.boundedAddressTranslation
    Architecture.vspaceCrossAsidIsolation Architecture.canonicalAddressInvariant
    Architecture.vspaceMappingsWellFormed at h3 ⊢
  rw [hO, SystemState.asidLookup_of_objects_eq hA hO]
  exact h3

/-- **A step that binds every ASID as before and keeps every address-space root
keeps the state well formed**: the VSpace bundle reads nothing else. -/
theorem teardownWellFormed_of_roots_eq {st st' : SystemState} (hInv : st'.objects.invExt)
    (hA : st'.asidLookup = st.asidLookup)
    (hR : ∀ (oid : SeLe4n.ObjId) (r : VSpaceRoot),
      st'.objects[oid]? = some (KernelObject.vspaceRoot r) ↔
        st.objects[oid]? = some (KernelObject.vspaceRoot r))
    (h : teardownWellFormed st) : teardownWellFormed st' := by
  obtain ⟨-, h3⟩ := h
  refine ⟨hInv, ?_⟩
  unfold Architecture.vspaceInvariantBundle Architecture.vspaceAsidRootsUnique
    Architecture.vspaceRootNonOverlap Architecture.asidBindingsConsistent
    Architecture.wxExclusiveInvariant Architecture.boundedAddressTranslation
    Architecture.vspaceCrossAsidIsolation Architecture.canonicalAddressInvariant
    Architecture.vspaceMappingsWellFormed at h3 ⊢
  obtain ⟨-, c2, ⟨c3a, c3c, c3d⟩, c4, c5, -, c7, c8⟩ := h3
  refine ⟨Architecture.vspaceAsidRootsUnique_holds _,
    fun o r h => c2 o r ((hR _ _).1 h), ⟨fun a o hT => ?_, by rw [hA]; exact c3c,
      fun o r h hv => c3d o r ((hR _ _).1 h) hv⟩,
    fun o r v p q h => c4 o r v p q ((hR _ _).1 h),
    fun o r v p q h => c5 o r v p q ((hR _ _).1 h),
    Architecture.vspaceCrossAsidIsolation_holds _,
    fun o r v p q h => c7 o r v p q ((hR _ _).1 h),
    fun o r h => c8 o r ((hR _ _).1 h)⟩
  rw [hA] at hT
  obtain ⟨r, hr, ha⟩ := c3a a o hT
  exact ⟨r, (hR _ _).2 hr, ha⟩

/-- **Every root after a step was a root before it, with no more**: the same
ASID, no address mapped to a new entry or given a new epoch, and no new table
slot, and its ASID binds it after the step only if it bound it before
(WS-SX SX53.2 part 7: a step unbinds, as the retire and the pool delete do, but
binds nothing).  What each of the teardown's writes does to the root it
writes. -/
def vspaceRootsShrink (st st' : SystemState) : Prop :=
  ∀ (oid : SeLe4n.ObjId) (r' : VSpaceRoot), st'.objects[oid]? = some (.vspaceRoot r') →
    ∃ r : VSpaceRoot, st.objects[oid]? = some (.vspaceRoot r) ∧ r'.asid = r.asid ∧
      (∀ (v : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions),
        r'.mappings[v]? = some e → r.mappings[v]? = some e) ∧
      (∀ (v : SeLe4n.VAddr) (n : Nat), r'.mappingEpochs[v]? = some n →
        r.mappingEpochs[v]? = some n) ∧
      (∀ s ∈ r'.tables, s ∈ r.tables) ∧
      (st'.asidLookup r'.asid = some oid → st.asidLookup r.asid = some oid)

theorem vspaceRootsShrink.refl (st : SystemState) : vspaceRootsShrink st st :=
  fun _ r' h => ⟨r', h, rfl, fun _ _ hm => hm, fun _ _ he => he, fun _ hs => hs, id⟩

theorem vspaceRootsShrink.trans {s1 s2 s3 : SystemState}
    (hShrink1 : vspaceRootsShrink s1 s2) (hShrink2 : vspaceRootsShrink s2 s3) :
    vspaceRootsShrink s1 s3 := by
  intro oid r3 h3
  obtain ⟨r2, h2, ha2, hm2, he2, ht2, hb2⟩ := hShrink2 oid r3 h3
  obtain ⟨r1, h1, ha1, hm1, he1, ht1, hb1⟩ := hShrink1 oid r2 h2
  exact ⟨r1, h1, ha2.trans ha1, fun v e hm => hm1 v e (hm2 v e hm),
    fun v n he => he1 v n (he2 v n he),
    fun s hs => ht1 s (ht2 s hs), fun hb => hb1 (hb2 hb)⟩

/-- A step that keeps the object table and binds no root anew shrinks the
roots. -/
theorem vspaceRootsShrink_of_tables_eq {st st' : SystemState}
    (hO : st'.objects = st.objects)
    (hL : ∀ a oid, st'.asidLookup a = some oid → st.asidLookup a = some oid) :
    vspaceRootsShrink st st' := by
  intro oid r' h
  rw [hO] at h
  exact ⟨r', h, rfl, fun _ _ hm => hm, fun _ _ he => he, fun _ hs => hs, hL _ _⟩

/-- A step that keeps the object and pool tables shrinks the roots. -/
theorem vspaceRootsShrink_of_pools_eq {st st' : SystemState}
    (hO : st'.objects = st.objects) (hA : st'.asidPools = st.asidPools) :
    vspaceRootsShrink st st' :=
  vspaceRootsShrink_of_tables_eq hO fun a oid h => by
    rw [SystemState.asidLookup_of_objects_eq hA hO] at h; exact h

/-- WS-SX SX53.3 part 3.5.2: **a write below the top level shrinks the roots**:
it keeps every root and every ASID binding (the unmap's leaf entry write). -/
theorem vspaceRootsShrink_writeSlotEntry_deep {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hL : 1 < level) (hInv : st.objects.invExt)
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st')) :
    vspaceRootsShrink st st' := by
  intro oid r' hr
  have hA := Architecture.writeSlotEntry_deep_asidLookup hL hInv h
  refine ⟨r', (Architecture.writeSlotEntry_deep_root_iff hL hInv h oid r').1 hr, rfl,
    fun _ _ hm => hm, fun _ _ he => he, fun _ hs => hs, fun hT => ?_⟩
  rw [hA] at hT; exact hT

/-- WS-SX SX53.3 part 3.5.2: **a write below the top level keeps the state well
formed.** -/
theorem teardownWellFormed_writeSlotEntry_deep {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hL : 1 < level)
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st'))
    (hW : teardownWellFormed st) : teardownWellFormed st' :=
  teardownWellFormed_of_roots_eq (Architecture.writeSlotEntry_preserves_objects_invExt hW.1 h)
    (Architecture.writeSlotEntry_deep_asidLookup hL hW.1 h)
    (Architecture.writeSlotEntry_deep_root_iff hL hW.1 h) hW

/-- **A store of a root that only lost entries or tables shrinks the roots.** -/
theorem vspaceRootsShrink_of_store {st st' : SystemState} {rootId : SeLe4n.ObjId}
    {root root' : VSpaceRoot} (hObjInv : st.objects.invExt)
    (hObjRoot : st.objects[rootId]? = some (.vspaceRoot root))
    (hStore : storeObject rootId (.vspaceRoot root') st = .ok ((), st'))
    (hAsid : root'.asid = root.asid)
    (hSub : ∀ (v : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions),
      root'.mappings[v]? = some e → root.mappings[v]? = some e)
    (hEp : ∀ (v : SeLe4n.VAddr) (n : Nat), root'.mappingEpochs[v]? = some n →
      root.mappingEpochs[v]? = some n)
    (hTab : ∀ s ∈ root'.tables, s ∈ root.tables) :
    vspaceRootsShrink st st' := by
  intro oid r' h
  by_cases hEq : oid = rootId
  · subst hEq
    rw [storeObject_objects_eq st st' _ _ hObjInv hStore] at h
    cases h
    exact ⟨root, hObjRoot, hAsid, hSub, hEp, hTab, fun hb => by
      rw [storeObject_asidLookup hStore hObjInv (SystemState.asidPoolAt?_of_kind hObjRoot), hAsid] at hb
      exact hb⟩
  · rw [storeObject_objects_ne st st' rootId oid _ hEq hObjInv hStore] at h
    exact ⟨r', h, rfl, fun _ _ hm => hm, fun _ _ he => he, fun _ hs => hs, fun hb => by
      rw [storeObject_asidLookup hStore hObjInv (SystemState.asidPoolAt?_of_kind hObjRoot)] at hb
      exact hb⟩

-- ============================================================================
-- §2  Liveness only falls
-- ============================================================================

/-- **A root its ASID binds is the root its ASID resolves to** (WS-SX SX53.2
part 7, D76: restated from every assigned root, which a deleted pool's roots no
longer are). -/
theorem resolveAsidRoot_of_root {st : SystemState} (hW : teardownWellFormed st)
    {oid : SeLe4n.ObjId} {r : VSpaceRoot} (h : st.objects[oid]? = some (.vspaceRoot r))
    (hB : st.asidLookup r.asid = some oid) :
    Architecture.resolveAsidRoot st r.asid = some (oid, r) :=
  Architecture.resolveAsidRoot_of_asidLookup st r.asid oid r (hW.2.2.2.1.ne_invalid hB) hB h rfl

/-- **A page live after a shrinking step was live before it.** -/
theorem mappedPageLive_of_shrink {st st' : SystemState} (hW : teardownWellFormed st)
    (hS : vspaceRootsShrink st st') {p : MappedPage} (h : mappedPageLive st' p = true) :
    mappedPageLive st p = true := by
  unfold mappedPageLive at h ⊢
  cases hR : Architecture.resolveAsidRoot st' p.asid with
  | none => rw [hR] at h; cases h
  | some pr =>
    obtain ⟨rid, r'⟩ := pr
    rw [hR] at h
    obtain ⟨hL', hObj', hAsid'⟩ :=
      Architecture.resolveAsidRoot_some_implies_obj st' p.asid rid r' hR
    obtain ⟨r, hObj, hAsid, hSub, hEp, -, hBk⟩ := hS rid r' hObj'
    have hR0 := resolveAsidRoot_of_root hW hObj (hBk (by rw [hAsid']; exact hL'))
    rw [← hAsid, hAsid'] at hR0
    rw [hR0]
    simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨hL, hE⟩ := h
    refine ⟨?_, ?_⟩
    · cases hm : r'.lookup p.vaddr with
      | none => rw [hm] at hL; cases hL
      | some e =>
        rw [hm] at hL
        have : r.lookup p.vaddr = some e := hSub p.vaddr e hm
        rw [this]; exact hL
    · cases hpe : p.epoch with
      | none => rfl
      | some e =>
        rw [hpe] at hE
        simp only [beq_iff_eq] at hE ⊢
        exact hEp p.vaddr e hE

/-- **A page not live before a shrinking step is not live after it.** -/
theorem mappedPageLive_false_of_shrink {st st' : SystemState} (hW : teardownWellFormed st)
    (hS : vspaceRootsShrink st st') {p : MappedPage} (h : mappedPageLive st p = false) :
    mappedPageLive st' p = false := by
  cases h' : mappedPageLive st' p
  · rfl
  · rw [mappedPageLive_of_shrink hW hS h'] at h; cases h

-- ============================================================================
-- §3  One page's unmap
-- ============================================================================

/-- The unmap's later steps — the flush, the shootdown round, the drain and the
instruction-cache broadcast — write neither the object table nor the ASID
table: those are the store's and the leaf entry write's. -/
theorem unmapPageState_tables {ec : Concurrency.CoreId} {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} {st : SystemState} {rid : SeLe4n.ObjId} {r r' : VSpaceRoot}
    (hR : Architecture.resolveAsidRoot st asid = some (rid, r))
    (hU : r.unmapPage vaddr = some r') :
    let sS := Architecture.writeSlotEntryState rid 4 (Architecture.leafEntryIndex vaddr) 0 0
      (storeObjectState rid (.vspaceRoot r')
        (Architecture.recordPhysicalWrites st (Architecture.mappingStore? st r' vaddr).toList))
    (unmapPageState ec asid vaddr st).objects = sS.objects ∧
      (unmapPageState ec asid vaddr st).asidPools = sS.asidPools := by
  intro sS
  unfold unmapPageState
  rw [hR]
  simp only [hU]
  generalize hX : Architecture.writeSlotEntryState rid 4 (Architecture.leafEntryIndex vaddr) 0 0 _ = X
  have hS : sS = X := hX
  rw [hS]
  cases Architecture.unmapIcacheOperand st asid vaddr <;> exact ⟨rfl, rfl⟩

/-- **One page's unmap keeps the state well formed, shrinks its root, and the
ASID then resolves to the root without the page.** -/
theorem unmapPageState_wellFormed {ec : Concurrency.CoreId} {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} {st : SystemState} {rid : SeLe4n.ObjId} {r r' : VSpaceRoot}
    (hW : teardownWellFormed st)
    (hR : Architecture.resolveAsidRoot st asid = some (rid, r))
    (hU : r.unmapPage vaddr = some r') :
    teardownWellFormed (unmapPageState ec asid vaddr st) ∧
      vspaceRootsShrink st (unmapPageState ec asid vaddr st) ∧
      Architecture.resolveAsidRoot (unmapPageState ec asid vaddr st) asid = some (rid, r') := by
  obtain ⟨-, hObj, hAsidR⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid rid r hR
  let sR := Architecture.recordPhysicalWrites st (Architecture.mappingStore? st r' vaddr).toList
  let sS0 := storeObjectState rid (.vspaceRoot r') sR
  let sS := Architecture.writeSlotEntryState rid 4 (Architecture.leafEntryIndex vaddr) 0 0 sS0
  have hWE : Architecture.writeSlotEntry rid 4 (Architecture.leafEntryIndex vaddr) 0 0 sS0 = .ok ((), sS) :=
    Architecture.writeSlotEntry_eq_state _ _ _ _ _ _
  have hWR : teardownWellFormed sR := teardownWellFormed_of_tables_eq rfl rfl hW
  have hObjR : sR.objects[rid]? = some (.vspaceRoot r) := hObj
  have hStore : storeObject rid (.vspaceRoot r') sR = .ok ((), sS0) :=
    storeObject_eq_storeObjectState _ _ _
  have hKK := hW.2.2.2.2.2.2.2.2 rid r hObj
  have hK : r.mappings.invExtK := hKK.1
  have hAsid : r'.asid = r.asid := VSpaceRoot.unmapPage_asid_eq r r' vaddr hU
  have hSub := Architecture.VSpaceRoot.unmapPage_mappings_sub r r' vaddr hK hU
  have hEpSub := Architecture.VSpaceRoot.unmapPage_mappingEpochs_sub r r' vaddr hKK.2 hU
  have hRest : r'.tables = r.tables := by
    unfold VSpaceRoot.unmapPage at hU
    cases hm : r.mappings[vaddr]? with
    | none => rw [hm] at hU; cases hU
    | some _ => rw [hm] at hU; cases hU; rfl
  have hB := Architecture.storeObject_shrunkRoot_preserves_vspaceInvariantBundle
    sR sS0 rid r r' hWR.2 hWR.1 hObjR hAsid hSub
    (Architecture.VSpaceRoot.unmapPage_tables_invExtK r r' vaddr hKK hU) (fun _ => ⟨hEpSub, fun s hs => hRest ▸ hs⟩) hStore
  have hWStored0 : teardownWellFormed sS0 :=
    ⟨storeObject_preserves_objects_invExt sR sS0 _ _ hWR.1 hStore, hB⟩
  have hWStored : teardownWellFormed sS :=
    teardownWellFormed_writeSlotEntry_deep (by decide) hWE hWStored0
  obtain ⟨hO, hT⟩ := unmapPageState_tables (ec := ec) hR hU
  have hW' : teardownWellFormed (unmapPageState ec asid vaddr st) :=
    teardownWellFormed_of_tables_eq hO hT hWStored
  have hShrink : vspaceRootsShrink st sS :=
    ((vspaceRootsShrink_of_pools_eq (st := st) (st' := sR) rfl rfl).trans
      (vspaceRootsShrink_of_store hWR.1 hObjR hStore hAsid hSub hEpSub
        (fun s hs => hRest ▸ hs))).trans
      (vspaceRootsShrink_writeSlotEntry_deep (by decide) hWStored0.1 hWE)
  have hObj' : (unmapPageState ec asid vaddr st).objects[rid]? = some (.vspaceRoot r') := by
    rw [hO]
    exact (Architecture.writeSlotEntry_deep_root_iff (by decide) hWStored0.1 hWE rid r').2
      (storeObject_objects_eq sR sS0 rid _ hWR.1 hStore)
  refine ⟨hW', hShrink.trans (vspaceRootsShrink_of_pools_eq hO hT), ?_⟩
  have := resolveAsidRoot_of_root hW' hObj'
    (by
      rw [hAsid, hAsidR, SystemState.asidLookup_of_objects_eq hT hO,
        Architecture.writeSlotEntry_deep_asidLookup (by decide) hWStored0.1 hWE,
        storeObject_asidLookup hStore hWR.1 (SystemState.asidPoolAt?_of_kind hObjR)]
      exact (Architecture.resolveAsidRoot_some_implies_obj _ _ _ _ hR).1)
  rwa [hAsid, hAsidR] at this

/-- **The unmap the `.vspaceUnmap` arm runs succeeds only as `unmapPageState`**:
the ASID resolves, its root maps the address, and the state it leaves is the
teardown's one-page unmap. -/
theorem vspaceUnmap_ok_unmapPageState {ec : Concurrency.CoreId} {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) :
    ∃ rid r r', Architecture.resolveAsidRoot st asid = some (rid, r) ∧
      r.unmapPage vaddr = some r' ∧ st' = unmapPageState ec asid vaddr st := by
  cases hR : Architecture.resolveAsidRoot st asid with
  | none =>
    exfalso
    unfold Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast
      Architecture.withIcacheBroadcast Architecture.vspaceUnmapPageWithShootdownPerCore
      Architecture.vspaceUnmapPageWithShootdown Architecture.vspaceUnmapPageWithFlush
      Architecture.vspaceUnmapPage at h
    simp [hR] at h
  | some p =>
    obtain ⟨rid, r⟩ := p
    cases hU : r.unmapPage vaddr with
    | none =>
      exfalso
      unfold Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast
        Architecture.withIcacheBroadcast Architecture.vspaceUnmapPageWithShootdownPerCore
        Architecture.vspaceUnmapPageWithShootdown Architecture.vspaceUnmapPageWithFlush
        Architecture.vspaceUnmapPage at h
      simp [hR, hU] at h
    | some r' =>
      rw [vspaceUnmap_eq_unmapPageState ec asid vaddr st rid r r' hR hU] at h
      refine ⟨rid, r, r', rfl, hU, ?_⟩
      exact (Prod.mk.inj (Except.ok.inj h)).2.symm

/-- **The unmap keeps the state well formed.** -/
theorem vspaceUnmap_preserves_teardownWellFormed {ec : Concurrency.CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (hW : teardownWellFormed st)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : teardownWellFormed st' := by
  obtain ⟨_, _, _, hR, hU, rfl⟩ := vspaceUnmap_ok_unmapPageState h
  exact (unmapPageState_wellFormed hW hR hU).1

/-- **The page an unmap names is not live after it.** -/
theorem unmapPageState_clears {ec : Concurrency.CoreId} {st : SystemState} {p : MappedPage}
    {rid : SeLe4n.ObjId} {r r' : VSpaceRoot} (hW : teardownWellFormed st)
    (hR : Architecture.resolveAsidRoot st p.asid = some (rid, r))
    (hU : r.unmapPage p.vaddr = some r') :
    mappedPageLive (unmapPageState ec p.asid p.vaddr st) p = false := by
  obtain ⟨-, hObj, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st p.asid rid r hR
  have hK : r.mappings.invExtK := (hW.2.2.2.2.2.2.2.2 rid r hObj).1
  obtain ⟨-, -, hR'⟩ := unmapPageState_wellFormed (ec := ec) hW hR hU
  unfold mappedPageLive
  rw [hR']
  simp only [VSpaceRoot.lookup_unmapPage_eq_none r r' p.vaddr hK.1 hU]
  rfl

-- ============================================================================
-- §4  The unmap pass
-- ============================================================================

/-- **The unmap pass clears every page it lists**, keeps the state well formed,
and only shrinks roots — the result the finalising destroyers decided
afterwards, and refused on, before `v0.36.110`. -/
theorem unmapLivePagesState_clears (ec : Concurrency.CoreId) :
    ∀ (ps : List MappedPage) (st : SystemState), teardownWellFormed st →
      teardownWellFormed (unmapLivePagesState ec ps st) ∧
        vspaceRootsShrink st (unmapLivePagesState ec ps st) ∧
        ∀ p ∈ ps, mappedPageLive (unmapLivePagesState ec ps st) p = false
  | [], st, hW => ⟨hW, vspaceRootsShrink.refl st, fun _ h => by cases h⟩
  | p :: rest, st, hW => by
    unfold unmapLivePagesState
    split
    · next hL =>
      obtain ⟨rid, r, r', hR, hU⟩ := mappedPageLive_unmapPage hL
      obtain ⟨hW1, hS1, -⟩ := unmapPageState_wellFormed (ec := ec) hW hR hU
      have hC1 := unmapPageState_clears (ec := ec) hW hR hU
      obtain ⟨hW2, hS2, hC2⟩ := unmapLivePagesState_clears ec rest _ hW1
      refine ⟨hW2, hS1.trans hS2, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact mappedPageLive_false_of_shrink hW1 hS2 hC1
      · exact hC2 q hq
    · next hL =>
      obtain ⟨hW2, hS2, hC2⟩ := unmapLivePagesState_clears ec rest st hW
      refine ⟨hW2, hS2, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact mappedPageLive_false_of_shrink hW hS2 (by simpa using hL)
      · exact hC2 q hq

end SeLe4n.Kernel
