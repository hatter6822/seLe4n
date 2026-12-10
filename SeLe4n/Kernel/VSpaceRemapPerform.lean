-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.VSpacePerform

/-!
# The frame remap, in place

seL4's `seL4_ARM_Page_Map` on a frame capability whose recorded mapping is in
place remaps it (`vspaceMapOrRemapFromFrameCap`): the mapping is taken down
where it stands and the frame mapped again with the rights the call asks for.
This module is the remap's compiled form: its refusals and in-place conditions
read before any write (`vspaceRemapRefusal`, `vspaceRemapInPlaceAt`), then the
unmap in place (`vspaceUnmapPerformAt`) and the map in place on the state it
leaves (`vspaceMapPerformAt`, admitted there by
`vspaceMapAdmittedAt_of_remapInPlace`), proven equal to the specification
(`vspaceMapOrRemapFromFrameCap_of_remapAdmitted`).
-/
namespace SeLe4n.Kernel
open SeLe4n.Model

open SeLe4n.Kernel.RobinHood in
/-- The unmap's writes, read at the object table, the ASID pool table and the
machine: the root rewritten in its slot without the mapping, then (WS-SX SX53.3
part 3.5.2) the page's leaf entry invalidated in its table's slot, the rest as
it was. -/
theorem vspaceUnmapPerformAt_fields {ec : Concurrency.CoreId} {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} {rootId : SeLe4n.ObjId} {st : SystemState} {root : VSpaceRoot}
    (hR : st.objects[rootId]? = some (.vspaceRoot root)) :
    (vspaceUnmapPerformAt ec asid vaddr rootId st).objects =
        (Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr) 0 0
          (st.storeVSpaceRootWith rootId (rootWithoutMapping vaddr))).objects ∧
      (vspaceUnmapPerformAt ec asid vaddr rootId st).asidPools = st.asidPools ∧
      (vspaceUnmapPerformAt ec asid vaddr rootId st).machine = st.machine := by
  have hM : (st.storeVSpaceRootWith rootId (rootWithoutMapping vaddr)).machine = st.machine := by
    have hS := SystemState.storeObject_vspaceRoot_eq_storeVSpaceRootWith hR
      (rootWithoutMapping vaddr)
    unfold storeObject at hS
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
    rw [← hS]
  unfold vspaceUnmapPerformAt
  dsimp only
  generalize hS1 : Architecture.recordPhysicalWrites (st.storeVSpaceRootWith rootId (rootWithoutMapping vaddr))
    (mappedRootLedger (st.storeVSpaceRootWith rootId (rootWithoutMapping vaddr)) rootId vaddr) = s1
  have hO1 : s1.objects = (st.storeVSpaceRootWith rootId (rootWithoutMapping vaddr)).objects := by
    rw [← hS1]; rfl
  have hA1 : s1.asidPools = st.asidPools := by
    rw [← hS1]; exact SystemState.storeVSpaceRootWith_asidPools _ _ _
  have hM1 : s1.machine = st.machine := by rw [← hS1]; exact hM
  have hWw := Architecture.writeSlotEntry_ok_with
    (Architecture.writeSlotEntry_eq_state rootId 4 (Architecture.leafEntryIndex vaddr) 0 0 s1)
  generalize hW : Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr) 0 0 s1
    = w at hWw ⊢
  have hOw : w.objects = (Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr)
      0 0 (st.storeVSpaceRootWith rootId (rootWithoutMapping vaddr))).objects := by
    rw [← hW]; exact Architecture.writeSlotEntryState_objects_congr hO1
  have hAw : w.asidPools = st.asidPools := by rw [hWw]; exact hA1
  have hMw : w.machine = st.machine := by rw [hWw]; exact hM1
  cases Architecture.unmapIcacheOperand st asid vaddr <;>
    simp [Architecture.drainInitiatorPageOnCore, Architecture.drainInitiatorPerCoreView,
      Architecture.setTlbOnCore, Architecture.tlbShootdownBroadcastPage_eq,
      Architecture.tlbShootdownBroadcastCoalescing,
      Architecture.recordIcacheMaintenance, Architecture.icInvalidateBroadcast, hOw, hAw, hMw]

open SeLe4n.Kernel.RobinHood in
/-- **The unmap in place, key by key**: the root holds the address's erase, a
key holding a page table still holds one (its leaf entry the one written), and
every other key is as it was. -/
theorem vspaceUnmapPerformAt_keys {ec : Concurrency.CoreId} {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} {rootId : SeLe4n.ObjId} {st : SystemState} {root : VSpaceRoot}
    (hR : st.objects[rootId]? = some (.vspaceRoot root)) :
    (vspaceUnmapPerformAt ec asid vaddr rootId st).objects[rootId]?
        = some (.vspaceRoot (rootWithoutMapping vaddr root)) ∧
      (∀ x : SeLe4n.ObjId, x ≠ rootId → (∀ t, st.objects[x]? ≠ some (KernelObject.pageTable t)) →
        (vspaceUnmapPerformAt ec asid vaddr rootId st).objects[x]? = st.objects[x]?) ∧
      (∀ (x : SeLe4n.ObjId) (t : PageTableObject), st.objects[x]? = some (KernelObject.pageTable t) →
        ∃ t', (vspaceUnmapPerformAt ec asid vaddr rootId st).objects[x]?
          = some (KernelObject.pageTable t')) := by
  obtain ⟨hO, -, -⟩ := vspaceUnmapPerformAt_fields (ec := ec) (asid := asid) (vaddr := vaddr) hR
  have hOR := SystemState.storeVSpaceRootWith_objects hR (rootWithoutMapping vaddr)
  have hInR : st.objects.findsKey rootId = true :=
    RHTable.findsKey_of_get? (by rw [← RHTable_getElem?_eq_get?]; exact hR)
  have hNe : ∀ x, x ≠ rootId →
      (st.storeVSpaceRootWith rootId (rootWithoutMapping vaddr)).objects[x]? = st.objects[x]? :=
    fun x hx => by
      rw [hOR, RHTable_getElem?_eq_get?,
        RHTable.get?_insert_ne_of_findsKey _ _ hInR (Ne.symm hx), ← RHTable_getElem?_eq_get?]
  have hRR : (st.storeVSpaceRootWith rootId (rootWithoutMapping vaddr)).objects[rootId]?
      = some (.vspaceRoot (rootWithoutMapping vaddr root)) := by
    rw [hOR, RHTable_getElem?_eq_get?, RHTable.get?_insert_self_of_findsKey _ hInR]
  refine ⟨?_, fun x hx hX => ?_, fun x t hT => ?_⟩
  · rw [hO, Architecture.writeSlotEntryState_get?_of_not_table (by decide)
      (fun t h => by rw [hRR] at h; cases h)]
    exact hRR
  · rw [hO, Architecture.writeSlotEntryState_get?_of_not_table (by decide)
      (fun t h => by rw [hNe x hx] at h; exact hX t h)]
    exact hNe x hx
  · have hx : x ≠ rootId := fun e => by subst e; rw [hR] at hT; cases hT
    rw [hO]
    exact Architecture.writeSlotEntryState_table_of_table (by decide) ((hNe x hx).trans hT)

/-- A frame resolution reads threads, CNodes and frames alone. -/
theorem resolveVSpaceMapFrame_congr {s t : SystemState} (tid : SeLe4n.ThreadId)
    (args : Architecture.SyscallArgDecode.VSpaceMapArgs)
    (hT : ∀ id, s.getTcb? id = t.getTcb? id) (hC : ∀ id, s.getCNode? id = t.getCNode? id)
    (hF : ∀ id, s.getFrame? id = t.getFrame? id) :
    resolveVSpaceMapFrame tid args s = resolveVSpaceMapFrame tid args t := by
  unfold resolveVSpaceMapFrame syscallLookupArgumentCap syscallLookupCap syscallResolveCap
  rw [hT]
  split
  · rfl
  · next tcb _ =>
    dsimp only
    simp only [SyscallGate.lookupSlot_mk, lookupSlot_congr_getCNode? s t hC,
      lookupSlotCap_congr_getCNode? s t hC, hF]
    cases lookupSlot tcb args.frame t with
    | error e => rfl
    | ok ref =>
      dsimp only
      cases t.lookupSlotCap ref with
      | none => rfl
      | some cap =>
        dsimp only
        by_cases h1 : capTargetsReservedKernelObject cap = true
        · simp [h1]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]

/-- **The remap's in-place conditions**, read before any write: the unmap of
the address is admitted (`vspaceUnmapAdmittedAt`), and the root holds the
address in one slot only, so the unmap's erase leaves it absent
(`RHTable.keyOnlyAt`).  With the remap's refusals passed
(`vspaceRemapRefusal`), these are what make the map half admitted on the state
the unmap leaves (`vspaceMapAdmittedAt_of_remapInPlace`); where they fail, the
specification refuses (`vspaceMapOrRemapFromFrameCap_of_remapNotInPlace`).
Inline, so the decoded arguments are read as words and no record of them is
built. -/
@[inline] def vspaceRemapInPlaceAt (st : SystemState)
    (args : Architecture.SyscallArgDecode.VSpaceMapArgs) (rootId : SeLe4n.ObjId) : Bool :=
  vspaceUnmapAdmittedAt st args.asid args.vaddr rootId &&
  (match st.getVSpaceRoot? rootId with
   | some root => root.mappings.keyOnlyAt args.vaddr
   | none => false)

/-- What a remap that passes its refusals has established, one fact per check. -/
theorem vspaceRemapRefusal_ok {st : SystemState}
    {args : Architecture.SyscallArgDecode.VSpaceMapArgs} {frameCap : Capability}
    {frame : FrameObject} (h : vspaceRemapRefusal st args frameCap frame = .ok ()) :
    ∃ oid root, Architecture.resolveAsidRoot st args.asid = some (oid, root) ∧
      Architecture.pageMappingAligned args.vaddr frame.base = true ∧
      frameCap.mapAsid = args.asid ∧ frameCap.mapVaddr = args.vaddr ∧
      root.translationReady args.vaddr = true ∧
      frameMappingAdmissible frameCap frame args.perms = .ok () ∧
      args.vaddr.inUserWindow = true ∧
      (∃ p, Architecture.SyscallArgDecode.validateVSpaceMapPermsForMemoryKind frame.base
        args.perms st.machine.memoryMap = .ok p) ∧
      args.vaddr.isCanonical = true ∧
      frame.base.toNat < 2 ^ st.machine.physicalAddressWidth ∧
      args.perms.wxCompliant = true ∧ mapEpochRoomFor frame.mapEpoch = true := by
  unfold vspaceRemapRefusal at h
  split at h
  · cases h
  next oid root hRes =>
  split at h
  · cases h
  next h1 =>
  split at h
  · cases h
  next h2 =>
  split at h
  · cases h
  next h3 =>
  split at h
  · simp at h
  next h4 =>
  split at h
  · cases h
  next hAd =>
  split at h
  · cases h
  next h5 =>
  split at h
  · cases h
  next p hV =>
  split at h
  · cases h
  next h6 =>
  split at h
  · cases h
  next h7 =>
  split at h
  · cases h
  next h8 =>
  split at h
  · cases h
  next h9 =>
  exact ⟨oid, root, hRes, by simpa using h1, by simpa using h2, by simpa using h3,
    by simpa using h4, hAd, by simpa using h5, ⟨p, hV⟩, by simpa using h6, by simpa using h7,
    by simpa using h8, by simpa using h9⟩

/-- A capability whose recorded address its address space no longer maps has
no live mapping. -/
theorem capabilityMappingLive_of_lookup_none {st : SystemState} {cap : Capability}
    {rootId : SeLe4n.ObjId} {root : VSpaceRoot}
    (hRes : Architecture.resolveAsidRoot st cap.mapAsid = some (rootId, root))
    (hL : root.lookup cap.mapVaddr = none) : capabilityMappingLive st cap = false := by
  unfold capabilityMappingLive capabilityMappedPage
  rw [Capability.mapping]
  by_cases hM : cap.mapped = true
  · simp only [hM, ↓reduceIte]
    cases cap.target with
    | object frameId =>
      cases hF : st.getFrame? frameId with
      | none => simp [hF]
      | some f => simp [hF, mappedPageLive, hRes, hL]
    | _ => rfl
  · simp [hM]

open SeLe4n.Kernel.RobinHood in
/-- **A remap's map half is admitted on the state its unmap leaves**: the
refusals passed before the unmap, and the unmap clears exactly the two the
fresh mapping adds — the capability's live record and the address already
mapped — so nothing it leaves behind refuses the map. -/
theorem vspaceMapAdmittedAt_of_remapInPlace (ec : Concurrency.CoreId)
    (args : Architecture.SyscallArgDecode.VSpaceMapArgs) (st : SystemState)
    (frameCap : Capability) (frame : FrameObject) (rootId : SeLe4n.ObjId)
    (hRf : vspaceRemapRefusal st args frameCap frame = .ok ())
    (hIn : vspaceRemapInPlaceAt st args rootId = true) :
    vspaceMapAdmittedAt (vspaceUnmapPerformAt ec args.asid args.vaddr rootId st) args frameCap
      frame rootId = true := by
  obtain ⟨oid, root0, hRes0, hAl, hAs, hVa, hTr, hAd, hWin, ⟨p, hV⟩, hCan, hPa, hWx, hRoom⟩ :=
    vspaceRemapRefusal_ok hRf
  unfold vspaceRemapInPlaceAt at hIn
  simp only [Bool.and_eq_true] at hIn
  obtain ⟨hU, hK⟩ := hIn
  unfold vspaceUnmapAdmittedAt at hU
  cases hGR : st.getVSpaceRoot? rootId with
  | none => simp [hGR] at hU
  | some root =>
  have hR : st.objects[rootId]? = some (.vspaceRoot root) :=
    (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).1 hGR
  simp only [hGR, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hU hK
  obtain ⟨⟨⟨hRA, hNI⟩, -⟩, hH⟩ := hU
  have hRes := resolveAsidRoot_of_holds hNI hH hR hRA
  rw [hRes] at hRes0
  have hEq := Option.some.inj hRes0
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨hE1, hE2⟩ := hEq
  subst hE2
  subst hE1
  obtain ⟨-, hA, hM⟩ := vspaceUnmapPerformAt_fields (ec := ec) (vaddr := args.vaddr)
    (asid := args.asid) hR
  obtain ⟨hR0, hNeT, hTT⟩ := vspaceUnmapPerformAt_keys (ec := ec) (vaddr := args.vaddr)
    (asid := args.asid) hR
  have hGR0 : (vspaceUnmapPerformAt ec args.asid args.vaddr rootId st).getVSpaceRoot? rootId =
      some (rootWithoutMapping args.vaddr root) :=
    (SystemState.getVSpaceRoot?_eq_some_iff _ rootId _).2 hR0
  -- WS-SX SX53.2 part 8: the unmap rewrites one root, so every pool object is kept.
  have hP0 : ∀ oid, (vspaceUnmapPerformAt ec args.asid args.vaddr rootId st).asidPoolAt? oid =
      st.asidPoolAt? oid := fun oid => by
    unfold SystemState.asidPoolAt?
    by_cases hk : rootId = oid
    · subst hk; rw [hR0, hR]
    · by_cases hX : ∃ t, st.objects[oid]? = some (KernelObject.pageTable t)
      · obtain ⟨t, hT⟩ := hX
        obtain ⟨t', hT'⟩ := hTT oid t hT
        rw [hT', hT]
      · rw [hNeT oid (Ne.symm hk) (fun t h => hX ⟨t, h⟩)]
  have hH0 : (vspaceUnmapPerformAt ec args.asid args.vaddr rootId st).asidHolds
      args.asid rootId = true := by
    refine SystemState.asidHolds_of_asidLookup ?_
    rw [SystemState.asidLookup_congr (SystemState.asidPoolView_congr hA hP0)]
    exact SystemState.asidLookup_of_asidHolds hH
  have hRes0 := resolveAsidRoot_of_holds hNI hH0 hR0 hRA
  have hErase : (rootWithoutMapping args.vaddr root).mappings[args.vaddr]? = none := by
    rw [RHTable_getElem?_eq_get?]
    exact RHTable.get?_erase_self_of_keyOnlyAt _ _ hK
  have hNotLive : capabilityMappingLive (vspaceUnmapPerformAt ec args.asid args.vaddr rootId st)
      frameCap = false :=
    capabilityMappingLive_of_lookup_none (by rw [hAs]; exact hRes0)
      (by rw [hVa]; exact hErase)
  have hTr0 : (rootWithoutMapping args.vaddr root).translationReady args.vaddr = true := hTr
  have hA0 : (rootWithoutMapping args.vaddr root).asid = args.asid := hRA
  unfold Architecture.pageMappingAligned at hAl
  simp only [Bool.and_eq_true] at hAl
  unfold vspaceMapAdmittedAt
  rw [hAd, hNotLive, hM, hV, hGR0]
  simp [Architecture.asidTranslationReady, hRes0, hErase, hTr0, hWin, hCan, hPa, hWx,
    Architecture.pageMappingAligned, hAl.1, hAl.2, hA0, hNI, hH0, hRoom]

open SeLe4n.Kernel.RobinHood in
/-- **An admitted remap is its writes**: the unmap in place, then the map in
place on the state it leaves — no refusal after the first write. -/
theorem vspaceMapOrRemapFromFrameCap_of_remapAdmitted (tid : SeLe4n.ThreadId)
    (ec : Concurrency.CoreId) (args : Architecture.SyscallArgDecode.VSpaceMapArgs)
    (st : SystemState) (frameSlot : CSpaceAddr) (frameCap : Capability) (frame : FrameObject)
    (rootId : SeLe4n.ObjId)
    (hRes : resolveVSpaceMapFrame tid args st = .ok (frameSlot, frameCap, frame))
    (hLive : capabilityMappingLive st frameCap = true)
    (hRf : vspaceRemapRefusal st args frameCap frame = .ok ())
    (hIn : vspaceRemapInPlaceAt st args rootId = true) :
    vspaceMapOrRemapFromFrameCap tid ec args st =
      .ok ((), vspaceMapPerformAt ec args.asid args.vaddr frame.base args.perms rootId
        (frameCapObjId frameCap) frameSlot.cnode frameSlot.slot
        (vspaceUnmapPerformAt ec args.asid args.vaddr rootId st)) := by
  have hMA := vspaceMapAdmittedAt_of_remapInPlace ec args st frameCap frame rootId hRf hIn
  have hIn' := hIn
  unfold vspaceRemapInPlaceAt at hIn'
  simp only [Bool.and_eq_true] at hIn'
  obtain ⟨hU, hK⟩ := hIn'
  have hU' := hU
  unfold vspaceUnmapAdmittedAt at hU'
  cases hGR : st.getVSpaceRoot? rootId with
  | none => simp [hGR] at hU'
  | some root =>
  have hR : st.objects[rootId]? = some (.vspaceRoot root) :=
    (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).1 hGR
  simp only [hGR, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hU'
  obtain ⟨⟨⟨hRA, hVa⟩, -⟩, hH⟩ := hU'
  obtain ⟨hR0, hNeT, hTT⟩ := vspaceUnmapPerformAt_keys (ec := ec) (vaddr := args.vaddr)
    (asid := args.asid) hR
  have hOnce : remapAddressHeldOnce st args = true := by
    unfold remapAddressHeldOnce
    rw [resolveAsidRoot_of_holds hVa hH hR hRA]
    simpa [hGR] using hK
  let st0 := vspaceUnmapPerformAt ec args.asid args.vaddr rootId st
  have hGet : ∀ id, st0.objects[id]? = st.objects[id]? ∨
      (id = rootId ∧ st0.objects[id]? = some (.vspaceRoot (rootWithoutMapping args.vaddr root))) ∨
      (∃ t t', st.objects[id]? = some (KernelObject.pageTable t) ∧
        st0.objects[id]? = some (KernelObject.pageTable t')) := by
    intro id
    by_cases hEq : id = rootId
    · subst hEq; exact .inr (.inl ⟨rfl, hR0⟩)
    · by_cases hX : ∃ t, st.objects[id]? = some (KernelObject.pageTable t)
      · obtain ⟨t, hT⟩ := hX
        obtain ⟨t', hT'⟩ := hTT id t hT
        exact .inr (.inr ⟨t, t', hT, hT'⟩)
      · exact .inl (hNeT id hEq (fun t h => hX ⟨t, h⟩))
  have hT : ∀ id, st0.getTcb? id = st.getTcb? id := by
    intro id; unfold SystemState.getTcb?
    rcases hGet id.toObjId with h | ⟨h0, h⟩ | ⟨t, t', h1, h2⟩
    · rw [h]
    · rw [h, h0, hR]
    · rw [h2, h1]
  have hCn : ∀ id, st0.getCNode? id = st.getCNode? id := by
    intro id; unfold SystemState.getCNode?
    rcases hGet id with h | ⟨rfl, h⟩ | ⟨t, t', h1, h2⟩
    · rw [h]
    · rw [h, hR]
    · rw [h2, h1]
  have hF : ∀ id, st0.getFrame? id = st.getFrame? id := by
    intro id; unfold SystemState.getFrame?
    rcases hGet id with h | ⟨rfl, h⟩ | ⟨t, t', h1, h2⟩
    · rw [h]
    · rw [h, hR]
    · rw [h2, h1]
  have hRes0 : resolveVSpaceMapFrame tid args st0 = .ok (frameSlot, frameCap, frame) := by
    rw [resolveVSpaceMapFrame_congr tid args hT hCn hF]; exact hRes
  unfold vspaceMapOrRemapFromFrameCap
  rw [hRes]
  simp only [hLive, ↓reduceIte, hRf, hOnce, Bool.not_true, Bool.false_eq_true]
  rw [vspaceUnmapPageWithShootdownAndIcacheBroadcast_of_admitted ec args.asid args.vaddr rootId st hU]
  exact vspaceMapFromFrameCap_of_admitted tid ec args _ frameSlot frameCap frame rootId hRes0 hMA

/-- **An admitted fresh map through the remap's entry is its writes**: its
checks read the capability's record as not in place, so the call is the fresh
mapping (`vspaceMapFromFrameCap_of_admitted`). -/
theorem vspaceMapOrRemapFromFrameCap_of_admitted (tid : SeLe4n.ThreadId)
    (ec : Concurrency.CoreId) (args : Architecture.SyscallArgDecode.VSpaceMapArgs)
    (st : SystemState) (frameSlot : CSpaceAddr) (frameCap : Capability) (frame : FrameObject)
    (rootId : SeLe4n.ObjId)
    (hRes : resolveVSpaceMapFrame tid args st = .ok (frameSlot, frameCap, frame))
    (hA : vspaceMapAdmittedAt st args frameCap frame rootId = true) :
    vspaceMapOrRemapFromFrameCap tid ec args st =
      .ok ((), vspaceMapPerformAt ec args.asid args.vaddr frame.base args.perms rootId
        (frameCapObjId frameCap) frameSlot.cnode frameSlot.slot st) := by
  have hLive : capabilityMappingLive st frameCap = false := by
    have h := hA
    unfold vspaceMapAdmittedAt at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1.1.1.1.1.1.1.1.1.2
  unfold vspaceMapOrRemapFromFrameCap
  rw [hRes]
  simp only [hLive, Bool.false_eq_true, ↓reduceIte]
  exact vspaceMapFromFrameCap_of_admitted tid ec args st frameSlot frameCap frame rootId hRes hA

/-- **A remap past its refusals takes its mapping down in place**: the root the
operands resolve carries the ASID, the ASID bindings name it, and the
capability's live record is the address the call names, so the root maps it. -/
theorem vspaceUnmapAdmittedAt_of_remap {st : SystemState}
    {args : Architecture.SyscallArgDecode.VSpaceMapArgs} {frameCap : Capability}
    {frame : FrameObject} {rootId : SeLe4n.ObjId} {r : VSpaceRoot}
    (hRA : Architecture.resolveAsidRoot st args.asid = some (rootId, r))
    (hLive : capabilityMappingLive st frameCap = true)
    (hRf : vspaceRemapRefusal st args frameCap frame = .ok ()) :
    vspaceUnmapAdmittedAt st args.asid args.vaddr rootId = true := by
  obtain ⟨_, _, _, _, hAs, hVa, -⟩ := vspaceRemapRefusal_ok hRf
  obtain ⟨hLk, hObj, hA⟩ :=
    Architecture.resolveAsidRoot_some_implies_obj st args.asid rootId r hRA
  have hV := Architecture.resolveAsidRoot_some_ne_invalid hRA
  have hGR : st.getVSpaceRoot? rootId = some r := by
    simp only [SystemState.getVSpaceRoot?, hObj]
  have hM : (r.mappings[args.vaddr]?).isSome = true := by
    cases hL : r.mappings[args.vaddr]? with
    | some _ => rfl
    | none =>
      have hF := capabilityMappingLive_of_lookup_none (cap := frameCap)
        (by rw [hAs]; exact hRA) (by rw [hVa]; exact hL)
      rw [hLive] at hF
      cases hF
  unfold vspaceUnmapAdmittedAt
  simp [hGR, hA, hV, hM, SystemState.asidHolds_of_asidLookup hLk]

/-- **A remap whose address its root's table holds twice is refused**, before
any write: past its refusals the take-down is admitted
(`vspaceUnmapAdmittedAt_of_remap`), so the in-place conditions fail only where
the table holds the address in more than one slot (`remapAddressHeldOnce`),
which no table with no duplicate key does (`RHTable.keyOnlyAt_of_get?`). -/
theorem vspaceMapOrRemapFromFrameCap_of_remapNotInPlace (tid : SeLe4n.ThreadId)
    (ec : Concurrency.CoreId) (args : Architecture.SyscallArgDecode.VSpaceMapArgs)
    (st : SystemState) (frameSlot : CSpaceAddr) (frameCap : Capability) (frame : FrameObject)
    (rootId : SeLe4n.ObjId) (r : VSpaceRoot)
    (hRes : resolveVSpaceMapFrame tid args st = .ok (frameSlot, frameCap, frame))
    (hLive : capabilityMappingLive st frameCap = true)
    (hRf : vspaceRemapRefusal st args frameCap frame = .ok ())
    (hRA : Architecture.resolveAsidRoot st args.asid = some (rootId, r))
    (hIn : vspaceRemapInPlaceAt st args rootId = false) :
    vspaceMapOrRemapFromFrameCap tid ec args st = .error .illegalState := by
  have hU := vspaceUnmapAdmittedAt_of_remap hRA hLive hRf
  obtain ⟨-, hObj, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st args.asid rootId r hRA
  have hGR : st.getVSpaceRoot? rootId = some r := by
    simp only [SystemState.getVSpaceRoot?, hObj]
  have hOnce : remapAddressHeldOnce st args = false := by
    unfold vspaceRemapInPlaceAt at hIn
    unfold remapAddressHeldOnce
    rw [hRA]
    simpa [hU, hGR] using hIn
  unfold vspaceMapOrRemapFromFrameCap
  simp only [hRes, hLive, ↓reduceIte, hRf, hOnce, Bool.not_false]

end SeLe4n.Kernel
