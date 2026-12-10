-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.ArmOperationNonInterference
import SeLe4n.Kernel.Lifecycle.Operations.RetypeWindowAdmission
import SeLe4n.Kernel.Architecture.AsidControlMakePool

/-!
# The retype arm, stated over its operation

The `.untypedRetype` arm's projection over the window it carves (WS-SX SX52):
each carve's stores (the untyped's record, the new object, the capability's
free index, the destination's capability), its scrub of the carved page and its
derivation edge, carve by carve through the window's frame
(`RetypeWindowFrame`), at a hidden untyped whose region is hidden memory and
hidden source and destination CNodes.  The child ids are no premise: the kernel
draws them from the untyped's id range (`windowObjId`, WS-SX SX53.1), and a
range carries one label (`idPoolsLabelled`), so they are hidden with the
untyped (`windowObjId_hidden`).  The draw pops that range's free list, which
the projection shows only where the range is observable (`projectFreeIds`), so
it is invisible too (`projectFreeIds_drawObjIds`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

/-- **What a retype window writes, hidden**: the CNode holding the untyped
capability (its free index), the destination CNode (the new capabilities), and
the untyped the capability names with every byte of its region (the record of
its children, and the pages a frame, a VSpace root or a table zeroes).  The ids
the window draws for its objects need no clause: they come from the untyped's
own id range, which carries its label (`windowObjId_hidden`). -/
def untypedRetypeWindowHidden (ctx : LabelingContext) (observer : IfObserver)
    (st : SystemState) (src dst : CSpaceAddr) : Prop :=
  objectObservable ctx observer src.cnode = false ∧
  objectObservable ctx observer dst.cnode = false ∧
  ∀ cap U ut, SystemState.lookupSlotCap st src = some cap → cap.target = .object U →
    st.getUntyped? U = some ut →
    objectObservable ctx observer U = false ∧
    ∀ a : SeLe4n.PAddr, ut.regionBase.toNat ≤ a.toNat →
      a.toNat < ut.regionBase.toNat + ut.regionSize →
      memoryAddressObservable ctx observer a = false

section RetypeProjection

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **The ids a window draws out of a hidden untyped are hidden**: each is a
free id of the range holding the untyped (`drawnObjId?_eq_windowObjId`), and a
labelled range gives every id it holds the label of its first, so the
untyped's. -/
theorem windowObjId_hidden {st : SystemState} {U : SeLe4n.ObjId} {m : Nat}
    (hL : idPoolsLabelled ctx st) (hU : objectObservable ctx observer U = false)
    (hm : m < drawableObjIds st.idPools U) :
    objectObservable ctx observer (windowObjId st.idPools U m) = false := by
  have h := drawnObjId?_eq_windowObjId hm
  generalize windowObjId st.idPools U m = x at h ⊢
  unfold drawnObjId? at h
  split at h
  · cases h
  · next k hk =>
    split at h
    · cases h
    · next p hp =>
      obtain ⟨q, hq, hUq⟩ := poolIndexOf?_holds hk
      rw [hp] at hq
      obtain rfl := Option.some.inj hq
      have hx := p.inRange x (ObjIdPool.peek_mem h)
      have hxq : p.holds x = true := by
        unfold ObjIdPool.holds; simp [hx.1, hx.2]
      unfold objectObservable at hU ⊢
      rw [hL k p hp x hxq, ← hL k p hp U hUq]; exact hU

/-- **Zeroing a hidden memory range is invisible**: only the bytes in the range
change, and no view reads them. -/
theorem zeroMemoryRange_preserves_projection {s : SystemState} {base : SeLe4n.PAddr} {n : Nat}
    {pw : SeLe4n.Kernel.Architecture.PhysicalWriteLedger} {pd : Bool}
    (hMem : ∀ a : SeLe4n.PAddr, base.toNat ≤ a.toNat → a.toNat < base.toNat + n →
      memoryAddressObservable ctx observer a = false) :
    projectState ctx observer
        { s with machine := SeLe4n.zeroMemoryRange s.machine base n, physicalWrites := pw,
                 physicalWritesDrained := pd } =
      projectState ctx observer s := by
  simp only [projectState]
  congr 1
  funext a
  simp only [projectMemory, SeLe4n.zeroMemoryRange]
  by_cases h : memoryAddressObservable ctx observer a = true
  · have hNot : ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + n) := fun ⟨h1, h2⟩ => by
      rw [hMem a h1 h2] at h; cases h
    simp [h, hNot]
  · simp [h]

/-- **A carve's scrub is invisible** when the bytes from the carve index to the
end of the carved object are hidden memory: a frame, a VSpace root and a table
page zero their page, which is the object, and every other kind writes nothing. -/
theorem CarveRequest.scrub_preserves_projection {s : SystemState} {ut : UntypedObject}
    {idx : Nat} {req : CarveRequest}
    (hMem : ∀ a : SeLe4n.PAddr, ut.regionBase.toNat + idx ≤ a.toNat →
      a.toNat < ut.regionBase.toNat + idx + req.size →
      memoryAddressObservable ctx observer a = false) :
    projectState ctx observer (req.scrub s ut idx) = projectState ctx observer s := by
  cases req with
  | frame =>
    simp only [CarveRequest.scrub, carveZeroFrame]
    split
    · rfl
    · exact zeroMemoryRange_preserves_projection hMem
  | vspaceRoot => exact zeroMemoryRange_preserves_projection hMem
  | pageTable => exact zeroMemoryRange_preserves_projection hMem
  | _ => rfl

/-- **A store through `storedState` at a hidden object is invisible**, and keeps
the object table well formed. -/
theorem storedState_preserves_projection {s : SystemState} {id : SeLe4n.ObjId}
    {obj : KernelObject} (hHigh : objectObservable ctx observer id = false)
    (hInv : s.objects.invExt) :
    projectState ctx observer (storedState id obj s) = projectState ctx observer s ∧
      (storedState id obj s).objects.invExt := by
  unfold storedState
  split
  · next st' h =>
    exact ⟨storeObject_preserves_projection ctx observer s st' id obj hHigh hInv h,
      storeObject_preserves_objects_invExt s st' id obj hInv h⟩
  · exact ⟨rfl, hInv⟩

/-- **A CNode rewrite in place at a hidden CNode is invisible**, and keeps the
object table well formed. -/
theorem storeCNodeWith_preserves_projection {s : SystemState} {id : SeLe4n.ObjId}
    {f : CNode → CNode} (hHigh : objectObservable ctx observer id = false)
    (hInv : s.objects.invExt) :
    projectState ctx observer (s.storeCNodeWith id f) = projectState ctx observer s ∧
      (s.storeCNodeWith id f).objects.invExt := by
  cases h : s.objects[id]? with
  | none =>
    have e : s.storeCNodeWith id f = s := by unfold SystemState.storeCNodeWith; rw [h]
    rw [e]; exact ⟨rfl, hInv⟩
  | some o =>
    cases o with
    | cnode cn =>
      have hS := SystemState.storeObject_cnode_eq_storeCNodeWith h f
      exact ⟨storeObject_preserves_projection ctx observer s _ id _ hHigh hInv hS,
        storeObject_preserves_objects_invExt s _ id _ hInv hS⟩
    | _ =>
      have e : s.storeCNodeWith id f = s := by unfold SystemState.storeCNodeWith; rw [h]
      rw [e]; exact ⟨rfl, hInv⟩

/-- **One carve is invisible** at a hidden untyped, a hidden new object, hidden
source and destination CNodes, and hidden memory from the carve index to the end
of the carved object: the untyped's record, the new object, the capability's
free index, the scrub, the destination's capability and the derivation edge. -/
theorem untypedRetypePerformAt_preserves_projection {src dst : CSpaceAddr}
    {childId U : SeLe4n.ObjId} {req : CarveRequest} {s : SystemState} {cap : Capability}
    {ut : UntypedObject}
    (hL : SystemState.lookupSlotCap s src = some cap) (hT : cap.target = .object U)
    (hU : s.getUntyped? U = some ut) (hInv : s.objects.invExt)
    (hUHigh : objectObservable ctx observer U = false)
    (hChildHigh : objectObservable ctx observer childId = false)
    (hSrcHigh : objectObservable ctx observer src.cnode = false)
    (hDstHigh : objectObservable ctx observer dst.cnode = false)
    (hMem : ∀ a : SeLe4n.PAddr,
      ut.regionBase.toNat + req.carveIndex ut (retypeFreeIndex s src cap) ≤ a.toNat →
      a.toNat < ut.regionBase.toNat + req.carveIndex ut (retypeFreeIndex s src cap) + req.size →
      memoryAddressObservable ctx observer a = false) :
    projectState ctx observer (untypedRetypePerformAt src dst childId req s) =
        projectState ctx observer s ∧
      (untypedRetypePerformAt src dst childId req s).objects.invExt := by
  rw [untypedRetypePerformAt_eq hL hT hU]
  generalize req.carveIndex ut (retypeFreeIndex s src cap) = k at hMem ⊢
  have h1 := storedState_preserves_projection (ctx := ctx) (observer := observer)
    (obj := .untyped (ut.allocated k childId req.size)) hUHigh hInv
  generalize storedState U (.untyped (ut.allocated k childId req.size)) s = s1 at h1 ⊢
  have h2 := storedState_preserves_projection (ctx := ctx) (observer := observer) (s := s1)
    (obj := req.object U childId ut k) hChildHigh h1.2
  generalize storedState childId (req.object U childId ut k) s1 = s2 at h2 ⊢
  have h3 := storeCNodeWith_preserves_projection (ctx := ctx) (observer := observer) (s := s2)
    (f := (·.setFreeIndex src.slot (k + req.size))) hSrcHigh h2.2
  generalize s2.storeCNodeWith src.cnode (·.setFreeIndex src.slot (k + req.size)) = s3 at h3 ⊢
  have h4 := CarveRequest.scrub_preserves_projection (ctx := ctx) (observer := observer)
    (s := s3) (ut := ut) (idx := k) (req := req) hMem
  have h4i : (req.scrub s3 ut k).objects.invExt := by
    rw [CarveRequest.scrub_objects]; exact h3.2
  generalize req.scrub s3 ut k = s4 at h4 h4i ⊢
  have h5 := storeCNodeWith_preserves_projection (ctx := ctx) (observer := observer) (s := s4)
    (f := (·.insert dst.slot (req.capability childId))) hDstHigh h4i
  generalize s4.storeCNodeWith dst.cnode (·.insert dst.slot (req.capability childId)) = s5 at h5 ⊢
  refine ⟨?_, (SystemState.cdtAddChild_agreeObjects h5.2 _ _ _).2⟩
  rw [projectState_cdtAddChild ctx observer _ _ _ _ h5.2, h5.1, h4, h3.1, h2.1, h1.1]

/-- **A window's carves are invisible**, carve by carve through the window's
frame: carve `j` runs at the untyped the window named, whose region is the one
it started with, at index `a0 + j * size` inside it, so its object's bytes are
hidden memory when the region is. -/
theorem untypedRetypeWindowCarves_preserves_projection {st : SystemState}
    {src dst : CSpaceAddr} {ids : Nat → SeLe4n.ObjId} {U : SeLe4n.ObjId} {req : CarveRequest}
    {count : Nat} {ut0 : UntypedObject} {a0 : Nat}
    (C : RetypeWindowChecks st ids U req count ut0 a0)
    (hUHigh : objectObservable ctx observer U = false)
    (hSrcHigh : objectObservable ctx observer src.cnode = false)
    (hDstHigh : objectObservable ctx observer dst.cnode = false)
    (hKids : ∀ m, m < count → objectObservable ctx observer (ids m) = false)
    (hMem : ∀ a : SeLe4n.PAddr, ut0.regionBase.toNat ≤ a.toNat →
      a.toNat < ut0.regionBase.toNat + ut0.regionSize →
      memoryAddressObservable ctx observer a = false) :
    ∀ (k j : Nat) (s : SystemState) (cap : Capability) (ut : UntypedObject), j + k = count →
      RetypeWindowFrame st src dst ids U req count ut0 a0 j s cap ut → s.objects.invExt →
      projectState ctx observer (untypedRetypeWindowCarves src dst ids req j k s) =
        projectState ctx observer s
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, j, s, cap, ut, hjk, F, hInv => by
    obtain ⟨-, F'⟩ := F.step C (by omega)
    have hIdx : req.carveIndex ut (retypeFreeIndex s src cap) = a0 + j * req.size := by
      unfold CarveRequest.carveIndex; exact F.index
    have hle : j * req.size + req.size ≤ count * req.size := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have hFits := C.fits
    have hP := untypedRetypePerformAt_preserves_projection (ctx := ctx) (observer := observer)
      (req := req) (dst := retypeChildSlot dst j) (childId := ids j)
      F.lookup F.target F.untyped hInv hUHigh (hKids j (by omega)) hSrcHigh hDstHigh (by
        intro a h1 h2
        rw [hIdx] at h1 h2
        have hb := F.base
        have hr := F.regionSize
        apply hMem a
        · rw [← hb]; omega
        · rw [← hb, ← hr]; omega)
    unfold untypedRetypeWindowCarves
    exact (untypedRetypeWindowCarves_preserves_projection C hUHigh hSrcHigh hDstHigh hKids hMem
      k (j + 1) _ _ _ (by omega) F' hP.2).trans hP.1

/-- **A retype window is invisible** when what it writes is hidden
(`untypedRetypeWindowHidden`): a refused window writes nothing, and an admitted
one is its carves (`untypedRetypeWindowWrites_eq_carves_of_frame`), from the
frame its checks establish (`untypedRetypeWindowRefusal_none_frame`). -/
theorem untypedRetypeWindow_preserves_projection {src dst : CSpaceAddr}
    {req : CarveRequest} {count : Nat} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (hB : st.bookkeepingAgrees) (hShape : st.CapTreeShape)
    (hLabelled : idPoolsLabelled ctx st)
    (hHidden : untypedRetypeWindowHidden ctx observer st src dst)
    (h : untypedRetypeWindow src dst req count st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨hR, rfl⟩ := untypedRetypeWindow_ok h
  have hDraw := untypedRetypeWindowRefusal_none_drawable hR
  obtain ⟨U, ut0, cap, a0, hU, C, F⟩ := untypedRetypeWindowRefusal_none_frame hInv hB hShape hR
  obtain ⟨hS, hD, hUt⟩ := hHidden
  obtain ⟨hUH, hM⟩ := hUt cap U ut0 F.lookup F.target F.untyped
  rw [hU] at hDraw
  have hK : ∀ m, m < count → objectObservable ctx observer (windowObjId st.idPools U m) = false :=
    fun m hm => windowObjId_hidden hLabelled hUH (by omega)
  have hW : projectState ctx observer
      (untypedRetypeWindowWrites src dst (windowObjId st.idPools U) req 0 count st) =
        projectState ctx observer st := by
    rw [untypedRetypeWindowWrites_eq_carves_of_frame C count 0 st cap ut0 (by omega) F]
    exact untypedRetypeWindowCarves_preserves_projection C hUH hS hD hK hM count 0 st cap ut0
      (by omega) F hInv
  have hWP := untypedRetypeWindowWrites_idPools src dst (windowObjId st.idPools U) req 0 count st
  unfold untypedRetypeWindowResult
  rw [hU]
  generalize untypedRetypeWindowWrites src dst (windowObjId st.idPools U) req 0 count st = W
    at hW hWP ⊢
  refine (projectState_setIdPools ctx observer W _ ?_).trans hW
  exact projectFreeIds_drawObjIds (idPoolsLabelled_of_idPools_eq hLabelled hWP) hUH
    (by rw [hWP])

/-- **WS-SX SX53.2 part 6, part 8: `.asidControlMakePool` is invisible** when
the window it carves the pool object through writes only hidden state
(`untypedRetypeWindowHidden`, the `.untypedRetype` arm's premise): the pool is
the window's one carve (`untypedRetypeWindow_preserves_projection`), at the
first free id of the untyped's range, which carries the untyped's label
(`idPoolsLabelled`, `windowObjId_hidden`), so the table write names an object
the observer cannot see in a free slot (`projectAsidPools_makePool_hidden`). -/
theorem asidControlMakePool_preserves_projection {st st' : SystemState}
    {parent : CSpaceAddr} {rootCap? : Option Capability} {index : SeLe4n.CPtr} {depth : Nat}
    (hReady : st.retypeReady) (hLabelled : idPoolsLabelled ctx st)
    (hHidden : ∀ dst, Architecture.asidControlDstSlot rootCap? index depth st = .ok dst →
      untypedRetypeWindowHidden ctx observer st parent dst)
    (hStep : Architecture.asidControlMakePool parent rootCap? index depth st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨cap, u, ut, dst, k, hL, hT, hG, -, -, -, hD, -, -, -, hFree, hW, rfl⟩ :=
    Architecture.asidControlMakePool_ok_decompose hStep
  have hWin : untypedRetypeWindow parent dst (.asidPool k) 1 st =
      .ok ((), untypedRetypeWindowResult parent dst (.asidPool k) 1 st) := by
    unfold untypedRetypeWindow; rw [hW]
  have hP := untypedRetypeWindow_preserves_projection hReady.objectsInv hReady.bookkeeping
    hReady.shape hLabelled (hHidden dst hD) hWin
  obtain ⟨-, -, hUt⟩ := hHidden dst hD
  have hUH := (hUt cap u ut hL hT hG).1
  have hU : windowUntypedId st parent = u := by
    unfold windowUntypedId; rw [hL]; simp only [hT]
  have hDraw := untypedRetypeWindowRefusal_none_drawable hW
  rw [hU] at hDraw
  have hOid : objectObservable ctx observer (Architecture.asidControlPoolObjId st parent) = false := by
    unfold Architecture.asidControlPoolObjId; rw [hU]
    exact windowObjId_hidden hLabelled hUH (by omega)
  have hTbl := (Architecture.asidPoolWindow_poolMade hReady hW).1
  generalize untypedRetypeWindowResult parent dst (.asidPool k) 1 st = W at hP hTbl ⊢
  have hA : projectAsidPools ctx observer
      (Architecture.withAsidPoolMade W k (Architecture.asidControlPoolObjId st parent)) =
      projectAsidPools ctx observer W :=
    projectAsidPools_makePool_hidden ctx observer hOid (by rw [hTbl]; exact hFree) rfl
  refine Eq.trans ?_ hP
  unfold projectState
  rw [hA]
  rfl

/-- **The `.untypedRetype` arm's operation (`untypedRetypeFromCap`) is
invisible** when the window it resolves writes only hidden state
(`untypedRetypeWindowHidden`): every decode and slot check refuses in the state
it was handed, and an admitted window is
`untypedRetypeWindow_preserves_projection`. -/
theorem untypedRetypeFromCap_preserves_projection {tid : SeLe4n.ThreadId} {ec : CoreId}
    {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr}
    {args? : Except KernelError Architecture.SyscallArgDecode.UntypedRetypeArgs} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (hB : st.bookkeepingAgrees) (hShape : st.CapTreeShape)
    (hLabelled : idPoolsLabelled ctx st)
    (hHidden : ∀ rootAddr args src dst, root? = some rootAddr → args? = .ok args →
      resolveRetypeSlots tid srcAddr rootAddr args.nodeIndex args.nodeDepth args.nodeOffset
        args.numObjects st = .ok (src, dst) →
      untypedRetypeWindowHidden ctx observer st src dst)
    (h : untypedRetypeFromCap tid ec srcAddr root? args? st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold untypedRetypeFromCap at h
  cases hRoot : root? with
  | none => rw [hRoot] at h; cases h
  | some rootAddr =>
    rw [hRoot] at h
    cases hArgs : args? with
    | error e => rw [hArgs] at h; cases h
    | ok args =>
      rw [hArgs] at h
      simp only at h
      cases hReq : carveRequestOf? st ec args.newType args.sizeBits with
      | error e => rw [hReq] at h; cases h
      | ok req =>
        rw [hReq] at h
        simp only at h
        cases hS : resolveRetypeSlots tid srcAddr rootAddr args.nodeIndex args.nodeDepth
            args.nodeOffset args.numObjects st with
        | error e => rw [hS] at h; cases h
        | ok pr =>
          obtain ⟨src, dst⟩ := pr
          rw [hS] at h
          simp only at h
          exact untypedRetypeWindow_preserves_projection hInv hB hShape hLabelled
            (hHidden rootAddr args src dst hRoot hArgs hS) h

end RetypeProjection

end SeLe4n.Kernel
