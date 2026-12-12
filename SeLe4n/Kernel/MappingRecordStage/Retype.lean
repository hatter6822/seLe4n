-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.MappingRecordStage.Basic
import SeLe4n.Kernel.Capability.Invariant.Preservation.Bookkeeping

/-! # The carve keeps the mappings recorded

A carve (`untypedRetypeObject`) writes its untyped's watermark, stores its child
at an id no object held, sets the authority capability's free index, scrubs the
child's memory, inserts the child's capability into an empty slot and records the
derivation edge.  Only the child's store adds an object, and the child holds no
live mapping: a carved address space has a fresh ASID and no mapping epoch
(`untypedNextVSpaceRoot`), so it adds no mapping to record, a carved thread's
space slots are empty (`carvedTcb`), so it adds no thread slot's record, and
every frame and every capability already recording a mapping keeps its key
(`liveMappingsRecorded.of_freshObject`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Model.SystemState (MappingStage)

/-- **A carved object holds no mapping epoch**: only a carved address space is
a root, and it is carved with an empty epoch table. -/
theorem CarveRequest.object_noMappingEpoch (untypedId childId : SeLe4n.ObjId)
    (ut : UntypedObject) (idx : Nat) (req : CarveRequest) :
    ∀ root, req.object untypedId childId ut idx = .vspaceRoot root →
      ∀ (v : SeLe4n.VAddr) (e : Nat), root.mappingEpochs[v]? = some e → False := by
  intro root hR v e hE
  cases req <;> simp only [CarveRequest.object] at hR <;> try cases hR
  rw [show (untypedNextVSpaceRoot ut idx).mappingEpochs[v]? = none from
    SeLe4n.Kernel.RobinHood.RHTable.getElem?_empty _ _ v] at hE
  cases hE

/-- **A carved thread's space slots are empty** (`carvedTcb`: seL4's
`createObject` makes a thread whose `tcbCTable` and `tcbVTable` hold null
capabilities), so they record no mapping. -/
theorem CarveRequest.object_threadSlotsEmpty (untypedId childId : SeLe4n.ObjId)
    (ut : UntypedObject) (idx : Nat) (req : CarveRequest) :
    ∀ t, req.object untypedId childId ut idx = .tcb t →
      ∀ (s : SeLe4n.Slot) (cap : Capability), t.spaceSlotCap s = some cap → cap.mapping = none := by
  intro t hT s cap hc
  cases req <;> simp only [CarveRequest.object] at hT <;> try cases hT
  unfold TCB.spaceSlotCap at hc
  split at hc
  · next hs =>
    have : s.toNat = 0 ∨ s.toNat = 1 ∨ s.toNat = 2 ∨ s.toNat = 3 := by omega
    rcases this with h | h | h | h <;> simp [carvedTcb, h] at hc
  · cases hc

/-- WS-SX SX53.2 part 8: **a carved object binds nothing**: a carved pool
object's entries are all empty (`AsidPoolTable.freshPool`), as seL4's
`createObject` zeroes a new pool. -/
theorem CarveRequest.object_poolBindsNothing (untypedId childId : SeLe4n.ObjId)
    (ut : UntypedObject) (idx : Nat) (req : CarveRequest) :
    ∀ p, req.object untypedId childId ut idx = .asidPool p →
      ∀ a, p.entries.root? a = none := by
  intro p hP a
  cases req <;> simp only [CarveRequest.object] at hP <;> try cases hP
  simp [AsidPoolEntries.root?, asidEntryRoot?]

/-- WS-SX SX53.2 part 8: **a store at a fresh id of an object binding nothing
binds no new ASID**: the table is kept, every other object is kept, and a pool
object stored there has no entry, so a slot naming the fresh id binds nothing
after the store either. -/
theorem asidBindingsSub_of_freshStore {st st' : SystemState} {id : SeLe4n.ObjId}
    {obj : KernelObject} (hA : st'.asidPools = st.asidPools)
    (hNew : st'.objects[id]? = some obj)
    (hNe : ∀ j, j ≠ id → st'.objects[j]? = st.objects[j]?)
    (hEmpty : ∀ p, obj = .asidPool p → ∀ a, p.entries.root? a = none) :
    SystemState.asidBindingsSub st st' := by
  intro a r hL
  refine ⟨?_, by rw [hA]⟩
  unfold SystemState.asidLookup SystemState.asidPoolView SystemState.asidPoolAt? at hL ⊢
  split at hL
  · cases hL
  rename_i hV
  rw [if_neg hV]
  rw [hA] at hL
  cases hK : st.asidPools.poolAt? a.poolSlot with
  | none => rw [hK] at hL; cases hL
  | some oid =>
    rw [hK] at hL
    dsimp only at hL ⊢
    by_cases hId : oid = id
    · subst hId
      rw [hNew] at hL
      cases obj with
      | asidPool p =>
        dsimp only at hL
        by_cases hs : p.slot = a.poolSlot
        · rw [if_pos hs] at hL; dsimp only at hL; rw [hEmpty p rfl a] at hL; cases hL
        · rw [if_neg hs] at hL; cases hL
      | _ => cases hL
    · rw [hNe oid hId] at hL; exact hL

/-- **What a window's carve keeps**: the store's table invariant, the mappings
recorded, and the bookkeeping's agreement with the table.  Not the pools'
freshness nor the object count: the carve stores its object at an id its pool
still holds free, which the window's draw takes out once its carves are made,
so the count its pools bound is restored only then
(`untypedRetypeWindowResult_preserves_bookkeepingAgrees`). -/
def CarveStage (st st' : SystemState) : Prop :=
  st.objects.invExt → st'.objects.invExt ∧
    (st.liveMappingsRecorded → st'.liveMappingsRecorded) ∧
    (st.bookkeepingAgreesUnbounded → st'.bookkeepingAgreesUnbounded)

theorem CarveStage.trans {st st' st'' : SystemState} (h1 : CarveStage st st')
    (h2 : CarveStage st' st'') : CarveStage st st'' :=
  fun hI =>
    let ⟨hI', hL', hB'⟩ := h1 hI
    let ⟨hI'', hL'', hB''⟩ := h2 hI'
    ⟨hI'', hL'' ∘ hL', hB'' ∘ hB'⟩

/-- A carve's stage that holds from a pre-state whose store keeps its table
invariant. -/
theorem CarveStage.of_invExt {st st' : SystemState}
    (H : st.objects.invExt → CarveStage st st') : CarveStage st st' :=
  fun h => H h h

/-- A stage that also keeps the agreement is a carve's stage. -/
theorem CarveStage.of_mappingStage {st st' : SystemState} (h : MappingStage st st')
    (hB : st.objects.invExt → st.bookkeepingAgreesUnbounded → st'.bookkeepingAgreesUnbounded) :
    CarveStage st st' :=
  fun hI => ⟨h.invExt hI, h.preserves hI, hB hI⟩

/-- **The carve keeps the mappings recorded and the bookkeeping's agreement.** -/
theorem untypedRetypeObject_carveStage {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState}
    (hIdFresh : carveIdFresh st src childId)
    (h : untypedRetypeObject src childId dst req st = .ok ((), st')) : CarveStage st st' := by
  refine CarveStage.of_invExt fun hInv => ?_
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
  have hInvUt := storeObject_preserves_objects_invExt _ _ _ _ hInv hStUt
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hInvUt hStCh
  have k1 : CarveStage st stUt :=
    .of_mappingStage (MappingStage.storeObject hStUt hUt rfl (by simp [KernelObject.objectType]))
      fun hI hB => storeObject_preserves_bookkeepingAgreesUnbounded _ _ _ _ hB hI hStUt
  have k2 : CarveStage stUt stCh := fun _ =>
    ⟨hInvCh, fun hL =>
      hL.of_freshObject hChildNone (storeObject_objects_eq _ _ _ _ hInvUt hStCh)
        (fun j hj => storeObject_objects_ne _ _ _ _ _ hj hInvUt hStCh)
        (CarveRequest.object_noMappingEpoch _ _ _ _ req)
        (CarveRequest.object_threadSlotsEmpty _ _ _ _ req)
        (asidBindingsSub_of_freshStore (storeObject_asidPools hStCh)
          (storeObject_objects_eq _ _ _ _ hInvUt hStCh)
          (fun j hj => storeObject_objects_ne _ _ _ _ _ hj hInvUt hStCh)
          (CarveRequest.object_poolBindsNothing _ _ _ _ req)),
      fun hB => storeObject_preserves_bookkeepingAgreesUnbounded _ _ _ _ hB hInvUt hStCh⟩
  rw [← CNode.setFreeIndex_of_lookup hLk, setCapFreeIndex_eq_storeObject hOCh] at hStIdx
  cases hStIdx
  refine ((((((k1.trans k2).trans ?_).trans
    (.of_mappingStage (MappingStage.of_objects_eq (CarveRequest.scrub_objects _ _ _ _)
      (CarveRequest.scrub_ghostsKept _ _ _ _)) fun _ hB =>
        hB.of_kept (.of_objects_eq (CarveRequest.scrub_objects _ _ _ _)
          (CarveRequest.scrub_ghostsKept _ _ _ _).index
          (CarveRequest.scrub_ghostsKept _ _ _ _).indexSet
          (CarveRequest.scrub_ghostsKept _ _ _ _).types
          (CarveRequest.scrub_ghostsKept _ _ _ _).pools))).trans
    (.of_mappingStage
      (MappingStage.of_preserves (fun hI => cspaceInsertSlot_objects_invExt hI hIns)
        (fun hI hL => cspaceInsertSlot_preserves_liveMappingsRecorded hI hIns hL)
        fun hI hB => cspaceInsertSlot_preserves_bookkeepingAgrees hI hB hIns)
      fun hI hB => cspaceInsertSlot_preserves_bookkeepingAgreesUnbounded hI hB hIns)).trans
    (.of_mappingStage
      (MappingStage.of_preserves (fun hI => (SystemState.cdtAddChild_reach st2 _ _ _).invExt hI)
        (fun hI hL => cdtAddChild_preserves_liveMappingsRecorded hI hL)
        fun hI hB => cdtAddChild_preserves_bookkeepingAgrees hI hB)
      fun hI hB => cdtAddChild_preserves_bookkeepingAgreesUnbounded hI hB)))
  exact .of_mappingStage (MappingStage.of_preserves
    (fun _ => storeObject_preserves_objects_invExt _ _ _ _ hInvCh
      (setCapFreeIndex_eq_storeObject hOCh))
    (fun _ hL => setCapFreeIndex_preserves_liveMappingsRecorded hInvCh hL)
    fun _ hB => setCapFreeIndex_preserves_bookkeepingAgrees hInvCh hB)
    fun _ hB => setCapFreeIndex_preserves_bookkeepingAgreesUnbounded hInvCh hB

/-- **A carve keeps every empty key but its child's empty**: its stores are at
its untyped, its child and two CNodes the store holds, its scrub moves no
object, and its derivation edge rewrites link words in place. -/
theorem untypedRetypeObject_absent {src dst : CSpaceAddr} {childId x : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState} (hInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st src childId)
    (h : untypedRetypeObject src childId dst req st = .ok ((), st'))
    (hx : x ≠ childId) (hA : st.objects[x]? = none) : st'.objects[x]? = none := by
  obtain ⟨utCap, untypedId, ut, st1, st2, _, _, _, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hIdFresh h
  obtain ⟨_, _, _, stUt, _, stCh, _, hUt, _, _, _, _, _, _, _, _, _, hStUt, hStCh, hOCh,
    hStIdx⟩ := untypedStage_ok_stores st st1 src untypedId childId _ _ hInv hRt
  have hInvUt := storeObject_preserves_objects_invExt _ _ _ _ hInv hStUt
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hInvUt hStCh
  have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInvCh hStIdx
  have a1 := storeObject_absent_of_some hStUt hInv (by rw [hUt]; rfl) hA
  have a2 : stCh.objects[x]? = none := by
    rw [storeObject_objects_ne _ _ _ _ _ hx hInvUt hStCh]; exact a1
  have a3 := storeObject_absent_of_some hStIdx hInvCh (by rw [hOCh]; rfl) a2
  have hZ := CarveRequest.scrub_objects st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap)) req
  have hInvZ : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).objects.invExt := by
    rw [hZ]; exact hInv1
  obtain ⟨cn, hCn, _, _, hS⟩ := cspaceInsertSlot_ok_decompose _ _ dst _ hIns
  have a4 := storeObject_absent_of_some hS hInvZ
    (by rw [(SystemState.getCNode?_eq_some_iff _ _ cn).mp hCn]; rfl) (by rw [hZ]; exact a3)
  have hInv2 := storeObject_preserves_objects_invExt _ _ _ _ hInvZ hS
  have e := ((SystemState.cdtAddChild_reach st2 src dst .retype).agree hInv2).objectType x
  rw [a4] at e
  cases hc : (st2.cdtAddChild src dst .retype).objects[x]? with
  | none => rfl
  | some _ => rw [hc] at e; cases e

/-- **An admitted window's carves keep every empty key they do not carve at
empty**: each carve, at a fresh id (`RetypeWindowFrame.carveIdFresh`), keeps
every other empty key empty (`untypedRetypeObject_absent`). -/
theorem untypedRetypeWindowCarves_absent {st : SystemState} {src dst : CSpaceAddr}
    {ids : Nat → SeLe4n.ObjId} {U : SeLe4n.ObjId} {req : CarveRequest} {count : Nat}
    {ut0 : UntypedObject} {a0 : Nat}
    (C : RetypeWindowChecks st ids U req count ut0 a0) :
    ∀ (k j : Nat) (s : SystemState) (cap : Capability) (ut : UntypedObject) (x : SeLe4n.ObjId),
      j + k = count → RetypeWindowFrame st src dst ids U req count ut0 a0 j s cap ut →
      s.objects.invExt → s.objects[x]? = none → (∀ m, m < k → x ≠ ids (j + m)) →
      (untypedRetypeWindowCarves src dst ids req j k s).objects[x]? = none
  | 0, _, _, _, _, _, _, _, _, hx, _ => hx
  | k + 1, j, s, cap, ut, x, hjk, F, hInv, hx, hne => by
    obtain ⟨hA, F'⟩ := F.step C (by omega)
    have hC := untypedRetypeObject_of_admitted hA
    have hF := F.carveIdFresh C (by omega)
    unfold untypedRetypeWindowCarves
    exact untypedRetypeWindowCarves_absent C k (j + 1) _ _ _ x (by omega) F'
      (untypedRetypeObject_preserves_objects_invExt hInv hF hC)
      (untypedRetypeObject_absent hInv hF hC (by simpa using hne 0 (by omega)) hx)
      fun m hm => by
        have := hne (m + 1) (by omega)
        rwa [show j + (m + 1) = j + 1 + m by omega] at this

/-- **An id free in placed, fresh pools is not one a window of `count` draws,
once the draw has left it free**: a window's id is its pool's entry below the
top, which the draw pops, an id of another range, which no range meets, or the
sentinel, which no range holds. -/
theorem windowObjId_ne_of_free {st : SystemState} {U x : SeLe4n.ObjId} {count j m : Nat}
    {p : ObjIdPool} (hPl : idPoolsPlaced st.idPools) (hp : st.idPools[j]? = some p)
    (hx : x ∈ (if poolIndexOf? st.idPools U = some j then p.popN count else p).free.toList)
    (hm : m < count) : x ≠ windowObjId st.idPools U m := by
  have hxp : x ∈ p.free.toList := by
    split at hx
    · exact ObjIdPool.mem_popN_free hx
    · exact hx
  have hR := p.inRange x hxp
  have hNs : x ≠ SeLe4n.ObjId.sentinel := by
    intro e
    have h0 := (hPl.clear j p hp).1
    rw [e] at hR
    simp only [SeLe4n.ObjId.sentinel, SeLe4n.ObjId.toNat] at hR
    omega
  unfold windowObjId drawnObjId?
  split
  · exact hNs
  · next k hk =>
    split
    · exact hNs
    · next p' hp' =>
      cases hy : p'.peek m with
      | none => exact hNs
      | some y =>
        simp only [Option.getD_some]
        intro e
        subst e
        by_cases hkj : k = j
        · subst hkj
          rw [hp] at hp'
          cases hp'
          rw [if_pos hk] at hx
          exact ObjIdPool.peek_not_mem_popN hm hy hx
        · have hR' := p'.inRange _ (ObjIdPool.peek_mem hy)
          rcases hPl.disjoint k j p' p hp' hp hkj with h | h <;> omega

/-- **WS-SX SX53.1 (D87): a window keeps the bookkeeping in agreement and the
pools sound and counted.**  Its carves keep the agreement
(`untypedRetypeObject_carveStage`); every id free after the draw was free
before it and is none the window carves at (`windowObjId_ne_of_free`), so it is
still held by no object (`untypedRetypeWindowCarves_absent`), the carves read
at fresh ids from the store's retype readiness (`retypeReady`); the draw keeps
every range; and, its range holding the `count` ids it carves at, every object
it adds is at one of them, so the table grows by at most the `count` ids the
draw takes out of the pools (`drawObjIds_freeCount`). -/
theorem untypedRetypeWindowResult_preserves_bookkeepingAgrees {src dst : CSpaceAddr}
    {req : CarveRequest} {count : Nat} {st : SystemState} (hReady : st.retypeReady)
    (hR : untypedRetypeWindowRefusal st src dst req count = none) :
    (untypedRetypeWindowResult src dst req count st).bookkeepingAgrees := by
  have hInv := hReady.objectsInv
  have hB := hReady.bookkeeping
  have hD := untypedRetypeWindowRefusal_none_drawable hR
  obtain ⟨U, ut0, cap, a0, hUeq, C, F⟩ := untypedRetypeWindowRefusal_none_frame
    hReady.objectsInv hReady.bookkeeping hReady.shape hR
  have hW := untypedRetypeWindowWrites_eq_carves_of_frame C count 0 st cap ut0 (by omega) F
  have hAbs : ∀ x, st.objects[x]? = none →
      (∀ m, m < count → x ≠ windowObjId st.idPools (windowUntypedId st src) m) →
      (untypedRetypeWindowWrites src dst
        (windowObjId st.idPools (windowUntypedId st src)) req 0 count st).objects[x]? = none := by
    intro x hx hne
    rw [hUeq] at hne ⊢
    rw [hW]
    exact untypedRetypeWindowCarves_absent C count 0 st cap ut0 x (by omega) F hInv hx
      fun m hm => by rw [Nat.zero_add]; exact hne m hm
  have hC : CarveStage st (untypedRetypeWindowWrites src dst
      (windowObjId st.idPools (windowUntypedId st src)) req 0 count st) := by
    rw [hUeq, hW]
    exact (untypedRetypeWindowCarves_chain_of_frame C count 0 st cap ut0 (by omega) F).rel
      (P := fun _ => True)
      (fun s hI => ⟨hI, id, id⟩) (fun h1 h2 => h1.trans h2) (fun _ _ _ => trivial)
      (fun _ hF hC => untypedRetypeObject_carveStage hF hC) trivial
  have hU := ((hC hInv).2.2 hB.toUnbounded).withIdPools
    (drawObjIds st.idPools (windowUntypedId st src) count)
  have hSub : ∀ x ∈ (untypedRetypeWindowResult src dst req count st).objectIndex,
      x ∈ st.objectIndex ++ (List.range count).map
        (windowObjId st.idPools (windowUntypedId st src)) := by
    intro x hx
    have hx' := (hU.index x).mp hx
    rw [List.mem_append]
    by_cases hS : st.objects[x]? = none
    · refine .inr (Classical.byContradiction fun hn => hx' ?_)
      exact hAbs x hS fun m hm he => hn (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, he.symm⟩)
    · exact .inl ((hB.index x).mpr hS)
  have hLen : (untypedRetypeWindowResult src dst req count st).objectIndex.length ≤
      st.objectIndex.length + count := by
    have := SeLe4n.Kernel.RobinHood.List.length_le_of_nodup_subset hU.nodup hSub
    simpa using this
  have hFree := drawObjIds_freeCount hD
  have hCnt : (untypedRetypeWindowResult src dst req count st).idPoolsCounted := by
    have hP := hB.poolsCounted
    unfold SystemState.idPoolsCounted at hP ⊢
    show _ + idPoolsFreeCount (drawObjIds st.idPools (windowUntypedId st src) count) ≤ _
    omega
  refine ⟨hU, ?_, ?_, hCnt, fun x hx => ?_⟩
  · intro j q hq x hx
    have hP : (untypedRetypeWindowResult src dst req count st).idPools =
        drawObjIds st.idPools (windowUntypedId st src) count := rfl
    rw [hP, drawObjIds_getElem?] at hq
    cases hp : st.idPools[j]? with
    | none => rw [hp] at hq; cases hq
    | some p =>
      rw [hp] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      subst hq
      have hxp : x ∈ p.free.toList := by
        split at hx
        · exact ObjIdPool.mem_popN_free hx
        · exact hx
      exact hAbs x (hB.poolsFresh j p hp x hxp) fun m hm =>
        windowObjId_ne_of_free hB.poolsPlaced hp hx hm
  · exact hB.poolsPlaced.of_extent (drawObjIds_extent _ _ _)
  · rcases List.mem_append.mp (hSub x hx) with hx | hx
    · exact hB.indexBounded x hx
    · obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
      exact hB.poolsPlaced.windowObjId_lt _ m

/-- The live `.untypedRetype` arm: the window's carves keep the mappings
recorded, and the window keeps the bookkeeping
(`untypedRetypeWindowResult_preserves_bookkeepingAgrees`). -/
theorem untypedRetypeFromCap_mappingStage {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr}
    {args? : Except KernelError SeLe4n.Kernel.Architecture.SyscallArgDecode.UntypedRetypeArgs}
    {st st' : SystemState} (hReady : st.retypeReady)
    (h : untypedRetypeFromCap tid ec srcAddr root? args? st = .ok ((), st')) :
    MappingStage st st' := by
  obtain ⟨args, _, req, src, dst, _, _, _, _, hW⟩ :=
    untypedRetypeFromCap_ok tid ec srcAddr root? args? st st' h
  obtain ⟨hR, rfl⟩ := untypedRetypeWindow_ok hW
  have hC : CarveStage st (untypedRetypeWindowResult src dst req args.numObjects st) :=
    (untypedRetypeWindowResult_steps hReady hR).rel (P := fun _ => True)
      (fun s hI => ⟨hI, id, id⟩) (fun h1 h2 => h1.trans h2) (fun _ _ _ => trivial)
      (fun _ hF hC => untypedRetypeObject_carveStage hF hC)
      (fun _ _ hI => ⟨hI, id, fun h => h.withIdPools _⟩) trivial
  exact MappingStage.of_preserves (fun hI => (hC hI).1) (fun hI => (hC hI).2.1)
    fun _ _ => untypedRetypeWindowResult_preserves_bookkeepingAgrees hReady hR

end SeLe4n.Kernel
