-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.DeliveryCommute
import SeLe4n.Kernel.IPC.DualQueue.WithCaps
import SeLe4n.Kernel.IPC.CrossCore.InertCapTransfer

/-!
# A capability transfer commutes with a thread's message write

seL4's `transferCaps` reads CNodes, untypeds, VSpace roots and the slots'
derivation links, and writes a CNode, the links, the derivation tree and the
physical-write ledger.  A thread write that leaves the thread's space-slot
links alone (a delivery's message slots, a return frame) touches none of
those, so the two commute: the transfer
reads the same and writes the same whichever runs first
(`receiveTransferCaps_mapTcbInPlace`).  The in-place arms use this to run the
transfer after the rendezvous they write in place and before the frame they
stage, as the specification orders them, without holding the message.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood

/-- **A thread write a transfer cannot see**: it keeps the thread's space-slot
link words and commutes with their writes. -/
structure LinkBlindWrite (G : TCB → TCB) : Prop where
  setLinks : ∀ t s f c w, G (t.setSpaceLinkWords s f c w) = (G t).setSpaceLinkWords s f c w
  nodeWord : ∀ t s f, (G t).spaceLinkNodeWord s f = t.spaceLinkNodeWord s f
  slotWord : ∀ t s f, (G t).spaceLinkSlotWord s f = t.spaceLinkSlotWord s f

/-- A message-slot write is one. -/
theorem LinkBlindWrite.withMessageSlots (ρ : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
    (μ : Option IpcMessage → Option IpcMessage) (π : Nat → Nat) :
    LinkBlindWrite (TCB.withMessageSlots ρ μ π) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

section

variable {G : TCB → TCB} (hG : LinkBlindWrite G) (x : SeLe4n.ThreadId)

/-- A read of one object through the write, for a read the write cannot see. -/
theorem objects_read_mapTcbInPlace {α : Type} (Z : SystemState) (k : SeLe4n.ObjId)
    (f : Option KernelObject → α) (hf : ∀ t, f (some (.tcb (G t))) = f (some (.tcb t))) :
    f ((Z.mapTcbInPlace x G).objects[k]?) = f (Z.objects[k]?) := by
  rw [SystemState.objects_mapTcbInPlace]
  split
  · cases Z.objects[k]? with
    | none => rfl
    | some o => cases o <;> first | rfl | exact hf _
  · rfl

theorem getCNode?_mapTcbInPlace_blind (Z : SystemState) (k : SeLe4n.ObjId) :
    (Z.mapTcbInPlace x G).getCNode? k = Z.getCNode? k :=
  objects_read_mapTcbInPlace (G := G) x Z k (fun o => match o with
    | some (.cnode cn) => some cn | _ => none) (fun _ => rfl)

theorem lookupCNode_mapTcbInPlace_blind (Z : SystemState) (k : SeLe4n.ObjId) :
    SystemState.lookupCNode (Z.mapTcbInPlace x G) k = SystemState.lookupCNode Z k :=
  objects_read_mapTcbInPlace (G := G) x Z k (fun o => match o with
    | some (.cnode cn) => some cn | _ => none) (fun _ => rfl)

theorem lookupSlotCap_mapTcbInPlace_blind (Z : SystemState) (ref : SlotRef) :
    SystemState.lookupSlotCap (Z.mapTcbInPlace x G) ref = SystemState.lookupSlotCap Z ref := by
  unfold SystemState.lookupSlotCap
  rw [lookupCNode_mapTcbInPlace_blind (G := G) x]

theorem getUntyped?_mapTcbInPlace_blind (Z : SystemState) (k : SeLe4n.ObjId) :
    (Z.mapTcbInPlace x G).getUntyped? k = Z.getUntyped? k :=
  objects_read_mapTcbInPlace (G := G) x Z k (fun o => match o with
    | some (.untyped u) => some u | _ => none) (fun _ => rfl)

theorem getFrame?_mapTcbInPlace_blind (Z : SystemState) (k : SeLe4n.ObjId) :
    (Z.mapTcbInPlace x G).getFrame? k = Z.getFrame? k :=
  objects_read_mapTcbInPlace (G := G) x Z k (fun o => match o with
    | some (.frame f) => some f | _ => none) (fun _ => rfl)

include hG in
theorem slotLinkNodeWord_mapTcbInPlace_blind (Z : SystemState) (o : SeLe4n.ObjId)
    (s : SeLe4n.Slot) (f : LinkField) :
    (Z.mapTcbInPlace x G).slotLinkNodeWord o s f = Z.slotLinkNodeWord o s f := by
  rw [SystemState.slotLinkNodeWord_def, SystemState.slotLinkNodeWord_def]
  exact objects_read_mapTcbInPlace (G := G) x Z o (fun ob => match ob with
    | some ob => ob.linkNodeWord s f | none => 0) (fun t => hG.nodeWord t s f)

include hG in
theorem slotLinkSlotWord_mapTcbInPlace_blind (Z : SystemState) (o : SeLe4n.ObjId)
    (s : SeLe4n.Slot) (f : LinkField) :
    (Z.mapTcbInPlace x G).slotLinkSlotWord o s f = Z.slotLinkSlotWord o s f := by
  rw [SystemState.slotLinkSlotWord_def, SystemState.slotLinkSlotWord_def]
  exact objects_read_mapTcbInPlace (G := G) x Z o (fun ob => match ob with
    | some ob => ob.linkSlotWord s f | none => 0) (fun t => hG.slotWord t s f)

end

/-! ## The writes -/

section

variable {G : TCB → TCB} (hG : LinkBlindWrite G) (x : SeLe4n.ThreadId)

/-- An object update that commutes with the thread write on every object
commutes with it on the state. -/
theorem modifyObject_mapTcbInPlace_comm (Z : SystemState) (o : SeLe4n.ObjId)
    (F : KernelObject → KernelObject)
    (hc : ∀ ob, F (KernelObject.mapTcb G ob) = KernelObject.mapTcb G (F ob)) :
    (Z.mapTcbInPlace x G).modifyObject o F = (Z.modifyObject o F).mapTcbInPlace x G := by
  rw [SystemState.modifyObject_eq_mapValueAt (Z.mapTcbInPlace x G) _ _,
    SystemState.modifyObject_eq_mapValueAt _ _ _]
  exact SystemState.mapTcbInPlace_swap_objects Z x G o F (fun _ ob => hc ob)

/-- The ledger and the thread write touch different fields. -/
theorem recordPhysicalWrites_mapTcbInPlace (Z : SystemState)
    (ws : List Architecture.PhysicalWrite) :
    Architecture.recordPhysicalWrites (Z.mapTcbInPlace x G) ws =
      (Architecture.recordPhysicalWrites Z ws).mapTcbInPlace x G := rfl

theorem modifyCdt_mapTcbInPlace (Z : SystemState) (f : CapDerivationTree → CapDerivationTree) :
    (Z.mapTcbInPlace x G).modifyCdt f = (Z.modifyCdt f).mapTcbInPlace x G := rfl

include hG

omit hG in
/-- A link write is the object update it makes: an object
with no slots is left as it is by that update. -/
theorem setSlotLinkWords_eq_modifyObject (Z : SystemState) (o : SeLe4n.ObjId) (s : SeLe4n.Slot)
    (f : LinkField) (c w : Nat) :
    Z.setSlotLinkWords o s f c w = Z.modifyObject o (·.setLinkWords s f c w) := by
  rw [SystemState.modifyObject_eq_mapValueAt _ _ _]
  unfold SystemState.setSlotLinkWords SystemState.getObject?
  cases hZ : Z.objects[o]? with
  | none =>
    have hg : Z.objects.get? o = none := by simpa only [RHTable_getElem?_eq_get?] using hZ
    rw [RHTable.mapValueAt_of_get?_none hg]
  | some ob =>
    have hg : Z.objects.get? o = some ob := by simpa only [RHTable_getElem?_eq_get?] using hZ
    cases ob
    case cnode => simp only []; rw [SystemState.modifyObject_eq_mapValueAt _ _ _]
    case tcb => simp only []; rw [SystemState.modifyObject_eq_mapValueAt _ _ _]
    all_goals
      simp only []
      rw [RHTable.mapValueAt_congr hg (F := fun ob => KernelObject.setLinkWords ob s f c w)
        (G := id) rfl, RHTable.mapValueAt_id]

/-- A link write commutes with the thread write. -/
theorem setSlotLinkWords_mapTcbInPlace (Z : SystemState) (o : SeLe4n.ObjId) (s : SeLe4n.Slot)
    (f : LinkField) (c w : Nat) :
    (Z.mapTcbInPlace x G).setSlotLinkWords o s f c w =
      (Z.setSlotLinkWords o s f c w).mapTcbInPlace x G := by
  have hc : ∀ ob, KernelObject.setLinkWords (KernelObject.mapTcb G ob) s f c w =
      KernelObject.mapTcb G (KernelObject.setLinkWords ob s f c w) := by
    intro ob; cases ob <;> try rfl
    simp only [KernelObject.mapTcb, KernelObject.setLinkWords, hG.setLinks]
  rw [setSlotLinkWords_eq_modifyObject (Z.mapTcbInPlace x G) _ _ _ _ _,
    setSlotLinkWords_eq_modifyObject Z _ _ _ _ _]
  exact modifyObject_mapTcbInPlace_comm x Z o (fun ob => ob.setLinkWords s f c w) hc

theorem linkAddChild_mapTcbInPlace (Z : SystemState) (p c : SlotRef) :
    (Z.mapTcbInPlace x G).linkAddChild p c = (Z.linkAddChild p c).mapTcbInPlace x G := by
  unfold SystemState.linkAddChild
  simp only [slotLinkNodeWord_mapTcbInPlace_blind hG, slotLinkSlotWord_mapTcbInPlace_blind hG]
  rw [setSlotLinkWords_mapTcbInPlace hG x _ _ _ _ _ _]
  generalize Z.setSlotLinkWords c.cnode c.slot .parent (p.cnode.toNat + 1) (p.slot.toNat + 1)
    = Zp
  rw [setSlotLinkWords_mapTcbInPlace hG x _ _ _ _ _ _]
  generalize Zp.setSlotLinkWords c.cnode c.slot .next _ _ = Zq
  rw [setSlotLinkWords_mapTcbInPlace hG x _ _ _ _ _ _]
  generalize Zq.setSlotLinkWords c.cnode c.slot .prev 0 0 = Zr
  split
  · exact setSlotLinkWords_mapTcbInPlace hG x _ _ _ _ _ _
  · rw [setSlotLinkWords_mapTcbInPlace hG x _ _ _ _ _ _,
      setSlotLinkWords_mapTcbInPlace hG x _ _ _ _ _ _]

theorem cdtAddChild_mapTcbInPlace (Z : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (Z.mapTcbInPlace x G).cdtAddChild p c op = (Z.cdtAddChild p c op).mapTcbInPlace x G := by
  unfold SystemState.cdtAddChild
  rw [modifyCdt_mapTcbInPlace]
  exact linkAddChild_mapTcbInPlace hG x _ p c

end

/-! ## Stores over a CNode -/

/-- An insert at a present key commutes with a slot write that keeps the
inserted value. -/
theorem RHTable.insert_mapValueAt_comm {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (x k : α) (F : β → β) (v obj : β)
    (hk : t.get? k = some v) (hF : F obj = obj) :
    (t.mapValueAt x F).insert k obj = (t.insert k obj).mapValueAt x F := by
  have hk' : (t.mapValueAt x F).get? k = some (if x == k then F v else v) := by
    rw [RHTable.get?_mapValueAt, hk]; split <;> rfl
  rw [RHTable.insert_eq_mapValueAt_of_findsKey _ (RHTable.findsKey_of_get? hk),
    RHTable.insert_eq_mapValueAt_of_findsKey _
      (RHTable.findsKey_of_get? hk')]
  by_cases hx : x = k
  · subst hx
    rw [RHTable.mapValueAt_mapValueAt, RHTable.mapValueAt_mapValueAt]
    congr 1; funext _; simp [hF]
  · exact (RHTable.mapValueAt_comm _ _ _ hx).symm

section

variable {G : TCB → TCB} (x : SeLe4n.ThreadId)

/-- A store of a CNode over a CNode commutes with the thread write. -/
theorem storeObject_cnode_mapTcbInPlace (Z : SystemState) (k : SeLe4n.ObjId) (cn0 cn : CNode)
    (hk : Z.objects[k]? = some (.cnode cn0)) :
    storeObject k (.cnode cn) (Z.mapTcbInPlace x G) =
      .ok ((), (match storeObject k (.cnode cn) Z with
        | .ok ((), Z') => Z' | .error _ => Z).mapTcbInPlace x G) := by
  have hk' : (Z.mapTcbInPlace x G).objects[k]? = some (.cnode cn0) := by
    rw [SystemState.objects_mapTcbInPlace, hk]; split <;> rfl
  have hg : Z.objects.get? k = some (.cnode cn0) := by
    simpa only [RHTable_getElem?_eq_get?] using hk
  unfold storeObject
  simp only [hk, hk', storeKeepsKind, Option.isSome_some, ↓reduceIte]
  unfold SystemState.mapTcbInPlace
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and]
  rw [RHTable.insert_mapValueAt_comm _ _ _ _ _ _ hg rfl]

theorem storeLeavesIndexAndTypes_mapTcbInPlace (Z : SystemState) (k : SeLe4n.ObjId)
    (ty : KernelObjectType) (cn0 : CNode) (hk : Z.objects[k]? = some (.cnode cn0)) :
    storeLeavesIndexAndTypes (Z.mapTcbInPlace x G) k ty =
      storeLeavesIndexAndTypes Z k ty := by
  have hk' : (Z.mapTcbInPlace x G).objects[k]? = some (.cnode cn0) := by
    rw [SystemState.objects_mapTcbInPlace, hk]; split <;> rfl
  unfold storeLeavesIndexAndTypes storeKeepsKind
  rw [hk, hk']

omit G x in
theorem storeCNodeWith_of_not_cnode (Z : SystemState) (k : SeLe4n.ObjId) (f : CNode → CNode)
    (h : ∀ cn, Z.objects[k]? ≠ some (.cnode cn)) : Z.storeCNodeWith k f = Z := by
  rcases SystemState.storeCNodeWith_cases Z k f with ⟨cn, hk, -⟩ | e
  · exact absurd hk (h cn)
  · exact e

/-- `storeCNodeWith` commutes with the thread write. -/
theorem storeCNodeWith_mapTcbInPlace (Z : SystemState) (k : SeLe4n.ObjId) (f : CNode → CNode) :
    (Z.mapTcbInPlace x G).storeCNodeWith k f = (Z.storeCNodeWith k f).mapTcbInPlace x G := by
  cases hk : Z.objects[k]? with
  | none =>
    have hk' : (Z.mapTcbInPlace x G).objects[k]? = none := by
      rw [SystemState.objects_mapTcbInPlace, hk]; split <;> rfl
    unfold SystemState.storeCNodeWith; rw [hk, hk']
  | some ob =>
    cases ob
    case cnode cn0 =>
      have hk' : (Z.mapTcbInPlace x G).objects[k]? = some (.cnode cn0) := by
        rw [SystemState.objects_mapTcbInPlace, hk]; split <;> rfl
      unfold SystemState.storeCNodeWith
      rw [hk, hk', storeLeavesIndexAndTypes_mapTcbInPlace x Z k _ cn0 hk]
      dsimp only
      split
      · exact modifyObject_mapTcbInPlace_comm x Z k _ (fun ob => by cases ob <;> rfl)
      · rw [storeObject_cnode_mapTcbInPlace x Z k cn0 (f cn0) hk]
        cases storeObject k (.cnode (f cn0)) Z <;> rfl
    all_goals
      have hne : ∀ cn, Z.objects[k]? ≠ some (.cnode cn) := by intro cn h; rw [hk] at h; cases h
      have hne' : ∀ cn, (Z.mapTcbInPlace x G).objects[k]? ≠ some (.cnode cn) := by
        intro cn h
        rw [SystemState.objects_mapTcbInPlace, hk] at h
        split at h <;> simp [KernelObject.mapTcb] at h
      rw [storeCNodeWith_of_not_cnode _ _ _ hne, storeCNodeWith_of_not_cnode _ _ _ hne']

end

/-! ## One capability's install, and the transfer -/

/-- A step's result with the thread write applied to its state. -/
@[inline] def mapStepState {α : Type} (x : SeLe4n.ThreadId) (G : TCB → TCB) :
    Except KernelError (α × SystemState) → Except KernelError (α × SystemState)
  | .ok (a, Z') => .ok (a, Z'.mapTcbInPlace x G)
  | .error e => .error e

section

variable {G : TCB → TCB} (hG : LinkBlindWrite G) (x : SeLe4n.ThreadId)

theorem setCapFreeIndex_mapTcbInPlace (Z : SystemState) (addr : CSpaceAddr) (idx : Nat) :
    setCapFreeIndex (Z.mapTcbInPlace x G) addr idx = (setCapFreeIndex Z addr idx).mapTcbInPlace x G :=
  storeCNodeWith_mapTcbInPlace x Z addr.cnode _

theorem untypedSourceSetFull_mapTcbInPlace (Z : SystemState) (src : CSpaceAddr) (cap : Capability) :
    untypedSourceSetFull (Z.mapTcbInPlace x G) src cap =
      (untypedSourceSetFull Z src cap).mapTcbInPlace x G := by
  unfold untypedSourceSetFull
  split
  · rw [getUntyped?_mapTcbInPlace_blind (G := G) x]
    split
    · exact setCapFreeIndex_mapTcbInPlace x Z src _
    · rfl
  · rfl

theorem cspaceInsertSlot_mapTcbInPlace (dst : CSpaceAddr) (cap : Capability) (Z : SystemState) :
    cspaceInsertSlot dst cap (Z.mapTcbInPlace x G) =
      mapStepState x G (cspaceInsertSlot dst cap Z) := by
  unfold cspaceInsertSlot
  rw [getCNode?_mapTcbInPlace_blind (G := G) x]
  cases hC : Z.getCNode? dst.cnode with
  | none => rfl
  | some cn =>
    simp only []
    split
    · rfl
    · split
      · rfl
      · have hk := (SystemState.getCNode?_eq_some_iff Z dst.cnode cn).mp hC
        rw [storeObject_cnode_mapTcbInPlace x Z dst.cnode cn _ hk]
        rcases storeObject_isOk Z dst.cnode (.cnode (cn.insert dst.slot cap)) with ⟨Z', hS⟩
        rw [hS]; rfl

include hG in
theorem untypedDeriveRefused_mapTcbInPlace (Z : SystemState) (src : CSpaceAddr) (cap : Capability) :
    untypedDeriveRefused (Z.mapTcbInPlace x G) src cap = untypedDeriveRefused Z src cap := by
  unfold untypedDeriveRefused hasCdtChildren SystemState.linkHasChild
  simp only [getUntyped?_mapTcbInPlace_blind (G := G) x, slotLinkNodeWord_mapTcbInPlace_blind hG x]

include hG in
/-- **One capability's install commutes with the thread write.** -/
theorem ipcTransferSingleCap_mapTcbInPlace (cap : Capability) (src : SlotRef) (dst : CSpaceAddr)
    (Z : SystemState) :
    ipcTransferSingleCap cap src dst (Z.mapTcbInPlace x G) =
      mapStepState x G (ipcTransferSingleCap cap src dst Z) := by
  unfold ipcTransferSingleCap cdtNodeIsRevocable
  rw [getCNode?_mapTcbInPlace_blind (G := G) x, lookupSlotCap_mapTcbInPlace_blind (G := G) x,
    untypedDeriveRefused_mapTcbInPlace hG x, cspaceInsertSlot_mapTcbInPlace x _ _ _]
  cases Z.getCNode? dst.cnode with
  | none => rfl
  | some _ =>
    simp only []
    cases (SystemState.lookupSlotCap Z src).isSome with
    | false => rfl
    | true =>
      simp only []
      split
      · rfl
      · cases hI : cspaceInsertSlot dst cap.withoutMapping Z with
        | error e => rfl
        | ok p =>
          obtain ⟨⟨⟩, Zp⟩ := p
          simp only [mapStepState]
          rw [cdtAddChild_mapTcbInPlace hG x _ _ _ _,
            untypedSourceSetFull_mapTcbInPlace x _ _ _]

/-- The buffer lookup reads only frames, and the word resolver only the
machine. -/
theorem lookupIPCBuffer_mapTcbInPlace (Z : SystemState) (tcb : TCB) (w : Bool) :
    Architecture.IpcBufferRead.lookupIPCBuffer w (Z.mapTcbInPlace x G) tcb =
      Architecture.IpcBufferRead.lookupIPCBuffer w Z tcb :=
  Architecture.IpcBufferRead.bufferFrameBase?_congr
    (getFrame?_mapTcbInPlace_blind (G := G) x Z) _ _ _

/-- A badge write commutes with the thread write. -/
theorem recordUnwrappedBadge_mapTcbInPlace (Z : SystemState) (rtcb : TCB) (i : Nat)
    (b : SeLe4n.Badge) :
    recordUnwrappedBadge (Z.mapTcbInPlace x G) rtcb i b =
      (recordUnwrappedBadge Z rtcb i b).mapTcbInPlace x G := by
  unfold recordUnwrappedBadge
  rw [lookupIPCBuffer_mapTcbInPlace (G := G) x]
  split <;> rfl

include hG in
/-- **The transfer loop commutes with the thread write.** -/
theorem ipcUnwrapCapsLoop_mapTcbInPlace (caps : Array TransferCap)
    (endpointId : Option SeLe4n.ObjId) (rtcb : TCB) :
    ∀ (fuel idx : Nat) (slot? : Option CSpaceAddr) (acc : Array CapTransferResult)
      (Z : SystemState),
      ipcUnwrapCapsLoop caps endpointId rtcb idx slot? acc fuel (Z.mapTcbInPlace x G) =
        mapStepState x G (ipcUnwrapCapsLoop caps endpointId rtcb idx slot? acc fuel Z)
  | 0, _, _, _, _ => rfl
  | fuel + 1, idx, slot?, acc, Z => by
    rw [ipcUnwrapCapsLoop_succ]
    cases caps[idx]? with
    | none => rfl
    | some tc =>
      simp only []
      split
      · rw [recordUnwrappedBadge_mapTcbInPlace (G := G) x]
        exact ipcUnwrapCapsLoop_mapTcbInPlace caps endpointId rtcb fuel _ _ _ _
      · cases slot? with
        | none => rfl
        | some dst =>
          simp only []
          rw [ipcTransferSingleCap_mapTcbInPlace hG x _ _ _ _]
          cases hT : ipcTransferSingleCap tc.cap tc.srcSlot dst Z with
          | error e => rfl
          | ok p =>
            obtain ⟨⟨⟩, Zp⟩ := p
            exact ipcUnwrapCapsLoop_mapTcbInPlace caps endpointId rtcb fuel _ _ _ _

include hG in
/-- **The specification's capability transfer commutes with a link-blind
thread write**: transferring after writing a thread's message slots, or before,
yields the same summary and the same state up to that write. -/
theorem receiveTransferCaps_mapTcbInPlace
    (req : Option (Capability × Array SeLe4n.CPtr))
    (endpointId : Option SeLe4n.ObjId) (target? : Option (TCB × Option CSpaceAddr))
    (Z : SystemState) :
    receiveTransferCaps req endpointId target? (Z.mapTcbInPlace x G) =
      mapStepState x G (receiveTransferCaps req endpointId target? Z) := by
  unfold receiveTransferCaps
  rcases req with _ | ⟨root, addrs⟩
  · rfl
  · simp only []
    rw [resolveExtraCaps_congr_getCNode? (Z.mapTcbInPlace x G) Z
      (getCNode?_mapTcbInPlace_blind (G := G) x Z)]
    split
    · rfl
    · rcases target? with _ | ⟨rtcb, slot?⟩
      · rfl
      · exact ipcUnwrapCapsLoop_mapTcbInPlace hG x _ _ _ _ _ _ _ _

end

end SeLe4n.Kernel
