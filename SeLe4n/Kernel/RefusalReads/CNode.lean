-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.RefusalCarryingDispatch
import SeLe4n.Kernel.VSpaceRemapPerform
import SeLe4n.Kernel.IPC.CrossCore.SuspendAdmission

/-!
# The CNode invocations' refusals, read in place

A refused CNode invocation is answered with the refusal its specification
would answer, read from the state before anything is written or built
(`RefusalCarrying.ofCheckedRefusing`), so the compiled arm never runs the
specification's operation to learn it.  Each reader takes the slots as words,
so the arm builds no address record, and each is proved to be the
specification's refusal (`…_of_refusalAt`).  A reader answers `none` where the
specification does not refuse.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **`cspaceInsertSlot`'s refusal at slot `dstSlot` of `dstCNode`**: no CNode
(`objectNotFound`), a slot the CNode cannot address (`invalidArgument 0`), or
an occupied slot (`targetSlotOccupied`). -/
@[inline] def cspaceDstRefusalAt (dstCNode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot)
    (st : SystemState) : Option KernelError :=
  match st.getCNode? dstCNode with
  | some cn =>
    if !cn.slotAddressable dstSlot then some (.invalidArgument 0)
    else if (cn.lookup dstSlot).isSome then some .targetSlotOccupied
    else none
  | none => some .objectNotFound

theorem cspaceInsertSlot_of_dstRefusalAt {dstCNode : SeLe4n.ObjId} {dstSlot : SeLe4n.Slot}
    {st : SystemState} {e : KernelError} (h : cspaceDstRefusalAt dstCNode dstSlot st = some e)
    (cap : Capability) : cspaceInsertSlot ⟨dstCNode, dstSlot⟩ cap st = .error e := by
  unfold cspaceDstRefusalAt at h
  unfold cspaceInsertSlot
  cases hC : st.getCNode? dstCNode with
  | none => simp only [hC, Option.some.injEq] at h ⊢; rw [h]
  | some cn =>
    simp only [hC] at h ⊢
    by_cases hA : cn.slotAddressable dstSlot = true
    · simp only [hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hL : cn.lookup dstSlot with
      | none => simp [hL] at h
      | some c => simp only [hL, Option.isSome_some, ↓reduceIte, Option.some.injEq] at h ⊢; rw [h]
    · simp only [hA, Bool.not_false, ↓reduceIte, Option.some.injEq] at h ⊢; rw [h]

/-- A destination with no refusal is admitted. -/
theorem cspaceDstAdmitted_of_dstRefusalAt {dstCNode : SeLe4n.ObjId} {dstSlot : SeLe4n.Slot}
    {st : SystemState} (h : cspaceDstRefusalAt dstCNode dstSlot st = none) :
    cspaceDstAdmitted ⟨dstCNode, dstSlot⟩ st = true := by
  unfold cspaceDstRefusalAt at h
  unfold cspaceDstAdmitted
  cases hC : st.getCNode? dstCNode with
  | none => simp [hC] at h
  | some cn =>
    simp only [hC] at h ⊢
    by_cases hA : cn.slotAddressable dstSlot = true
    · simp only [hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hL : cn.lookup dstSlot with
      | none => simp [hA]
      | some c => simp [hL] at h
    · simp [hA] at h

/-- **A lookup's refusal on an empty slot of `cnode`**: `invalidCapability 0`
when `cnode` is a CNode, `objectNotFound` otherwise (`cspaceLookupSlot`). -/
@[inline] def cspaceLookupRefusalAt (cnode : SeLe4n.ObjId) (st : SystemState) : KernelError :=
  if cnodeInvoked cnode st then .invalidCapability 0 else .objectNotFound

/-- A slot of an object that is no CNode holds no capability. -/
theorem lookupSlotCap_none_of_not_cnodeInvoked {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    {st : SystemState} (h : cnodeInvoked cnode st = false) :
    SystemState.lookupSlotCap st ⟨cnode, slot⟩ = none := by
  unfold cnodeInvoked SystemState.getCNode? at h
  unfold SystemState.lookupSlotCap SystemState.lookupCNode
  split at h <;> simp_all

theorem cspaceLookupSlot_of_none {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot} {st : SystemState}
    (h : SystemState.lookupSlotCap st ⟨cnode, slot⟩ = none) :
    cspaceLookupSlot ⟨cnode, slot⟩ st = .error (cspaceLookupRefusalAt cnode st) := by
  unfold cspaceLookupSlot cspaceLookupRefusalAt cnodeInvoked
  simp only [h]
  cases st.getCNode? cnode <;> rfl

/-- **`cspaceMove`'s refusal** on the slots' words, in its order: one slot
named twice (`illegalState`), an empty source, a null source capability, then
the destination's. -/
@[inline] def cspaceMoveRefusalAt (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCNode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (st : SystemState) :
    Option KernelError :=
  if srcCNode = dstCNode ∧ srcSlot = dstSlot then some .illegalState
  else
    match SystemState.lookupSlotCap st ⟨srcCNode, srcSlot⟩ with
    | none => some (cspaceLookupRefusalAt srcCNode st)
    | some cap =>
      if cap.isNotNull then cspaceDstRefusalAt dstCNode dstSlot st else some .nullCapability

theorem cspaceMove_of_refusalAt {srcCNode dstCNode : SeLe4n.ObjId} {srcSlot dstSlot : SeLe4n.Slot}
    {st : SystemState} {e : KernelError}
    (h : cspaceMoveRefusalAt srcCNode srcSlot dstCNode dstSlot st = some e) :
    cspaceMove ⟨srcCNode, srcSlot⟩ ⟨dstCNode, dstSlot⟩ st = .error e := by
  unfold cspaceMoveRefusalAt at h
  unfold cspaceMove
  by_cases hEq : srcCNode = dstCNode ∧ srcSlot = dstSlot
  · obtain ⟨h1, h2⟩ := hEq
    subst h1 h2
    simp only [and_self, ↓reduceIte, Option.some.injEq] at h ⊢; rw [h]
  · have hNe : (⟨srcCNode, srcSlot⟩ : CSpaceAddr) ≠ ⟨dstCNode, dstSlot⟩ := by
      intro hc; cases hc; exact hEq ⟨rfl, rfl⟩
    simp only [hEq, ↓reduceIte] at h
    simp only [hNe, ↓reduceIte]
    cases hL : SystemState.lookupSlotCap st ⟨srcCNode, srcSlot⟩ with
    | none =>
      simp only [hL, Option.some.injEq] at h
      rw [cspaceLookupSlot_of_none hL, h]
    | some cap =>
      simp only [hL] at h
      have hLk : cspaceLookupSlot ⟨srcCNode, srcSlot⟩ st = .ok (cap, st) := by
        unfold cspaceLookupSlot; simp only [hL]
      simp only [hLk]
      by_cases hN : cap.isNotNull = true
      · simp only [hN, ↓reduceIte] at h
        have hN' : cap.isNull = false := by simpa [Capability.isNotNull] using hN
        have hNN : cap.toNonNull? = some ⟨cap, hN'⟩ := by
          unfold Capability.toNonNull?; rw [dif_pos hN']
        simp only [hNN, cspaceInsertSlot_of_dstRefusalAt h]
      · simp only [hN, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        have hN' : ¬ cap.isNull = false := by simpa [Capability.isNotNull] using hN
        have hNN : cap.toNonNull? = none := by
          unfold Capability.toNonNull?; rw [dif_neg hN']
        simp only [hNN, h]

/-- **`cspaceCopy`'s refusal** on the slots' words, in its order: an empty
source, a null derived capability, the destination's, then the untyped
derivation rule (`revocationRequired`). -/
@[inline] def cspaceCopyRefusalAt (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCNode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (mask : AccessRightSet)
    (st : SystemState) : Option KernelError :=
  match SystemState.lookupSlotCap st ⟨srcCNode, srcSlot⟩ with
  | none => some (cspaceLookupRefusalAt srcCNode st)
  | some cap =>
    if (cap.maskRights mask).isNotNull then
      match cspaceDstRefusalAt dstCNode dstSlot st with
      | some e => some e
      | none =>
        if untypedDeriveRefused st ⟨srcCNode, srcSlot⟩ cap then some .revocationRequired
        else none
    else some .nullCapability

theorem cspaceCopy_of_refusalAt {srcCNode dstCNode : SeLe4n.ObjId} {srcSlot dstSlot : SeLe4n.Slot}
    {mask : AccessRightSet} {st : SystemState} {e : KernelError}
    (h : cspaceCopyRefusalAt srcCNode srcSlot dstCNode dstSlot mask st = some e) :
    cspaceCopy ⟨srcCNode, srcSlot⟩ ⟨dstCNode, dstSlot⟩ mask st = .error e := by
  unfold cspaceCopyRefusalAt at h
  unfold cspaceCopy
  cases hL : SystemState.lookupSlotCap st ⟨srcCNode, srcSlot⟩ with
  | none =>
    simp only [hL, Option.some.injEq] at h
    rw [cspaceLookupSlot_of_none hL, h]
  | some cap =>
    simp only [hL] at h
    have hLk : cspaceLookupSlot ⟨srcCNode, srcSlot⟩ st = .ok (cap, st) := by
      unfold cspaceLookupSlot; simp only [hL]
    simp only [hLk]
    by_cases hN : (cap.maskRights mask).isNotNull = true
    · simp only [hN, ↓reduceIte] at h
      have hN' : (cap.maskRights mask).isNull = false := by simpa [Capability.isNotNull] using hN
      have hNN : (cap.maskRights mask).toNonNull? = some ⟨cap.maskRights mask, hN'⟩ := by
        unfold Capability.toNonNull?; rw [dif_pos hN']
      simp only [hNN]
      cases hD : cspaceDstRefusalAt dstCNode dstSlot st with
      | some e' =>
        simp only [hD, Option.some.injEq] at h
        rw [cspaceInsertSlot_of_dstRefusalAt hD, h]
      | none =>
        simp only [hD] at h
        rw [cspaceInsertSlot_of_admitted (cspaceDstAdmitted_of_dstRefusalAt hD)]
        by_cases hU : untypedDeriveRefused st ⟨srcCNode, srcSlot⟩ cap = true
        · simp only [hU, ↓reduceIte, Option.some.injEq] at h ⊢; rw [h]
        · simp [hU] at h
    · simp only [hN, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      have hN' : ¬ (cap.maskRights mask).isNull = false := by
        simpa [Capability.isNotNull] using hN
      have hNN : (cap.maskRights mask).toNonNull? = none := by
        unfold Capability.toNonNull?; rw [dif_neg hN']
      simp only [hNN, h]

/-- A copy its reader does not refuse is admitted, so a refused copy is read. -/
theorem cspaceCopyRefusalAt_isSome {srcCNode dstCNode : SeLe4n.ObjId}
    {srcSlot dstSlot : SeLe4n.Slot} {mask : AccessRightSet} {st : SystemState}
    (h : cspaceCopyAdmittedAt srcCNode srcSlot dstCNode dstSlot mask st = false) :
    (cspaceCopyRefusalAt srcCNode srcSlot dstCNode dstSlot mask st).isSome = true := by
  unfold cspaceCopyAdmittedAt cspaceCopyAdmitted at h
  unfold cspaceCopyRefusalAt
  cases hL : SystemState.lookupSlotCap st ⟨srcCNode, srcSlot⟩ with
  | none => rfl
  | some cap =>
    simp only [hL] at h ⊢
    by_cases hN : (cap.maskRights mask).isNotNull = true
    · simp only [hN, ↓reduceIte]
      cases hD : cspaceDstRefusalAt dstCNode dstSlot st with
      | some e' => rfl
      | none =>
        have hA := cspaceDstAdmitted_of_dstRefusalAt hD
        by_cases hU : untypedDeriveRefused st ⟨srcCNode, srcSlot⟩ cap = true
        · simp [hU]
        · simp only [hN, hU, hA, Bool.not_false, Bool.and_self] at h
          cases h
    · simp [hN]

/-- **`cspaceMintWithCdt`'s refusal** on the slots' words, the rights and the
register's data word, in its order: an empty source, a null source capability,
rights the source does not carry, `updateCapData`'s refusal, a null child, the
destination's, then the untyped derivation rule. -/
@[inline] def cspaceMintRefusalAt (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCNode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (rights : AccessRightSet) (w : UInt64)
    (st : SystemState) : Option KernelError :=
  match SystemState.lookupSlotCap st ⟨srcCNode, srcSlot⟩ with
  | none => some (cspaceLookupRefusalAt srcCNode st)
  | some parent =>
    if !parent.isNotNull then some .nullCapability
    else if !rightsSubset rights parent.rights then some (.invalidCapability 0)
    else if capDataRefusedAt st parent w then some .illegalState
    else if !(Capability.ofParts parent.target rights none).isNotNull then some .nullCapability
    else
      match cspaceDstRefusalAt dstCNode dstSlot st with
      | some e => some e
      | none =>
        if untypedDeriveRefused st ⟨srcCNode, srcSlot⟩ parent then some .revocationRequired
        else none

theorem cspaceMintWithCdt_of_refusalAt {srcCNode dstCNode : SeLe4n.ObjId}
    {srcSlot dstSlot : SeLe4n.Slot} {rights : AccessRightSet} {badge : Option SeLe4n.Badge}
    {st : SystemState} {e : KernelError}
    (h : cspaceMintRefusalAt srcCNode srcSlot dstCNode dstSlot rights
      (SeLe4n.Badge.ofOption badge).word st = some e) :
    cspaceMintWithCdt ⟨srcCNode, srcSlot⟩ ⟨dstCNode, dstSlot⟩ rights badge st = .error e := by
  unfold cspaceMintRefusalAt at h
  unfold cspaceMintWithCdt cspaceMint
  cases hL : SystemState.lookupSlotCap st ⟨srcCNode, srcSlot⟩ with
  | none =>
    simp only [hL, Option.some.injEq] at h
    rw [cspaceLookupSlot_of_none hL, h]
  | some parent =>
    simp only [hL] at h
    have hLk : cspaceLookupSlot ⟨srcCNode, srcSlot⟩ st = .ok (parent, st) := by
      unfold cspaceLookupSlot; simp only [hL]
    simp only [hLk]
    by_cases hN : parent.isNotNull = true
    · have hN' : parent.isNull = false := by simpa [Capability.isNotNull] using hN
      have hNN : parent.toNonNull? = some ⟨parent, hN'⟩ := by
        unfold Capability.toNonNull?; rw [dif_pos hN']
      simp only [hN, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [hNN]
      unfold mintDerivedCap
      by_cases hR : rightsSubset rights parent.rights = true
      · simp only [hR, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [capDataRefusedAt_eq] at h
        by_cases hK : capDataRefused (capDataKind st parent) parent (SeLe4n.Badge.ofOption badge).word = true
        · simp only [hK, ↓reduceIte, Option.some.injEq] at h ⊢; rw [h]
        · simp only [hK, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hC : (Capability.ofParts parent.target rights none).isNotNull = true
          · have hC' : (Capability.ofParts parent.target rights none).isNull = false := by
              simpa [Capability.isNotNull] using hC
            simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            simp only [hC', Bool.false_eq_true, ↓reduceIte]
            cases hD : cspaceDstRefusalAt dstCNode dstSlot st with
            | some e' =>
              simp only [hD, Option.some.injEq] at h
              rw [cspaceInsertSlot_of_dstRefusalAt hD, h]
            | none =>
              simp only [hD] at h
              rw [cspaceInsertSlot_of_admitted (cspaceDstAdmitted_of_dstRefusalAt hD)]
              by_cases hU : untypedDeriveRefused st ⟨srcCNode, srcSlot⟩ parent = true
              · simp only [hU, ↓reduceIte, Option.some.injEq] at h ⊢; rw [h]
              · simp [hU] at h
          · have hC' : (Capability.ofParts parent.target rights none).isNull = true := by
              simpa [Capability.isNotNull] using hC
            simp only [hC, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
            simp only [hC', ↓reduceIte, h]
      · simp only [hR, Bool.not_false, ↓reduceIte, Option.some.injEq, Bool.false_eq_true] at h ⊢
        rw [h]
    · have hN' : ¬ parent.isNull = false := by simpa [Capability.isNotNull] using hN
      have hNN : parent.toNonNull? = none := by
        unfold Capability.toNonNull?; rw [dif_neg hN']
      simp only [hN, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
      simp only [hNN, h]

/-- A mint its reader does not refuse is admitted. -/
theorem cspaceMintRefusalAt_isSome {srcCNode dstCNode : SeLe4n.ObjId}
    {srcSlot dstSlot : SeLe4n.Slot} {rights : AccessRightSet} {badge : SeLe4n.Badge}
    {st : SystemState}
    (h : cspaceMintAdmittedAt srcCNode srcSlot dstCNode dstSlot rights badge st = false) :
    (cspaceMintRefusalAt srcCNode srcSlot dstCNode dstSlot rights badge.word st).isSome =
      true := by
  unfold cspaceMintAdmittedAt cspaceMintAdmitted at h
  unfold cspaceMintRefusalAt
  cases hL : SystemState.lookupSlotCap st ⟨srcCNode, srcSlot⟩ with
  | none => rfl
  | some parent =>
    simp only [hL] at h ⊢
    cases hN : parent.isNotNull <;> simp only [hN, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Bool.false_and, Bool.true_and] at h ⊢
    cases hR : rightsSubset rights parent.rights <;> simp only [hR, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Bool.false_and,
      Bool.true_and] at h ⊢
    cases hK : capDataRefusedAt st parent badge.word <;> simp only [hK, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Bool.false_and,
      Bool.true_and] at h ⊢
    cases hC : (Capability.ofParts parent.target rights none).isNotNull <;> simp only [hC,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_some,
      Bool.false_and, Bool.true_and] at h ⊢
    cases hD : cspaceDstRefusalAt dstCNode dstSlot st with
    | some e' => rfl
    | none =>
      have hA := cspaceDstAdmitted_of_dstRefusalAt hD
      cases hU : untypedDeriveRefused st ⟨srcCNode, srcSlot⟩ parent
      · simp [hU, hA] at h
      · rfl

/-- **`mintReplyCapWithCdt`'s refusal** on the slots' words, in its order: an
empty source, a source naming no reply object (`invalidCapability 0`), then the
destination's. -/
@[inline] def mintReplyCapRefusalAt (cnode : SeLe4n.ObjId) (srcSlot dstSlot : SeLe4n.Slot)
    (st : SystemState) : Option KernelError :=
  match SystemState.lookupSlotCap st ⟨cnode, srcSlot⟩ with
  | none => some (cspaceLookupRefusalAt cnode st)
  | some parent =>
    match parent.target with
    | .object target =>
      if (st.getReply? (SeLe4n.ReplyId.ofObjId target)).isSome then
        cspaceDstRefusalAt cnode dstSlot st
      else some (.invalidCapability 0)
    | _ => some (.invalidCapability 0)

theorem mintReplyCapWithCdt_of_refusalAt {cnode : SeLe4n.ObjId} {srcSlot dstSlot : SeLe4n.Slot}
    {st : SystemState} {e : KernelError}
    (h : mintReplyCapRefusalAt cnode srcSlot dstSlot st = some e) :
    mintReplyCapWithCdt ⟨cnode, srcSlot⟩ ⟨cnode, dstSlot⟩ st = .error e := by
  unfold mintReplyCapRefusalAt at h
  unfold mintReplyCapWithCdt mintReplyCap
  cases hL : SystemState.lookupSlotCap st ⟨cnode, srcSlot⟩ with
  | none =>
    simp only [hL, Option.some.injEq] at h
    rw [cspaceLookupSlot_of_none hL, h]
  | some parent =>
    simp only [hL] at h
    have hLk : cspaceLookupSlot ⟨cnode, srcSlot⟩ st = .ok (parent, st) := by
      unfold cspaceLookupSlot; simp only [hL]
    simp only [hLk]
    cases hT : parent.target with
    | object target =>
      simp only [hT] at h ⊢
      cases hRp : st.getReply? (SeLe4n.ReplyId.ofObjId target) with
      | none => simp only [hRp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at h ⊢; rw [h]
      | some _ =>
        simp only [hRp, Option.isSome_some, ↓reduceIte] at h ⊢
        rw [cspaceInsertSlot_of_dstRefusalAt h]
    | _ => simp only [hT, Option.some.injEq] at h ⊢ <;> rw [h]

/-- A reply-capability mint its reader does not refuse is admitted. -/
theorem mintReplyCapRefusalAt_isSome {cnode : SeLe4n.ObjId} {srcSlot dstSlot : SeLe4n.Slot}
    {st : SystemState} (h : mintReplyCapAdmittedAt cnode srcSlot dstSlot st = false) :
    (mintReplyCapRefusalAt cnode srcSlot dstSlot st).isSome = true := by
  unfold mintReplyCapAdmittedAt mintReplyCapAdmitted at h
  unfold mintReplyCapRefusalAt
  cases hL : SystemState.lookupSlotCap st ⟨cnode, srcSlot⟩ with
  | none => rfl
  | some parent =>
    simp only [hL] at h ⊢
    cases hT : parent.target with
    | object target =>
      simp only [hT] at h ⊢
      cases hRp : (st.getReply? (SeLe4n.ReplyId.ofObjId target)).isSome
      · rfl
      · simp only [hRp, ↓reduceIte, Bool.true_and] at h ⊢
        cases hD : cspaceDstRefusalAt cnode dstSlot st with
        | some e' => rfl
        | none => rw [cspaceDstAdmitted_of_dstRefusalAt hD] at h; cases h
    | _ => rfl

end SeLe4n.Kernel
