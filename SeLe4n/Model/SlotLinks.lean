-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.State

/-!
# Slot derivation links in the state (WS-ZA ZA5.3 part 4)

The derivation links every slot holds, read from and written to its CNode's link
words.  `SystemState.slotLinkAt` is the state's `LinkView`; the tree operations'
link writes (`linkAddChild`, …) write words in place and are proven to act on
that view as `LinkView.addChild`, … do, so the agreement proofs of
`SeLe4n.Model.Object.DerivationLinks` carry over to the state.
-/

namespace SeLe4n.Model

open SeLe4n.Kernel.RobinHood

namespace SystemState

/-- **The derivation links the slots hold**: link `f` of slot `r`, read from the
link words of the object holding the slot (`KernelObject.linkAt`: a CNode's
slot, or a thread's space slot).  A slot of no such object holds none. -/
def slotLinkAt (st : SystemState) : LinkView := fun r f =>
  match st.getObject? r.cnode with
  | some o => o.linkAt r.slot f
  | none => none

theorem slotLinkAt_def (st : SystemState) (r : SlotRef) (f : LinkField) :
    st.slotLinkAt r f = match st.objects[r.cnode]? with
      | some o => o.linkAt r.slot f
      | none => none := rfl

theorem slotLinkAt_of_object {st : SystemState} {r : SlotRef} {o : KernelObject}
    (h : st.objects[r.cnode]? = some o) (f : LinkField) : st.slotLinkAt r f = o.linkAt r.slot f := by
  rw [slotLinkAt_def, h]

theorem slotLinkAt_of_none {st : SystemState} {r : SlotRef} (h : st.objects[r.cnode]? = none)
    (f : LinkField) : st.slotLinkAt r f = none := by
  rw [slotLinkAt_def, h]

/-- The object word of link `f` of slot `(o, s)` (0 when it has no target). -/
@[inline] def slotLinkNodeWord (st : SystemState) (o : SeLe4n.ObjId) (s : SeLe4n.Slot)
    (f : LinkField) : Nat :=
  match st.getObject? o with
  | some ob => ob.linkNodeWord s f
  | none => 0

theorem slotLinkNodeWord_def (st : SystemState) (o : SeLe4n.ObjId) (s : SeLe4n.Slot)
    (f : LinkField) : st.slotLinkNodeWord o s f = match st.objects[o]? with
      | some ob => ob.linkNodeWord s f
      | none => 0 := rfl

/-- The slot word of link `f` of slot `(o, s)`. -/
@[inline] def slotLinkSlotWord (st : SystemState) (o : SeLe4n.ObjId) (s : SeLe4n.Slot)
    (f : LinkField) : Nat :=
  match st.getObject? o with
  | some ob => ob.linkSlotWord s f
  | none => 0

theorem slotLinkSlotWord_def (st : SystemState) (o : SeLe4n.ObjId) (s : SeLe4n.Slot)
    (f : LinkField) : st.slotLinkSlotWord o s f = match st.objects[o]? with
      | some ob => ob.linkSlotWord s f
      | none => 0 := rfl

theorem slotLinkAt_eq_decode (st : SystemState) (r : SlotRef) (f : LinkField) :
    st.slotLinkAt r f =
      decodeLink (st.slotLinkNodeWord r.cnode r.slot f) (st.slotLinkSlotWord r.cnode r.slot f) := by
  rw [slotLinkAt_def, slotLinkNodeWord_def, slotLinkSlotWord_def]
  split
  · exact KernelObject.linkAt_eq_decode _ _ _
  · rfl

/-- **`st'` is `st` with only derivation-link words rewritten**: every other
field is `st`'s, and every object is unchanged, a CNode that differs only in its
links, or a thread that differs only in its space slots' links.  Every link
writer below is one (`linksOnlyWrite` lemmas), and every reader that ignores
links — slot lookups, the CNode's geometry, a thread's slots and every other
field, every other object — reads the same in both. -/
def linksOnlyWrite (st st' : SystemState) : Prop :=
  st' = { st with objects := st'.objects } ∧
  ∀ oid : SeLe4n.ObjId, st'.objects[oid]? = st.objects[oid]? ∨
    (∃ cn cn' : CNode, st.objects[oid]? = some (.cnode cn) ∧
      st'.objects[oid]? = some (.cnode cn') ∧ cn'.withoutLinks = cn.withoutLinks) ∨
    (∃ t t' : TCB, st.objects[oid]? = some (.tcb t) ∧
      st'.objects[oid]? = some (.tcb t') ∧ t'.withoutLinks = t.withoutLinks)

/-- **`st'` holds `st`'s object at `oid` up to derivation links**: the same
object, a CNode that differs from `st`'s only in its links, or a thread that
differs only in its space slots' links. -/
def objectAgreesOffDerivationLinksAt (st' st : SystemState) (oid : SeLe4n.ObjId) : Prop :=
  st'.objects[oid]? = st.objects[oid]? ∨
    (∃ cn cn' : CNode, st.objects[oid]? = some (.cnode cn) ∧
      st'.objects[oid]? = some (.cnode cn') ∧ cn'.withoutLinks = cn.withoutLinks) ∨
    (∃ t t' : TCB, st.objects[oid]? = some (.tcb t) ∧
      st'.objects[oid]? = some (.tcb t') ∧ t'.withoutLinks = t.withoutLinks)

/-- **`st'` holds `st`'s objects up to derivation links**, at every key.  The
object half of `linksOnlyWrite`, for a step that also rewrites the tree. -/
def objectsAgreeOffDerivationLinks (st' st : SystemState) : Prop :=
  ∀ oid : SeLe4n.ObjId, objectAgreesOffDerivationLinksAt st' st oid

namespace objectAgreesOffDerivationLinksAt

variable {st st' : SystemState} {oid : SeLe4n.ObjId}

theorem of_eq (h : st'.objects[oid]? = st.objects[oid]?) :
    objectAgreesOffDerivationLinksAt st' st oid := .inl h

/-- The objects at the key agree off their links, as `KernelObject.withoutLinks`
reads them. -/
theorem map_withoutLinks (h : objectAgreesOffDerivationLinksAt st' st oid) :
    (st'.objects[oid]?).map KernelObject.withoutLinks =
      (st.objects[oid]?).map KernelObject.withoutLinks := by
  rcases h with e | ⟨cn, cn', ha, hb, hw⟩ | ⟨t, t', ha, hb, hw⟩
  · rw [e]
  · rw [ha, hb]; simp only [Option.map_some, KernelObject.withoutLinks, hw]
  · rw [ha, hb]; simp only [Option.map_some, KernelObject.withoutLinks, hw]

theorem trans {st₁ st₂ st₃ : SystemState} (h₂ : objectAgreesOffDerivationLinksAt st₃ st₂ oid)
    (h₁ : objectAgreesOffDerivationLinksAt st₂ st₁ oid) :
    objectAgreesOffDerivationLinksAt st₃ st₁ oid := by
  rcases h₂ with e₂ | ⟨b, c, hb, hc, hbc⟩ | ⟨b, c, hb, hc, hbc⟩
  · rcases h₁ with e₁ | ⟨a, b', ha, hb', hab⟩ | ⟨a, b', ha, hb', hab⟩
    · exact .inl (e₂.trans e₁)
    · exact .inr (.inl ⟨a, b', ha, e₂.trans hb', hab⟩)
    · exact .inr (.inr ⟨a, b', ha, e₂.trans hb', hab⟩)
  · rcases h₁ with e₁ | ⟨a, b', ha, hb', hab⟩ | ⟨a, b', ha, hb', hab⟩
    · exact .inr (.inl ⟨b, c, e₁ ▸ hb, hc, hbc⟩)
    · rw [hb'] at hb; cases hb
      exact .inr (.inl ⟨a, c, ha, hc, hbc.trans hab⟩)
    · rw [hb'] at hb; cases hb
  · rcases h₁ with e₁ | ⟨a, b', ha, hb', hab⟩ | ⟨a, b', ha, hb', hab⟩
    · exact .inr (.inr ⟨b, c, e₁ ▸ hb, hc, hbc⟩)
    · rw [hb'] at hb; cases hb
    · rw [hb'] at hb; cases hb
      exact .inr (.inr ⟨a, c, ha, hc, hbc.trans hab⟩)

/-- An object holding no slot read in the later state was there before. -/
theorem obj_back (h : objectAgreesOffDerivationLinksAt st' st oid) {o : KernelObject}
    (h' : st'.objects[oid]? = some o) (hn : ∀ cn, o ≠ .cnode cn)
    (ht : ∀ t, o ≠ .tcb t := by intro _ e; cases e) :
    st.objects[oid]? = some o := by
  rcases h with e | ⟨_, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩
  · rw [← e]; exact h'
  · rw [hb] at h'; cases h'; exact absurd rfl (hn _)
  · rw [hb] at h'; cases h'; exact absurd rfl (ht _)

/-- An object holding no slot is still there afterwards. -/
theorem obj_fwd (h : objectAgreesOffDerivationLinksAt st' st oid) {o : KernelObject}
    (h' : st.objects[oid]? = some o) (hn : ∀ cn, o ≠ .cnode cn)
    (ht : ∀ t, o ≠ .tcb t := by intro _ e; cases e) :
    st'.objects[oid]? = some o := by
  rcases h with e | ⟨_, _, ha, _, _⟩ | ⟨_, _, ha, _, _⟩
  · rw [e]; exact h'
  · rw [ha] at h'; cases h'; exact absurd rfl (hn _)
  · rw [ha] at h'; cases h'; exact absurd rfl (ht _)

theorem cnode_fwd (h : objectAgreesOffDerivationLinksAt st' st oid) {cn : CNode}
    (hc : st.objects[oid]? = some (.cnode cn)) :
    ∃ cn', st'.objects[oid]? = some (.cnode cn') ∧ cn'.withoutLinks = cn.withoutLinks := by
  rcases h with e | ⟨cn0, cn', ha, hb, hw⟩ | ⟨_, _, ha, _, _⟩
  · exact ⟨cn, e.trans hc, rfl⟩
  · rw [ha] at hc; cases hc; exact ⟨cn', hb, hw⟩
  · rw [ha] at hc; cases hc

theorem tcb_fwd (h : objectAgreesOffDerivationLinksAt st' st oid) {t : TCB}
    (hc : st.objects[oid]? = some (.tcb t)) :
    ∃ t', st'.objects[oid]? = some (.tcb t') ∧ t'.withoutLinks = t.withoutLinks := by
  rcases h with e | ⟨_, _, ha, _, _⟩ | ⟨t0, t', ha, hb, hw⟩
  · exact ⟨t, e.trans hc, rfl⟩
  · rw [ha] at hc; cases hc
  · rw [ha] at hc; cases hc; exact ⟨t', hb, hw⟩

theorem tcb_back (h : objectAgreesOffDerivationLinksAt st' st oid) {t' : TCB}
    (h' : st'.objects[oid]? = some (.tcb t')) :
    ∃ t, st.objects[oid]? = some (.tcb t) ∧ t'.withoutLinks = t.withoutLinks := by
  rcases h with e | ⟨_, _, _, hb, _⟩ | ⟨t, t'', ha, hb, hw⟩
  · exact ⟨t', e ▸ h', rfl⟩
  · rw [hb] at h'; cases h'
  · rw [hb] at h'; cases h'; exact ⟨t, ha, hw⟩

end objectAgreesOffDerivationLinksAt

/-- WS-ZA ZA5.4 part 13: **`cn'` is `cn` with only derivation metadata
rewritten** — its link words, and the free index of a capability naming an
untyped.  seL4 keeps both in the slot's entry beside the capability's authority
(the `mdb` words, and the untyped capability's free index that `cteInsert`'s
`setUntypedCapAsFull` writes in the source slot of a derivation), and both are
written only under the derivation tree's lock.  The closure of the two writes,
so a run of derivations is one variant. -/
inductive _root_.SeLe4n.Model.CNode.derivationVariant : CNode → CNode → Prop
  /-- Only link words differ. -/
  | links {cn cn' : CNode} (h : cn'.withoutLinks = cn.withoutLinks) :
      CNode.derivationVariant cn' cn
  /-- One slot's free index is rewritten. -/
  | freeIndex (cn : CNode) (slot : SeLe4n.Slot) (idx : Nat) :
      CNode.derivationVariant (cn.setFreeIndex slot idx) cn
  /-- Two variants in a row. -/
  | trans {a b c : CNode} (h₂ : CNode.derivationVariant c b) (h₁ : CNode.derivationVariant b a) :
      CNode.derivationVariant c a

theorem _root_.SeLe4n.Model.CNode.derivationVariant.refl (cn : CNode) :
    CNode.derivationVariant cn cn := .links rfl

/-- **`st'` holds `st`'s object at `oid` up to derivation metadata**: up to
derivation links (`objectAgreesOffDerivationLinksAt`), or a CNode that differs
from `st`'s only in its derivation metadata (`CNode.derivationVariant`).  The
frame of a step that derives a capability from a slot it does not otherwise
write — an IPC transfer, which sets an untyped source full. -/
def objectAgreesOffDerivationMetadataAt (st' st : SystemState) (oid : SeLe4n.ObjId) : Prop :=
  st'.objects[oid]? = st.objects[oid]? ∨
    (∃ cn cn' : CNode, st.objects[oid]? = some (.cnode cn) ∧
      st'.objects[oid]? = some (.cnode cn') ∧ cn'.derivationVariant cn) ∨
    (∃ t t' : TCB, st.objects[oid]? = some (.tcb t) ∧
      st'.objects[oid]? = some (.tcb t') ∧ t'.withoutLinks = t.withoutLinks)

namespace objectAgreesOffDerivationMetadataAt

variable {st st' : SystemState} {oid : SeLe4n.ObjId}

theorem of_eq (h : st'.objects[oid]? = st.objects[oid]?) :
    objectAgreesOffDerivationMetadataAt st' st oid := .inl h

/-- The objects at the key hold the same notification-binding codes: a CNode
holds none, and a thread differs only in its derivation links. -/
theorem bindingCodes (h : objectAgreesOffDerivationMetadataAt st' st oid) :
    (st'.objects[oid]?).map KernelObject.bindingCodes =
      (st.objects[oid]?).map KernelObject.bindingCodes := by
  rcases h with e | ⟨_, _, ha, hb, _⟩ | ⟨t, t', ha, hb, hw⟩
  · rw [e]
  · rw [ha, hb]; rfl
  · rw [ha, hb]
    simp only [Option.map_some, KernelObject.bindingCodes, Option.some.injEq, Prod.mk.injEq,
      and_true]
    have e := congrArg (fun x : TCB => x.boundNotificationCode) hw; exact e

/-- Agreement off the links is agreement off the metadata. -/
theorem of_links (h : objectAgreesOffDerivationLinksAt st' st oid) :
    objectAgreesOffDerivationMetadataAt st' st oid := by
  rcases h with e | ⟨cn, cn', ha, hb, hw⟩ | ht
  · exact .inl e
  · exact .inr (.inl ⟨cn, cn', ha, hb, .links hw⟩)
  · exact .inr (.inr ht)

theorem trans {st₁ st₂ st₃ : SystemState} (h₂ : objectAgreesOffDerivationMetadataAt st₃ st₂ oid)
    (h₁ : objectAgreesOffDerivationMetadataAt st₂ st₁ oid) :
    objectAgreesOffDerivationMetadataAt st₃ st₁ oid := by
  rcases h₂ with e₂ | ⟨b, c, hb, hc, hbc⟩ | ⟨b, c, hb, hc, hbc⟩
  · rcases h₁ with e₁ | ⟨a, b', ha, hb', hab⟩ | ⟨a, b', ha, hb', hab⟩
    · exact .inl (e₂.trans e₁)
    · exact .inr (.inl ⟨a, b', ha, e₂.trans hb', hab⟩)
    · exact .inr (.inr ⟨a, b', ha, e₂.trans hb', hab⟩)
  · rcases h₁ with e₁ | ⟨a, b', ha, hb', hab⟩ | ⟨a, b', ha, hb', hab⟩
    · exact .inr (.inl ⟨b, c, e₁ ▸ hb, hc, hbc⟩)
    · rw [hb'] at hb; cases hb
      exact .inr (.inl ⟨a, c, ha, hc, hbc.trans hab⟩)
    · rw [hb'] at hb; cases hb
  · rcases h₁ with e₁ | ⟨a, b', ha, hb', hab⟩ | ⟨a, b', ha, hb', hab⟩
    · exact .inr (.inr ⟨b, c, e₁ ▸ hb, hc, hbc⟩)
    · rw [hb'] at hb; cases hb
    · rw [hb'] at hb; cases hb
      exact .inr (.inr ⟨a, c, ha, hc, hbc.trans hab⟩)

/-- An object holding no slot read in the later state was there before. -/
theorem obj_back (h : objectAgreesOffDerivationMetadataAt st' st oid) {o : KernelObject}
    (h' : st'.objects[oid]? = some o) (hn : ∀ cn, o ≠ .cnode cn)
    (ht : ∀ t, o ≠ .tcb t := by intro _ e; cases e) :
    st.objects[oid]? = some o := by
  rcases h with e | ⟨_, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩
  · rw [← e]; exact h'
  · rw [hb] at h'; cases h'; exact absurd rfl (hn _)
  · rw [hb] at h'; cases h'; exact absurd rfl (ht _)

/-- An object holding no slot is still there afterwards. -/
theorem obj_fwd (h : objectAgreesOffDerivationMetadataAt st' st oid) {o : KernelObject}
    (h' : st.objects[oid]? = some o) (hn : ∀ cn, o ≠ .cnode cn)
    (ht : ∀ t, o ≠ .tcb t := by intro _ e; cases e) :
    st'.objects[oid]? = some o := by
  rcases h with e | ⟨_, _, ha, _, _⟩ | ⟨_, _, ha, _, _⟩
  · rw [e]; exact h'
  · rw [ha] at h'; cases h'; exact absurd rfl (hn _)
  · rw [ha] at h'; cases h'; exact absurd rfl (ht _)

theorem cnode_fwd (h : objectAgreesOffDerivationMetadataAt st' st oid) {cn : CNode}
    (hc : st.objects[oid]? = some (.cnode cn)) :
    ∃ cn', st'.objects[oid]? = some (.cnode cn') ∧ cn'.derivationVariant cn := by
  rcases h with e | ⟨cn0, cn', ha, hb, hw⟩ | ⟨_, _, ha, _, _⟩
  · exact ⟨cn, e.trans hc, .refl cn⟩
  · rw [ha] at hc; cases hc; exact ⟨cn', hb, hw⟩
  · rw [ha] at hc; cases hc

theorem tcb_fwd (h : objectAgreesOffDerivationMetadataAt st' st oid) {t : TCB}
    (hc : st.objects[oid]? = some (.tcb t)) :
    ∃ t', st'.objects[oid]? = some (.tcb t') ∧ t'.withoutLinks = t.withoutLinks := by
  rcases h with e | ⟨_, _, ha, _, _⟩ | ⟨t0, t', ha, hb, hw⟩
  · exact ⟨t, e.trans hc, rfl⟩
  · rw [ha] at hc; cases hc
  · rw [ha] at hc; cases hc; exact ⟨t', hb, hw⟩

theorem tcb_back (h : objectAgreesOffDerivationMetadataAt st' st oid) {t' : TCB}
    (h' : st'.objects[oid]? = some (.tcb t')) :
    ∃ t, st.objects[oid]? = some (.tcb t) ∧ t'.withoutLinks = t.withoutLinks := by
  rcases h with e | ⟨_, _, _, hb, _⟩ | ⟨t, t'', ha, hb, hw⟩
  · exact ⟨t', e ▸ h', rfl⟩
  · rw [hb] at h'; cases h'
  · rw [hb] at h'; cases h'; exact ⟨t, ha, hw⟩

end objectAgreesOffDerivationMetadataAt

namespace linksOnlyWrite

theorem refl (st : SystemState) : linksOnlyWrite st st :=
  ⟨rfl, fun _ => .inl rfl⟩

theorem trans {st₁ st₂ st₃ : SystemState} (h₁ : linksOnlyWrite st₁ st₂)
    (h₂ : linksOnlyWrite st₂ st₃) : linksOnlyWrite st₁ st₃ :=
  ⟨by rw [h₂.1, h₁.1], fun oid =>
    objectAgreesOffDerivationLinksAt.trans (h₂.2 oid) (h₁.2 oid)⟩

/-- Every object holding no slot reads the same. -/
theorem objects_of_not_slots {st st' : SystemState} (h : linksOnlyWrite st st')
    {oid : SeLe4n.ObjId} {o : KernelObject} (ho : st.objects[oid]? = some o)
    (hn : ∀ cn, o ≠ .cnode cn) (ht : ∀ t, o ≠ .tcb t) : st'.objects[oid]? = some o :=
  objectAgreesOffDerivationLinksAt.obj_fwd (h.2 oid) ho hn ht

theorem cnode_back {st st' : SystemState} (h : linksOnlyWrite st st') {oid : SeLe4n.ObjId}
    {cn' : CNode} (h' : st'.objects[oid]? = some (.cnode cn')) :
    ∃ cn, st.objects[oid]? = some (.cnode cn) ∧ cn'.withoutLinks = cn.withoutLinks := by
  rcases h.2 oid with e | ⟨cn, cn'', ha, hb, hc⟩ | ⟨_, _, _, hb, _⟩
  · exact ⟨cn', e ▸ h', rfl⟩
  · rw [hb] at h'; cases h'; exact ⟨cn, ha, hc⟩
  · rw [hb] at h'; cases h'

theorem cnode_fwd {st st' : SystemState} (h : linksOnlyWrite st st') {oid : SeLe4n.ObjId}
    {cn : CNode} (hc : st.objects[oid]? = some (.cnode cn)) :
    ∃ cn', st'.objects[oid]? = some (.cnode cn') ∧ cn'.withoutLinks = cn.withoutLinks :=
  objectAgreesOffDerivationLinksAt.cnode_fwd (h.2 oid) hc

theorem obj_back {st st' : SystemState} (h : linksOnlyWrite st st') {oid : SeLe4n.ObjId}
    {o : KernelObject} (h' : st'.objects[oid]? = some o) (hn : ∀ cn, o ≠ .cnode cn)
    (ht : ∀ t, o ≠ .tcb t := by intro _ e; cases e) :
    st.objects[oid]? = some o :=
  objectAgreesOffDerivationLinksAt.obj_back (h.2 oid) h' hn ht

/-- Every field but the objects is the pre-state's. -/
theorem fields {st st' : SystemState} (h : linksOnlyWrite st st') :
    st' = { st with objects := st'.objects } := h.1

end linksOnlyWrite

/-- **A slot of a live object**: a slot inside a live CNode's slot array, or
one of a live thread's three space slots — a slot whose links can be written. -/
def slotInObject (st : SystemState) (r : SlotRef) : Prop :=
  ∃ o, st.objects[r.cnode]? = some o ∧ o.hasSlot r.slot

/-- **The capability slot `r` holds**, read through the object holding it
(`KernelObject.slotCap`): a CNode's slot or a thread's space slot.  Inlined,
as `lookupSlotCap` is, so a caller that matches the result builds no `some`. -/
@[inline] def slotCapAt (st : SystemState) (r : SlotRef) : Option Capability :=
  match st.getObject? r.cnode with
  | some o => o.slotCap r.slot
  | none => none

theorem slotCapAt_of_object {st : SystemState} {r : SlotRef} {o : KernelObject}
    (h : st.objects[r.cnode]? = some o) : st.slotCapAt r = o.slotCap r.slot := by
  unfold slotCapAt getObject?; rw [h]

/-- A slot that holds a capability is a slot of a live object. -/
theorem slotInObject_of_slotCapAt {st : SystemState} {r : SlotRef} (h : st.slotCapAt r ≠ none) :
    st.slotInObject r := by
  unfold slotCapAt getObject? at h
  cases ho : st.objects[r.cnode]? with
  | none => rw [ho] at h; exact absurd rfl h
  | some o => rw [ho] at h; exact ⟨o, ho, KernelObject.hasSlot_of_slotCap h⟩

theorem slotInObject_of_cnode {st : SystemState} {r : SlotRef} {cn : CNode}
    (h : st.objects[r.cnode]? = some (.cnode cn)) (hs : r.slot.toNat < 2 ^ cn.radixWidth) :
    st.slotInObject r := ⟨_, h, hs⟩

/-- **Write link `f` of slot `(o, s)`** as its two words, in place: the object
holding the slot (a CNode, a thread) is rewritten in its object-table slot and
nothing else in the state changes.  The identity when `o` holds neither. -/
@[inline] def setSlotLinkWords (st : SystemState) (o : SeLe4n.ObjId) (s : SeLe4n.Slot)
    (f : LinkField) (c w : Nat) : SystemState :=
  match st.getObject? o with
  | some (.cnode _) => st.modifyObject o (·.setLinkWords s f c w)
  | some (.tcb _) => st.modifyObject o (·.setLinkWords s f c w)
  | _ => st

theorem setSlotLinkWords_of_object {st : SystemState} {o : SeLe4n.ObjId} {ob : KernelObject}
    (h : st.objects[o]? = some ob) (s : SeLe4n.Slot) (f : LinkField) (c w : Nat) :
    st.setSlotLinkWords o s f c w =
      { st with objects := st.objects.insert o (ob.setLinkWords s f c w) } ∨
    (ob.holdsSlots = false ∧ st.setSlotLinkWords o s f c w = st) := by
  unfold setSlotLinkWords getObject? modifyObject
  rw [h]
  cases ob
  case cnode cn => left; simp only; rw [RHTable.modify_of_get? h]
  case tcb t => left; simp only; rw [RHTable.modify_of_get? h]
  all_goals exact .inr ⟨rfl, rfl⟩

theorem setSlotLinkWords_of_cnode {st : SystemState} {o : SeLe4n.ObjId} {cn : CNode}
    (h : st.objects[o]? = some (.cnode cn)) (s : SeLe4n.Slot) (f : LinkField) (c w : Nat) :
    st.setSlotLinkWords o s f c w =
      { st with objects := st.objects.insert o (.cnode (cn.setLinkWords s f c w)) } := by
  rcases setSlotLinkWords_of_object h s f c w with e | ⟨e, _⟩
  · exact e
  · cases e

theorem setSlotLinkWords_of_tcb {st : SystemState} {o : SeLe4n.ObjId} {t : TCB}
    (h : st.objects[o]? = some (.tcb t)) (s : SeLe4n.Slot) (f : LinkField) (c w : Nat) :
    st.setSlotLinkWords o s f c w =
      { st with objects := st.objects.insert o (.tcb (t.setSpaceLinkWords s f c w)) } := by
  rcases setSlotLinkWords_of_object h s f c w with e | ⟨e, _⟩
  · exact e
  · cases e

@[simp] theorem setSlotLinkWords_cdt (st : SystemState) (o : SeLe4n.ObjId) (s : SeLe4n.Slot)
    (f : LinkField) (c w : Nat) : (st.setSlotLinkWords o s f c w).cdt = st.cdt := by
  unfold setSlotLinkWords getObject? modifyObject
  split <;> rfl

/-- The identity at a key holding no slot-holding object. -/
theorem setSlotLinkWords_of_not_slots {st : SystemState} {o : SeLe4n.ObjId}
    (h : ∀ ob, st.objects[o]? = some ob → ob.holdsSlots = false) (s : SeLe4n.Slot) (f : LinkField)
    (c w : Nat) : st.setSlotLinkWords o s f c w = st := by
  unfold setSlotLinkWords getObject?
  split
  · next cn hc => exact absurd (h _ hc) (by simp [KernelObject.holdsSlots])
  · next t hc => exact absurd (h _ hc) (by simp [KernelObject.holdsSlots])
  · rfl

theorem setSlotLinkWords_of_not_cnode {st : SystemState} {o : SeLe4n.ObjId}
    (h : ∀ cn, st.objects[o]? ≠ some (.cnode cn)) (ht : ∀ t, st.objects[o]? ≠ some (.tcb t))
    (s : SeLe4n.Slot) (f : LinkField) (c w : Nat) :
    st.setSlotLinkWords o s f c w = st :=
  setSlotLinkWords_of_not_slots (fun ob hob => by
    cases ob
    case cnode cn => exact absurd hob (h cn)
    case tcb t => exact absurd hob (ht t)
    all_goals rfl) s f c w

theorem setSlotLinkWords_objects {st : SystemState} (hInv : st.objects.invExt)
    {o : SeLe4n.ObjId} {ob : KernelObject} (h : st.objects[o]? = some ob)
    (s : SeLe4n.Slot) (f : LinkField) (c w : Nat) (x : SeLe4n.ObjId) :
    (st.setSlotLinkWords o s f c w).objects[x]? =
      if x = o then some (ob.setLinkWords s f c w) else st.objects[x]? := by
  rcases setSlotLinkWords_of_object h s f c w with e | ⟨hn, e⟩
  · rw [e]
    simp only
    split
    · next hx => subst hx; exact RHTable.get_after_insert_eq _ _ _ hInv
    · next hx =>
      have hNe : ¬((o == x) = true) := by intro heq; exact hx (eq_of_beq heq).symm
      exact RHTable.get_after_insert_ne _ _ _ _ hNe hInv
  · rw [e, KernelObject.setLinkWords_of_not_holdsSlots hn]
    split
    · next hx => subst hx; exact h
    · rfl

theorem setSlotLinkWords_invExt {st : SystemState} (hInv : st.objects.invExt)
    (o : SeLe4n.ObjId) (s : SeLe4n.Slot) (f : LinkField) (c w : Nat) :
    (st.setSlotLinkWords o s f c w).objects.invExt := by
  cases hob : st.objects[o]? with
  | none =>
    rw [setSlotLinkWords_of_not_slots (fun ob h => by rw [hob] at h; cases h)]; exact hInv
  | some ob =>
    rcases setSlotLinkWords_of_object hob s f c w with e | ⟨_, e⟩
    · rw [e]; exact RHTable.insert_preserves_invExt _ _ _ hInv
    · rw [e]; exact hInv

theorem setSlotLinkWords_linksOnlyWrite {st : SystemState} (hInv : st.objects.invExt)
    (o : SeLe4n.ObjId) (s : SeLe4n.Slot) (f : LinkField) (c w : Nat) :
    linksOnlyWrite st (st.setSlotLinkWords o s f c w) := by
  cases hob : st.objects[o]? with
  | none =>
    rw [setSlotLinkWords_of_not_slots (fun ob h => by rw [hob] at h; cases h)]
    exact linksOnlyWrite.refl st
  | some ob =>
    rcases setSlotLinkWords_of_object hob s f c w with e | ⟨_, e⟩
    · refine ⟨by rw [e], fun x => ?_⟩
      rw [setSlotLinkWords_objects hInv hob]
      split
      · next hx =>
        subst hx
        cases ob
        case cnode cn => exact .inr (.inl ⟨cn, _, hob, rfl, rfl⟩)
        case tcb t => exact .inr (.inr ⟨t, _, hob, rfl, rfl⟩)
        all_goals exact .inl (by rw [hob]; rfl)
      · exact .inl rfl
    · rw [e]; exact linksOnlyWrite.refl st

/-- **A link write acts on the link view as `LinkView.set`**, for a slot of a
live object. -/
theorem slotLinkAt_setSlotLinkWords {st : SystemState} (hInv : st.objects.invExt)
    {o : SeLe4n.ObjId} {s : SeLe4n.Slot} (h : st.slotInObject ⟨o, s⟩) (f : LinkField) (c w : Nat) :
    (st.setSlotLinkWords o s f c w).slotLinkAt = st.slotLinkAt.set ⟨o, s⟩ f (decodeLink c w) := by
  obtain ⟨ob, hob, hs⟩ := h
  funext r f'
  simp only [slotLinkAt_def, LinkView.set]
  rw [setSlotLinkWords_objects hInv hob]
  by_cases hr : r.cnode = o
  · rw [if_pos hr, hr, hob]
    simp only
    rw [KernelObject.linkAt_setLinkWords hs]
    have : (r = ⟨o, s⟩ ∧ f' = f) ↔ (r.slot = s ∧ f' = f) := by
      constructor
      · rintro ⟨rfl, hf⟩; exact ⟨rfl, hf⟩
      · rintro ⟨hs', hf⟩; exact ⟨by cases r; simp_all, hf⟩
    simp only [this]
  · rw [if_neg hr]
    have : ¬ (r = ⟨o, s⟩ ∧ f' = f) := fun ⟨e, _⟩ => hr (e ▸ rfl)
    rw [if_neg this]

/-- A link write keeps every slot a slot of a live object, or not. -/
theorem slotInObject_setSlotLinkWords {st : SystemState} (hInv : st.objects.invExt)
    (o : SeLe4n.ObjId) (s : SeLe4n.Slot) (f : LinkField) (c w : Nat) (r : SlotRef) :
    (st.setSlotLinkWords o s f c w).slotInObject r ↔ st.slotInObject r := by
  cases hob : st.objects[o]? with
  | none => rw [setSlotLinkWords_of_not_slots (fun ob h => by rw [hob] at h; cases h)]
  | some ob =>
    unfold slotInObject
    rw [setSlotLinkWords_objects hInv hob]
    by_cases hr : r.cnode = o
    · simp only [hr, hob, if_true]
      constructor
      · rintro ⟨_, he, hs⟩; cases he; exact ⟨ob, rfl, (KernelObject.hasSlot_setLinkWords ..).mp hs⟩
      · rintro ⟨_, he, hs⟩; cases he; exact ⟨_, rfl, (KernelObject.hasSlot_setLinkWords ..).mpr hs⟩
    · simp only [if_neg hr]

theorem slotLinkAt_setSlotLinkWords_ref {st : SystemState} (hInv : st.objects.invExt)
    {r : SlotRef} (h : st.slotInObject r) (f : LinkField) (c w : Nat) :
    (st.setSlotLinkWords r.cnode r.slot f c w).slotLinkAt = st.slotLinkAt.set r f (decodeLink c w) :=
  slotLinkAt_setSlotLinkWords hInv h f c w

theorem decodeLink_ref (r : SlotRef) : decodeLink (r.cnode.toNat + 1) (r.slot.toNat + 1) = some r :=
  decodeLink_codes (some r)

/-- **Link `c` as the new first child of `p`**, in words: the state form of
`LinkView.addChild` (`slotLinkAt_linkAddChild`). -/
@[inline] def linkAddChild (st : SystemState) (p c : SlotRef) : SystemState :=
  let fc := st.slotLinkNodeWord p.cnode p.slot .firstChild
  let fs := st.slotLinkSlotWord p.cnode p.slot .firstChild
  let st1 := st.setSlotLinkWords c.cnode c.slot .parent (p.cnode.toNat + 1) (p.slot.toNat + 1)
  let st2 := st1.setSlotLinkWords c.cnode c.slot .next fc fs
  let st3 := st2.setSlotLinkWords c.cnode c.slot .prev 0 0
  let st4 := if fc = 0 then st3
    else st3.setSlotLinkWords (SeLe4n.ObjId.ofNat (fc - 1)) (SeLe4n.Slot.ofNat (fs - 1)) .prev
      (c.cnode.toNat + 1) (c.slot.toNat + 1)
  st4.setSlotLinkWords p.cnode p.slot .firstChild (c.cnode.toNat + 1) (c.slot.toNat + 1)

/-- Link writes keep the object table's extension invariant and every slot's
place in its CNode. -/
theorem linkAddChild_frame {st : SystemState} (hInv : st.objects.invExt) (p c : SlotRef) :
    (st.linkAddChild p c).objects.invExt ∧
      ∀ r, (st.linkAddChild p c).slotInObject r ↔ st.slotInObject r := by
  unfold linkAddChild
  simp only
  have h1 := setSlotLinkWords_invExt hInv c.cnode c.slot .parent (p.cnode.toNat + 1) (p.slot.toNat + 1)
  have h2 := setSlotLinkWords_invExt h1 c.cnode c.slot .next
    (st.slotLinkNodeWord p.cnode p.slot .firstChild) (st.slotLinkSlotWord p.cnode p.slot .firstChild)
  have h3 := setSlotLinkWords_invExt h2 c.cnode c.slot .prev 0 0
  split
  · refine ⟨setSlotLinkWords_invExt h3 _ _ _ _ _, fun r => ?_⟩
    rw [slotInObject_setSlotLinkWords h3, slotInObject_setSlotLinkWords h2,
      slotInObject_setSlotLinkWords h1, slotInObject_setSlotLinkWords hInv]
  · have h4 := setSlotLinkWords_invExt h3 (SeLe4n.ObjId.ofNat (st.slotLinkNodeWord p.cnode p.slot .firstChild - 1))
      (SeLe4n.Slot.ofNat (st.slotLinkSlotWord p.cnode p.slot .firstChild - 1)) .prev
      (c.cnode.toNat + 1) (c.slot.toNat + 1)
    refine ⟨setSlotLinkWords_invExt h4 _ _ _ _ _, fun r => ?_⟩
    rw [slotInObject_setSlotLinkWords h4, slotInObject_setSlotLinkWords h3,
      slotInObject_setSlotLinkWords h2, slotInObject_setSlotLinkWords h1,
      slotInObject_setSlotLinkWords hInv]

/-- **`linkAddChild` acts on the link view as `LinkView.addChild`**, when `p`,
`c` and `p`'s first child are slots of live CNodes. -/
theorem slotLinkAt_linkAddChild {st : SystemState} (hInv : st.objects.invExt) {p c : SlotRef}
    (hp : st.slotInObject p) (hc : st.slotInObject c)
    (hx : ∀ x, st.slotLinkAt p .firstChild = some x → st.slotInObject x) :
    (st.linkAddChild p c).slotLinkAt = st.slotLinkAt.addChild p c := by
  have hf0 := slotLinkAt_eq_decode st p .firstChild
  unfold linkAddChild LinkView.addChild
  simp only
  have h1 := setSlotLinkWords_invExt hInv c.cnode c.slot .parent (p.cnode.toNat + 1) (p.slot.toNat + 1)
  have h2 := setSlotLinkWords_invExt h1 c.cnode c.slot .next
    (st.slotLinkNodeWord p.cnode p.slot .firstChild) (st.slotLinkSlotWord p.cnode p.slot .firstChild)
  have h3 := setSlotLinkWords_invExt h2 c.cnode c.slot .prev 0 0
  have v : ∀ r, ((((st.setSlotLinkWords c.cnode c.slot .parent (p.cnode.toNat + 1)
      (p.slot.toNat + 1)).setSlotLinkWords c.cnode c.slot .next
      (st.slotLinkNodeWord p.cnode p.slot .firstChild)
      (st.slotLinkSlotWord p.cnode p.slot .firstChild)).setSlotLinkWords c.cnode c.slot .prev 0 0)
      ).slotInObject r ↔ st.slotInObject r := fun r => by
    rw [slotInObject_setSlotLinkWords h2, slotInObject_setSlotLinkWords h1,
      slotInObject_setSlotLinkWords hInv]
  have e3 : (((st.setSlotLinkWords c.cnode c.slot .parent (p.cnode.toNat + 1)
      (p.slot.toNat + 1)).setSlotLinkWords c.cnode c.slot .next
      (st.slotLinkNodeWord p.cnode p.slot .firstChild)
      (st.slotLinkSlotWord p.cnode p.slot .firstChild)).setSlotLinkWords c.cnode c.slot .prev 0 0
      ).slotLinkAt = ((st.slotLinkAt.set c .parent (some p)).set c .next
        (st.slotLinkAt p .firstChild)).set c .prev none := by
    rw [slotLinkAt_setSlotLinkWords_ref h2 ((slotInObject_setSlotLinkWords h1 _ _ _ _ _ c).mpr
        ((slotInObject_setSlotLinkWords hInv _ _ _ _ _ c).mpr hc)),
      slotLinkAt_setSlotLinkWords_ref h1 ((slotInObject_setSlotLinkWords hInv _ _ _ _ _ c).mpr hc),
      slotLinkAt_setSlotLinkWords_ref hInv hc, decodeLink_ref, hf0]
    rfl
  split
  · next h0 =>
    have hn : st.slotLinkAt p .firstChild = none := by rw [hf0, h0]; rfl
    rw [slotLinkAt_setSlotLinkWords_ref h3 ((v p).mpr hp), e3, decodeLink_ref, hn]
  · next h0 =>
    have hs : st.slotLinkAt p .firstChild =
        some ⟨SeLe4n.ObjId.ofNat (st.slotLinkNodeWord p.cnode p.slot .firstChild - 1),
          SeLe4n.Slot.ofNat (st.slotLinkSlotWord p.cnode p.slot .firstChild - 1)⟩ := by
      rw [hf0]; unfold decodeLink; rw [if_neg h0]
    have hxv := hx _ hs
    have h4 := setSlotLinkWords_invExt h3
      (SeLe4n.ObjId.ofNat (st.slotLinkNodeWord p.cnode p.slot .firstChild - 1))
      (SeLe4n.Slot.ofNat (st.slotLinkSlotWord p.cnode p.slot .firstChild - 1)) .prev
      (c.cnode.toNat + 1) (c.slot.toNat + 1)
    rw [slotLinkAt_setSlotLinkWords_ref h4
        ((slotInObject_setSlotLinkWords h3 _ _ _ _ _ p).mpr ((v p).mpr hp)),
      slotLinkAt_setSlotLinkWords h3 ((v _).mpr hxv), e3, decodeLink_ref, hs]

/-- The slot a nonzero link names, as its words address it. -/
theorem slotLinkAt_of_ne_zero {st : SystemState} {r : SlotRef} {f : LinkField}
    (h : st.slotLinkNodeWord r.cnode r.slot f ≠ 0) :
    st.slotLinkAt r f = some ⟨SeLe4n.ObjId.ofNat (st.slotLinkNodeWord r.cnode r.slot f - 1),
      SeLe4n.Slot.ofNat (st.slotLinkSlotWord r.cnode r.slot f - 1)⟩ := by
  rw [slotLinkAt_eq_decode]; unfold decodeLink; rw [if_neg h]

theorem slotLinkAt_of_eq_zero {st : SystemState} {r : SlotRef} {f : LinkField}
    (h : st.slotLinkNodeWord r.cnode r.slot f = 0) : st.slotLinkAt r f = none := by
  rw [slotLinkAt_eq_decode]; unfold decodeLink; rw [if_pos h]

/-- One link write to a slot of a live CNode: what it keeps and what it sets. -/
theorem setSlotLinkWords_step {st : SystemState} (hInv : st.objects.invExt) {o : SeLe4n.ObjId}
    {s : SeLe4n.Slot} (h : st.slotInObject ⟨o, s⟩) (f : LinkField) (c w : Nat) :
    (st.setSlotLinkWords o s f c w).objects.invExt ∧
      (∀ r, (st.setSlotLinkWords o s f c w).slotInObject r ↔ st.slotInObject r) ∧
      (st.setSlotLinkWords o s f c w).slotLinkAt = st.slotLinkAt.set ⟨o, s⟩ f (decodeLink c w) :=
  ⟨setSlotLinkWords_invExt hInv o s f c w, slotInObject_setSlotLinkWords hInv o s f c w,
    slotLinkAt_setSlotLinkWords hInv h f c w⟩

/-- **Unlink `n` from its siblings**, in words: the state form of
`LinkView.unlinkChild` (`slotLinkAt_linkUnlinkChild`). -/
def linkUnlinkChild (st : SystemState) (nCNode : SeLe4n.ObjId) (nSlot : SeLe4n.Slot) :
    SystemState :=
  let pc := st.slotLinkNodeWord nCNode nSlot .prev
  let ps := st.slotLinkSlotWord nCNode nSlot .prev
  let nc := st.slotLinkNodeWord nCNode nSlot .next
  let ns := st.slotLinkSlotWord nCNode nSlot .next
  let uc := st.slotLinkNodeWord nCNode nSlot .parent
  let us := st.slotLinkSlotWord nCNode nSlot .parent
  let st1 := if pc = 0 then
      (if uc = 0 then st
       else st.setSlotLinkWords (SeLe4n.ObjId.ofNat (uc - 1)) (SeLe4n.Slot.ofNat (us - 1))
        .firstChild nc ns)
    else st.setSlotLinkWords (SeLe4n.ObjId.ofNat (pc - 1)) (SeLe4n.Slot.ofNat (ps - 1)) .next nc ns
  let st2 := if nc = 0 then st1
    else st1.setSlotLinkWords (SeLe4n.ObjId.ofNat (nc - 1)) (SeLe4n.Slot.ofNat (ns - 1)) .prev pc ps
  ((st2.setSlotLinkWords nCNode nSlot .parent 0 0).setSlotLinkWords nCNode nSlot .next 0 0
    ).setSlotLinkWords nCNode nSlot .prev 0 0

/-- **`linkUnlinkChild` acts on the link view as `LinkView.unlinkChild`**, when
`n` and the slots its links name are slots of live CNodes. -/
theorem linkUnlinkChild_spec {st : SystemState} (hInv : st.objects.invExt) {n : SlotRef}
    (hn : st.slotInObject n) (hT : ∀ f x, st.slotLinkAt n f = some x → st.slotInObject x) :
    (st.linkUnlinkChild n.cnode n.slot).objects.invExt ∧
      (∀ r, (st.linkUnlinkChild n.cnode n.slot).slotInObject r ↔ st.slotInObject r) ∧
      (st.linkUnlinkChild n.cnode n.slot).slotLinkAt = st.slotLinkAt.unlinkChild n := by
  have ePr := slotLinkAt_eq_decode st n .prev
  have eNx := slotLinkAt_eq_decode st n .next
  have eUp := slotLinkAt_eq_decode st n .parent
  unfold linkUnlinkChild
  simp only
  generalize st.slotLinkNodeWord n.cnode n.slot .prev = pc at *
  generalize st.slotLinkSlotWord n.cnode n.slot .prev = ps at *
  generalize st.slotLinkNodeWord n.cnode n.slot .next = nc at *
  generalize st.slotLinkSlotWord n.cnode n.slot .next = ns at *
  generalize st.slotLinkNodeWord n.cnode n.slot .parent = uc at *
  generalize st.slotLinkSlotWord n.cnode n.slot .parent = us at *
  have addr : ∀ {f c w}, st.slotLinkAt n f = decodeLink c w → c ≠ 0 →
      st.slotInObject ⟨SeLe4n.ObjId.ofNat (c - 1), SeLe4n.Slot.ofNat (w - 1)⟩ ∧
      decodeLink c w = some ⟨SeLe4n.ObjId.ofNat (c - 1), SeLe4n.Slot.ofNat (w - 1)⟩ := by
    intro f c w he hc
    have hd : decodeLink c w = some ⟨SeLe4n.ObjId.ofNat (c - 1), SeLe4n.Slot.ofNat (w - 1)⟩ := by
      unfold decodeLink; rw [if_neg hc]
    exact ⟨hT f _ (he.trans hd), hd⟩
  have zero : ∀ {c w : Nat}, c = 0 → decodeLink c w = none := fun h => by
    subst h; rfl
  -- the first write (to the previous sibling, or else the parent)
  obtain ⟨st1, hst1, i1, v1, e1⟩ : ∃ st1, st1 = (if pc = 0 then
      (if uc = 0 then st
       else st.setSlotLinkWords (SeLe4n.ObjId.ofNat (uc - 1)) (SeLe4n.Slot.ofNat (us - 1))
        .firstChild nc ns)
      else st.setSlotLinkWords (SeLe4n.ObjId.ofNat (pc - 1)) (SeLe4n.Slot.ofNat (ps - 1)) .next nc ns) ∧
      st1.objects.invExt ∧ (∀ r, st1.slotInObject r ↔ st.slotInObject r) ∧
      st1.slotLinkAt = (match st.slotLinkAt n .prev with
        | some x => st.slotLinkAt.set x .next (st.slotLinkAt n .next)
        | none => match st.slotLinkAt n .parent with
          | some p => st.slotLinkAt.set p .firstChild (st.slotLinkAt n .next)
          | none => st.slotLinkAt) := by
    refine ⟨_, rfl, ?_⟩
    by_cases hp : pc = 0
    · rw [if_pos hp, ePr, zero hp]
      by_cases hu : uc = 0
      · rw [if_pos hu, eUp, zero hu]; exact ⟨hInv, fun _ => .rfl, rfl⟩
      · rw [if_neg hu]
        obtain ⟨hv, hd⟩ := addr eUp hu
        obtain ⟨i, v, e⟩ := setSlotLinkWords_step hInv hv .firstChild nc ns
        exact ⟨i, v, by rw [e, eUp, hd, eNx]⟩
    · rw [if_neg hp]
      obtain ⟨hv, hd⟩ := addr ePr hp
      obtain ⟨i, v, e⟩ := setSlotLinkWords_step hInv hv .next nc ns
      exact ⟨i, v, by rw [e, ePr, hd, eNx]⟩
  rw [← hst1]
  -- the second write (to the next sibling)
  obtain ⟨st2, hst2, i2, v2, e2⟩ : ∃ st2, st2 = (if nc = 0 then st1
      else st1.setSlotLinkWords (SeLe4n.ObjId.ofNat (nc - 1)) (SeLe4n.Slot.ofNat (ns - 1)) .prev pc ps) ∧
      st2.objects.invExt ∧ (∀ r, st2.slotInObject r ↔ st.slotInObject r) ∧
      st2.slotLinkAt = (match st.slotLinkAt n .next with
        | some y => st1.slotLinkAt.set y .prev (st.slotLinkAt n .prev)
        | none => st1.slotLinkAt) := by
    refine ⟨_, rfl, ?_⟩
    by_cases hx : nc = 0
    · rw [if_pos hx, eNx, zero hx]; exact ⟨i1, v1, rfl⟩
    · rw [if_neg hx]
      obtain ⟨hv, hd⟩ := addr eNx hx
      obtain ⟨i, v, e⟩ := setSlotLinkWords_step i1 ((v1 _).mpr hv) .prev pc ps
      exact ⟨i, fun r => (v r).trans (v1 r), by rw [e, eNx, hd, ePr]⟩
  rw [← hst2]
  obtain ⟨i3, v3, e3⟩ := setSlotLinkWords_step i2 ((v2 n).mpr hn) .parent 0 0
  obtain ⟨i4, v4, e4⟩ := setSlotLinkWords_step i3 ((v3 n).mpr ((v2 n).mpr hn)) .next 0 0
  obtain ⟨i5, v5, e5⟩ := setSlotLinkWords_step i4 ((v4 n).mpr ((v3 n).mpr ((v2 n).mpr hn))) .prev 0 0
  refine ⟨i5, fun r => ((v5 r).trans (v4 r)).trans ((v3 r).trans (v2 r)), ?_⟩
  rw [e5, e4, e3, e2, e1]
  rfl

/-- A nonzero node word decodes to the slot its words address. -/
theorem decodeLink_of_ne_zero {c : Nat} (w : Nat) (h : c ≠ 0) :
    decodeLink c w = some ⟨SeLe4n.ObjId.ofNat (c - 1), SeLe4n.Slot.ofNat (w - 1)⟩ := by
  unfold decodeLink; rw [if_neg h]

theorem decodeLink_of_eq_zero {c : Nat} (w : Nat) (h : c = 0) : decodeLink c w = none := by
  subst h; rfl

theorem walk_none (L : LinkView) : ∀ k, L.walk k none = []
  | 0 => rfl
  | _ + 1 => rfl

/-- **Re-parent and close a child run**, in words: from the slot words `(c, w)`
along next links, at most `k` slots, each takes the parent words `(uc, us)`;
the last (next word zero) takes the next words `(xc, xs)`, and the slot they
name takes it as previous.  The state form of `LinkView.spliceRun`
(`linkSpliceRun_spec`). -/
def linkSpliceRun : Nat → SystemState → Nat → Nat → Nat → Nat → Nat → Nat → SystemState
  | 0, st, _, _, _, _, _, _ => st
  | k + 1, st, uc, us, xc, xs, c, w =>
    if c = 0 then st
    else
      let o := SeLe4n.ObjId.ofNat (c - 1)
      let s := SeLe4n.Slot.ofNat (w - 1)
      let nc := st.slotLinkNodeWord o s .next
      let ns := st.slotLinkSlotWord o s .next
      let st1 := st.setSlotLinkWords o s .parent uc us
      if nc = 0 then
        let st2 := st1.setSlotLinkWords o s .next xc xs
        if xc = 0 then st2
        else st2.setSlotLinkWords (SeLe4n.ObjId.ofNat (xc - 1)) (SeLe4n.Slot.ofNat (xs - 1)) .prev c w
      else linkSpliceRun k st1 uc us xc xs nc ns

theorem linkSpliceRun_spec : ∀ (k : Nat) {st : SystemState} (uc us xc xs c w : Nat),
    st.objects.invExt →
    (∀ x ∈ st.slotLinkAt.walk k (decodeLink c w), st.slotInObject x) →
    (∀ y, decodeLink xc xs = some y → st.slotInObject y) →
    (st.slotLinkAt.walk k (decodeLink c w)).length < k →
    (linkSpliceRun k st uc us xc xs c w).objects.invExt ∧
      (∀ r, (linkSpliceRun k st uc us xc xs c w).slotInObject r ↔ st.slotInObject r) ∧
      (linkSpliceRun k st uc us xc xs c w).slotLinkAt =
        st.slotLinkAt.spliceRun (decodeLink uc us) (decodeLink xc xs)
          (st.slotLinkAt.walk k (decodeLink c w))
  | 0, _, _, _, _, _, _, _, _, _, _, hEnd => absurd hEnd (Nat.not_lt_zero _)
  | k + 1, st, uc, us, xc, xs, c, w, hInv, hV, hY, hEnd => by
    unfold linkSpliceRun
    by_cases hc : c = 0
    · rw [if_pos hc]
      rw [decodeLink_of_eq_zero w hc, walk_none]
      exact ⟨hInv, fun _ => .rfl, rfl⟩
    rw [if_neg hc]
    simp only
    rw [decodeLink_of_ne_zero w hc] at hV hEnd ⊢
    generalize hx : (⟨SeLe4n.ObjId.ofNat (c - 1), SeLe4n.Slot.ofNat (w - 1)⟩ : SlotRef) = x at *
    have hxo : SeLe4n.ObjId.ofNat (c - 1) = x.cnode := by rw [← hx]
    have hxs : SeLe4n.Slot.ofNat (w - 1) = x.slot := by rw [← hx]
    have hdx : decodeLink c w = some x := by rw [decodeLink_of_ne_zero w hc, hx]
    rw [hxo, hxs]
    simp only [LinkView.walk] at hV hEnd ⊢
    have hxv := hV x (List.mem_cons_self ..)
    have eN := slotLinkAt_eq_decode st x .next
    obtain ⟨i1, v1, e1⟩ := setSlotLinkWords_step hInv hxv .parent uc us
    by_cases hn : st.slotLinkNodeWord x.cnode x.slot .next = 0
    · rw [if_pos hn]
      have hN : st.slotLinkAt x .next = none := by rw [eN, decodeLink_of_eq_zero _ hn]
      rw [hN, walk_none]
      obtain ⟨i2, v2, e2⟩ := setSlotLinkWords_step i1 ((v1 x).mpr hxv) .next xc xs
      by_cases hxc : xc = 0
      · rw [if_pos hxc]
        refine ⟨i2, fun r => (v2 r).trans (v1 r), ?_⟩
        rw [e2, e1]; unfold LinkView.spliceRun; rw [decodeLink_of_eq_zero xs hxc]
      · rw [if_neg hxc]
        have hyv := hY _ (decodeLink_of_ne_zero xs hxc)
        obtain ⟨i3, v3, e3⟩ := setSlotLinkWords_step i2 ((v2 _).mpr ((v1 _).mpr hyv)) .prev c w
        refine ⟨i3, fun r => ((v3 r).trans (v2 r)).trans (v1 r), ?_⟩
        rw [e3, e2, e1]; unfold LinkView.spliceRun; rw [decodeLink_of_ne_zero xs hxc, hdx]
    · rw [if_neg hn]
      have hW1 : (st.setSlotLinkWords x.cnode x.slot .parent uc us).slotLinkAt.walk k
          (decodeLink (st.slotLinkNodeWord x.cnode x.slot .next)
            (st.slotLinkSlotWord x.cnode x.slot .next)) = st.slotLinkAt.walk k (st.slotLinkAt x .next) := by
        rw [e1, ← eN]
        exact LinkView.walk_congr k _ (fun v _ => by simp [LinkView.set])
      obtain ⟨j, vj, ej⟩ := linkSpliceRun_spec k uc us xc xs _ _ i1
        (fun y hy => (v1 y).mpr (hV y (List.mem_cons_of_mem _ (hW1 ▸ hy))))
        (fun y hy => (v1 y).mpr (hY y hy))
        (by rw [hW1]; exact Nat.lt_of_succ_lt_succ hEnd)
      refine ⟨j, fun r => (vj r).trans (v1 r), ?_⟩
      rw [ej, hW1, e1]
      have hNx : st.slotLinkAt x .next ≠ none := by
        rw [eN]; unfold decodeLink; rw [if_neg hn]; simp
      cases hk : k with
      | zero => subst hk; exact absurd hEnd (by simp)
      | succ k' =>
        cases hy : st.slotLinkAt x .next with
        | none => exact absurd hy hNx
        | some y => simp only [LinkView.walk]; rfl

/-- **The link writes of splicing `n` out**, in words: the state form of
`LinkView.spliceLinks` (`linkSpliceNode_spec`).  With no children, unlink `n`;
else its first child takes `n`'s previous sibling, that sibling (or, when `n`
was first, its parent) takes the first child, the child run is re-parented and
closed onto `n`'s next sibling, and `n`'s four links are cleared. -/
def linkSpliceNode (st : SystemState) (nCNode : SeLe4n.ObjId) (nSlot : SeLe4n.Slot)
    (k : Nat) : SystemState :=
  let fc := st.slotLinkNodeWord nCNode nSlot .firstChild
  let fs := st.slotLinkSlotWord nCNode nSlot .firstChild
  if fc = 0 then st.linkUnlinkChild nCNode nSlot
  else
    let pc := st.slotLinkNodeWord nCNode nSlot .prev
    let ps := st.slotLinkSlotWord nCNode nSlot .prev
    let nc := st.slotLinkNodeWord nCNode nSlot .next
    let ns := st.slotLinkSlotWord nCNode nSlot .next
    let uc := st.slotLinkNodeWord nCNode nSlot .parent
    let us := st.slotLinkSlotWord nCNode nSlot .parent
    let st1 := st.setSlotLinkWords (SeLe4n.ObjId.ofNat (fc - 1)) (SeLe4n.Slot.ofNat (fs - 1)) .prev pc ps
    let st2 := if pc = 0 then
        (if uc = 0 then st1
         else st1.setSlotLinkWords (SeLe4n.ObjId.ofNat (uc - 1)) (SeLe4n.Slot.ofNat (us - 1))
          .firstChild fc fs)
      else st1.setSlotLinkWords (SeLe4n.ObjId.ofNat (pc - 1)) (SeLe4n.Slot.ofNat (ps - 1)) .next fc fs
    let st3 := linkSpliceRun k st2 uc us nc ns fc fs
    (((st3.setSlotLinkWords nCNode nSlot .parent 0 0).setSlotLinkWords nCNode nSlot .firstChild 0 0
      ).setSlotLinkWords nCNode nSlot .next 0 0).setSlotLinkWords nCNode nSlot .prev 0 0

theorem linkSpliceNode_spec {st : SystemState} (hInv : st.objects.invExt) {n : SlotRef} (k : Nat)
    (hn : st.slotInObject n) (hAll : ∀ r f x, st.slotLinkAt r f = some x → st.slotInObject x)
    (hEnd : (st.slotLinkAt.walk k (st.slotLinkAt n .firstChild)).length < k)
    (hSelf : ∀ w ∈ st.slotLinkAt.walk k (st.slotLinkAt n .firstChild), st.slotLinkAt n .prev ≠ some w) :
    (st.linkSpliceNode n.cnode n.slot k).objects.invExt ∧
      (∀ r, (st.linkSpliceNode n.cnode n.slot k).slotInObject r ↔ st.slotInObject r) ∧
      (st.linkSpliceNode n.cnode n.slot k).slotLinkAt =
        st.slotLinkAt.spliceLinks n (st.slotLinkAt.walk k (st.slotLinkAt n .firstChild)) := by
  have eF := slotLinkAt_eq_decode st n .firstChild
  have ePr := slotLinkAt_eq_decode st n .prev
  have eNx := slotLinkAt_eq_decode st n .next
  have eUp := slotLinkAt_eq_decode st n .parent
  unfold linkSpliceNode
  simp only
  by_cases hf : st.slotLinkNodeWord n.cnode n.slot .firstChild = 0
  · rw [if_pos hf]
    rw [eF, decodeLink_of_eq_zero _ hf, walk_none]
    exact linkUnlinkChild_spec hInv hn (fun f x h => hAll n f x h)
  rw [if_neg hf]
  rw [eF, decodeLink_of_ne_zero _ hf] at hEnd hSelf ⊢
  generalize st.slotLinkNodeWord n.cnode n.slot .prev = pc at *
  generalize st.slotLinkSlotWord n.cnode n.slot .prev = ps at *
  generalize st.slotLinkNodeWord n.cnode n.slot .next = nc at *
  generalize st.slotLinkSlotWord n.cnode n.slot .next = ns at *
  generalize st.slotLinkNodeWord n.cnode n.slot .parent = uc at *
  generalize st.slotLinkSlotWord n.cnode n.slot .parent = us at *
  generalize hfc : st.slotLinkNodeWord n.cnode n.slot .firstChild = fc at *
  generalize hfs : st.slotLinkSlotWord n.cnode n.slot .firstChild = fs at *
  generalize hcx : (⟨SeLe4n.ObjId.ofNat (fc - 1), SeLe4n.Slot.ofNat (fs - 1)⟩ : SlotRef) = c at *
  have hco : SeLe4n.ObjId.ofNat (fc - 1) = c.cnode := by rw [← hcx]
  have hcs : SeLe4n.Slot.ofNat (fs - 1) = c.slot := by rw [← hcx]
  have hdc : decodeLink fc fs = some c := by rw [decodeLink_of_ne_zero _ hf, hcx]
  rw [hco, hcs]
  have hFc : st.slotLinkAt n .firstChild = some c := by rw [eF, hdc]
  have hcv := hAll n .firstChild c hFc
  -- the first write: the first child takes `n`'s previous sibling
  obtain ⟨i1, v1, e1⟩ := setSlotLinkWords_step hInv hcv .prev pc ps
  rw [← ePr] at e1
  -- the second write: that sibling, or else the parent, takes the first child
  obtain ⟨st2, hst2, i2, v2, e2⟩ : ∃ st2, st2 = (if pc = 0 then
      (if uc = 0 then st.setSlotLinkWords c.cnode c.slot .prev pc ps
       else (st.setSlotLinkWords c.cnode c.slot .prev pc ps).setSlotLinkWords
        (SeLe4n.ObjId.ofNat (uc - 1)) (SeLe4n.Slot.ofNat (us - 1)) .firstChild fc fs)
      else (st.setSlotLinkWords c.cnode c.slot .prev pc ps).setSlotLinkWords
        (SeLe4n.ObjId.ofNat (pc - 1)) (SeLe4n.Slot.ofNat (ps - 1)) .next fc fs) ∧
      st2.objects.invExt ∧ (∀ r, st2.slotInObject r ↔ st.slotInObject r) ∧
      st2.slotLinkAt = (match st.slotLinkAt n .prev with
        | some p => (st.slotLinkAt.set c .prev (st.slotLinkAt n .prev)).set p .next (some c)
        | none => match st.slotLinkAt n .parent with
          | some u => (st.slotLinkAt.set c .prev (st.slotLinkAt n .prev)).set u .firstChild (some c)
          | none => st.slotLinkAt.set c .prev (st.slotLinkAt n .prev)) := by
    refine ⟨_, rfl, ?_⟩
    by_cases hp : pc = 0
    · rw [if_pos hp, ePr, decodeLink_of_eq_zero _ hp]
      rw [ePr, decodeLink_of_eq_zero _ hp] at e1
      by_cases hu : uc = 0
      · rw [if_pos hu, eUp, decodeLink_of_eq_zero _ hu]; exact ⟨i1, v1, e1⟩
      · rw [if_neg hu, eUp, decodeLink_of_ne_zero _ hu]
        have hv := hAll n .parent _ (eUp.trans (decodeLink_of_ne_zero _ hu))
        obtain ⟨i, v, e⟩ := setSlotLinkWords_step i1 ((v1 _).mpr hv) .firstChild fc fs
        exact ⟨i, fun r => (v r).trans (v1 r), by rw [e, e1, hdc]⟩
    · rw [if_neg hp, ePr, decodeLink_of_ne_zero _ hp]
      rw [ePr, decodeLink_of_ne_zero _ hp] at e1
      have hv := hAll n .prev _ (ePr.trans (decodeLink_of_ne_zero _ hp))
      obtain ⟨i, v, e⟩ := setSlotLinkWords_step i1 ((v1 _).mpr hv) .next fc fs
      exact ⟨i, fun r => (v r).trans (v1 r), by rw [e, e1, hdc]⟩
  rw [← hst2]
  -- the run: each child takes `n`'s parent, the last closes onto `n`'s next sibling
  have hW : st2.slotLinkAt.walk k (decodeLink fc fs) = st.slotLinkAt.walk k (some c) := by
    rw [hdc, e2]
    refine LinkView.walk_congr k _ (fun w hw => ?_)
    have hpw := hSelf w hw
    cases hP : st.slotLinkAt n .prev with
    | some p =>
      have hpw' : p ≠ w := fun e => hpw (by rw [hP, e])
      simp [LinkView.set, Ne.symm hpw']
    | none => cases st.slotLinkAt n .parent <;> simp [LinkView.set]
  obtain ⟨i3, v3, e3⟩ := linkSpliceRun_spec k uc us nc ns fc fs i2
    (fun x hx => (v2 x).mpr (by
      rw [hW] at hx
      rcases LinkView.mem_walk hx with h | ⟨v, h⟩
      · cases h; exact hcv
      · exact hAll _ _ _ h))
    (fun y hy => (v2 y).mpr (hAll n .next y (eNx.trans hy)))
    (by rw [hW]; exact hEnd)
  have hn3 := (v3 n).mpr ((v2 n).mpr hn)
  obtain ⟨i4, v4, e4⟩ := setSlotLinkWords_step i3 hn3 .parent 0 0
  obtain ⟨i5, v5, e5⟩ := setSlotLinkWords_step i4 ((v4 n).mpr hn3) .firstChild 0 0
  obtain ⟨i6, v6, e6⟩ := setSlotLinkWords_step i5 ((v5 n).mpr ((v4 n).mpr hn3)) .next 0 0
  obtain ⟨i7, v7, e7⟩ := setSlotLinkWords_step i6 ((v6 n).mpr ((v5 n).mpr ((v4 n).mpr hn3)))
    .prev 0 0
  refine ⟨i7, fun r => ((v7 r).trans (v6 r)).trans (((v5 r).trans (v4 r)).trans
    ((v3 r).trans (v2 r))), ?_⟩
  rw [e7, e6, e5, e4, e3, hW, e2, ← eUp, ← eNx]
  cases k with
  | zero => exact absurd hEnd (Nat.not_lt_zero _)
  | succ k' => simp only [LinkView.walk]; rfl

/-- **Re-parent a child run**, in words: from the slot words `(c, w)` along next
links, at most `k` slots, each takes the parent words `(pc, ps)`.  The state
form of folding a parent write over the walk (`linkSetParentRun_spec`). -/
noncomputable def linkSetParentRun : Nat → SystemState → Nat → Nat → Nat → Nat → SystemState
  | 0, st, _, _, _, _ => st
  | k + 1, st, pc, ps, c, w =>
    if c = 0 then st
    else
      let o := SeLe4n.ObjId.ofNat (c - 1)
      let s := SeLe4n.Slot.ofNat (w - 1)
      linkSetParentRun k (st.setSlotLinkWords o s .parent pc ps) pc ps
        (st.slotLinkNodeWord o s .next) (st.slotLinkSlotWord o s .next)

/-- **The compiled `linkSetParentRun`**: each slot's next words are read
before its parent words are written, so the write meets a state held by
nothing else.  The specification passes the write and the reads as arguments
of one call, evaluated in that order, so the state stayed alive across the
write and was copied, object table and all, at each child of a moved
capability.  Proven equal (`linkSetParentRun_eq_impl`). -/
def linkSetParentRunImpl : Nat → SystemState → Nat → Nat → Nat → Nat → SystemState
  | 0, st, _, _, _, _ => st
  | k + 1, st, pc, ps, c, w =>
    if c = 0 then st
    else
      let o := SeLe4n.ObjId.ofNat (c - 1)
      let s := SeLe4n.Slot.ofNat (w - 1)
      let nc := st.slotLinkNodeWord o s .next
      let ns := st.slotLinkSlotWord o s .next
      let st1 := st.setSlotLinkWords o s .parent pc ps
      linkSetParentRunImpl k st1 pc ps nc ns

@[csimp] theorem linkSetParentRun_eq_impl : @linkSetParentRun = @linkSetParentRunImpl := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    funext st pc ps c w
    simp only [linkSetParentRun, linkSetParentRunImpl, ih]

theorem linkSetParentRun_spec : ∀ (k : Nat) {st : SystemState} (pc ps c w : Nat),
    st.objects.invExt →
    (∀ x ∈ st.slotLinkAt.walk k (decodeLink c w), st.slotInObject x) →
    (linkSetParentRun k st pc ps c w).objects.invExt ∧
      (∀ r, (linkSetParentRun k st pc ps c w).slotInObject r ↔ st.slotInObject r) ∧
      (linkSetParentRun k st pc ps c w).slotLinkAt =
        (st.slotLinkAt.walk k (decodeLink c w)).foldl
          (fun (L : LinkView) x => L.set x .parent (decodeLink pc ps)) st.slotLinkAt
  | 0, _, _, _, _, _, hInv, _ => ⟨hInv, fun _ => .rfl, rfl⟩
  | k + 1, st, pc, ps, c, w, hInv, hV => by
    unfold linkSetParentRun
    by_cases hc : c = 0
    · rw [if_pos hc, decodeLink_of_eq_zero w hc, walk_none]
      exact ⟨hInv, fun _ => .rfl, rfl⟩
    rw [if_neg hc]
    simp only
    rw [decodeLink_of_ne_zero w hc] at hV ⊢
    generalize hx : (⟨SeLe4n.ObjId.ofNat (c - 1), SeLe4n.Slot.ofNat (w - 1)⟩ : SlotRef) = x at *
    have hxo : SeLe4n.ObjId.ofNat (c - 1) = x.cnode := by rw [← hx]
    have hxs : SeLe4n.Slot.ofNat (w - 1) = x.slot := by rw [← hx]
    rw [hxo, hxs]
    simp only [LinkView.walk, List.foldl_cons] at hV ⊢
    have hxv := hV x (List.mem_cons_self ..)
    have eN := slotLinkAt_eq_decode st x .next
    obtain ⟨i1, v1, e1⟩ := setSlotLinkWords_step hInv hxv .parent pc ps
    have hW1 : (st.setSlotLinkWords x.cnode x.slot .parent pc ps).slotLinkAt.walk k
        (decodeLink (st.slotLinkNodeWord x.cnode x.slot .next)
          (st.slotLinkSlotWord x.cnode x.slot .next)) = st.slotLinkAt.walk k (st.slotLinkAt x .next) := by
      rw [e1, ← eN]
      exact LinkView.walk_congr k _ (fun v _ => by simp [LinkView.set])
    obtain ⟨j, vj, ej⟩ := linkSetParentRun_spec k pc ps _ _ i1
      (fun y hy => (v1 y).mpr (hV y (List.mem_cons_of_mem _ (hW1 ▸ hy))))
    refine ⟨j, fun r => (vj r).trans (v1 r), ?_⟩
    rw [ej, hW1, e1]

/-- **The link writes of moving `old` to `new`**, in words: the state form of
`LinkView.moveLinks` (`linkMoveNode_spec`).  `new` takes `old`'s four links,
`old`'s previous sibling (or, when `old` was first, its parent) and next
sibling name `new`, each child takes `new` as parent, and `old`'s links are
cleared, so `new` holds `old`'s place. -/
def linkMoveNode (st : SystemState) (oldCNode : SeLe4n.ObjId) (oldSlot : SeLe4n.Slot)
    (newCNode : SeLe4n.ObjId) (newSlot : SeLe4n.Slot) (k : Nat) : SystemState :=
  let uc := st.slotLinkNodeWord oldCNode oldSlot .parent
  let us := st.slotLinkSlotWord oldCNode oldSlot .parent
  let fc := st.slotLinkNodeWord oldCNode oldSlot .firstChild
  let fs := st.slotLinkSlotWord oldCNode oldSlot .firstChild
  let nc := st.slotLinkNodeWord oldCNode oldSlot .next
  let ns := st.slotLinkSlotWord oldCNode oldSlot .next
  let pc := st.slotLinkNodeWord oldCNode oldSlot .prev
  let ps := st.slotLinkSlotWord oldCNode oldSlot .prev
  let wc := newCNode.toNat + 1
  let ws := newSlot.toNat + 1
  let st1 := (((st.setSlotLinkWords newCNode newSlot .parent uc us).setSlotLinkWords newCNode newSlot
    .firstChild fc fs).setSlotLinkWords newCNode newSlot .next nc ns).setSlotLinkWords newCNode newSlot
    .prev pc ps
  let st2 := if pc = 0 then
      (if uc = 0 then st1
       else st1.setSlotLinkWords (SeLe4n.ObjId.ofNat (uc - 1)) (SeLe4n.Slot.ofNat (us - 1))
        .firstChild wc ws)
    else st1.setSlotLinkWords (SeLe4n.ObjId.ofNat (pc - 1)) (SeLe4n.Slot.ofNat (ps - 1)) .next wc ws
  let st3 := if nc = 0 then st2
    else st2.setSlotLinkWords (SeLe4n.ObjId.ofNat (nc - 1)) (SeLe4n.Slot.ofNat (ns - 1)) .prev wc ws
  let st4 := linkSetParentRun k st3 wc ws fc fs
  (((st4.setSlotLinkWords oldCNode oldSlot .parent 0 0).setSlotLinkWords oldCNode oldSlot .firstChild 0 0
    ).setSlotLinkWords oldCNode oldSlot .next 0 0).setSlotLinkWords oldCNode oldSlot .prev 0 0

theorem linkMoveNode_spec {st : SystemState} (hInv : st.objects.invExt) {old new : SlotRef}
    (k : Nat) (ho : st.slotInObject old) (hnw : st.slotInObject new)
    (hAll : ∀ r f x, st.slotLinkAt r f = some x → st.slotInObject x)
    (hSelf : ∀ w ∈ st.slotLinkAt.walk k (st.slotLinkAt old .firstChild),
      w ≠ new ∧ st.slotLinkAt old .prev ≠ some w) :
    (st.linkMoveNode old.cnode old.slot new.cnode new.slot k).objects.invExt ∧
      (∀ r, (st.linkMoveNode old.cnode old.slot new.cnode new.slot k).slotInObject r ↔ st.slotInObject r) ∧
      (st.linkMoveNode old.cnode old.slot new.cnode new.slot k).slotLinkAt =
        st.slotLinkAt.moveLinks old new (st.slotLinkAt.walk k (st.slotLinkAt old .firstChild)) := by
  have eF := slotLinkAt_eq_decode st old .firstChild
  have ePr := slotLinkAt_eq_decode st old .prev
  have eNx := slotLinkAt_eq_decode st old .next
  have eUp := slotLinkAt_eq_decode st old .parent
  have hdn := decodeLink_ref new
  unfold linkMoveNode
  simp only
  generalize st.slotLinkNodeWord old.cnode old.slot .prev = pc at *
  generalize st.slotLinkSlotWord old.cnode old.slot .prev = ps at *
  generalize st.slotLinkNodeWord old.cnode old.slot .next = nc at *
  generalize st.slotLinkSlotWord old.cnode old.slot .next = ns at *
  generalize st.slotLinkNodeWord old.cnode old.slot .parent = uc at *
  generalize st.slotLinkSlotWord old.cnode old.slot .parent = us at *
  generalize st.slotLinkNodeWord old.cnode old.slot .firstChild = fc at *
  generalize st.slotLinkSlotWord old.cnode old.slot .firstChild = fs at *
  generalize new.cnode.toNat + 1 = wc at *
  generalize new.slot.toNat + 1 = ws at *
  -- `new` takes `old`'s four links
  obtain ⟨i1, v1, e1⟩ := setSlotLinkWords_step hInv hnw .parent uc us
  obtain ⟨i2, v2, e2⟩ := setSlotLinkWords_step i1 ((v1 _).mpr hnw) .firstChild fc fs
  obtain ⟨i3, v3, e3⟩ := setSlotLinkWords_step i2 ((v2 _).mpr ((v1 _).mpr hnw)) .next nc ns
  obtain ⟨i4, v4, e4⟩ := setSlotLinkWords_step i3 ((v3 _).mpr ((v2 _).mpr ((v1 _).mpr hnw)))
    .prev pc ps
  generalize hS1 : (((st.setSlotLinkWords new.cnode new.slot .parent uc us).setSlotLinkWords
    new.cnode new.slot .firstChild fc fs).setSlotLinkWords new.cnode new.slot .next nc ns
    ).setSlotLinkWords new.cnode new.slot .prev pc ps = st1 at *
  have v14 : ∀ r, st1.slotInObject r ↔ st.slotInObject r := fun r =>
    ((v4 r).trans (v3 r)).trans ((v2 r).trans (v1 r))
  have e14 : st1.slotLinkAt = (((st.slotLinkAt.set new .parent (st.slotLinkAt old .parent)).set new
      .firstChild (st.slotLinkAt old .firstChild)).set new .next (st.slotLinkAt old .next)).set new .prev
      (st.slotLinkAt old .prev) := by
    rw [e4, e3, e2, e1, ePr, eNx, eUp, eF]
  -- `old`'s previous sibling, or else its parent, names `new`
  obtain ⟨st2, hst2, i5, v5, e5⟩ : ∃ st2, st2 = (if pc = 0 then
      (if uc = 0 then st1
       else st1.setSlotLinkWords (SeLe4n.ObjId.ofNat (uc - 1)) (SeLe4n.Slot.ofNat (us - 1))
        .firstChild wc ws)
      else st1.setSlotLinkWords (SeLe4n.ObjId.ofNat (pc - 1)) (SeLe4n.Slot.ofNat (ps - 1)) .next wc ws) ∧
      st2.objects.invExt ∧ (∀ r, st2.slotInObject r ↔ st.slotInObject r) ∧
      st2.slotLinkAt = (match st.slotLinkAt old .prev with
        | some p => st1.slotLinkAt.set p .next (some new)
        | none => match st.slotLinkAt old .parent with
          | some u => st1.slotLinkAt.set u .firstChild (some new)
          | none => st1.slotLinkAt) := by
    refine ⟨_, rfl, ?_⟩
    by_cases hp : pc = 0
    · rw [if_pos hp, ePr, decodeLink_of_eq_zero _ hp]
      by_cases hu : uc = 0
      · rw [if_pos hu, eUp, decodeLink_of_eq_zero _ hu]; exact ⟨i4, v14, rfl⟩
      · rw [if_neg hu, eUp, decodeLink_of_ne_zero _ hu]
        have hv := hAll old .parent _ (eUp.trans (decodeLink_of_ne_zero _ hu))
        obtain ⟨i, v, e⟩ := setSlotLinkWords_step i4 ((v14 _).mpr hv) .firstChild wc ws
        exact ⟨i, fun r => (v r).trans (v14 r), by rw [e, hdn]⟩
    · rw [if_neg hp, ePr, decodeLink_of_ne_zero _ hp]
      have hv := hAll old .prev _ (ePr.trans (decodeLink_of_ne_zero _ hp))
      obtain ⟨i, v, e⟩ := setSlotLinkWords_step i4 ((v14 _).mpr hv) .next wc ws
      exact ⟨i, fun r => (v r).trans (v14 r), by rw [e, hdn]⟩
  rw [← hst2]
  -- `old`'s next sibling names `new`
  obtain ⟨st3, hst3, i6, v6, e6⟩ : ∃ st3, st3 = (if nc = 0 then st2
      else st2.setSlotLinkWords (SeLe4n.ObjId.ofNat (nc - 1)) (SeLe4n.Slot.ofNat (ns - 1)) .prev wc ws) ∧
      st3.objects.invExt ∧ (∀ r, st3.slotInObject r ↔ st.slotInObject r) ∧
      st3.slotLinkAt = (match st.slotLinkAt old .next with
        | some x => st2.slotLinkAt.set x .prev (some new)
        | none => st2.slotLinkAt) := by
    refine ⟨_, rfl, ?_⟩
    by_cases hx : nc = 0
    · rw [if_pos hx, eNx, decodeLink_of_eq_zero _ hx]; exact ⟨i5, v5, rfl⟩
    · rw [if_neg hx, eNx, decodeLink_of_ne_zero _ hx]
      have hv := hAll old .next _ (eNx.trans (decodeLink_of_ne_zero _ hx))
      obtain ⟨i, v, e⟩ := setSlotLinkWords_step i5 ((v5 _).mpr hv) .prev wc ws
      exact ⟨i, fun r => (v r).trans (v5 r), by rw [e, hdn]⟩
  rw [← hst3]
  -- the children take `new` as parent
  have hW : st3.slotLinkAt.walk k (decodeLink fc fs) = st.slotLinkAt.walk k (st.slotLinkAt old .firstChild) := by
    rw [← eF, e6, e5, e14]
    refine LinkView.walk_congr k _ (fun w hw => ?_)
    obtain ⟨hwn, hpw⟩ := hSelf w hw
    have hpw' : ∀ p, st.slotLinkAt old .prev = some p → w ≠ p := fun p hp e => hpw (e ▸ hp)
    cases hX : st.slotLinkAt old .next <;> cases hP : st.slotLinkAt old .prev <;>
      cases st.slotLinkAt old .parent <;>
      first
        | (have := hpw' _ hP; simp [LinkView.set, hwn, this])
        | simp [LinkView.set, hwn]
  obtain ⟨i7, v7, e7⟩ := linkSetParentRun_spec k wc ws fc fs i6
    (fun x hx => (v6 x).mpr (by
      rw [hW] at hx
      rcases LinkView.mem_walk hx with h | ⟨v, h⟩
      · exact hAll _ _ _ h
      · exact hAll _ _ _ h))
  have ho7 := (v7 old).mpr ((v6 old).mpr ho)
  obtain ⟨i8, v8, e8⟩ := setSlotLinkWords_step i7 ho7 .parent 0 0
  obtain ⟨i9, v9, e9⟩ := setSlotLinkWords_step i8 ((v8 old).mpr ho7) .firstChild 0 0
  obtain ⟨i10, v10, e10⟩ := setSlotLinkWords_step i9 ((v9 old).mpr ((v8 old).mpr ho7)) .next 0 0
  obtain ⟨i11, v11, e11⟩ := setSlotLinkWords_step i10
    ((v10 old).mpr ((v9 old).mpr ((v8 old).mpr ho7))) .prev 0 0
  refine ⟨i11, fun r => ((v11 r).trans (v10 r)).trans (((v9 r).trans (v8 r)).trans
    ((v7 r).trans (v6 r))), ?_⟩
  rw [e11, e10, e9, e8, e7, hW, hdn, e6, e5, e14]
  rfl

/-- **Append `r` to the root chain after `t`**, its last slot, in words: the
state form of `LinkView.appendRoot` (`slotLinkAt_linkAppendRoot`). -/
def linkAppendRoot (st : SystemState) (t : Option SlotRef) (r : SlotRef) : SystemState :=
  match t with
  | none => st
  | some x =>
    (st.setSlotLinkWords r.cnode r.slot .prev (x.cnode.toNat + 1) (x.slot.toNat + 1)).setSlotLinkWords
      x.cnode x.slot .next (r.cnode.toNat + 1) (r.slot.toNat + 1)

theorem linkAppendRoot_spec {st : SystemState} (hInv : st.objects.invExt) {t : Option SlotRef}
    {r : SlotRef} (hr : st.slotInObject r) (ht : ∀ x, t = some x → st.slotInObject x) :
    (st.linkAppendRoot t r).objects.invExt ∧
      (∀ q, (st.linkAppendRoot t r).slotInObject q ↔ st.slotInObject q) ∧
      (st.linkAppendRoot t r).slotLinkAt = st.slotLinkAt.appendRoot t r := by
  cases t with
  | none => exact ⟨hInv, fun _ => .rfl, rfl⟩
  | some x =>
    obtain ⟨i1, v1, e1⟩ := setSlotLinkWords_step hInv hr .prev (x.cnode.toNat + 1) (x.slot.toNat + 1)
    obtain ⟨i2, v2, e2⟩ := setSlotLinkWords_step i1 ((v1 x).mpr (ht x rfl)) .next
      (r.cnode.toNat + 1) (r.slot.toNat + 1)
    refine ⟨i2, fun q => (v2 q).trans (v1 q), ?_⟩
    show (((st.setSlotLinkWords r.cnode r.slot .prev (x.cnode.toNat + 1) (x.slot.toNat + 1)).setSlotLinkWords
      x.cnode x.slot .next (r.cnode.toNat + 1) (r.slot.toNat + 1))).slotLinkAt = _
    rw [e2, e1, decodeLink_ref, decodeLink_ref]
    rfl

/-- The slots a walk visits are link targets, so slots of live CNodes when every
link names one. -/
theorem walk_valid {st : SystemState}
    (hAll : ∀ r f x, st.slotLinkAt r f = some x → st.slotInObject x) (k : Nat) (r : SlotRef)
    (f : LinkField) : ∀ x ∈ st.slotLinkAt.walk k (st.slotLinkAt r f), st.slotInObject x := by
  intro x hx
  rcases LinkView.mem_walk hx with h | ⟨v, h⟩
  · exact hAll _ _ _ h
  · exact hAll _ _ _ h

/-- Two CNodes that agree off their derivation links agree on anything that
reads past those links (slots, geometry). -/
@[elab_without_expected_type]
theorem _root_.SeLe4n.Model.CNode.proj_eq_of_withoutLinks_eq {α : Sort _} {a b : CNode} (f : CNode → α)
    (h : a.withoutLinks = b.withoutLinks)
    (hf : ∀ c : CNode, f c.withoutLinks = f c := by intro; rfl) : f a = f b := by
  rw [← hf a, ← hf b, h]

namespace objectsAgreeOffDerivationLinks

theorem of_objects_eq {st st' : SystemState} (h : st'.objects = st.objects) :
    objectsAgreeOffDerivationLinks st' st := fun _ => .inl (by rw [h])

/-- The relation reads the object stores alone. -/
theorem congr {a a' b b' : SystemState} (ha : a'.objects = a.objects)
    (hb : b'.objects = b.objects) (h : objectsAgreeOffDerivationLinks a b) :
    objectsAgreeOffDerivationLinks a' b' := fun x => by
  unfold objectAgreesOffDerivationLinksAt; rw [ha, hb]; exact h x

theorem trans {st₁ st₂ st₃ : SystemState} (h₂ : objectsAgreeOffDerivationLinks st₃ st₂)
    (h₁ : objectsAgreeOffDerivationLinks st₂ st₁) : objectsAgreeOffDerivationLinks st₃ st₁ :=
  fun oid => (h₂ oid).trans (h₁ oid)

variable {st st' : SystemState} (h : objectsAgreeOffDerivationLinks st' st)
include h

theorem cnode_back {oid : SeLe4n.ObjId} {cn' : CNode} (h' : st'.objects[oid]? = some (.cnode cn')) :
    ∃ cn, st.objects[oid]? = some (.cnode cn) ∧ cn'.withoutLinks = cn.withoutLinks := by
  rcases h oid with e | ⟨cn, cn'', ha, hb, hc⟩ | ⟨_, _, _, hb, _⟩
  · exact ⟨cn', e ▸ h', rfl⟩
  · rw [hb] at h'; cases h'; exact ⟨cn, ha, hc⟩
  · rw [hb] at h'; cases h'

theorem cnode_fwd {oid : SeLe4n.ObjId} {cn : CNode} (hc : st.objects[oid]? = some (.cnode cn)) :
    ∃ cn', st'.objects[oid]? = some (.cnode cn') ∧ cn'.withoutLinks = cn.withoutLinks :=
  (h oid).cnode_fwd hc

theorem tcb_back {oid : SeLe4n.ObjId} {t' : TCB} (h' : st'.objects[oid]? = some (.tcb t')) :
    ∃ t, st.objects[oid]? = some (.tcb t) ∧ t'.withoutLinks = t.withoutLinks :=
  (h oid).tcb_back h'

theorem tcb_fwd {oid : SeLe4n.ObjId} {t : TCB} (hc : st.objects[oid]? = some (.tcb t)) :
    ∃ t', st'.objects[oid]? = some (.tcb t') ∧ t'.withoutLinks = t.withoutLinks :=
  (h oid).tcb_fwd hc

/-- At every key the objects agree off their links (`KernelObject.withoutLinks`). -/
theorem map_withoutLinks (oid : SeLe4n.ObjId) :
    (st'.objects[oid]?).map KernelObject.withoutLinks =
      (st.objects[oid]?).map KernelObject.withoutLinks :=
  (h oid).map_withoutLinks

/-- **A slot reads the same capability** in both stores: links are not slots. -/
theorem slotCap {oid : SeLe4n.ObjId} :
    (st'.objects[oid]?).map KernelObject.slotCap = (st.objects[oid]?).map KernelObject.slotCap := by
  rcases h oid with e | ⟨cn, cn', ha, hb, hw⟩ | ⟨t, t', ha, hb, hw⟩
  · rw [e]
  · rw [ha, hb]; simp only [Option.map_some]
    exact congrArg some (funext fun s => CNode.proj_eq_of_withoutLinks_eq (·.lookup s) hw)
  · rw [ha, hb]; simp only [Option.map_some]
    exact congrArg some (funext fun s => TCB.proj_eq_of_withoutLinks_eq (·.spaceSlotCap s) hw)

/-- An object read in the later state was there before, with the same slots
and slot set. -/
theorem obj_slots_back {oid : SeLe4n.ObjId} {o' : KernelObject} (h' : st'.objects[oid]? = some o') :
    ∃ o, st.objects[oid]? = some o ∧ o'.slotCap = o.slotCap ∧ (∀ s, o'.hasSlot s ↔ o.hasSlot s) := by
  rcases h oid with e | ⟨cn, cn', ha, hb, hw⟩ | ⟨t, t', ha, hb, hw⟩
  · exact ⟨o', e ▸ h', rfl, fun _ => .rfl⟩
  · rw [hb] at h'; cases h'
    refine ⟨_, ha, funext fun s => CNode.proj_eq_of_withoutLinks_eq (·.lookup s) hw, fun s => ?_⟩
    have := congrArg CNode.radixWidth hw; simp only [CNode.radixWidth_withoutLinks] at this
    show s.toNat < 2 ^ cn'.radixWidth ↔ s.toNat < 2 ^ cn.radixWidth
    rw [this]
  · rw [hb] at h'; cases h'
    exact ⟨_, ha, funext fun s => TCB.proj_eq_of_withoutLinks_eq (·.spaceSlotCap s) hw,
      fun _ => .rfl⟩

/-- An object of `st` is still there, with the same slots and slot set. -/
theorem obj_slots_fwd {oid : SeLe4n.ObjId} {o : KernelObject} (hc : st.objects[oid]? = some o) :
    ∃ o', st'.objects[oid]? = some o' ∧ o'.slotCap = o.slotCap ∧ (∀ s, o'.hasSlot s ↔ o.hasSlot s) := by
  rcases h oid with e | ⟨cn, cn', ha, hb, hw⟩ | ⟨t, t', ha, hb, hw⟩
  · exact ⟨o, e.trans hc, rfl, fun _ => .rfl⟩
  · rw [ha] at hc; cases hc
    refine ⟨_, hb, funext fun s => CNode.proj_eq_of_withoutLinks_eq (·.lookup s) hw, fun s => ?_⟩
    have := congrArg CNode.radixWidth hw; simp only [CNode.radixWidth_withoutLinks] at this
    show s.toNat < 2 ^ cn'.radixWidth ↔ s.toNat < 2 ^ cn.radixWidth
    rw [this]
  · rw [ha] at hc; cases hc
    exact ⟨_, hb, funext fun s => TCB.proj_eq_of_withoutLinks_eq (·.spaceSlotCap s) hw,
      fun _ => .rfl⟩

/-- Link writes keep every slot a slot of a live object, or not. -/
theorem slotInObject_iff (r : SlotRef) : st'.slotInObject r ↔ st.slotInObject r := by
  constructor
  · rintro ⟨o', hc', hs⟩
    obtain ⟨o, hc, -, hS⟩ := h.obj_slots_back hc'
    exact ⟨o, hc, (hS _).mp hs⟩
  · rintro ⟨o, hc, hs⟩
    obtain ⟨o', hc', -, hS⟩ := h.obj_slots_fwd hc
    exact ⟨o', hc', (hS _).mpr hs⟩

theorem obj_back {oid : SeLe4n.ObjId} {o : KernelObject} (h' : st'.objects[oid]? = some o)
    (hn : ∀ cn, o ≠ .cnode cn) (ht : ∀ t, o ≠ .tcb t := by intro _ e; cases e) :
    st.objects[oid]? = some o :=
  (h oid).obj_back h' hn ht

theorem obj_fwd {oid : SeLe4n.ObjId} {o : KernelObject} (h' : st.objects[oid]? = some o)
    (hn : ∀ cn, o ≠ .cnode cn) (ht : ∀ t, o ≠ .tcb t := by intro _ e; cases e) :
    st'.objects[oid]? = some o :=
  (h oid).obj_fwd h' hn ht

/-- An object holding no slot reads the same in both stores. -/
theorem obj_iff {oid : SeLe4n.ObjId} {o : KernelObject} (hn : ∀ cn, o ≠ .cnode cn)
    (ht : ∀ t, o ≠ .tcb t := by intro _ e; cases e) :
    st'.objects[oid]? = some o ↔ st.objects[oid]? = some o :=
  ⟨fun e => h.obj_back e hn ht, fun e => h.obj_fwd e hn ht⟩

theorem none_iff {oid : SeLe4n.ObjId} : st'.objects[oid]? = none ↔ st.objects[oid]? = none := by
  rcases h oid with e | ⟨cn, cn', ha, hb, _⟩ | ⟨t, t', ha, hb, _⟩
  · rw [e]
  · rw [ha, hb]; simp
  · rw [ha, hb]; simp

/-- The object-slot read never reads links. -/
theorem slotCapAt (r : SlotRef) : st'.slotCapAt r = st.slotCapAt r := by
  unfold SystemState.slotCapAt SystemState.getObject?
  rcases h r.cnode with e | ⟨cn, cn', ha, hb, hw⟩ | ⟨t, t', ha, hb, hw⟩
  · rw [e]
  · rw [ha, hb]; exact CNode.proj_eq_of_withoutLinks_eq (·.lookup r.slot) hw
  · rw [ha, hb]; exact TCB.proj_eq_of_withoutLinks_eq (fun x : TCB => x.spaceSlotCap r.slot) hw

/-- Slot lookups never read links. -/
theorem lookupSlotCap (r : SlotRef) : st'.lookupSlotCap r = st.lookupSlotCap r := by
  unfold SystemState.lookupSlotCap SystemState.lookupCNode
  rcases h r.cnode with e | ⟨cn, cn', ha, hb, hw⟩ | ⟨t, t', ha, hb, _⟩
  · rw [e]
  · rw [ha, hb]; exact CNode.proj_eq_of_withoutLinks_eq (·.lookup r.slot) hw
  · rw [ha, hb]

theorem getCNode?_isSome (id : SeLe4n.ObjId) :
    (st'.getCNode? id).isSome = (st.getCNode? id).isSome := by
  unfold SystemState.getCNode?
  rcases h id with e | ⟨cn, cn', ha, hb, _⟩ | ⟨t, t', ha, hb, _⟩
  · rw [e]
  · rw [ha, hb]; rfl
  · rw [ha, hb]

/-- A thread reads the same once its space slots' links are cleared. -/
theorem getTcb? (tid : SeLe4n.ThreadId) :
    (st'.getTcb? tid).map TCB.withoutLinks = (st.getTcb? tid).map TCB.withoutLinks := by
  unfold SystemState.getTcb?
  rcases h tid.toObjId with e | ⟨cn, cn', ha, hb, _⟩ | ⟨t, t', ha, hb, hw⟩
  · rw [e]
  · rw [ha, hb]
  · rw [ha, hb]; simp only [Option.map_some, hw]

/-- …so a thread is present in one store exactly when it is in the other. -/
theorem getTcb?_isSome (tid : SeLe4n.ThreadId) :
    (st'.getTcb? tid).isSome = (st.getTcb? tid).isSome := by
  have := congrArg Option.isSome (h.getTcb? tid)
  simpa only [Option.isSome_map] using this

theorem getSchedContext? (scId : SeLe4n.SchedContextId) :
    st'.getSchedContext? scId = st.getSchedContext? scId := by
  unfold SystemState.getSchedContext?
  rcases h scId.toObjId with e | ⟨cn, cn', ha, hb, _⟩ | ⟨t, t', ha, hb, _⟩
  · rw [e]
  · rw [ha, hb]
  · rw [ha, hb]

theorem getReply? (rid : SeLe4n.ReplyId) : st'.getReply? rid = st.getReply? rid := by
  unfold SystemState.getReply?
  rcases h rid.toObjId with e | ⟨cn, cn', ha, hb, _⟩ | ⟨t, t', ha, hb, _⟩
  · rw [e]
  · rw [ha, hb]
  · rw [ha, hb]

end objectsAgreeOffDerivationLinks

/-- **A state reached from `st₀` by link-word writes alone**: what every link
writer below produces.  A property every single link write keeps holds of every
state so reached (`linkReach.closed`), so a consumer frames a writer once, at
`setSlotLinkWords`. -/
inductive linkReach : SystemState → SystemState → Prop
  | refl (st : SystemState) : linkReach st st
  | step {st₀ st : SystemState} (h : linkReach st₀ st) (o : SeLe4n.ObjId)
      (s : SeLe4n.Slot) (f : LinkField) (c w : Nat) :
      linkReach st₀ (st.setSlotLinkWords o s f c w)

theorem linkReach.trans {st₀ st₁ st₂ : SystemState} (h₁ : linkReach st₀ st₁)
    (h₂ : linkReach st₁ st₂) : linkReach st₀ st₂ := by
  induction h₂ with
  | refl => exact h₁
  | step _ o s f c w ih => exact ih.step o s f c w

/-- A property of well-formed states that every link write keeps holds after
any run of link writes. -/
theorem linkReach.closed {P : SystemState → Prop}
    (hP : ∀ st o s f c w, st.objects.invExt → P st → P (st.setSlotLinkWords o s f c w))
    {st₀ st : SystemState} (h : linkReach st₀ st) (hInv : st₀.objects.invExt) (h₀ : P st₀) :
    P st ∧ st.objects.invExt := by
  induction h with
  | refl => exact ⟨h₀, hInv⟩
  | step _ o s f c w ih =>
      exact ⟨hP _ o s f c w ih.2 ih.1, setSlotLinkWords_invExt ih.2 o s f c w⟩

theorem linkReach.cdt {st₀ st : SystemState} (h : linkReach st₀ st) : st.cdt = st₀.cdt := by
  induction h with
  | refl => rfl
  | step _ o s f c w ih => rw [setSlotLinkWords_cdt]; exact ih

theorem setSlotLinkWords_fields (st : SystemState) (o : SeLe4n.ObjId) (s : SeLe4n.Slot)
    (f : LinkField) (c w : Nat) :
    st.setSlotLinkWords o s f c w = { st with objects := (st.setSlotLinkWords o s f c w).objects } := by
  unfold setSlotLinkWords getObject? modifyObject
  split <;> rfl

/-- A link write commutes with replacing the tree: it reads and writes objects alone. -/
theorem setSlotLinkWords_with_cdt (st : SystemState) (cdt : CapDerivationTree) (o : SeLe4n.ObjId)
    (s : SeLe4n.Slot) (f : LinkField) (c w : Nat) :
    ({ st with cdt := cdt } : SystemState).setSlotLinkWords o s f c w =
      { st.setSlotLinkWords o s f c w with cdt := cdt } := by
  unfold setSlotLinkWords getObject? modifyObject
  have e : ({ st with cdt := cdt } : SystemState).objects = st.objects := rfl
  rw [e]
  cases h : st.objects[o]? with
  | none => rfl
  | some ob => cases ob <;> rfl

/-- Every field but the objects is the start state's. -/
theorem linkReach.fields {st₀ st : SystemState} (h : linkReach st₀ st) :
    st = { st₀ with objects := st.objects } := by
  induction h with
  | refl => rfl
  | step _ o s f c w ih => rw [setSlotLinkWords_fields]; rw [ih]

/-- Link writes run the same with the tree replaced. -/
theorem linkReach.with_cdt {st₀ st : SystemState} (h : linkReach st₀ st) (cdt : CapDerivationTree) :
    linkReach { st₀ with cdt := cdt } { st with cdt := cdt } := by
  induction h with
  | refl => exact .refl _
  | step _ o s f c w ih => rw [← setSlotLinkWords_with_cdt]; exact ih.step o s f c w

theorem linkReach.invExt {st₀ st : SystemState} (h : linkReach st₀ st)
    (hInv : st₀.objects.invExt) : st.objects.invExt :=
  (h.closed (P := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) hInv trivial).2

theorem linkReach.linksOnly {st₀ st : SystemState} (h : linkReach st₀ st)
    (hInv : st₀.objects.invExt) : linksOnlyWrite st₀ st := by
  induction h with
  | refl => exact linksOnlyWrite.refl _
  | step h' o s f c w ih =>
      exact ih.trans (setSlotLinkWords_linksOnlyWrite (h'.invExt hInv) o s f c w)

theorem linkReach.agree {st₀ st : SystemState} (h : linkReach st₀ st)
    (hInv : st₀.objects.invExt) : objectsAgreeOffDerivationLinks st st₀ :=
  (h.linksOnly hInv).2

/-- A write of derivation links keeps the pool table. -/
theorem linkReach.asidPools {st₀ st : SystemState} (hR : linkReach st₀ st) :
    st.asidPools = st₀.asidPools := by
  induction hR with
  | refl => rfl
  | step _ o s f c w ih =>
    rw [← ih]; unfold setSlotLinkWords; split <;> rfl

/-- WS-SX SX53.2 part 8: **a write of derivation links keeps every pool
object**: it rewrites CNodes and threads alone. -/
theorem linkReach.asidPoolAt? {st₀ st : SystemState} (hR : linkReach st₀ st)
    (hInv : st₀.objects.invExt) (oid : SeLe4n.ObjId) : st.asidPoolAt? oid = st₀.asidPoolAt? oid := by
  unfold SystemState.asidPoolAt?
  rcases hR.agree hInv oid with e | ⟨cn, cn', h1, h2, -⟩ | ⟨t, t', h1, h2, -⟩
  · rw [e]
  · rw [h1, h2]
  · rw [h1, h2]

/-- **A write of derivation links keeps the pool view.** -/
theorem linkReach.asidPoolView {st₀ st : SystemState} (hR : linkReach st₀ st)
    (hInv : st₀.objects.invExt) : st.asidPoolView = st₀.asidPoolView :=
  SystemState.asidPoolView_congr hR.asidPools (hR.asidPoolAt? hInv)

/-- A link write keeps the object store's `invExtK`: it inserts at a key the
store holds, or writes nothing. -/
theorem setSlotLinkWords_invExtK {st : SystemState} (hK : st.objects.invExtK)
    (o : SeLe4n.ObjId) (s : SeLe4n.Slot) (f : LinkField) (c w : Nat) :
    (st.setSlotLinkWords o s f c w).objects.invExtK := by
  cases h : st.objects[o]? with
  | none =>
      have e : st.setSlotLinkWords o s f c w = st := by
        unfold setSlotLinkWords getObject?; rw [h]
      rw [e]; exact hK
  | some ob =>
      rcases setSlotLinkWords_of_object h s f c w with e | ⟨-, e⟩
      · rw [e]; exact RHTable.insert_preserves_invExtK _ _ _ hK
      · rw [e]; exact hK

theorem linkReach.invExtK {st₀ st : SystemState} (h : linkReach st₀ st)
    (hInv : st₀.objects.invExt) (hK : st₀.objects.invExtK) : st.objects.invExtK :=
  (h.closed (P := fun s => s.objects.invExtK)
    (fun _ o sl f c w _ hs => setSlotLinkWords_invExtK hs o sl f c w) hInv hK).1

/-- Link writes keep every table's `invExtK`: they write the object store alone. -/
theorem linkReach.allTablesInvExtK {st₀ st : SystemState} (h : linkReach st₀ st)
    (hAll : st₀.allTablesInvExtK) : st.allTablesInvExtK := by
  have hK := h.invExtK hAll.objects.1 hAll.objects
  rw [h.fields]
  exact ⟨hK, hAll.objectTypes, hAll.interfaceRegistry, hAll.objectIndexSet⟩

/-- Link writes keep every object's kind at every key. -/
theorem objectsAgreeOffDerivationLinks.objectType {st st' : SystemState}
    (h : objectsAgreeOffDerivationLinks st' st) (oid : SeLe4n.ObjId) :
    (st'.objects[oid]?).map KernelObject.objectType =
      (st.objects[oid]?).map KernelObject.objectType := by
  have e := (h oid).map_withoutLinks
  have hk : ∀ o : KernelObject, o.withoutLinks.objectType = o.objectType := by
    intro o; cases o <;> rfl
  have := congrArg (Option.map KernelObject.objectType) e
  simpa only [Option.map_map, Function.comp_def, hk] using this

/-- Link writes keep the lifecycle's record of every object's kind. -/
theorem linkReach.objectTypeMetadataConsistent {st₀ st : SystemState} (h : linkReach st₀ st)
    (hInv : st₀.objects.invExt) (hC : st₀.objectTypeMetadataConsistent) :
    st.objectTypeMetadataConsistent := by
  intro oid
  rw [(h.agree hInv).objectType oid, ← hC oid]
  unfold lookupObjectTypeMeta
  rw [h.fields]

/-- WS-UC UC3: link writes never shrink the object table. -/
theorem linkReach.capacity_le {st₀ st : SystemState} (h : linkReach st₀ st) :
    st₀.objects.capacity ≤ st.objects.capacity := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ o s f c w ih =>
    unfold setSlotLinkWords
    split
    · exact SystemState.le_modifyObject_objects_capacity _ _ _ ih
    · exact SystemState.le_modifyObject_objects_capacity _ _ _ ih
    · exact ih

/-- WS-UC UC2: link writes keep the ghost bookkeeping in agreement: they keep
every ghost and every object's kind. -/
theorem linkReach.bookkeepingAgreesUnbounded {st₀ st : SystemState} (h : linkReach st₀ st)
    (hInv : st₀.objects.invExt) (hA : st₀.bookkeepingAgreesUnbounded) :
    st.bookkeepingAgreesUnbounded :=
  hA.of_frame (by rw [h.fields]) (by rw [h.fields]) (fun x => by
      have e := congrArg Option.isSome ((h.agree hInv).objectType x)
      simpa only [Option.isSome_map] using e)
    (h.objectTypeMetadataConsistent hInv hA.types) (by rw [h.fields]) h.capacity_le

/-- Link writes keep the agreement, its count bound and the pools: they keep
the index, the pools and every object's kind. -/
theorem linkReach.bookkeepingAgrees {st₀ st : SystemState} (h : linkReach st₀ st)
    (hInv : st₀.objects.invExt) (hA : st₀.bookkeepingAgrees) : st.bookkeepingAgrees :=
  hA.of_frame (by rw [h.fields]) (by rw [h.fields]) (fun x => by
      have e := congrArg Option.isSome ((h.agree hInv).objectType x)
      simpa only [Option.isSome_map] using e)
    (h.objectTypeMetadataConsistent hInv hA.types) (by rw [h.fields]) h.capacity_le
    (by rw [h.fields])

theorem linkAddChild_reach {st₀ st : SystemState} (h : linkReach st₀ st) (p c : SlotRef) :
    linkReach st₀ (st.linkAddChild p c) := by
  have h3 := ((h.step c.cnode c.slot .parent (p.cnode.toNat + 1) (p.slot.toNat + 1)).step
    c.cnode c.slot .next (st.slotLinkNodeWord p.cnode p.slot .firstChild)
      (st.slotLinkSlotWord p.cnode p.slot .firstChild)).step c.cnode c.slot .prev 0 0
  unfold linkAddChild
  simp only
  split
  · exact h3.step _ _ _ _ _
  · exact (h3.step _ _ _ _ _).step _ _ _ _ _

theorem linkUnlinkChild_reach {st₀ st : SystemState} (h : linkReach st₀ st) (n : SlotRef) :
    linkReach st₀ (st.linkUnlinkChild n.cnode n.slot) := by
  unfold linkUnlinkChild; simp only
  have h1 : linkReach st₀ (if st.slotLinkNodeWord n.cnode n.slot .prev = 0 then
      (if st.slotLinkNodeWord n.cnode n.slot .parent = 0 then st
       else st.setSlotLinkWords (SeLe4n.ObjId.ofNat (st.slotLinkNodeWord n.cnode n.slot .parent - 1))
        (SeLe4n.Slot.ofNat (st.slotLinkSlotWord n.cnode n.slot .parent - 1)) .firstChild
        (st.slotLinkNodeWord n.cnode n.slot .next) (st.slotLinkSlotWord n.cnode n.slot .next))
      else st.setSlotLinkWords (SeLe4n.ObjId.ofNat (st.slotLinkNodeWord n.cnode n.slot .prev - 1))
        (SeLe4n.Slot.ofNat (st.slotLinkSlotWord n.cnode n.slot .prev - 1)) .next
        (st.slotLinkNodeWord n.cnode n.slot .next) (st.slotLinkSlotWord n.cnode n.slot .next)) := by
    split
    · split
      · exact h
      · exact h.step _ _ _ _ _
    · exact h.step _ _ _ _ _
  generalize (if st.slotLinkNodeWord n.cnode n.slot .prev = 0 then _ else _) = st1 at h1 ⊢
  have h2 : linkReach st₀ (if st.slotLinkNodeWord n.cnode n.slot .next = 0 then st1
      else st1.setSlotLinkWords (SeLe4n.ObjId.ofNat (st.slotLinkNodeWord n.cnode n.slot .next - 1))
        (SeLe4n.Slot.ofNat (st.slotLinkSlotWord n.cnode n.slot .next - 1)) .prev
        (st.slotLinkNodeWord n.cnode n.slot .prev) (st.slotLinkSlotWord n.cnode n.slot .prev)) := by
    split
    · exact h1
    · exact h1.step _ _ _ _ _
  exact ((h2.step _ _ _ _ _).step _ _ _ _ _).step _ _ _ _ _

theorem linkSpliceRun_reach : ∀ (k : Nat) {st₀ st : SystemState} (uc us xc xs c w : Nat),
    linkReach st₀ st → linkReach st₀ (linkSpliceRun k st uc us xc xs c w)
  | 0, _, _, _, _, _, _, _, _, h => h
  | k + 1, _, _, uc, us, xc, xs, c, w, h => by
    unfold linkSpliceRun
    split
    · exact h
    · simp only
      split
      · split
        · exact (h.step _ _ _ _ _).step _ _ _ _ _
        · exact ((h.step _ _ _ _ _).step _ _ _ _ _).step _ _ _ _ _
      · exact linkSpliceRun_reach k uc us xc xs _ _ (h.step _ _ _ _ _)

theorem linkSetParentRun_reach : ∀ (k : Nat) {st₀ st : SystemState} (pc ps c w : Nat),
    linkReach st₀ st → linkReach st₀ (linkSetParentRun k st pc ps c w)
  | 0, _, _, _, _, _, _, h => h
  | k + 1, _, _, pc, ps, c, w, h => by
    unfold linkSetParentRun
    split
    · exact h
    · exact linkSetParentRun_reach k pc ps _ _ (h.step _ _ _ _ _)

theorem linkSpliceNode_reach {st₀ st : SystemState} (h : linkReach st₀ st) (n : SlotRef) (k : Nat) :
    linkReach st₀ (st.linkSpliceNode n.cnode n.slot k) := by
  unfold linkSpliceNode; simp only
  split
  · exact linkUnlinkChild_reach h n
  · repeat (first | exact h | apply linkReach.step | apply linkSpliceRun_reach | split)

theorem linkMoveNode_reach {st₀ st : SystemState} (h : linkReach st₀ st) (old new : SlotRef)
    (k : Nat) : linkReach st₀ (st.linkMoveNode old.cnode old.slot new.cnode new.slot k) := by
  unfold linkMoveNode; simp only
  repeat (first | exact h | apply linkReach.step | apply linkSetParentRun_reach | split)

theorem linkAppendRoot_reach {st₀ st : SystemState} (h : linkReach st₀ st) (t : Option SlotRef)
    (r : SlotRef) : linkReach st₀ (st.linkAppendRoot t r) := by
  cases t with
  | none => exact h
  | some x => exact (h.step _ _ _ _ _).step _ _ _ _ _

/-! ## Tree updates with the links that spell them

Each tree update the kernel makes, then its link writes (which read only links,
so they may follow the tree's own update).  A splice walks its child run with
fuel one past the tree's edge bound, so the walk reaches the run's last slot
and closes the run onto the next sibling; a move walks with the edge bound
(`LinksAgree.walk_firstChild`).  Given links that agree with an acyclic tree
whose every slot lies in a live CNode, the post-state's links agree with the
post-state's tree. -/

/-- **Record `c` as derived from `p`**: the edge, and the links that spell it. -/
@[inline] def cdtAddChild (st : SystemState) (p c : SlotRef) (op : DerivationOp) : SystemState :=
  (st.modifyCdt (·.addEdge p c op)).linkAddChild p c

/-- **Splice `n` out of the tree**, its children taking its place among its
siblings. -/
@[inline] def cdtSplice (st : SystemState) (n : SlotRef) : SystemState :=
  let k := st.cdt.edgeBound + 1
  (st.modifyCdt (·.spliceNode n)).linkSpliceNode n.cnode n.slot k

/-- **Move node `old` to slot `new`**, `new` taking `old`'s place. -/
@[inline] def cdtMove (st : SystemState) (old new : SlotRef) : SystemState :=
  let k := st.cdt.edgeBound
  (st.modifyCdt (·.moveNode old new)).linkMoveNode old.cnode old.slot new.cnode new.slot k

/-- **Append `r` to the root chain** after `t`, the chain's last slot. -/
@[inline] def cdtAppendRoot (st : SystemState) (t : Option SlotRef) (r : SlotRef) : SystemState :=
  (st.modifyCdt (·.appendRoot r)).linkAppendRoot t r

theorem cdtAddChild_reach (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    linkReach { st with cdt := st.cdt.addEdge p c op } (st.cdtAddChild p c op) :=
  linkAddChild_reach (linkReach.refl _) p c

theorem cdtSplice_reach (st : SystemState) (n : SlotRef) :
    linkReach { st with cdt := st.cdt.spliceNode n } (st.cdtSplice n) :=
  linkSpliceNode_reach (linkReach.refl _) n _

theorem cdtMove_reach (st : SystemState) (old new : SlotRef) :
    linkReach { st with cdt := st.cdt.moveNode old new } (st.cdtMove old new) :=
  linkMoveNode_reach (linkReach.refl _) old new _

theorem cdtAppendRoot_reach (st : SystemState) (t : Option SlotRef) (r : SlotRef) :
    linkReach { st with cdt := st.cdt.appendRoot r } (st.cdtAppendRoot t r) :=
  linkAppendRoot_reach (linkReach.refl _) t r

/-- Adding `c` under `p` keeps the links agreeing with the tree, when the tree
does not name `c` yet and every slot involved lies in a live CNode. -/
theorem cdtAddChild_agree {st : SystemState} (hInv : st.objects.invExt)
    (hL : LinksAgree st.slotLinkAt st.cdt) (hM : ∀ r, st.cdt.mentions r → st.slotInObject r)
    {p c : SlotRef} (op : DerivationOp) (hp : st.slotInObject p) (hc : st.slotInObject c)
    (hcN : ¬ st.cdt.mentions c) (hpc : p ≠ c) :
    LinksAgree (st.cdtAddChild p c op).slotLinkAt (st.cdtAddChild p c op).cdt := by
  rw [(cdtAddChild_reach st p c op).cdt]
  unfold cdtAddChild; simp only [modifyCdt_eq]
  rw [slotLinkAt_linkAddChild (st := { st with cdt := st.cdt.addEdge p c op }) hInv hp hc
    (fun x hx => hM x (hL.target_mentions hx))]
  exact hL.addChild op hcN hpc

/-- Appending a slot of a live CNode that the tree does not name to the root
chain, after the chain's last slot, keeps the links agreeing with the tree. -/
theorem cdtAppendRoot_agree {st : SystemState} (hInv : st.objects.invExt)
    (hL : LinksAgree st.slotLinkAt st.cdt) (hM : ∀ r, st.cdt.mentions r → st.slotInObject r)
    {t : Option SlotRef} {r : SlotRef} (hr : st.slotInObject r) (hrN : ¬ st.cdt.mentions r)
    (ht : t = st.cdt.firstChain.getLast?) :
    LinksAgree (st.cdtAppendRoot t r).slotLinkAt (st.cdtAppendRoot t r).cdt := by
  rw [(cdtAppendRoot_reach st t r).cdt]
  unfold cdtAppendRoot; simp only [modifyCdt_eq]
  obtain ⟨-, -, hV⟩ := linkAppendRoot_spec (st := { st with cdt := st.cdt.appendRoot r }) hInv hr
    (fun x (hx : t = some x) => hM x (.inr (by
      rw [ht] at hx
      rw [CapDerivationTree.rootChains_flatten_eq]
      exact List.mem_append_left _ (List.mem_of_getLast? hx))))
  rw [hV]
  exact hL.appendRoot hrN ht

/-- `n`'s previous sibling is none of its children. -/
theorem prev_not_child {st : SystemState} (hL : LinksAgree st.slotLinkAt st.cdt) {n : SlotRef}
    (hs : st.cdt.parentOf n ≠ some n) :
    ∀ w ∈ st.cdt.childrenOf n, st.slotLinkAt n .prev ≠ some w := fun w hw e =>
  hL.children_not_siblings hs hw (by rw [hL.prev] at e; exact SlotList.predIn_mem e)

/-- Splicing a slot of a live CNode out of an acyclic tree keeps the links
agreeing with it (`cdtSplice_agree` drops the side condition). -/
theorem cdtSplice_agree_of_slotInObject {st : SystemState} (hInv : st.objects.invExt)
    (hL : LinksAgree st.slotLinkAt st.cdt) (hM : ∀ r, st.cdt.mentions r → st.slotInObject r)
    (hWF : st.cdt.edgeWellFounded) {n : SlotRef} (hn : st.slotInObject n) :
    LinksAgree (st.cdtSplice n).slotLinkAt (st.cdtSplice n).cdt := by
  rw [(cdtSplice_reach st n).cdt]
  have hs := hL.parentOf_ne_self_of_wf hWF n
  have hW := hL.walk_firstChild n (Nat.le_succ_of_le st.cdt.edges_length_le)
  have hAll : ∀ r f x, st.slotLinkAt r f = some x → st.slotInObject x :=
    fun _ _ x hx => hM x (hL.target_mentions hx)
  have hX : ({ st with cdt := st.cdt.spliceNode n } : SystemState).slotLinkAt = st.slotLinkAt := rfl
  obtain ⟨-, -, hV⟩ := linkSpliceNode_spec (st := { st with cdt := st.cdt.spliceNode n }) hInv
    (st.cdt.edgeBound + 1) hn (by rw [hX]; exact hAll)
    (by
      rw [hX, hW]
      exact Nat.lt_succ_of_le (Nat.le_trans (st.cdt.childrenOf_length_le n) st.cdt.edges_length_le))
    (by rw [hX, hW]; exact prev_not_child hL hs)
  unfold cdtSplice; simp only [modifyCdt_eq]
  rw [hV, hX, hW]
  exact hL.spliceNode_links n hs

/-- Moving node `old` of an acyclic tree to a slot `new` outside it keeps the
links agreeing with the tree. -/
theorem cdtMove_agree {st : SystemState} (hInv : st.objects.invExt)
    (hL : LinksAgree st.slotLinkAt st.cdt) (hM : ∀ r, st.cdt.mentions r → st.slotInObject r)
    (hWF : st.cdt.edgeWellFounded) {old new : SlotRef} (ho : st.slotInObject old)
    (hnw : st.slotInObject new) (hnew : ¬ st.cdt.mentions new) (hon : old ≠ new) :
    LinksAgree (st.cdtMove old new).slotLinkAt (st.cdtMove old new).cdt := by
  rw [(cdtMove_reach st old new).cdt]
  have hs := hL.parentOf_ne_self_of_wf hWF old
  have hW := hL.walk_firstChild old (st.cdt.edges_length_le)
  have hAll : ∀ r f x, st.slotLinkAt r f = some x → st.slotInObject x :=
    fun _ _ x hx => hM x (hL.target_mentions hx)
  have hX : ({ st with cdt := st.cdt.moveNode old new } : SystemState).slotLinkAt =
      st.slotLinkAt := rfl
  obtain ⟨-, -, hV⟩ := linkMoveNode_spec (st := { st with cdt := st.cdt.moveNode old new }) hInv
    st.cdt.edgeBound ho hnw (by rw [hX]; exact hAll)
    (by
      rw [hX, hW]
      intro w hw
      refine ⟨fun e => hnew (e ▸ ?_), prev_not_child hL hs w hw⟩
      obtain ⟨e', he', -, hc⟩ := (CapDerivationTree.mem_childrenOf st.cdt old w).mp hw
      exact .inl ⟨e', he', .inr hc⟩)
  unfold cdtMove; simp only [modifyCdt_eq]
  rw [hV, hX, hW]
  exact hL.moveNode_links old new hnew hon hs

/-! ### What a paired tree update leaves alone

Every field but the tree and the object store is the pre-state's, and the
objects agree with the pre-state's up to derivation links. -/

theorem cdtAddChild_fields (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    st.cdtAddChild p c op = { st with cdt := st.cdt.addEdge p c op, objects := (st.cdtAddChild p c op).objects } :=
  (cdtAddChild_reach st p c op).fields

@[simp] theorem cdtAddChild_cdt (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).cdt = st.cdt.addEdge p c op := (cdtAddChild_reach st p c op).cdt

@[simp] theorem cdtAddChild_machine (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).machine = st.machine := by rw [cdtAddChild_fields]

@[simp] theorem cdtAddChild_objectIndex (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).objectIndex = st.objectIndex := by rw [cdtAddChild_fields]

@[simp] theorem cdtAddChild_objectIndexSet (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).objectIndexSet = st.objectIndexSet := by rw [cdtAddChild_fields]

@[simp] theorem cdtAddChild_scheduler (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).scheduler = st.scheduler := by rw [cdtAddChild_fields]

@[simp] theorem cdtAddChild_irqSignalLines (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).irqSignalLines = st.irqSignalLines := by
  rw [cdtAddChild_fields]; simp [SystemState.irqSignalLines]

@[simp] theorem cdtAddChild_lifecycle (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).lifecycle = st.lifecycle := by rw [cdtAddChild_fields]

@[simp] theorem cdtAddChild_asidPools (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).asidPools = st.asidPools := by rw [cdtAddChild_fields]

@[simp] theorem cdtAddChild_interfaceRegistry (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).interfaceRegistry = st.interfaceRegistry := by rw [cdtAddChild_fields]

@[simp] theorem cdtAddChild_tlb (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).tlb = st.tlb := by rw [cdtAddChild_fields]

@[simp] theorem cdtAddChild_tlbShootdown (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).tlbShootdown = st.tlbShootdown := by rw [cdtAddChild_fields]

@[simp] theorem cdtAddChild_perCoreTlb (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).perCoreTlb = st.perCoreTlb := by rw [cdtAddChild_fields]

@[simp] theorem cdtAddChild_perCoreICache (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).perCoreICache = st.perCoreICache := by rw [cdtAddChild_fields]

@[simp] theorem cdtAddChild_pendingIcacheMaintenance (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).pendingIcacheMaintenance = st.pendingIcacheMaintenance := by rw [cdtAddChild_fields]

@[simp] theorem cdtAddChild_pendingPhysicalWrites (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).pendingPhysicalWrites = st.pendingPhysicalWrites := by rw [cdtAddChild_fields]; rfl

@[simp] theorem cdtAddChild_declassificationAuditLog (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).declassificationAuditLog = st.declassificationAuditLog := by rw [cdtAddChild_fields]

@[simp] theorem cdtAddChild_declassificationAuditEpoch (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).declassificationAuditEpoch = st.declassificationAuditEpoch := by rw [cdtAddChild_fields]

@[simp] theorem cdtAddChild_declassificationRefusals (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).declassificationRefusals = st.declassificationRefusals := by rw [cdtAddChild_fields]

theorem cdtAddChild_agreeObjects {st : SystemState} (hInv : st.objects.invExt) (p c : SlotRef) (op : DerivationOp) :
    objectsAgreeOffDerivationLinks (st.cdtAddChild p c op) st ∧ (st.cdtAddChild p c op).objects.invExt :=
  ⟨(cdtAddChild_reach st p c op).agree hInv, (cdtAddChild_reach st p c op).invExt hInv⟩

theorem cdtSplice_fields (st : SystemState) (n : SlotRef) :
    st.cdtSplice n = { st with cdt := st.cdt.spliceNode n, objects := (st.cdtSplice n).objects } :=
  (cdtSplice_reach st n).fields

@[simp] theorem cdtSplice_cdt (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).cdt = st.cdt.spliceNode n := (cdtSplice_reach st n).cdt

@[simp] theorem cdtSplice_machine (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).machine = st.machine := by rw [cdtSplice_fields]

@[simp] theorem cdtSplice_objectIndex (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).objectIndex = st.objectIndex := by rw [cdtSplice_fields]

@[simp] theorem cdtSplice_objectIndexSet (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).objectIndexSet = st.objectIndexSet := by rw [cdtSplice_fields]

@[simp] theorem cdtSplice_scheduler (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).scheduler = st.scheduler := by rw [cdtSplice_fields]

@[simp] theorem cdtSplice_irqSignalLines (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).irqSignalLines = st.irqSignalLines := by
  rw [cdtSplice_fields]; simp [SystemState.irqSignalLines]

@[simp] theorem cdtSplice_lifecycle (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).lifecycle = st.lifecycle := by rw [cdtSplice_fields]

@[simp] theorem cdtSplice_asidPools (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).asidPools = st.asidPools := by rw [cdtSplice_fields]

@[simp] theorem cdtSplice_interfaceRegistry (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).interfaceRegistry = st.interfaceRegistry := by rw [cdtSplice_fields]

@[simp] theorem cdtSplice_tlb (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).tlb = st.tlb := by rw [cdtSplice_fields]

@[simp] theorem cdtSplice_tlbShootdown (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).tlbShootdown = st.tlbShootdown := by rw [cdtSplice_fields]

@[simp] theorem cdtSplice_perCoreTlb (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).perCoreTlb = st.perCoreTlb := by rw [cdtSplice_fields]

@[simp] theorem cdtSplice_perCoreICache (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).perCoreICache = st.perCoreICache := by rw [cdtSplice_fields]

@[simp] theorem cdtSplice_pendingIcacheMaintenance (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).pendingIcacheMaintenance = st.pendingIcacheMaintenance := by rw [cdtSplice_fields]

@[simp] theorem cdtSplice_pendingPhysicalWrites (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).pendingPhysicalWrites = st.pendingPhysicalWrites := by rw [cdtSplice_fields]; rfl

@[simp] theorem cdtSplice_declassificationAuditLog (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).declassificationAuditLog = st.declassificationAuditLog := by rw [cdtSplice_fields]

@[simp] theorem cdtSplice_declassificationAuditEpoch (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).declassificationAuditEpoch = st.declassificationAuditEpoch := by rw [cdtSplice_fields]

@[simp] theorem cdtSplice_declassificationRefusals (st : SystemState) (n : SlotRef) :
    (st.cdtSplice n).declassificationRefusals = st.declassificationRefusals := by rw [cdtSplice_fields]

theorem cdtSplice_agreeObjects {st : SystemState} (hInv : st.objects.invExt) (n : SlotRef) :
    objectsAgreeOffDerivationLinks (st.cdtSplice n) st ∧ (st.cdtSplice n).objects.invExt :=
  ⟨(cdtSplice_reach st n).agree hInv, (cdtSplice_reach st n).invExt hInv⟩

theorem cdtMove_fields (st : SystemState) (old new : SlotRef) :
    st.cdtMove old new = { st with cdt := st.cdt.moveNode old new, objects := (st.cdtMove old new).objects } :=
  (cdtMove_reach st old new).fields

@[simp] theorem cdtMove_cdt (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).cdt = st.cdt.moveNode old new := (cdtMove_reach st old new).cdt

@[simp] theorem cdtMove_machine (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).machine = st.machine := by rw [cdtMove_fields]

@[simp] theorem cdtMove_objectIndex (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).objectIndex = st.objectIndex := by rw [cdtMove_fields]

@[simp] theorem cdtMove_objectIndexSet (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).objectIndexSet = st.objectIndexSet := by rw [cdtMove_fields]

@[simp] theorem cdtMove_scheduler (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).scheduler = st.scheduler := by rw [cdtMove_fields]

@[simp] theorem cdtMove_irqSignalLines (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).irqSignalLines = st.irqSignalLines := by
  rw [cdtMove_fields]; simp [SystemState.irqSignalLines]

@[simp] theorem cdtMove_lifecycle (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).lifecycle = st.lifecycle := by rw [cdtMove_fields]

@[simp] theorem cdtMove_asidPools (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).asidPools = st.asidPools := by rw [cdtMove_fields]

@[simp] theorem cdtMove_interfaceRegistry (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).interfaceRegistry = st.interfaceRegistry := by rw [cdtMove_fields]

@[simp] theorem cdtMove_tlb (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).tlb = st.tlb := by rw [cdtMove_fields]

@[simp] theorem cdtMove_tlbShootdown (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).tlbShootdown = st.tlbShootdown := by rw [cdtMove_fields]

@[simp] theorem cdtMove_perCoreTlb (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).perCoreTlb = st.perCoreTlb := by rw [cdtMove_fields]

@[simp] theorem cdtMove_perCoreICache (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).perCoreICache = st.perCoreICache := by rw [cdtMove_fields]

@[simp] theorem cdtMove_pendingIcacheMaintenance (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).pendingIcacheMaintenance = st.pendingIcacheMaintenance := by rw [cdtMove_fields]

@[simp] theorem cdtMove_pendingPhysicalWrites (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).pendingPhysicalWrites = st.pendingPhysicalWrites := by rw [cdtMove_fields]; rfl

@[simp] theorem cdtMove_declassificationAuditLog (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).declassificationAuditLog = st.declassificationAuditLog := by rw [cdtMove_fields]

@[simp] theorem cdtMove_declassificationAuditEpoch (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).declassificationAuditEpoch = st.declassificationAuditEpoch := by rw [cdtMove_fields]

@[simp] theorem cdtMove_declassificationRefusals (st : SystemState) (old new : SlotRef) :
    (st.cdtMove old new).declassificationRefusals = st.declassificationRefusals := by rw [cdtMove_fields]

theorem cdtMove_agreeObjects {st : SystemState} (hInv : st.objects.invExt) (old new : SlotRef) :
    objectsAgreeOffDerivationLinks (st.cdtMove old new) st ∧ (st.cdtMove old new).objects.invExt :=
  ⟨(cdtMove_reach st old new).agree hInv, (cdtMove_reach st old new).invExt hInv⟩

/-! ### Steps that keep every slot's links

A step that rewrites a CNode's capabilities or geometry but not its link words,
or a thread off its space slots' link words, or that writes no slot-holding
object, reads the same link at every slot. -/

/-- The links read the same in two states whose objects hold the same link
words, key by key (`KernelObject.linkWords`). -/
theorem slotLinkAt_eq_of_links {st st' : SystemState}
    (h : ∀ oid : SeLe4n.ObjId, (st'.objects[oid]?).map KernelObject.linkWords =
      (st.objects[oid]?).map KernelObject.linkWords) :
    st'.slotLinkAt = st.slotLinkAt := by
  funext r f
  have hr := h r.cnode
  rw [slotLinkAt_def, slotLinkAt_def]
  cases h1 : st'.objects[r.cnode]? <;> cases h2 : st.objects[r.cnode]? <;> rw [h1, h2] at hr
  all_goals first
    | (simp only [Option.map_some, Option.some.injEq] at hr
       simp only [KernelObject.linkAt_eq_linkWords, hr]; done)
    | (simp at hr)
    | rfl

/-- The links read the same in two states with the same objects. -/
theorem slotLinkAt_eq_of_objects {st st' : SystemState}
    (h : ∀ oid : SeLe4n.ObjId, st'.objects[oid]? = st.objects[oid]?) : st'.slotLinkAt = st.slotLinkAt :=
  slotLinkAt_eq_of_links fun oid => by rw [h oid]

/-- **A step that keeps every CNode, key by key, and every thread's slots keeps
every slot's links**: no other object reads a link
(`KernelObject.optSlots_eq_of_cnode_iff`). -/
theorem slotLinkAt_eq_of_slots {st st' : SystemState}
    (hC : ∀ (oid : SeLe4n.ObjId) (cn : CNode),
      st'.objects[oid]? = some (.cnode cn) ↔ st.objects[oid]? = some (.cnode cn))
    (hT : ∀ oid : SeLe4n.ObjId,
      (st'.objects[oid]?).bind KernelObject.tcbSlots = (st.objects[oid]?).bind KernelObject.tcbSlots) :
    st'.slotLinkAt = st.slotLinkAt := by
  funext r f
  have h := (KernelObject.optSlots_eq_of_cnode_iff (hC r.cnode) (hT r.cnode)).2 r.slot f
  rw [slotLinkAt_def, slotLinkAt_def]
  cases h1 : st'.objects[r.cnode]? <;> cases h2 : st.objects[r.cnode]? <;> rw [h1, h2] at h <;>
    exact h

/-- ...and the same slot contents, forward: a capability a slot of a pre-state
object holds, a slot of the post-state object at that key holds. -/
theorem slotCap_fwd_of_slots {st st' : SystemState} {oid : SeLe4n.ObjId}
    (hC : ∀ cn : CNode, st'.objects[oid]? = some (.cnode cn) ↔ st.objects[oid]? = some (.cnode cn))
    (hT : (st'.objects[oid]?).bind KernelObject.tcbSlots = (st.objects[oid]?).bind KernelObject.tcbSlots)
    {o : KernelObject} (hO : st.objects[oid]? = some o) {s : SeLe4n.Slot} (hs : o.slotCap s ≠ none) :
    ∃ o', st'.objects[oid]? = some o' ∧ o'.slotCap s = o.slotCap s := by
  have h := (KernelObject.optSlots_eq_of_cnode_iff hC hT).1 s
  rw [hO] at h
  cases h1 : st'.objects[oid]? with
  | none => rw [h1] at h; exact absurd h.symm hs
  | some o' => rw [h1] at h; exact ⟨o', rfl, h⟩

/-- ...and backward. -/
theorem slotCap_back_of_slots {st st' : SystemState} {oid : SeLe4n.ObjId}
    (hC : ∀ cn : CNode, st'.objects[oid]? = some (.cnode cn) ↔ st.objects[oid]? = some (.cnode cn))
    (hT : (st'.objects[oid]?).bind KernelObject.tcbSlots = (st.objects[oid]?).bind KernelObject.tcbSlots)
    {o' : KernelObject} (hO : st'.objects[oid]? = some o') {s : SeLe4n.Slot} (hs : o'.slotCap s ≠ none) :
    ∃ o, st.objects[oid]? = some o ∧ o.slotCap s = o'.slotCap s :=
  slotCap_fwd_of_slots (fun cn => (hC cn).symm) hT.symm hO hs

/-- Storing over an object an object with the same link words keeps every
slot's links: a capability write, a slot clear and a slot filter all are such
stores. -/
theorem slotLinkAt_storeObject_of_links {st st' : SystemState} {oid : SeLe4n.ObjId}
    {o o' : KernelObject} (hObjInv : st.objects.invExt) (hPre : st.objects[oid]? = some o)
    (hLinks : o'.linkWords = o.linkWords) (hStore : storeObject oid o' st = .ok ((), st')) :
    st'.slotLinkAt = st.slotLinkAt := by
  refine slotLinkAt_eq_of_links fun x => ?_
  by_cases h : x = oid
  · subst h
    rw [storeObject_objects_eq st st' x _ hObjInv hStore, hPre]
    simp only [Option.map_some, hLinks]
  · rw [storeObject_objects_ne st st' oid x _ h hObjInv hStore]

theorem slotLinkAt_storeObject_cnode {st st' : SystemState} {oid : SeLe4n.ObjId}
    {cn cn' : CNode} (hObjInv : st.objects.invExt) (hPre : st.objects[oid]? = some (.cnode cn))
    (hLinks : cn'.links = cn.links) (hStore : storeObject oid (.cnode cn') st = .ok ((), st')) :
    st'.slotLinkAt = st.slotLinkAt :=
  slotLinkAt_storeObject_of_links (o' := .cnode cn') hObjInv hPre hLinks hStore

/-- Storing over an object an object with the same slots keeps every slot a
slot of a live object, or not. -/
theorem slotInObject_storeObject_of_hasSlot {st st' : SystemState} {oid : SeLe4n.ObjId}
    {o o' : KernelObject} (hObjInv : st.objects.invExt) (hPre : st.objects[oid]? = some o)
    (hS : ∀ s, o'.hasSlot s ↔ o.hasSlot s) (hStore : storeObject oid o' st = .ok ((), st'))
    (r : SlotRef) : st'.slotInObject r ↔ st.slotInObject r := by
  unfold slotInObject
  by_cases h : r.cnode = oid
  · rw [h, storeObject_objects_eq st st' oid _ hObjInv hStore, hPre]
    constructor
    · rintro ⟨_, he, hs⟩; cases he; exact ⟨_, rfl, (hS _).1 hs⟩
    · rintro ⟨_, he, hs⟩; cases he; exact ⟨_, rfl, (hS _).2 hs⟩
  · rw [storeObject_objects_ne st st' oid r.cnode _ h hObjInv hStore]

/-- Storing over a CNode a CNode of the same radix keeps every slot a slot of a
live object, or not. -/
theorem slotInObject_storeObject_cnode {st st' : SystemState} {oid : SeLe4n.ObjId}
    {cn cn' : CNode} (hObjInv : st.objects.invExt) (hPre : st.objects[oid]? = some (.cnode cn))
    (hRw : cn'.radixWidth = cn.radixWidth) (hStore : storeObject oid (.cnode cn') st = .ok ((), st'))
    (r : SlotRef) : st'.slotInObject r ↔ st.slotInObject r := by
  unfold slotInObject
  by_cases h : r.cnode = oid
  · rw [h, storeObject_objects_eq st st' oid _ hObjInv hStore, hPre]
    constructor
    · rintro ⟨_, he, hs⟩; cases he; exact ⟨_, rfl, show r.slot.toNat < 2 ^ cn.radixWidth from hRw ▸ hs⟩
    · rintro ⟨_, he, hs⟩; cases he
      exact ⟨_, rfl, show r.slot.toNat < 2 ^ cn'.radixWidth from hRw ▸ hs⟩
  · rw [storeObject_objects_ne st st' oid r.cnode _ h hObjInv hStore]

/-! ### A slot of no live object holds no link words

Its words read 0 and writing them changes no link, so splicing it out of a tree
that does not name it is the identity on the tree and on the links. -/

theorem slotLinkWords_zero_of_not_slotInObject {st : SystemState} {o : SeLe4n.ObjId}
    {s : SeLe4n.Slot} (h : ¬ st.slotInObject ⟨o, s⟩) (f : LinkField) :
    st.slotLinkNodeWord o s f = 0 ∧ st.slotLinkSlotWord o s f = 0 := by
  rw [slotLinkNodeWord_def, slotLinkSlotWord_def]
  split
  · next ob hob =>
    have hs : ¬ ob.hasSlot s := fun hs => h ⟨ob, hob, hs⟩
    have hz := KernelObject.linkAt_of_not_hasSlot hs f
    have hf : f.offset + 1 < slotLinkWords := by
      cases f <;> simp [LinkField.offset, slotLinkWords]
    rw [KernelObject.linkNodeWord_eq_linkWords, KernelObject.linkSlotWord_eq_linkWords]
    have hb : ob.linkWords.size ≤ CNode.linkBase s f := by
      cases ob with
      | cnode cn =>
        show cn.links.size ≤ _
        unfold CNode.linkBase; rw [cn.links_size]
        have := Nat.mul_le_mul_left slotLinkWords (Nat.le_of_not_lt hs); omega
      | tcb t =>
        show t.spaceLinks.toArray.size ≤ _
        have hs' : 4 ≤ s.toNat := Nat.le_of_not_lt hs
        rw [Vector.size_toArray]; unfold CNode.linkBase slotLinkWords; omega
      | _ => exact Nat.zero_le _
    simp only [Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by omega : ob.linkWords.size ≤ CNode.linkBase s f + 1),
      Array.getElem?_eq_none hb, Option.getD_none, and_self]
  · exact ⟨rfl, rfl⟩

theorem slotLinkAt_setSlotLinkWords_of_not {st : SystemState} (hInv : st.objects.invExt)
    {o : SeLe4n.ObjId} {s : SeLe4n.Slot} (h : ¬ st.slotInObject ⟨o, s⟩) (f : LinkField) (c w : Nat) :
    (st.setSlotLinkWords o s f c w).slotLinkAt = st.slotLinkAt := by
  cases hob : st.objects[o]? with
  | none => rw [setSlotLinkWords_of_not_slots (fun ob h => by rw [hob] at h; cases h)]
  | some ob =>
    have hs : ¬ ob.hasSlot s := fun hs => h ⟨ob, hob, hs⟩
    refine slotLinkAt_eq_of_links fun x => ?_
    rw [setSlotLinkWords_objects hInv hob]
    by_cases hx : x = o
    · subst hx; rw [if_pos rfl, hob]
      simp only [Option.map_some, KernelObject.linkWords_setLinkWords_of_not_hasSlot hs]
    · rw [if_neg hx]

/-- The four link writes at a slot outside every CNode change no link and keep
it outside every CNode. -/
private theorem slotLinkAt_writes_of_not {st : SystemState} (hInv : st.objects.invExt)
    {n : SlotRef} (h : ¬ st.slotInObject n) (f : LinkField) (c w : Nat) :
    (st.setSlotLinkWords n.cnode n.slot f c w).slotLinkAt = st.slotLinkAt ∧
      ¬ (st.setSlotLinkWords n.cnode n.slot f c w).slotInObject n ∧
      (st.setSlotLinkWords n.cnode n.slot f c w).objects.invExt :=
  ⟨slotLinkAt_setSlotLinkWords_of_not hInv h f c w,
    fun h' => h ((slotInObject_setSlotLinkWords hInv _ _ f c w n).mp h'),
    setSlotLinkWords_invExt hInv _ _ f c w⟩

/-- **Splicing any slot out of an acyclic tree keeps the links agreeing with
it**: a slot of a live CNode by the link rewrite; any other holds no links and
no children, so its link writes land nowhere and its spliced links are the
links. -/
theorem cdtSplice_agree {st : SystemState} (hInv : st.objects.invExt)
    (hL : LinksAgree st.slotLinkAt st.cdt) (hM : ∀ r, st.cdt.mentions r → st.slotInObject r)
    (hWF : st.cdt.edgeWellFounded) (n : SlotRef) :
    LinksAgree (st.cdtSplice n).slotLinkAt (st.cdtSplice n).cdt := by
  by_cases hn : st.slotInObject n
  · exact cdtSplice_agree_of_slotInObject hInv hL hM hWF hn
  have hNM : ¬ st.cdt.mentions n := fun h => hn (hM n h)
  have hs := hL.parentOf_ne_self_of_wf hWF n
  have hNone : ∀ f, st.slotLinkAt n f = none := fun f => by
    obtain ⟨z, -⟩ := slotLinkWords_zero_of_not_slotInObject hn f
    rw [slotLinkAt_eq_decode, z]; rfl
  have hView : (st.cdtSplice n).slotLinkAt = st.slotLinkAt.spliceLinks n (st.cdt.childrenOf n) := by
    rw [CapDerivationTree.childrenOf_of_not_mentions hNM]
    let s0 : SystemState := { st with cdt := st.cdt.spliceNode n }
    have hn0 : ¬ s0.slotInObject n := hn
    have hI0 : s0.objects.invExt := hInv
    obtain ⟨zU, -⟩ := slotLinkWords_zero_of_not_slotInObject hn0 .parent
    obtain ⟨zF, -⟩ := slotLinkWords_zero_of_not_slotInObject hn0 .firstChild
    obtain ⟨zP, -⟩ := slotLinkWords_zero_of_not_slotInObject hn0 .prev
    obtain ⟨zN, -⟩ := slotLinkWords_zero_of_not_slotInObject hn0 .next
    unfold cdtSplice; simp only [modifyCdt_eq]
    show (s0.linkSpliceNode n.cnode n.slot _).slotLinkAt = _
    unfold linkSpliceNode linkUnlinkChild
    simp only [zU, zF, zP, zN, if_true]
    obtain ⟨e1, h1, i1⟩ := slotLinkAt_writes_of_not hI0 hn0 .parent 0 0
    obtain ⟨e2, h2, i2⟩ := slotLinkAt_writes_of_not i1 h1 .next 0 0
    obtain ⟨e3, -, -⟩ := slotLinkAt_writes_of_not i2 h2 .prev 0 0
    rw [e3, e2, e1]
    show st.slotLinkAt = st.slotLinkAt.unlinkChild n
    funext r f
    unfold LinkView.unlinkChild
    simp only [hNone]
    by_cases hr : r = n
    · subst hr; cases f <;> simp [LinkView.set, hNone]
    · simp [LinkView.set, hr]
  rw [hView, (cdtSplice_reach st n).cdt]
  exact hL.spliceNode_links n hs

/-- **The children the links name** (seL4's mapping-database children read):
`p`'s first-child link and the next links after it, at most the tree's edge
count of them.  Equal to the tree's `childrenOf` under the links' agreement
(`linkChildrenOf_eq`). -/
def linkChildrenOf (st : SystemState) (p : SlotRef) : List SlotRef :=
  st.slotLinkAt.walk st.cdt.edgeBound (st.slotLinkAt p .firstChild)

theorem linkChildrenOf_eq {st : SystemState} (h : LinksAgree st.slotLinkAt st.cdt)
    (p : SlotRef) : st.linkChildrenOf p = st.cdt.childrenOf p :=
  h.walk_firstChild p st.cdt.edges_length_le

/-- **Whether the links name a child of `(o, s)`**: its first-child link's CNode
word is nonzero.  One word read, no decode. -/
@[inline] def linkHasChild (st : SystemState) (r : SlotRef) : Bool :=
  st.slotLinkNodeWord r.cnode r.slot .firstChild != 0

theorem linkHasChild_eq {st : SystemState} (h : LinksAgree st.slotLinkAt st.cdt)
    (r : SlotRef) : st.linkHasChild r = !(st.cdt.childrenOf r).isEmpty := by
  have hF := h.firstChild r
  rw [slotLinkAt_eq_decode] at hF
  unfold linkHasChild
  cases hc : st.cdt.childrenOf r with
  | nil =>
    rw [hc] at hF
    by_cases hz : st.slotLinkNodeWord r.cnode r.slot .firstChild = 0
    · simp [hz]
    · simp [decodeLink, hz] at hF
  | cons a l =>
    rw [hc] at hF
    by_cases hz : st.slotLinkNodeWord r.cnode r.slot .firstChild = 0
    · simp [decodeLink, hz] at hF
    · simp [hz]

/-- **Descendants read along the links**: `CapDerivationTree.descendantsOf`'s
breadth-first walk with each node's children read off its links
(`linkChildrenOf`).  Equal to the tree's under the links' agreement
(`linkDescendantsOf_eq`). -/
def linkDescendantsOf (st : SystemState) (root : SlotRef) : List SlotRef :=
  go st.cdt.edgeBound [root] {} []
where
  go : Nat → List SlotRef → Std.HashSet SlotRef → List SlotRef → List SlotRef
    | 0, _, _, acc => acc
    | _ + 1, [], _, acc => acc
    | fuel + 1, node :: rest, visited, acc =>
        let children := st.linkChildrenOf node
        let newChildren := children.filter (fun c => !visited.contains c)
        let visited' := newChildren.foldl (fun s c => s.insert c) visited
        go fuel (rest ++ newChildren) visited' (acc ++ newChildren)

theorem linkDescendantsOf_go_eq {st : SystemState} (h : LinksAgree st.slotLinkAt st.cdt) :
    ∀ (fuel : Nat) (q : List SlotRef) (v : Std.HashSet SlotRef) (acc : List SlotRef),
      linkDescendantsOf.go st fuel q v acc = CapDerivationTree.descendantsOf.go st.cdt fuel q v acc
  | 0, _, _, _ => by simp [linkDescendantsOf.go, CapDerivationTree.descendantsOf.go]
  | _ + 1, [], _, _ => by simp [linkDescendantsOf.go, CapDerivationTree.descendantsOf.go]
  | fuel + 1, n :: rest, v, acc => by
    simp only [linkDescendantsOf.go, CapDerivationTree.descendantsOf.go, linkChildrenOf_eq h]
    exact linkDescendantsOf_go_eq h ..

theorem linkDescendantsOf_eq {st : SystemState} (h : LinksAgree st.slotLinkAt st.cdt)
    (root : SlotRef) : st.linkDescendantsOf root = st.cdt.descendantsOf root :=
  linkDescendantsOf_go_eq h ..


end SystemState

end SeLe4n.Model
