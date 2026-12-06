/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Model.Object.Structures

/-!
# Objects that enter the store own their cells

WS-ZA.  An object built from constant fields (a boot image's initial objects,
the default object a retype creates) is a closed term: the compiled kernel
holds it as one shared static value, so the first in-place write to it (a
signal's pending badge, a send's queue end) finds it shared and copies it.
`KernelObject.unshare` is the identity in the specification; as compiled
(`unshare_eq_impl`) it rebuilds the object's record, and the register file,
slot table or mapping and epoch tables an in-place write reaches, into cells nobody else
holds, so that copy happens once where the object enters the store and never
on a syscall.
-/

namespace SeLe4n.Model

open SeLe4n.Kernel.RobinHood

/-- The identity, kept out of the compiler's sight so that a record rebuilt
through it is a fresh cell when the record was shared (the compiler turns a
record rebuilt from its own projections back into the record itself). -/
@[noinline] def opaqueId {α : Type _} (a : α) : α := a

/-- `opaqueId` on a machine word, which passes the word unboxed: a register
record rebuilt through `opaqueId` would box the word, one allocation, to pass
it. -/
@[noinline] def opaqueWord (w : UInt64) : UInt64 := w

/-- The identity: a table whose slot array is copied when shared. -/
noncomputable def _root_.SeLe4n.Kernel.RobinHood.RHTable.unshare {α β : Type} (t : RHTable α β) : RHTable α β := t

/-- `RHTable.unshare` as compiled: the slot array rebuilt through `opaqueId`,
which copies it when shared and writes it in place when not. -/
def _root_.SeLe4n.Kernel.RobinHood.RHTable.unshareImpl {α β : Type} (t : RHTable α β) : RHTable α β :=
  { t with
    slots := t.slots.map opaqueId
    hSlotsLen := by rw [Array.size_map]; exact t.hSlotsLen }

theorem _root_.SeLe4n.Kernel.RobinHood.RHTable.unshareImpl_eq {α β : Type} (t : RHTable α β) :
    t.unshareImpl = t := by
  cases t
  have h : (opaqueId : Option (RHEntry α β) → Option (RHEntry α β)) = id := rfl
  simp [RHTable.unshareImpl, h]

@[csimp] theorem _root_.SeLe4n.Kernel.RobinHood.RHTable.unshare_eq_impl :
    @RHTable.unshare = @RHTable.unshareImpl := by
  funext α β t
  exact (RHTable.unshareImpl_eq t).symm

/-- The identity: an object whose cells are rebuilt when shared. -/
noncomputable def KernelObject.unshare (o : KernelObject) : KernelObject := o

@[simp] theorem KernelObject.unshare_eq (o : KernelObject) : o.unshare = o := rfl

/-- A capability's target of one field, rebuilt when shared, so a record written
over in place (`Capability.overwriteObject`, `CapTarget.copyOver`) owns the
target cell it rewrites (WS-ZA ZA5.4 part 26; every one-field target since
ZA6.35).  Every other target is passed through. -/
@[inline] def unshareTarget (t : CapTarget) : CapTarget :=
  match t with
  | .object id => .object (opaqueId id)
  | .replyCap rid => .replyCap (opaqueId rid)
  | .schedControl core => .schedControl (opaqueId core)
  | .irqHandler line => .irqHandler (opaqueId line)
  | .auditTrail code => .auditTrail (opaqueId code)
  | .irqControl code => .irqControl (opaqueId code)
  | .asidControl code => .asidControl (opaqueId code)
  | .asidPool pool => .asidPool (opaqueId pool)
  | .serviceRegistry code => .serviceRegistry (opaqueId code)
  | t => t

theorem unshareTarget_eq (t : CapTarget) : unshareTarget t = t := by
  cases t <;> rfl

/-- A CNode's or a thread's spare record, rebuilt when shared so each slot owns
its own, and its object target (WS-ZA ZA5.3 part 6, ZA5.4 part 26). -/
@[inline] def unshareSpareCell (o : Option Capability) : Option Capability :=
  match o with
  | some r => some { r with rights := opaqueId r.rights, target := unshareTarget r.target }
  | none => none

/-- A CNode's slot cell, rebuilt when shared so the CNode owns its `some`, its
capability record and the record's target: since WS-ZA ZA5.4 part 13 a carve
writes the invoked untyped capability's free index into that record in place
(`CNode.setFreeIndexCells`), and a boot capability's record is otherwise the
boot image's constant, so the first carve would copy both; since ZA6.35 the
record a delete keeps as the slot's spare owns its target, so the next write
there reuses it (`CapTarget.copyOver`). -/
@[inline] def unshareSlotCell (o : Option Capability) : Option Capability :=
  match o with
  | some r => some { r with rights := opaqueId r.rights, target := unshareTarget r.target }
  | none => none

theorem unshareSlotCell_eq (o : Option Capability) : unshareSlotCell o = o := by
  cases o with
  | none => rfl
  | some r => simp only [unshareSlotCell, opaqueId, unshareTarget_eq]

/-- A thread's space slot, rebuilt when shared so the thread owns its `some`,
its capability record and the record's object target (setting the thread's
space keeps the record and writes all three in place, `TCB.spaceCellFilled`). -/
@[inline] def unshareSpaceCell (o : Option Capability) : Option Capability :=
  match o with
  | some r => some { r with rights := opaqueId r.rights, target := unshareTarget r.target }
  | none => none

theorem unshareSpaceCell_eq (o : Option Capability) : unshareSpaceCell o = o := by
  cases o with
  | none => rfl
  | some r => simp only [unshareSpaceCell, opaqueId, unshareTarget_eq]

/-- A VSpace root's spare mapping cell, rebuilt when shared so the root owns
its `some`, its entry and the entry's value pair (WS-ZA ZA5.4). -/
@[inline] def unshareMappingCell
    (o : Option (RHEntry SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions))) :
    Option (RHEntry SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions)) :=
  match o with
  | some e => some { e with value := (opaqueId e.value.1, e.value.2) }
  | none => none

/-- A VSpace root's spare epoch cell, rebuilt when shared (WS-ZA ZA5.4). -/
@[inline] def unshareEpochCell (o : Option (RHEntry SeLe4n.VAddr Nat)) :
    Option (RHEntry SeLe4n.VAddr Nat) :=
  match o with
  | some e => some { e with dist := opaqueId e.dist }
  | none => none

/-- WS-ZA ZA6.35: one spare mapping cell, its own: built out of line, its address
the cell's index, so no two cells are one constant. -/
@[noinline] def mappingSpareCell (i : Nat) :
    Option (RHEntry SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions)) :=
  some ⟨SeLe4n.VAddr.ofNat i, (SeLe4n.PAddr.ofNat i, {}), 0⟩

/-- WS-ZA ZA6.35: one spare epoch cell, its own (as `mappingSpareCell`). -/
@[noinline] def epochSpareCell (i : Nat) : Option (RHEntry SeLe4n.VAddr Nat) :=
  some ⟨SeLe4n.VAddr.ofNat i, i, 0⟩

/-- WS-ZA ZA6.35: a root's spare mapping cells topped up to `k` more, so a root
entering the store holds one cell for every slot of its mapping table that no
mapping holds. -/
def mappingSpareCells :
    Nat → Array (Option (RHEntry SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions))) →
      Array (Option (RHEntry SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions)))
  | 0, a => a
  | k + 1, a => mappingSpareCells k (a.push (mappingSpareCell a.size))

/-- WS-ZA ZA6.35: a root's spare epoch cells topped up to `k` more. -/
def epochSpareCells :
    Nat → Array (Option (RHEntry SeLe4n.VAddr Nat)) → Array (Option (RHEntry SeLe4n.VAddr Nat))
  | 0, a => a
  | k + 1, a => epochSpareCells k (a.push (epochSpareCell a.size))

/-- A page table's slot cell, rebuilt when shared so the table owns its list
cell and its slot record (WS-ZA ZA5.4). -/
@[inline] def unshareTableSlot (s : PageTableSlot) : PageTableSlot :=
  { s with level := opaqueId s.level }

/-- `KernelObject.unshare` as compiled.  Each record is rebuilt with one field
passed through `opaqueId`, so a shared record is copied and an exclusive one
written in place; a thread's register file, its saved FP/SIMD context (so the
first release of its registers captures into a context the thread owns,
`ffi_fp_capture_into`) and spare space cells, a CNode's slot array and its slot
records, a VSpace root's mapping and epoch tables and their spare cells, and a
page table's slot
cell, are rebuilt the same way. -/
def KernelObject.unshareImpl : KernelObject → KernelObject
  | .tcb t => .tcb { t with
      tid := opaqueId t.tid
      spaceCells := t.spaceCells.map unshareSpaceCell
      spaceLinks := t.spaceLinks.map opaqueId
      registerContext := { t.registerContext with x0 := opaqueWord t.registerContext.x0 }
      fpContext := { t.fpContext with v0Lo := opaqueWord t.fpContext.v0Lo }
      spaceSpare := Quot.lift (fun a => Squash.mk (a.map unshareSpareCell))
        (fun _ _ _ => Subsingleton.elim _ _) t.spaceSpare }
  | .endpoint e => .endpoint { e with sendHeadCode := opaqueId e.sendHeadCode }
  | .notification n => .notification { n with state := opaqueId n.state }
  | .cnode c => .cnode { c with
      cells := c.cells.map unshareSlotCell
      cells_size := by rw [Array.size_map]; exact c.cells_size
      slots_agree := by
        have h : unshareSlotCell = id := funext unshareSlotCell_eq
        rw [h, Array.map_id]; exact c.slots_agree
      links := c.links.map opaqueId
      links_size := by rw [Array.size_map]; exact c.links_size
      occ := c.occ.map opaqueId
      occ_size := by rw [Array.size_map]; exact c.occ_size
      occ_agree := by
        have h : unshareSlotCell = id := funext unshareSlotCell_eq
        have h' : (opaqueId : Nat → Nat) = id := rfl
        rw [h, h', Array.map_id, Array.map_id]; exact c.occ_agree
      spare := Quot.lift (fun a => Squash.mk (a.map unshareSpareCell))
        (fun _ _ _ => Subsingleton.elim _ _) c.spare }
  | .vspaceRoot v => .vspaceRoot { v with
      asid := opaqueId v.asid
      mappings := v.mappings.unshare
      mappingEpochs := v.mappingEpochs.unshare
      mappingSpare := Quot.lift
        (fun a => Squash.mk (mappingSpareCells (v.mappings.capacity - v.mappings.size)
          (a.map unshareMappingCell)))
        (fun _ _ _ => Subsingleton.elim _ _) v.mappingSpare
      epochSpare := Quot.lift
        (fun a => Squash.mk (epochSpareCells (v.mappingEpochs.capacity - v.mappingEpochs.size)
          (a.map unshareEpochCell)))
        (fun _ _ _ => Subsingleton.elim _ _) v.epochSpare
      topEntries := v.topEntries.unshare }
  | .untyped u => .untyped { u with regionBase := opaqueId u.regionBase }
  | .schedContext sc => .schedContext { sc with scId := opaqueId sc.scId }
  | .reply r => .reply { r with replyId := opaqueId r.replyId }
  | .frame f => .frame { f with base := opaqueId f.base }
  | .pageTable p => .pageTable { p with
      base := opaqueId p.base
      slotCell := Quot.lift (fun a => Squash.mk (a.map unshareTableSlot))
        (fun _ _ _ => Subsingleton.elim _ _) p.slotCell
      entries := p.entries.unshare }
  -- WS-SX SX53.2 part 8: a pool's record and its binding array.
  | .asidPool p => .asidPool { slot := opaqueId p.slot, entries := p.entries.map opaqueId }

@[csimp] theorem KernelObject.unshare_eq_impl :
    @KernelObject.unshare = @KernelObject.unshareImpl := by
  funext o
  have hId : (opaqueId : Option Capability → Option Capability) = id := rfl
  have hIdN : (opaqueId : Nat → Nat) = id := rfl
  cases o
  case cnode c =>
    have hC : unshareSlotCell = id := funext unshareSlotCell_eq
    simp only [KernelObject.unshare, KernelObject.unshareImpl, hC, hIdN, Array.map_id, 
      KernelObject.cnode.injEq]
    exact CNode.ext_of_fields rfl rfl rfl rfl rfl rfl
  case vspaceRoot v =>
    simp only [KernelObject.unshare, KernelObject.unshareImpl, opaqueId, RHTable.unshare,
      TableEntries.unshare, KernelObject.vspaceRoot.injEq]
    cases v
    simp only [VSpaceRoot.mk.injEq, true_and, and_true]
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  case pageTable p =>
    simp only [KernelObject.unshare, KernelObject.unshareImpl, opaqueId, TableEntries.unshare,
      PageTableObject.with_slotCell]
  case tcb t =>
    have hS : unshareSpaceCell = id := funext unshareSpaceCell_eq
    simp only [KernelObject.unshare, KernelObject.unshareImpl, hS, hIdN, Vector.map_id, opaqueId,
      KernelObject.tcb.injEq]
    exact (TCB.with_spaceSpare t _).symm
  case asidPool p =>
    simp only [KernelObject.unshare, KernelObject.unshareImpl, hIdN, Vector.map_id, opaqueId]
  all_goals
    simp only [KernelObject.unshare, KernelObject.unshareImpl, opaqueId]

/-- **An object built from constant fields, given its own cells where it is
built**: the identity (`unshare`).  A carve's default endpoint or notification
is a closed term, which the compiler hoists to one shared static value, and a
call of `unshare` on a closed term is itself a closed term it would hoist.
`never_extract` keeps this call where it is written, so the rebuild it compiles
to (`unshareImpl`) runs on every carve and the first in-place write to the
object finds it unshared. -/
@[noinline, never_extract] def KernelObject.unshareFresh (o : KernelObject) : KernelObject :=
  o.unshare

@[simp] theorem KernelObject.unshareFresh_eq (o : KernelObject) : o.unshareFresh = o := rfl

end SeLe4n.Model
