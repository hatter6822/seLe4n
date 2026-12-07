-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Model.State
import SeLe4n.Kernel.RobinHood.Invariant.InPlaceCommute

/-!
# The write of one table entry

The entry naming a slot of an address space, written in place: a root's
top-level entry for a level-1 slot, else the entry of the table the root holds
one level up (`writeSlotEntry`).  The table install and the table unmap write
the parent's entry through it, as seL4's `performPageTableInvocationMap` stores
the PDE and `unmapPageTable` the invalid one; the frame map and the frame unmap
write the leaf table's entry through it, at the page's index below the level-3
slot, as seL4's `storePTE` stores the page's PTE and `InvalidPTE`.  It sits
beneath the address-space transitions so that each of them can name it.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-! ### WS-SX SX53.3 part 3.3: the entry naming a slot

A table install writes the entry that names the new table, and a table removal
clears it, as seL4's `performPageTableInvocationMap` stores the PDE/PTE in the
parent table and `unmapPageTable` stores the invalid one: the entry sits in the
root's top level for a level-1 slot (`VSpaceRoot.topEntries`) and in the table
one level up for a deeper slot (`PageTableObject.entries`), at the slot index's
nine low bits (`TableEntries.writeEntry`).  A table entry's words are the
child's table descriptor and the child's object (`tableEntryObjectWord`). -/

/-- The second word of a table entry: the object of the table it names. -/
@[inline] def tableEntryObjectWord (table : SeLe4n.ObjId) : UInt64 := table.toNat.toUInt64

/-- The root with entry `j` of its top level written. -/
@[inline] def _root_.SeLe4n.Model.VSpaceRoot.withTopEntry (root : VSpaceRoot) (j : Nat)
    (d e : UInt64) : VSpaceRoot :=
  { root with topEntries := root.topEntries.writeEntry j d e }

/-- The table with its entry `j` written. -/
@[inline] def _root_.SeLe4n.Model.PageTableObject.withEntry (table : PageTableObject) (j : Nat)
    (d e : UInt64) : PageTableObject :=
  { table with entries := table.entries.writeEntry j d e }

/-- Whether the root at `rootId` holds the slot one level above `(level, index)`. -/
@[inline] def parentSlotPresent (st : SystemState) (rootId : SeLe4n.ObjId) (level index : Nat) :
    Bool :=
  match st.getVSpaceRoot? rootId with
  | some root => VSpaceRoot.slotPresentIn (level - 1) (index >>> 9) root.tables
  | none => false

/-- The table the root at `rootId` holds one level above `(level, index)`. -/
@[inline] def parentSlotTable (st : SystemState) (rootId : SeLe4n.ObjId) (level index : Nat) :
    SeLe4n.ObjId :=
  match st.getVSpaceRoot? rootId with
  | some root => VSpaceRoot.slotTableIn (level - 1) (index >>> 9) root.tables
  | none => ⟨0⟩

/-- **The entry naming the slot `(level, index)` of the root at `rootId`,
written with the words `d` and `e`**: the root's top-level entry for a level-1
slot, else the entry of the table the root holds one level up.  Nothing is
written where there is no such root or parent table. -/
noncomputable def writeSlotEntry (rootId : SeLe4n.ObjId) (level index : Nat) (d e : UInt64) :
    Kernel Unit :=
  fun st =>
    if level ≤ 1 then
      match st.getVSpaceRoot? rootId with
      | some root => storeObject rootId (.vspaceRoot (root.withTopEntry index d e)) st
      | none => .ok ((), st)
    else if parentSlotPresent st rootId level index then
      match st.getPageTable? (parentSlotTable st rootId level index) with
      | some t => storeObject (parentSlotTable st rootId level index)
          (.pageTable (t.withEntry index d e)) st
      | none => .ok ((), st)
    else .ok ((), st)

/-- The top-level entry write keeps the root's table links. -/
theorem tables_withTopEntry (r : VSpaceRoot) (j : Nat) (d e : UInt64) :
    (r.withTopEntry j d e).tables = r.tables := by cases r; rfl

/-- The top-level entry write keeps the root's translations. -/
theorem mappings_withTopEntry (r : VSpaceRoot) (j : Nat) (d e : UInt64) :
    (r.withTopEntry j d e).mappings = r.mappings := by cases r; rfl

/-- The top-level entry write keeps the root's epochs. -/
theorem mappingEpochs_withTopEntry (r : VSpaceRoot) (j : Nat) (d e : UInt64) :
    (r.withTopEntry j d e).mappingEpochs = r.mappingEpochs := by cases r; rfl

/-- `writeSlotEntry`'s state, each write in its object's slot
(`storeVSpaceRootWith`, `storePageTableWith`), so on an exclusively owned state
neither the object nor its entry array is copied. -/
@[inline] def writeSlotEntryState (rootId : SeLe4n.ObjId) (level index : Nat) (d e : UInt64)
    (st : SystemState) : SystemState :=
  if level ≤ 1 then st.storeVSpaceRootWith rootId (·.withTopEntry index d e)
  else if parentSlotPresent st rootId level index then
    st.storePageTableWith (parentSlotTable st rootId level index) (·.withEntry index d e)
  else st

/-- The entry write never refuses: compiled, it is `writeSlotEntryState`. -/
@[inline] def writeSlotEntryImpl (rootId : SeLe4n.ObjId) (level index : Nat) (d e : UInt64) :
    Kernel Unit :=
  fun st => .ok ((), writeSlotEntryState rootId level index d e st)

theorem writeSlotEntry_eq_state (rootId : SeLe4n.ObjId) (level index : Nat) (d e : UInt64)
    (st : SystemState) :
    writeSlotEntry rootId level index d e st = .ok ((), writeSlotEntryState rootId level index d e st) := by
  unfold writeSlotEntry writeSlotEntryState
  split
  · cases hR : st.getVSpaceRoot? rootId with
    | none =>
      have : ∀ o, st.objects[rootId]? = some o → ∀ r, o ≠ .vspaceRoot r := by
        intro o ho r hr; subst hr
        rw [(SystemState.getVSpaceRoot?_eq_some_iff st rootId r).2 ho] at hR; cases hR
      unfold SystemState.storeVSpaceRootWith
      cases ho : st.objects[rootId]? with
      | none => rfl
      | some o =>
        cases o with
        | vspaceRoot r => exact absurd rfl (this _ ho r)
        | _ => rfl
    | some root =>
      exact SystemState.storeObject_vspaceRoot_eq_storeVSpaceRootWith
        ((SystemState.getVSpaceRoot?_eq_some_iff st rootId root).1 hR) (·.withTopEntry index d e)
  · split
    · cases hT : st.getPageTable? (parentSlotTable st rootId level index) with
      | none =>
        unfold SystemState.storePageTableWith
        cases ho : st.objects[parentSlotTable st rootId level index]? with
        | none => rfl
        | some o =>
          cases o with
          | pageTable t =>
            rw [(SystemState.getPageTable?_eq_some_iff st _ t).2 ho] at hT; cases hT
          | _ => rfl
      | some t =>
        exact SystemState.storeObject_pageTable_eq_storePageTableWith
          ((SystemState.getPageTable?_eq_some_iff st _ t).1 hT) (·.withEntry index d e)
    · rfl

@[csimp] theorem writeSlotEntry_eq_impl : @writeSlotEntry = @writeSlotEntryImpl := by
  funext rootId level index d e st
  exact writeSlotEntry_eq_state rootId level index d e st

/-- The table the loop reads is the table of a slot the list holds. -/
theorem slotTableIn_mem {l i : Nat} :
    ∀ {ts : List PageTableSlot}, VSpaceRoot.slotPresentIn l i ts = true →
      ∃ s ∈ ts, s.table = VSpaceRoot.slotTableIn l i ts
  | [], h => by cases h
  | s :: rest, h => by
    simp only [VSpaceRoot.slotPresentIn, VSpaceRoot.slotTableIn, Bool.or_eq_true] at h ⊢
    by_cases hs : (s.level == l && s.index == i) = true
    · exact ⟨s, List.mem_cons_self .., by rw [if_pos hs]⟩
    · rw [if_neg hs]
      obtain ⟨s', hm, he⟩ := slotTableIn_mem (h.resolve_left hs)
      exact ⟨s', List.mem_cons_of_mem _ hm, he⟩

/-- **The parent the entry write reads is a table the root holds.** -/
theorem parentSlotTable_mem {st : SystemState} {rootId : SeLe4n.ObjId} {level index : Nat}
    (h : parentSlotPresent st rootId level index = true) :
    ∃ root s, st.objects[rootId]? = some (.vspaceRoot root) ∧ s ∈ root.tables ∧
      s.table = parentSlotTable st rootId level index := by
  unfold parentSlotPresent at h
  unfold parentSlotTable
  cases hR : st.getVSpaceRoot? rootId with
  | none => rw [hR] at h; cases h
  | some root =>
    rw [hR] at h
    obtain ⟨s, hm, he⟩ := slotTableIn_mem h
    exact ⟨root, s, (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).1 hR, hm, he⟩

/-- The table the loop reads is the table of a slot the list holds at the
level it asks for. -/
theorem slotTableIn_mem_level {l i : Nat} :
    ∀ {ts : List PageTableSlot}, VSpaceRoot.slotPresentIn l i ts = true →
      ∃ s ∈ ts, s.level = l ∧ s.table = VSpaceRoot.slotTableIn l i ts
  | [], h => by cases h
  | s :: rest, h => by
    simp only [VSpaceRoot.slotPresentIn, VSpaceRoot.slotTableIn, Bool.or_eq_true] at h ⊢
    by_cases hs : (s.level == l && s.index == i) = true
    · have hl : s.level = l := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hs; exact hs.1
      exact ⟨s, List.mem_cons_self .., hl, by rw [if_pos hs]⟩
    · rw [if_neg hs]
      obtain ⟨s', hm, hl, he⟩ := slotTableIn_mem_level (h.resolve_left hs)
      exact ⟨s', List.mem_cons_of_mem _ hm, hl, he⟩

/-- **The parent the entry write reads is a table the root holds one level
up.** -/
theorem parentSlotTable_mem_level {st : SystemState} {rootId : SeLe4n.ObjId} {level index : Nat}
    (h : parentSlotPresent st rootId level index = true) :
    ∃ root s, st.objects[rootId]? = some (.vspaceRoot root) ∧ s ∈ root.tables ∧
      s.level = level - 1 ∧ s.table = parentSlotTable st rootId level index := by
  unfold parentSlotPresent at h
  unfold parentSlotTable
  cases hR : st.getVSpaceRoot? rootId with
  | none => rw [hR] at h; cases h
  | some root =>
    rw [hR] at h
    obtain ⟨s, hm, hl, he⟩ := slotTableIn_mem_level h
    exact ⟨root, s, (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).1 hR, hm, hl, he⟩

/-- With no root at `rootId` the entry write leaves the state as it is. -/
theorem writeSlotEntryState_of_root_none {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st : SystemState} (hR : st.getVSpaceRoot? rootId = none) :
    writeSlotEntryState rootId level index d e st = st := by
  unfold writeSlotEntryState
  split
  · unfold SystemState.storeVSpaceRootWith
    cases ho : st.objects[rootId]? with
    | none => rfl
    | some o =>
      cases o with
      | vspaceRoot r =>
        rw [(SystemState.getVSpaceRoot?_eq_some_iff st rootId r).2 ho] at hR; cases hR
      | _ => rfl
  · have hP : parentSlotPresent st rootId level index = false := by
      unfold parentSlotPresent; rw [hR]
    rw [hP]; rfl

/-- What the entry write leaves: one store of a root's top level or a parent
table's entries, or nothing. -/
theorem writeSlotEntry_cases {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {st st' : SystemState} (h : writeSlotEntry rootId level index d e st = .ok ((), st')) :
    st' = st ∨
    (∃ root, level ≤ 1 ∧ st.objects[rootId]? = some (.vspaceRoot root) ∧
      storeObject rootId (.vspaceRoot (root.withTopEntry index d e)) st = .ok ((), st')) ∨
    (∃ t, 1 < level ∧ parentSlotPresent st rootId level index = true ∧
      st.objects[parentSlotTable st rootId level index]? = some (.pageTable t) ∧
      storeObject (parentSlotTable st rootId level index) (.pageTable (t.withEntry index d e)) st =
        .ok ((), st')) := by
  unfold writeSlotEntry at h
  split at h
  · rename_i hL
    cases hR : st.getVSpaceRoot? rootId with
    | none => rw [hR] at h; cases h; exact .inl rfl
    | some root =>
      rw [hR] at h
      exact .inr (.inl ⟨root, hL, (SystemState.getVSpaceRoot?_eq_some_iff st _ _).1 hR, h⟩)
  · rename_i hL
    split at h
    · rename_i hP
      cases hT : st.getPageTable? (parentSlotTable st rootId level index) with
      | none => rw [hT] at h; cases h; exact .inl rfl
      | some t =>
        rw [hT] at h
        exact .inr (.inr ⟨t, by omega, hP, (SystemState.getPageTable?_eq_some_iff st _ _).1 hT, h⟩)
    · cases h; exact .inl rfl

/-- **A relation every same-kind store of a root or a page table satisfies
holds across the entry write**: the write is one such store, or nothing. -/
theorem writeSlotEntry_stage {R : SystemState → SystemState → Prop}
    {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64} {st st' : SystemState}
    (hRefl : R st st)
    (hRoot : ∀ (id : SeLe4n.ObjId) (r r' : VSpaceRoot),
      st.objects[id]? = some (.vspaceRoot r) → storeObject id (.vspaceRoot r') st = .ok ((), st') →
      R st st')
    (hTable : ∀ (id : SeLe4n.ObjId) (t t' : PageTableObject),
      st.objects[id]? = some (.pageTable t) → storeObject id (.pageTable t') st = .ok ((), st') →
      R st st')
    (h : writeSlotEntry rootId level index d e st = .ok ((), st')) : R st st' := by
  rcases writeSlotEntry_cases h with hE | ⟨r, -, hr, hs⟩ | ⟨t, -, -, ht, hs⟩
  · rw [hE]; exact hRefl
  · exact hRoot _ _ _ hr hs
  · exact hTable _ _ _ ht hs

/-- **The entry write changes the object table alone**: every store it makes is
over an object of the same kind. -/
theorem writeSlotEntry_ok_with {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {st st' : SystemState} (h : writeSlotEntry rootId level index d e st = .ok ((), st')) :
    st' = { st with objects := st'.objects } := by
  rcases writeSlotEntry_cases h with rfl | ⟨root, -, hR, hS⟩ | ⟨t, -, -, hT, hS⟩
  · rfl
  · unfold storeObject at hS; cases hS
    simp [hR, storeKeepsKind, KernelObject.objectType]
  · unfold storeObject at hS; cases hS
    simp [hT, storeKeepsKind, KernelObject.objectType]

/-- The entry write leaves the machine as it was. -/
theorem writeSlotEntry_machine {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {st st' : SystemState} (h : writeSlotEntry rootId level index d e st = .ok ((), st')) :
    st'.machine = st.machine := by
  have hWith := writeSlotEntry_ok_with h
  show st'.machine = st.machine
  rw [hWith]

/-- The entry write leaves the scheduler as it was. -/
theorem writeSlotEntry_scheduler {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {st st' : SystemState} (h : writeSlotEntry rootId level index d e st = .ok ((), st')) :
    st'.scheduler = st.scheduler := by
  have hWith := writeSlotEntry_ok_with h
  rw [hWith]

theorem writeSlotEntry_preserves_objects_invExt {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : writeSlotEntry rootId level index d e st = .ok ((), st')) : st'.objects.invExt := by
  rcases writeSlotEntry_cases h with rfl | ⟨_, -, -, hS⟩ | ⟨_, -, -, -, hS⟩
  · exact hInv
  · exact storeObject_preserves_objects_invExt _ _ _ _ hInv hS
  · exact storeObject_preserves_objects_invExt _ _ _ _ hInv hS

/-- **The entry write rewrites a root's top-level entries or a table's entries
and nothing else of any object**: every root it leaves is a root before with its
top level alone changed, and every table a table before with its entries alone
changed. -/
theorem writeSlotEntry_objects_shape {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : writeSlotEntry rootId level index d e st = .ok ((), st')) (oid : SeLe4n.ObjId) :
    st'.objects[oid]? = st.objects[oid]? ∨
    (∃ r, st.objects[oid]? = some (.vspaceRoot r) ∧
      st'.objects[oid]? = some (.vspaceRoot (r.withTopEntry index d e))) ∨
    (∃ t, st.objects[oid]? = some (.pageTable t) ∧
      st'.objects[oid]? = some (.pageTable (t.withEntry index d e))) := by
  rcases writeSlotEntry_cases h with rfl | ⟨r, -, hR, hS⟩ | ⟨t, -, -, hT, hS⟩
  · exact .inl rfl
  · by_cases hE : oid = rootId
    · subst hE; exact .inr (.inl ⟨r, hR, storeObject_objects_eq _ _ _ _ hInv hS⟩)
    · exact .inl (storeObject_objects_ne _ _ _ _ _ hE hInv hS)
  · by_cases hE : oid = parentSlotTable st rootId level index
    · subst hE; exact .inr (.inr ⟨t, hT, storeObject_objects_eq _ _ _ _ hInv hS⟩)
    · exact .inl (storeObject_objects_ne _ _ _ _ _ hE hInv hS)

/-- **The entry write is a kind-preserving write**: a root over a root with
its slots, translations and epochs kept, or a table over a table. -/
theorem writeSlotEntry_kindPreservingWrite {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : writeSlotEntry rootId level index d e st = .ok ((), st')) :
    kindPreservingWrite st st' := by
  rcases writeSlotEntry_cases h with rfl | ⟨r, -, hR, hS⟩ | ⟨t, -, -, hT, hS⟩
  · exact kindPreservingWrite.refl _
  · exact storeObject_kindPreservingWrite (obj := .vspaceRoot (r.withTopEntry index d e))
      (pre := .vspaceRoot r) hInv hS hR (by simp only [KernelObject.objectType])
      (by simp only [KernelObject.objectType]; decide) (by simp only [KernelObject.tcbSlots])
      (by simp only [KernelObject.untyped?]) (by simp only [KernelObject.bindingCodes])
      (by simp only [KernelObject.tableBackLinks])
      (by simp only [KernelObject.mappingView, VSpaceRoot.withTopEntry])
      (by simp only [KernelObject.objectType]; decide)
  · exact storeObject_kindPreservingWrite (obj := .pageTable (t.withEntry index d e))
      (pre := .pageTable t) hInv hS hT (by simp only [KernelObject.objectType])
      (by simp only [KernelObject.objectType]; decide) (by simp only [KernelObject.tcbSlots])
      (by simp only [KernelObject.untyped?]) (by simp only [KernelObject.bindingCodes])
      (by simp only [KernelObject.tableBackLinks])
      (by simp only [KernelObject.mappingView])
      (by simp only [KernelObject.objectType]; decide)

/-- **A root the entry write leaves was a root before, with its top level alone
changed; a table it leaves was a table before, with its entries alone
changed.** -/
theorem writeSlotEntry_root_back {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : writeSlotEntry rootId level index d e st = .ok ((), st')) {oid : SeLe4n.ObjId}
    {r' : VSpaceRoot} (hr : st'.objects[oid]? = some (.vspaceRoot r')) :
    ∃ r, st.objects[oid]? = some (.vspaceRoot r) ∧ { r' with topEntries := r.topEntries } = r := by
  rcases writeSlotEntry_objects_shape hInv h oid with hE | ⟨r, h1, h2⟩ | ⟨t, -, h2⟩
  · exact ⟨r', by rw [← hE]; exact hr, by cases r'; rfl⟩
  · rw [h2] at hr; cases hr; exact ⟨r, h1, by cases r; rfl⟩
  · rw [h2] at hr; cases hr

theorem writeSlotEntry_table_fwd {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : writeSlotEntry rootId level index d e st = .ok ((), st')) {oid : SeLe4n.ObjId}
    {t : PageTableObject} (ht : st.objects[oid]? = some (.pageTable t)) :
    ∃ t', st'.objects[oid]? = some (.pageTable t') ∧ { t' with entries := t.entries } = t := by
  rcases writeSlotEntry_objects_shape hInv h oid with hE | ⟨r, h1, -⟩ | ⟨t0, h1, h2⟩
  · exact ⟨t, hE.trans ht, by cases t; rfl⟩
  · rw [h1] at ht; cases ht
  · rw [h1] at ht; cases ht; exact ⟨_, h2, by cases t; rfl⟩

end SeLe4n.Kernel.Architecture

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-! ### The leaf entry of a page

A frame map stores the page's descriptor in the entry the walker reads for the
address, and a frame unmap stores the invalid entry there, as seL4's `storePTE`
writes the PTE `lookupPTSlot` found: the entry of the leaf table the root's
level-3 slot names, at the address's page number.  Through `writeSlotEntry`
that entry is the slot `(4, leafEntryIndex vaddr)`, whose parent is the level-3
slot (`leafEntryIndex vaddr >>> 9` is the level-3 index of `vaddr`); its second
word is 0, a page entry naming no table. -/

/-- **The page number of `vaddr`**: the index of its entry below the level-3
slot, whose nine low bits select the entry in the leaf table, as the descriptor
store `mappingStore?` reads it. -/
@[inline] def leafEntryIndex (vaddr : SeLe4n.VAddr) : Nat := vaddr.toNat >>> 12

/-- **A store, then an entry write**: what a frame map or unmap leaves, the
root stored and then the page's leaf entry written.  The store never refuses,
so its refusal arm is never taken. -/
@[inline] def storeThenWriteEntry (id : SeLe4n.ObjId) (obj : KernelObject) (rootId : SeLe4n.ObjId)
    (level index : Nat) (d e : UInt64) (st : SystemState) : Except KernelError (Unit × SystemState) :=
  match storeObject id obj st with
  | .ok ((), st1) => writeSlotEntry rootId level index d e st1
  | .error err => .error err

/-- The store-then-write that succeeds is a store that succeeds, then the entry
write from its state. -/
theorem storeThenWriteEntry_ok {id : SeLe4n.ObjId} {obj : KernelObject} {rootId : SeLe4n.ObjId}
    {level index : Nat} {d e : UInt64} {st st' : SystemState}
    (h : storeThenWriteEntry id obj rootId level index d e st = .ok ((), st')) :
    ∃ st1, storeObject id obj st = .ok ((), st1) ∧
      writeSlotEntry rootId level index d e st1 = .ok ((), st') := by
  unfold storeThenWriteEntry at h
  cases hS : storeObject id obj st with
  | error err => rw [hS] at h; cases h
  | ok r =>
    obtain ⟨⟨⟩, st1⟩ := r
    rw [hS] at h
    exact ⟨st1, rfl, h⟩

/-- A store that succeeds, then the entry write, is the store-then-write. -/
theorem storeThenWriteEntry_of_store {id : SeLe4n.ObjId} {obj : KernelObject}
    {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64} {st st1 : SystemState}
    (h : storeObject id obj st = .ok ((), st1)) :
    storeThenWriteEntry id obj rootId level index d e st =
      .ok ((), writeSlotEntryState rootId level index d e st1) := by
  unfold storeThenWriteEntry
  rw [h]
  exact writeSlotEntry_eq_state rootId level index d e st1

/-! ### A write below the top level

A write of an entry below the top level (`1 < level`, the leaf entries among
them) stores a page table and nothing else: every root, pool and other object
is as it was, and so is every field beside the object table. -/

/-- A write below the top level is one table store, or nothing. -/
theorem writeSlotEntry_deep_cases {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {st st' : SystemState} (hL : 1 < level)
    (h : writeSlotEntry rootId level index d e st = .ok ((), st')) :
    st' = st ∨ ∃ tid t, st.objects[tid]? = some (.pageTable t) ∧
      storeObject tid (.pageTable (t.withEntry index d e)) st = .ok ((), st') := by
  rcases writeSlotEntry_cases h with hE | ⟨_, hL', -, -⟩ | ⟨t, -, -, hT, hS⟩
  · exact .inl hE
  · omega
  · exact .inr ⟨_, t, hT, hS⟩

/-- **A write below the top level changes one table's entries alone.** -/
theorem writeSlotEntry_deep_objects {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {st st' : SystemState} (hL : 1 < level) (hInv : st.objects.invExt)
    (h : writeSlotEntry rootId level index d e st = .ok ((), st')) (oid : SeLe4n.ObjId) :
    st'.objects[oid]? = st.objects[oid]? ∨
    ∃ t, st.objects[oid]? = some (.pageTable t) ∧
      st'.objects[oid]? = some (.pageTable (t.withEntry index d e)) := by
  rcases writeSlotEntry_deep_cases hL h with rfl | ⟨tid, t, hT, hS⟩
  · exact .inl rfl
  · by_cases hE : oid = tid
    · subst hE; exact .inr ⟨t, hT, storeObject_objects_eq _ _ _ _ hInv hS⟩
    · exact .inl (storeObject_objects_ne _ _ _ _ _ hE hInv hS)

/-- A key holding no page table after a write below the top level is unchanged. -/
theorem writeSlotEntry_deep_eq_of_not_table {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hL : 1 < level) (hInv : st.objects.invExt)
    (h : writeSlotEntry rootId level index d e st = .ok ((), st')) {oid : SeLe4n.ObjId}
    (hNot : ∀ t, st.objects[oid]? ≠ some (.pageTable t)) :
    st'.objects[oid]? = st.objects[oid]? := by
  rcases writeSlotEntry_deep_objects hL hInv h oid with hE | ⟨t, hT, -⟩
  · exact hE
  · exact absurd hT (hNot t)

/-- **A write below the top level keeps every root**: a key holds a root after
it exactly where it held that root before. -/
theorem writeSlotEntry_deep_root_iff {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {st st' : SystemState} (hL : 1 < level) (hInv : st.objects.invExt)
    (h : writeSlotEntry rootId level index d e st = .ok ((), st')) (oid : SeLe4n.ObjId)
    (r : VSpaceRoot) :
    st'.objects[oid]? = some (.vspaceRoot r) ↔ st.objects[oid]? = some (.vspaceRoot r) := by
  rcases writeSlotEntry_deep_objects hL hInv h oid with hE | ⟨t, hT, hT'⟩
  · rw [hE]
  · rw [hT, hT']; simp

theorem writeSlotEntry_deep_getVSpaceRoot? {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hL : 1 < level) (hInv : st.objects.invExt)
    (h : writeSlotEntry rootId level index d e st = .ok ((), st')) (oid : SeLe4n.ObjId) :
    st'.getVSpaceRoot? oid = st.getVSpaceRoot? oid := by
  unfold SystemState.getVSpaceRoot?
  rcases writeSlotEntry_deep_objects hL hInv h oid with hE | ⟨t, hT, hT'⟩
  · rw [hE]
  · rw [hT, hT']

/-- A write below the top level keeps every pool object. -/
theorem writeSlotEntry_deep_asidPoolAt? {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hL : 1 < level) (hInv : st.objects.invExt)
    (h : writeSlotEntry rootId level index d e st = .ok ((), st')) (oid : SeLe4n.ObjId) :
    st'.asidPoolAt? oid = st.asidPoolAt? oid := by
  unfold SystemState.asidPoolAt?
  rcases writeSlotEntry_deep_objects hL hInv h oid with hE | ⟨t, hT, hT'⟩
  · rw [hE]
  · rw [hT, hT']

/-- A write below the top level binds every ASID as before. -/
theorem writeSlotEntry_deep_asidLookup {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hL : 1 < level) (hInv : st.objects.invExt)
    (h : writeSlotEntry rootId level index d e st = .ok ((), st')) :
    st'.asidLookup = st.asidLookup := by
  have hW := writeSlotEntry_ok_with h
  refine SystemState.asidLookup_congr (SystemState.asidPoolView_congr ?_
    (writeSlotEntry_deep_asidPoolAt? hL hInv h))
  rw [hW]

/-- **A field beside the object table, read after a store-then-write, is the
store's**: the entry write changes the object table alone. -/
theorem storeThenWriteEntry_field {β : Sort _} (f : SystemState → β)
    (hf : ∀ (s : SystemState) o, f { s with objects := o } = f s)
    {id : SeLe4n.ObjId} {obj : KernelObject} {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState}
    (h : storeThenWriteEntry id obj rootId level index d e st = .ok ((), st')) :
    ∃ st1, storeObject id obj st = .ok ((), st1) ∧ f st' = f st1 := by
  obtain ⟨st1, hS, hW⟩ := storeThenWriteEntry_ok h
  refine ⟨st1, hS, ?_⟩
  rw [writeSlotEntry_ok_with hW, hf]

/-- **A key holding no page table is unchanged by a write below the top level**
when no resize is due: the table store is an in-place insert over a present key
(`RHTable.get?_insert_ne_of_findsInPlace`), on every object table. -/
theorem writeSlotEntryState_get?_of_not_table {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st : SystemState} {x : SeLe4n.ObjId} (hL : 1 < level)
    (hNo : st.objects.noResizeDue) (hX : ∀ t, st.objects[x]? ≠ some (.pageTable t)) :
    (writeSlotEntryState rootId level index d e st).objects[x]? = st.objects[x]? := by
  unfold writeSlotEntryState
  rw [if_neg (by omega)]
  split
  · cases hT : st.objects[parentSlotTable st rootId level index]? with
    | none => unfold SystemState.storePageTableWith; rw [hT]
    | some o =>
      cases o with
      | pageTable t =>
        rw [SystemState.storePageTableWith_objects hT]
        have hNe : parentSlotTable st rootId level index ≠ x := by
          intro h; rw [h] at hT; exact hX t hT
        exact RobinHood.RHTable.get?_insert_ne_of_findsInPlace x _
          (RobinHood.RHTable.findsInPlace_of_get? hNo hT) hNe
      | _ => unfold SystemState.storePageTableWith; rw [hT]
  · rfl

/-- A write below the top level, with no resize due, finds every key where it
found it before: the table store is an in-place insert over a present key. -/
theorem writeSlotEntryState_findsInPlace {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st : SystemState} (k : SeLe4n.ObjId) (hL : 1 < level)
    (hNo : st.objects.noResizeDue) :
    (writeSlotEntryState rootId level index d e st).objects.findsInPlace k
      = st.objects.findsInPlace k := by
  unfold writeSlotEntryState
  rw [if_neg (by omega)]
  split
  · cases hT : st.objects[parentSlotTable st rootId level index]? with
    | none => unfold SystemState.storePageTableWith; rw [hT]
    | some o =>
      cases o with
      | pageTable t =>
        rw [SystemState.storePageTableWith_objects hT]
        exact RobinHood.RHTable.findsInPlace_insert_of_findsInPlace k _
          (RobinHood.RHTable.findsInPlace_of_get? hNo hT)
      | _ => unfold SystemState.storePageTableWith; rw [hT]
  · rfl

/-- A write below the top level, with no resize due, keeps every pool object. -/
theorem writeSlotEntryState_asidPoolAt? {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st : SystemState} (oid : SeLe4n.ObjId) (hL : 1 < level)
    (hNo : st.objects.noResizeDue) :
    (writeSlotEntryState rootId level index d e st).asidPoolAt? oid = st.asidPoolAt? oid := by
  by_cases hX : ∀ t, st.objects[oid]? ≠ some (.pageTable t)
  · unfold SystemState.asidPoolAt?
    rw [writeSlotEntryState_get?_of_not_table hL hNo hX]
  · obtain ⟨t, hT⟩ : ∃ t, st.objects[oid]? = some (.pageTable t) := by
      simpa using hX
    have hW := writeSlotEntry_eq_state rootId level index d e st
    rcases writeSlotEntry_cases hW with hE | ⟨_, hL', -, -⟩ | ⟨t', -, -, hT', hS⟩
    · rw [hE]
    · omega
    · have hTab := RobinHood.RHTable.findsInPlace_of_get? hNo hT'
      unfold storeObject at hS
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
      unfold SystemState.asidPoolAt?
      rw [← hS]
      dsimp only
      by_cases hk : parentSlotTable st rootId level index = oid
      · have h1 : (st.objects.insert (parentSlotTable st rootId level index)
            (KernelObject.pageTable (t'.withEntry index d e)))[oid]?
              = some (.pageTable (t'.withEntry index d e)) := by
          rw [SeLe4n.RHTable_getElem?_eq_get?, ← hk,
            RobinHood.RHTable.get?_insert_self_of_findsInPlace _ hTab]
        rw [h1, hT]
      · rw [SeLe4n.RHTable_getElem?_eq_get?,
          RobinHood.RHTable.get?_insert_ne_of_findsInPlace _ _ hTab hk,
          ← SeLe4n.RHTable_getElem?_eq_get?]

/-- A root's in-slot store reads the object table alone. -/
theorem storeVSpaceRootWith_objects_congr {s s' : SystemState} (h : s.objects = s'.objects)
    (id : SeLe4n.ObjId) (f : VSpaceRoot → VSpaceRoot) :
    (s.storeVSpaceRootWith id f).objects = (s'.storeVSpaceRootWith id f).objects := by
  unfold SystemState.storeVSpaceRootWith
  rw [h]
  cases hx : s'.objects[id]? with
  | none => exact h
  | some o => cases o <;> first | exact h | simp only [SystemState.modifyObject, h]

/-- A page table's in-slot store reads the object table alone. -/
theorem storePageTableWith_objects_congr {s s' : SystemState} (h : s.objects = s'.objects)
    (id : SeLe4n.ObjId) (f : PageTableObject → PageTableObject) :
    (s.storePageTableWith id f).objects = (s'.storePageTableWith id f).objects := by
  unfold SystemState.storePageTableWith
  rw [h]
  cases hx : s'.objects[id]? with
  | none => exact h
  | some o => cases o <;> first | exact h | simp only [SystemState.modifyObject, h]

/-- **The entry write reads the object table alone**: from two states with one
object table it leaves one object table. -/
theorem writeSlotEntryState_objects_congr {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {s s' : SystemState} (h : s.objects = s'.objects) :
    (writeSlotEntryState rootId level index d e s).objects
      = (writeSlotEntryState rootId level index d e s').objects := by
  have hR : s.getVSpaceRoot? rootId = s'.getVSpaceRoot? rootId := by
    unfold SystemState.getVSpaceRoot?; rw [h]
  have hP : parentSlotPresent s rootId level index = parentSlotPresent s' rootId level index := by
    unfold parentSlotPresent; rw [hR]
  have hT : parentSlotTable s rootId level index = parentSlotTable s' rootId level index := by
    unfold parentSlotTable; rw [hR]
  unfold writeSlotEntryState
  rw [hP, hT]
  split
  · exact storeVSpaceRootWith_objects_congr h _ _
  · split
    · exact storePageTableWith_objects_congr h _ _
    · exact h

/-- A key holding a page table holds one after a write below the top level,
when no resize is due. -/
theorem writeSlotEntryState_table_of_table {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st : SystemState} {x : SeLe4n.ObjId} {t : PageTableObject} (hL : 1 < level)
    (hNo : st.objects.noResizeDue) (hT : st.objects[x]? = some (.pageTable t)) :
    ∃ t', (writeSlotEntryState rootId level index d e st).objects[x]? = some (.pageTable t') := by
  have hW := writeSlotEntry_eq_state rootId level index d e st
  rcases writeSlotEntry_cases hW with hE | ⟨_, hL', -, -⟩ | ⟨t', -, -, hT', hS⟩
  · rw [hE]; exact ⟨t, hT⟩
  · omega
  · have hTab := RobinHood.RHTable.findsInPlace_of_get? hNo hT'
    unfold storeObject at hS
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
    rw [← hS]
    dsimp only
    by_cases hk : parentSlotTable st rootId level index = x
    · refine ⟨t'.withEntry index d e, ?_⟩
      rw [SeLe4n.RHTable_getElem?_eq_get?, ← hk,
        RobinHood.RHTable.get?_insert_self_of_findsInPlace _ hTab]
    · refine ⟨t, ?_⟩
      rw [SeLe4n.RHTable_getElem?_eq_get?,
        RobinHood.RHTable.get?_insert_ne_of_findsInPlace _ _ hTab hk,
        ← SeLe4n.RHTable_getElem?_eq_get?, hT]

end SeLe4n.Kernel.Architecture
