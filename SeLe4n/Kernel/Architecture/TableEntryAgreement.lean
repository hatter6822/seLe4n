-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Architecture.MappingCoverage

/-!
# The table entries agree with the table links and the translations

WS-SX SX53.3 part 3.3: every address space's top level, and every intermediate
table it holds, carries in its entries the tables the address space links
beneath it, as a seL4 page directory holds the PDEs of its page tables: the
entry at a slot's nine low index bits holds the child's table descriptor and the
child's object, and an entry no slot names holds two zero words
(`VSpaceRoot.entriesAgree`).  A table whose install record is clear has every
entry invalid, so the install, which writes only the parent's entry, leaves the
new table agreeing (`tableLinkEntriesAgree`).

WS-SX SX53.3 part 3.5.3: every leaf table an address space holds carries its
pages, as a seL4 page table holds the PTEs of the frames mapped through it: the
entry at a page's nine low page-number bits holds the descriptor of the page's
translation (`mappingDescriptorWord`, the word the descriptor store
`mappingStore?` writes) and a zero second word, and a page the address space
translates nothing at holds two zero words; every translation sits at a page
boundary, the key a hardware walk reaches (`VSpaceRoot.leavesAgree`).  The
agreement is both (`tableEntriesAgree`).

The entry array mirrors the hardware page only while the table is installed: a
table its record names but its root no longer holds (a stale record, left by
the finalisation's detach, as seL4's `finaliseCap` leaves a detached table's
memory as it was) keeps its old words while seLe4n's hardening zeroes its page,
until its own unmap clears both or its untyped is reset or retyped.  Nothing
reads such a table's array as the page's contents, so the leaf clause reads
only the tables a root holds: a stale orphan is covered by the clear-record
facts (`pageTableMap_refuses_recorded`), never by the clause, and the
translations its detach erases (`VSpaceRoot.withoutSubtree`) leave no slot that
reads them.

Not a whole-kernel invariant: each theorem here names the transition it
covers (`pageTableMap_preserves_tableEntriesAgree`,
`pageTableUnmap_preserves_tableEntriesAgree`,
`leafEntriesAgree_storeRootThenLeaf` beneath the frame map and unmap); the
detach, the frame steps, the retype, the delete and the root-server stage are
covered in `SeLe4n.Kernel.TableEntryDetach`, `SeLe4n.Kernel.TableEntryLifecycle`
and `SeLe4n.Platform.Boot.BootTableCoverage`.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- **The words of the entry naming the slot `(level, index)` of `root`**: the
child's table descriptor and object when the root holds a page table there,
both zero when it holds none. -/
noncomputable def slotEntryWords (st : SystemState) (root : VSpaceRoot) (level index : Nat) :
    UInt64 × UInt64 :=
  match root.slotAt? level index with
  | some s =>
    match (st.getPageTable? s.table).map (·.base) with
    | some b => (tableDescriptorValue b, tableEntryObjectWord s.table)
    | none => (0, 0)
  | none => (0, 0)

/-- **The address space's slots form a tree**: one slot at each level and
index, and every slot below level 1 has its parent, the slot one level up at
its index's upper bits, as every seL4 page table is reached through the entry
of the table above it; every slot is at a level of the walk, 1 to 3, and a
top-level slot names one of the top level's 512 entries. -/
def _root_.SeLe4n.Model.VSpaceRoot.slotsTree (root : VSpaceRoot) : Prop :=
  (∀ s₁ ∈ root.tables, ∀ s₂ ∈ root.tables, s₁.level = s₂.level → s₁.index = s₂.index → s₁ = s₂) ∧
  (∀ s ∈ root.tables, 1 < s.level →
    ∃ p ∈ root.tables, p.level = s.level - 1 ∧ p.index = s.index >>> 9) ∧
  (∀ s ∈ root.tables, 1 ≤ s.level ∧ s.level ≤ 3 ∧ (s.level = 1 → s.index < 512))

/-- **The address space's table entries agree with its table links**: its slots
form a tree, its top level's entry `j` names its level-1 slot `j`, and the entry
`j` of each table it holds above the leaves names the slot one level down whose
index is the table's index followed by `j`. -/
def _root_.SeLe4n.Model.VSpaceRoot.entriesAgree (st : SystemState) (root : VSpaceRoot) : Prop :=
  root.tableBase.isSome = true →
    root.slotsTree ∧
    (∀ j, j < 512 → root.topEntries.entryIs j (slotEntryWords st root 1 j).1
      (slotEntryWords st root 1 j).2) ∧
    (∀ s ∈ root.tables, s.level < 3 → ∀ t, st.objects[s.table]? = some (.pageTable t) →
      ∀ j, j < 512 → t.entries.entryIs j (slotEntryWords st root (s.level + 1) (s.index * 512 + j)).1
        (slotEntryWords st root (s.level + 1) (s.index * 512 + j)).2)

/-- **A table installed nowhere has every entry invalid.** -/
def clearTablesInvalid (st : SystemState) : Prop :=
  ∀ (id : SeLe4n.ObjId) (t : PageTableObject), st.objects[id]? = some (.pageTable t) →
    t.installedIn = none → ∀ j, t.entries.entryIs j 0 0

/-- **Every address space's table entries agree with its table links, and every
table installed nowhere has every entry invalid.** -/
def tableLinkEntriesAgree (st : SystemState) : Prop :=
  (∀ (rootId : SeLe4n.ObjId) (root : VSpaceRoot),
    st.objects[rootId]? = some (.vspaceRoot root) → root.entriesAgree st) ∧
  clearTablesInvalid st

/-- **The page at page number `k`**: the address whose leaf entry is entry `k`
below the level-3 slots (`leafEntryIndex`).  A name the leaf clause states
over, which no kernel path computes, so it is not compiled. -/
noncomputable def leafPageVAddr (k : Nat) : SeLe4n.VAddr := SeLe4n.VAddr.ofNat (k <<< 12)

/-- **The epoch word `root` records for `vaddr`**: the epoch of its mapping
there (`VSpaceRoot.mappingEpochs`, written by the tag), or zero where it
records none.  A name the leaf clause states over; the tag writes the epoch it
hands out, so it is not compiled. -/
noncomputable def mappingEpochWord (root : VSpaceRoot) (vaddr : SeLe4n.VAddr) : UInt64 :=
  match root.mappingEpochs[vaddr]? with
  | some n => n.toUInt64
  | none => 0

/-- **The address space's leaf tables agree with its translations**: every
translation sits at a page boundary, every recorded epoch is a translation's,
and entry `j` of each leaf table it holds, the table its level-3 slot names,
holds the descriptor of the translation of the page the slot's index followed
by `j` numbers, or zero where there is none, and in its second word the epoch
recorded for that page (WS-SX SX53.3 part 3.5.4, a seLe4n hardening beyond
seL4's PTE), so (0, 0) where nothing is mapped. -/
def _root_.SeLe4n.Model.VSpaceRoot.leavesAgree (st : SystemState) (root : VSpaceRoot) : Prop :=
  root.tableBase.isSome = true →
    (∀ (v : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions),
      root.mappings[v]? = some e → v.toNat % SeLe4n.pageBytes = 0) ∧
    (∀ (v : SeLe4n.VAddr) (n : Nat), root.mappingEpochs[v]? = some n →
      ∃ e, root.mappings[v]? = some e) ∧
    (∀ s ∈ root.tables, s.level = 3 → ∀ t, st.objects[s.table]? = some (.pageTable t) →
      ∀ j, j < 512 → t.entries.entryIs j (mappingDescriptorWord root (leafPageVAddr (s.index * 512 + j)))
        (mappingEpochWord root (leafPageVAddr (s.index * 512 + j))))

/-- **Every address space's leaf tables agree with its translations.** -/
def leafEntriesAgree (st : SystemState) : Prop :=
  ∀ (rootId : SeLe4n.ObjId) (root : VSpaceRoot),
    st.objects[rootId]? = some (.vspaceRoot root) → root.leavesAgree st

/-- **The table entries agree**: with the table links above the leaves, every
table installed nowhere invalid (`tableLinkEntriesAgree`), and with the
translations at the leaves (`leafEntriesAgree`). -/
def tableEntriesAgree (st : SystemState) : Prop :=
  tableLinkEntriesAgree st ∧ leafEntriesAgree st

/-! ## Slots and indices -/

/-- **The level a table install takes**: 1, 2 or 3, missing from the walk,
with every level above it present. -/
theorem missingLevel?_some {root : VSpaceRoot} {v : SeLe4n.VAddr} {l : Nat}
    (h : root.missingLevel? v = some l) :
    (l = 1 ∨ l = 2 ∨ l = 3) ∧ root.slotAt? l (PageTableSlot.indexOf l v) = none ∧
      ∀ l', 1 ≤ l' → l' < l → (root.slotAt? l' (PageTableSlot.indexOf l' v)).isSome = true := by
  unfold VSpaceRoot.missingLevel? VSpaceRoot.translationLevels at h
  cases h1 : root.slotAt? 1 (PageTableSlot.indexOf 1 v) <;>
    cases h2 : root.slotAt? 2 (PageTableSlot.indexOf 2 v) <;>
    cases h3 : root.slotAt? 3 (PageTableSlot.indexOf 3 v) <;>
    simp [List.find?, h1, h2, h3] at h <;> subst h <;>
    refine ⟨by omega, by assumption, fun l' h₁ h₂ => ?_⟩
  all_goals
    (rcases (show l' = 1 ∨ l' = 2 ∨ l' ≥ 3 by omega) with rfl | rfl | h₃
     · first | omega | simp [h1]
     · first | omega | simp [h2]
     · omega)

/-- A slot the search finds is one the root holds, at that level and index. -/
theorem slotAt?_some {root : VSpaceRoot} {l i : Nat} {s : PageTableSlot}
    (h : root.slotAt? l i = some s) : s ∈ root.tables ∧ s.level = l ∧ s.index = i := by
  unfold VSpaceRoot.slotAt? at h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp.1, hp.2⟩

/-- In a tree, the search finds every slot the root holds. -/
theorem slotAt?_of_mem {root : VSpaceRoot} (hT : root.slotsTree) {s : PageTableSlot}
    (hs : s ∈ root.tables) : root.slotAt? s.level s.index = some s := by
  cases h : root.slotAt? s.level s.index with
  | none =>
    unfold VSpaceRoot.slotAt? at h
    have := List.find?_eq_none.1 h s hs
    simp at this
  | some s' =>
    obtain ⟨hm, hl, hi⟩ := slotAt?_some h
    rw [hT.1 s' hm s hs hl hi]

/-- The search over a root with one slot added, where it found none. -/
theorem slotAt?_withTableSlot {root : VSpaceRoot} {l i : Nat} {t : SeLe4n.ObjId}
    (hN : root.slotAt? l i = none) (l' i' : Nat) :
    (root.withTableSlot l i t).slotAt? l' i' =
      if l' = l ∧ i' = i then some ⟨l, i, t⟩ else root.slotAt? l' i' := by
  unfold VSpaceRoot.slotAt? VSpaceRoot.withTableSlot at *
  simp only [List.find?_append]
  by_cases hE : l' = l ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := hE
    rw [hN]; simp
  · rw [if_neg hE]
    cases root.tables.find? (fun s => s.level == l' && s.index == i') with
    | some _ => rfl
    | none =>
      simp only [Option.none_or, List.find?_cons, List.find?_nil]
      have : (l == l' && i == i') = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        omega
      simp [this]

theorem shiftRight9_mul_add (i : Nat) : (i >>> 9) * 512 + i % 512 = i := by
  rw [Nat.shiftRight_eq_div_pow]; omega

theorem mul_add_shiftRight9 (a j : Nat) (hj : j < 512) : (a * 512 + j) >>> 9 = a := by
  rw [Nat.shiftRight_eq_div_pow]; omega

/-- The first-order loops read the slot the search finds. -/
theorem slotLoops_of_slotAt? {root : VSpaceRoot} {l i : Nat} {s : PageTableSlot}
    (h : root.slotAt? l i = some s) :
    VSpaceRoot.slotPresentIn l i root.tables = true ∧
      VSpaceRoot.slotTableIn l i root.tables = s.table := by
  have hb := VSpaceRoot.find?_bind_eq_slotTableIn l i root.tables (fun t => some t)
  unfold VSpaceRoot.slotAt? at h
  rw [h] at hb
  simp only [Option.bind_some] at hb
  split at hb
  · exact ⟨by assumption, (Option.some.inj hb).symm⟩
  · cases hb

/-- The parent the entry write reads is the slot the search finds one level up. -/
theorem parentSlot_of_slotAt? {st : SystemState} {rootId : SeLe4n.ObjId} {root : VSpaceRoot}
    (hR : st.objects[rootId]? = some (.vspaceRoot root)) {l i : Nat} {p : PageTableSlot}
    (h : root.slotAt? (l - 1) (i >>> 9) = some p) :
    parentSlotPresent st rootId l i = true ∧ parentSlotTable st rootId l i = p.table := by
  have hG := (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).2 hR
  obtain ⟨h1, h2⟩ := slotLoops_of_slotAt? h
  unfold parentSlotPresent parentSlotTable
  rw [hG]
  exact ⟨h1, h2⟩

/-- The words read only the root's slots. -/
theorem slotEntryWords_of_tables {st : SystemState} {r r' : VSpaceRoot} (h : r'.tables = r.tables)
    (level index : Nat) : slotEntryWords st r' level index = slotEntryWords st r level index := by
  unfold slotEntryWords VSpaceRoot.slotAt?; rw [h]

theorem topEntries_withTopEntry (r : VSpaceRoot) (j : Nat) (d e : UInt64) :
    (r.withTopEntry j d e).topEntries = r.topEntries.writeEntry j d e := by cases r; rfl

theorem entries_withEntry (t : PageTableObject) (j : Nat) (d e : UInt64) :
    (t.withEntry j d e).entries = t.entries.writeEntry j d e := by cases t; rfl

theorem installedIn_withEntry (t : PageTableObject) (j : Nat) (d e : UInt64) :
    (t.withEntry j d e).installedIn = t.installedIn := by
  unfold PageTableObject.withEntry PageTableObject.installedIn
  dsimp only

/-- The words do not read the top level's entries. -/
theorem slotEntryWords_withTopEntry {st : SystemState} {r : VSpaceRoot} {j : Nat} {d e : UInt64}
    (level index : Nat) :
    slotEntryWords st (r.withTopEntry j d e) level index = slotEntryWords st r level index :=
  slotEntryWords_of_tables (by cases r; rfl) level index

/-- The words read only the bases of the tables the root's slots name. -/
theorem slotEntryWords_congr {st st' : SystemState} {r : VSpaceRoot}
    (h : ∀ s ∈ r.tables, (st'.getPageTable? s.table).map (·.base) =
      (st.getPageTable? s.table).map (·.base)) (level index : Nat) :
    slotEntryWords st' r level index = slotEntryWords st r level index := by
  unfold slotEntryWords
  cases hs : r.slotAt? level index with
  | none => rfl
  | some s =>
    have hm : s ∈ r.tables := by
      unfold VSpaceRoot.slotAt? at hs; exact List.mem_of_find?_eq_some hs
    simp only [h s hm]

/-- **A step that keeps every root's slots, table page and top level, every
table's entries and clear record, and the base of every table a slot names,
keeps the link agreement.** -/
theorem tableLinkEntriesAgree_of_frame {st st' : SystemState} (h : tableLinkEntriesAgree st)
    (hR : ∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot), st'.objects[id]? = some (.vspaceRoot r') →
      ∃ r, st.objects[id]? = some (.vspaceRoot r) ∧ r'.tables = r.tables ∧
        r'.tableBase = r.tableBase ∧ r'.topEntries = r.topEntries)
    (hP : ∀ (id : SeLe4n.ObjId) (t' : PageTableObject), st'.objects[id]? = some (.pageTable t') →
      ∃ t, st.objects[id]? = some (.pageTable t) ∧ t'.entries = t.entries ∧
        (t'.installedIn = none → t.installedIn = none))
    (hB : ∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot) (s : PageTableSlot),
      st'.objects[id]? = some (.vspaceRoot r') → s ∈ r'.tables →
      (st'.getPageTable? s.table).map (·.base) = (st.getPageTable? s.table).map (·.base)) :
    tableLinkEntriesAgree st' := by
  obtain ⟨hA, hC⟩ := h
  refine ⟨fun rootId r' hr' hBase => ?_, fun id t' ht' hI j => ?_⟩
  · obtain ⟨r, hr, hT, hTB, hTE⟩ := hR rootId r' hr'
    have hW : ∀ l i, slotEntryWords st' r' l i = slotEntryWords st r l i := fun l i =>
      (slotEntryWords_congr (hB rootId r' · hr') l i).trans (slotEntryWords_of_tables hT l i)
    obtain ⟨h0, h1, h2⟩ := hA rootId r hr (hTB ▸ hBase)
    refine ⟨by unfold VSpaceRoot.slotsTree; rw [hT]; exact h0, fun j hj => ?_,
      fun s hs hl t ht j hj => ?_⟩
    · rw [hTE, hW]; exact h1 j hj
    · obtain ⟨t0, ht0, hE, -⟩ := hP _ t ht
      rw [hE, hW]
      exact h2 s (hT ▸ hs) hl t0 ht0 j hj
  · obtain ⟨t, ht, hE, hI'⟩ := hP id t' ht'
    rw [hE]; exact hC id t ht (hI' hI) j

/-! ## The leaf entries: what they read -/

/-- The page number of the page at page number `k` is `k`. -/
theorem leafEntryIndex_leafPageVAddr (k : Nat) : leafEntryIndex (leafPageVAddr k) = k :=
  Nat.shiftLeft_shiftRight k 12

/-- A page-aligned address is the page at its page number. -/
theorem leafPageVAddr_leafEntryIndex {v : SeLe4n.VAddr} (h : v.toNat % SeLe4n.pageBytes = 0) :
    leafPageVAddr (leafEntryIndex v) = v := by
  apply SeLe4n.VAddr.ext
  show (v.toNat >>> 12) <<< 12 = v.toNat
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  unfold SeLe4n.pageBytes at h
  omega

/-- **The page at the leaf entry `j` of the slot at index `i` is a page-aligned
address `v` exactly when `v`'s page number is `i` followed by `j`.** -/
theorem leafPageVAddr_eq_iff {v : SeLe4n.VAddr} (hv : v.toNat % SeLe4n.pageBytes = 0)
    {i j : Nat} (hj : j < 512) :
    leafPageVAddr (i * 512 + j) = v ↔ leafEntryIndex v >>> 9 = i ∧ leafEntryIndex v % 512 = j := by
  constructor
  · intro h
    have := congrArg leafEntryIndex h
    rw [leafEntryIndex_leafPageVAddr] at this
    rw [← this, mul_add_shiftRight9 _ _ hj]
    exact ⟨rfl, by omega⟩
  · rintro ⟨h1, h2⟩
    rw [← h1, ← h2, shiftRight9_mul_add]
    exact leafPageVAddr_leafEntryIndex hv

/-- The descriptor word reads the root's translation at the address alone. -/
theorem mappingDescriptorWord_congr {r r' : VSpaceRoot} {v : SeLe4n.VAddr}
    (h : r'.mappings[v]? = r.mappings[v]?) :
    mappingDescriptorWord r' v = mappingDescriptorWord r v := by
  unfold mappingDescriptorWord VSpaceRoot.lookup
  rw [h]

/-- The descriptor word of an address with no translation is zero. -/
theorem mappingDescriptorWord_of_none {r : VSpaceRoot} {v : SeLe4n.VAddr}
    (h : r.mappings[v]? = none) : mappingDescriptorWord r v = 0 := by
  unfold mappingDescriptorWord VSpaceRoot.lookup
  rw [h]

/-- The epoch word reads the root's epoch at the address alone. -/
theorem mappingEpochWord_congr {r r' : VSpaceRoot} {v : SeLe4n.VAddr}
    (h : r'.mappingEpochs[v]? = r.mappingEpochs[v]?) :
    mappingEpochWord r' v = mappingEpochWord r v := by
  unfold mappingEpochWord
  rw [h]

/-- The epoch word of an address with no epoch is zero. -/
theorem mappingEpochWord_of_none {r : VSpaceRoot} {v : SeLe4n.VAddr}
    (h : r.mappingEpochs[v]? = none) : mappingEpochWord r v = 0 := by
  unfold mappingEpochWord
  rw [h]

/-- The epoch word of an address with an epoch is the epoch as a word. -/
theorem mappingEpochWord_of_some {r : VSpaceRoot} {v : SeLe4n.VAddr} {n : Nat}
    (h : r.mappingEpochs[v]? = some n) : mappingEpochWord r v = n.toUInt64 := by
  unfold mappingEpochWord
  rw [h]

/-- **Where a root whose epochs are its translations' maps nothing, both words
are zero.** -/
theorem leafWords_of_unmapped {r : VSpaceRoot} {v : SeLe4n.VAddr}
    (hE : ∀ (w : SeLe4n.VAddr) (n : Nat), r.mappingEpochs[w]? = some n →
      ∃ e, r.mappings[w]? = some e)
    (h : r.mappings[v]? = none) : mappingDescriptorWord r v = 0 ∧ mappingEpochWord r v = 0 := by
  refine ⟨mappingDescriptorWord_of_none h, mappingEpochWord_of_none ?_⟩
  cases hn : r.mappingEpochs[v]? with
  | none => rfl
  | some n =>
    obtain ⟨e, he⟩ := hE v n hn
    rw [h] at he; cases he

/-- **An address the step keeps or erases**: its translation and its epoch
are both as they were, or both gone. -/
def _root_.SeLe4n.Model.VSpaceRoot.keepsOrErasesAt (r r' : VSpaceRoot) (v : SeLe4n.VAddr) : Prop :=
  (r'.mappings[v]? = r.mappings[v]? ∧ r'.mappingEpochs[v]? = r.mappingEpochs[v]?) ∨
    (r'.mappings[v]? = none ∧ r'.mappingEpochs[v]? = none)

theorem keepsOrErasesAt_refl (r : VSpaceRoot) (v : SeLe4n.VAddr) : r.keepsOrErasesAt r v :=
  .inl ⟨rfl, rfl⟩

/-- **An address space whose kept leaf tables are as they were, and whose
translations and epochs at their pages are as they were, agrees after as
before**: every leaf slot it holds it held, the table there is the one it was,
every address keeps or loses its translation and epoch together, and the
translations and epochs at the slot's pages are unchanged. -/
theorem leavesAgree_of_kept {st st' : SystemState} {r r' : VSpaceRoot} (h : r.leavesAgree st)
    (hB : r'.tableBase = r.tableBase)
    (hSub : ∀ v, r.keepsOrErasesAt r' v)
    (hS : ∀ s ∈ r'.tables, s.level = 3 → s ∈ r.tables ∧
      (∀ t', st'.objects[s.table]? = some (.pageTable t') →
        st.objects[s.table]? = some (.pageTable t')) ∧
      ∀ j, j < 512 → r'.mappings[leafPageVAddr (s.index * 512 + j)]? =
        r.mappings[leafPageVAddr (s.index * 512 + j)]? ∧
        r'.mappingEpochs[leafPageVAddr (s.index * 512 + j)]? =
        r.mappingEpochs[leafPageVAddr (s.index * 512 + j)]?) :
    r'.leavesAgree st' := by
  intro hB'
  obtain ⟨hAl, hEp, hL⟩ := h (hB ▸ hB')
  refine ⟨fun v e hv => ?_, fun v n hv => ?_, fun s hs hl t' ht' j hj => ?_⟩
  · rcases hSub v with ⟨hM, -⟩ | ⟨hM, -⟩ <;> rw [hM] at hv
    · exact hAl v e hv
    · cases hv
  · rcases hSub v with ⟨hM, hE⟩ | ⟨-, hE⟩ <;> rw [hE] at hv
    · rw [hM]; exact hEp v n hv
    · cases hv
  · obtain ⟨hs0, hT, hM⟩ := hS s hs hl
    rw [mappingDescriptorWord_congr (hM j hj).1, mappingEpochWord_congr (hM j hj).2]
    exact hL s hs0 hl t' (hT t' ht') j hj

/-- **An address space whose leaf tables are as they were agrees after as
before.** -/
theorem leavesAgree_of_tablesKept {st st' : SystemState} {r : VSpaceRoot} (h : r.leavesAgree st)
    (hS : ∀ s ∈ r.tables, s.level = 3 → ∀ t', st'.objects[s.table]? = some (.pageTable t') →
        st.objects[s.table]? = some (.pageTable t')) :
    r.leavesAgree st' :=
  leavesAgree_of_kept h rfl (keepsOrErasesAt_refl r)
    (fun s hs hl => ⟨hs, hS s hs hl, fun _ _ => ⟨rfl, rfl⟩⟩)

/-- **A step that keeps every root's slots, table page, translations and
epochs, and every table's entries, keeps the leaf agreement.** -/
theorem leafEntriesAgree_of_frame {st st' : SystemState} (h : leafEntriesAgree st)
    (hR : ∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot), st'.objects[id]? = some (.vspaceRoot r') →
      ∃ r, st.objects[id]? = some (.vspaceRoot r) ∧ r'.tables = r.tables ∧
        r'.tableBase = r.tableBase ∧ r'.mappings = r.mappings ∧
        r'.mappingEpochs = r.mappingEpochs)
    (hP : ∀ (id : SeLe4n.ObjId) (t' : PageTableObject), st'.objects[id]? = some (.pageTable t') →
      ∃ t, st.objects[id]? = some (.pageTable t) ∧ t'.entries = t.entries) :
    leafEntriesAgree st' := by
  intro rid r' hr' hB'
  obtain ⟨r, hr, hT, hTB, hM, hEp⟩ := hR rid r' hr'
  obtain ⟨hAl, hE, hL⟩ := h rid r hr (hTB ▸ hB')
  refine ⟨fun v e hv => hAl v e (hM ▸ hv), fun v n hv => hM ▸ hE v n (hEp ▸ hv),
    fun s hs hl t' ht' j hj => ?_⟩
  obtain ⟨t, ht, hE'⟩ := hP _ t' ht'
  rw [hE', mappingDescriptorWord_congr (r := r) (r' := r') (by rw [hM]),
    mappingEpochWord_congr (r := r) (r' := r') (by rw [hEp])]
  exact hL s (hT ▸ hs) hl t ht j hj

/-- **A step that keeps every root's slots, table page, top level,
translations and epochs, every table's entries and clear record, and the base
of every table a slot names, keeps the agreement.** -/
theorem tableEntriesAgree_of_frame {st st' : SystemState} (h : tableEntriesAgree st)
    (hR : ∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot), st'.objects[id]? = some (.vspaceRoot r') →
      ∃ r, st.objects[id]? = some (.vspaceRoot r) ∧ r'.tables = r.tables ∧
        r'.tableBase = r.tableBase ∧ r'.topEntries = r.topEntries ∧ r'.mappings = r.mappings ∧
        r'.mappingEpochs = r.mappingEpochs)
    (hP : ∀ (id : SeLe4n.ObjId) (t' : PageTableObject), st'.objects[id]? = some (.pageTable t') →
      ∃ t, st.objects[id]? = some (.pageTable t) ∧ t'.entries = t.entries ∧
        (t'.installedIn = none → t.installedIn = none))
    (hB : ∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot) (s : PageTableSlot),
      st'.objects[id]? = some (.vspaceRoot r') → s ∈ r'.tables →
      (st'.getPageTable? s.table).map (·.base) = (st.getPageTable? s.table).map (·.base)) :
    tableEntriesAgree st' :=
  ⟨tableLinkEntriesAgree_of_frame h.1
    (fun id r' hr' => let ⟨r, a, b, c, d, _⟩ := hR id r' hr'; ⟨r, a, b, c, d⟩) hP hB,
   leafEntriesAgree_of_frame h.2
    (fun id r' hr' => let ⟨r, a, b, c, _, e, f⟩ := hR id r' hr'; ⟨r, a, b, c, e, f⟩)
    (fun id t' ht' => let ⟨t, a, b, _⟩ := hP id t' ht'; ⟨t, a, b⟩)⟩

/-! ## The table install -/

/-- Every page table keeps its base through a step that rewrites tables only
in their records and entries. -/
theorem getPageTable?_base_of {st st' : SystemState} {x : SeLe4n.ObjId}
    (h : ∀ t', st'.objects[x]? = some (.pageTable t') →
      ∃ t, st.objects[x]? = some (.pageTable t) ∧ t'.base = t.base)
    (h' : ∀ t, st.objects[x]? = some (.pageTable t) →
      ∃ t', st'.objects[x]? = some (.pageTable t')) :
    (st'.getPageTable? x).map (·.base) = (st.getPageTable? x).map (·.base) := by
  unfold SystemState.getPageTable?
  cases h1 : st'.objects[x]? with
  | none =>
    cases h2 : st.objects[x]? with
    | none => rfl
    | some o =>
      cases o with
      | pageTable t => obtain ⟨t', ht'⟩ := h' t h2; rw [h1] at ht'; cases ht'
      | _ => rfl
  | some o' =>
    cases o' with
    | pageTable t' =>
      obtain ⟨t, ht, hb⟩ := h t' h1
      rw [ht]; simp [hb]
    | _ =>
      cases h2 : st.objects[x]? with
      | none => rfl
      | some o =>
        cases o with
        | pageTable t => obtain ⟨t', ht'⟩ := h' t h2; rw [h1] at ht'; cases ht'
        | _ => rfl

/-- What the install leaves in the object table: the root with its new slot,
and, for a level-1 slot, its top-level entry naming the table; the table with
its record; for a deeper slot, the parent table with its entry naming the
table; every other object as it was. -/
theorem pageTableMap_objects {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    ∃ table root level, st.objects[tableId]? = some (.pageTable table) ∧
      st.objects[rootId]? = some (.vspaceRoot root) ∧ table.installedIn = none ∧
      root.tableBase.isSome = true ∧ vaddr.isCanonical = true ∧
      root.missingLevel? vaddr = some level ∧
      st'.objects[tableId]? = some (.pageTable (table.installedAt rootId level
        (PageTableSlot.indexOf level vaddr))) ∧
      ((level = 1 ∧
        st'.objects[rootId]? = some (.vspaceRoot ((root.withTableSlot level
          (PageTableSlot.indexOf level vaddr) tableId).withTopEntry
          (PageTableSlot.indexOf level vaddr) (tableDescriptorValue table.base)
          (tableEntryObjectWord tableId))) ∧
        ∀ k, k ≠ rootId → k ≠ tableId → st'.objects[k]? = st.objects[k]?) ∨
       (1 < level ∧ ∃ p ∈ root.tables, p.level = level - 1 ∧
          p.index = PageTableSlot.indexOf level vaddr >>> 9 ∧
          root.slotAt? (level - 1) (PageTableSlot.indexOf level vaddr >>> 9) = some p ∧
          p.table ≠ tableId ∧ p.table ≠ rootId ∧
          ∃ P0, st.objects[p.table]? = some (.pageTable P0) ∧
          st'.objects[p.table]? = some (.pageTable (P0.withEntry
            (PageTableSlot.indexOf level vaddr) (tableDescriptorValue table.base)
            (tableEntryObjectWord tableId))) ∧
          st'.objects[rootId]? = some (.vspaceRoot (root.withTableSlot level
            (PageTableSlot.indexOf level vaddr) tableId)) ∧
          ∀ k, k ≠ rootId → k ≠ tableId → k ≠ p.table → st'.objects[k]? = st.objects[k]?)) := by
  obtain ⟨table, root, level, st1, st2, hT, hR, hNI, hBase, hAddr, hL, h1, h2, hW⟩ :=
    pageTableMap_ok tableId rootId vaddr st st' h
  have hT' := (SystemState.getPageTable?_eq_some_iff st tableId table).1 hT
  have hR' := (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).1 hR
  have hNe : tableId ≠ rootId := by intro e; rw [e, hR'] at hT'; cases hT'
  have hClear : table.installedIn = none := by simp [PageTableObject.installedIn, hNI]
  obtain ⟨hLv, hMiss, hAbove⟩ := missingLevel?_some hL
  have hInv1 := storeObject_preserves_objects_invExt st st1 _ _ hObjInv h1
  have hInv1' : (recordPhysicalWrites st1 (slotStore? st1 (root.withTableSlot level
      (PageTableSlot.indexOf level vaddr) tableId) level
      (PageTableSlot.indexOf level vaddr)).toList).objects.invExt := by
    rw [recordPhysicalWrites_objects]; exact hInv1
  have hInv2 := storeObject_preserves_objects_invExt _ _ _ _ hInv1' h2
  have hAt2 : ∀ k, k ≠ tableId → k ≠ rootId → st2.objects[k]? = st.objects[k]? := by
    intro k h₁ h₂
    rw [storeObject_objects_ne _ _ _ _ _ h₂ hInv1' h2, recordPhysicalWrites_objects,
      storeObject_objects_ne _ _ _ _ _ h₁ hObjInv h1]
  have hR2 := storeObject_objects_eq _ _ _ _ hInv1' h2
  have hT2 : st2.objects[tableId]? = some (.pageTable (table.installedAt rootId level
      (PageTableSlot.indexOf level vaddr))) := by
    rw [storeObject_objects_ne _ _ _ _ _ hNe hInv1' h2, recordPhysicalWrites_objects]
    exact storeObject_objects_eq _ _ _ _ hObjInv h1
  have hCan := pageTableAddressable_isCanonical hAddr
  refine ⟨table, root, level, hT', hR', hClear, hBase, hCan, hL, ?_⟩
  have hG2 := (SystemState.getVSpaceRoot?_eq_some_iff st2 rootId _).2 hR2
  by_cases hL1 : level = 1
  · unfold writeSlotEntry at hW
    rw [if_pos (by omega), hG2] at hW
    dsimp only at hW
    refine ⟨by rw [storeObject_objects_ne _ _ _ _ _ hNe hInv2 hW]; exact hT2,
      .inl ⟨hL1, storeObject_objects_eq _ _ _ _ hInv2 hW, fun k h₁ h₂ => ?_⟩⟩
    rw [storeObject_objects_ne _ _ _ _ _ h₁ hInv2 hW, hAt2 k h₂ h₁]
  · have hL2 : 1 < level := by omega
    have hL3 : level ≤ 3 := by omega
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (hAbove (level - 1) (by omega) (by omega))
    have hShift : PageTableSlot.indexOf level vaddr >>> 9 = PageTableSlot.indexOf (level - 1) vaddr := by
      have := indexOf_shift (L := level - 1) (l := level) (by omega) hL3 vaddr
      rwa [show 9 * (level - (level - 1)) = 9 by omega] at this
    rw [← hShift] at hp
    obtain ⟨hpm, hpl, hpi⟩ := slotAt?_some hp
    have hp' : (root.withTableSlot level (PageTableSlot.indexOf level vaddr) tableId).slotAt?
        (level - 1) (PageTableSlot.indexOf level vaddr >>> 9) = some p := by
      rw [slotAt?_withTableSlot hMiss, if_neg (by omega)]; exact hp
    obtain ⟨hPres, hPT⟩ := parentSlot_of_slotAt? hR2 hp'
    obtain ⟨P0, hP0, hPI⟩ := hRefs rootId root p hR' hpm
    have hPNT : p.table ≠ tableId := by
      intro e; rw [e, hT'] at hP0; cases hP0; rw [hClear] at hPI; cases hPI
    have hPNR : p.table ≠ rootId := by intro e; rw [e, hR'] at hP0; cases hP0
    have hP2 : st2.objects[p.table]? = some (.pageTable P0) := by rw [hAt2 _ hPNT hPNR]; exact hP0
    unfold writeSlotEntry at hW
    rw [if_neg (by omega), if_pos hPres, hPT,
      (SystemState.getPageTable?_eq_some_iff st2 _ _).2 hP2] at hW
    dsimp only at hW
    refine ⟨by rw [storeObject_objects_ne _ _ _ _ _ (Ne.symm hPNT) hInv2 hW]; exact hT2,
      .inr ⟨hL2, p, hpm, hpl, hpi, hp, hPNT, hPNR, P0, hP0,
        storeObject_objects_eq _ _ _ _ hInv2 hW, ?_, fun k h₁ h₂ h₃ => ?_⟩⟩
    · rw [storeObject_objects_ne _ _ _ _ _ (Ne.symm hPNR) hInv2 hW]; exact hR2
    · rw [storeObject_objects_ne _ _ _ _ _ h₃ hInv2 hW, hAt2 k h₂ h₁]

/-- **A slot added where the walk was missing, under its parent, keeps the
tree.** -/
theorem slotsTree_withTableSlot {root : VSpaceRoot} {l i : Nat} {t : SeLe4n.ObjId}
    (hT : root.slotsTree) (hMiss : root.slotAt? l i = none) (hl : 1 ≤ l ∧ l ≤ 3)
    (hPar : 1 < l → ∃ p ∈ root.tables, p.level = l - 1 ∧ p.index = i >>> 9)
    (hTop : l = 1 → i < 512) :
    (root.withTableSlot l i t).slotsTree := by
  have hNot : ∀ s ∈ root.tables, ¬ (s.level = l ∧ s.index = i) := by
    rintro s hs ⟨rfl, rfl⟩
    rw [slotAt?_of_mem hT hs] at hMiss; cases hMiss
  simp only [VSpaceRoot.slotsTree, VSpaceRoot.withTableSlot, List.mem_append, List.mem_singleton]
  refine ⟨fun s₁ h₁ s₂ h₂ hl hi => ?_, fun s hs hl => ?_, fun s hs => ?_⟩
  · rcases h₁ with h₁ | rfl <;> rcases h₂ with h₂ | rfl
    · exact hT.1 s₁ h₁ s₂ h₂ hl hi
    · exact absurd ⟨hl, hi⟩ (hNot s₁ h₁)
    · exact absurd ⟨hl.symm, hi.symm⟩ (hNot s₂ h₂)
    · rfl
  · rcases hs with hs | rfl
    · obtain ⟨p, hp, h1, h2⟩ := hT.2.1 s hs hl
      exact ⟨p, .inl hp, h1, h2⟩
    · obtain ⟨p, hp, h1, h2⟩ := hPar hl
      exact ⟨p, .inl hp, h1, h2⟩
  · rcases hs with hs | rfl
    · exact hT.2.2 s hs
    · exact ⟨hl.1, hl.2, hTop⟩

/-- **Below a missing slot no slot sits**, in a tree. -/
theorem slotAt?_below_missing {root : VSpaceRoot} {l i : Nat} (hT : root.slotsTree)
    (hMiss : root.slotAt? l i = none) (hl : 1 ≤ l) {j : Nat} (hj : j < 512) :
    root.slotAt? (l + 1) (i * 512 + j) = none := by
  cases h : root.slotAt? (l + 1) (i * 512 + j) with
  | none => rfl
  | some s =>
    obtain ⟨hs, h1, h2⟩ := slotAt?_some h
    obtain ⟨p, hp, hpLev, hpIdx⟩ := hT.2.1 s hs (by omega)
    rw [h2, mul_add_shiftRight9 _ _ hj] at hpIdx
    rw [h1] at hpLev
    have := slotAt?_of_mem hT hp
    rw [hpLev, hpIdx, show l + 1 - 1 = l by omega] at this
    rw [this] at hMiss; cases hMiss

/-- The words of the slot added, and of every other, over a root with one slot
added where the walk was missing. -/
theorem slotEntryWords_withTableSlot {st : SystemState} {root : VSpaceRoot} {l i : Nat}
    {t : SeLe4n.ObjId} (hMiss : root.slotAt? l i = none) (l' i' : Nat) :
    slotEntryWords st (root.withTableSlot l i t) l' i' =
      if l' = l ∧ i' = i then
        (match (st.getPageTable? t).map (·.base) with
         | some b => (tableDescriptorValue b, tableEntryObjectWord t)
         | none => (0, 0))
      else slotEntryWords st root l' i' := by
  unfold slotEntryWords
  rw [slotAt?_withTableSlot hMiss]
  by_cases hE : l' = l ∧ i' = i
  · rw [if_pos hE, if_pos hE]
  · rw [if_neg hE, if_neg hE]

/-- A level-1 index of a canonical address is a top-level entry's. -/
theorem indexOf_one_lt {v : SeLe4n.VAddr} (h : v.isCanonical = true) :
    PageTableSlot.indexOf 1 v < 512 := by
  simp only [SeLe4n.VAddr.isCanonical, SeLe4n.VAddr.canonicalBound, decide_eq_true_eq] at h
  unfold PageTableSlot.indexOf PageTableSlot.shift
  rw [Nat.shiftRight_eq_div_pow]
  show v.val / 2 ^ 39 < 512
  omega

/-- An entry is read at its index's nine low bits. -/
theorem entryIs_mod (t : TableEntries) (j : Nat) (d e : UInt64) :
    t.entryIs (j % 512) d e ↔ t.entryIs j d e := by
  unfold TableEntries.entryIs TableEntries.entryOffset
  rw [Nat.mod_mod]

/-- **An address space whose slots name the same tables, with the same bases,
agrees after as before.** -/
theorem entriesAgree_of_objects {st st' : SystemState} {r : VSpaceRoot} (h : r.entriesAgree st)
    (hB : ∀ x, (st'.getPageTable? x).map (·.base) = (st.getPageTable? x).map (·.base))
    (hS : ∀ s ∈ r.tables, ∀ t, st'.objects[s.table]? = some (.pageTable t) →
      st.objects[s.table]? = some (.pageTable t)) : r.entriesAgree st' := by
  intro hBase
  obtain ⟨h0, h1, h2⟩ := h hBase
  have hW : ∀ l i, slotEntryWords st' r l i = slotEntryWords st r l i :=
    fun l i => slotEntryWords_congr (fun s _ => hB s.table) l i
  refine ⟨h0, fun j hj => ?_, fun s hs hl t ht j hj => ?_⟩
  · rw [hW]; exact h1 j hj
  · rw [hW]; exact h2 s hs hl t (hS s hs t ht) j hj

/-- **The table install keeps the link agreement**: the parent's entry it writes
names the new table, the new table's entries, invalid while its record was
clear, agree with the slots beneath it, none (it installs only where the walk
was missing), and no other entry or slot changes. -/
theorem pageTableMap_preserves_tableLinkEntriesAgree {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hInv : tableLinkEntriesAgree st)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) : tableLinkEntriesAgree st' := by
  obtain ⟨table, root, level, hT, hR, hClear, hBase, hCan, hL, hT', hCase⟩ :=
    pageTableMap_objects hObjInv hRefs h
  obtain ⟨hLv, hMiss, -⟩ := missingLevel?_some hL
  obtain ⟨hTree, hTop, hTabs⟩ := hInv.1 rootId root hR hBase
  have hNe : tableId ≠ rootId := by intro e; rw [e, hR] at hT; cases hT
  have hLvB : 1 ≤ level ∧ level ≤ 3 := by omega
  have hIdx1 : level = 1 → PageTableSlot.indexOf level vaddr < 512 := by
    rintro rfl; exact indexOf_one_lt hCan
  generalize PageTableSlot.indexOf level vaddr = idx at hCase hT' hMiss hIdx1
  have hNamed : ∀ s ∈ root.tables, s.table ≠ tableId := fun s hs => hRefs.not_named hT hClear hR hs
  have hKind : ∀ (r : SeLe4n.ObjId) (R : VSpaceRoot) (s : PageTableSlot),
      st.objects[r]? = some (.vspaceRoot R) → s ∈ R.tables →
      s.table ≠ tableId ∧ s.table ≠ rootId ∧
      ∃ pt, st.objects[s.table]? = some (.pageTable pt) ∧ pt.installedIn.isSome := by
    intro r R s hr hs
    obtain ⟨pt, hpt, hi⟩ := hRefs r R s hr hs
    refine ⟨hRefs.not_named hT hClear hr hs, fun e => ?_, pt, hpt, by rw [hi]; rfl⟩
    rw [e, hR] at hpt; cases hpt
  have hZero : ∀ j, table.entries.entryIs j 0 0 := hInv.2 tableId table hT hClear
  have hNewW : ∀ (st₀ : SystemState), st₀.getPageTable? tableId = some table →
      slotEntryWords st₀ (root.withTableSlot level idx tableId) level idx =
        (tableDescriptorValue table.base, tableEntryObjectWord tableId) := by
    intro st₀ h₀
    rw [slotEntryWords_withTableSlot hMiss, if_pos ⟨rfl, rfl⟩, h₀]; rfl
  have hGT : st.getPageTable? tableId = some table :=
    (SystemState.getPageTable?_eq_some_iff _ _ _).2 hT
  have hBelowW : level < 3 → ∀ j, j < 512 →
      slotEntryWords st (root.withTableSlot level idx tableId) (level + 1) (idx * 512 + j) = (0, 0) := by
    intro hl3 j hj
    rw [slotEntryWords_withTableSlot hMiss, if_neg (by omega)]
    unfold slotEntryWords
    rw [slotAt?_below_missing hTree hMiss hLvB.1 hj]
  have hPar : 1 < level → ∃ p ∈ root.tables, p.level = level - 1 ∧ p.index = idx >>> 9 := by
    intro hl
    rcases hCase with ⟨hL1, -⟩ | ⟨-, p, hpm, hpl, hpi, -⟩
    · omega
    · exact ⟨p, hpm, hpl, hpi⟩
  have hTree' := slotsTree_withTableSlot (t := tableId) hTree hMiss hLvB hPar hIdx1
  have hMemNew : ∀ s ∈ (root.withTableSlot level idx tableId).tables,
      s ∈ root.tables ∨ s = ⟨level, idx, tableId⟩ := by
    intro s hs
    simpa [VSpaceRoot.withTableSlot] using hs
  rcases hCase with ⟨hL1, hRt, hOther⟩ | ⟨hL2, p, hpm, hpl, hpi, hp, hPNT, hPNR, P0, hP0, hP', hRt, hOther⟩
  · -- level 1: the root's top-level entry
    subst hL1
    have hI512 := hIdx1 rfl
    have hObj : ∀ x, st'.objects[x]? = st.objects[x]? ∨ x = tableId ∨ x = rootId := by
      intro x
      by_cases h1 : x = rootId
      · exact .inr (.inr h1)
      · by_cases h2 : x = tableId
        · exact .inr (.inl h2)
        · exact .inl (hOther x h1 h2)
    have hB : ∀ x, (st'.getPageTable? x).map (·.base) = (st.getPageTable? x).map (·.base) := by
      intro x
      refine getPageTable?_base_of (fun t' ht' => ?_) (fun t ht => ?_)
      · rcases hObj x with hE | rfl | rfl
        · exact ⟨t', hE ▸ ht', rfl⟩
        · rw [hT'] at ht'; cases ht'; exact ⟨table, hT, rfl⟩
        · rw [hRt] at ht'; cases ht'
      · rcases hObj x with hE | rfl | rfl
        · exact ⟨t, hE.trans ht⟩
        · exact ⟨_, hT'⟩
        · rw [hR] at ht; cases ht
    have hW : ∀ (R : VSpaceRoot) l i, slotEntryWords st' R l i = slotEntryWords st R l i :=
      fun R l i => slotEntryWords_congr (fun s _ => hB s.table) l i
    refine ⟨fun r R hr hBR => ?_, fun x t ht hI j => ?_⟩
    · by_cases hr1 : r = rootId
      · rw [hr1] at hr
        rw [hRt] at hr; cases hr
        refine ⟨by unfold VSpaceRoot.slotsTree at hTree' ⊢; exact hTree', fun j hj => ?_,
          fun s hs hl t ht j hj => ?_⟩
        · rw [hW, slotEntryWords_withTopEntry]
          by_cases hj' : j = idx
          · subst hj'
            rw [hNewW st hGT]
            exact TableEntries.writeEntry_entryIs_self _ _ _ _
          · rw [slotEntryWords_withTableSlot hMiss, if_neg (by omega)]
            rw [topEntries_withTopEntry]
            rw [TableEntries.entryIs_writeEntry_ne _ _ _ _ _ (by omega)]
            exact hTop j hj
        · rw [hW, slotEntryWords_withTopEntry]
          rcases hMemNew s hs with hs | rfl
          · obtain ⟨hn1, hn2, -⟩ := hKind rootId root s hR hs
            rw [hOther _ hn2 hn1] at ht
            rw [slotEntryWords_withTableSlot hMiss, if_neg (by have := (hTree.2.2 s hs).1; omega)]
            exact hTabs s hs hl t ht j hj
          · rw [hT'] at ht; cases ht
            rw [hBelowW hl j hj]
            exact hZero j
      · have hrT : r ≠ tableId := by intro e; rw [e, hT'] at hr; cases hr
        rw [hOther r hr1 hrT] at hr
        refine entriesAgree_of_objects (hInv.1 r R hr) hB (fun s hs t ht => ?_) hBR
        obtain ⟨hn1, hn2, -⟩ := hKind r R s hr hs
        rw [hOther _ hn2 hn1] at ht; exact ht
    · rcases hObj x with hE | rfl | rfl
      · rw [hE] at ht; exact hInv.2 x t ht hI j
      · rw [hT'] at ht; cases ht; simp [PageTableObject.installedAt, PageTableObject.installedIn] at hI
      · rw [hRt] at ht; cases ht
  · -- a deeper level: the parent table's entry
    have hObj : ∀ x, st'.objects[x]? = st.objects[x]? ∨ x = tableId ∨ x = rootId ∨ x = p.table := by
      intro x
      by_cases h1 : x = rootId
      · exact .inr (.inr (.inl h1))
      · by_cases h2 : x = tableId
        · exact .inr (.inl h2)
        · by_cases h3 : x = p.table
          · exact .inr (.inr (.inr h3))
          · exact .inl (hOther x h1 h2 h3)
    have hB : ∀ x, (st'.getPageTable? x).map (·.base) = (st.getPageTable? x).map (·.base) := by
      intro x
      refine getPageTable?_base_of (fun t' ht' => ?_) (fun t ht => ?_)
      · rcases hObj x with hE | rfl | rfl | rfl
        · exact ⟨t', hE ▸ ht', rfl⟩
        · rw [hT'] at ht'; cases ht'; exact ⟨table, hT, rfl⟩
        · rw [hRt] at ht'; cases ht'
        · rw [hP'] at ht'; cases ht'; exact ⟨P0, hP0, by cases P0; rfl⟩
      · rcases hObj x with hE | rfl | rfl | rfl
        · exact ⟨t, hE.trans ht⟩
        · exact ⟨_, hT'⟩
        · rw [hR] at ht; cases ht
        · exact ⟨_, hP'⟩
    have hW : ∀ (R : VSpaceRoot) l i, slotEntryWords st' R l i = slotEntryWords st R l i :=
      fun R l i => slotEntryWords_congr (fun s _ => hB s.table) l i
    refine ⟨fun r R hr hBR => ?_, fun x t ht hI j => ?_⟩
    · by_cases hr1 : r = rootId
      · rw [hr1] at hr
        rw [hRt] at hr; cases hr
        refine ⟨hTree', fun j hj => ?_, fun s hs hl t ht j hj => ?_⟩
        · rw [hW, slotEntryWords_withTableSlot hMiss, if_neg (by omega)]
          exact hTop j hj
        · rw [hW]
          rcases hMemNew s hs with hs | rfl
          · obtain ⟨hn1, hn2, -⟩ := hKind rootId root s hR hs
            by_cases hsp : s.table = p.table
            · have hsEq : s = p := (hRefs.unique hR hs hR hpm hsp).2
              subst hsEq
              rw [hP'] at ht; cases ht
              have hlv : s.level + 1 = level := by omega
              rw [hlv, hpi]
              by_cases hj' : j = idx % 512
              · subst hj'
                rw [shiftRight9_mul_add, hNewW st hGT, entries_withEntry, entryIs_mod]
                exact TableEntries.writeEntry_entryIs_self _ _ _ _
              · rw [slotEntryWords_withTableSlot hMiss, if_neg (by
                  rintro ⟨-, hh⟩
                  have := shiftRight9_mul_add idx
                  omega)]
                rw [entries_withEntry]
                rw [TableEntries.entryIs_writeEntry_ne _ _ _ _ _ (by omega)]
                have := hTabs s hpm (by omega) P0 hP0 j hj
                rwa [hlv, hpi] at this
            · rw [hOther _ hn2 hn1 hsp] at ht
              rw [slotEntryWords_withTableSlot hMiss, if_neg (by
                rintro ⟨hl1, hi1⟩
                apply hsp
                have hEq : s = p := hTree.1 s hs p hpm (by omega) (by
                  rw [hpi, ← hi1, mul_add_shiftRight9 _ _ hj])
                rw [hEq])]
              exact hTabs s hs hl t ht j hj
          · rw [hT'] at ht; cases ht
            rw [hBelowW hl j hj]
            exact hZero j
      · have hrT : r ≠ tableId := by intro e; rw [e, hT'] at hr; cases hr
        have hrP : r ≠ p.table := by intro e; rw [e, hP'] at hr; cases hr
        rw [hOther r hr1 hrT hrP] at hr
        refine entriesAgree_of_objects (hInv.1 r R hr) hB (fun s hs t ht => ?_) hBR
        obtain ⟨hn1, hn2, -⟩ := hKind r R s hr hs
        have hn3 : s.table ≠ p.table := fun e => hr1 (hRefs.unique hr hs hR hpm e).1
        rw [hOther _ hn2 hn1 hn3] at ht; exact ht
    · rcases hObj x with hE | rfl | rfl | rfl
      · rw [hE] at ht; exact hInv.2 x t ht hI j
      · rw [hT'] at ht; cases ht; simp [PageTableObject.installedAt, PageTableObject.installedIn] at hI
      · rw [hRt] at ht; cases ht
      · rw [hP'] at ht; cases ht
        obtain ⟨-, -, pt, hpt, hsome⟩ := hKind rootId root p hR hpm
        rw [hP0] at hpt; cases hpt
        exfalso
        rw [installedIn_withEntry] at hI
        rw [hI] at hsome; cases hsome

/-! ## The table install: the leaves -/

/-- The level-3 index of the page at page number `k` is `k`'s upper bits. -/
theorem indexOf_three_leafPageVAddr (k : Nat) :
    PageTableSlot.indexOf 3 (leafPageVAddr k) = k >>> 9 := by
  show (k <<< 12) >>> (12 + 9) = k >>> 9
  rw [Nat.shiftRight_add, Nat.shiftLeft_shiftRight]

/-- **A step that keeps every root and every leaf table a root's slot names
keeps the leaf agreement.** -/
theorem leafEntriesAgree_of_rootsKept {st st' : SystemState} (h : leafEntriesAgree st)
    (hR : ∀ (id : SeLe4n.ObjId) (r : VSpaceRoot), st'.objects[id]? = some (.vspaceRoot r) →
      st.objects[id]? = some (.vspaceRoot r))
    (hS : ∀ (id : SeLe4n.ObjId) (r : VSpaceRoot) (s : PageTableSlot),
      st.objects[id]? = some (.vspaceRoot r) → s ∈ r.tables → s.level = 3 →
      st'.objects[s.table]? = st.objects[s.table]?) :
    leafEntriesAgree st' := fun id r hr =>
  leavesAgree_of_tablesKept (h id r (hR id r hr))
    (fun s hs hl t' ht' => by rw [← hS id r s (hR id r hr) hs hl]; exact ht')

/-- **A table install keeps the leaf agreement**: the root gains one slot and
no translation, the new table's entries, invalid while its record was clear,
agree with the translations beneath it, none (with every translation covered,
`mappingsCovered`, none sits beneath a missing level), and every leaf table a
root held is as it was. -/
theorem leafEntriesAgree_install {st st' : SystemState} {tableId rootId : SeLe4n.ObjId}
    {root R0 : VSpaceRoot} {table t' : PageTableObject} {l idx : Nat}
    (hCov : mappingsCovered st) (hLeaf : leafEntriesAgree st)
    (hR : st.objects[rootId]? = some (.vspaceRoot root))
    (hZero : ∀ j, table.entries.entryIs j 0 0) (hMiss : root.slotAt? l idx = none)
    (hRt : st'.objects[rootId]? = some (.vspaceRoot R0))
    (hR0 : R0.tables = (root.withTableSlot l idx tableId).tables)
    (hRB : R0.tableBase = root.tableBase) (hRM : R0.mappings = root.mappings)
    (hRE : R0.mappingEpochs = root.mappingEpochs)
    (hT' : st'.objects[tableId]? = some (.pageTable t')) (hTE : t'.entries = table.entries)
    (hRoots : ∀ (x : SeLe4n.ObjId) (X : VSpaceRoot), x ≠ rootId →
      st'.objects[x]? = some (.vspaceRoot X) → st.objects[x]? = some (.vspaceRoot X))
    (hKeep : ∀ (x : SeLe4n.ObjId) (X : VSpaceRoot) (s : PageTableSlot),
      st.objects[x]? = some (.vspaceRoot X) → s ∈ X.tables → s.level = 3 →
      st'.objects[s.table]? = st.objects[s.table]?) :
    leafEntriesAgree st' := by
  intro rid R hr
  by_cases hr1 : rid = rootId
  · subst hr1
    rw [hRt] at hr; cases hr
    intro hB
    obtain ⟨hAl, hEp, hL⟩ := hLeaf rid root hR (hRB ▸ hB)
    refine ⟨fun v e hv => hAl v e (hRM ▸ hv), fun v n hv => hRM ▸ hEp v n (hRE ▸ hv),
      fun s hs hl t ht j hj => ?_⟩
    rw [hR0] at hs
    simp only [VSpaceRoot.withTableSlot, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · rw [mappingDescriptorWord_congr (r := root) (by rw [hRM]),
        mappingEpochWord_congr (r := root) (by rw [hRE])]
      rw [hKeep rid root s hR hs hl] at ht
      exact hL s hs hl t ht j hj
    · rw [hT'] at ht; cases ht
      rw [hTE]
      have hNone : R0.mappings[leafPageVAddr (idx * 512 + j)]? = none := by
        cases hm : R0.mappings[leafPageVAddr (idx * 512 + j)]? with
        | none => rfl
        | some e =>
          exfalso
          rw [hRM] at hm
          have hW := hCov rid root hR (hRB ▸ hB) _ e hm
          obtain ⟨s, hs, hsl, hsi⟩ := (walkComplete_iff root _).1 hW 3 (by decide)
          rw [indexOf_three_leafPageVAddr, mul_add_shiftRight9 _ _ hj] at hsi
          have hl3 : l = 3 := hl
          rw [hl3] at hMiss
          have := (slotAt?_isSome_iff root 3 idx).2 ⟨s, hs, hsl, hsi⟩
          rw [hMiss] at this; cases this
      have hW := leafWords_of_unmapped (r := R0) (fun w n hw => hRM ▸ hEp w n (hRE ▸ hw)) hNone
      rw [hW.1, hW.2]
      exact hZero j
  · exact leavesAgree_of_tablesKept (hLeaf rid R (hRoots rid R hr1 hr))
      (fun s hs hl u hu => by rw [← hKeep rid R s (hRoots rid R hr1 hr) hs hl]; exact hu)

/-- **The table install keeps the leaf agreement.** -/
theorem pageTableMap_preserves_leafEntriesAgree {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hLink : tableLinkEntriesAgree st) (hCov : mappingsCovered st)
    (hLeaf : leafEntriesAgree st)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) : leafEntriesAgree st' := by
  obtain ⟨table, root, level, hT, hR, hClear, -, -, hL, hT', hCase⟩ :=
    pageTableMap_objects hObjInv hRefs h
  obtain ⟨hLv, hMiss, -⟩ := missingLevel?_some hL
  have hZero : ∀ j, table.entries.entryIs j 0 0 := hLink.2 tableId table hT hClear
  have hNamed : ∀ (x : SeLe4n.ObjId) (X : VSpaceRoot) (s : PageTableSlot),
      st.objects[x]? = some (.vspaceRoot X) → s ∈ X.tables →
      s.table ≠ tableId ∧ s.table ≠ rootId := by
    intro x X s hx hs
    obtain ⟨pt, hpt, -⟩ := hRefs x X s hx hs
    exact ⟨hRefs.not_named hT hClear hx hs, fun e => by rw [e, hR] at hpt; cases hpt⟩
  have hTE : (table.installedAt rootId level (PageTableSlot.indexOf level vaddr)).entries =
      table.entries := rfl
  rcases hCase with ⟨-, hRt, hOther⟩ | ⟨-, p, hpm, hpl, -, -, -, -, P0, -, hP', hRt, hOther⟩
  · refine leafEntriesAgree_install hCov hLeaf hR hZero hMiss hRt
      (by rw [tables_withTopEntry]) (by cases root; rfl) (by cases root; rfl) (by cases root; rfl) hT' hTE (fun x X hx hX => ?_) (fun x X s hx hs _ => ?_)
    · have hxT : x ≠ tableId := fun e => by rw [e, hT'] at hX; cases hX
      rw [← hOther x hx hxT]; exact hX
    · exact hOther _ (hNamed x X s hx hs).2 (hNamed x X s hx hs).1
  · refine leafEntriesAgree_install hCov hLeaf hR hZero hMiss hRt rfl rfl rfl rfl hT' hTE
      (fun x X hx hX => ?_) (fun x X s hx hs hl => ?_)
    · have hxT : x ≠ tableId := fun e => by rw [e, hT'] at hX; cases hX
      have hxP : x ≠ p.table := fun e => by rw [e, hP'] at hX; cases hX
      rw [← hOther x hx hxT hxP]; exact hX
    · refine hOther _ (hNamed x X s hx hs).2 (hNamed x X s hx hs).1 fun e => ?_
      have := (hRefs.unique hx hs hR hpm e).2
      subst this
      omega

/-- **The table install keeps the agreement**: the links above the leaves
(`pageTableMap_preserves_tableLinkEntriesAgree`) and the leaves
(`pageTableMap_preserves_leafEntriesAgree`), where every translation has its
tables (`mappingsCovered`). -/
theorem pageTableMap_preserves_tableEntriesAgree {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hCov : mappingsCovered st) (hInv : tableEntriesAgree st)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) : tableEntriesAgree st' :=
  ⟨pageTableMap_preserves_tableLinkEntriesAgree hObjInv hRefs hInv.1 h,
    pageTableMap_preserves_leafEntriesAgree hObjInv hRefs hInv.1 hCov hInv.2 h⟩

/-! ## The table removal -/

/-- The table the loop reads, with the slot it reads it from. -/
theorem slotTableIn_spec {l i : Nat} :
    ∀ {ts : List PageTableSlot}, VSpaceRoot.slotPresentIn l i ts = true →
      ∃ s ∈ ts, s.level = l ∧ s.index = i ∧ s.table = VSpaceRoot.slotTableIn l i ts
  | [], h => by cases h
  | s :: rest, h => by
    simp only [VSpaceRoot.slotPresentIn, VSpaceRoot.slotTableIn, Bool.or_eq_true] at h ⊢
    by_cases hs : (s.level == l && s.index == i) = true
    · have hs' := hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs'
      exact ⟨s, List.mem_cons_self .., hs'.1, hs'.2, by rw [if_pos hs]⟩
    · rw [if_neg hs]
      obtain ⟨s', hm, h1, h2, he⟩ := slotTableIn_spec (h.resolve_left hs)
      exact ⟨s', List.mem_cons_of_mem _ hm, h1, h2, he⟩

/-- A slot the list holds makes the loop find one at its level and index. -/
theorem slotPresentIn_of_mem {l i : Nat} {ts : List PageTableSlot} {s : PageTableSlot}
    (hs : s ∈ ts) (hl : s.level = l) (hi : s.index = i) :
    VSpaceRoot.slotPresentIn l i ts = true := by
  induction ts with
  | nil => cases hs
  | cons t rest ih =>
    simp only [VSpaceRoot.slotPresentIn, Bool.or_eq_true]
    rcases List.mem_cons.1 hs with rfl | hm
    · left; simp [hl, hi]
    · right; exact ih hm

/-- **The parent the entry write reads, with its level and index.** -/
theorem parentSlotTable_spec {st : SystemState} {rootId : SeLe4n.ObjId} {level index : Nat}
    (h : parentSlotPresent st rootId level index = true) :
    ∃ root s, st.objects[rootId]? = some (.vspaceRoot root) ∧ s ∈ root.tables ∧
      s.level = level - 1 ∧ s.index = index >>> 9 ∧
      s.table = parentSlotTable st rootId level index := by
  unfold parentSlotPresent at h
  unfold parentSlotTable
  cases hR : st.getVSpaceRoot? rootId with
  | none => rw [hR] at h; cases h
  | some root =>
    rw [hR] at h
    obtain ⟨s, hm, h1, h2, he⟩ := slotTableIn_spec h
    exact ⟨root, s, (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).1 hR, hm, h1, h2, he⟩

theorem mem_withoutSubtree {root : VSpaceRoot} {inst : PageTableInstall} {t : SeLe4n.ObjId}
    {s : PageTableSlot} :
    s ∈ (root.withoutSubtree inst t).tables ↔
      s ∈ root.tables ∧ s ≠ inst.slotFor t ∧ inst.coversSlot s = false := by
  simp [VSpaceRoot.withoutSubtree, VSpaceRoot.withoutTablesBeneath, List.mem_filter]

theorem tableBase_withoutSubtree (root : VSpaceRoot) (inst : PageTableInstall) (t : SeLe4n.ObjId) :
    (root.withoutSubtree inst t).tableBase = root.tableBase := by
  simp [VSpaceRoot.withoutSubtree, VSpaceRoot.withoutTablesBeneath]

theorem tableBase_withTopEntry (r : VSpaceRoot) (j : Nat) (d e : UInt64) :
    (r.withTopEntry j d e).tableBase = r.tableBase := by cases r; rfl

theorem base_withEntry (t : PageTableObject) (j : Nat) (d e : UInt64) :
    (t.withEntry j d e).base = t.base := by
  unfold PageTableObject.withEntry; dsimp only

/-- A search over a filtered list that keeps every slot the search could find. -/
theorem find?_filter_of {p q : PageTableSlot → Bool} :
    ∀ {l : List PageTableSlot}, (∀ x ∈ l, p x = true → q x = true) →
      (l.filter q).find? p = l.find? p
  | [], _ => rfl
  | a :: rest, h => by
    have ih := find?_filter_of (l := rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hq : q a = true
    · rw [List.filter_cons_of_pos hq, List.find?_cons, List.find?_cons, ih]
    · rw [List.filter_cons_of_neg hq, ih, List.find?_cons]
      have hp : p a = false := by
        cases hpa : p a
        · rfl
        · exact absurd (h a (List.mem_cons_self ..) hpa) hq
      rw [hp]

/-- **A child position the removal takes away has its parent taken away, or
its parent is the removed slot itself.** -/
theorem covers_child {inst : PageTableInstall} {l i j : Nat} (hj : j < 512)
    (h1 : inst.level < l + 1) (h2 : (i * 512 + j) >>> (9 * (l + 1 - inst.level)) = inst.index) :
    (l = inst.level ∧ i = inst.index) ∨ (inst.level < l ∧ i >>> (9 * (l - inst.level)) = inst.index) := by
  by_cases hl : l = inst.level
  · rw [hl, show 9 * (inst.level + 1 - inst.level) = 9 by omega, mul_add_shiftRight9 _ _ hj] at h2
    exact .inl ⟨hl, h2⟩
  · rw [show 9 * (l + 1 - inst.level) = 9 + 9 * (l - inst.level) by omega, Nat.shiftRight_add,
      mul_add_shiftRight9 _ _ hj] at h2
    exact .inr ⟨by omega, h2⟩

/-- The words at a position the removal leaves alone are as they were. -/
theorem slotEntryWords_withoutSubtree_kept {st : SystemState} {root : VSpaceRoot}
    {inst : PageTableInstall} {t : SeLe4n.ObjId} {l i : Nat}
    (hPos : ¬ (l = inst.level ∧ i = inst.index))
    (hCov : ¬ (inst.level < l ∧ i >>> (9 * (l - inst.level)) = inst.index)) :
    slotEntryWords st (root.withoutSubtree inst t) l i = slotEntryWords st root l i := by
  unfold slotEntryWords
  have : (root.withoutSubtree inst t).slotAt? l i = root.slotAt? l i := by
    unfold VSpaceRoot.slotAt?
    show (root.tables.filter _).find? _ = _
    refine find?_filter_of fun x _ hx => ?_
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    refine ⟨fun e => hPos ?_, ?_⟩
    · rw [e]; exact ⟨rfl, rfl⟩
    · unfold PageTableInstall.coversSlot
      cases hc : (inst.level < x.level && x.index >>> (9 * (x.level - inst.level)) == inst.index)
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        exact absurd hc hCov
  rw [this]

/-- The words at a slot the removal takes away are zero. -/
theorem slotEntryWords_withoutSubtree_removed {st : SystemState} {root : VSpaceRoot}
    (hT : root.slotsTree) {inst : PageTableInstall} {t : SeLe4n.ObjId} {x : PageTableSlot}
    (hx : x ∈ root.tables) (hRem : x = inst.slotFor t ∨ inst.coversSlot x = true) :
    slotEntryWords st (root.withoutSubtree inst t) x.level x.index = (0, 0) := by
  unfold slotEntryWords
  cases hS : (root.withoutSubtree inst t).slotAt? x.level x.index with
  | none => rfl
  | some y =>
    obtain ⟨hy, h1, h2⟩ := slotAt?_some hS
    obtain ⟨hy', hyn, hyc⟩ := mem_withoutSubtree.1 hy
    have hxy := hT.1 y hy' x hx h1 h2
    subst hxy
    rcases hRem with e | e
    · exact absurd e hyn
    · rw [hyc] at e; cases e

/-- **What the live table removal leaves in the object table**: the table
uninstalled with its entries cleared; the root without the subtree and, for a
level-1 slot, its top-level entry cleared; for a deeper slot, the parent table
the root holds with its entry cleared; every other object as it was. -/
theorem pageTableUnmap_objects_live {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st) {table : PageTableObject}
    {inst : PageTableInstall} {root : VSpaceRoot}
    (hT : st.objects[tableId]? = some (.pageTable table)) (hI : table.installedIn = some inst)
    (hR : st.objects[inst.root]? = some (.vspaceRoot root))
    (hLive : root.tables.contains (inst.slotFor tableId) = true)
    (h : pageTableUnmap tableId st = .ok ((), st')) :
    st'.objects[tableId]? = some (.pageTable table.uninstalled) ∧
    ((inst.level ≤ 1 ∧
      st'.objects[inst.root]? = some (.vspaceRoot
        ((root.withoutSubtree inst tableId).withTopEntry inst.index 0 0)) ∧
      ∀ k, k ≠ inst.root → k ≠ tableId → st'.objects[k]? = st.objects[k]?) ∨
     (1 < inst.level ∧
      st'.objects[inst.root]? = some (.vspaceRoot (root.withoutSubtree inst tableId)) ∧
      ((∃ p ∈ root.tables, p.level = inst.level - 1 ∧ p.index = inst.index >>> 9 ∧
          p.table ≠ tableId ∧ p.table ≠ inst.root ∧ ∃ P0,
          st.objects[p.table]? = some (.pageTable P0) ∧
          st'.objects[p.table]? = some (.pageTable (P0.withEntry inst.index 0 0)) ∧
          ∀ k, k ≠ inst.root → k ≠ tableId → k ≠ p.table → st'.objects[k]? = st.objects[k]?) ∨
       ((∀ p ∈ (root.withoutSubtree inst tableId).tables,
          ¬ (p.level = inst.level - 1 ∧ p.index = inst.index >>> 9)) ∧
        ∀ k, k ≠ inst.root → k ≠ tableId → st'.objects[k]? = st.objects[k]?)))) := by
  have hNe : inst.root ≠ tableId := fun e => by rw [e, hT] at hR; cases hR
  unfold pageTableUnmap at h
  rw [(SystemState.getPageTable?_eq_some_iff _ _ _).2 hT] at h
  dsimp only at h
  rw [hI] at h
  dsimp only at h
  rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hR] at h
  dsimp only at h
  rw [if_pos hLive] at h
  cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
  | error e => rw [hS1] at h; cases h
  | ok p1 => ?_
  obtain ⟨⟨⟩, st1⟩ := p1
  rw [hS1] at h
  dsimp only at h
  split at h
  · cases h
  next st2 hS2 =>
  have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hS1
  have hID : (performDetachWrites st1 root inst tableId).objects.invExt := by
    rw [performDetachWrites_objects]; exact hI1
  have hI2 := storeObject_preserves_objects_invExt _ _ _ _ hID hS2
  have hR2 : st2.objects[inst.root]? = some (.vspaceRoot (root.withoutSubtree inst tableId)) :=
    storeObject_objects_eq _ _ _ _ hID hS2
  have hAt2 : ∀ k, k ≠ inst.root → k ≠ tableId → st2.objects[k]? = st.objects[k]? :=
    fun k h1 h2 => by
      rw [storeObject_objects_ne _ _ _ _ _ h1 hID hS2, performDetachWrites_objects,
        storeObject_objects_ne _ _ _ _ _ h2 hObjInv hS1]
  have hT2 : st2.objects[tableId]? = some (.pageTable table.uninstalled) := by
    rw [storeObject_objects_ne _ _ _ _ _ (Ne.symm hNe) hID hS2, performDetachWrites_objects]
    exact storeObject_objects_eq _ _ _ _ hObjInv hS1
  have hG2 := (SystemState.getVSpaceRoot?_eq_some_iff st2 inst.root _).2 hR2
  unfold writeSlotEntry at h
  by_cases hL1 : inst.level ≤ 1
  · rw [if_pos hL1, hG2] at h
    dsimp only at h
    refine ⟨by rw [storeObject_objects_ne _ _ _ _ _ (Ne.symm hNe) hI2 h]; exact hT2,
      .inl ⟨hL1, storeObject_objects_eq _ _ _ _ hI2 h, fun k h1 h2 => ?_⟩⟩
    rw [storeObject_objects_ne _ _ _ _ _ h1 hI2 h, hAt2 k h1 h2]
  · rw [if_neg hL1] at h
    by_cases hP : parentSlotPresent st2 inst.root inst.level inst.index = true
    · rw [if_pos hP] at h
      obtain ⟨r2, s, hr2, hm, hsl, hsi, he⟩ := parentSlotTable_spec hP
      rw [hR2] at hr2; cases hr2
      have hm' := mem_withoutSubtree.1 hm
      obtain ⟨P0, hP0, -⟩ := hRefs inst.root root s hR hm'.1
      have hsT : s.table ≠ tableId := fun e => hm'.2.1 (hRefs.named_is_record hT hI hR hm'.1 e).2
      have hsR : s.table ≠ inst.root := fun e => by rw [e, hR] at hP0; cases hP0
      have hP2 : st2.objects[s.table]? = some (.pageTable P0) := by rw [hAt2 _ hsR hsT]; exact hP0
      rw [← he, (SystemState.getPageTable?_eq_some_iff st2 _ _).2 hP2] at h
      dsimp only at h
      refine ⟨by rw [storeObject_objects_ne _ _ _ _ _ (Ne.symm hsT) hI2 h]; exact hT2,
        .inr ⟨by omega, by rw [storeObject_objects_ne _ _ _ _ _ (Ne.symm hsR) hI2 h]; exact hR2,
          .inl ⟨s, hm'.1, hsl, hsi, hsT, hsR, P0, hP0, storeObject_objects_eq _ _ _ _ hI2 h,
            fun k h1 h2 h3 => ?_⟩⟩⟩
      rw [storeObject_objects_ne _ _ _ _ _ h3 hI2 h, hAt2 k h1 h2]
    · rw [if_neg hP] at h
      cases h
      refine ⟨hT2, .inr ⟨by omega, hR2, .inr ⟨fun p hp ⟨h1, h2⟩ => hP ?_, hAt2⟩⟩⟩
      unfold parentSlotPresent
      rw [hG2]
      exact slotPresentIn_of_mem hp h1 h2

/-- **Uninstalling a table no address space names keeps the link agreement**: its
record is cleared with its entries, and no slot reads it. -/
theorem tableLinkEntriesAgree_of_uninstall {st st' : SystemState} {tableId : SeLe4n.ObjId}
    {table : PageTableObject} (hInv : tableLinkEntriesAgree st)
    (hT : st.objects[tableId]? = some (.pageTable table))
    (hNamed : ∀ (r : SeLe4n.ObjId) (R : VSpaceRoot) (s : PageTableSlot),
      st.objects[r]? = some (.vspaceRoot R) → s ∈ R.tables → s.table ≠ tableId)
    (hT' : st'.objects[tableId]? = some (.pageTable table.uninstalled))
    (hOther : ∀ k, k ≠ tableId → st'.objects[k]? = st.objects[k]?) : tableLinkEntriesAgree st' := by
  have hB : ∀ x, (st'.getPageTable? x).map (·.base) = (st.getPageTable? x).map (·.base) := by
    intro x
    refine getPageTable?_base_of (fun t' ht' => ?_) (fun t ht => ?_)
    · by_cases hx : x = tableId
      · rw [hx, hT'] at ht'; cases ht'
        exact ⟨table, by rw [hx]; exact hT, PageTableObject.base_uninstalled _⟩
      · exact ⟨t', by rw [← hOther x hx]; exact ht', rfl⟩
    · by_cases hx : x = tableId
      · rw [hx]; exact ⟨_, hT'⟩
      · exact ⟨t, by rw [hOther x hx]; exact ht⟩
  refine ⟨fun r R hr => ?_, fun x t ht hI j => ?_⟩
  · have hrT : r ≠ tableId := by intro e; rw [e, hT'] at hr; cases hr
    rw [hOther r hrT] at hr
    exact entriesAgree_of_objects (hInv.1 r R hr) hB (fun s hs t ht => by
      rw [hOther _ (hNamed r R s hr hs)] at ht; exact ht)
  · by_cases hx : x = tableId
    · rw [hx, hT'] at ht; cases ht
      rw [PageTableObject.entries_uninstalled]; exact TableEntries.clearAll_entryIs _ _
    · rw [hOther x hx] at ht; exact hInv.2 x t ht hI j

/-- **The removal keeps the tree**: a slot it keeps keeps its parent, since the
child of a slot it takes away is taken away too. -/
theorem slotsTree_withoutSubtree {root : VSpaceRoot} {inst : PageTableInstall}
    {t : SeLe4n.ObjId} (hT : root.slotsTree) : (root.withoutSubtree inst t).slotsTree := by
  refine ⟨fun s₁ h₁ s₂ h₂ hl hi =>
      hT.1 s₁ (mem_withoutSubtree.1 h₁).1 s₂ (mem_withoutSubtree.1 h₂).1 hl hi,
    fun s hs hl => ?_, fun s hs => hT.2.2 s (mem_withoutSubtree.1 hs).1⟩
  obtain ⟨hs0, -, hsc⟩ := mem_withoutSubtree.1 hs
  obtain ⟨p, hp, hpl, hpi⟩ := hT.2.1 s hs0 hl
  refine ⟨p, mem_withoutSubtree.2 ⟨hp, fun e => ?_, ?_⟩, hpl, hpi⟩
  · have hl' : p.level = inst.level := by rw [e]; rfl
    have hi' : p.index = inst.index := by rw [e]; rfl
    have hc : inst.coversSlot s = true := by
      unfold PageTableInstall.coversSlot
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨by omega, ?_⟩
      rw [show s.level - inst.level = 1 by omega, Nat.mul_one, ← hi', hpi]
    rw [hsc] at hc; cases hc
  · cases hc : inst.coversSlot p
    · rfl
    · exfalso
      unfold PageTableInstall.coversSlot at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have hc' : inst.coversSlot s = true := by
        unfold PageTableInstall.coversSlot
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨by omega, ?_⟩
        rw [show 9 * (s.level - inst.level) = 9 + 9 * (p.level - inst.level) by omega,
          Nat.shiftRight_add, ← hpi]
        exact hc.2
      rw [hsc] at hc'; cases hc'

/-- **The words a kept table's entry reads are as they were**, unless the entry
is the removed slot's own. -/
theorem slotEntryWords_child_kept {st : SystemState} {root : VSpaceRoot}
    {inst : PageTableInstall} {t : SeLe4n.ObjId} (hT : root.slotsTree)
    (hInst : inst.slotFor t ∈ root.tables) {s : PageTableSlot}
    (hs : s ∈ (root.withoutSubtree inst t).tables) {j : Nat} (hj : j < 512)
    (hNotPar : ¬ (s.level + 1 = inst.level ∧ s.index * 512 + j = inst.index)) :
    slotEntryWords st (root.withoutSubtree inst t) (s.level + 1) (s.index * 512 + j) =
      slotEntryWords st root (s.level + 1) (s.index * 512 + j) := by
  obtain ⟨hs0, hsn, hsc⟩ := mem_withoutSubtree.1 hs
  refine slotEntryWords_withoutSubtree_kept hNotPar fun ⟨h1, h2⟩ => ?_
  rcases covers_child hj h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact hsn (hT.1 s hs0 _ hInst e1 e2)
  · have hc : inst.coversSlot s = true := by
      unfold PageTableInstall.coversSlot
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨e1, e2⟩
    rw [hsc] at hc; cases hc

/-- **The table removal keeps the link agreement**: the parent entry it clears names
the slot it removes, the removed table's entries are cleared with its record,
every slot it removes beneath reads zero and is read by no entry it keeps, and
nothing else changes.  A stale record's removal, and one whose root is gone,
uninstall a table no address space names. -/
theorem pageTableUnmap_preserves_tableLinkEntriesAgree {tableId : SeLe4n.ObjId}
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hInv : tableLinkEntriesAgree st) (h : pageTableUnmap tableId st = .ok ((), st')) :
    tableLinkEntriesAgree st' := by
  cases hT : st.getPageTable? tableId with
  | none => unfold pageTableUnmap at h; rw [hT] at h; cases h
  | some table =>
  have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
  cases hI : table.installedIn with
  | none =>
    unfold pageTableUnmap at h; rw [hT] at h; dsimp only at h; rw [hI] at h; cases h; exact hInv
  | some inst =>
  have hU : ∀ s', (∀ (r : SeLe4n.ObjId) (R : VSpaceRoot) (s : PageTableSlot),
      st.objects[r]? = some (.vspaceRoot R) → s ∈ R.tables → s.table ≠ tableId) →
      storeObject tableId (.pageTable table.uninstalled)
        (recordPhysicalWrites st [.zeroPage table.base]) = .ok ((), s') →
      tableLinkEntriesAgree s' := by
    intro s' hN hS
    have hIR : (recordPhysicalWrites st [.zeroPage table.base]).objects.invExt := by
      rw [recordPhysicalWrites_objects]; exact hObjInv
    exact tableLinkEntriesAgree_of_uninstall hInv hTo hN (storeObject_objects_eq _ _ _ _ hIR hS)
      (fun k hk => by rw [storeObject_objects_ne _ _ _ _ _ hk hIR hS, recordPhysicalWrites_objects])
  cases hR : st.getVSpaceRoot? inst.root with
  | none =>
    unfold pageTableUnmap at h; rw [hT] at h; dsimp only at h; rw [hI] at h; dsimp only at h
    rw [hR] at h; dsimp only at h
    refine hU _ (fun r R s hr hs e => ?_) h
    obtain ⟨rfl, -⟩ := hRefs.named_is_record hTo hI hr hs e
    rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr] at hR; cases hR
  | some root =>
  have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
  by_cases hLive : root.tables.contains (inst.slotFor tableId) = true
  case neg =>
    unfold pageTableUnmap at h; rw [hT] at h; dsimp only at h; rw [hI] at h; dsimp only at h
    rw [hR] at h; dsimp only at h; rw [if_neg hLive] at h
    refine hU _ (fun r R s hr hs e => ?_) h
    obtain ⟨rfl, hsEq⟩ := hRefs.named_is_record hTo hI hr hs e
    rw [hRo] at hr; cases hr
    apply hLive; rw [← hsEq]; simpa using hs
  have hInstMem : inst.slotFor tableId ∈ root.tables := by simpa using hLive
  obtain ⟨hT', hCase⟩ := pageTableUnmap_objects_live hObjInv hRefs hTo hI hRo hLive h
  -- what every case shares
  have hNe : inst.root ≠ tableId := fun e => by rw [e, hTo] at hRo; cases hRo
  have hKeptT : ∀ s ∈ (root.withoutSubtree inst tableId).tables, s.table ≠ tableId :=
    fun s hs e => (mem_withoutSubtree.1 hs).2.1
      (hRefs.named_is_record hTo hI hRo (mem_withoutSubtree.1 hs).1 e).2
  have hTab : ∀ (r : SeLe4n.ObjId) (R : VSpaceRoot) (s : PageTableSlot),
      st.objects[r]? = some (.vspaceRoot R) → s ∈ R.tables →
      s.table ≠ inst.root ∧ ∃ pt, st.objects[s.table]? = some (.pageTable pt) ∧
        pt.installedIn.isSome = true := by
    intro r R s hr hs
    obtain ⟨pt, hpt, hpi⟩ := hRefs r R s hr hs
    exact ⟨(fun e => by rw [e, hRo] at hpt; cases hpt), pt, hpt, by rw [hpi]; rfl⟩
  have hOtherT : ∀ (r : SeLe4n.ObjId) (R : VSpaceRoot) (s : PageTableSlot),
      st.objects[r]? = some (.vspaceRoot R) → r ≠ inst.root → s ∈ R.tables → s.table ≠ tableId :=
    fun r R s hr hne hs e => hne (hRefs.named_is_record hTo hI hr hs e).1
  rcases hCase with ⟨hL1, hRt, hOther⟩ | ⟨hL2, hRt, ⟨p, hpm, hpl, hpi, hPT, hPR, P0, hP0, hP', hOther⟩ |
      ⟨hAbsent, hOther⟩⟩
  · -- a level-1 slot: the root's top-level entry
    have hB : ∀ x, (st'.getPageTable? x).map (·.base) = (st.getPageTable? x).map (·.base) := by
      intro x
      refine getPageTable?_base_of (fun t' ht' => ?_) (fun t ht => ?_)
      · by_cases h1 : x = inst.root
        · rw [h1, hRt] at ht'; cases ht'
        · by_cases h2 : x = tableId
          · rw [h2, hT'] at ht'; cases ht'
            exact ⟨table, by rw [h2]; exact hTo, PageTableObject.base_uninstalled _⟩
          · exact ⟨t', by rw [← hOther x h1 h2]; exact ht', rfl⟩
      · by_cases h1 : x = inst.root
        · rw [h1, hRo] at ht; cases ht
        · by_cases h2 : x = tableId
          · rw [h2]; exact ⟨_, hT'⟩
          · exact ⟨t, by rw [hOther x h1 h2]; exact ht⟩
    have hW : ∀ (R : VSpaceRoot) l i, slotEntryWords st' R l i = slotEntryWords st R l i :=
      fun R l i => slotEntryWords_congr (fun s _ => hB s.table) l i
    refine ⟨fun r R hr hBR => ?_, fun x t ht hIx j => ?_⟩
    · by_cases hr1 : r = inst.root
      · rw [hr1, hRt] at hr; cases hr
        have hBase : root.tableBase.isSome = true := by
          rw [tableBase_withTopEntry, tableBase_withoutSubtree] at hBR; exact hBR
        obtain ⟨hTree, hTop, hTabs⟩ := hInv.1 _ root hRo hBase
        obtain ⟨hIL1, -, hIL3⟩ := hTree.2.2 _ hInstMem
        have hLv : inst.level = 1 := by
          have : (inst.slotFor tableId).level = inst.level := rfl
          omega
        have hIdx : inst.index < 512 := hIL3 hLv
        refine ⟨by unfold VSpaceRoot.slotsTree; rw [tables_withTopEntry]
                   exact slotsTree_withoutSubtree hTree, fun j hj => ?_, fun s hs hl t ht j hj => ?_⟩
        · rw [hW, topEntries_withTopEntry, slotEntryWords_withTopEntry]
          by_cases hj' : j = inst.index
          · have hz := slotEntryWords_withoutSubtree_removed (st := st) hTree hInstMem (.inl rfl)
            simp only [PageTableInstall.slotFor] at hz
            rw [hLv] at hz
            rw [hj', hz]
            exact TableEntries.writeEntry_entryIs_self _ _ _ _
          · rw [slotEntryWords_withoutSubtree_kept (fun hc => hj' hc.2)
              (fun hc => by have := hc.1; omega),
              TableEntries.entryIs_writeEntry_ne _ _ _ _ _ (by omega)]
            exact hTop j hj
        · rw [tables_withTopEntry] at hs
          have hs0 := (mem_withoutSubtree.1 hs).1
          obtain ⟨hsR, -⟩ := hTab _ root s hRo hs0
          rw [hOther _ hsR (hKeptT s hs)] at ht
          rw [hW, slotEntryWords_withTopEntry,
            slotEntryWords_child_kept hTree hInstMem hs hj (fun hc => by
              have := (hTree.2.2 s hs0).1; omega)]
          exact hTabs s hs0 hl t ht j hj
      · have hrT : r ≠ tableId := by intro e; rw [e, hT'] at hr; cases hr
        rw [hOther r hr1 hrT] at hr
        refine entriesAgree_of_objects (hInv.1 r R hr) hB (fun s hs t ht => ?_) hBR
        rw [hOther _ (hTab r R s hr hs).1 (hOtherT r R s hr hr1 hs)] at ht; exact ht
    · by_cases h1 : x = inst.root
      · rw [h1, hRt] at ht; cases ht
      · by_cases h2 : x = tableId
        · rw [h2, hT'] at ht; cases ht
          rw [PageTableObject.entries_uninstalled]; exact TableEntries.clearAll_entryIs _ _
        · rw [hOther x h1 h2] at ht; exact hInv.2 x t ht hIx j
  · -- a deeper slot: the parent table's entry
    have hB : ∀ x, (st'.getPageTable? x).map (·.base) = (st.getPageTable? x).map (·.base) := by
      intro x
      refine getPageTable?_base_of (fun t' ht' => ?_) (fun t ht => ?_)
      · by_cases h1 : x = inst.root
        · rw [h1, hRt] at ht'; cases ht'
        · by_cases h2 : x = tableId
          · rw [h2, hT'] at ht'; cases ht'
            exact ⟨table, by rw [h2]; exact hTo, PageTableObject.base_uninstalled _⟩
          · by_cases h3 : x = p.table
            · rw [h3, hP'] at ht'; cases ht'
              exact ⟨P0, by rw [h3]; exact hP0, base_withEntry _ _ _ _⟩
            · exact ⟨t', by rw [← hOther x h1 h2 h3]; exact ht', rfl⟩
      · by_cases h1 : x = inst.root
        · rw [h1, hRo] at ht; cases ht
        · by_cases h2 : x = tableId
          · rw [h2]; exact ⟨_, hT'⟩
          · by_cases h3 : x = p.table
            · rw [h3]; exact ⟨_, hP'⟩
            · exact ⟨t, by rw [hOther x h1 h2 h3]; exact ht⟩
    have hW : ∀ (R : VSpaceRoot) l i, slotEntryWords st' R l i = slotEntryWords st R l i :=
      fun R l i => slotEntryWords_congr (fun s _ => hB s.table) l i
    refine ⟨fun r R hr hBR => ?_, fun x t ht hIx j => ?_⟩
    · by_cases hr1 : r = inst.root
      · rw [hr1, hRt] at hr; cases hr
        have hBase : root.tableBase.isSome = true := by
          rw [tableBase_withoutSubtree] at hBR; exact hBR
        obtain ⟨hTree, hTop, hTabs⟩ := hInv.1 _ root hRo hBase
        refine ⟨slotsTree_withoutSubtree hTree, fun j hj => ?_, fun s hs hl t ht j hj => ?_⟩
        · rw [hW, slotEntryWords_withoutSubtree_kept (fun hc => by omega)
            (fun hc => by have := hc.1; omega)]
          exact hTop j hj
        · have hs0 := (mem_withoutSubtree.1 hs).1
          obtain ⟨hsR, -⟩ := hTab _ root s hRo hs0
          rw [hW]
          by_cases hsp : s.table = p.table
          · have hsEq : s = p := (hRefs.unique hRo hs0 hRo hpm hsp).2
            subst hsEq
            rw [hP'] at ht; cases ht
            rw [entries_withEntry]
            have hlv : s.level + 1 = inst.level := by omega
            by_cases hj' : j = inst.index % 512
            · have hz := slotEntryWords_withoutSubtree_removed (st := st) hTree hInstMem (.inl rfl)
              simp only [PageTableInstall.slotFor] at hz
              rw [hlv, hpi, hj', shiftRight9_mul_add, hz, entryIs_mod]
              exact TableEntries.writeEntry_entryIs_self _ _ _ _
            · rw [slotEntryWords_child_kept hTree hInstMem hs hj (fun hc => by
                  have := shiftRight9_mul_add inst.index
                  rw [hpi] at hc
                  omega),
                TableEntries.entryIs_writeEntry_ne _ _ _ _ _ (by omega)]
              exact hTabs s hs0 hl P0 hP0 j hj
          · rw [hOther _ hsR (hKeptT s hs) hsp] at ht
            rw [slotEntryWords_child_kept hTree hInstMem hs hj (fun hc => hsp (by
              have hsEq : s = p := hTree.1 s hs0 p hpm (by omega) (by
                rw [hpi, ← hc.2, mul_add_shiftRight9 _ _ hj])
              rw [hsEq]))]
            exact hTabs s hs0 hl t ht j hj
      · have hrT : r ≠ tableId := by intro e; rw [e, hT'] at hr; cases hr
        have hrP : r ≠ p.table := by intro e; rw [e, hP'] at hr; cases hr
        rw [hOther r hr1 hrT hrP] at hr
        refine entriesAgree_of_objects (hInv.1 r R hr) hB (fun s hs t ht => ?_) hBR
        have hn3 : s.table ≠ p.table := fun e => hr1 (hRefs.unique hr hs hRo hpm e).1
        rw [hOther _ (hTab r R s hr hs).1 (hOtherT r R s hr hr1 hs) hn3] at ht; exact ht
    · by_cases h1 : x = inst.root
      · rw [h1, hRt] at ht; cases ht
      · by_cases h2 : x = tableId
        · rw [h2, hT'] at ht; cases ht
          rw [PageTableObject.entries_uninstalled]; exact TableEntries.clearAll_entryIs _ _
        · by_cases h3 : x = p.table
          · rw [h3, hP'] at ht; cases ht
            rw [installedIn_withEntry] at hIx
            obtain ⟨-, pt, hpt, hsome⟩ := hTab _ root p hRo hpm
            rw [hP0] at hpt; cases hpt
            rw [hIx] at hsome; cases hsome
          · rw [hOther x h1 h2 h3] at ht; exact hInv.2 x t ht hIx j
  · -- a deeper slot with no parent left: only where the root holds no tree
    have hB : ∀ x, (st'.getPageTable? x).map (·.base) = (st.getPageTable? x).map (·.base) := by
      intro x
      refine getPageTable?_base_of (fun t' ht' => ?_) (fun t ht => ?_)
      · by_cases h1 : x = inst.root
        · rw [h1, hRt] at ht'; cases ht'
        · by_cases h2 : x = tableId
          · rw [h2, hT'] at ht'; cases ht'
            exact ⟨table, by rw [h2]; exact hTo, PageTableObject.base_uninstalled _⟩
          · exact ⟨t', by rw [← hOther x h1 h2]; exact ht', rfl⟩
      · by_cases h1 : x = inst.root
        · rw [h1, hRo] at ht; cases ht
        · by_cases h2 : x = tableId
          · rw [h2]; exact ⟨_, hT'⟩
          · exact ⟨t, by rw [hOther x h1 h2]; exact ht⟩
    refine ⟨fun r R hr hBR => ?_, fun x t ht hIx j => ?_⟩
    · by_cases hr1 : r = inst.root
      · rw [hr1, hRt] at hr; cases hr
        have hBase : root.tableBase.isSome = true := by
          rw [tableBase_withoutSubtree] at hBR; exact hBR
        obtain ⟨hTree, -, -⟩ := hInv.1 _ root hRo hBase
        exfalso
        obtain ⟨q, hq, hql, hqi⟩ := hTree.2.1 _ hInstMem hL2
        refine hAbsent q (mem_withoutSubtree.2 ⟨hq, fun e => ?_, ?_⟩) ⟨hql, hqi⟩
        · have : q.level = inst.level := by rw [e]; rfl
          have : (inst.slotFor tableId).level = inst.level := rfl
          omega
        · cases hc : inst.coversSlot q
          · rfl
          · unfold PageTableInstall.coversSlot at hc
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
            have : (inst.slotFor tableId).level = inst.level := rfl
            omega
      · have hrT : r ≠ tableId := by intro e; rw [e, hT'] at hr; cases hr
        rw [hOther r hr1 hrT] at hr
        refine entriesAgree_of_objects (hInv.1 r R hr) hB (fun s hs t ht => ?_) hBR
        rw [hOther _ (hTab r R s hr hs).1 (hOtherT r R s hr hr1 hs)] at ht; exact ht
    · by_cases h1 : x = inst.root
      · rw [h1, hRt] at ht; cases ht
      · by_cases h2 : x = tableId
        · rw [h2, hT'] at ht; cases ht
          rw [PageTableObject.entries_uninstalled]; exact TableEntries.clearAll_entryIs _ _
        · rw [hOther x h1 h2] at ht; exact hInv.2 x t ht hIx j

/-! ## The table removal: the leaves -/

/-- **A kept leaf slot's pages are not beneath the removed table**: a slot the
removal keeps is neither the removed slot nor beneath it, and, in a tree, the
removed position is held by the removed slot or by none. -/
theorem addressBeneath_leaf_kept {root : VSpaceRoot} (hT : root.slotsTree)
    {inst : PageTableInstall} {t : SeLe4n.ObjId}
    (hHeld : inst.slotFor t ∈ root.tables ∨
      ∀ s ∈ root.tables, ¬ (s.level = inst.level ∧ s.index = inst.index))
    (hl : 1 ≤ inst.level ∧ inst.level ≤ 3) {s : PageTableSlot} (hs : s ∈ root.tables)
    (hsn : s ≠ inst.slotFor t) (hsc : inst.coversSlot s = false) (hl3 : s.level = 3)
    {j : Nat} (hj : j < 512) :
    addressBeneath inst.level inst.index (leafPageVAddr (s.index * 512 + j)) = false := by
  have h3 : PageTableSlot.indexOf 3 (leafPageVAddr (s.index * 512 + j)) = s.index := by
    rw [indexOf_three_leafPageVAddr, mul_add_shiftRight9 _ _ hj]
  unfold addressBeneath
  cases hb : (PageTableSlot.indexOf inst.level (leafPageVAddr (s.index * 512 + j)) == inst.index)
  · rfl
  · exfalso
    have hb' : PageTableSlot.indexOf inst.level (leafPageVAddr (s.index * 512 + j)) = inst.index := by
      simpa using hb
    by_cases hL : inst.level = 3
    · rw [hL, h3] at hb'
      rcases hHeld with hLive | hEmpty
      · exact hsn (hT.1 s hs _ hLive (by show s.level = inst.level; omega)
          (by show s.index = inst.index; exact hb'))
      · exact hEmpty s hs ⟨by omega, hb'⟩
    · have hsh := indexOf_shift (L := inst.level) (l := 3) (by omega) (Nat.le_refl 3)
        (leafPageVAddr (s.index * 512 + j))
      rw [h3, hb'] at hsh
      have hc : inst.coversSlot s = true := by
        unfold PageTableInstall.coversSlot
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨by omega, by rw [hl3]; exact hsh⟩
      rw [hsc] at hc; cases hc

/-- **A removal of a table and the subtree beneath it, translations and
all, keeps the root's leaves agreeing** where every table its kept leaf slots
name is as it was. -/
theorem leavesAgree_withoutSubtree {st st' : SystemState} {root R0 : VSpaceRoot}
    {inst : PageTableInstall} {t : SeLe4n.ObjId} (hA : root.entriesAgree st)
    (hL : root.leavesAgree st) (hK : root.mappings.invExtK ∧ root.mappingEpochs.invExtK)
    (hHeld : root.tableBase.isSome = true → (inst.slotFor t ∈ root.tables ∨
      ∀ s ∈ root.tables, ¬ (s.level = inst.level ∧ s.index = inst.index)) ∧
      1 ≤ inst.level ∧ inst.level ≤ 3)
    (hRtab : R0.tables = (root.withoutTablesBeneath inst t).tables)
    (hRB : R0.tableBase = root.tableBase)
    (hRM : (R0.mappings = root.mappings ∧ R0.mappingEpochs = root.mappingEpochs) ∨
      (R0.mappings = (root.withoutSubtree inst t).mappings ∧
        R0.mappingEpochs = (root.withoutSubtree inst t).mappingEpochs))
    (hKeep : root.tableBase.isSome = true → ∀ s ∈ R0.tables, s.level = 3 →
      st'.objects[s.table]? = st.objects[s.table]?) :
    R0.leavesAgree st' := by
  intro hB
  have hB0 : root.tableBase.isSome = true := hRB ▸ hB
  have hTree := (hA hB0).1
  obtain ⟨hPos, hl1, hl3⟩ := hHeld hB0
  refine leavesAgree_of_kept hL hRB (fun v => ?_) (fun s hs hl => ?_) hB
  · rcases hRM with ⟨hM, hE⟩ | ⟨hM, hE⟩ <;> rw [VSpaceRoot.keepsOrErasesAt, hM, hE]
    · exact .inl ⟨rfl, rfl⟩
    · cases hv : addressBeneath inst.level inst.index v
      · exact .inl ⟨withoutSubtree_mappings_of_not hK.1 hv, withoutSubtree_mappingEpochs_of_not hK.2 hv⟩
      · exact .inr ⟨withoutSubtree_mappings_beneath hK.1 hv, withoutSubtree_mappingEpochs_beneath hK.2 hv⟩
  · have hs' : s ∈ (root.withoutSubtree inst t).tables := hRtab ▸ hs
    obtain ⟨hs0, hsn, hsc⟩ := mem_withoutSubtree.1 hs'
    refine ⟨hs0, fun u hu => by rw [← hKeep hB0 s hs hl]; exact hu, fun j hj => ?_⟩
    rcases hRM with ⟨hM, hE⟩ | ⟨hM, hE⟩ <;> rw [hM, hE]
    · exact ⟨rfl, rfl⟩
    have hN := addressBeneath_leaf_kept hTree hPos ⟨hl1, hl3⟩ hs0 hsn hsc hl hj
    exact ⟨withoutSubtree_mappings_of_not hK.1 hN, withoutSubtree_mappingEpochs_of_not hK.2 hN⟩

/-- **The table removal keeps the leaf agreement**: a live removal takes the
table, the slots beneath it and every translation beneath it out of the root
together, so every leaf slot it keeps reads the translations it read, through a
table it does not write (its parent entry's write lands above the leaves); a
stale record's removal, and one whose root is gone, write only a table no
address space names. -/
theorem pageTableUnmap_preserves_leafEntriesAgree {tableId : SeLe4n.ObjId}
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hLink : tableLinkEntriesAgree st)
    (hWF : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) → root.mappings.invExtK ∧ root.mappingEpochs.invExtK)
    (hLeaf : leafEntriesAgree st) (h : pageTableUnmap tableId st = .ok ((), st')) :
    leafEntriesAgree st' := by
  cases hT : st.getPageTable? tableId with
  | none => unfold pageTableUnmap at h; rw [hT] at h; cases h
  | some table =>
  have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
  cases hI : table.installedIn with
  | none =>
    unfold pageTableUnmap at h; rw [hT] at h; dsimp only at h; rw [hI] at h; cases h; exact hLeaf
  | some inst =>
  have hU : ∀ s', (∀ (r : SeLe4n.ObjId) (R : VSpaceRoot) (s : PageTableSlot),
      st.objects[r]? = some (.vspaceRoot R) → s ∈ R.tables → s.table ≠ tableId) →
      storeObject tableId (.pageTable table.uninstalled)
        (recordPhysicalWrites st [.zeroPage table.base]) = .ok ((), s') →
      leafEntriesAgree s' := by
    intro s' hN hS
    have hIR : (recordPhysicalWrites st [.zeroPage table.base]).objects.invExt := by
      rw [recordPhysicalWrites_objects]; exact hObjInv
    refine leafEntriesAgree_of_rootsKept hLeaf (fun x X hX => ?_) (fun x X s hx hs _ => ?_)
    · have hxT : x ≠ tableId := fun e => by
        rw [e, storeObject_objects_eq _ _ _ _ hIR hS] at hX; cases hX
      rwa [storeObject_objects_ne _ _ _ _ _ hxT hIR hS, recordPhysicalWrites_objects] at hX
    · rw [storeObject_objects_ne _ _ _ _ _ (hN x X s hx hs) hIR hS, recordPhysicalWrites_objects]
  cases hR : st.getVSpaceRoot? inst.root with
  | none =>
    unfold pageTableUnmap at h; rw [hT] at h; dsimp only at h; rw [hI] at h; dsimp only at h
    rw [hR] at h; dsimp only at h
    refine hU _ (fun r R s hr hs e => ?_) h
    obtain ⟨rfl, -⟩ := hRefs.named_is_record hTo hI hr hs e
    rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hr] at hR; cases hR
  | some root =>
  have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
  by_cases hLive : root.tables.contains (inst.slotFor tableId) = true
  case neg =>
    unfold pageTableUnmap at h; rw [hT] at h; dsimp only at h; rw [hI] at h; dsimp only at h
    rw [hR] at h; dsimp only at h; rw [if_neg hLive] at h
    refine hU _ (fun r R s hr hs e => ?_) h
    obtain ⟨rfl, hsEq⟩ := hRefs.named_is_record hTo hI hr hs e
    rw [hRo] at hr; cases hr
    apply hLive; rw [← hsEq]; simpa using hs
  have hInstMem : inst.slotFor tableId ∈ root.tables := by simpa using hLive
  obtain ⟨hT', hCase⟩ := pageTableUnmap_objects_live hObjInv hRefs hTo hI hRo hLive h
  have hNe : inst.root ≠ tableId := fun e => by rw [e, hTo] at hRo; cases hRo
  -- the root left, the roots kept, and every table no parent entry names kept
  obtain ⟨R0, hRt, hRtab, hRB, hRM, hRE, hBack, hKeepK⟩ : ∃ R0,
      st'.objects[inst.root]? = some (.vspaceRoot R0) ∧
      R0.tables = (root.withoutTablesBeneath inst tableId).tables ∧
      R0.tableBase = root.tableBase ∧ R0.mappings = (root.withoutSubtree inst tableId).mappings ∧
      R0.mappingEpochs = (root.withoutSubtree inst tableId).mappingEpochs ∧
      (∀ (x : SeLe4n.ObjId) (X : VSpaceRoot), x ≠ inst.root →
        st'.objects[x]? = some (.vspaceRoot X) → st.objects[x]? = some (.vspaceRoot X)) ∧
      (∀ k, k ≠ inst.root → k ≠ tableId →
        (∀ p ∈ root.tables, p.level + 1 = inst.level → p.table ≠ k) →
        st'.objects[k]? = st.objects[k]?) := by
    rcases hCase with ⟨-, hRt, hOther⟩ | ⟨hL2, hRt, ⟨p, hpm, hpl, -, -, -, P0, -, hP', hOther⟩ | ⟨-, hOther⟩⟩
    · refine ⟨_, hRt, by rw [tables_withTopEntry]; rfl, by rw [tableBase_withTopEntry]; rfl,
        mappings_withTopEntry _ _ _ _, mappingEpochs_withTopEntry _ _ _ _, fun x X hx hX => ?_,
        fun k h1 h2 _ => hOther k h1 h2⟩
      have hxT : x ≠ tableId := fun e => by rw [e, hT'] at hX; cases hX
      rw [← hOther x hx hxT]; exact hX
    · refine ⟨_, hRt, rfl, tableBase_withoutSubtree _ _ _, rfl, rfl, fun x X hx hX => ?_,
        fun k h1 h2 h3 => hOther k h1 h2 (h3 p hpm (by omega)).symm⟩
      have hxT : x ≠ tableId := fun e => by rw [e, hT'] at hX; cases hX
      have hxP : x ≠ p.table := fun e => by rw [e, hP'] at hX; cases hX
      rw [← hOther x hx hxT hxP]; exact hX
    · refine ⟨_, hRt, rfl, tableBase_withoutSubtree _ _ _, rfl, rfl, fun x X hx hX => ?_,
        fun k h1 h2 _ => hOther k h1 h2⟩
      have hxT : x ≠ tableId := fun e => by rw [e, hT'] at hX; cases hX
      rw [← hOther x hx hxT]; exact hX
  have hNotRoot : ∀ (x : SeLe4n.ObjId) (X : VSpaceRoot) (s : PageTableSlot),
      st.objects[x]? = some (.vspaceRoot X) → s ∈ X.tables → s.table ≠ inst.root := by
    intro x X s hx hs e
    obtain ⟨pt, hpt, -⟩ := hRefs x X s hx hs
    rw [e, hRo] at hpt; cases hpt
  intro rid R hr
  by_cases hr1 : rid = inst.root
  · subst hr1
    rw [hRt] at hr; cases hr
    refine leavesAgree_withoutSubtree (hLink.1 _ root hRo) (hLeaf _ root hRo) (hWF _ root hRo)
      (fun hB => ?_) hRtab hRB (.inr ⟨hRM, hRE⟩) (fun hB s hs hl => ?_)
    · have hTree := (hLink.1 _ root hRo hB).1
      obtain ⟨h1, h3, -⟩ := hTree.2.2 _ hInstMem
      exact ⟨.inl hInstMem, h1, h3⟩
    · have hTree := (hLink.1 _ root hRo hB).1
      obtain ⟨-, h3, -⟩ := hTree.2.2 _ hInstMem
      have hs0 := (mem_withoutSubtree.1 (hRtab ▸ hs : s ∈ (root.withoutSubtree inst tableId).tables))
      refine hKeepK _ (hNotRoot _ root s hRo hs0.1) (fun e => hs0.2.1
        (hRefs.named_is_record hTo hI hRo hs0.1 e).2) fun p hp hpl e => ?_
      have hps := (hRefs.unique hRo hp hRo hs0.1 e).2
      subst hps
      have : (inst.slotFor tableId).level = inst.level := rfl
      omega
  · have hX := hBack rid R hr1 hr
    refine leavesAgree_of_tablesKept (hLeaf rid R hX) (fun s hs hl u hu => ?_)
    rw [← hKeepK _ (hNotRoot rid R s hX hs)
      (fun e => hr1 (hRefs.named_is_record hTo hI hX hs e).1)
      (fun p hp _ e => hr1 (hRefs.unique hX hs hRo hp e.symm).1)]
    exact hu

/-- **The table removal keeps the agreement**: the links above the leaves
(`pageTableUnmap_preserves_tableLinkEntriesAgree`) and the leaves
(`pageTableUnmap_preserves_leafEntriesAgree`). -/
theorem pageTableUnmap_preserves_tableEntriesAgree {tableId : SeLe4n.ObjId}
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hRefs : tableRefsRecorded st)
    (hWF : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) → root.mappings.invExtK ∧ root.mappingEpochs.invExtK)
    (hInv : tableEntriesAgree st) (h : pageTableUnmap tableId st = .ok ((), st')) :
    tableEntriesAgree st' :=
  ⟨pageTableUnmap_preserves_tableLinkEntriesAgree hObjInv hRefs hInv.1 h,
    pageTableUnmap_preserves_leafEntriesAgree hObjInv hRefs hInv.1 hWF hInv.2 h⟩

/-! ## A leaf entry's write -/

/-- WS-SX SX53.3 part 3.5.2: **a leaf entry's write keeps the link agreement** when
every slot's table is recorded: the table it writes is the one the root's
level-3 slot names, recorded there (`tableRefsRecorded`), so no slot names it
above the leaves, where the agreement reads a table's entries, and it is
installed, so the clause on tables installed nowhere does not read it; it keeps
its base, every root and every other object. -/
theorem tableLinkEntriesAgree_writeSlotEntry_leaf {rootId : SeLe4n.ObjId} {index : Nat}
    {d e : UInt64} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hA : tableLinkEntriesAgree st)
    (h : writeSlotEntry rootId 4 index d e st = .ok ((), st')) : tableLinkEntriesAgree st' := by
  rcases writeSlotEntry_cases h with rfl | ⟨_, hL, -, -⟩ | ⟨t, -, hP, hT, hS⟩
  · exact hA
  · omega
  obtain ⟨root, sl, hRo, hm, hl, hEq⟩ := parentSlotTable_mem_level hP
  generalize parentSlotTable st rootId 4 index = tid at hT hS hEq
  obtain ⟨pt, hpt, hIn⟩ := hRefs rootId root sl hRo hm
  rw [hEq, hT] at hpt
  cases hpt
  have hO : ∀ x, x ≠ tid → st'.objects[x]? = st.objects[x]? := fun x hx =>
    storeObject_objects_ne _ _ _ _ _ hx hObjInv hS
  have hOt : st'.objects[tid]? = some (.pageTable (t.withEntry index d e)) :=
    storeObject_objects_eq _ _ _ _ hObjInv hS
  have hLvl : ∀ (rid : SeLe4n.ObjId) (R : VSpaceRoot) (s : PageTableSlot),
      st.objects[rid]? = some (KernelObject.vspaceRoot R) → s ∈ R.tables →
      s.table = tid → s.level = 3 := by
    intro rid R s hR hs hst
    obtain ⟨pt, hpt, hIn'⟩ := hRefs rid R s hR hs
    rw [hst, hT] at hpt
    cases hpt
    rw [hIn] at hIn'
    injection hIn' with h1
    injection h1 with _ h2 _
    omega
  have hRoot : ∀ (x : SeLe4n.ObjId) (r : VSpaceRoot),
      st'.objects[x]? = some (KernelObject.vspaceRoot r) →
      st.objects[x]? = some (KernelObject.vspaceRoot r) := fun x r hx => by
    by_cases hxt : x = tid
    · subst hxt; rw [hOt] at hx; cases hx
    · rwa [hO x hxt] at hx
  have hBase : ∀ x, (st'.getPageTable? x).map (·.base) = (st.getPageTable? x).map (·.base) := by
    intro x
    unfold SystemState.getPageTable?
    by_cases hxt : x = tid
    · subst hxt
      rw [hOt, hT]
      simp only [Option.map_some, base_withEntry]
    · rw [hO x hxt]
  obtain ⟨hAR, hC⟩ := hA
  refine ⟨fun rid r' hr' hB => ?_, fun x t' ht' hI j => ?_⟩
  · have hr := hRoot rid r' hr'
    have hW : ∀ l i, slotEntryWords st' r' l i = slotEntryWords st r' l i := fun l i =>
      slotEntryWords_congr (fun s _ => hBase s.table) l i
    obtain ⟨h0, h1, h2⟩ := hAR rid r' hr hB
    refine ⟨h0, fun j hj => by rw [hW]; exact h1 j hj, fun s hs hsl t' ht' j hj => ?_⟩
    rw [hW]
    by_cases hxt : s.table = tid
    · exact absurd (hLvl rid r' s hr hs hxt) (by omega)
    · rw [hO _ hxt] at ht'
      exact h2 s hs hsl t' ht' j hj
  · by_cases hxt : x = tid
    · subst hxt
      rw [hOt] at ht'
      cases ht'
      rw [installedIn_withEntry, hIn] at hI
      cases hI
    · rw [hO x hxt] at ht'
      exact hC x t' ht' hI j

/-- WS-SX SX53.3 part 3.5.3: **a frame map's, unmap's or tag's write keeps the
leaf agreement**: the root stored with its translation or epoch at `v` changed
and nothing else (`hOther`), then the leaf entry of `v` written with the new
translation's descriptor (`hD`) and, WS-SX SX53.3 part 3.5.4, the new epoch
word (`hAl`'s last part).  The entry written is the one the
leaf clause reads for `v`: the root's level-3 slot at `v`'s index names the
table written, recorded there alone (`tableRefsRecorded`), and the entry is
`v`'s page number, `v` being page aligned; where the root holds no such slot
the write is nothing and no leaf entry reads `v`.  Every other root and table
is as it was. -/
theorem leafEntriesAgree_storeRootThenLeaf {rootId : SeLe4n.ObjId} {r r' : VSpaceRoot}
    {v : SeLe4n.VAddr} {d x : UInt64} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hLink : tableLinkEntriesAgree st) (hLeaf : leafEntriesAgree st)
    (hR : st.objects[rootId]? = some (.vspaceRoot r))
    (hT : r'.tables = r.tables) (hB : r'.tableBase = r.tableBase)
    (hOther : ∀ w, w ≠ v → r'.mappings[w]? = r.mappings[w]? ∧
      r'.mappingEpochs[w]? = r.mappingEpochs[w]?)
    (hD : mappingDescriptorWord r' v = d)
    (hAl : r.tableBase.isSome = true → v.toNat % SeLe4n.pageBytes = 0 ∧
      (∀ (w : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions),
        r'.mappings[w]? = some e → w.toNat % SeLe4n.pageBytes = 0) ∧
      (∀ (w : SeLe4n.VAddr) (n : Nat), r'.mappingEpochs[w]? = some n →
        ∃ e, r'.mappings[w]? = some e) ∧
      mappingEpochWord r' v = x)
    (h : storeThenWriteEntry rootId (.vspaceRoot r') rootId 4 (leafEntryIndex v) d x st =
      .ok ((), st')) : leafEntriesAgree st' := by
  obtain ⟨st1, hS, hW⟩ := storeThenWriteEntry_ok h
  have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hS
  have hO1 : st1.objects[rootId]? = some (.vspaceRoot r') := storeObject_objects_eq _ _ _ _ hObjInv hS
  have hN1 : ∀ k, k ≠ rootId → st1.objects[k]? = st.objects[k]? := fun k hk =>
    storeObject_objects_ne _ _ _ _ _ hk hObjInv hS
  have hNotRoot : ∀ (x : SeLe4n.ObjId) (X : VSpaceRoot) (s : PageTableSlot),
      st.objects[x]? = some (.vspaceRoot X) → s ∈ X.tables → s.table ≠ rootId := by
    intro x X s hx hs e
    obtain ⟨pt, hpt, -⟩ := hRefs x X s hx hs
    rw [e, hR] at hpt; cases hpt
  -- a key of a leaf slot is `v` only at `v`'s own position
  have hKey : r.tableBase.isSome = true → ∀ (s : PageTableSlot) (j : Nat), j < 512 →
      leafPageVAddr (s.index * 512 + j) = v →
      s.index = leafEntryIndex v >>> 9 ∧ j = leafEntryIndex v % 512 := by
    intro hb s j hj e
    obtain ⟨h1, h2⟩ := (leafPageVAddr_eq_iff (hAl hb).1 hj).1 e
    exact ⟨h1.symm, h2.symm⟩
  -- the final state's leaves, from the root's own and every other root's
  have hOwn : ∀ (sF : SystemState),
      (∀ (x : SeLe4n.ObjId) (X : VSpaceRoot), x ≠ rootId → sF.objects[x]? = some (.vspaceRoot X) →
        st.objects[x]? = some (.vspaceRoot X)) →
      sF.objects[rootId]? = some (.vspaceRoot r') →
      (∀ (x : SeLe4n.ObjId) (X : VSpaceRoot) (s : PageTableSlot), x ≠ rootId →
        st.objects[x]? = some (.vspaceRoot X) → s ∈ X.tables → s.level = 3 →
        sF.objects[s.table]? = st.objects[s.table]?) →
      (r.tableBase.isSome = true → ∀ s ∈ r.tables, s.level = 3 →
        ∀ t, sF.objects[s.table]? = some (.pageTable t) → ∀ j, j < 512 →
          t.entries.entryIs j (mappingDescriptorWord r' (leafPageVAddr (s.index * 512 + j)))
            (mappingEpochWord r' (leafPageVAddr (s.index * 512 + j)))) →
      leafEntriesAgree sF := by
    intro sF hBack hRF hKeep hMine rid R hr
    by_cases hr1 : rid = rootId
    · subst hr1
      rw [hRF] at hr; cases hr
      intro hB'
      have hB0 : r.tableBase.isSome = true := hB ▸ hB'
      exact ⟨(hAl hB0).2.1, (hAl hB0).2.2.1, fun s hs hl t ht j hj => hMine hB0 s (hT ▸ hs) hl t ht j hj⟩
    · exact leavesAgree_of_tablesKept (hLeaf rid R (hBack rid R hr1 hr))
        (fun s hs hl u hu => by rw [← hKeep rid R s hr1 (hBack rid R hr1 hr) hs hl]; exact hu)
  unfold writeSlotEntry at hW
  rw [if_neg (by decide : ¬ (4 ≤ 1))] at hW
  have hG1 := (SystemState.getVSpaceRoot?_eq_some_iff st1 rootId r').2 hO1
  split at hW
  · -- the root holds a leaf slot at `v`'s position: its table is written
    rename_i hP
    obtain ⟨R1, p, hR1, hpm, hpl, hpi, he⟩ := parentSlotTable_spec hP
    rw [hO1] at hR1; cases hR1
    have hpm0 : p ∈ r.tables := hT ▸ hpm
    obtain ⟨pt, hpt, -⟩ := hRefs rootId r p hR hpm0
    have hpR : p.table ≠ rootId := hNotRoot rootId r p hR hpm0
    have hpt1 : st1.objects[p.table]? = some (.pageTable pt) := by rw [hN1 _ hpR]; exact hpt
    rw [← he, (SystemState.getPageTable?_eq_some_iff st1 _ _).2 hpt1] at hW
    dsimp only at hW
    have hFt : st'.objects[p.table]? = some (.pageTable (pt.withEntry (leafEntryIndex v) d x)) :=
      storeObject_objects_eq _ _ _ _ hI1 hW
    have hFo : ∀ k, k ≠ p.table → st'.objects[k]? = st1.objects[k]? := fun k hk =>
      storeObject_objects_ne _ _ _ _ _ hk hI1 hW
    refine hOwn st' (fun x X hx hX => ?_) (by rw [hFo _ (Ne.symm hpR)]; exact hO1)
      (fun x X s hx hX hs _ => ?_) (fun hb s hs hl t ht j hj => ?_)
    · have hxP : x ≠ p.table := fun e => by rw [e, hFt] at hX; cases hX
      rw [hFo x hxP, hN1 x hx] at hX; exact hX
    · have hsP : s.table ≠ p.table := fun e => hx (hRefs.unique hX hs hR hpm0 e).1
      rw [hFo _ hsP, hN1 _ (hNotRoot x X s hX hs)]
    · obtain ⟨-, -, hL⟩ := hLeaf rootId r hR hb
      have hTree := (hLink.1 rootId r hR hb).1
      by_cases hsP : s.table = p.table
      · have hsp := (hRefs.unique hR hs hR hpm0 hsP).2
        subst hsp
        rw [hFt] at ht; cases ht
        rw [entries_withEntry]
        by_cases hj' : j = leafEntryIndex v % 512
        · have hk : leafPageVAddr (s.index * 512 + j) = v :=
            (leafPageVAddr_eq_iff (hAl hb).1 hj).2 ⟨hpi.symm, hj'.symm⟩
          rw [hk, hD, (hAl hb).2.2.2, hj']
          exact (entryIs_mod _ _ _ _).2 (TableEntries.writeEntry_entryIs_self _ _ _ _)
        · have hne : leafPageVAddr (s.index * 512 + j) ≠ v := fun e => hj' (hKey hb s j hj e).2
          rw [TableEntries.entryIs_writeEntry_ne _ _ _ _ _ (by rw [Nat.mod_eq_of_lt hj]; omega),
            mappingDescriptorWord_congr (hOther _ hne).1, mappingEpochWord_congr (hOther _ hne).2]
          exact hL s hs hl pt hpt j hj
      · rw [hFo _ hsP, hN1 _ (hNotRoot rootId r s hR hs)] at ht
        have hne : leafPageVAddr (s.index * 512 + j) ≠ v := fun e => hsP (by
          rw [hTree.1 s hs p hpm0 (by omega) (by rw [hpi]; exact (hKey hb s j hj e).1)])
        rw [mappingDescriptorWord_congr (hOther _ hne).1, mappingEpochWord_congr (hOther _ hne).2]
        exact hL s hs hl t ht j hj
  · -- no leaf slot at `v`'s position: nothing is written
    rename_i hP
    cases hW
    refine hOwn _ (fun x X hx hX => by rw [← hN1 x hx]; exact hX) hO1
      (fun x X s hx hX hs _ => hN1 _ (hNotRoot x X s hX hs)) (fun hb s hs hl t ht j hj => ?_)
    obtain ⟨-, -, hL⟩ := hLeaf rootId r hR hb
    rw [hN1 _ (hNotRoot rootId r s hR hs)] at ht
    have hne : leafPageVAddr (s.index * 512 + j) ≠ v := fun e => hP (by
      unfold parentSlotPresent
      rw [hG1]
      exact slotPresentIn_of_mem (hT ▸ hs) (by show s.level = 4 - 1; omega) (hKey hb s j hj e).1)
    rw [mappingDescriptorWord_congr (hOther _ hne).1, mappingEpochWord_congr (hOther _ hne).2]
    exact hL s hs hl t ht j hj

end SeLe4n.Kernel.Architecture
