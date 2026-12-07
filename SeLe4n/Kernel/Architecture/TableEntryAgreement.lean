-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Architecture.MappingCoverage

/-!
# The table entries agree with the table links

WS-SX SX53.3 part 3.3: every address space's top level, and every intermediate
table it holds, carries in its entries the tables the address space links
beneath it, as a seL4 page directory holds the PDEs of its page tables: the
entry at a slot's nine low index bits holds the child's table descriptor and the
child's object, and an entry no slot names holds two zero words
(`VSpaceRoot.entriesAgree`).  A table whose install record is clear has every
entry invalid, so the install, which writes only the parent's entry, leaves the
new table agreeing (`tableEntriesAgree`).  The leaf tables' entries are the
pages' and follow in part 3.4.

The entry array mirrors the hardware page only while the table is installed: a
table its record names but its root no longer holds (a stale record, left by
the finalisation's detach, as seL4's `finaliseCap` leaves a detached table's
memory as it was) keeps its old words while seLe4n's hardening zeroes its page,
until its own unmap clears both or its untyped is reset or retyped.  Nothing
reads such a table's array as the page's contents.

Not a whole-kernel invariant: the theorems here and in
`SeLe4n.Kernel.TableEntryPreservation` name each transition they cover.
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
of the table above it; every slot is at a level of the walk, 1 to 3. -/
def _root_.SeLe4n.Model.VSpaceRoot.slotsTree (root : VSpaceRoot) : Prop :=
  (∀ s₁ ∈ root.tables, ∀ s₂ ∈ root.tables, s₁.level = s₂.level → s₁.index = s₂.index → s₁ = s₂) ∧
  (∀ s ∈ root.tables, 1 < s.level →
    ∃ p ∈ root.tables, p.level = s.level - 1 ∧ p.index = s.index >>> 9) ∧
  (∀ s ∈ root.tables, 1 ≤ s.level ∧ s.level ≤ 3)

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
def tableEntriesAgree (st : SystemState) : Prop :=
  (∀ (rootId : SeLe4n.ObjId) (root : VSpaceRoot),
    st.objects[rootId]? = some (.vspaceRoot root) → root.entriesAgree st) ∧
  clearTablesInvalid st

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

theorem mul_add_mod512 (a j : Nat) (hj : j < 512) : (a * 512 + j) % 512 = j := by
  omega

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
keeps the agreement.** -/
theorem tableEntriesAgree_of_frame {st st' : SystemState} (h : tableEntriesAgree st)
    (hR : ∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot), st'.objects[id]? = some (.vspaceRoot r') →
      ∃ r, st.objects[id]? = some (.vspaceRoot r) ∧ r'.tables = r.tables ∧
        r'.tableBase = r.tableBase ∧ r'.topEntries = r.topEntries)
    (hP : ∀ (id : SeLe4n.ObjId) (t' : PageTableObject), st'.objects[id]? = some (.pageTable t') →
      ∃ t, st.objects[id]? = some (.pageTable t) ∧ t'.entries = t.entries ∧
        (t'.installedIn = none → t.installedIn = none))
    (hB : ∀ (id : SeLe4n.ObjId) (r' : VSpaceRoot) (s : PageTableSlot),
      st'.objects[id]? = some (.vspaceRoot r') → s ∈ r'.tables →
      (st'.getPageTable? s.table).map (·.base) = (st.getPageTable? s.table).map (·.base)) :
    tableEntriesAgree st' := by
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
    (hPar : 1 < l → ∃ p ∈ root.tables, p.level = l - 1 ∧ p.index = i >>> 9) :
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
    · exact hl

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

/-- **The table install keeps the agreement**: the parent's entry it writes
names the new table, the new table's entries, invalid while its record was
clear, agree with the slots beneath it, none (it installs only where the walk
was missing), and no other entry or slot changes. -/
theorem pageTableMap_preserves_tableEntriesAgree {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hRefs : tableRefsRecorded st) (hInv : tableEntriesAgree st)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) : tableEntriesAgree st' := by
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
  have hTree' := slotsTree_withTableSlot (t := tableId) hTree hMiss hLvB hPar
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
            rw [slotEntryWords_withTableSlot hMiss, if_neg (by have := hTree.2.2 s hs; omega)]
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

end SeLe4n.Kernel.Architecture
