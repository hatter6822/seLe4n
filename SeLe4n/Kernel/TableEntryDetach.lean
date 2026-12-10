-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Architecture.TableEntryAgreement
import SeLe4n.Kernel.MappingCoveragePreservation

/-!
# The table detach keeps the table entries agreeing with the table links

WS-SX SX53.3 part 3.3: the finalisation's table detach
(`detachPageTablesState`) takes each orphaned table, and every table beneath
it, out of its root, then clears the entry naming the orphan in its parent, as
seL4's `unmapPageTable` stores the invalid entry.  Both halves are stated once
here: the root store leaves the root agreeing everywhere but at the entry
naming the orphan's position, which no slot holds afterwards
(`VSpaceRoot.entriesAgreeBut`), and the entry write clears exactly that entry
(`tableLinkEntriesAgree_of_clearEntry`).  An orphan an earlier one took out with
its subtree holds no position by then, and its entry already reads invalid.

WS-SX SX53.3 part 3.5.3: the leaf clause is kept too
(`detachStep_preserves_leafEntriesAgree`).  The root keeps only level-3 slots
outside the detached subtree, whose tables and translations the detach leaves
as they were; a live root keeps the translations beneath until the teardown's
unmap pass, but no slot it keeps reads them, and a dead root's are erased with
the subtree.

The orphan itself is left as it was, its entries and its record stale, as
seL4's `finaliseCap` clears nothing in a table it detaches
(`finaliseDestroyedCapabilities_keepsRecords`).  A stale orphan is never
installed again: the table install reads only a table installed nowhere
(`pageTableMap_refuses_recorded`, `pageTableMap_installs_clear`), so an orphan
is retired, or stays stale until an untyped reset or a retype builds a new
table there, every entry invalid (`CarveRequest.object_pageTable_clear`).

Not a whole-kernel invariant: this module covers the detach
(`detachPageTablesState_preserves_tableEntriesAgree`); the table install and
unmap are in `SeLe4n.Kernel.Architecture.TableEntryAgreement`, and the other
writers in `SeLe4n.Kernel.TableEntryLifecycle`.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open Architecture

/-- **The agreement with the entry naming position `(l, i)` left out**: the
slots form a tree in which no slot holds that position, the position is a
level of the walk (a top-level one names one of the top level's 512 entries),
and every other entry agrees. -/
def _root_.SeLe4n.Model.VSpaceRoot.entriesAgreeBut (st : SystemState) (root : VSpaceRoot)
    (l i : Nat) : Prop :=
  root.tableBase.isSome = true →
    root.slotsTree ∧ root.slotAt? l i = none ∧ 1 ≤ l ∧ (l = 1 → i < 512) ∧
    (∀ j, j < 512 → ¬ (l = 1 ∧ i = j) →
      root.topEntries.entryIs j (slotEntryWords st root 1 j).1 (slotEntryWords st root 1 j).2) ∧
    (∀ s ∈ root.tables, s.level < 3 → ∀ t, st.objects[s.table]? = some (.pageTable t) →
      ∀ j, j < 512 → ¬ (l = s.level + 1 ∧ i = s.index * 512 + j) →
        t.entries.entryIs j (slotEntryWords st root (s.level + 1) (s.index * 512 + j)).1
          (slotEntryWords st root (s.level + 1) (s.index * 512 + j)).2)

/-- The words at a position no slot holds are zero. -/
theorem slotEntryWords_of_slotAt?_none {st : SystemState} {root : VSpaceRoot} {l i : Nat}
    (h : root.slotAt? l i = none) : slotEntryWords st root l i = (0, 0) := by
  unfold slotEntryWords; rw [h]

/-- **A store of a page table over a page table, keeping its base and its
record, keeps the bases every slot reads.** -/
theorem bases_of_tableStore {st st' : SystemState} {x0 : SeLe4n.ObjId} {P0 P1 : PageTableObject}
    (hP0 : st.objects[x0]? = some (.pageTable P0)) (hP1 : st'.objects[x0]? = some (.pageTable P1))
    (hBase : P1.base = P0.base) (hOther : ∀ k, k ≠ x0 → st'.objects[k]? = st.objects[k]?) :
    ∀ x, (st'.getPageTable? x).map (·.base) = (st.getPageTable? x).map (·.base) := by
  intro x
  refine getPageTable?_base_of (fun t' ht' => ?_) (fun t ht => ?_)
  · by_cases hx : x = x0
    · rw [hx, hP1] at ht'; cases ht'; exact ⟨P0, by rw [hx]; exact hP0, hBase⟩
    · exact ⟨t', by rw [← hOther x hx]; exact ht', rfl⟩
  · by_cases hx : x = x0
    · rw [hx]; exact ⟨_, hP1⟩
    · exact ⟨t, by rw [hOther x hx]; exact ht⟩

/-- **A store of a root over a root keeps the bases every slot reads**: it
changes no page table. -/
theorem bases_of_rootStore {st st' : SystemState} {x0 : SeLe4n.ObjId} {R0 R1 : VSpaceRoot}
    (hR0 : st.objects[x0]? = some (.vspaceRoot R0)) (hR1 : st'.objects[x0]? = some (.vspaceRoot R1))
    (hOther : ∀ k, k ≠ x0 → st'.objects[k]? = st.objects[k]?) :
    ∀ x, (st'.getPageTable? x).map (·.base) = (st.getPageTable? x).map (·.base) := by
  intro x
  refine getPageTable?_base_of (fun t' ht' => ?_) (fun t ht => ?_)
  · by_cases hx : x = x0
    · rw [hx, hR1] at ht'; cases ht'
    · exact ⟨t', by rw [← hOther x hx]; exact ht', rfl⟩
  · by_cases hx : x = x0
    · rw [hx, hR0] at ht; cases ht
    · exact ⟨t, by rw [hOther x hx]; exact ht⟩

/-- **Clearing the entry naming a position no slot holds completes the
agreement**: where the root agrees but at that entry, the write of two zero
words there (the root's top level for a level-1 position, else the parent's
entry) makes it agree everywhere, and every other root and table is as it
was. -/
theorem tableLinkEntriesAgree_of_clearEntry {c c' : SystemState} {rid : SeLe4n.ObjId}
    {R : VSpaceRoot} {l i : Nat} (hInv : c.objects.invExt) (hRefs : tableRefsRecorded c)
    (hR : c.objects[rid]? = some (.vspaceRoot R)) (hBut : R.entriesAgreeBut c l i)
    (hOthers : ∀ (r : SeLe4n.ObjId) (Q : VSpaceRoot), c.objects[r]? = some (.vspaceRoot Q) →
      r ≠ rid → Q.entriesAgree c)
    (hClr : clearTablesInvalid c)
    (h : writeSlotEntry rid l i 0 0 c = .ok ((), c')) : tableLinkEntriesAgree c' := by
  unfold writeSlotEntry at h
  by_cases hL1 : l ≤ 1
  · rw [if_pos hL1, (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hR] at h
    dsimp only at h
    have hRt := storeObject_objects_eq _ _ _ _ hInv h
    have hOther : ∀ k, k ≠ rid → c'.objects[k]? = c.objects[k]? :=
      fun k hk => storeObject_objects_ne _ _ _ _ _ hk hInv h
    have hB := bases_of_rootStore hR hRt hOther
    have hW : ∀ (Q : VSpaceRoot) l' i', slotEntryWords c' Q l' i' = slotEntryWords c Q l' i' :=
      fun Q l' i' => slotEntryWords_congr (fun s _ => hB s.table) l' i'
    have hTabObj : ∀ (x : SeLe4n.ObjId) (t : PageTableObject), c'.objects[x]? = some (.pageTable t) →
        c.objects[x]? = some (.pageTable t) := by
      intro x t ht
      by_cases hx : x = rid
      · rw [hx, hRt] at ht; cases ht
      · rw [← hOther x hx]; exact ht
    refine ⟨fun r Q hr hBQ => ?_, fun x t ht hI j => hClr x t (hTabObj x t ht) hI j⟩
    by_cases hr1 : r = rid
    · rw [hr1, hRt] at hr; cases hr
      rw [tableBase_withTopEntry] at hBQ
      obtain ⟨hTree, hNone, hl1, hlI, hTop, hTabs⟩ := hBut hBQ
      have hl : l = 1 := by omega
      have hI512 := hlI hl
      refine ⟨by unfold VSpaceRoot.slotsTree; rw [tables_withTopEntry]; exact hTree,
        fun j hj => ?_, fun s hs hlv t ht j hj => ?_⟩
      · rw [hW, topEntries_withTopEntry, slotEntryWords_withTopEntry]
        by_cases hj' : j = i
        · rw [hj', ← hl, slotEntryWords_of_slotAt?_none hNone]
          exact TableEntries.writeEntry_entryIs_self _ _ _ _
        · rw [TableEntries.entryIs_writeEntry_ne _ _ _ _ _ (by omega)]
          exact hTop j hj (fun hc => hj' hc.2.symm)
      · rw [tables_withTopEntry] at hs
        rw [hW, slotEntryWords_withTopEntry]
        exact hTabs s hs hlv t (hTabObj _ t ht) j hj (fun hc => by
          have := (hTree.2.2 s hs).1; omega)
    · rw [hOther r hr1] at hr
      exact entriesAgree_of_objects (hOthers r Q hr hr1) hB (fun s _ t ht => hTabObj _ t ht) hBQ
  · rw [if_neg hL1] at h
    by_cases hP : parentSlotPresent c rid l i = true
    · rw [if_pos hP] at h
      obtain ⟨r2, p, hr2, hpm, hpl, hpi, he⟩ := parentSlotTable_spec hP
      rw [hR] at hr2; cases hr2
      obtain ⟨P0, hP0, hPi⟩ := hRefs rid R p hR hpm
      rw [← he, (SystemState.getPageTable?_eq_some_iff c _ _).2 hP0] at h
      dsimp only at h
      have hpR : p.table ≠ rid := fun e => by rw [e, hR] at hP0; cases hP0
      have hP' := storeObject_objects_eq _ _ _ _ hInv h
      have hOther : ∀ k, k ≠ p.table → c'.objects[k]? = c.objects[k]? :=
        fun k hk => storeObject_objects_ne _ _ _ _ _ hk hInv h
      have hB := bases_of_tableStore hP0 hP' (base_withEntry _ _ _ _) hOther
      have hW : ∀ (Q : VSpaceRoot) l' i', slotEntryWords c' Q l' i' = slotEntryWords c Q l' i' :=
        fun Q l' i' => slotEntryWords_congr (fun s _ => hB s.table) l' i'
      have hIdx : p.index * 512 + i % 512 = i := by rw [hpi]; exact shiftRight9_mul_add i
      refine ⟨fun r Q hr hBQ => ?_, fun x t ht hI j => ?_⟩
      · by_cases hr1 : r = rid
        · rw [hr1, hOther _ (Ne.symm hpR), hR] at hr; cases hr
          obtain ⟨hTree, hNone, hl1, -, hTop, hTabs⟩ := hBut hBQ
          refine ⟨hTree, fun j hj => ?_, fun s hs hlv t ht j hj => ?_⟩
          · rw [hW]; exact hTop j hj (fun hc => hL1 (by omega))
          · rw [hW]
            by_cases hsp : s.table = p.table
            · have hsEq : s = p := (hRefs.unique hR hs hR hpm hsp).2
              subst hsEq
              rw [hP'] at ht; cases ht
              rw [entries_withEntry]
              by_cases hj' : j = i % 512
              · have hlv' : s.level + 1 = l := by omega
                rw [hlv', hj', hIdx, slotEntryWords_of_slotAt?_none hNone, entryIs_mod]
                exact TableEntries.writeEntry_entryIs_self _ _ _ _
              · rw [TableEntries.entryIs_writeEntry_ne _ _ _ _ _ (by omega)]
                exact hTabs s hs hlv P0 hP0 j hj (fun hc => hj' (by omega))
            · rw [hOther _ hsp] at ht
              refine hTabs s hs hlv t ht j hj (fun hc => hsp ?_)
              have hsEq : s = p := hTree.1 s hs p hpm (by omega) (by
                rw [hpi, hc.2, mul_add_shiftRight9 _ _ hj])
              rw [hsEq]
        · have hrP : r ≠ p.table := by intro e; rw [e, hP'] at hr; cases hr
          rw [hOther r hrP] at hr
          refine entriesAgree_of_objects (hOthers r Q hr hr1) hB (fun s hs t ht => ?_) hBQ
          have hn : s.table ≠ p.table := fun e => hr1 (hRefs.unique hr hs hR hpm e).1
          rw [hOther _ hn] at ht; exact ht
      · by_cases hx : x = p.table
        · rw [hx, hP'] at ht; cases ht
          rw [installedIn_withEntry, hPi] at hI; cases hI
        · rw [hOther x hx] at ht; exact hClr x t ht hI j
    · rw [if_neg hP] at h
      cases h
      refine ⟨fun r Q hr hBQ => ?_, hClr⟩
      by_cases hr1 : r = rid
      · rw [hr1, hR] at hr; cases hr
        obtain ⟨hTree, -, -, -, hTop, hTabs⟩ := hBut hBQ
        refine ⟨hTree, fun j hj => hTop j hj (fun hc => hL1 (by omega)),
          fun s hs hlv t ht j hj => hTabs s hs hlv t ht j hj (fun hc => hP ?_)⟩
        unfold parentSlotPresent
        rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hR]
        exact slotPresentIn_of_mem hs (by omega) (by rw [hc.2, mul_add_shiftRight9 _ _ hj])
      · exact hOthers r Q hr hr1 hBQ

/-- **In a tree, a position no slot holds has no slot beneath it**: every
slot below it would reach it through its parents. -/
theorem not_covers_of_position_empty {root : VSpaceRoot} (hT : root.slotsTree)
    {inst : PageTableInstall}
    (hE : ∀ s ∈ root.tables, ¬ (s.level = inst.level ∧ s.index = inst.index))
    (hl : 1 ≤ inst.level) : ∀ s ∈ root.tables, inst.coversSlot s = false := by
  intro s hs
  cases hc : inst.coversSlot s
  · rfl
  · exfalso
    unfold PageTableInstall.coversSlot at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨hlt, hix⟩ := hc
    have h3 := (hT.2.2 s hs).2.1
    obtain ⟨p, hp, hpl, hpi⟩ := hT.2.1 s hs (by omega)
    by_cases hd : s.level = inst.level + 1
    · refine hE p hp ⟨by omega, ?_⟩
      rw [hpi, ← hix, show 9 * (s.level - inst.level) = 9 by omega]
    · obtain ⟨q, hq, hql, hqi⟩ := hT.2.1 p hp (by omega)
      refine hE q hq ⟨by omega, ?_⟩
      rw [hqi, hpi, ← hix, show 9 * (s.level - inst.level) = 9 + 9 by omega, Nat.shiftRight_add]

/-- ...so the removal at an empty position removes nothing. -/
theorem withoutSubtree_tables_of_empty {root : VSpaceRoot} {inst : PageTableInstall}
    {t : SeLe4n.ObjId}
    (hE : ∀ s ∈ root.tables, ¬ (s.level = inst.level ∧ s.index = inst.index))
    (hC : ∀ s ∈ root.tables, inst.coversSlot s = false) :
    (root.withoutSubtree inst t).tables = root.tables := by
  simp only [VSpaceRoot.withoutSubtree, VSpaceRoot.withoutTablesBeneath]
  refine List.filter_eq_self.2 fun s hs => ?_
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  exact ⟨fun e => hE s hs ⟨by rw [e]; rfl, by rw [e]; rfl⟩, hC s hs⟩

/-- **The detach's root store keeps the link agreement but at the entry naming the
orphan's position**: the root, its orphan's slot and every slot beneath it
removed, agrees everywhere else and holds that position no more; every other
root and table is as it was. -/
theorem detachStore_entriesAgree {c c' : SystemState} {rid : SeLe4n.ObjId} {R R' : VSpaceRoot}
    {inst : PageTableInstall} {t : SeLe4n.ObjId}
    (hRefs : tableRefsRecorded c) (hA : tableLinkEntriesAgree c)
    (hR : c.objects[rid]? = some (.vspaceRoot R))
    (hPos : R.tableBase.isSome = true →
      (inst.slotFor t ∈ R.tables ∨ ∀ s ∈ R.tables, ¬ (s.level = inst.level ∧ s.index = inst.index)) ∧
        1 ≤ inst.level ∧ inst.level ≤ 3 ∧ (inst.level = 1 → inst.index < 512))
    (hTabs' : R'.tables = (R.withoutSubtree inst t).tables) (hBase' : R'.tableBase = R.tableBase)
    (hTop' : R'.topEntries = R.topEntries)
    (hS : c'.objects[rid]? = some (.vspaceRoot R'))
    (hO : ∀ k, k ≠ rid → c'.objects[k]? = c.objects[k]?) :
    (∀ (r : SeLe4n.ObjId) (Q : VSpaceRoot), c'.objects[r]? = some (.vspaceRoot Q) → r ≠ rid →
      Q.entriesAgree c') ∧
    clearTablesInvalid c' ∧ R'.entriesAgreeBut c' inst.level inst.index ∧ tableRefsRecorded c' := by
  have hB := bases_of_rootStore hR hS hO
  have hW : ∀ (Q : VSpaceRoot) l' i', slotEntryWords c' Q l' i' = slotEntryWords c Q l' i' :=
    fun Q l' i' => slotEntryWords_congr (fun s _ => hB s.table) l' i'
  have hTabObj : ∀ (x : SeLe4n.ObjId) (tb : PageTableObject),
      c'.objects[x]? = some (.pageTable tb) ↔ c.objects[x]? = some (.pageTable tb) := by
    intro x tb
    by_cases hx : x = rid
    · rw [hx, hS, hR]; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · rw [hO x hx]
  have hMem : ∀ s ∈ R'.tables, s ∈ R.tables := fun s hs => (mem_withoutSubtree.1 (hTabs' ▸ hs)).1
  refine ⟨fun r Q hr hr1 => ?_, fun x tb ht hI j => hA.2 x tb ((hTabObj x tb).1 ht) hI j, ?_, ?_⟩
  · rw [hO r hr1] at hr
    exact entriesAgree_of_objects (hA.1 r Q hr) hB (fun s _ tb ht => (hTabObj _ tb).1 ht)
  · intro hBR
    rw [hBase'] at hBR
    obtain ⟨hTree, hTop, hTabsA⟩ := hA.1 rid R hR hBR
    obtain ⟨hHeld, hl1, -, hl512⟩ := hPos hBR
    have hTree' : R'.slotsTree := by
      unfold VSpaceRoot.slotsTree; rw [hTabs']; exact slotsTree_withoutSubtree hTree
    have hNone : R'.slotAt? inst.level inst.index = none := by
      cases hy : R'.slotAt? inst.level inst.index with
      | none => rfl
      | some y =>
        exfalso
        obtain ⟨hym, hyl, hyi⟩ := slotAt?_some hy
        rw [hTabs'] at hym
        obtain ⟨hy0, hyn, -⟩ := mem_withoutSubtree.1 hym
        rcases hHeld with hLive | hEmpty
        · exact hyn (hTree.1 y hy0 _ hLive hyl hyi)
        · exact hEmpty y hy0 ⟨hyl, hyi⟩
    refine ⟨hTree', hNone, hl1, hl512, fun j hj hx => ?_, fun s hs hlv tb ht j hj hx => ?_⟩
    · rw [hW, hTop', slotEntryWords_of_tables hTabs',
        slotEntryWords_withoutSubtree_kept (fun hc => hx ⟨hc.1.symm, hc.2.symm⟩)
          (fun hc => absurd hc.1 (by omega))]
      exact hTop j hj
    · rw [hW, slotEntryWords_of_tables hTabs']
      have hs' : s ∈ (R.withoutSubtree inst t).tables := hTabs' ▸ hs
      have hs0 := hMem s hs
      have ht0 := (hTabObj _ tb).1 ht
      rcases hHeld with hLive | hEmpty
      · rw [slotEntryWords_child_kept hTree hLive hs' hj (fun hc => hx ⟨hc.1.symm, hc.2.symm⟩)]
        exact hTabsA s hs0 hlv tb ht0 j hj
      · rw [slotEntryWords_of_tables (withoutSubtree_tables_of_empty hEmpty
          (not_covers_of_position_empty hTree hEmpty hl1))]
        exact hTabsA s hs0 hlv tb ht0 j hj
  · intro r Q s hr hs
    by_cases hr1 : r = rid
    · subst hr1
      rw [hS] at hr; cases hr
      obtain ⟨pt, hpt, hpi⟩ := hRefs r R s hR (hMem s hs)
      exact ⟨pt, (hTabObj _ pt).2 hpt, hpi⟩
    · rw [hO r hr1] at hr
      obtain ⟨pt, hpt, hpi⟩ := hRefs r Q s hr hs
      exact ⟨pt, (hTabObj _ pt).2 hpt, hpi⟩

theorem detachedRoot_tables_eq (st : SystemState) (rootId : SeLe4n.ObjId) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    (detachedRoot st rootId root inst table).tables = (root.withoutSubtree inst table).tables := by
  rw [detachedRoot_tables]; rfl

theorem detachedRoot_tableBase (st : SystemState) (rootId : SeLe4n.ObjId) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    (detachedRoot st rootId root inst table).tableBase = root.tableBase := by
  unfold detachedRoot; split <;> rfl

theorem detachedRoot_topEntries (st : SystemState) (rootId : SeLe4n.ObjId) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    (detachedRoot st rootId root inst table).topEntries = root.topEntries := by
  unfold detachedRoot; split <;> rfl

/-- **Every root after a step was a root before it, on the same table page,
holding a subset of its slots.** -/
def rootTablesShrink (st st' : SystemState) : Prop :=
  ∀ (x : SeLe4n.ObjId) (Rf : VSpaceRoot), st'.objects[x]? = some (.vspaceRoot Rf) →
    ∃ R0, st.objects[x]? = some (.vspaceRoot R0) ∧ Rf.tableBase = R0.tableBase ∧
      ∀ s ∈ Rf.tables, s ∈ R0.tables

/-- **The position an orphan's record names is held by the orphan's slot, or by
no slot**, and is a level of the walk, wherever its root has a table page: the
detach's precondition for each orphan it is yet to take out. -/
def orphanPositionHeld (st : SystemState) (o : SeLe4n.ObjId × PageTableInstall) : Prop :=
  ∀ R, st.objects[o.2.root]? = some (.vspaceRoot R) → R.tableBase.isSome = true →
    (o.2.slotFor o.1 ∈ R.tables ∨ ∀ s ∈ R.tables, ¬ (s.level = o.2.level ∧ s.index = o.2.index)) ∧
      1 ≤ o.2.level ∧ o.2.level ≤ 3 ∧ (o.2.level = 1 → o.2.index < 512)

/-- A step that only removes slots keeps the position each orphan names held
by it or by none: the slots of a tree hold distinct positions. -/
theorem orphanPositionHeld.of_shrink {st st' : SystemState} {o : SeLe4n.ObjId × PageTableInstall}
    (hA : tableLinkEntriesAgree st) (hSh : rootTablesShrink st st') (h : orphanPositionHeld st o) :
    orphanPositionHeld st' o := by
  intro Rf hRf hBf
  obtain ⟨R0, h0, hb, hsub⟩ := hSh _ Rf hRf
  have hB0 : R0.tableBase.isSome = true := hb ▸ hBf
  obtain ⟨hHeld, hl⟩ := h R0 h0 hB0
  refine ⟨?_, hl⟩
  have hTree := (hA.1 _ R0 h0 hB0).1
  by_cases hm : o.2.slotFor o.1 ∈ Rf.tables
  · exact .inl hm
  · refine .inr fun s hs ⟨hsl, hsi⟩ => ?_
    rcases hHeld with hLive | hEmpty
    · exact hm (by rw [← hTree.1 s (hsub s hs) _ hLive hsl hsi]; exact hs)
    · exact hEmpty s (hsub s hs) ⟨hsl, hsi⟩

/-- **One orphan's detach keeps the leaf agreement**: the root keeps every leaf
slot outside the orphan's subtree and, while its ASID binds it, every
translation (the unmap pass erases those beneath afterwards), else every
translation not beneath the orphan (`VSpaceRoot.withoutSubtree`), so each kept
leaf slot reads the translations it read, through a table the step does not
write: the parent-entry write lands above the leaves. -/
theorem detachStep_preserves_leafEntriesAgree {c : SystemState}
    {o : SeLe4n.ObjId × PageTableInstall} {R : VSpaceRoot} (ws : List PhysicalWrite)
    (hInv : c.objects.invExt) (hRefs : tableRefsRecorded c) (hLink : tableLinkEntriesAgree c)
    (hLeaf : leafEntriesAgree c) (hR : c.objects[o.2.root]? = some (.vspaceRoot R))
    (hK : R.mappings.invExtK ∧ R.mappingEpochs.invExtK) (hPos : orphanPositionHeld c o) :
    leafEntriesAgree (writeSlotEntryState o.2.root o.2.level o.2.index 0 0
      (storeObjectState o.2.root (.vspaceRoot (detachedRoot c o.2.root R o.2 o.1))
        (recordPhysicalWrites c ws))) := by
  have hI0 : (recordPhysicalWrites c ws).objects.invExt := by
    rw [recordPhysicalWrites_objects]; exact hInv
  have hStore := storeObject_eq_storeObjectState o.2.root
    (.vspaceRoot (detachedRoot c o.2.root R o.2 o.1)) (recordPhysicalWrites c ws)
  generalize storeObjectState o.2.root (.vspaceRoot (detachedRoot c o.2.root R o.2 o.1))
    (recordPhysicalWrites c ws) = c1 at hStore ⊢
  have hS1 := storeObject_objects_eq _ _ _ _ hI0 hStore
  have hO1 : ∀ k, k ≠ o.2.root → c1.objects[k]? = c.objects[k]? := fun k hk => by
    rw [storeObject_objects_ne _ _ _ _ _ hk hI0 hStore, recordPhysicalWrites_objects]
  have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hI0 hStore
  have hE := Architecture.writeSlotEntry_eq_state o.2.root o.2.level o.2.index 0 0 c1
  generalize writeSlotEntryState o.2.root o.2.level o.2.index 0 0 c1 = c2 at hE ⊢
  have hNotRoot : ∀ (x : SeLe4n.ObjId) (X : VSpaceRoot) (s : PageTableSlot),
      c.objects[x]? = some (.vspaceRoot X) → s ∈ X.tables → s.table ≠ o.2.root := by
    intro x X s hx hs e
    obtain ⟨pt, hpt, -⟩ := hRefs x X s hx hs
    rw [e, hR] at hpt; cases hpt
  have hDet : ∀ s ∈ (detachedRoot c o.2.root R o.2 o.1).tables, s ∈ R.tables := fun s hs => by
    rw [detachedRoot_tables_eq] at hs; exact (mem_withoutSubtree.1 hs).1
  -- what the write leaves: the detached root, every other root as it was, and
  -- every table no parent slot of the orphan names as it was
  obtain ⟨R2, hR2, hR2t, hR2b, hR2m, hR2e, hBack, hOth⟩ : ∃ R2,
      c2.objects[o.2.root]? = some (.vspaceRoot R2) ∧
      R2.tables = (detachedRoot c o.2.root R o.2 o.1).tables ∧
      R2.tableBase = (detachedRoot c o.2.root R o.2 o.1).tableBase ∧
      R2.mappings = (detachedRoot c o.2.root R o.2 o.1).mappings ∧
      R2.mappingEpochs = (detachedRoot c o.2.root R o.2 o.1).mappingEpochs ∧
      (∀ (x : SeLe4n.ObjId) (X : VSpaceRoot), x ≠ o.2.root →
        c2.objects[x]? = some (.vspaceRoot X) → c.objects[x]? = some (.vspaceRoot X)) ∧
      (∀ k, k ≠ o.2.root → (∀ p ∈ R.tables, p.level + 1 = o.2.level → p.table ≠ k) →
        c2.objects[k]? = c.objects[k]?) := by
    rcases writeSlotEntry_cases hE with rfl | ⟨r1, -, hr1, hS⟩ | ⟨t, hL1, hPres, ht, hS⟩
    · exact ⟨_, hS1, rfl, rfl, rfl, rfl, fun x X hx hX => by rw [← hO1 x hx]; exact hX,
        fun k hk _ => hO1 k hk⟩
    · rw [hS1] at hr1; cases hr1
      have hN : ∀ k, k ≠ o.2.root → c2.objects[k]? = c.objects[k]? := fun k hk => by
        rw [storeObject_objects_ne _ _ _ _ _ hk hI1 hS, hO1 k hk]
      exact ⟨_, storeObject_objects_eq _ _ _ _ hI1 hS, tables_withTopEntry _ _ _ _,
        tableBase_withTopEntry _ _ _ _, mappings_withTopEntry _ _ _ _,
        mappingEpochs_withTopEntry _ _ _ _,
        fun x X hx hX => by rw [← hN x hx]; exact hX, fun k hk _ => hN k hk⟩
    · obtain ⟨r1, p, hr1, hpm, hpl, -, he⟩ := parentSlotTable_spec hPres
      rw [hS1] at hr1; cases hr1
      have hPR : parentSlotTable c1 o.2.root o.2.level o.2.index ≠ o.2.root := fun e => by
        rw [e, hS1] at ht; cases ht
      have hN : ∀ k, k ≠ parentSlotTable c1 o.2.root o.2.level o.2.index →
          c2.objects[k]? = c1.objects[k]? := fun k hk => storeObject_objects_ne _ _ _ _ _ hk hI1 hS
      refine ⟨_, by rw [hN _ (Ne.symm hPR)]; exact hS1, rfl, rfl, rfl, rfl, fun x X hx hX => ?_,
        fun k hk hp => by rw [hN k (by rw [← he]; exact (hp p (hDet p hpm) (by omega)).symm),
          hO1 k hk]⟩
      have hxP : x ≠ parentSlotTable c1 o.2.root o.2.level o.2.index := fun e => by
        rw [e, storeObject_objects_eq _ _ _ _ hI1 hS] at hX; cases hX
      rw [hN x hxP, hO1 x hx] at hX; exact hX
  intro rid Q hQ
  by_cases hr1 : rid = o.2.root
  · subst hr1
    rw [hR2] at hQ; cases hQ
    refine leavesAgree_withoutSubtree (hLink.1 _ R hR) (hLeaf _ R hR) hK
      (fun hB => let ⟨a, b, d, _⟩ := hPos R hR hB; ⟨a, b, d⟩)
      (by rw [hR2t, detachedRoot_tables]) (by rw [hR2b, detachedRoot_tableBase])
      (by rw [hR2m, hR2e]; unfold detachedRoot; split
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr ⟨rfl, rfl⟩)
      (fun hB s hs hl => ?_)
    have hs0 := hDet s (hR2t ▸ hs)
    obtain ⟨-, -, hl3, -⟩ := hPos R hR hB
    refine hOth _ (hNotRoot _ R s hR hs0) fun p hp hpl e => ?_
    have hps := (hRefs.unique hR hp hR hs0 e).2
    subst hps
    omega
  · have hX := hBack rid Q hr1 hQ
    refine leavesAgree_of_tablesKept (hLeaf rid Q hX) (fun s hs hl u hu => ?_)
    rw [← hOth _ (hNotRoot rid Q s hX hs) (fun p hp _ e => hr1 (hRefs.unique hX hs hR hp e.symm).1)]
    exact hu

/-- **One orphan's detach keeps the agreement and the table references**: the
root store, then the parent-entry write. -/
theorem detachStep_preserves_tableEntriesAgree {c : SystemState}
    {o : SeLe4n.ObjId × PageTableInstall} {R : VSpaceRoot} (ws : List PhysicalWrite)
    (hInv : c.objects.invExt) (hRefs : tableRefsRecorded c) (hA : tableEntriesAgree c)
    (hR : c.objects[o.2.root]? = some (.vspaceRoot R))
    (hK : R.mappings.invExtK ∧ R.mappingEpochs.invExtK)
    (hPos : orphanPositionHeld c o) :
    let c2 := writeSlotEntryState o.2.root o.2.level o.2.index 0 0
      (storeObjectState o.2.root (.vspaceRoot (detachedRoot c o.2.root R o.2 o.1))
        (recordPhysicalWrites c ws))
    c2.objects.invExt ∧ tableRefsRecorded c2 ∧ tableEntriesAgree c2 ∧ rootTablesShrink c c2 := by
  intro c2
  have hLeaf2 := detachStep_preserves_leafEntriesAgree ws hInv hRefs hA.1 hA.2 hR hK hPos
  have hI0 : (recordPhysicalWrites c ws).objects.invExt := by
    rw [recordPhysicalWrites_objects]; exact hInv
  have hStore := storeObject_eq_storeObjectState o.2.root
    (.vspaceRoot (detachedRoot c o.2.root R o.2 o.1)) (recordPhysicalWrites c ws)
  have hS1 := storeObject_objects_eq _ _ _ _ hI0 hStore
  have hO1 : ∀ k, k ≠ o.2.root → (storeObjectState o.2.root
      (.vspaceRoot (detachedRoot c o.2.root R o.2 o.1)) (recordPhysicalWrites c ws)).objects[k]? =
      c.objects[k]? := fun k hk => by
    rw [storeObject_objects_ne _ _ _ _ _ hk hI0 hStore, recordPhysicalWrites_objects]
  have hI1 := storeObject_preserves_objects_invExt _ _ _ _ hI0 hStore
  obtain ⟨hOth, hClr1, hBut, hRefs1⟩ := detachStore_entriesAgree hRefs hA.1 hR (hPos R hR)
    (detachedRoot_tables_eq _ _ _ _ _) (detachedRoot_tableBase _ _ _ _ _)
    (detachedRoot_topEntries _ _ _ _ _) hS1 hO1
  have hE := Architecture.writeSlotEntry_eq_state o.2.root o.2.level o.2.index 0 0
    (storeObjectState o.2.root (.vspaceRoot (detachedRoot c o.2.root R o.2 o.1))
      (recordPhysicalWrites c ws))
  refine ⟨writeSlotEntry_preserves_objects_invExt hI1 hE,
    tableRefsRecorded_writeSlotEntry hI1 hRefs1 hE,
    ⟨tableLinkEntriesAgree_of_clearEntry hI1 hRefs1 hS1 hBut hOth hClr1 hE, hLeaf2⟩,
    fun x Rf hRf => ?_⟩
  obtain ⟨r1, hr1, hEq⟩ := writeSlotEntry_root_back hI1 hE hRf
  have hT : Rf.tables = r1.tables := by rw [← hEq]
  have hb : Rf.tableBase = r1.tableBase := by rw [← hEq]
  by_cases hx : x = o.2.root
  · rw [hx, hS1] at hr1; cases hr1
    refine ⟨R, by rw [hx]; exact hR, hb.trans (detachedRoot_tableBase _ _ _ _ _), fun s hs => ?_⟩
    rw [hT, detachedRoot_tables_eq] at hs
    exact (mem_withoutSubtree.1 hs).1
  · rw [hO1 x hx] at hr1
    exact ⟨r1, hr1, hb, fun s hs => hT ▸ hs⟩

/-- **The table detach keeps the table entries agreeing with the table links**
and with the translations, and every slot's table recorded there, where each
orphan's position is held by it or by none. -/
theorem detachPageTablesState_preserves_tableEntriesAgree :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState), teardownWellFormed st →
      tableRefsRecorded st → tableEntriesAgree st → (∀ o ∈ os, orphanPositionHeld st o) →
      tableEntriesAgree (detachPageTablesState os st) ∧
        tableRefsRecorded (detachPageTablesState os st)
  | [], _, _, hRefs, hA, _ => ⟨hA, hRefs⟩
  | o :: rest, st, hW, hRefs, hA, hPos => by
    have hW1 := (detachPageTablesState_wellFormed [o] st hW).1
    unfold detachPageTablesState
    unfold detachPageTablesState at hW1
    cases hG : st.getVSpaceRoot? o.2.root with
    | none =>
      exact detachPageTablesState_preserves_tableEntriesAgree rest st hW hRefs hA
        (fun o' ho' => hPos o' (List.mem_cons_of_mem _ ho'))
    | some root =>
      rw [hG] at hW1
      have hRo := (SystemState.getVSpaceRoot?_eq_some_iff st _ root).1 hG
      obtain ⟨-, hRefs2, hA2, hSh⟩ := detachStep_preserves_tableEntriesAgree
        (detachWrites st root o.2 o.1) hW.1 hRefs hA hRo (hW.2.2.2.2.2.2.2.2 _ root hRo)
        (hPos o List.mem_cons_self)
      exact detachPageTablesState_preserves_tableEntriesAgree rest _ hW1 hRefs2 hA2
        (fun o' ho' => (hPos o' (List.mem_cons_of_mem _ ho')).of_shrink hA.1 hSh)

/-- **Every orphan the finalisation reads is installed where its record says**:
`pageTablesOrphaned` keeps only tables whose root still holds their slot. -/
theorem pageTablesOrphaned_live {named : List SeLe4n.ObjId} {s : SystemState}
    {o : SeLe4n.ObjId × PageTableInstall} (h : o ∈ pageTablesOrphaned named s) :
    ∃ root, s.getVSpaceRoot? o.2.root = some root ∧ o.2.slotFor o.1 ∈ root.tables := by
  have hLive : ∀ (id : SeLe4n.ObjId) (inst : PageTableInstall) (p : PageTableObject),
      s.getPageTable? id = some p → p.installedIn = some inst → pageTableInstallLive s id = true →
      ∃ root, s.getVSpaceRoot? inst.root = some root ∧ inst.slotFor id ∈ root.tables := by
    intro id inst p hp hi hl
    unfold pageTableInstallLive at hl
    rw [hp] at hl; dsimp only at hl; rw [hi] at hl; dsimp only at hl
    cases hR : s.getVSpaceRoot? inst.root with
    | none => rw [hR] at hl; cases hl
    | some root =>
      rw [hR] at hl
      exact ⟨root, rfl, by simpa using hl⟩
  unfold pageTablesOrphaned at h
  suffices hS : ∀ (l : List SeLe4n.ObjId) (acc : List (SeLe4n.ObjId × PageTableInstall)),
      (∀ q ∈ acc, ∃ root, s.getVSpaceRoot? q.2.root = some root ∧ q.2.slotFor q.1 ∈ root.tables) →
      ∀ q ∈ l.foldl (fun acc id =>
        if acc.any (·.1 == id) then acc
        else
          match s.getPageTable? id with
          | some p =>
            match p.installedIn with
            | some inst => if pageTableInstallLive s id then (id, inst) :: acc else acc
            | none => acc
          | none => acc) acc,
        ∃ root, s.getVSpaceRoot? q.2.root = some root ∧ q.2.slotFor q.1 ∈ root.tables from
    hS named [] (fun _ h => by cases h) o h
  intro l
  induction l with
  | nil => intro acc hA; exact hA
  | cons id rest ih =>
    intro acc hA
    simp only [List.foldl_cons]
    refine ih _ ?_
    split
    · exact hA
    · split
      · next p hp =>
        split
        · next inst hi =>
          split
          · next hl =>
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hLive _ _ p hp hi hl
            · exact hA q hq
          · exact hA
        · exact hA
      · exact hA

/-- **Every orphan the finalisation reads holds its position**, a level of the
walk, in a root whose table entries agree. -/
theorem pageTablesOrphaned_positionHeld {named : List SeLe4n.ObjId} {st : SystemState}
    (hA : tableLinkEntriesAgree st) :
    ∀ o ∈ pageTablesOrphaned named st, orphanPositionHeld st o := by
  intro o ho R hR hB
  obtain ⟨root, hG, hm⟩ := pageTablesOrphaned_live ho
  have hR0 := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hG
  have hEq : root = R := by rw [hR0] at hR; cases hR; rfl
  subst hEq
  have hTree := (hA.1 _ root hR0 hB).1
  obtain ⟨h1, h2, h3⟩ := hTree.2.2 _ hm
  exact ⟨.inl hm, h1, h2, h3⟩

/-- **The finalisation's detach keeps the table entries agreeing with the table
links**: every orphan it reads holds its position, so each root store leaves its
root agreeing but at the entry naming that position, and the entry write clears
it. -/
theorem detachPageTablesState_orphaned_preserves_tableEntriesAgree (named : List SeLe4n.ObjId)
    {st : SystemState} (hW : teardownWellFormed st) (hRefs : tableRefsRecorded st)
    (hA : tableEntriesAgree st) :
    tableEntriesAgree (detachPageTablesState (pageTablesOrphaned named st) st) ∧
      tableRefsRecorded (detachPageTablesState (pageTablesOrphaned named st) st) :=
  detachPageTablesState_preserves_tableEntriesAgree _ st hW hRefs hA
    (pageTablesOrphaned_positionHeld hA.1)

-- ============================================================================
-- A detached table stays stale; only a clear table is installed
-- ============================================================================

/-- **The table install reads only a table installed nowhere**: its guard
refuses a table whose record names a slot. -/
theorem pageTableMap_ok_installedIn_none {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    ∃ t, st.getPageTable? tableId = some t ∧ t.installedIn = none := by
  obtain ⟨t, -, -, -, -, hT, -, hI, -⟩ := pageTableMap_ok tableId rootId vaddr st st' h
  exact ⟨t, hT, by simp only [PageTableObject.installedIn, hI]; rfl⟩

/-- **A table whose record names a slot is never installed again**: the detach
leaves an orphan's record naming the slot it was detached from, so the install
refuses the orphan until a reset or a retype builds a new table there. -/
theorem pageTableMap_refuses_recorded {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st : SystemState} {t : PageTableObject} (hT : st.getPageTable? tableId = some t)
    (hI : t.installedIn ≠ none) (st' : SystemState) :
    pageTableMap tableId rootId vaddr st ≠ .ok ((), st') := fun h => by
  obtain ⟨t', hT', hN⟩ := pageTableMap_ok_installedIn_none h
  rw [hT] at hT'
  cases hT'
  exact hI hN

/-- **The table install installs only a clear table**: one installed nowhere,
which, where every table installed nowhere has every entry invalid, has every
entry invalid. -/
theorem pageTableMap_installs_clear {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hClear : clearTablesInvalid st)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    ∃ t, st.getPageTable? tableId = some t ∧ t.installedIn = none ∧
      ∀ j, t.entries.entryIs j 0 0 := by
  obtain ⟨t, hT, hN⟩ := pageTableMap_ok_installedIn_none h
  exact ⟨t, hT, hN, hClear tableId t ((SystemState.getPageTable?_eq_some_iff _ _ _).1 hT) hN⟩

/-- **A write of roots and page-table entries keeps every table's record**. -/
theorem vspaceObjectOnlyWrite.installedIn_back {st st' : SystemState}
    (h : vspaceObjectOnlyWrite st st') {oid : SeLe4n.ObjId} {t' : PageTableObject}
    (ht : st'.objects[oid]? = some (.pageTable t')) :
    ∃ t, st.objects[oid]? = some (.pageTable t) ∧ t'.installedIn = t.installedIn := by
  obtain ⟨t, h1, hq⟩ := h.pageTable_back ht
  refine ⟨t, h1, ?_⟩
  rw [← hq]
  rfl

/-- **The finalisation clears no table's record**: as seL4's `finaliseCap`
clears nothing in a page table it detaches, every table after it carries the
record it carried before, so an orphan's record still names the slot it was
detached from. -/
theorem finaliseDestroyedCapabilities_keepsRecords {ec : Concurrency.CoreId}
    {named : List SeLe4n.ObjId} {pages : List MappedPage} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st'))
    {oid : SeLe4n.ObjId} {t' : PageTableObject} (ht : st'.objects[oid]? = some (.pageTable t')) :
    ∃ t, st.objects[oid]? = some (.pageTable t) ∧ t'.installedIn = t.installedIn :=
  (finaliseDestroyedCapabilities_ok_frame ec named pages st st' hInv h).2.1.installedIn_back ht

/-- **A retype builds a table clear**: installed nowhere, with every entry
invalid. -/
theorem untypedNextPageTable_clear (ut : UntypedObject) (idx : Nat) :
    (untypedNextPageTable ut idx).installedIn = none ∧
      ∀ j, (untypedNextPageTable ut idx).entries.entryIs j 0 0 :=
  ⟨rfl, fun j => TableEntries.fresh_entryIs () j⟩

/-- **Every table a carve makes is clear.** -/
theorem CarveRequest.object_pageTable_clear {untypedId childId : SeLe4n.ObjId}
    {ut : UntypedObject} {idx : Nat} {req : CarveRequest} {t : PageTableObject}
    (h : req.object untypedId childId ut idx = .pageTable t) :
    t.installedIn = none ∧ ∀ j, t.entries.entryIs j 0 0 := by
  cases req <;> simp only [CarveRequest.object, KernelObject.pageTable.injEq] at h
  all_goals first
    | (subst h; exact untypedNextPageTable_clear ut idx)
    | (cases h)

end SeLe4n.Kernel
