-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Platform.Boot.RootServerCoverage
import SeLe4n.Kernel.TableEntryLifecycle

/-!
# The root-server stage keeps the table entries agreeing

WS-SX SX53.3 part 3.3, second half: the root-server stage writes the entries
of the tables it installs (`rootServerTableLinks`, `rootServerTable`), as
seL4's `create_it_pt_cap` stores each table's entry in the table above it, so
the stage keeps the table entries agreeing with the table links
(`installRootServer_preserves_tableEntriesAgree`): the address space it writes
held no slot, so every top entry was invalid, and gains its three tables with
the walk's entries written; every other root's slots name tables the stage
does not write.

WS-SX SX53.3 part 3.5.3: the leaf clause too
(`rootServerVSpace_leavesAgree`): the address space, its translations having
their tables (`mappingsCovered`), mapped nothing before the stage, and gains
the buffer's translation, whose descriptor the level-3 table holds at the
buffer's leaf entry, as seL4's `map_it_frame_cap` stores the PTE; the buffer is
page aligned by the configuration's placement check
(`rootServerBufferAligned_of_wellFormed`).
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model
open SeLe4n.Model.Builder
open SeLe4n.Kernel
open SeLe4n.Kernel.Architecture

-- ============================================================================
-- The root-server stage writes its tables' entries
-- ============================================================================

/-- The words at a slot a tree holds: its table's descriptor and object. -/
theorem slotEntryWords_of_mem {st : SystemState} {root : VSpaceRoot} (hT : root.slotsTree)
    {s : PageTableSlot} (hs : s ∈ root.tables) {pt : PageTableObject}
    (hp : st.getPageTable? s.table = some pt) :
    slotEntryWords st root s.level s.index = (tableDescriptorValue pt.base, tableEntryObjectWord s.table) := by
  unfold slotEntryWords; rw [slotAt?_of_mem hT hs]; dsimp only; rw [hp]; rfl

/-- The words at a position no slot holds are zero. -/
theorem slotEntryWords_of_not_mem {st : SystemState} {root : VSpaceRoot} {l i : Nat}
    (h : ∀ s ∈ root.tables, ¬ (s.level = l ∧ s.index = i)) : slotEntryWords st root l i = (0, 0) := by
  apply slotEntryWords_of_slotAt?_none
  unfold VSpaceRoot.slotAt?
  exact List.find?_eq_none.2 fun s hs => by simpa using h s hs

/-- **An address space agrees after a step that leaves every table its slots
name as it was.** -/
theorem entriesAgree_of_slotTables {st st' : SystemState} {r : VSpaceRoot} (h : r.entriesAgree st)
    (hRefs : ∀ s ∈ r.tables, ∃ pt, st.objects[s.table]? = some (.pageTable pt))
    (hS : ∀ s ∈ r.tables, ∀ pt, st.objects[s.table]? = some (.pageTable pt) →
      st'.objects[s.table]? = some (.pageTable pt)) : r.entriesAgree st' := by
  have hEq : ∀ s ∈ r.tables, st'.objects[s.table]? = st.objects[s.table]? := fun s hs => by
    obtain ⟨pt, hpt⟩ := hRefs s hs; rw [hS s hs pt hpt, hpt]
  intro hBase
  obtain ⟨h0, h1, h2⟩ := h hBase
  have hW : ∀ l i, slotEntryWords st' r l i = slotEntryWords st r l i := fun l i =>
    slotEntryWords_congr (fun s hs => by unfold SystemState.getPageTable?; rw [hEq s hs]) l i
  refine ⟨h0, fun j hj => by rw [hW]; exact h1 j hj, fun s hs hl t ht j hj => ?_⟩
  rw [hW]; exact h2 s hs hl t (by rw [← hEq s hs]; exact ht) j hj

/-- The next level's index on the walk, read at its nine low bits. -/
theorem indexOf_succ_eq {l : Nat} (hl : 1 ≤ l) (hl3 : l < 3) (v : SeLe4n.VAddr) :
    PageTableSlot.indexOf l v * 512 + PageTableSlot.indexOf (l + 1) v % 512 =
      PageTableSlot.indexOf (l + 1) v := by
  have h := indexOf_shift (L := l) (l := l + 1) (by omega) (by omega) v
  rw [show 9 * (l + 1 - l) = 9 by omega] at h
  rw [← h]; exact shiftRight9_mul_add _

/-- A level-1 or level-2 table on the buffer's walk holds one written entry,
the next level's. -/
theorem rootServerTable_entries_of_lt {r : RootServerReservation} {vsId : SeLe4n.ObjId} {l : Nat}
    (hl : l < 3) :
    (rootServerTable r vsId l).entries = (TableEntries.fresh ()).writeEntry
      (PageTableSlot.indexOf (l + 1) r.bufferVAddr) (tableDescriptorWord (r.pageAddr (l + 1)))
      (tableEntryObjectWord (r.objId (l + 1))) := by
  unfold rootServerTable; rw [if_pos hl]; rfl

/-- **The root task's address space agrees with its three tables**: its top
level names the level-1 table at the walk's index, each of the level-1 and
level-2 tables names the next at the walk's index, and every other entry is
invalid. -/
theorem rootServerVSpace_entriesAgree {st : SystemState} {r : RootServerReservation}
    {vsId : SeLe4n.ObjId} {vs : VSpaceRoot} (hNoSlot : vs.tables = [])
    (hTop : ∀ j, vs.topEntries.entryIs j 0 0) (hCanon : r.bufferVAddr.isCanonical = true)
    (hTab : ∀ l, 1 ≤ l → l ≤ 3 →
      st.objects[r.objId l]? = some (.pageTable (rootServerTable r vsId l))) :
    (rootServerVSpace r vs).entriesAgree st := by
  intro _
  have hTabs : (rootServerVSpace r vs).tables =
      [rootServerTableSlot r 1, rootServerTableSlot r 2, rootServerTableSlot r 3] := by
    simp [rootServerVSpace, rootServerTableLinks, hNoSlot]
  have hG : ∀ l, 1 ≤ l → l ≤ 3 → st.getPageTable? (r.objId l) = some (rootServerTable r vsId l) :=
    fun l a b => (SystemState.getPageTable?_eq_some_iff _ _ _).2 (hTab l a b)
  have hIdx : ∀ s ∈ (rootServerVSpace r vs).tables,
      s.index = PageTableSlot.indexOf s.level r.bufferVAddr ∧ 1 ≤ s.level ∧ s.level ≤ 3 := by
    intro s hs
    rw [hTabs] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> exact ⟨rfl, by simp [rootServerTableSlot], by simp [rootServerTableSlot]⟩
  have hTree : (rootServerVSpace r vs).slotsTree := by
    refine ⟨fun a ha b hb hl hi => ?_, fun s hs hl => ?_, fun s hs => ?_⟩
    · rw [hTabs] at ha hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | rfl | exact absurd hl (by simp [rootServerTableSlot])
    · rw [hTabs] at hs ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact absurd hl (by simp [rootServerTableSlot])
      · refine ⟨rootServerTableSlot r 1, by simp, rfl, ?_⟩
        have h := indexOf_shift (L := 1) (l := 2) (by omega) (by omega) r.bufferVAddr
        exact h.symm
      · refine ⟨rootServerTableSlot r 2, by simp, rfl, ?_⟩
        have h := indexOf_shift (L := 2) (l := 3) (by omega) (by omega) r.bufferVAddr
        exact h.symm
    · obtain ⟨-, h1, h3⟩ := hIdx s hs
      rw [hTabs] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      refine ⟨h1, h3, fun hl1 => ?_⟩
      rcases hs with rfl | rfl | rfl
      · exact indexOf_one_lt hCanon
      · exact absurd hl1 (by simp [rootServerTableSlot])
      · exact absurd hl1 (by simp [rootServerTableSlot])
  have hLevel : ∀ l, 1 ≤ l → l < 3 → ∀ j, j < 512 → (rootServerTable r vsId l).entries.entryIs j
      (slotEntryWords st (rootServerVSpace r vs) (l + 1)
        (PageTableSlot.indexOf l r.bufferVAddr * 512 + j)).1
      (slotEntryWords st (rootServerVSpace r vs) (l + 1)
        (PageTableSlot.indexOf l r.bufferVAddr * 512 + j)).2 := by
    intro l h1 h3 j hj
    have hS := indexOf_succ_eq h1 h3 r.bufferVAddr
    rw [rootServerTable_entries_of_lt h3]
    by_cases hjx : j = PageTableSlot.indexOf (l + 1) r.bufferVAddr % 512
    · subst hjx
      rw [hS]
      have hm : rootServerTableSlot r (l + 1) ∈ (rootServerVSpace r vs).tables := by
        rw [hTabs]; rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl <;> simp
      have hw : slotEntryWords st (rootServerVSpace r vs) (l + 1)
          (PageTableSlot.indexOf (l + 1) r.bufferVAddr) = _ :=
        slotEntryWords_of_mem hTree hm (hG (l + 1) (by omega) (by omega))
      rw [hw, rootServerTable_base]
      exact (entryIs_mod _ _ _ _).2 (TableEntries.writeEntry_entryIs_self _ _ _ _)
    · rw [slotEntryWords_of_not_mem fun s hs ⟨hsl, hsi⟩ => by
        have hx := (hIdx s hs).1
        rw [hsl] at hx
        omega]
      refine (TableEntries.entryIs_writeEntry_ne _ _ _ _ _ ?_).2 (TableEntries.fresh_entryIs () j)
      rw [Nat.mod_eq_of_lt hj]; exact fun e => hjx e.symm
  refine ⟨hTree, fun j hj => ?_, fun s hs hl t ht j hj => ?_⟩
  · show (vs.topEntries.writeEntry (PageTableSlot.indexOf 1 r.bufferVAddr)
      (tableDescriptorWord (r.pageAddr 1)) (tableEntryObjectWord (r.objId 1))).entryIs j _ _
    have h1 := indexOf_one_lt hCanon
    by_cases hj1 : j = PageTableSlot.indexOf 1 r.bufferVAddr
    · subst hj1
      have hm : rootServerTableSlot r 1 ∈ (rootServerVSpace r vs).tables := by rw [hTabs]; simp
      have hw : slotEntryWords st (rootServerVSpace r vs) 1
          (PageTableSlot.indexOf 1 r.bufferVAddr) = _ :=
        slotEntryWords_of_mem hTree hm (hG 1 (by decide) (by decide))
      rw [hw, rootServerTable_base]
      exact TableEntries.writeEntry_entryIs_self _ _ _ _
    · rw [slotEntryWords_of_not_mem fun s hs ⟨hsl, hsi⟩ => by
        have hx := (hIdx s hs).1
        rw [hsl] at hx
        exact hj1 (hsi.symm.trans hx)]
      refine (TableEntries.entryIs_writeEntry_ne _ _ _ _ _ ?_).2 (hTop j)
      rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt h1]; exact fun e => hj1 e.symm
  · rw [hTabs] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · have ht' : st.objects[r.objId 1]? = some (.pageTable t) := ht
      rw [hTab 1 (by decide) (by decide)] at ht'; cases ht'
      exact hLevel 1 (by decide) (by decide) j hj
    · have ht' : st.objects[r.objId 2]? = some (.pageTable t) := ht
      rw [hTab 2 (by decide) (by decide)] at ht'; cases ht'
      exact hLevel 2 (by decide) (by decide) j hj
    · exact absurd hl (by simp [rootServerTableSlot])

/-- The level-3 table on the buffer's walk holds one written entry, the
buffer's leaf. -/
theorem rootServerTable_entries_three (r : RootServerReservation) (vsId : SeLe4n.ObjId) :
    (rootServerTable r vsId 3).entries = (TableEntries.fresh ()).writeEntry
      (leafEntryIndex r.bufferVAddr) (userPageDescriptorValue (r.pageAddr 0) rootServerBufferPerms)
      0 := by
  unfold rootServerTable; rw [if_neg (by decide)]; rfl

/-- **The root task's address space agrees with its leaf table**: its one
translation, the buffer's, is page aligned, and the level-3 table on the
buffer's walk holds the buffer page's descriptor at the buffer's leaf entry and
an invalid entry at every other, as the address space maps nothing else. -/
theorem rootServerVSpace_leavesAgree {st : SystemState} {r : RootServerReservation}
    {vsId : SeLe4n.ObjId} {vs : VSpaceRoot} (hNoSlot : vs.tables = [])
    (hvs : vs.mappings.invExt) (hNoMap : ∀ v : SeLe4n.VAddr, vs.mappings[v]? = none)
    (hvE : vs.mappingEpochs.invExt) (hNoEp : ∀ v : SeLe4n.VAddr, vs.mappingEpochs[v]? = none)
    (hAl : r.bufferVAddr.toNat % SeLe4n.pageBytes = 0)
    (hTab3 : st.objects[r.objId 3]? = some (.pageTable (rootServerTable r vsId 3))) :
    (rootServerVSpace r vs).leavesAgree st := by
  intro _
  have hM : ∀ v : SeLe4n.VAddr, v ≠ r.bufferVAddr → (rootServerVSpace r vs).mappings[v]? = none :=
    fun v hv => by
      show (vs.mappings.insert r.bufferVAddr (r.pageAddr 0, rootServerBufferPerms)).get? v = none
      rw [SeLe4n.Kernel.RobinHood.RHTable.get_after_insert_ne _ _ _ _
        (fun e => hv (eq_of_beq e).symm) hvs]
      exact hNoMap v
  have hD : mappingDescriptorWord (rootServerVSpace r vs) r.bufferVAddr =
      userPageDescriptorValue (r.pageAddr 0) rootServerBufferPerms := by
    unfold mappingDescriptorWord VSpaceRoot.lookup
    rw [show (rootServerVSpace r vs).mappings[r.bufferVAddr]? =
        some (r.pageAddr 0, rootServerBufferPerms) from
      SeLe4n.Kernel.RobinHood.RHTable.get_after_insert_eq _ _ _ hvs]
  have hE : ∀ v : SeLe4n.VAddr, v ≠ r.bufferVAddr →
      (rootServerVSpace r vs).mappingEpochs[v]? = none := fun v hv => by
    show (vs.mappingEpochs.insert r.bufferVAddr 0).get? v = none
    rw [SeLe4n.Kernel.RobinHood.RHTable.get_after_insert_ne _ _ _ _
      (fun e => hv (eq_of_beq e).symm) hvE]
    exact hNoEp v
  have hEB : mappingEpochWord (rootServerVSpace r vs) r.bufferVAddr = 0 :=
    mappingEpochWord_of_some (n := 0)
      (SeLe4n.Kernel.RobinHood.RHTable.get_after_insert_eq _ _ _ hvE)
  refine ⟨fun v e hv => ?_, fun v n hv => ?_, fun s hs hl t ht j hj => ?_⟩
  · by_cases hb : v = r.bufferVAddr
    · subst hb; exact hAl
    · rw [hM v hb] at hv; cases hv
  · by_cases hb : v = r.bufferVAddr
    · subst hb
      exact ⟨_, SeLe4n.Kernel.RobinHood.RHTable.get_after_insert_eq _ _ _ hvs⟩
    · rw [hE v hb] at hv; cases hv
  · have hTabs : (rootServerVSpace r vs).tables =
        [rootServerTableSlot r 1, rootServerTableSlot r 2, rootServerTableSlot r 3] := by
      simp [rootServerVSpace, rootServerTableLinks, hNoSlot]
    rw [hTabs] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact absurd hl (by simp [rootServerTableSlot])
    · exact absurd hl (by simp [rootServerTableSlot])
    have ht' : st.objects[r.objId 3]? = some (.pageTable t) := ht
    rw [hTab3] at ht'; cases ht'
    rw [rootServerTable_entries_three]
    have hI3 : leafEntryIndex r.bufferVAddr >>> 9 = PageTableSlot.indexOf 3 r.bufferVAddr := by
      rw [← indexOf_three_leafPageVAddr, leafPageVAddr_leafEntryIndex hAl]
    show TableEntries.entryIs _ j (mappingDescriptorWord (rootServerVSpace r vs)
      (leafPageVAddr (PageTableSlot.indexOf 3 r.bufferVAddr * 512 + j)))
      (mappingEpochWord (rootServerVSpace r vs)
        (leafPageVAddr (PageTableSlot.indexOf 3 r.bufferVAddr * 512 + j)))
    by_cases hjx : j = leafEntryIndex r.bufferVAddr % 512
    · subst hjx
      rw [(leafPageVAddr_eq_iff hAl hj).2 ⟨hI3, rfl⟩, hD, hEB]
      exact (entryIs_mod _ _ _ _).2 (TableEntries.writeEntry_entryIs_self _ _ _ _)
    · have hne : leafPageVAddr (PageTableSlot.indexOf 3 r.bufferVAddr * 512 + j) ≠ r.bufferVAddr :=
        fun e => hjx ((leafPageVAddr_eq_iff hAl hj).1 e).2.symm
      rw [mappingDescriptorWord_of_none (hM _ hne), mappingEpochWord_of_none (hE _ hne)]
      refine (TableEntries.entryIs_writeEntry_ne _ _ _ _ _ ?_).2 (TableEntries.fresh_entryIs () j)
      rw [Nat.mod_eq_of_lt hj]; exact fun e => hjx e.symm

/-- **A well-formed configuration's root-server buffer is page aligned**
(`rootServerVAddrPlaced`, inside the sixteenth `wellFormed` conjunct). -/
theorem rootServerBufferAligned_of_wellFormed {config : PlatformConfig}
    (h : config.wellFormed = true) :
    ∀ r, config.rootServer = some r → r.bufferVAddr.toNat % SeLe4n.pageBytes = 0 := by
  intro r hr
  have hP : rootServerPlaced config = true := by
    simp_all only [PlatformConfig.wellFormed, Bool.and_eq_true]
  simp only [rootServerPlaced, hr, rootServerVAddrPlaced, Bool.and_eq_true, beq_iff_eq] at hP
  exact hP.2.1

/-- **The root server's stage at a reservation keeps the table entries
agreeing**: the address space it writes held no slot, so every top entry was
invalid and, its translations having their tables, it mapped nothing; it gains
the three tables with their links written (`rootServerVSpace_entriesAgree`) and
the buffer's translation with its leaf entry written
(`rootServerVSpace_leavesAgree`); every other root's slots name tables the
stage does not write; the tables it stores are installed. -/
theorem installRootServerAt_preserves_tableEntriesAgree (r : RootServerReservation)
    (ist : IntermediateState) (hR : tableRefsRecorded ist.state) (hCov : mappingsCovered ist.state)
    (hEI : ∀ (id : SeLe4n.ObjId) (vs : VSpaceRoot),
      ist.state.objects[id]? = some (.vspaceRoot vs) → vs.mappingEpochs.invExt)
    (hAl : r.bufferVAddr.toNat % SeLe4n.pageBytes = 0) (hA : tableEntriesAgree ist.state) :
    tableEntriesAgree (installRootServerAt r ist).state := by
  rcases installRootServerAt_cases r ist with e | ⟨t, cn, vs, hvs, hT, hCn, hV, hI, e⟩
  · rw [e]; exact hA
  have hObj : ∀ k, (installRootServerAt r ist).state.objects[k]? =
      rootServerObjects r t cn vs (fun k => ist.state.objects[k]?) k := fun k => by
    rw [e, recordBootPhysicalWrites_objects, createEntries_rootServerEntries_objects hvs hT hCn hV hI]
  obtain ⟨-, hFresh, hBase, hNoSlot, -, -, -, -, -, -, hCanon, -⟩ := rootServerInstallable_spec hI
  have hOld : ∀ (oid : SeLe4n.ObjId) (pt : PageTableObject),
      ist.state.objects[oid]? = some (.pageTable pt) →
      (installRootServerAt r ist).state.objects[oid]? = some (.pageTable pt) := by
    intro oid pt hp
    rw [hObj oid, rootServerObjects_other]
    · exact hp
    · intro i hi e; rw [e, (hFresh i hi).2.2] at hp; cases hp
    · intro e; rw [e, hV] at hp; cases hp
    · intro e; rw [e, hCn] at hp; cases hp
    · intro e; rw [e, hT] at hp; cases hp
  have hTop : ∀ j, vs.topEntries.entryIs j 0 0 := by
    intro j
    obtain ⟨-, h1, -⟩ := hA.1.1 _ vs hV hBase
    have hw : ∀ i, slotEntryWords ist.state vs 1 i = (0, 0) := fun i =>
      slotEntryWords_of_not_mem fun s hs => by rw [hNoSlot] at hs; cases hs
    have := h1 (j % 512) (Nat.mod_lt _ (by decide))
    rw [hw] at this
    exact (entryIs_mod _ _ _ _).1 this
  have hNoMap := mappings_none_of_noSlots (hCov _ vs hV) hBase hNoSlot
  refine ⟨⟨fun k R hr => ?_, fun id p hp hIn j => ?_⟩, fun k R hr => ?_⟩
  · rw [hObj k] at hr
    unfold rootServerObjects at hr
    split at hr
    · cases hr
    split at hr
    · cases hr
    split at hr
    · cases hr
    split at hr
    · cases hr
    split at hr
    · cases hr
      exact rootServerVSpace_entriesAgree hNoSlot hTop hCanon fun l h1 h3 => by
        rw [hObj]; exact rootServerObjects_table _ h1 h3
    split at hr
    · cases hr
    split at hr
    · cases hr
    · exact entriesAgree_of_slotTables (hA.1.1 k R hr)
        (fun s hs => by obtain ⟨pt, hpt, -⟩ := hR k R s hr hs; exact ⟨pt, hpt⟩)
        (fun s _ pt hpt => hOld _ pt hpt)
  · rw [hObj id] at hp
    unfold rootServerObjects at hp
    split at hp
    · cases hp
    split at hp
    · cases hp; rw [rootServerTable_installedIn] at hIn; cases hIn
    split at hp
    · cases hp; rw [rootServerTable_installedIn] at hIn; cases hIn
    split at hp
    · cases hp; rw [rootServerTable_installedIn] at hIn; cases hIn
    split at hp
    · cases hp
    split at hp
    · cases hp
    split at hp
    · cases hp
    · exact hA.1.2 id p hp hIn j
  · rw [hObj k] at hr
    unfold rootServerObjects at hr
    split at hr
    · cases hr
    split at hr
    · cases hr
    split at hr
    · cases hr
    split at hr
    · cases hr
    split at hr
    · cases hr
      refine rootServerVSpace_leavesAgree hNoSlot hvs hNoMap (hEI _ vs hV) (fun v => ?_) hAl
        (by rw [hObj]; exact rootServerObjects_table _ (by decide) (by decide))
      cases hn : vs.mappingEpochs[v]? with
      | none => rfl
      | some n =>
        obtain ⟨e, he⟩ := (hA.2 _ vs hV hBase).2.1 v n hn
        rw [hNoMap v] at he; cases he
    split at hr
    · cases hr
    split at hr
    · cases hr
    · refine leavesAgree_of_tablesKept (hA.2 k R hr) (fun s hs _ t' ht' => ?_)
      obtain ⟨pt, hpt, -⟩ := hR k R s hr hs
      rw [hOld _ pt hpt] at ht'; cases ht'; exact hpt

/-- **The root server's stage keeps the table entries agreeing**, its
reservation's buffer page aligned (`rootServerBufferAligned_of_wellFormed`). -/
theorem installRootServer_preserves_tableEntriesAgree (config : PlatformConfig)
    (ist : IntermediateState) (hR : tableRefsRecorded ist.state) (hCov : mappingsCovered ist.state)
    (hEI : ∀ (id : SeLe4n.ObjId) (vs : VSpaceRoot),
      ist.state.objects[id]? = some (.vspaceRoot vs) → vs.mappingEpochs.invExt)
    (hAl : ∀ r, config.rootServer = some r → r.bufferVAddr.toNat % SeLe4n.pageBytes = 0)
    (hA : tableEntriesAgree ist.state) :
    tableEntriesAgree (installRootServer config ist).state := by
  unfold installRootServer
  split
  · exact hA
  · next r hr => exact installRootServerAt_preserves_tableEntriesAgree r ist hR hCov hEI (hAl r hr) hA

end SeLe4n.Platform.Boot
