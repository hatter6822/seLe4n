-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Platform.Boot.BootTableCoverage
import SeLe4n.Platform.Boot.InitialThreads

/-!
# The checked boot establishes the table facts

WS-SX SX53.3 part 3.4: the boot's started stage (`bootFromPlatformCheckedStartedFor`)
ends in a state where every translation has its tables
(`bootFromPlatformCheckedStartedFor_mappingsCovered`), every slot names a table
recorded there (`bootFromPlatformCheckedStartedFor_tableRefsRecorded`) and every
address space's table entries agree with its table links
(`bootFromPlatformCheckedStartedFor_tableEntriesAgree`), the last with its
leaf clause (WS-SX SX53.3 part 3.5.3).

Up to the root-server stage no page table exists and every address space holds
no table (`tablesAbsent`): a configured root passes `bootSafeUserVSpaceRootCheck`
(no slot, no mapping, every top-level entry invalid), the kernel's root passes
`bootSafeVSpaceRootCheck` (no slot, no table page), and the idle threads, the
starts and the interrupt nodes store threads and CNodes.  The root-server stage
keeps the three facts (`SeLe4n.Platform.Boot.RootServerCoverage`,
`SeLe4n.Platform.Boot.BootTableCoverage`), and the linking writes derivation
links alone.

These are facts of the boot's result, the base case of the per-transition
preservation theorems; they are not a whole-kernel invariant.
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.RobinHood

-- ============================================================================
-- No table before the root-server stage
-- ============================================================================

/-- **No page table, and every address space holds no table**: no slot, and,
where it has a table page, no translation, no mapping epoch and every top-level
entry invalid. -/
def tablesAbsent (st : SystemState) : Prop :=
  (∀ (id : SeLe4n.ObjId) (t : PageTableObject), st.objects[id]? ≠ some (.pageTable t)) ∧
  ∀ (id : SeLe4n.ObjId) (r : VSpaceRoot), st.objects[id]? = some (.vspaceRoot r) →
    r.tables = [] ∧
      (r.tableBase.isSome = true → (∀ v : SeLe4n.VAddr, r.mappings[v]? = none) ∧
        (∀ v : SeLe4n.VAddr, r.mappingEpochs[v]? = none) ∧ ∀ j, r.topEntries.entryIs j 0 0)

/-- **A state with no table meets the three table facts.** -/
theorem tableFacts_of_tablesAbsent {st : SystemState} (h : tablesAbsent st) :
    mappingsCovered st ∧ tableRefsRecorded st ∧ tableEntriesAgree st := by
  obtain ⟨hP, hR⟩ := h
  refine ⟨fun id r hr hB v e hv => ?_, fun id r s hr hs => ?_, ⟨fun id r hr hB => ?_,
    fun id t ht => absurd ht (hP id t)⟩, fun id r hr hB => ?_⟩
  · rw [((hR id r hr).2 hB).1 v] at hv; cases hv
  · rw [(hR id r hr).1] at hs; cases hs
  · obtain ⟨hT, hE⟩ := hR id r hr
    have hW : ∀ l i, slotEntryWords st r l i = (0, 0) := fun l i =>
      slotEntryWords_of_not_mem fun s hs => by rw [hT] at hs; cases hs
    refine ⟨?_, fun j _ => ?_, fun s hs => by rw [hT] at hs; cases hs⟩
    · unfold VSpaceRoot.slotsTree
      rw [hT]
      exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · rw [hW]; exact (hE hB).2.2 j
  · obtain ⟨hT, hE⟩ := hR id r hr
    refine ⟨fun v e hv => ?_, fun v n hv => ?_, fun s hs => by rw [hT] at hs; cases hs⟩
    · rw [(hE hB).1 v] at hv; cases hv
    · rw [(hE hB).2.1 v] at hv; cases hv

/-- **A step that stores only objects other than page tables, and only roots
with no slot and no table page, keeps the state free of tables.** -/
theorem tablesAbsent_of_objects {st st' : SystemState} (h : tablesAbsent st)
    (hS : ∀ (k : SeLe4n.ObjId) (o : KernelObject), st'.objects[k]? = some o → st.objects[k]? = some o ∨
      ((∀ t, o ≠ .pageTable t) ∧ ∀ r : VSpaceRoot, o = .vspaceRoot r → r.tables = [] ∧ r.tableBase = none)) :
    tablesAbsent st' := by
  refine ⟨fun id t ht => ?_, fun id r hr => ?_⟩
  · rcases hS id _ ht with hO | ⟨hN, -⟩
    · exact h.1 id t hO
    · exact hN t rfl
  · rcases hS id _ hr with hO | ⟨-, hN⟩
    · exact h.2 id r hO
    · obtain ⟨hT, hB⟩ := hN r rfl
      exact ⟨hT, fun h' => by rw [hB] at h'; cases h'⟩

/-- An object other than a thread's root or a table. -/
private theorem storesNoTable_of_tcb {o : KernelObject} (t : TCB) (h : o = .tcb t) :
    (∀ p, o ≠ .pageTable p) ∧ ∀ r : VSpaceRoot, o = .vspaceRoot r → r.tables = [] ∧ r.tableBase = none := by
  subst h; exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩

/-- **The configured objects hold no table**: the object check refuses every
page table, and admits a root only with no slot, no mapping and every top-level
entry invalid (`bootSafeUserVSpaceRootCheck`). -/
theorem bootFromPlatform_tablesAbsent (config : PlatformConfig)
    (hCfg : config.initialObjects.all (fun entry => bootSafeObjectCheck entry.obj) = true) :
    tablesAbsent (bootFromPlatform config).state := by
  have hE : ∀ (k : SeLe4n.ObjId) (o : KernelObject), (bootFromPlatform config).state.objects[k]? = some o →
      ∃ e ∈ config.initialObjects, e.obj = o ∧ bootSafeObjectCheck o = true := fun k o hk => by
    obtain ⟨e, he, -, rfl⟩ := bootFromPlatform_objects_of_config config k o hk
    exact ⟨e, he, rfl, List.all_eq_true.mp hCfg e he⟩
  refine ⟨fun id t ht => ?_, fun id r hr => ?_⟩
  · obtain ⟨-, -, -, hc⟩ := hE id _ ht
    cases hc
  · obtain ⟨e, -, hO, hc⟩ := hE id _ hr
    obtain ⟨-, -, hSize, hT, -, hVac, hTop⟩ :=
      (SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeUserVSpaceRootCheck_iff r).1 hc
    refine ⟨hT, fun _ => ⟨fun v => ?_, fun v => ?_, hTop⟩⟩
    · rw [RHTable_getElem?_eq_get?]
      exact RHTable.get?_none_of_size_zero r.mappings (e.hMappings r hO) hSize v
    · rw [RHTable_getElem?_eq_get?]
      exact RHTable.get?_none_of_vacant r.mappingEpochs hVac v

/-- The kernel's root holds no slot and no table page, and the install stores
it alone. -/
theorem installBootVSpaceRoot_tablesAbsent (ist : IntermediateState) (id : SeLe4n.ObjId)
    (vsr : VSpaceRoot) (hM : vsr.mappings.invExt) (hT : vsr.tables = []) (hB : vsr.tableBase = none)
    (h : tablesAbsent ist.state) : tablesAbsent (installBootVSpaceRoot ist id vsr hM).state := by
  refine tablesAbsent_of_objects h fun k o hk => ?_
  by_cases hEq : id = k
  · subst hEq
    rw [installBootVSpaceRoot_objects_lookup] at hk
    cases hk
    exact .inr ⟨fun _ e => (by cases e), fun r e => by cases e; exact ⟨hT, hB⟩⟩
  · rw [installBootVSpaceRoot_objects_ne _ _ _ _ _ hEq] at hk
    exact .inl hk

/-- The idle threads are threads. -/
theorem foldl_storeIdleThread_tablesAbsent (L : List SeLe4n.Kernel.Concurrency.CoreId)
    (ist : IntermediateState) (h : tablesAbsent ist.state) :
    tablesAbsent (L.foldl storeIdleThread ist).state := by
  refine tablesAbsent_of_objects h fun k o hk => ?_
  rcases foldl_storeIdleThread_objects_cases L ist k o hk with hPre | ⟨c, -, hO⟩
  · exact .inl hPre
  · exact .inr (storesNoTable_of_tcb _ hO)

/-- A start rewrites a thread. -/
theorem startInitialThread_tablesAbsent (ist : IntermediateState) (tid : SeLe4n.ThreadId)
    (h : tablesAbsent ist.state) : tablesAbsent (startInitialThread ist tid).state := by
  refine tablesAbsent_of_objects h fun k o hk => ?_
  rcases startInitialThreadOnCore_objects_cases ist.state tid ist.hAllTables.objects.1 k o hk with
    hPre | ⟨_, t', -, hO, -⟩
  · exact .inl hPre
  · exact .inr (storesNoTable_of_tcb _ hO)

/-- The interrupt nodes are CNodes. -/
theorem installIrqNodes_tablesAbsent (n : Nat) (ist : IntermediateState)
    (h : tablesAbsent ist.state) : tablesAbsent (installIrqNodes n ist).state := by
  refine tablesAbsent_of_objects h fun k o hk => ?_
  rw [installIrqNodes_objects] at hk
  split at hk
  · cases hk; exact .inr ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
  · exact .inl hk

-- ============================================================================
-- The linking
-- ============================================================================

/-- **The linking keeps the three table facts**: it writes derivation links
alone, so every root and every page table is as it was. -/
theorem linkBootCapabilities_tableFacts (config : PlatformConfig) (ist : IntermediateState)
    (h : mappingsCovered ist.state ∧ tableRefsRecorded ist.state ∧ tableEntriesAgree ist.state) :
    mappingsCovered (linkBootCapabilities config ist).state ∧
      tableRefsRecorded (linkBootCapabilities config ist).state ∧
      tableEntriesAgree (linkBootCapabilities config ist).state := by
  have hA := linkBootCapabilities_agree config ist
  have hK := tableLinksKept_of_agree hA
  have hR : ∀ (id : SeLe4n.ObjId) (r : VSpaceRoot),
      (linkBootCapabilities config ist).state.objects[id]? = some (.vspaceRoot r) →
      ist.state.objects[id]? = some (.vspaceRoot r) := fun id r => (vspaceRoot_iff_of_agree hA id r).1
  exact ⟨mappingsCovered_of_frame h.1 hR,
    tableRefsRecorded_of_frame h.2.1 hR (fun id t => (hK.2 id t).2),
    tableEntriesAgree_of_tableLinksKept hK h.2.2⟩

-- ============================================================================
-- The checked boot
-- ============================================================================

/-- **The checked boot's result holds no table**: the configured objects pass
the object check, the kernel's root passes its own (no slot, no table page), and
enabling interrupts writes no object. -/
theorem bootFromPlatformChecked_tablesAbsent (config : PlatformConfig) (ist : IntermediateState)
    (h : bootFromPlatformChecked config = .ok ist) : tablesAbsent ist.state := by
  obtain ⟨-, hSafe, hShape⟩ := bootFromPlatformChecked_ok_shape config ist h
  obtain ⟨-, hRoot⟩ := bootFromPlatformChecked_ok_vspaceGates config ist h
  have hB := bootFromPlatform_tablesAbsent config hSafe
  rcases hShape with ⟨-, rfl⟩ | ⟨entry, hE, rfl⟩
  · exact tablesAbsent_of_objects hB fun k o hk => by
      rw [bootEnableInterruptsOp_objects_eq] at hk; exact .inl hk
  · unfold bootVSpaceRootSafe at hRoot
    rw [hE] at hRoot
    have hI := installBootVSpaceRoot_tablesAbsent _ entry.id entry.root entry.hMappings
      (SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRootCheck_noTables hRoot)
      (SeLe4n.Platform.RPi5.VSpaceBoot.bootSafeVSpaceRootCheck_noTablePage hRoot) hB
    exact tablesAbsent_of_objects hI fun k o hk => by
      rw [bootEnableInterruptsOp_objects_eq] at hk; exact .inl hk

/-- **The started stage meets the three table facts**: no table exists through
the interrupt nodes, the root-server stage keeps the facts, and the linking
writes derivation links alone. -/
theorem bootFromPlatformCheckedStartedFor_tableFacts
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    mappingsCovered ist.state ∧ tableRefsRecorded ist.state ∧ tableEntriesAgree ist.state := by
  obtain ⟨base, started, hBase, hStart, rfl⟩ := bootFromPlatformCheckedStartedFor_ok cores config ist h
  have hBaseAbsent : tablesAbsent base.state ∧ config.wellFormed = true := by
    cases hChecked : bootFromPlatformChecked config with
    | error e =>
      rw [bootFromPlatformCheckedWithIdleThreadsFor_rejects_invalid cores config e hChecked] at hBase
      cases hBase
    | ok ist0 =>
      rw [bootFromPlatformCheckedWithIdleThreadsFor_map_ok cores config ist0 hChecked
        (bootFromPlatformCheckedWithIdleThreadsFor_ok_affinitiesDeclared cores config base hBase)
        (bootFromPlatformCheckedWithIdleThreadsFor_ok_nodup cores config base hBase)] at hBase
      injection hBase with hBase
      subst hBase
      exact ⟨foldl_storeIdleThread_tablesAbsent _ _ (bootFromPlatformChecked_tablesAbsent config ist0 hChecked),
        (bootFromPlatformChecked_ok_shape config ist0 hChecked).1⟩
  have hStarted := startInitialThreads_induct (fun i => tablesAbsent i.state)
    (fun i tid _ hP => startInitialThread_tablesAbsent i tid hP) _ _ _ hStart hBaseAbsent.1
  have hI := tableFacts_of_tablesAbsent
    (installIrqNodes_tablesAbsent (irqNodeLineCount config) started hStarted)
  have hShapeI := installIrqNodes_bootStartShape
    (bootFromPlatformCheckedStartedFor_irqNodesFresh cores config base started hBase hStart)
    (startInitialThreads_induct bootStartShape
      (fun ist tid hs hP => startInitialThread_preserves_bootStartShape ist tid hs hP)
      _ _ _ hStart (bootFromPlatformCheckedWithIdleThreadsFor_bootStartShape cores config base hBase))
  exact linkBootCapabilities_tableFacts config _
    ⟨installRootServer_preserves_mappingsCovered config _ hI.1,
      installRootServer_preserves_tableRefsRecorded config _ hI.2.1,
      installRootServer_preserves_tableEntriesAgree config _ hI.2.1 hI.1
        (fun _ vs h => ((hShapeI.1 _ _ h).1.2.2.2.2.1 vs rfl).2.2.2.1)
        (rootServerBufferAligned_of_wellFormed hBaseAbsent.2) hI.2.2⟩

/-- **Every translation of the boot's address spaces has its tables.** -/
theorem bootFromPlatformCheckedStartedFor_mappingsCovered
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    mappingsCovered ist.state :=
  (bootFromPlatformCheckedStartedFor_tableFacts cores config ist h).1

/-- **Every slot of the boot's address spaces names a table recorded there.** -/
theorem bootFromPlatformCheckedStartedFor_tableRefsRecorded
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    tableRefsRecorded ist.state :=
  (bootFromPlatformCheckedStartedFor_tableFacts cores config ist h).2.1

/-- **The boot's address spaces' table entries agree with their table links.** -/
theorem bootFromPlatformCheckedStartedFor_tableEntriesAgree
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist) :
    tableEntriesAgree ist.state :=
  (bootFromPlatformCheckedStartedFor_tableFacts cores config ist h).2.2

end SeLe4n.Platform.Boot
