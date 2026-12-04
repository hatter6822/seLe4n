-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.State
import SeLe4n.Kernel.Architecture.HardwareTables
import SeLe4n.Kernel.Architecture.TableSubtreeErase
import SeLe4n.Kernel.Architecture.PerCoreTlbModel

/-!
# Intermediate page tables — seL4's `seL4_ARM_PageTable_Map` / `_Unmap`

**WS-BP BP7.1 (`v0.36.12`).**  A carved address space (`VSpaceRoot.tableBase =
some _`) owns its top-level table page and nothing below it.  A 48-bit,
4 KiB-granule walk passes through three more levels, and each is a page of RAM
someone must provide — in seL4, a `seL4_ARM_PageTable` object the address
space's owner carves from an untyped and installs with
`seL4_ARM_PageTable_Map`.  This module is those two operations.

* `pageTableMap tableId rootId vaddr` installs the table at the **shallowest
  level the walk to `vaddr` is missing** (`VSpaceRoot.missingLevel?`), so a table
  is never installed beneath an absent one and the three levels come in order.
  It writes both sides of the install together: the root gains the slot
  (`VSpaceRoot.tables`) and the table records where it sits
  (`PageTableObject.installedIn`).  A table installs in one place at a time
  (`.invalidCapability`, seL4's "already mapped"); a root the boot configured
  owns no page for a table to hang from (`.invalidArgument`); an address outside
  the 48-bit space has no walk (`.addressOutOfBounds`); and a walk already
  complete has nowhere to put another table (`.targetSlotOccupied`, seL4's
  `seL4_DeleteFirst`).
* `pageTableUnmap tableId` is seL4's `performPageTableInvocationUnmap`
  (WS-SX SX42.1): it removes the slot and clears the record **even while
  something still translates through the table**.  The table and every table
  installed beneath it leave the root, each detached table's page is zeroed
  (seL4's `clearMemory` of the table), the translations and epochs whose walk
  passed through it are erased from the root (`VSpaceRoot.withoutSubtree`), and
  the address space's ASID is invalidated, as `unmapPageTable` invalidates it.
  The deeper tables keep a stale record, as the final delete's detach leaves
  them.  As in seL4, the frame capabilities whose mappings passed through the
  table keep their records, which leaves the records stale (seL4's
  `capFMappedASID`), and a stale record is dead: its epoch is gone from the
  root and a frame never reuses an epoch, so no reader takes it for live
  (`pageTableUnmap_ok_recordsDead`, D71).  Until `v0.37.72` the unmap refused
  (`.revocationRequired`) while anything translated through the table.

**The root is the truth.**  A table is installed exactly when the root its
record names holds the slot the record names (`pageTableInstallLive`).  The
finalisation writes roots only, so the tables it takes out keep a stale record;
every reader asks the live question, so a stale record reads as installed
nowhere.

A frame is mapped into a carved address space only where the walk is complete
(`Architecture.asidTranslationReady`, read by the live `.vspaceMap` arm).
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- Addresses a thread's translation tables may cover: the user window
(`VAddr.inUserWindow`, WS-BP BP7.2) — canonical, and past level-0 entry 0,
which every user root gives to the kernel's own window.  A table installed for a
lower address would take that slot. -/
def pageTableAddressable (vaddr : SeLe4n.VAddr) : Bool :=
  vaddr.inUserWindow

/-- An address a table may cover is canonical: past the user top is refused
first (`pageTableMap`), so the user window's check never meets it. -/
theorem pageTableAddressable_isCanonical {vaddr : SeLe4n.VAddr}
    (h : pageTableAddressable vaddr = true) : vaddr.isCanonical = true := by
  simp only [pageTableAddressable, SeLe4n.VAddr.inUserWindow, Bool.and_eq_true,
    decide_eq_true_eq] at h
  simp only [SeLe4n.VAddr.isCanonical, decide_eq_true_eq]
  exact h.2

/-- **A slot lies beneath the install `inst`**: a deeper level whose index,
shifted up to `inst`'s level, is `inst`'s — a table the walk reaches only
through the one installed at `inst`. -/
def _root_.SeLe4n.Model.PageTableInstall.coversSlot (inst : PageTableInstall)
    (s : PageTableSlot) : Bool :=
  inst.level < s.level && s.index >>> (9 * (s.level - inst.level)) == inst.index

/-- **The table an install record names is still in use**: the root maps an
address whose walk passes through it, or holds a deeper table beneath it. -/
noncomputable def pageTableInUse (root : VSpaceRoot) (inst : PageTableInstall) : Bool :=
  root.mappings.fold (init := false)
      (fun acc vaddr _ => acc || PageTableSlot.indexOf inst.level vaddr == inst.index) ||
    root.tables.any inst.coversSlot

/-- WS-ZA ZA5.4: whether a mapping in `slots`, from slot `i` on, has its
level-`level` index equal to `index`, read slot by slot so no predicate closure
is built. -/
def mappingsIndexedFrom {β : Type} (slots : Array (Option (RobinHood.RHEntry SeLe4n.VAddr β)))
    (level index i : Nat) : Bool :=
  if h : i < slots.size then
    match slots[i] with
    | some e => if PageTableSlot.indexOf level e.key == index then true
      else mappingsIndexedFrom slots level index (i + 1)
    | none => mappingsIndexedFrom slots level index (i + 1)
  else false
  termination_by slots.size - i

theorem mappingsIndexedFrom_eq {β : Type} (slots : Array (Option (RobinHood.RHEntry SeLe4n.VAddr β)))
    (level index i : Nat) :
    mappingsIndexedFrom slots level index i =
      (slots.toList.drop i).any (fun s => s.any (fun e => PageTableSlot.indexOf level e.key == index)) := by
  unfold mappingsIndexedFrom
  split
  · rename_i h
    rw [List.drop_eq_getElem_cons (by simpa using h), List.any_cons, Array.getElem_toList,
      ← mappingsIndexedFrom_eq slots level index (i + 1)]
    split
    · rename_i e heq
      simp only [heq, Option.any_some]
      cases PageTableSlot.indexOf level e.key == index <;> rfl
    · rename_i heq
      simp only [heq, Option.any_none, Bool.false_or]
  · rename_i h
    rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt h)]
    rfl
  termination_by slots.size - i

/-- The root's slot an install record names, for the table `tableId`. -/
def _root_.SeLe4n.Model.PageTableInstall.slotFor (inst : PageTableInstall)
    (tableId : SeLe4n.ObjId) : PageTableSlot :=
  { level := inst.level, index := inst.index, table := tableId }

/-- **Is the table installed?**  The root is the truth and the table's record a
pointer to where to look: the table is installed exactly when its record names a
root and that root holds the slot the record names, for this table.  A record
whose root no longer holds that slot is **stale** — what a finalisation leaves
behind when it takes a table out of an address space without writing the table
(`finalisePageTables`) — and reads as not installed everywhere: `.pageTableMap`
installs such a table again, `.pageTableUnmap` clears its record, and its final
delete owes no detach. -/
noncomputable def pageTableInstallLive (st : SystemState) (tableId : SeLe4n.ObjId) : Bool :=
  match st.getPageTable? tableId with
  | some table =>
    match table.installedIn with
    | some inst => (st.getVSpaceRoot? inst.root).any (·.tables.contains (inst.slotFor tableId))
    | none => false
  | none => false

/-- WS-ZA ZA5.4: `pageTableInstallLive` with the slot compared field by field
(`VSpaceRoot.slotHeldIn`), so the slot record is not built
(`pageTableInstallLive_eq_loop`). -/
def pageTableInstallLiveLoop (st : SystemState) (tableId : SeLe4n.ObjId) : Bool :=
  match st.getPageTable? tableId with
  | some table =>
    match table.installedIn with
    | some inst =>
      match st.getVSpaceRoot? inst.root with
      | some root => VSpaceRoot.slotHeldIn inst.level inst.index tableId root.tables
      | none => false
    | none => false
  | none => false

@[csimp] theorem pageTableInstallLive_eq_loop :
    @pageTableInstallLive = @pageTableInstallLiveLoop := by
  funext st tableId
  unfold pageTableInstallLive pageTableInstallLiveLoop
  split
  · split
    · cases st.getVSpaceRoot? _ <;> simp [VSpaceRoot.slotHeldIn_eq, PageTableInstall.slotFor]
    · rfl
  · rfl

/-- **Does a capability name an installed page table?** -/
def capabilityNamesInstalledPageTable (st : SystemState) (cap : Capability) : Bool :=
  match cap.target with
  | .object id => pageTableInstallLive st id
  | _ => false

/-- **Does any slot of `cn` hold a capability naming an installed page table?**
Destroying the last such capability owes taking the table out of its address
space (`finaliseDestroyedCapabilities`), which a CNode's destruction by retype
does not perform — so the retype refuses a CNode for which this holds, as it
refuses one holding a frame capability's mapping record.  Delete those
capabilities first. -/
def cnodeHoldsInstalledPageTableCap (st : SystemState) (cn : CNode) : Bool :=
  !(cn.allSlots fun _ cap => !capabilityNamesInstalledPageTable st cap)

/-- The mappings of `root` whose walk passes through the table installed at
`inst` — the pages that stop translating when that table leaves the walk. -/
def pageTableMappingsBeneath (root : VSpaceRoot) (inst : PageTableInstall) :
    List MappedPage :=
  root.mappings.fold (init := []) (fun acc vaddr e =>
    if PageTableSlot.indexOf inst.level vaddr == inst.index then
      { asid := root.asid, vaddr := vaddr, paddr := e.1 } :: acc
    else acc)

/-- The root once the table `table` at `inst`, and every table installed beneath
it, has left the walk.  The deeper tables' own records go stale rather than
being written, which is what keeps this a write to one object. -/
def _root_.SeLe4n.Model.VSpaceRoot.withoutTablesBeneath (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) : VSpaceRoot :=
  let keep := fun (s : PageTableSlot) => !(s == inst.slotFor table) && !inst.coversSlot s
  { root with tables := root.tables.filter keep }

/-- **WS-BP BP7.2: the physical writes taking `table` and everything beneath it
out of `root` owes** — the parent entry cleared, every detached table's page
zeroed (a detached table may be installed again later, and its page must then
hold nothing it translated before), and the address space's ASID invalidated,
since the walk caches intermediate levels. -/
def detachWrites (st : SystemState) (root : VSpaceRoot) (inst : PageTableInstall)
    (table : SeLe4n.ObjId) : List PhysicalWrite :=
  let removed := root.tables.filter fun s => s == inst.slotFor table || inst.coversSlot s
  (slotStore? st (root.withoutTablesBeneath inst table) inst.level inst.index).toList ++
    removed.filterMap (fun s => (st.getPageTable? s.table).map fun t => .zeroPage t.base) ++
    [.invalidateAsid root.asid]

/-- **WS-SX SX42.1: the root once the table `table` at `inst` has been
unmapped** — the table and every table beneath it out of the walk
(`withoutTablesBeneath`), and every translation and epoch whose walk passed
through it erased (`eraseBeneath`, fuelled by each table's own size). -/
def _root_.SeLe4n.Model.VSpaceRoot.withoutSubtree (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) : VSpaceRoot :=
  { root.withoutTablesBeneath inst table with
    mappings := eraseBeneath inst.level inst.index root.mappings.size root.mappings
    mappingEpochs := eraseBeneath inst.level inst.index root.mappingEpochs.size
      root.mappingEpochs }

theorem withoutSubtree_asid (root : VSpaceRoot) (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    (root.withoutSubtree inst table).asid = root.asid := rfl

/-- The unmap only removes translations. -/
theorem withoutSubtree_mappings_sub {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} (hK : root.mappings.invExtK) {v : SeLe4n.VAddr}
    {e : SeLe4n.PAddr × PagePermissions}
    (h : (root.withoutSubtree inst table).mappings[v]? = some e) : root.mappings[v]? = some e :=
  eraseBeneath_get?_sub _ _ _ _ hK h

/-- The unmap only removes epochs. -/
theorem withoutSubtree_mappingEpochs_sub {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} (hK : root.mappingEpochs.invExtK) {v : SeLe4n.VAddr} {n : Nat}
    (h : (root.withoutSubtree inst table).mappingEpochs[v]? = some n) :
    root.mappingEpochs[v]? = some n :=
  eraseBeneath_get?_sub _ _ _ _ hK h

/-- The unmap only removes table slots. -/
theorem withoutSubtree_tables_sub {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} {s : PageTableSlot}
    (h : s ∈ (root.withoutSubtree inst table).tables) : s ∈ root.tables :=
  (List.mem_filter.mp h).1

/-- **No translation beneath the unmapped table survives.** -/
theorem withoutSubtree_mappings_beneath {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} (hK : root.mappings.invExtK) {v : SeLe4n.VAddr}
    (hv : addressBeneath inst.level inst.index v = true) :
    (root.withoutSubtree inst table).mappings[v]? = none :=
  eraseBeneath_get?_beneath _ _ hv _ _ hK (Nat.le_refl _)

/-- **No epoch beneath the unmapped table survives.** -/
theorem withoutSubtree_mappingEpochs_beneath {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} (hK : root.mappingEpochs.invExtK) {v : SeLe4n.VAddr}
    (hv : addressBeneath inst.level inst.index v = true) :
    (root.withoutSubtree inst table).mappingEpochs[v]? = none :=
  eraseBeneath_get?_beneath _ _ hv _ _ hK (Nat.le_refl _)

/-- Every translation outside the unmapped table stays. -/
theorem withoutSubtree_mappings_of_not {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} (hK : root.mappings.invExtK) {v : SeLe4n.VAddr}
    (hv : addressBeneath inst.level inst.index v = false) :
    (root.withoutSubtree inst table).mappings[v]? = root.mappings[v]? :=
  eraseBeneath_get?_of_not _ _ hv _ _ hK

/-- The unmap keeps the mapping tables well formed. -/
theorem withoutSubtree_invExtK {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} (hK : root.mappings.invExtK ∧ root.mappingEpochs.invExtK) :
    (root.withoutSubtree inst table).mappings.invExtK ∧
      (root.withoutSubtree inst table).mappingEpochs.invExtK :=
  ⟨eraseBeneath_invExtK _ _ _ _ hK.1, eraseBeneath_invExtK _ _ _ _ hK.2⟩

/-- The table's record once installed at `(root, level, index)`. -/
def _root_.SeLe4n.Model.PageTableObject.installedAt (table : PageTableObject) (root : SeLe4n.ObjId)
    (level index : Nat) : PageTableObject :=
  { table with installed := true, installRoot := root, installLevel := level, installIndex := index }

/-- The root once it holds `table` at `(level, index)`. -/
def _root_.SeLe4n.Model.VSpaceRoot.withTableSlot (root : VSpaceRoot) (level index : Nat)
    (table : SeLe4n.ObjId) : VSpaceRoot :=
  { root with tables := root.tables ++ [PageTableSlot.mk level index table] }

/-- The root once the slot `inst` names for `table` is removed. -/
noncomputable def _root_.SeLe4n.Model.VSpaceRoot.withoutTableSlot (root : VSpaceRoot) (inst : PageTableInstall)
    (table : SeLe4n.ObjId) : VSpaceRoot :=
  let keep := fun (s : PageTableSlot) =>
    !(s.level == inst.level && s.index == inst.index && s.table == table)
  { root with tables := root.tables.filter keep }

/-- The address space a `.pageTableMap` names at MR0: its argument capability
`0` (seL4's `decodeARMPageTableInvocation` answers a VSpace capability that names
no address space `invalidCapNumber = 1`). -/
def pageTableMapRootCapNumber : UInt64 := 1

/-- **`seL4_ARM_PageTable_Map`**: install the page table `tableId` in the address
space `rootId` at the shallowest level the walk to `vaddr` is missing. -/
def pageTableMap (tableId rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr) : Kernel Unit :=
  fun st =>
    match st.getPageTable? tableId, st.getVSpaceRoot? rootId with
    | none, _ => .error (.invalidCapability 0)
    | _, none => .error (.invalidCapability pageTableMapRootCapNumber)
    | some table, some root =>
      if pageTableInstallLive st tableId then .error (.invalidCapability 0)
      -- WS-SX SX53.2 part 3: seL4's `isValidNativeRoot` — an address space no
      -- ASID names (`capVSIsMapped` clear) is `InvalidCapability 1`.
      else if root.asid = SeLe4n.ASID.invalid then
        .error (.invalidCapability pageTableMapRootCapNumber)
      else if root.tableBase.isNone then .error (.invalidArgument 0)
      -- seL4's `decodeARMPageTableInvocation`: an address past the user top
      -- (`vaddr > USER_TOP`) is `seL4_InvalidArgument` naming argument 0.
      else if !vaddr.isCanonical then .error (.invalidArgument 0)
      else if !pageTableAddressable vaddr then .error .addressOutOfBounds
      else
        match root.missingLevel? vaddr with
        | none => .error .targetSlotOccupied
        | some level =>
          let index := PageTableSlot.indexOf level vaddr
          match storeObject tableId (.pageTable (table.installedAt rootId level index)) st with
          | .error e => .error e
          | .ok ((), st1) =>
            -- WS-BP BP7.2: the parent entry now names the table's page.
            storeObject rootId (.vspaceRoot (root.withTableSlot level index tableId))
              (recordPhysicalWrites st1
                (slotStore? st1 (root.withTableSlot level index tableId) level index).toList)

/-- WS-SX SX42.1: **the detach's writes performed** on the state the table's
store left: recorded on the ledger (`detachWrites`), and the address space's
entries retired on the scalar TLB view and on every core's
(`tlbInvalidateAsidBroadcast`), as the `TLBI ASIDE1IS` its last write names
retires them on the hardware.  Out of line, so the root the unmap stores next
is not live while the state is written. -/
@[noinline, reducible] def performDetachWrites (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) : SystemState :=
  tlbInvalidateAsidBroadcast (recordPhysicalWrites st (detachWrites st root inst table)) root.asid

/-- **`seL4_ARM_PageTable_Unmap`** (seL4's `performPageTableInvocationUnmap`):
take the table `tableId` out of the address space it is installed in, with
everything that translated through it (`VSpaceRoot.withoutSubtree`), its page
and every detached table's page zeroed and the ASID invalidated
(`detachWrites`), on the hardware and on every core's modelled view
(`performDetachWrites`).  A table installed nowhere is left as it is — seL4 answers
that call with success too. -/
def pageTableUnmap (tableId : SeLe4n.ObjId) : Kernel Unit :=
  fun st =>
    match st.getPageTable? tableId with
    | none => .error (.invalidCapability 0)
    | some table =>
      match table.installedIn with
      | none => .ok ((), st)
      | some inst =>
        match st.getVSpaceRoot? inst.root with
        | none =>
          -- The root is gone (retired with the table's own subtree); only the
          -- record is left to clear.
          storeObject tableId (.pageTable table.uninstalled) st
        | some root =>
          if root.tables.contains (inst.slotFor tableId) then
            match storeObject tableId (.pageTable table.uninstalled) st with
            | .error e => .error e
            | .ok ((), st1) =>
              -- WS-BP BP7.2: the parent entry is cleared; WS-SX SX42.1: every
              -- detached table's page is zeroed and the translations beneath
              -- it erased, and the walk caches the address space's
              -- intermediate levels, so its ASID is invalidated, on every core
              -- (`TLBI ASIDE1IS`), which the modelled views follow.
              storeObject inst.root (.vspaceRoot (root.withoutSubtree inst tableId))
                (performDetachWrites st1 root inst tableId)
          else
            -- A stale record (`pageTableInstallLive`): the root no longer holds
            -- the table, so only the record is left to clear.
            storeObject tableId (.pageTable table.uninstalled) st

/-- A successful install is two stores: the table, recording where it now sits,
then the root, gaining the slot. -/
theorem pageTableMap_ok (tableId rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr)
    (st st' : SystemState) (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    ∃ table root level st1,
      st.getPageTable? tableId = some table ∧ st.getVSpaceRoot? rootId = some root ∧
      pageTableInstallLive st tableId = false ∧ root.tableBase.isSome ∧ pageTableAddressable vaddr = true ∧
      root.missingLevel? vaddr = some level ∧
      storeObject tableId (.pageTable (table.installedAt rootId level
        (PageTableSlot.indexOf level vaddr))) st = .ok ((), st1) ∧
      storeObject rootId (.vspaceRoot (root.withTableSlot level
        (PageTableSlot.indexOf level vaddr) tableId))
        (recordPhysicalWrites st1 (slotStore? st1 (root.withTableSlot level
          (PageTableSlot.indexOf level vaddr) tableId) level
          (PageTableSlot.indexOf level vaddr)).toList) = .ok ((), st') := by
  unfold pageTableMap at h
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at h; cases h
  | some table =>
    cases hR : st.getVSpaceRoot? rootId with
    | none => rw [hT, hR] at h; cases h
    | some root =>
      rw [hT, hR] at h
      simp only at h
      cases hI : pageTableInstallLive st tableId with
      | true => rw [hI] at h; simp at h
      | false =>
        rw [hI] at h
        by_cases hV : root.asid = SeLe4n.ASID.invalid
        · simp [hV] at h
        simp only [hV, ↓reduceIte] at h
        cases hB : root.tableBase with
        | none => rw [hB] at h; simp at h
        | some _ =>
          rw [hB] at h
          cases hC : vaddr.isCanonical with
          | false => rw [hC] at h; simp at h
          | true =>
          rw [hC] at h
          cases hA : pageTableAddressable vaddr with
          | false => rw [hA] at h; simp at h
          | true =>
            rw [hA] at h
            simp only [Option.isNone_some, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte] at h
            cases hL : root.missingLevel? vaddr with
            | none => rw [hL] at h; cases h
            | some level =>
              rw [hL] at h
              simp only at h
              cases hS : storeObject tableId _ st with
              | error e => rw [hS] at h; cases h
              | ok p =>
                obtain ⟨⟨⟩, st1⟩ := p
                rw [hS] at h
                exact ⟨table, root, level, st1, rfl, rfl, rfl, by simp [hB], rfl, hL, hS, h⟩

/-- WS-SX SX53.2 part 3: **a table is installed only in an address space an
ASID names.** -/
theorem pageTableMap_root_named {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} {root : VSpaceRoot}
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st'))
    (hR : st.getVSpaceRoot? rootId = some root) : root.asid ≠ SeLe4n.ASID.invalid := by
  intro hV
  unfold pageTableMap at h
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at h; cases h
  | some table =>
    rw [hT, hR] at h
    simp only at h
    cases hI : pageTableInstallLive st tableId with
    | true => rw [hI] at h; simp at h
    | false => rw [hI] at h; simp [hV] at h

/-- **The install lands where the walk was missing**: after a successful
`pageTableMap` the root holds the table at the level the walk to `vaddr` lacked,
and the table records that slot. -/
theorem pageTableMap_ok_installed (tableId rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr)
    (st st' : SystemState) (hObjInv : st.objects.invExt)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    ∃ table root level,
      st.getPageTable? tableId = some table ∧ st.getVSpaceRoot? rootId = some root ∧
      root.missingLevel? vaddr = some level ∧
      st'.objects[rootId]? = some (.vspaceRoot (root.withTableSlot level
        (PageTableSlot.indexOf level vaddr) tableId)) ∧
      st'.objects[tableId]? = some (.pageTable (table.installedAt rootId level
        (PageTableSlot.indexOf level vaddr))) := by
  obtain ⟨table, root, level, st1, hT, hR, -, -, -, hL, hS1, hS2⟩ :=
    pageTableMap_ok tableId rootId vaddr st st' h
  have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hS1
  have hNe : tableId ≠ rootId := by
    intro hEq; subst hEq
    rw [SystemState.getPageTable?_eq_some_iff] at hT; rw [SystemState.getVSpaceRoot?_eq_some_iff] at hR
    rw [hT] at hR; cases hR
  refine ⟨table, root, level, hT, hR, hL, storeObject_objects_eq (recordPhysicalWrites st1 _) _ _ _ hInv1 hS2, ?_⟩
  rw [storeObject_objects_ne (recordPhysicalWrites st1 _) _ _ _ _ hNe hInv1 hS2]
  have hTab := storeObject_objects_eq _ _ _ _ hObjInv hS1
  exact hTab

/-- **WS-SX SX42.1: what an unmap of an installed table writes**: the root
the table was installed in, without the table, the tables beneath it and the
translations that passed through it; the table, its record cleared; nothing
else. -/
theorem pageTableUnmap_ok_live {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hObjInv : st.objects.invExt) {table : PageTableObject} {inst : PageTableInstall}
    {root : VSpaceRoot} (hT : st.getPageTable? tableId = some table)
    (hI : table.installedIn = some inst) (hR : st.getVSpaceRoot? inst.root = some root)
    (hLive : root.tables.contains (inst.slotFor tableId) = true)
    (h : pageTableUnmap tableId st = .ok ((), st')) :
    st'.objects[inst.root]? = some (.vspaceRoot (root.withoutSubtree inst tableId)) ∧
      st'.objects[tableId]? = some (.pageTable table.uninstalled) ∧
      ∀ k, k ≠ inst.root → k ≠ tableId → st'.objects[k]? = st.objects[k]? := by
  simp only [pageTableUnmap, hT, hI, hR, hLive, ↓reduceIte] at h
  cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
  | error e => rw [hS1] at h; cases h
  | ok p =>
    obtain ⟨⟨⟩, st1⟩ := p
    rw [hS1] at h
    have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hS1
    have hInv1' : (tlbInvalidateAsidBroadcast
        (recordPhysicalWrites st1 (detachWrites st1 root inst tableId)) root.asid).objects.invExt := by
      rw [tlbInvalidateAsidBroadcast_objects, recordPhysicalWrites_objects]; exact hInv1
    have hNe : tableId ≠ inst.root := by
      intro hEq
      rw [SystemState.getPageTable?_eq_some_iff] at hT
      rw [SystemState.getVSpaceRoot?_eq_some_iff] at hR
      rw [hEq, hR] at hT; cases hT
    refine ⟨storeObject_objects_eq _ _ _ _ hInv1' h, ?_, fun k hk1 hk2 => ?_⟩
    · rw [storeObject_objects_ne _ _ _ _ _ hNe hInv1' h, tlbInvalidateAsidBroadcast_objects,
        recordPhysicalWrites_objects]
      exact storeObject_objects_eq _ _ _ _ hObjInv hS1
    · rw [storeObject_objects_ne _ _ _ _ _ hk1 hInv1' h, tlbInvalidateAsidBroadcast_objects,
        recordPhysicalWrites_objects]
      exact storeObject_objects_ne _ _ _ _ _ hk2 hObjInv hS1

/-- A store over a page table, of a page table, leaves every ASID's resolution,
the TLB views and the shootdown state as they are. -/
theorem storeObject_pageTable_tlbFrame {st st1 : SystemState} {tableId : SeLe4n.ObjId}
    {table t : PageTableObject} (hObjInv : st.objects.invExt)
    (hTo : st.objects[tableId]? = some (.pageTable table))
    (hS : storeObject tableId (.pageTable t) st = .ok ((), st1)) :
    (∀ a, resolveAsidRoot st1 a = resolveAsidRoot st a) ∧ st1.perCoreTlb = st.perCoreTlb ∧
      st1.tlbShootdown = st.tlbShootdown ∧ st1.tlb = st.tlb := by
  have hA : st1.asidTable = st.asidTable := by
    rw [storeObject_asidTable_non_vspaceRoot _ _ _ _ (fun r h => by cases h) hS, hTo]
  refine ⟨fun a => ?_, storeObject_perCoreTlb_eq _ _ _ _ hS,
    storeObject_tlbShootdown_eq _ _ _ _ hS, by unfold storeObject at hS; cases hS; rfl⟩
  unfold resolveAsidRoot SystemState.getVSpaceRoot?
  rw [hA]
  cases st.asidTable[a]? with
  | none => rfl
  | some oid =>
    dsimp only
    by_cases hk : oid = tableId
    · subst hk; rw [storeObject_objects_eq _ _ _ _ hObjInv hS, hTo]
    · rw [storeObject_objects_ne _ _ _ _ _ hk hObjInv hS]

/-- **WS-SX SX42.1: an unmap leaves every other ASID's resolution as it was.**
The root the table was installed in keeps its ASID and its slot in the ASID
table, the table stays a table, and nothing else is written. -/
theorem pageTableUnmap_ok_resolveAsidRoot_ne {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hAsidK : st.asidTable.invExtK) {table : PageTableObject}
    {inst : PageTableInstall} {root : VSpaceRoot} (hT : st.getPageTable? tableId = some table)
    (hI : table.installedIn = some inst) (hR : st.getVSpaceRoot? inst.root = some root)
    (hLive : root.tables.contains (inst.slotFor tableId) = true)
    (h : pageTableUnmap tableId st = .ok ((), st')) {a : SeLe4n.ASID} (ha : a ≠ root.asid) :
    resolveAsidRoot st' a = resolveAsidRoot st a := by
  obtain ⟨hRoot', hTab', hOther⟩ := pageTableUnmap_ok_live hObjInv hT hI hR hLive h
  have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
  have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
  have hNe : tableId ≠ inst.root := by intro hEq; rw [hEq, hRo] at hTo; cases hTo
  have hA : st'.asidTable[a]? = st.asidTable[a]? := by
    simp only [pageTableUnmap, hT, hI, hR, hLive, ↓reduceIte] at h
    cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
    | error e => rw [hS1] at h; cases h
    | ok p =>
      obtain ⟨⟨⟩, st1⟩ := p
      rw [hS1] at h
      have hA1 : st1.asidTable = st.asidTable := by
        rw [storeObject_asidTable_non_vspaceRoot _ _ _ _ (fun r h => by cases h) hS1, hTo]
      have hR1 : st1.objects[inst.root]? = some (.vspaceRoot root) := by
        rw [storeObject_objects_ne _ _ _ _ _ (Ne.symm hNe) hObjInv hS1]; exact hRo
      have hO2 : (tlbInvalidateAsidBroadcast (recordPhysicalWrites st1
          (detachWrites st1 root inst tableId)) root.asid).objects[inst.root]? =
          some (.vspaceRoot root) := by
        rw [tlbInvalidateAsidBroadcast_objects, recordPhysicalWrites_objects]; exact hR1
      have hA2 : (tlbInvalidateAsidBroadcast (recordPhysicalWrites st1
          (detachWrites st1 root inst tableId)) root.asid).asidTable = st.asidTable := by
        rw [tlbInvalidateAsidBroadcast_asidTable, recordPhysicalWrites_asidTable, hA1]
      have hAsidInv := asidTableUnbind_invExt_of
        (st.asidTable.erase_preserves_invExt root.asid hAsidK.1 hAsidK.2.1)
        (SeLe4n.Kernel.RobinHood.RHTable.invExtK_invExt hAsidK)
      have hMid := storeObject_asidTable_vspaceRoot_ne _ st' inst.root _ a
        (by rw [withoutSubtree_asid]; exact ha) (hA2 ▸ hAsidK)
        (by rw [hO2, hA2]; exact hAsidInv) h
      rw [hMid, hO2]
      dsimp only
      rw [hA2]
      exact asidTableUnbind_getElem_ne
        (by intro hb; exact ha (eq_of_beq hb).symm) hAsidK
  unfold resolveAsidRoot SystemState.getVSpaceRoot?
  rw [hA]
  cases st.asidTable[a]? with
  | none => rfl
  | some oid =>
    dsimp only
    by_cases h1 : oid = inst.root
    · subst h1
      rw [hRoot', hRo]
      dsimp only
      rw [withoutSubtree_asid, if_neg (Ne.symm ha), if_neg (Ne.symm ha)]
    · by_cases h2 : oid = tableId
      · subst h2; rw [hTab', hTo]
      · rw [hOther oid h1 h2]

/-- **WS-SX SX42.1: an unmap keeps every core's cached translations
admissible** (`tlbInvalidationConsistent_perCore`).  The unmap erases every
translation beneath the table, and the ASID invalidation it performs retires
the address space's entries on every core (`tlbInvalidateAsidBroadcast`), so
an entry still cached is of another ASID, which resolves as it did
(`pageTableUnmap_ok_resolveAsidRoot_ne`); the shootdown state is untouched. -/
theorem pageTableUnmap_preserves_tlbInvalidationConsistent_perCore {tableId : SeLe4n.ObjId}
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hAsidK : st.asidTable.invExtK)
    (hC : tlbInvalidationConsistent_perCore st)
    (h : pageTableUnmap tableId st = .ok ((), st')) :
    tlbInvalidationConsistent_perCore st' := by
  have hTableOnly : ∀ {table : PageTableObject}, st.getPageTable? tableId = some table →
      storeObject tableId (.pageTable table.uninstalled) st = .ok ((), st') →
      tlbInvalidationConsistent_perCore st' := by
    intro table hT hS
    obtain ⟨hRes, hV, hSh, -⟩ := storeObject_pageTable_tlbFrame hObjInv
      ((SystemState.getPageTable?_eq_some_iff _ _ _).1 hT) hS
    intro c e he
    have he' : e ∈ (tlbOnCore st c).entries := by
      unfold tlbOnCore at he ⊢; rw [hV] at he; exact he
    rcases hC c e he' with ⟨rid, r, hr, hl⟩ | ⟨d, hd, hm⟩
    · exact Or.inl ⟨rid, r, (hRes _).trans hr, hl⟩
    · exact Or.inr ⟨d, by rw [hSh]; exact hd, hm⟩
  cases hT : st.getPageTable? tableId with
  | none => simp [pageTableUnmap, hT] at h
  | some table =>
  cases hI : table.installedIn with
  | none => simp only [pageTableUnmap, hT, hI] at h; cases h; exact hC
  | some inst =>
  cases hR : st.getVSpaceRoot? inst.root with
  | none => simp only [pageTableUnmap, hT, hI, hR] at h; exact hTableOnly hT h
  | some root =>
  by_cases hLive : root.tables.contains (inst.slotFor tableId) = true
  · have hRes := fun {a : SeLe4n.ASID} (ha : a ≠ root.asid) =>
      pageTableUnmap_ok_resolveAsidRoot_ne hObjInv hAsidK hT hI hR hLive h ha
    simp only [pageTableUnmap, hT, hI, hR, hLive, ↓reduceIte] at h
    cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
    | error e => rw [hS1] at h; cases h
    | ok p =>
      obtain ⟨⟨⟩, st1⟩ := p
      rw [hS1] at h
      have hV := storeObject_perCoreTlb_eq _ _ _ _ h
      have hSh := storeObject_tlbShootdown_eq _ _ _ _ h
      have hV1 := storeObject_perCoreTlb_eq _ _ _ _ hS1
      have hSh1 := storeObject_tlbShootdown_eq _ _ _ _ hS1
      intro c e he
      have he1 : e ∈ (tlbOnCore (tlbInvalidateAsidBroadcast (recordPhysicalWrites st1
          (detachWrites st1 root inst tableId)) root.asid) c).entries := by
        unfold tlbOnCore at he ⊢; rw [← hV]; exact he
      obtain ⟨he2, hne⟩ := mem_tlbInvalidateAsidBroadcast he1
      have he3 : e ∈ (tlbOnCore st c).entries := by
        unfold tlbOnCore at he2 ⊢; rw [recordPhysicalWrites_perCoreTlb, hV1] at he2; exact he2
      rcases hC c e he3 with ⟨rid, r, hr, hl⟩ | ⟨d, hd, hm⟩
      · exact Or.inl ⟨rid, r, (hRes hne).trans hr, hl⟩
      · refine Or.inr ⟨d, ?_, hm⟩
        rw [hSh, tlbInvalidateAsidBroadcast_tlbShootdown, recordPhysicalWrites_tlbShootdown, hSh1]
        exact hd
  · simp only [pageTableUnmap, hT, hI, hR, hLive, Bool.false_eq_true, ↓reduceIte] at h
    exact hTableOnly hT h

/-- **WS-SX SX42.1: an unmap keeps the scalar TLB view consistent**
(`tlbConsistent`): the ASID invalidation flushes the address space's entries
from it, and every other ASID resolves as it did. -/
theorem pageTableUnmap_preserves_tlbConsistent {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hAsidK : st.asidTable.invExtK)
    (hC : tlbConsistent st st.tlb) (h : pageTableUnmap tableId st = .ok ((), st')) :
    tlbConsistent st' st'.tlb := by
  have hTableOnly : ∀ {table : PageTableObject}, st.getPageTable? tableId = some table →
      storeObject tableId (.pageTable table.uninstalled) st = .ok ((), st') →
      tlbConsistent st' st'.tlb := by
    intro table hT hS
    obtain ⟨hRes, -, -, hTl⟩ := storeObject_pageTable_tlbFrame hObjInv
      ((SystemState.getPageTable?_eq_some_iff _ _ _).1 hT) hS
    intro e he rid r hr
    rw [hTl] at he
    exact hC e he rid r ((hRes _).symm.trans hr)
  cases hT : st.getPageTable? tableId with
  | none => simp [pageTableUnmap, hT] at h
  | some table =>
  cases hI : table.installedIn with
  | none => simp only [pageTableUnmap, hT, hI] at h; cases h; exact hC
  | some inst =>
  cases hR : st.getVSpaceRoot? inst.root with
  | none => simp only [pageTableUnmap, hT, hI, hR] at h; exact hTableOnly hT h
  | some root =>
  by_cases hLive : root.tables.contains (inst.slotFor tableId) = true
  · have hRes := fun {a : SeLe4n.ASID} (ha : a ≠ root.asid) =>
      pageTableUnmap_ok_resolveAsidRoot_ne hObjInv hAsidK hT hI hR hLive h ha
    simp only [pageTableUnmap, hT, hI, hR, hLive, ↓reduceIte] at h
    cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
    | error e => rw [hS1] at h; cases h
    | ok p =>
      obtain ⟨⟨⟩, st1⟩ := p
      rw [hS1] at h
      have hTl : st'.tlb = adapterFlushTlbByAsid st.tlb root.asid := by
        have h1 : st1.tlb = st.tlb := by unfold storeObject at hS1; cases hS1; rfl
        unfold storeObject at h; cases h
        rw [tlbInvalidateAsidBroadcast_tlb, recordPhysicalWrites_tlb, h1]
      intro e he rid r hr
      rw [hTl] at he
      have hne := adapterFlushTlbByAsid_removes_matching _ _ _ he
      have he' : e ∈ st.tlb.entries := by
        unfold adapterFlushTlbByAsid at he; exact (List.mem_filter.1 he).1
      exact hC e he' rid r ((hRes hne).symm.trans hr)
  · simp only [pageTableUnmap, hT, hI, hR, hLive, Bool.false_eq_true, ↓reduceIte] at h
    exact hTableOnly hT h

end SeLe4n.Kernel.Architecture
