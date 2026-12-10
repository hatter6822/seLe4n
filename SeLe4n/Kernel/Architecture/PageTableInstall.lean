-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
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
  (`PageTableObject.installedIn`).  A table with a record, live or stale,
  is not installed again (`.invalidCapability`, seL4's `capPTIsMapped`) until
  its own unmap clears the record and zeroes its page; a root the boot configured
  owns no page for a table to hang from (`.invalidArgument`); an address outside
  the 48-bit space has no walk (`.addressOutOfBounds`); and a walk already
  complete has nowhere to put another table (`.targetSlotOccupied`, seL4's
  `seL4_DeleteFirst`).
* `pageTableUnmap tableId` is seL4's `performPageTableInvocationUnmap`
  (WS-SX SX42.1): it removes the slot and clears the record **even while
  something still translates through the table**.  The parent entry is
  cleared, the table's own page is zeroed (seL4's `clearMemory` of the table),
  the table and every table installed beneath it leave the root's walk, the
  translations and epochs whose walk passed through it are erased from the
  root (`VSpaceRoot.withoutSubtree`), and the address space's ASID is
  invalidated, as `unmapPageTable` invalidates it.  WS-SX SX53.3 part 1: as in
  seL4, nothing beneath the table is written: the deeper tables keep their
  pages and their records, now stale, as the final delete's detach leaves them,
  so an unmap records at most three writes (`detachWrites_length_le`).  A stale
  table is reached by no walk (`withoutSubtree_tables_beneath`) and is not
  installed again until its own unmap, which zeroes its page
  (`pageTableUnmap_of_stale`, `pageTableMap_of_recorded`).  As in seL4, the frame capabilities whose mappings passed through the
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
whose root no longer holds that slot is **stale** — what a finalisation, or an
unmap of a table above it, leaves behind when it takes a table out of an
address space without writing the table (`finalisePageTables`) — and reads as
installed nowhere: its final delete owes no detach, `.pageTableUnmap` zeroes
its page and clears its record, and until then `.pageTableMap` refuses it
(WS-SX SX53.3 part 1, seL4's `capPTIsMapped`), since its page may still hold
the entries it had. -/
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

/-- **The pages beneath the table at `(level, index)`, read off `t` one at a
time**, one per turn of the fuel: the first slot holding an address beneath
the table (`slotBeneathFrom`) gives the page, and the next is read off `t` with
that address erased, as `eraseBeneath` erases them.  This is the order an
unmap pass over a live address space meets them in: each unmap erases the
address it unmapped, so the next search, run on the root itself, finds the
next page here (`unmapBeneathLoop_eq`), and no list or copy of the table is
built. -/
def mappingsBeneathFrom (asid : SeLe4n.ASID) (level index : Nat) :
    Nat → RobinHood.RHTable SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions) → List MappedPage
  | 0, _ => []
  | n + 1, t =>
    if h : slotBeneathFrom t.slots level index 0 < t.slots.size then
      match t.slots[slotBeneathFrom t.slots level index 0] with
      | some e => { asid := asid, vaddr := e.key, paddr := e.value.1 } ::
          mappingsBeneathFrom asid level index n (t.erase e.key)
      | none => []
    else []

/-- The mappings of `root` whose walk passes through the table installed at
`inst` — the pages that stop translating when that table leaves the walk.  Read
off the root's translations one at a time (`mappingsBeneathFrom`), its size
the fuel, while a slot is free, as every well-formed table keeps one
(`RHTable.invExtK`); a table with no free slot gives them in slot order. -/
def pageTableMappingsBeneath (root : VSpaceRoot) (inst : PageTableInstall) :
    List MappedPage :=
  if root.mappings.size < root.mappings.capacity then
    mappingsBeneathFrom root.asid inst.level inst.index root.mappings.size root.mappings
  else
    root.mappings.fold (init := []) (fun acc vaddr e =>
      if PageTableSlot.indexOf inst.level vaddr == inst.index then
        { asid := root.asid, vaddr := vaddr, paddr := e.1 } :: acc
      else acc)

/-- Every page read off a table is a page of the ASID it was read for. -/
theorem asid_of_mem_mappingsBeneathFrom {asid : SeLe4n.ASID} {level index : Nat} :
    ∀ (n : Nat) (t : RobinHood.RHTable SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions))
      {p : MappedPage}, p ∈ mappingsBeneathFrom asid level index n t → p.asid = asid
  | 0, _, _, h => by cases h
  | n + 1, t, p, h => by
    unfold mappingsBeneathFrom at h
    split at h
    · split at h
      · rcases List.mem_cons.mp h with rfl | h
        · rfl
        · exact asid_of_mem_mappingsBeneathFrom n _ h
      · cases h
    · cases h

/-- **Every translation beneath the table is read off the table**, given the
table's size as fuel, on a well-formed table with a free slot. -/
theorem mem_mappingsBeneathFrom (asid : SeLe4n.ASID) (level index : Nat) {v : SeLe4n.VAddr}
    {e : SeLe4n.PAddr × PagePermissions} (hk : addressBeneath level index v = true) :
    ∀ (n : Nat) (t : RobinHood.RHTable SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions)),
      t.invExt → t.size < t.capacity → t.size ≤ n → t.get? v = some e →
      ({ asid := asid, vaddr := v, paddr := e.1 } : MappedPage) ∈
        mappingsBeneathFrom asid level index n t
  | 0, t, hExt, _, hn, hG => by
    have := size_pos_of_get? t hExt hG; omega
  | n + 1, t, hExt, hCap, hn, hG => by
    unfold mappingsBeneathFrom
    split
    · next hj =>
      split
      · next e' hs =>
        obtain ⟨e'', hs', -⟩ := slotBeneathFrom_found t.slots level index 0 hj
        rw [hs] at hs'; cases hs'
        have hjc : slotBeneathFrom t.slots level index 0 < t.capacity := t.hSlotsLen ▸ hj
        have hG' := t.slot_entry_implies_get _ hjc e' hs hExt
        by_cases hq : (e'.key == v) = true
        · have hkv := eq_of_beq hq
          rw [hkv] at hG'
          rw [hG] at hG'
          cases hG'
          rw [hkv]
          exact List.mem_cons_self
        · have hSz := erase_size_succ_of_get? t hExt hG'
          refine List.mem_cons_of_mem _ (mem_mappingsBeneathFrom asid level index hk n _
            (t.erase_preserves_invExt _ hExt hCap) (t.erase_size_lt_capacity _ hCap) (by omega) ?_)
          rw [t.get_after_erase_ne e'.key v hq hExt hCap]; exact hG
      · next hs =>
        obtain ⟨e'', hs', -⟩ := slotBeneathFrom_found t.slots level index 0 hj
        rw [hs] at hs'; cases hs'
    · next hj =>
      obtain ⟨p, hp, e', hs, hq, -⟩ := t.get_some_slot_entry v e hG
      have hF := slotBeneathFrom_none t.slots level index 0 hj p (t.hSlotsLen ▸ hp) e'
        (Nat.zero_le _) hs
      rw [eq_of_beq hq, hk] at hF; cases hF

/-- The root once the table `table` at `inst`, and every table installed beneath
it, has left the walk.  The deeper tables' own records go stale rather than
being written, which is what keeps this a write to one object. -/
def _root_.SeLe4n.Model.VSpaceRoot.withoutTablesBeneath (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) : VSpaceRoot :=
  let keep := fun (s : PageTableSlot) => !(s == inst.slotFor table) && !inst.coversSlot s
  { root with tables := root.tables.filter keep }

/-- WS-SX SX53.2 part 7: **whether the root at `rootId` is the address space its
ASID names**, seL4's `findVSpaceForASID` check, which every path that acts
through a root's ASID makes first (`unmapPageTable`, `deleteASID`, `setVMRoot`).
An unassigned root (`ASID.invalid`) is not, and neither is a root whose pool
was deleted: its entry is gone, or names another root once the slot is made
again and the ASID assigned again.  Nothing is invalidated through such a
root's ASID, which is no longer its own. -/
@[inline] def rootAsidLive (st : SystemState) (rootId : SeLe4n.ObjId) (root : VSpaceRoot) : Bool :=
  st.asidHolds root.asid rootId

/-- A live root's ASID binds it. -/
theorem asidLookup_of_rootAsidLive {st : SystemState} {rootId : SeLe4n.ObjId} {root : VSpaceRoot}
    (h : rootAsidLive st rootId root = true) : st.asidLookup root.asid = some rootId :=
  SystemState.asidLookup_of_asidHolds h

/-- Two states that bind alike agree on which roots are live. -/
theorem rootAsidLive_congr {st st' : SystemState} (h : st'.asidLookup = st.asidLookup)
    (rootId : SeLe4n.ObjId) (root : VSpaceRoot) :
    rootAsidLive st' rootId root = rootAsidLive st rootId root := by
  unfold rootAsidLive
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hL
    exact SystemState.asidHolds_of_asidLookup (h ▸ SystemState.asidLookup_of_asidHolds hL)
  · intro hL
    exact SystemState.asidHolds_of_asidLookup (h.symm ▸ SystemState.asidLookup_of_asidHolds hL)

/-- **The zeroing of the page table `table`'s own page** (seL4's
`clearMemory` of the table), none when `table` is no page table. -/
@[inline] def tablePageZero? (st : SystemState) (table : SeLe4n.ObjId) : Option PhysicalWrite :=
  (st.getPageTable? table).map fun t => .zeroPage t.base

/-- **WS-BP BP7.2, WS-SX SX53.3 part 1: the physical writes taking `table` out
of `root` owes**, as seL4's `unmapPageTable` and `clearMemory` make them: the
parent entry cleared, the table's own page zeroed, and the address space's
ASID invalidated, since the walk caches intermediate levels, while the ASID is
still the root's own (`rootAsidLive`).  Three writes at most, however many
tables lie beneath: a table beneath keeps its page and its record, which is
stale once the table above leaves the walk, and `pageTableMap` refuses a
table with a record (`pageTableMap_of_recorded`), so it is installed again
only after its own unmap zeroes its page, as seL4's `capPTIsMapped` refuses
it. -/
def detachWrites (st : SystemState) (root : VSpaceRoot) (inst : PageTableInstall)
    (table : SeLe4n.ObjId) : List PhysicalWrite :=
  (slotStore? st (root.withoutTablesBeneath inst table) inst.level inst.index).toList ++
    (tablePageZero? st table).toList ++
    (if rootAsidLive st inst.root root then [.invalidateAsid root.asid] else [])

/-- **The detach zeroes the table's own page** (seL4's `clearMemory`). -/
theorem detachWrites_zeroPage_mem {st : SystemState} {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} {t : PageTableObject} (hT : st.getPageTable? table = some t) :
    PhysicalWrite.zeroPage t.base ∈ detachWrites st root inst table := by
  unfold detachWrites tablePageZero?
  simp [hT]

/-- **A detach records at most three writes**, whatever lies beneath the
table. -/
theorem detachWrites_length_le (st : SystemState) (root : VSpaceRoot) (inst : PageTableInstall)
    (table : SeLe4n.ObjId) : (detachWrites st root inst table).length ≤ 3 := by
  unfold detachWrites
  simp only [List.length_append]
  cases slotStore? st (root.withoutTablesBeneath inst table) inst.level inst.index <;>
    cases tablePageZero? st table <;> split <;> simp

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

/-- Every epoch outside the unmapped table stays. -/
theorem withoutSubtree_mappingEpochs_of_not {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} (hK : root.mappingEpochs.invExtK) {v : SeLe4n.VAddr}
    (hv : addressBeneath inst.level inst.index v = false) :
    (root.withoutSubtree inst table).mappingEpochs[v]? = root.mappingEpochs[v]? :=
  eraseBeneath_get?_of_not _ _ hv _ _ hK

/-- **WS-SX SX53.3 part 1: no table beneath the unmapped one stays in the
walk**: the root keeps no slot of the table and none beneath it, so a table
beneath, which keeps its page and its (now stale) record, is reached by no
walk, and `pageTableMap` refuses it until its own unmap
(`pageTableMap_of_recorded`). -/
theorem withoutTablesBeneath_tables_beneath {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} {s : PageTableSlot} (h : s ∈ (root.withoutTablesBeneath inst table).tables) :
    s ≠ inst.slotFor table ∧ inst.coversSlot s = false := by
  have h' := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h'
  exact ⟨h'.1, h'.2⟩

theorem withoutSubtree_tables_beneath {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} {s : PageTableSlot} (h : s ∈ (root.withoutSubtree inst table).tables) :
    s ≠ inst.slotFor table ∧ inst.coversSlot s = false :=
  withoutTablesBeneath_tables_beneath h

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

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **`seL4_ARM_PageTable_Map`**: install the page table `tableId` in the address
space `rootId` at the shallowest level the walk to `vaddr` is missing. -/
def pageTableMap (tableId rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr) : Kernel Unit :=
  fun st =>
    match st.getPageTable? tableId, st.getVSpaceRoot? rootId with
    | none, _ => .error (.invalidCapability 0)
    | _, none => .error (.invalidCapability pageTableMapRootCapNumber)
    | some table, some root =>
      -- WS-SX SX53.3 part 1: seL4's `capPTIsMapped`: a table with a record,
      -- live or stale, is `InvalidCapability 0` until its own unmap clears
      -- the record and zeroes its page.
      if table.installed then .error (.invalidCapability 0)
      -- WS-SX SX53.2 part 3: seL4's `isValidNativeRoot` — an address space no
      -- ASID names (`capVSIsMapped` clear) is `InvalidCapability 1`.
      else if root.asid = SeLe4n.ASID.invalid then
        .error (.invalidCapability pageTableMapRootCapNumber)
      else if root.tableBase.isNone then .error (.invalidArgument 0)
      -- seL4's `decodeARMPageTableInvocation`: an address past the user top
      -- (`vaddr > USER_TOP`) is `seL4_InvalidArgument` naming argument 0.
      else if !vaddr.isCanonical then .error (.invalidArgument 0)
      -- WS-SX SX53.2 part 7: seL4's `findVSpaceForASID` check: an ASID whose
      -- pool or entry is gone is `seL4_FailedLookup` (`.asidNotBound`, as the
      -- frame map answers it), and one naming another root, its pool made
      -- again and the ASID assigned again, is `InvalidCapability 1`.
      else if (resolveAsidRoot st root.asid).isNone then .error .asidNotBound
      else if !rootAsidLive st rootId root then .error (.invalidCapability pageTableMapRootCapNumber)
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
            match storeObject rootId (.vspaceRoot (root.withTableSlot level index tableId))
              (recordPhysicalWrites st1
                (slotStore? st1 (root.withTableSlot level index tableId) level index).toList) with
            | .error e => .error e
            | .ok ((), st2) =>
              -- WS-SX SX53.3 part 3.3: and the parent's entry array names it
              -- too, as seL4's `performPageTableInvocationMap` stores the entry.
              writeSlotEntry rootId level index (tableDescriptorValue table.base)
                (tableEntryObjectWord tableId) st2

/-- WS-SX SX42.1: **the detach's writes performed** on the state the table's
store left: recorded on the ledger (`detachWrites`), and the address space's
entries retired on the scalar TLB view and on every core's
(`tlbInvalidateAsidBroadcast`), as the `TLBI ASIDE1IS` its last write names
retires them on the hardware.  Out of line, so the root the unmap stores next
is not live while the state is written. -/
@[noinline, reducible] def performDetachWrites (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) : SystemState :=
  if rootAsidLive st inst.root root then
    tlbInvalidateAsidBroadcast (recordPhysicalWrites st (detachWrites st root inst table)) root.asid
  else recordPhysicalWrites st (detachWrites st root inst table)

theorem performDetachWrites_of_live {st : SystemState} {root : VSpaceRoot} {inst : PageTableInstall}
    {table : SeLe4n.ObjId} (h : rootAsidLive st inst.root root = true) :
    performDetachWrites st root inst table =
      tlbInvalidateAsidBroadcast (recordPhysicalWrites st (detachWrites st root inst table))
        root.asid := by
  unfold performDetachWrites; rw [if_pos h]

theorem performDetachWrites_of_not_live {st : SystemState} {root : VSpaceRoot}
    {inst : PageTableInstall} {table : SeLe4n.ObjId} (h : rootAsidLive st inst.root root = false) :
    performDetachWrites st root inst table =
      recordPhysicalWrites st (detachWrites st root inst table) := by
  unfold performDetachWrites; rw [if_neg (by simp [h])]

@[simp] theorem performDetachWrites_objects (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    (performDetachWrites st root inst table).objects = st.objects := by
  unfold performDetachWrites; split <;> simp

@[simp] theorem performDetachWrites_asidPools (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    (performDetachWrites st root inst table).asidPools = st.asidPools := by
  unfold performDetachWrites; split <;> simp

@[simp] theorem performDetachWrites_machine (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    (performDetachWrites st root inst table).machine = st.machine := by
  unfold performDetachWrites; split <;> simp

@[simp] theorem performDetachWrites_scheduler (st : SystemState) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    (performDetachWrites st root inst table).scheduler = st.scheduler := by
  unfold performDetachWrites; split <;> simp [tlbInvalidateAsidBroadcast_scheduler]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **`seL4_ARM_PageTable_Unmap`** (seL4's `performPageTableInvocationUnmap`):
take the table `tableId` out of the address space it is installed in, with
everything that translated through it (`VSpaceRoot.withoutSubtree`), its page
and every detached table's page zeroed and the ASID invalidated
(`detachWrites`), on the hardware and on every core's modelled view
(`performDetachWrites`).  A table installed nowhere is left as it is — seL4 answers
that call with success too.

WS-SX SX53.3 part 3.3: seL4's `performPageTableInvocationUnmap` runs
`unmapPageTable`, which stores the invalid entry in the parent, then
`clearMemory` over the table's page, and clears `capPTIsMapped`.  So here the
parent's entry array is cleared at the slot (`writeSlotEntry`), and on every arm
with a record the table's own entries are cleared in place with the record
(`PageTableObject.uninstalled`, `TableEntries.clearAll`): this unmap is the one
step that clears a table's record, so a table with no record has every entry
invalid. -/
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
          -- The root is gone (retired with the table's own subtree): the
          -- record is cleared and the table's page zeroed (seL4's
          -- `clearMemory`, made whenever the capability is mapped).
          storeObject tableId (.pageTable table.uninstalled)
            (recordPhysicalWrites st [.zeroPage table.base])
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
              match storeObject inst.root (.vspaceRoot (root.withoutSubtree inst tableId))
                (performDetachWrites st1 root inst tableId) with
              | .error e => .error e
              | .ok ((), st2) =>
                -- WS-SX SX53.3 part 3.3: the parent's entry cleared in its
                -- array too, as `unmapPageTable` stores the invalid entry.
                writeSlotEntry inst.root inst.level inst.index 0 0 st2
          else
            -- A stale record (`pageTableInstallLive`): the root no longer holds
            -- the table, so the record is cleared and the table's page zeroed,
            -- as seL4's `unmapPageTable` finds no entry and `clearMemory`
            -- still clears the table.
            storeObject tableId (.pageTable table.uninstalled)
              (recordPhysicalWrites st [.zeroPage table.base])

/-- **WS-SX SX53.3 part 1: a stale record's unmap**: the table's page zeroed
(seL4's `clearMemory`, made whenever the capability is mapped), then its
record cleared; the root, which no longer holds the table, is not written. -/
theorem pageTableUnmap_of_stale {tableId : SeLe4n.ObjId} {st : SystemState}
    {table : PageTableObject} {inst : PageTableInstall} (hT : st.getPageTable? tableId = some table)
    (hI : table.installedIn = some inst) (hLive : pageTableInstallLive st tableId = false) :
    pageTableUnmap tableId st = storeObject tableId (.pageTable table.uninstalled)
      (recordPhysicalWrites st [.zeroPage table.base]) := by
  unfold pageTableInstallLive at hLive
  rw [hT] at hLive
  dsimp only at hLive
  rw [hI] at hLive
  dsimp only at hLive
  unfold pageTableUnmap
  rw [hT]
  dsimp only
  rw [hI]
  dsimp only
  cases hR : st.getVSpaceRoot? inst.root with
  | none => rfl
  | some root =>
    rw [hR] at hLive
    simp only [Option.any_some] at hLive
    simp only [hLive, Bool.false_eq_true, ↓reduceIte]

/-- A successful install is two stores: the table, recording where it now sits,
then the root, gaining the slot; then the parent's entry naming the table
(`writeSlotEntry`). -/
theorem pageTableMap_ok (tableId rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr)
    (st st' : SystemState) (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    ∃ table root level st1 st2,
      st.getPageTable? tableId = some table ∧ st.getVSpaceRoot? rootId = some root ∧
      table.installed = false ∧ root.tableBase.isSome ∧ pageTableAddressable vaddr = true ∧
      root.missingLevel? vaddr = some level ∧
      storeObject tableId (.pageTable (table.installedAt rootId level
        (PageTableSlot.indexOf level vaddr))) st = .ok ((), st1) ∧
      storeObject rootId (.vspaceRoot (root.withTableSlot level
        (PageTableSlot.indexOf level vaddr) tableId))
        (recordPhysicalWrites st1 (slotStore? st1 (root.withTableSlot level
          (PageTableSlot.indexOf level vaddr) tableId) level
          (PageTableSlot.indexOf level vaddr)).toList) = .ok ((), st2) ∧
      writeSlotEntry rootId level (PageTableSlot.indexOf level vaddr)
        (tableDescriptorValue table.base) (tableEntryObjectWord tableId) st2 = .ok ((), st') := by
  unfold pageTableMap at h
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at h; cases h
  | some table =>
    cases hR : st.getVSpaceRoot? rootId with
    | none => rw [hT, hR] at h; cases h
    | some root =>
      rw [hT, hR] at h
      simp only at h
      cases hI : table.installed with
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
          cases hRs : (resolveAsidRoot st root.asid).isNone with
          | true => rw [hRs] at h; simp at h
          | false =>
          rw [hRs] at h
          cases hRL : rootAsidLive st rootId root with
          | false => rw [hRL] at h; simp at h
          | true =>
          rw [hRL] at h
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
                simp only at h
                cases hS2 : storeObject rootId _ _ with
                | error e => rw [hS2] at h; cases h
                | ok p2 =>
                  obtain ⟨⟨⟩, st2⟩ := p2
                  rw [hS2] at h
                  exact ⟨table, root, level, st1, st2, rfl, rfl, hI, by simp [hB], rfl, hL, hS,
                    hS2, h⟩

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
    cases hI : table.installed with
    | true => rw [hI] at h; simp at h
    | false => rw [hI] at h; simp [hV] at h

/-- **WS-SX SX53.3 part 1: a table with a record is not installed**, live or
stale (seL4's `capPTIsMapped`): `InvalidCapability 0`.  A table beneath an
unmapped or deleted table keeps its record and its page, so this is what keeps
its page out of every walk until its own unmap zeroes it
(`pageTableUnmap_records_zero`). -/
theorem pageTableMap_of_recorded {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st : SystemState} {table : PageTableObject} {root : VSpaceRoot}
    (hT : st.getPageTable? tableId = some table) (hR : st.getVSpaceRoot? rootId = some root)
    (hI : table.installed = true) :
    pageTableMap tableId rootId vaddr st = .error (.invalidCapability 0) := by
  unfold pageTableMap
  rw [hT, hR]
  simp [hI]

/-- **The install lands where the walk was missing**: after a successful
`pageTableMap` the root holds the table at the level the walk to `vaddr` lacked,
and the table records that slot; WS-SX SX53.3 part 3.3: each up to its entry
array, which the parent's entry write may change (`writeSlotEntry`). -/
theorem pageTableMap_ok_installed (tableId rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr)
    (st st' : SystemState) (hObjInv : st.objects.invExt)
    (h : pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    ∃ table root level,
      st.getPageTable? tableId = some table ∧ st.getVSpaceRoot? rootId = some root ∧
      root.missingLevel? vaddr = some level ∧
      (∃ r', st'.objects[rootId]? = some (.vspaceRoot r') ∧
        { r' with topEntries := root.topEntries } = root.withTableSlot level
          (PageTableSlot.indexOf level vaddr) tableId) ∧
      (∃ t', st'.objects[tableId]? = some (.pageTable t') ∧
        { t' with entries := table.entries } = table.installedAt rootId level
          (PageTableSlot.indexOf level vaddr)) := by
  obtain ⟨table, root, level, st1, st2, hT, hR, -, -, -, hL, hS1, hS2, hW⟩ :=
    pageTableMap_ok tableId rootId vaddr st st' h
  have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hS1
  have hInv1' : (recordPhysicalWrites st1 (slotStore? st1 (root.withTableSlot level
      (PageTableSlot.indexOf level vaddr) tableId) level
      (PageTableSlot.indexOf level vaddr)).toList).objects.invExt := by
    rw [recordPhysicalWrites_objects]; exact hInv1
  have hInv2 := storeObject_preserves_objects_invExt _ _ _ _ hInv1' hS2
  have hNe : tableId ≠ rootId := by
    intro hEq; subst hEq
    rw [SystemState.getPageTable?_eq_some_iff] at hT; rw [SystemState.getVSpaceRoot?_eq_some_iff] at hR
    rw [hT] at hR; cases hR
  have hR2 := storeObject_objects_eq _ _ _ _ hInv1' hS2
  have hT2 : st2.objects[tableId]? = some (.pageTable (table.installedAt rootId level
      (PageTableSlot.indexOf level vaddr))) := by
    rw [storeObject_objects_ne _ _ _ _ _ hNe hInv1' hS2, recordPhysicalWrites_objects]
    exact storeObject_objects_eq _ _ _ _ hObjInv hS1
  refine ⟨table, root, level, hT, hR, hL, ?_, ?_⟩
  · rcases writeSlotEntry_objects_shape hInv2 hW rootId with hE | ⟨r, hr, hr'⟩ | ⟨t, ht, -⟩
    · exact ⟨_, hE.trans hR2, rfl⟩
    · rw [hR2] at hr; cases hr
      exact ⟨_, hr', rfl⟩
    · rw [hR2] at ht; cases ht
  · rcases writeSlotEntry_objects_shape hInv2 hW tableId with hE | ⟨r, hr, -⟩ | ⟨t, ht, ht'⟩
    · exact ⟨_, hE.trans hT2, rfl⟩
    · rw [hT2] at hr; cases hr
    · rw [hT2] at ht; cases ht
      exact ⟨_, ht', rfl⟩

/-- **WS-SX SX42.1: what an unmap of an installed table writes**: the root
the table was installed in, without the table, the tables beneath it and the
translations that passed through it; the table, its record cleared; nothing
else.  WS-SX SX53.3 part 3.3: each up to its entry array, and the parent's
entry cleared (`writeSlotEntry`), so a third object, a table, may have one
entry rewritten. -/
theorem pageTableUnmap_ok_live {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hObjInv : st.objects.invExt) {table : PageTableObject} {inst : PageTableInstall}
    {root : VSpaceRoot} (hT : st.getPageTable? tableId = some table)
    (hI : table.installedIn = some inst) (hR : st.getVSpaceRoot? inst.root = some root)
    (hLive : root.tables.contains (inst.slotFor tableId) = true)
    (h : pageTableUnmap tableId st = .ok ((), st')) :
    (∃ r', st'.objects[inst.root]? = some (.vspaceRoot r') ∧
      { r' with topEntries := root.topEntries } = root.withoutSubtree inst tableId) ∧
    (∃ t', st'.objects[tableId]? = some (.pageTable t') ∧
      { t' with entries := table.entries.clearAll } = table.uninstalled) ∧
    ∀ k, k ≠ inst.root → k ≠ tableId → st'.objects[k]? = st.objects[k]? ∨
      ∃ t, st.objects[k]? = some (.pageTable t) ∧
        st'.objects[k]? = some (.pageTable (t.withEntry inst.index 0 0)) := by
  simp only [pageTableUnmap, hT, hI, hR, hLive, ↓reduceIte] at h
  cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
  | error e => rw [hS1] at h; cases h
  | ok p =>
    obtain ⟨⟨⟩, st1⟩ := p
    rw [hS1] at h
    have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hObjInv hS1
    have hInv1' : (performDetachWrites st1 root inst tableId).objects.invExt := by
      rw [performDetachWrites_objects]; exact hInv1
    have hNe : tableId ≠ inst.root := by
      intro hEq
      rw [SystemState.getPageTable?_eq_some_iff] at hT
      rw [SystemState.getVSpaceRoot?_eq_some_iff] at hR
      rw [hEq, hR] at hT; cases hT
    dsimp only at h
    cases h2 : storeObject inst.root (.vspaceRoot (root.withoutSubtree inst tableId))
        (performDetachWrites st1 root inst tableId) with
    | error e => rw [h2] at h; cases h
    | ok p2 =>
    obtain ⟨⟨⟩, st2⟩ := p2
    rw [h2] at h
    have hInv2 := storeObject_preserves_objects_invExt _ _ _ _ hInv1' h2
    have hR2 := storeObject_objects_eq _ _ _ _ hInv1' h2
    have hT2 : st2.objects[tableId]? = some (.pageTable table.uninstalled) := by
      rw [storeObject_objects_ne _ _ _ _ _ hNe hInv1' h2, performDetachWrites_objects]
      exact storeObject_objects_eq _ _ _ _ hObjInv hS1
    refine ⟨?_, ?_, fun k hk1 hk2 => ?_⟩
    · rcases writeSlotEntry_objects_shape hInv2 h inst.root with hE | ⟨r, hr, hr'⟩ | ⟨t, ht, -⟩
      · exact ⟨_, hE.trans hR2, rfl⟩
      · rw [hR2] at hr; cases hr; exact ⟨_, hr', rfl⟩
      · rw [hR2] at ht; cases ht
    · rcases writeSlotEntry_objects_shape hInv2 h tableId with hE | ⟨r, hr, -⟩ | ⟨t, ht, ht'⟩
      · exact ⟨_, hE.trans hT2, rfl⟩
      · rw [hT2] at hr; cases hr
      · rw [hT2] at ht; cases ht; exact ⟨_, ht', rfl⟩
    · have hK : st2.objects[k]? = st.objects[k]? := by
        rw [storeObject_objects_ne _ _ _ _ _ hk1 hInv1' h2, performDetachWrites_objects]
        exact storeObject_objects_ne _ _ _ _ _ hk2 hObjInv hS1
      rcases writeSlotEntry_objects_shape hInv2 h k with hE | ⟨r, hr, hr'⟩ | ⟨t, ht, ht'⟩
      · exact .inl (hE.trans hK)
      · -- a root's top level is written only at the unmapped root
        rcases writeSlotEntry_cases h with hEq | ⟨r0, -, -, hS⟩ | ⟨t0, hL, -, -, hS⟩
        · subst hEq; exact .inl hK
        · exact .inl (by rw [storeObject_objects_ne _ _ _ _ _ hk1 hInv2 hS, hK])
        · by_cases hk : k = parentSlotTable st2 inst.root inst.level inst.index
          · subst hk; rw [storeObject_objects_eq _ _ _ _ hInv2 hS] at hr'; cases hr'
          · exact .inl (by rw [storeObject_objects_ne _ _ _ _ _ hk hInv2 hS, hK])
      · exact .inr ⟨t, hK ▸ ht, ht'⟩

/-- A store over a page table, of a page table, leaves every ASID's resolution,
the TLB views and the shootdown state as they are. -/
theorem storeObject_pageTable_tlbFrame {st st1 : SystemState} {tableId : SeLe4n.ObjId}
    {table t : PageTableObject} (hObjInv : st.objects.invExt)
    (hTo : st.objects[tableId]? = some (.pageTable table))
    (hS : storeObject tableId (.pageTable t) st = .ok ((), st1)) :
    (∀ a, resolveAsidRoot st1 a = resolveAsidRoot st a) ∧ st1.perCoreTlb = st.perCoreTlb ∧
      st1.tlbShootdown = st.tlbShootdown ∧ st1.tlb = st.tlb := by
  have hA : st1.asidLookup = st.asidLookup :=
    storeObject_asidLookup hS hObjInv (SystemState.asidPoolAt?_of_kind hTo)
  refine ⟨fun a => ?_, storeObject_perCoreTlb_eq _ _ _ _ hS,
    storeObject_tlbShootdown_eq _ _ _ _ hS, by unfold storeObject at hS; cases hS; rfl⟩
  unfold resolveAsidRoot SystemState.getVSpaceRoot?
  rw [hA]
  cases st.asidLookup a with
  | none => rfl
  | some oid =>
    dsimp only
    by_cases hk : oid = tableId
    · subst hk; rw [storeObject_objects_eq _ _ _ _ hObjInv hS, hTo]
    · rw [storeObject_objects_ne _ _ _ _ _ hk hObjInv hS]

/-- **The unmap writes no ASID pool slot.** -/
theorem pageTableUnmap_ok_asidPools {tableId : SeLe4n.ObjId} {st st' : SystemState}
    {table : PageTableObject} {inst : PageTableInstall} {root : VSpaceRoot}
    (hT : st.getPageTable? tableId = some table)
    (hI : table.installedIn = some inst) (hR : st.getVSpaceRoot? inst.root = some root)
    (hLive : root.tables.contains (inst.slotFor tableId) = true)
    (h : pageTableUnmap tableId st = .ok ((), st')) : st'.asidPools = st.asidPools := by
  simp only [pageTableUnmap, hT, hI, hR, hLive, ↓reduceIte] at h
  cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
  | error e => rw [hS1] at h; cases h
  | ok p =>
    obtain ⟨⟨⟩, st1⟩ := p
    rw [hS1] at h
    dsimp only at h
    cases h2 : storeObject inst.root _ _ with
    | error e => rw [h2] at h; cases h
    | ok p2 =>
    obtain ⟨⟨⟩, st2⟩ := p2
    rw [h2] at h
    rw [writeSlotEntry_ok_with h]
    show st2.asidPools = _
    rw [storeObject_asidPools h2, performDetachWrites_asidPools, storeObject_asidPools hS1]

/-- WS-SX SX53.2 part 8: an unmap writes a table and a root, no pool, so it binds
every ASID as before. -/
theorem pageTableUnmap_ok_asidLookup {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hObjInv : st.objects.invExt) {table : PageTableObject} {inst : PageTableInstall}
    {root : VSpaceRoot} (hT : st.getPageTable? tableId = some table)
    (hI : table.installedIn = some inst) (hR : st.getVSpaceRoot? inst.root = some root)
    (hLive : root.tables.contains (inst.slotFor tableId) = true)
    (h : pageTableUnmap tableId st = .ok ((), st')) : st'.asidLookup = st.asidLookup := by
  obtain ⟨⟨r', hRoot', -⟩, ⟨t', hTab', -⟩, hOther⟩ := pageTableUnmap_ok_live hObjInv hT hI hR hLive h
  have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
  have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
  refine SystemState.asidLookup_congr (SystemState.asidPoolView_congr
    (pageTableUnmap_ok_asidPools hT hI hR hLive h) fun k => ?_)
  by_cases h1 : k = inst.root
  · subst h1
    rw [SystemState.asidPoolAt?_of_kind hRoot', SystemState.asidPoolAt?_of_kind hRo]
  · by_cases h2 : k = tableId
    · subst h2
      rw [SystemState.asidPoolAt?_of_kind hTab', SystemState.asidPoolAt?_of_kind hTo]
    · rcases hOther k h1 h2 with hE | ⟨t, ht, ht'⟩
      · unfold SystemState.asidPoolAt?; rw [hE]
      · rw [SystemState.asidPoolAt?_of_kind ht', SystemState.asidPoolAt?_of_kind ht]

/-- **WS-SX SX42.1: an unmap leaves every other ASID's resolution as it was.**
The root the table was installed in keeps its ASID and its slot in the ASID
table, the table stays a table, and nothing else is written. -/
theorem pageTableUnmap_ok_resolveAsidRoot_ne {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hObjInv : st.objects.invExt) {table : PageTableObject}
    {inst : PageTableInstall} {root : VSpaceRoot} (hT : st.getPageTable? tableId = some table)
    (hI : table.installedIn = some inst) (hR : st.getVSpaceRoot? inst.root = some root)
    (hLive : root.tables.contains (inst.slotFor tableId) = true)
    (h : pageTableUnmap tableId st = .ok ((), st')) {a : SeLe4n.ASID}
    (ha : rootAsidLive st inst.root root = true → a ≠ root.asid) :
    resolveAsidRoot st' a = resolveAsidRoot st a := by
  obtain ⟨⟨r', hRoot', hr'⟩, ⟨t', hTab', -⟩, hOther⟩ := pageTableUnmap_ok_live hObjInv hT hI hR hLive h
  have hTo := (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT
  have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
  have hNe : tableId ≠ inst.root := by intro hEq; rw [hEq, hRo] at hTo; cases hTo
  have hAs : r'.asid = root.asid := by
    have := congrArg VSpaceRoot.asid hr'; rw [withoutSubtree_asid] at this; exact this
  have hA : st'.asidLookup a = st.asidLookup a := by
    rw [pageTableUnmap_ok_asidLookup hObjInv hT hI hR hLive h]
  unfold resolveAsidRoot SystemState.getVSpaceRoot?
  rw [hA]
  cases hL : st.asidLookup a with
  | none => rfl
  | some oid =>
    dsimp only
    by_cases h1 : oid = inst.root
    · subst h1
      rw [hRoot', hRo]
      dsimp only
      have hne : root.asid ≠ a := fun hEq =>
        ha (SystemState.asidHolds_of_asidLookup (hEq ▸ hL)) hEq.symm
      rw [hAs, if_neg hne, if_neg hne]
    · by_cases h2 : oid = tableId
      · subst h2; rw [hTab', hTo]
      · rcases hOther oid h1 h2 with hE | ⟨t, ht, ht'⟩
        · rw [hE]
        · rw [ht, ht']

/-- **WS-SX SX42.1: an unmap keeps every core's cached translations
admissible** (`tlbInvalidationConsistent_perCore`).  The unmap erases every
translation beneath the table, and the ASID invalidation it performs retires
the address space's entries on every core (`tlbInvalidateAsidBroadcast`), so
an entry still cached is of another ASID, which resolves as it did
(`pageTableUnmap_ok_resolveAsidRoot_ne`); the shootdown state is untouched. -/
theorem pageTableUnmap_preserves_tlbInvalidationConsistent_perCore {tableId : SeLe4n.ObjId}
    {st st' : SystemState} (hObjInv : st.objects.invExt)
    (hC : tlbInvalidationConsistent_perCore st)
    (h : pageTableUnmap tableId st = .ok ((), st')) :
    tlbInvalidationConsistent_perCore st' := by
  have hTableOnly : ∀ {table : PageTableObject} {ws : List PhysicalWrite},
      st.getPageTable? tableId = some table →
      storeObject tableId (.pageTable table.uninstalled) (recordPhysicalWrites st ws) =
        .ok ((), st') →
      tlbInvalidationConsistent_perCore st' := by
    intro table ws hT hS
    obtain ⟨hRes, hV, hSh, -⟩ := storeObject_pageTable_tlbFrame
      (by rw [recordPhysicalWrites_objects]; exact hObjInv)
      (by rw [recordPhysicalWrites_objects]; exact (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT) hS
    intro c e he
    have he' : e ∈ (tlbOnCore st c).entries := by
      unfold tlbOnCore at he ⊢; rw [hV, recordPhysicalWrites_perCoreTlb] at he; exact he
    rcases hC c e he' with ⟨rid, r, hr, hl⟩ | ⟨d, hd, hm⟩
    · exact Or.inl ⟨rid, r, (hRes _).trans hr, hl⟩
    · exact Or.inr ⟨d, by rw [hSh, recordPhysicalWrites_tlbShootdown]; exact hd, hm⟩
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
  · have hRes := fun {a : SeLe4n.ASID}
        (ha : rootAsidLive st inst.root root = true → a ≠ root.asid) =>
      pageTableUnmap_ok_resolveAsidRoot_ne hObjInv hT hI hR hLive h ha
    simp only [pageTableUnmap, hT, hI, hR, hLive, ↓reduceIte] at h
    cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
    | error e => rw [hS1] at h; cases h
    | ok p =>
      obtain ⟨⟨⟩, st1⟩ := p
      rw [hS1] at h
      dsimp only at h
      cases h2 : storeObject inst.root (.vspaceRoot (root.withoutSubtree inst tableId))
          (performDetachWrites st1 root inst tableId) with
      | error e => rw [h2] at h; cases h
      | ok p2 =>
      obtain ⟨⟨⟩, st2⟩ := p2
      rw [h2] at h
      have hWith := writeSlotEntry_ok_with h
      clear h
      have h := h2
      clear h2
      have hRL : rootAsidLive st1 inst.root root = rootAsidLive st inst.root root :=
        rootAsidLive_congr (storeObject_asidLookup hS1 hObjInv (SystemState.asidPoolAt?_of_kind
          ((SystemState.getPageTable?_eq_some_iff _ _ _).1 hT))) _ _
      have hV1 := storeObject_perCoreTlb_eq _ _ _ _ hS1
      have hSh1 := storeObject_tlbShootdown_eq _ _ _ _ hS1
      intro c e he
      cases hLv : rootAsidLive st inst.root root with
      | true =>
        rw [performDetachWrites_of_live (hRL.trans hLv)] at h
        have hV := (congrArg SystemState.perCoreTlb hWith).trans (storeObject_perCoreTlb_eq _ _ _ _ h)
        have hSh := (congrArg SystemState.tlbShootdown hWith).trans
          (storeObject_tlbShootdown_eq _ _ _ _ h)
        have he1 : e ∈ (tlbOnCore (tlbInvalidateAsidBroadcast (recordPhysicalWrites st1
            (detachWrites st1 root inst tableId)) root.asid) c).entries := by
          unfold tlbOnCore at he ⊢; rw [← hV]; exact he
        obtain ⟨he2, hne⟩ := mem_tlbInvalidateAsidBroadcast he1
        have he3 : e ∈ (tlbOnCore st c).entries := by
          unfold tlbOnCore at he2 ⊢; rw [recordPhysicalWrites_perCoreTlb, hV1] at he2; exact he2
        rcases hC c e he3 with ⟨rid, r, hr, hl⟩ | ⟨d, hd, hm⟩
        · exact Or.inl ⟨rid, r, (hRes (fun _ => hne)).trans hr, hl⟩
        · refine Or.inr ⟨d, ?_, hm⟩
          rw [hSh, tlbInvalidateAsidBroadcast_tlbShootdown, recordPhysicalWrites_tlbShootdown, hSh1]
          exact hd
      | false =>
        rw [performDetachWrites_of_not_live (hRL.trans hLv)] at h
        have hV := (congrArg SystemState.perCoreTlb hWith).trans (storeObject_perCoreTlb_eq _ _ _ _ h)
        have hSh := (congrArg SystemState.tlbShootdown hWith).trans
          (storeObject_tlbShootdown_eq _ _ _ _ h)
        have he3 : e ∈ (tlbOnCore st c).entries := by
          unfold tlbOnCore at he ⊢; rw [hV, recordPhysicalWrites_perCoreTlb, hV1] at he; exact he
        rcases hC c e he3 with ⟨rid, r, hr, hl⟩ | ⟨d, hd, hm⟩
        · exact Or.inl ⟨rid, r, (hRes (fun hT' => by rw [hLv] at hT'; cases hT')).trans hr, hl⟩
        · refine Or.inr ⟨d, ?_, hm⟩
          rw [hSh, recordPhysicalWrites_tlbShootdown, hSh1]
          exact hd
  · simp only [pageTableUnmap, hT, hI, hR, hLive, Bool.false_eq_true, ↓reduceIte] at h
    exact hTableOnly hT h

/-- **WS-SX SX42.1: an unmap keeps the scalar TLB view consistent**
(`tlbConsistent`): the ASID invalidation flushes the address space's entries
from it, and every other ASID resolves as it did. -/
theorem pageTableUnmap_preserves_tlbConsistent {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hObjInv : st.objects.invExt)
    (hC : tlbConsistent st st.tlb) (h : pageTableUnmap tableId st = .ok ((), st')) :
    tlbConsistent st' st'.tlb := by
  have hTableOnly : ∀ {table : PageTableObject} {ws : List PhysicalWrite},
      st.getPageTable? tableId = some table →
      storeObject tableId (.pageTable table.uninstalled) (recordPhysicalWrites st ws) =
        .ok ((), st') →
      tlbConsistent st' st'.tlb := by
    intro table ws hT hS
    obtain ⟨hRes, -, -, hTl⟩ := storeObject_pageTable_tlbFrame
      (by rw [recordPhysicalWrites_objects]; exact hObjInv)
      (by rw [recordPhysicalWrites_objects]; exact (SystemState.getPageTable?_eq_some_iff _ _ _).1 hT) hS
    intro e he rid r hr
    rw [hTl, recordPhysicalWrites_tlb] at he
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
  · have hRes := fun {a : SeLe4n.ASID}
        (ha : rootAsidLive st inst.root root = true → a ≠ root.asid) =>
      pageTableUnmap_ok_resolveAsidRoot_ne hObjInv hT hI hR hLive h ha
    simp only [pageTableUnmap, hT, hI, hR, hLive, ↓reduceIte] at h
    cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
    | error e => rw [hS1] at h; cases h
    | ok p =>
      obtain ⟨⟨⟩, st1⟩ := p
      rw [hS1] at h
      dsimp only at h
      cases h2 : storeObject inst.root (.vspaceRoot (root.withoutSubtree inst tableId))
          (performDetachWrites st1 root inst tableId) with
      | error e => rw [h2] at h; cases h
      | ok p2 =>
      obtain ⟨⟨⟩, st2⟩ := p2
      rw [h2] at h
      have hWith := writeSlotEntry_ok_with h
      clear h
      have h := h2
      clear h2
      have hRL : rootAsidLive st1 inst.root root = rootAsidLive st inst.root root :=
        rootAsidLive_congr (storeObject_asidLookup hS1 hObjInv (SystemState.asidPoolAt?_of_kind
          ((SystemState.getPageTable?_eq_some_iff _ _ _).1 hT))) _ _
      have h1 : st1.tlb = st.tlb := by unfold storeObject at hS1; cases hS1; rfl
      cases hLv : rootAsidLive st inst.root root with
      | true =>
        rw [performDetachWrites_of_live (hRL.trans hLv)] at h
        have hTl : st'.tlb = adapterFlushTlbByAsid st.tlb root.asid := by
          rw [show st'.tlb = st2.tlb by rw [hWith]]
          unfold storeObject at h; cases h
          rw [tlbInvalidateAsidBroadcast_tlb, recordPhysicalWrites_tlb, h1]
        intro e he rid r hr
        rw [hTl] at he
        have hne := adapterFlushTlbByAsid_removes_matching _ _ _ he
        have he' : e ∈ st.tlb.entries := by
          unfold adapterFlushTlbByAsid at he; exact (List.mem_filter.1 he).1
        exact hC e he' rid r ((hRes (fun _ => hne)).symm.trans hr)
      | false =>
        rw [performDetachWrites_of_not_live (hRL.trans hLv)] at h
        have hTl : st'.tlb = st.tlb := by
          rw [show st'.tlb = st2.tlb by rw [hWith]]
          unfold storeObject at h; cases h
          rw [recordPhysicalWrites_tlb, h1]
        intro e he rid r hr
        rw [hTl] at he
        exact hC e he rid r ((hRes (fun hT' => by rw [hLv] at hT'; cases hT')).symm.trans hr)
  · simp only [pageTableUnmap, hT, hI, hR, hLive, Bool.false_eq_true, ↓reduceIte] at h
    exact hTableOnly hT h

end SeLe4n.Kernel.Architecture
