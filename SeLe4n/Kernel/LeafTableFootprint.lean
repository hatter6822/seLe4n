-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.MappingRecordPreservation
import SeLe4n.Kernel.Architecture.TableEntryAgreement
import SeLe4n.Kernel.Concurrency.Locks.LockSetTransitions

/-!
# The frame map's and unmap's footprints cover the leaf table

WS-SX SX53.3 part 3.5.1: seL4's `performPageInvocationMap` writes the page's
entry in the leaf page table (`storePTE`) and its unmap writes the invalid
entry there, so a frame map or unmap writes the leaf table beside the root.
The leaf table is the one the root's level-3 slot names for the address
(`Architecture.leafTableAt?`), and the map's and unmap's footprints declare it
for write (`Concurrency.lockSet_vspaceMap`, `Concurrency.lockSet_vspaceUnmap`).

The derivation is total where the arm writes: the map's arm refuses a root
with no leaf table for the address before any write, as it already did
(`asidTranslationReady`), so a map that succeeds resolved its leaf table on
the state it was called in (`vspaceMapFromFrameCap_leafTable`), and a remap's
unmap keeps the leaf table the map then resolves
(`vspaceMapOrRemapFromFrameCap_leafTable`).  Each footprint, built from that
resolution, holds for write every object the leaf write touches: the root, the
leaf table, the frame and the frame capability's CNode
(`vspaceMapFromFrameCap_footprint_covers`,
`vspaceMapOrRemapFromFrameCap_footprint_covers`,
`vspaceUnmapPage_footprint_covers`).  The leaf table is a page table, distinct
from the root, on every state whose table links are recorded
(`leafTableAt?_pageTable`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture
open SeLe4n.Kernel.Architecture.SyscallArgDecode
open SeLe4n.Kernel.Concurrency

/-- Two states with one object table and one ASID table resolve every ASID
alike. -/
theorem resolveAsidRoot_of_objects_asidPools {st st' : SystemState}
    (hO : st'.objects = st.objects) (hP : st'.asidPools = st.asidPools) (asid : SeLe4n.ASID) :
    resolveAsidRoot st' asid = resolveAsidRoot st asid := by
  unfold resolveAsidRoot
  have hG : ∀ oid, st'.getVSpaceRoot? oid = st.getVSpaceRoot? oid := fun oid => by
    unfold SystemState.getVSpaceRoot?; rw [hO]
  simp only [hG, SystemState.asidLookup_of_objects_eq hP hO]

/-- The leaf table read off a resolved root. -/
theorem leafTableAt?_of_resolve {st : SystemState} {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {rootId : SeLe4n.ObjId} {root : VSpaceRoot} (hR : resolveAsidRoot st asid = some (rootId, root)) :
    leafTableAt? st asid vaddr = (root.slotAt? 3 (PageTableSlot.indexOf 3 vaddr)).map (·.table) := by
  unfold leafTableAt?; rw [hR]

/-- **The leaf table is a page table, not the root**, on a state whose table
links are recorded: the root's level-3 slot names an installed table. -/
theorem leafTableAt?_pageTable {st : SystemState} (hRefs : tableRefsRecorded st)
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {rootId : SeLe4n.ObjId} {root : VSpaceRoot}
    {leaf : SeLe4n.ObjId} (hR : resolveAsidRoot st asid = some (rootId, root))
    (hL : leafTableAt? st asid vaddr = some leaf) :
    leaf ≠ rootId ∧ ∃ pt, st.objects[leaf]? = some (.pageTable pt) := by
  rw [leafTableAt?_of_resolve hR] at hL
  cases hS : root.slotAt? 3 (PageTableSlot.indexOf 3 vaddr) with
  | none => rw [hS] at hL; cases hL
  | some s =>
    rw [hS] at hL
    simp only [Option.map_some, Option.some.injEq] at hL
    subst hL
    obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st asid rootId root hR
    obtain ⟨pt, hpt, -⟩ := hRefs rootId root s hObj (slotAt?_some hS).1
    exact ⟨fun e => (by rw [e, hObj] at hpt; cases hpt), pt, hpt⟩

/-! ## The map -/

/-- The page map resolved its root. -/
theorem vspaceMapPage_resolves {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} {st st' : SystemState}
    (h : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    ∃ rootId root, resolveAsidRoot st asid = some (rootId, root) := by
  unfold vspaceMapPage at h
  cases hR : resolveAsidRoot st asid with
  | none => rw [hR] at h; cases h
  | some p => exact ⟨p.1, p.2, rfl⟩

/-- **A map that succeeds resolved its leaf table on the state it was called
in**: its arm refuses, before any write, a root whose walk to the address is
incomplete (`asidTranslationReady`), so the root's level-3 slot for the address
is present. -/
theorem vspaceMapFromFrameCap_leafTable {tid : SeLe4n.ThreadId} {ec : Concurrency.CoreId}
    {args : VSpaceMapArgs} {st st' : SystemState}
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) :
    ∃ rootId root s, resolveAsidRoot st args.asid = some (rootId, root) ∧
      root.slotAt? 3 (PageTableSlot.indexOf 3 args.vaddr) = some s ∧
      leafTableAt? st args.asid args.vaddr = some s.table := by
  obtain ⟨_, _, _, st1, _, _, _, hReady, _, hMap, -⟩ := vspaceMapFromFrameCap_ok tid ec args st st' h
  obtain ⟨stB, hB, -⟩ :=
    vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_objects _ _ _ _ _ st st1 hMap
  obtain ⟨rootId, root, hR⟩ := vspaceMapPage_resolves hB
  obtain ⟨s, hs, hL⟩ := leafTableAt?_of_translationReady hR hReady
  exact ⟨rootId, root, s, hR, hs, hL⟩

/-- **The map's arm refuses a root with no leaf table for the address**: on
such a state it answers an error, so it writes nothing. -/
theorem vspaceMapFromFrameCap_refuses_without_leafTable {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {args : VSpaceMapArgs} {st : SystemState}
    (hL : leafTableAt? st args.asid args.vaddr = none) (st' : SystemState) :
    vspaceMapFromFrameCap tid ec args st ≠ .ok ((), st') := fun h => by
  obtain ⟨_, _, _, -, -, hL'⟩ := vspaceMapFromFrameCap_leafTable h
  rw [hL] at hL'; cases hL'

/-- **The map's footprint covers the objects its leaf write touches**: built
from the root and the leaf table the arm resolves before it writes, it holds
the root, the leaf table, the frame and the frame capability's CNode for
write. -/
theorem vspaceMapFromFrameCap_footprint_covers {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {args : VSpaceMapArgs} {st st' : SystemState}
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) :
    ∃ rootId root leaf, resolveAsidRoot st args.asid = some (rootId, root) ∧
      leafTableAt? st args.asid args.vaddr = some leaf ∧
      ∀ (cnRoot frameCn frameId : SeLe4n.ObjId),
        let L := (lockSet_vspaceMap tid cnRoot rootId frameCn frameId leaf).pairs
        (vspaceRootLock rootId, AccessMode.write) ∈ L ∧
        (pageLock leaf, AccessMode.write) ∈ L ∧
        (pageLock frameId, AccessMode.write) ∈ L ∧
        (cnodeLock frameCn, AccessMode.write) ∈ L := by
  obtain ⟨rootId, root, s, hR, -, hL⟩ := vspaceMapFromFrameCap_leafTable h
  exact ⟨rootId, root, s.table, hR, hL, fun cnRoot frameCn frameId =>
    ⟨lockSet_vspaceMap_root_write_mem _ _ _ _ _ _,
     lockSet_vspaceMap_leafTable_write_mem _ _ _ _ _ _,
     lockSet_vspaceMap_frame_write_mem _ _ _ _ _ _,
     lockSet_vspaceMap_frameCnode_write_mem _ _ _ _ _ _⟩⟩

/-! ## The remap -/

/-- **The remap's unmap keeps the root its ASID resolves to and every leaf
table that root resolves.** -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_resolveAsidRoot_tables
    {ec : Concurrency.CoreId} {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hObjInv : st.objects.invExt)
    (h : vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st = .ok ((), st'))
    {rootId : SeLe4n.ObjId} {root : VSpaceRoot}
    (hR : resolveAsidRoot st asid = some (rootId, root)) :
    ∃ root', resolveAsidRoot st' asid = some (rootId, root') ∧ root'.tables = root.tables := by
  obtain ⟨stU, hU, hO⟩ := vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_objects ec asid vaddr
    st st' h
  have hP : st'.asidPools = stU.asidPools := by
    rw [vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_asidPools ec asid vaddr h]
    unfold vspaceUnmapPage at hU
    rw [hR] at hU
    dsimp only at hU
    split at hU
    · cases hU
    · obtain ⟨s1, hS, hF⟩ := storeThenWriteEntry_field SystemState.asidPools (fun _ _ => rfl) hU
      exact (hF.trans ((storeObject_asidPools hS).trans (recordPhysicalWrites_asidPools _ _))).symm
  rw [resolveAsidRoot_of_objects_asidPools hO hP]
  exact vspaceUnmapPage_resolveAsidRoot_tables hObjInv hU hR

/-- **A map or remap that succeeds resolved its leaf table on the state it was
called in**, the table its map writes: a remap's unmap keeps the root and its
tables, so the map after it resolves the same root and leaf table. -/
theorem vspaceMapOrRemapFromFrameCap_leafTable {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {args : VSpaceMapArgs} {st st' : SystemState}
    (hObjInv : st.objects.invExt)
    (h : vspaceMapOrRemapFromFrameCap tid ec args st = .ok ((), st')) :
    ∃ rootId root s, resolveAsidRoot st args.asid = some (rootId, root) ∧
      root.slotAt? 3 (PageTableSlot.indexOf 3 args.vaddr) = some s ∧
      leafTableAt? st args.asid args.vaddr = some s.table ∧
      ∀ st0, vspaceUnmapPageWithShootdownAndIcacheBroadcast ec args.asid args.vaddr st
          = .ok ((), st0) →
        ∃ root0, resolveAsidRoot st0 args.asid = some (rootId, root0) ∧
          leafTableAt? st0 args.asid args.vaddr = some s.table := by
  have hKeep : ∀ rootId root s, resolveAsidRoot st args.asid = some (rootId, root) →
      root.slotAt? 3 (PageTableSlot.indexOf 3 args.vaddr) = some s →
      ∀ st0, vspaceUnmapPageWithShootdownAndIcacheBroadcast ec args.asid args.vaddr st
          = .ok ((), st0) →
        ∃ root0, resolveAsidRoot st0 args.asid = some (rootId, root0) ∧
          leafTableAt? st0 args.asid args.vaddr = some s.table := by
    intro rootId root s hR hs st0 hU
    obtain ⟨root0, hR0, hT⟩ :=
      vspaceUnmapPageWithShootdownAndIcacheBroadcast_resolveAsidRoot_tables hObjInv hU hR
    refine ⟨root0, hR0, ?_⟩
    rw [leafTableAt?_of_resolve hR0]
    unfold VSpaceRoot.slotAt? at hs ⊢
    rw [hT, hs]; rfl
  rcases vspaceMapOrRemapFromFrameCap_cases h with hM | ⟨st0, hU, hM⟩
  · obtain ⟨rootId, root, s, hR, hs, hL⟩ := vspaceMapFromFrameCap_leafTable hM
    exact ⟨rootId, root, s, hR, hs, hL, hKeep rootId root s hR hs⟩
  · obtain ⟨rootId0, root0, s, hR0, hs0, hL0⟩ := vspaceMapFromFrameCap_leafTable hM
    obtain ⟨stU, hUp, -⟩ := vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_objects ec
      args.asid args.vaddr st st0 hU
    obtain ⟨rootId, root, hR⟩ : ∃ rootId root, resolveAsidRoot st args.asid = some (rootId, root) := by
      unfold vspaceUnmapPage at hUp
      cases hR : resolveAsidRoot st args.asid with
      | none => rw [hR] at hUp; cases hUp
      | some p => exact ⟨p.1, p.2, rfl⟩
    obtain ⟨root1, hR1, hT⟩ :=
      vspaceUnmapPageWithShootdownAndIcacheBroadcast_resolveAsidRoot_tables hObjInv hU hR
    have hEq := hR1.symm.trans hR0
    simp only [Option.some.injEq, Prod.mk.injEq] at hEq
    have hs : root.slotAt? 3 (PageTableSlot.indexOf 3 args.vaddr) = some s := by
      unfold VSpaceRoot.slotAt? at hs0 ⊢; rw [← hT, hEq.2]; exact hs0
    refine ⟨rootId, root, s, hR, hs, ?_, hKeep rootId root s hR hs⟩
    rw [leafTableAt?_of_resolve hR, hs]; rfl

/-- **The map-or-remap footprint covers the objects its leaf writes touch**:
built from the root and leaf table resolved on the state the call was made in,
which the remap's unmap keeps, it holds both for write, with the frame and the
frame capability's CNode. -/
theorem vspaceMapOrRemapFromFrameCap_footprint_covers {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {args : VSpaceMapArgs} {st st' : SystemState}
    (hObjInv : st.objects.invExt)
    (h : vspaceMapOrRemapFromFrameCap tid ec args st = .ok ((), st')) :
    ∃ rootId root leaf, resolveAsidRoot st args.asid = some (rootId, root) ∧
      leafTableAt? st args.asid args.vaddr = some leaf ∧
      ∀ (cnRoot frameCn frameId : SeLe4n.ObjId),
        let L := (lockSet_vspaceMap tid cnRoot rootId frameCn frameId leaf).pairs
        (vspaceRootLock rootId, AccessMode.write) ∈ L ∧
        (pageLock leaf, AccessMode.write) ∈ L ∧
        (pageLock frameId, AccessMode.write) ∈ L ∧
        (cnodeLock frameCn, AccessMode.write) ∈ L := by
  obtain ⟨rootId, root, s, hR, -, hL, -⟩ := vspaceMapOrRemapFromFrameCap_leafTable hObjInv h
  exact ⟨rootId, root, s.table, hR, hL, fun cnRoot frameCn frameId =>
    ⟨lockSet_vspaceMap_root_write_mem _ _ _ _ _ _,
     lockSet_vspaceMap_leafTable_write_mem _ _ _ _ _ _,
     lockSet_vspaceMap_frame_write_mem _ _ _ _ _ _,
     lockSet_vspaceMap_frameCnode_write_mem _ _ _ _ _ _⟩⟩

/-! ## The unmap -/

/-- **An unmap that succeeds resolved its root, and its footprint covers the
objects its leaf write touches**: built from that root and the leaf table read
on the same state (`none` where the root holds none), it holds the root and
that leaf table for write. -/
theorem vspaceUnmapPage_footprint_covers {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (h : vspaceUnmapPage asid vaddr st = .ok ((), st'))
    (tid : SeLe4n.ThreadId) :
    ∃ rootId root, resolveAsidRoot st asid = some (rootId, root) ∧
      ∀ (cnRoot frameCn frameId : SeLe4n.ObjId),
        let L := (lockSet_vspaceUnmap tid cnRoot rootId frameCn frameId
          (leafTableAt? st asid vaddr)).pairs
        (vspaceRootLock rootId, AccessMode.write) ∈ L ∧
        ∀ leaf, leafTableAt? st asid vaddr = some leaf → (pageLock leaf, AccessMode.write) ∈ L := by
  unfold vspaceUnmapPage at h
  cases hR : resolveAsidRoot st asid with
  | none => rw [hR] at h; cases h
  | some p =>
    refine ⟨p.1, p.2, rfl, fun cnRoot frameCn frameId =>
      ⟨lockSet_vspaceUnmap_root_write_mem _ _ _ _ _ _, fun leaf hL => ?_⟩⟩
    rw [hL]
    exact lockSet_vspaceUnmap_leafTable_write_mem _ _ _ _ _ _

/-- **On a state whose translations have their tables, an unmap that succeeds
in an address space with a table page has its leaf table**: the translation it
removes had its walk complete. -/
theorem vspaceUnmapPage_leafTable {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState} (hCov : mappingsCovered st)
    (h : vspaceUnmapPage asid vaddr st = .ok ((), st'))
    {rootId : SeLe4n.ObjId} {root : VSpaceRoot}
    (hR : resolveAsidRoot st asid = some (rootId, root)) (hB : root.tableBase.isSome = true) :
    ∃ s, root.slotAt? 3 (PageTableSlot.indexOf 3 vaddr) = some s ∧
      leafTableAt? st asid vaddr = some s.table := by
  unfold vspaceUnmapPage at h
  rw [hR] at h
  dsimp only at h
  cases hU : root.mappings[vaddr]? with
  | none =>
    have : root.unmapPage vaddr = none := by unfold VSpaceRoot.unmapPage; rw [hU]
    rw [this] at h; cases h
  | some e =>
    obtain ⟨-, hObj, -⟩ := resolveAsidRoot_some_implies_obj st asid rootId root hR
    have hW := hCov rootId root hObj hB vaddr e hU
    unfold VSpaceRoot.walkComplete VSpaceRoot.translationLevels at hW
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hW
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hW.2.2
    refine ⟨s, hs, ?_⟩
    rw [leafTableAt?_of_resolve hR, hs]; rfl

end SeLe4n.Kernel
