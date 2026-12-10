-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.API
import SeLe4n.Kernel.Architecture.VSpaceUnmapPerform

/-!
# Address-space operations, split into their checks and their writes

WS-ZA ZA5.4.  The frame map and unmap, the instruction-cache unify and the
page-table install and removal as seL4 splits an invocation: every check is read
from the state first (`…AdmittedAt`), and an admitted operation is its writes
(`…PerformAt`), each in the object's own slot: a root through
`storeVSpaceRootWith`, a frame through `storeFrameWith`, a page table through
`storePageTableWith`, a capability's mapping record through `storeCNodeWith`.
Each `…_of_admitted` theorem is the obligation the dispatcher's
`RefusalCarrying.ofCheckedRefusing` arm discharges: an admitted operation succeeds as
its writes.  A ledger entry a write owes is read back from the object as stored
after the write (`mappedRootLedger`, `rootSlotLedger`),
equal to the specification's because the page tables it reads are unchanged.

The checks are each operation's own refusals, plus the one its stores need to
be in-slot writes: the ASID table names the root for its ASID (frame map and
unmap).  No object-table condition is read: every store writes a key the table
holds, and an insert over a present key never resizes (`RHTable.findsKey_of_get?`,
`RHTable.get?_insert_ne_of_findsKey`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture.SyscallArgDecode

/-- WS-ZA ZA5.4: the root a frame mapping leaves (`VSpaceRoot.mapPage`'s insert). -/
@[inline] def rootWithMapping (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions) (r : VSpaceRoot) : VSpaceRoot :=
  { r with mappings := r.mappings.insert vaddr (paddr, perms) }

/-- WS-ZA ZA5.4: a fresh mapping cell, built out of line so that no caller's
equal literal is hoisted out of the branch that reuses a spare. -/
@[noinline] def mappingCellFresh (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions) :
    Option (RobinHood.RHEntry SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions)) :=
  some ⟨vaddr, (paddr, perms), 0⟩

/-- WS-ZA ZA5.4: the value pair `(paddr, perms)` written over a spare pair `v`:
out of line, so `v` is the only cell the compiler can write it into, and its
address reads back through `v` so that `v` stays live, since an update of every
field would drop `v` and build a fresh pair (as `tlbEntryOverwrite`).  Equal to
the pair (`mappingValueOver_eq`). -/
@[noinline] def mappingValueOver (v : SeLe4n.PAddr × PagePermissions)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions) : SeLe4n.PAddr × PagePermissions :=
  (if v.1.val = paddr.val then v.1 else paddr, perms)

theorem mappingValueOver_eq (v : SeLe4n.PAddr × PagePermissions)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions) :
    mappingValueOver v paddr perms = (paddr, perms) := by
  unfold mappingValueOver
  split
  · rename_i h
    cases v with | mk a b => cases a; cases paddr; simp_all
  · rfl

/-- WS-ZA ZA5.4: the table entry of `vaddr ↦ (paddr, perms)` written over a spare
entry `e` and its value pair, out of line with its distance read back through
`e` (as `mappingValueOver`).  Equal to the entry (`mappingEntryOver_eq`). -/
@[noinline] def mappingEntryOver
    (e : RobinHood.RHEntry SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions))
    (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) (perms : PagePermissions) :
    RobinHood.RHEntry SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions) :=
  ⟨vaddr, mappingValueOver e.value paddr perms, if e.dist = 0 then e.dist else 0⟩

theorem mappingEntryOver_eq
    (e : RobinHood.RHEntry SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions))
    (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) (perms : PagePermissions) :
    mappingEntryOver e vaddr paddr perms = ⟨vaddr, (paddr, perms), 0⟩ := by
  unfold mappingEntryOver
  rw [mappingValueOver_eq]
  split <;> simp_all

/-- WS-ZA ZA5.4: the mapping cell of `vaddr ↦ (paddr, perms)`, written over the
root's spare `o` (its `some`, its entry and its value pair) when it has one, out
of line so those are the cells the compiler writes into; with no spare it is
built (`mappingCellFresh`).  Equal to the fresh cell (`mappingCellOver_eq`). -/
@[noinline] def mappingCellOver
    (o : Option (RobinHood.RHEntry SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions)))
    (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) (perms : PagePermissions) :
    Option (RobinHood.RHEntry SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions)) :=
  match o with
  | some e => some (mappingEntryOver e vaddr paddr perms)
  | none => mappingCellFresh vaddr paddr perms

theorem mappingCellOver_eq
    (o : Option (RobinHood.RHEntry SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions)))
    (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) (perms : PagePermissions) :
    mappingCellOver o vaddr paddr perms = some ⟨vaddr, (paddr, perms), 0⟩ := by
  unfold mappingCellOver
  split
  · rw [mappingEntryOver_eq]
  · rfl

/-- WS-ZA ZA6.35: a root's mapping table with the translation written over its
last spare cell, given the spares `a` taken out of their field: the cell is read
and the array popped before the cell is written, so the cell is the array's
alone when `mappingCellOver` writes it (with no spare it is built). -/
@[inline] def rootMappingFromSpares (r0 : VSpaceRoot) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (a : Array (Option (RobinHood.RHEntry SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions)))) :
    VSpaceRoot :=
  if h : 0 < a.size then
    let o := a[a.size - 1]
    let a' := a.pop
    { r0 with mappings := r0.mappings.insertCell (mappingCellOver o vaddr paddr perms),
              mappingSpare := Squash.mk a' }
  else { r0 with mappings := r0.mappings.insertCell (mappingCellOver none vaddr paddr perms) }

theorem rootMappingFromSpares_eq (r0 : VSpaceRoot) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (a : Array (Option (RobinHood.RHEntry SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions)))) :
    rootMappingFromSpares r0 vaddr paddr perms a =
      { r0 with mappings := r0.mappings.insert vaddr (paddr, perms) } := by
  unfold rootMappingFromSpares
  split <;>
  · cases r0
    simp only [mappingCellOver_eq, RobinHood.RHTable.insertCell_eq, VSpaceRoot.mk.injEq,
      true_and, and_true]
    try exact Subsingleton.elim _ _

/-- WS-ZA ZA5.4: `rootWithMapping` as compiled: the root's spare cells are taken
out of their field before the insert, and the mapping written over the last of
them (`rootMappingFromSpares`) is the cell the table places
(`RHTable.insertCell`), so a map onto a root holding a spare builds no table
entry. -/
@[inline] def rootWithMappingCells (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions) (r : VSpaceRoot) : VSpaceRoot :=
  let sp := r.mappingSpare
  let r0 := { r with mappingSpare := Squash.mk #[] }
  Quot.lift (rootMappingFromSpares r0 vaddr paddr perms)
    (fun a b _ => by rw [rootMappingFromSpares_eq, rootMappingFromSpares_eq]) sp

@[csimp] theorem rootWithMapping_eq_cells : @rootWithMapping = @rootWithMappingCells := by
  funext vaddr paddr perms r
  unfold rootWithMapping rootWithMappingCells
  induction r.mappingSpare using Squash.ind with
  | h a =>
    show _ = rootMappingFromSpares _ vaddr paddr perms a
    rw [rootMappingFromSpares_eq]
    cases r
    simp only [VSpaceRoot.mk.injEq, true_and, and_true]
    exact Subsingleton.elim _ _

/-- WS-ZA ZA5.4: the root a mapping's epoch tag leaves (`tagFrameMapping`). -/
@[inline] def rootWithEpoch (vaddr : SeLe4n.VAddr) (epoch : Nat) (r : VSpaceRoot) :
    VSpaceRoot :=
  { r with mappingEpochs := r.mappingEpochs.insert vaddr epoch }

/-- WS-ZA ZA5.4: a fresh epoch cell, built out of line (as `mappingCellFresh`)
so that its literal is not merged with the arm that reuses a spare. -/
@[noinline] def epochCellFresh (vaddr : SeLe4n.VAddr) (epoch : Nat) :
    Option (RobinHood.RHEntry SeLe4n.VAddr Nat) :=
  some ⟨vaddr, epoch, 0⟩

/-- WS-ZA ZA5.4: the table entry of `vaddr ↦ epoch` written over a spare entry
`e`, out of line with its distance read back through `e` (as
`mappingEntryOver`).  Equal to the entry (`epochEntryOver_eq`). -/
@[noinline] def epochEntryOver (e : RobinHood.RHEntry SeLe4n.VAddr Nat)
    (vaddr : SeLe4n.VAddr) (epoch : Nat) : RobinHood.RHEntry SeLe4n.VAddr Nat :=
  ⟨vaddr, epoch, if e.dist = 0 then e.dist else 0⟩

theorem epochEntryOver_eq (e : RobinHood.RHEntry SeLe4n.VAddr Nat)
    (vaddr : SeLe4n.VAddr) (epoch : Nat) : epochEntryOver e vaddr epoch = ⟨vaddr, epoch, 0⟩ := by
  unfold epochEntryOver
  split <;> simp_all

/-- WS-ZA ZA5.4: the epoch cell of `vaddr ↦ epoch`, written over the root's
spare epoch cell `o` (its `some` and its entry) when it has one, out of line so
those are the cells the compiler writes into; with no spare it is built
(`epochCellFresh`).  Equal to the fresh cell (`epochCellOver_eq`). -/
@[noinline] def epochCellOver (o : Option (RobinHood.RHEntry SeLe4n.VAddr Nat))
    (vaddr : SeLe4n.VAddr) (epoch : Nat) : Option (RobinHood.RHEntry SeLe4n.VAddr Nat) :=
  match o with
  | some e => some (epochEntryOver e vaddr epoch)
  | none => epochCellFresh vaddr epoch

theorem epochCellOver_eq (o : Option (RobinHood.RHEntry SeLe4n.VAddr Nat))
    (vaddr : SeLe4n.VAddr) (epoch : Nat) : epochCellOver o vaddr epoch = some ⟨vaddr, epoch, 0⟩ := by
  unfold epochCellOver
  split
  · rw [epochEntryOver_eq]
  · rfl

/-- WS-ZA ZA6.35: a root's epoch table with the epoch written over its last
spare epoch cell (as `rootMappingFromSpares`). -/
@[inline] def rootEpochFromSpares (r0 : VSpaceRoot) (vaddr : SeLe4n.VAddr) (epoch : Nat)
    (a : Array (Option (RobinHood.RHEntry SeLe4n.VAddr Nat))) : VSpaceRoot :=
  if h : 0 < a.size then
    let o := a[a.size - 1]
    let a' := a.pop
    { r0 with mappingEpochs := r0.mappingEpochs.insertCell (epochCellOver o vaddr epoch),
              epochSpare := Squash.mk a' }
  else { r0 with mappingEpochs := r0.mappingEpochs.insertCell (epochCellOver none vaddr epoch) }

theorem rootEpochFromSpares_eq (r0 : VSpaceRoot) (vaddr : SeLe4n.VAddr) (epoch : Nat)
    (a : Array (Option (RobinHood.RHEntry SeLe4n.VAddr Nat))) :
    rootEpochFromSpares r0 vaddr epoch a =
      { r0 with mappingEpochs := r0.mappingEpochs.insert vaddr epoch } := by
  unfold rootEpochFromSpares
  split <;>
  · cases r0
    simp only [epochCellOver_eq, RobinHood.RHTable.insertCell_eq, VSpaceRoot.mk.injEq,
      true_and, and_true]
    try exact Subsingleton.elim _ _

/-- WS-ZA ZA5.4: `rootWithEpoch` as compiled: the root's spare epoch cells taken
out of their field and the last written over (`rootEpochFromSpares`) as the
cell the table places, so a map onto a root holding a spare builds no epoch
entry, whatever address it maps. -/
@[inline] def rootWithEpochCells (vaddr : SeLe4n.VAddr) (epoch : Nat) (r : VSpaceRoot) :
    VSpaceRoot :=
  let sp := r.epochSpare
  let r0 := { r with epochSpare := Squash.mk #[] }
  Quot.lift (rootEpochFromSpares r0 vaddr epoch)
    (fun a b _ => by rw [rootEpochFromSpares_eq, rootEpochFromSpares_eq]) sp

@[csimp] theorem rootWithEpoch_eq_cells : @rootWithEpoch = @rootWithEpochCells := by
  funext vaddr epoch r
  unfold rootWithEpoch rootWithEpochCells
  induction r.epochSpare using Squash.ind with
  | h a =>
    show _ = rootEpochFromSpares _ vaddr epoch a
    rw [rootEpochFromSpares_eq]
    cases r
    simp only [VSpaceRoot.mk.injEq, true_and, and_true]
    exact Subsingleton.elim _ _

/-- WS-ZA ZA5.4: the frame a mapping's epoch tag leaves: its counter advanced.
WS-SX SX43 (D72): and its sticky mode set from the mapping's rights. -/
@[inline] def frameWithNextEpoch (perms : PagePermissions) (f : FrameObject) : FrameObject :=
  { f with mapEpoch := f.mapEpoch + 1, writeMode := f.writeMode || perms.write, executeMode := f.executeMode || perms.execute }

/-- WS-ZA ZA5.4: the frame's map epoch, read as a word. -/
@[inline] def frameMapEpochOf (st : SystemState) (frameId : SeLe4n.ObjId) : Nat :=
  match st.getFrame? frameId with
  | some f => f.mapEpoch
  | none => 0

/-- WS-SX SX53.3 part 3.5.4: the descriptor word the root at `rootId` holds for
`vaddr` (`mappingDescriptorWord`), the word the tag writes back beside the
epoch, so the page's leaf entry keeps its descriptor. -/
@[inline] def rootDescriptorWordOf (st : SystemState) (rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) : UInt64 :=
  match st.getVSpaceRoot? rootId with
  | some r => Architecture.mappingDescriptorWord r vaddr
  | none => 0

/-- WS-ZA ZA5.4: the capability's mapping record written in its CNode slot —
`cspaceRecordFrameMappingImpl`'s write, total: the record's words go into the
slot's own capability (`CNode.recordMappingCells`). -/
@[inline] def recordFrameMappingAt (st : SystemState) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (m : FrameMapping) : SystemState :=
  match st.getCNode? cnode with
  | some cn =>
    match cn.lookup slot with
    | some _ => st.storeCNodeWith cnode (·.recordMappingCells slot m.asid m.vaddr m.epoch)
    | none => st
  | none => st

/-- WS-ZA ZA5.4: **the map's address-space step, written in place** — the
mapping in the root's slot, its descriptor store on the ledger, the page's leaf
entry written with its descriptor in the leaf table's slot (WS-SX SX53.3 part
3.5.2), the executing core's flush, drain and fill
(`vspaceMapPageCheckedWithShootdownFromStatePerCore` on an admitted fresh map). -/
@[inline] def vspaceMapStepAt (ec : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (rootId : SeLe4n.ObjId) (st : SystemState) : SystemState :=
  let st1 := st.storeVSpaceRootWith rootId (rootWithMapping vaddr paddr perms)
  let st1 := Architecture.recordPhysicalWrites st1 (mappedRootLedger st1 rootId vaddr)
  let st1 := Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr)
    (Architecture.userPageDescriptorValue paddr perms) 0 st1
  let st2 := { st1 with tlb := adapterFlushTlbByVAddr st1.tlb asid vaddr }
  Architecture.tlbFillOnCore
    (Architecture.drainInitiatorPageOnCore st2 ec asid vaddr) ec asid vaddr

/-- WS-ZA ZA5.4: **an admitted frame map's writes**, each in its object's slot:
the address-space step, the epoch tag in the root, the page's leaf entry (its
descriptor and the epoch, WS-SX SX53.3 part 3.5.4) and the frame, and the
record on the capability. -/
def vspaceMapPerformAt (ec : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (rootId frameId cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) :
    SystemState :=
  let st3 := vspaceMapStepAt ec asid vaddr paddr perms rootId st
  let epoch := frameMapEpochOf st3 frameId
  let d := rootDescriptorWordOf st3 rootId vaddr
  let st4 := st3.storeVSpaceRootWith rootId (rootWithEpoch vaddr epoch)
  let st4 := Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr)
    d epoch.toUInt64 st4
  let st5 := st4.storeFrameWith frameId (frameWithNextEpoch perms)
  recordFrameMappingAt st5 cnode slot { asid := asid, vaddr := vaddr, epoch := epoch }

/-- WS-ZA ZA5.4: **the frame map's checks**, read from the state before any
write: `vspaceMapFromFrameCap`'s refusals past the frame resolution, the
address-space step's (`vspaceMapPageCheckedWithFlushFromState`), the ASID
table naming `rootId`, and the epoch tag's room (`tagFrameMapping`).  Exact:
past the arm's earlier checks, it fails only where `vspaceMapFreshRefusalAt`
reads a refusal (`vspaceMapAdmittedAt_of_freshRefusalAt_none`).  `rootId` is the root the
invoked capability names, which the dispatcher's authorisation check resolved
for `args.asid`. -/
@[inline] def vspaceMapAdmittedAt (st : SystemState) (args : VSpaceMapArgs) (frameCap : Capability)
    (frame : FrameObject) (rootId : SeLe4n.ObjId) : Bool :=
  (match frameMappingAdmissible frameCap frame args.perms with
   | .ok () => true
   | .error _ => false) &&
  args.vaddr.inUserWindow &&
  !capabilityMappingLive st frameCap &&
  Architecture.asidTranslationReady st args.asid args.vaddr &&
  (match validateVSpaceMapPermsForMemoryKind frame.base args.perms st.machine.memoryMap with
   | .ok _ => true
   | .error _ => false) &&
  args.vaddr.isCanonical &&
  decide (frame.base.toNat < 2 ^ st.machine.physicalAddressWidth) &&
  frame.base.toNat % Architecture.pageBytes == 0 &&
  args.perms.wxCompliant &&
  Architecture.pageMappingAligned args.vaddr frame.base &&
  (match st.getVSpaceRoot? rootId with
   | some root =>
     root.asid == args.asid && decide (args.asid ≠ SeLe4n.ASID.invalid) &&
       (root.mappings[args.vaddr]?).isNone
   | none => false) &&
  st.asidHolds args.asid rootId &&
  mapEpochRoomFor frame.mapEpoch

-- ============================================================================
-- An admitted map is its writes
-- ============================================================================

/-- A fresh, aligned, W^X-compliant mapping is `rootWithMapping`. -/
theorem mapPage_eq_rootWithMapping {root : VSpaceRoot} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} (hWx : perms.wxCompliant = true)
    (hAl : Architecture.pageMappingAligned vaddr paddr = true)
    (hF : root.mappings[vaddr]? = none) :
    root.mapPage vaddr paddr perms = some (rootWithMapping vaddr paddr perms root) := by
  unfold Architecture.pageMappingAligned at hAl
  simp only [Bool.and_eq_true, beq_iff_eq, Architecture.pageBytes] at hAl
  unfold VSpaceRoot.mapPage
  simp [hWx, hAl.1, hAl.2, hF, rootWithMapping]

open SeLe4n.Kernel.RobinHood in
/-- **The address-space step of an admitted map is `vspaceMapStepAt`**: a fresh
map posts no shootdown, and its root store is the in-slot write. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore_eq_stepAt
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions) (rootId : SeLe4n.ObjId)
    (root : VSpaceRoot) (st : SystemState)
    (hR : st.objects[rootId]? = some (.vspaceRoot root)) (hAs : root.asid = asid)
    (hVa : asid ≠ SeLe4n.ASID.invalid)
    (hH : st.asidHolds asid rootId = true) (hF : root.mappings[vaddr]? = none)
    (hWx : perms.wxCompliant = true) (hAl : Architecture.pageMappingAligned vaddr paddr = true)
    (hCanon : vaddr.isCanonical = true)
    (hBound : paddr.toNat < 2 ^ st.machine.physicalAddressWidth)
    (hPg : paddr.toNat % Architecture.pageBytes = 0) :
    Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec asid vaddr paddr perms st
      = .ok ((), vspaceMapStepAt ec asid vaddr paddr perms rootId st) := by
  have hIn : st.objects.findsKey rootId = true :=
    RHTable.findsKey_of_get? (by rw [← RHTable_getElem?_eq_get?]; exact hR)
  have hRes := resolveAsidRoot_of_holds hVa hH hR hAs
  have hFresh : Architecture.vspaceHasTranslation st asid vaddr = false := by
    unfold Architecture.vspaceHasTranslation
    rw [hRes]
    simp [VSpaceRoot.lookup, hF]
  have hMap := mapPage_eq_rootWithMapping (root := root) hWx hAl hF
  let f := rootWithMapping vaddr paddr perms
  have hf : (f root).asid = root.asid := rfl
  let st1 := st.storeVSpaceRootWith rootId f
  -- the ledger the specification records is the one read back from the stored root
  have hObj1 : st1.objects[rootId]? = some (.vspaceRoot (f root)) := by
    show (st.storeVSpaceRootWith rootId f).objects[rootId]? = _
    rw [SystemState.storeVSpaceRootWith_objects hR f, RHTable_getElem?_eq_get?,
      RHTable.get?_insert_self_of_findsKey _ hIn]
  have hLedger : mappedRootLedger st1 rootId vaddr =
      (Architecture.mappingStore? st (f root) vaddr).toList := by
    unfold mappedRootLedger
    rw [show st1.getVSpaceRoot? rootId = some (f root) by
      simp only [SystemState.getVSpaceRoot?, hObj1]]
    dsimp only
    rw [mappingStore?_congr (storeVSpaceRootWith_getPageTable? hR f)]
  have hStore : storeObject rootId (.vspaceRoot (f root))
      (Architecture.recordPhysicalWrites st (Architecture.mappingStore? st (f root) vaddr).toList)
      = .ok ((), Architecture.recordPhysicalWrites st1 (mappedRootLedger st1 rootId vaddr)) := by
    rw [hLedger, ← storeVSpaceRootWith_recordPhysicalWrites]
    exact SystemState.storeObject_vspaceRoot_eq_storeVSpaceRootWith
      (st := Architecture.recordPhysicalWrites st _) hR f
  unfold Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore
  rw [Architecture.vspaceMapPageCheckedWithShootdownFromState_fresh_inert _ _ _ _ _ _ hFresh]
  unfold Architecture.vspaceMapPageCheckedWithFlushFromState
  simp only [hCanon, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hBound, decide_true,
    hPg, bne_self_eq_false]
  unfold Architecture.vspaceMapPageWithFlush Architecture.vspaceMapPage
  rw [hRes]
  simp only [hWx, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hMap]
  rw [Architecture.storeThenWriteEntry_of_store hStore]
  rfl

open SeLe4n.Kernel.RobinHood in
/-- **The epoch tag of an admitted map is its in-slot writes**: the epoch
beside the translation in the root, the page's leaf entry written with its
descriptor `d` and the epoch (WS-SX SX53.3 part 3.5.4), the counter advanced in
the frame. -/
theorem tagFrameMapping_eq_inSlot (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (rootId frameId : SeLe4n.ObjId) {perms : PagePermissions} (st : SystemState) (root : VSpaceRoot) (fr : FrameObject)
    {d : UInt64}
    (hR : st.objects[rootId]? = some (.vspaceRoot root)) (hAs : root.asid = asid)
    (hVa : asid ≠ SeLe4n.ASID.invalid)
    (hH : st.asidHolds asid rootId = true) (hFr : st.objects[frameId]? = some (.frame fr))
    (hNe : rootId ≠ frameId)
    (hRoom : mapEpochRoomFor fr.mapEpoch = true)
    (hD : Architecture.mappingDescriptorWord root vaddr = d) :
    tagFrameMapping asid vaddr frameId perms st =
      .ok (fr.mapEpoch, (Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr)
        d fr.mapEpoch.toUInt64
        (st.storeVSpaceRootWith rootId (rootWithEpoch vaddr fr.mapEpoch))).storeFrameWith
        frameId (frameWithNextEpoch perms)) := by
  have hIn : st.objects.findsKey rootId = true :=
    RHTable.findsKey_of_get? (by rw [← RHTable_getElem?_eq_get?]; exact hR)
  have hRes := resolveAsidRoot_of_holds hVa hH hR hAs
  have hG : st.getFrame? frameId = some fr := by simp only [SystemState.getFrame?, hFr]
  have hS1 := SystemState.storeObject_vspaceRoot_eq_storeVSpaceRootWith hR
    (rootWithEpoch vaddr fr.mapEpoch)
  have hO4 := SystemState.storeVSpaceRootWith_objects hR (rootWithEpoch vaddr fr.mapEpoch)
  have hFr4 : (st.storeVSpaceRootWith rootId (rootWithEpoch vaddr fr.mapEpoch)).objects[frameId]?
      = some (.frame fr) := by
    rw [hO4, RHTable_getElem?_eq_get?, RHTable.get?_insert_ne_of_findsKey _ _ hIn hNe]
    exact hFr
  have hFrW : (Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr)
      d fr.mapEpoch.toUInt64
      (st.storeVSpaceRootWith rootId (rootWithEpoch vaddr fr.mapEpoch))).objects[frameId]?
      = some (.frame fr) := by
    rw [Architecture.writeSlotEntryState_get?_of_not_table (by decide)
      (fun t h => by rw [hFr4] at h; cases h)]
    exact hFr4
  have hS2 := SystemState.storeObject_frame_eq_storeFrameWith hFrW (frameWithNextEpoch perms)
  unfold tagFrameMapping
  rw [hG, hRes]
  simp only [hRoom, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show (KernelObject.vspaceRoot { root with mappingEpochs := root.mappingEpochs.insert vaddr fr.mapEpoch })
      = .vspaceRoot (rootWithEpoch vaddr fr.mapEpoch root) from rfl, hD,
    Architecture.storeThenWriteEntry_of_store hS1]
  dsimp only
  rw [show (KernelObject.frame { fr with mapEpoch := fr.mapEpoch + 1, writeMode := fr.writeMode || perms.write, executeMode := fr.executeMode || perms.execute })
      = .frame (frameWithNextEpoch perms fr) from rfl, hS2]

/-- **The record of an admitted map is its in-slot write.** -/
theorem cspaceRecordFrameMapping_eq_recordAt (st : SystemState) (addr : CSpaceAddr)
    (m : FrameMapping) (cn : CNode) (cap : Capability)
    (hC : st.objects[addr.cnode]? = some (.cnode cn)) (hL : cn.lookup addr.slot = some cap) :
    cspaceRecordFrameMapping addr m st = .ok ((), recordFrameMappingAt st addr.cnode addr.slot m) := by
  rw [cspaceRecordFrameMapping_eq_impl]
  unfold cspaceRecordFrameMappingImpl recordFrameMappingAt
  rw [(SystemState.getCNode?_eq_some_iff st addr.cnode cn).2 hC]
  simp only [hL]

/-- The address-space step writes the root and the page's leaf entry among the
objects, and keeps the ASID table. -/
theorem vspaceMapStepAt_objects (ec : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (rootId : SeLe4n.ObjId) (st : SystemState) :
    (vspaceMapStepAt ec asid vaddr paddr perms rootId st).objects =
        (Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr)
          (Architecture.userPageDescriptorValue paddr perms) 0
          (st.storeVSpaceRootWith rootId (rootWithMapping vaddr paddr perms))).objects ∧
      (vspaceMapStepAt ec asid vaddr paddr perms rootId st).asidPools =
        (st.storeVSpaceRootWith rootId (rootWithMapping vaddr paddr perms)).asidPools := by
  unfold vspaceMapStepAt
  dsimp only
  generalize hS1 : Architecture.recordPhysicalWrites (st.storeVSpaceRootWith rootId (rootWithMapping vaddr paddr perms))
      (mappedRootLedger (st.storeVSpaceRootWith rootId (rootWithMapping vaddr paddr perms)) rootId vaddr) = s1
  have hO1 : s1.objects = (st.storeVSpaceRootWith rootId (rootWithMapping vaddr paddr perms)).objects := by
    rw [← hS1]; rfl
  have hA1 : s1.asidPools = (st.storeVSpaceRootWith rootId (rootWithMapping vaddr paddr perms)).asidPools := by
    rw [← hS1]; rfl
  generalize hW : Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr)
    (Architecture.userPageDescriptorValue paddr perms) 0 s1 = w
  have h := Architecture.tlbFillOnCore_frame
    (Architecture.drainInitiatorPerCoreView
      { w with tlb := adapterFlushTlbByVAddr w.tlb asid vaddr }
      ec [Architecture.encodePageInvalidation asid vaddr]) ec asid vaddr
  have hWw := Architecture.writeSlotEntry_ok_with (Architecture.writeSlotEntry_eq_state rootId 4
    (Architecture.leafEntryIndex vaddr) (Architecture.userPageDescriptorValue paddr perms) 0 s1)
  rw [hW] at hWw
  refine ⟨h.1.trans ?_, h.2.1.trans ?_⟩
  · show w.objects = _
    rw [← hW, Architecture.writeSlotEntryState_objects_congr hO1]
  · show w.asidPools = _
    rw [hWw]; exact hA1

open SeLe4n.Kernel.RobinHood in
/-- **WS-ZA ZA5.4: an admitted frame map is its writes.**  The obligation the
dispatcher's `RefusalCarrying.ofCheckedRefusing` arm discharges: past the frame
resolution, the checks `vspaceMapAdmittedAt` reads are every refusal
`vspaceMapFromFrameCap` can make, and the map then runs as
`vspaceMapPerformAt`, each store in its object's slot. -/
theorem vspaceMapFromFrameCap_of_admitted (tid : SeLe4n.ThreadId) (ec : Concurrency.CoreId)
    (args : VSpaceMapArgs) (st : SystemState) (frameSlot : CSpaceAddr) (frameCap : Capability)
    (frame : FrameObject) (rootId : SeLe4n.ObjId)
    (hRes : resolveVSpaceMapFrame tid args st = .ok (frameSlot, frameCap, frame))
    (hA : vspaceMapAdmittedAt st args frameCap frame rootId = true) :
    vspaceMapFromFrameCap tid ec args st =
      .ok ((), vspaceMapPerformAt ec args.asid args.vaddr frame.base args.perms rootId
        (frameCapObjId frameCap) frameSlot.cnode frameSlot.slot st) := by
  obtain ⟨_, frameObjId, _, _, hTgt, hFrame, _, hSlot⟩ :=
    resolveVSpaceMapFrame_ok_authorised tid args st frameSlot frameCap frame hRes
  have hFid : frameCapObjId frameCap = frameObjId := by unfold frameCapObjId; rw [hTgt]
  have hFr : st.objects[frameObjId]? = some (.frame frame) :=
    (SystemState.getFrame?_eq_some_iff st frameObjId frame).1 hFrame
  unfold vspaceMapAdmittedAt at hA
  cases hFA : frameMappingAdmissible frameCap frame args.perms with
  | error e => simp [hFA] at hA
  | ok u =>
  cases u
  cases hV : validateVSpaceMapPermsForMemoryKind frame.base args.perms st.machine.memoryMap with
  | error e => simp [hV] at hA
  | ok p =>
  have hP := validateVSpaceMapPermsForMemoryKind_ok_eq _ _ _ _ hV
  subst hP
  cases hGR : st.getVSpaceRoot? rootId with
  | none => simp [hGR] at hA
  | some root =>
  have hR : st.objects[rootId]? = some (.vspaceRoot root) :=
    (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).1 hGR
  simp only [hFA, hV, hGR, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hWin, hLive⟩, hReady⟩, -⟩, hCanon⟩, hBound⟩, hPg⟩, hWx⟩, hAl⟩,
    ⟨⟨hAs, hVa⟩, hFresh⟩⟩, hH⟩, hRoom⟩ := hA
  have hNe : rootId ≠ frameObjId := by
    intro h; rw [h, hFr] at hR; cases hR
  have hKR : st.objects.findsKey rootId = true :=
    RHTable.findsKey_of_get? (by rw [← RHTable_getElem?_eq_get?]; exact hR)
  -- the address-space step
  have hStep := vspaceMapPageCheckedWithShootdownFromStatePerCore_eq_stepAt ec args.asid args.vaddr
    frame.base args.perms rootId root st hR hAs hVa hH hFresh hWx hAl hCanon hBound hPg
  let f := rootWithMapping args.vaddr frame.base args.perms
  let st3 := vspaceMapStepAt ec args.asid args.vaddr frame.base args.perms rootId st
  obtain ⟨hO3, hA3⟩ := vspaceMapStepAt_objects ec args.asid args.vaddr frame.base args.perms rootId st
  -- the root store, then the leaf entry: inserts over present keys, which never resize
  let sR := st.storeVSpaceRootWith rootId f
  have hOR : sR.objects = st.objects.insert rootId (.vspaceRoot (f root)) :=
    SystemState.storeVSpaceRootWith_objects hR f
  have hRR : sR.objects[rootId]? = some (.vspaceRoot (f root)) := by
    rw [hOR, RHTable_getElem?_eq_get?, RHTable.get?_insert_self_of_findsKey _ hKR]
  have hKeep : ∀ x, (∀ t, sR.objects[x]? ≠ some (KernelObject.pageTable t)) →
      st3.objects[x]? = sR.objects[x]? := fun x hX => by
    rw [hO3]; exact Architecture.writeSlotEntryState_get?_of_not_table (by decide) hX
  have hA3' : st3.asidPools = st.asidPools := by
    rw [hA3, SystemState.storeVSpaceRootWith_asidPools]
  have hR3 : st3.objects[rootId]? = some (.vspaceRoot (f root)) := by
    rw [hKeep rootId (fun t h => by rw [hRR] at h; cases h), hRR]
  have hFrR : sR.objects[frameObjId]? = some (.frame frame) := by
    rw [hOR, RHTable_getElem?_eq_get?, RHTable.get?_insert_ne_of_findsKey _ _ hKR hNe]
    exact hFr
  have hFr3 : st3.objects[frameObjId]? = some (.frame frame) := by
    rw [hKeep frameObjId (fun t h => by rw [hFrR] at h; cases h), hFrR]
  have hP3 : ∀ oid, st3.asidPoolAt? oid = st.asidPoolAt? oid := fun oid => by
    have hW : st3.asidPoolAt? oid = (Architecture.writeSlotEntryState rootId 4
        (Architecture.leafEntryIndex args.vaddr)
        (Architecture.userPageDescriptorValue frame.base args.perms) 0 sR).asidPoolAt? oid := by
      unfold SystemState.asidPoolAt?; rw [hO3]
    rw [hW, Architecture.writeSlotEntryState_asidPoolAt? oid (by decide)]
    unfold SystemState.asidPoolAt?
    by_cases hk : rootId = oid
    · subst hk; rw [hRR, hR]
    · rw [hOR, RHTable_getElem?_eq_get?, RHTable.get?_insert_ne_of_findsKey _ _ hKR hk,
        ← RHTable_getElem?_eq_get?]
  have hH3 : st3.asidHolds args.asid rootId = true := by
    refine SystemState.asidHolds_of_asidLookup ?_
    rw [SystemState.asidLookup_congr (SystemState.asidPoolView_congr hA3' hP3)]
    exact SystemState.asidLookup_of_asidHolds hH
  have hTag := tagFrameMapping_eq_inSlot args.asid args.vaddr rootId frameObjId (perms := args.perms) st3 (f root) frame
    hR3 hAs hVa hH3 hFr3 hNe hRoom (d := rootDescriptorWordOf st3 rootId args.vaddr)
    (by unfold rootDescriptorWordOf; simp only [SystemState.getVSpaceRoot?, hR3])
  have hEpoch : frameMapEpochOf st3 frameObjId = frame.mapEpoch := by
    unfold frameMapEpochOf; simp only [SystemState.getFrame?, hFr3]
  -- the record
  let st4r := st3.storeVSpaceRootWith rootId (rootWithEpoch args.vaddr frame.mapEpoch)
  let st4 := Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex args.vaddr)
    (rootDescriptorWordOf st3 rootId args.vaddr) frame.mapEpoch.toUInt64 st4r
  let st5 := st4.storeFrameWith frameObjId (frameWithNextEpoch args.perms)
  have hO4r : st4r.objects = st3.objects.insert rootId
      (.vspaceRoot (rootWithEpoch args.vaddr frame.mapEpoch (f root))) :=
    SystemState.storeVSpaceRootWith_objects hR3 _
  have hK3 : st3.objects.findsKey rootId = true :=
    RHTable.findsKey_of_get? (by rw [← RHTable_getElem?_eq_get?]; exact hR3)
  have hKeep4 : ∀ x, (∀ t, st4r.objects[x]? ≠ some (KernelObject.pageTable t)) →
      st4.objects[x]? = st4r.objects[x]? := fun x hX =>
    Architecture.writeSlotEntryState_get?_of_not_table (by decide) hX
  have hFr4r : st4r.objects[frameObjId]? = some (.frame frame) := by
    rw [hO4r, RHTable_getElem?_eq_get?, RHTable.get?_insert_ne_of_findsKey _ _ hK3 hNe]
    exact hFr3
  have hFr4 : st4.objects[frameObjId]? = some (.frame frame) := by
    rw [hKeep4 _ (fun t h => by rw [hFr4r] at h; cases h)]; exact hFr4r
  have hK4 : st4.objects.findsKey frameObjId = true :=
    RHTable.findsKey_of_get? (by rw [← RHTable_getElem?_eq_get?]; exact hFr4)
  have hO5 : st5.objects = st4.objects.insert frameObjId (.frame (frameWithNextEpoch args.perms frame)) :=
    SystemState.storeFrameWith_objects hFr4 _
  obtain ⟨cn, hCn, hLk⟩ : ∃ cn, st.objects[frameSlot.cnode]? = some (.cnode cn) ∧
      cn.lookup frameSlot.slot = some frameCap := by
    unfold SystemState.lookupSlotCap at hSlot
    cases hC : SystemState.lookupCNode st frameSlot.cnode with
    | none => rw [hC] at hSlot; cases hSlot
    | some cn =>
      rw [hC] at hSlot
      refine ⟨cn, ?_, hSlot⟩
      unfold SystemState.lookupCNode at hC
      split at hC
      · next c hx => cases hC; exact hx
      · cases hC
  have hCR : frameSlot.cnode ≠ rootId := by intro h; rw [h, hR] at hCn; cases hCn
  have hCF : frameSlot.cnode ≠ frameObjId := by intro h; rw [h, hFr] at hCn; cases hCn
  have hCnR : sR.objects[frameSlot.cnode]? = some (.cnode cn) := by
    rw [hOR, RHTable_getElem?_eq_get?,
      RHTable.get?_insert_ne_of_findsKey _ _ hKR (Ne.symm hCR)]
    exact hCn
  have hCn3 : st3.objects[frameSlot.cnode]? = some (.cnode cn) := by
    rw [hKeep _ (fun t h => by rw [hCnR] at h; cases h), hCnR]
  have hCn5 : st5.objects[frameSlot.cnode]? = some (.cnode cn) := by
    have hCn4r : st4r.objects[frameSlot.cnode]? = some (.cnode cn) := by
      rw [hO4r, RHTable_getElem?_eq_get?,
        RHTable.get?_insert_ne_of_findsKey _ _ hK3 (Ne.symm hCR),
        ← RHTable_getElem?_eq_get?]
      exact hCn3
    rw [hO5, RHTable_getElem?_eq_get?,
      RHTable.get?_insert_ne_of_findsKey _ _ hK4 (Ne.symm hCF), ← RHTable_getElem?_eq_get?,
      hKeep4 _ (fun t h => by rw [hCn4r] at h; cases h)]
    exact hCn4r
  have hRec := cspaceRecordFrameMapping_eq_recordAt st5 frameSlot
    { asid := args.asid, vaddr := args.vaddr, epoch := frame.mapEpoch } cn frameCap hCn5 hLk
  -- the arm
  unfold vspaceMapFromFrameCap
  rw [hRes]
  dsimp only
  rw [hFA]
  dsimp only
  simp only [hWin, hLive, hReady, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hV]
  dsimp only
  rw [hStep]
  dsimp only
  rw [hFid, hTag]
  dsimp only
  rw [hRec]
  unfold vspaceMapPerformAt
  simp only [show frameMapEpochOf (vspaceMapStepAt ec args.asid args.vaddr frame.base args.perms
    rootId st) frameObjId = frame.mapEpoch from hEpoch]
  rfl


open SeLe4n.Kernel.RobinHood in
/-- **A frame map whose frame has no epoch left is refused with
`resourceExhausted`**, on the state the call was made in: every earlier check
passes, the address-space step runs, and the epoch tag refuses before either of
its stores (`tagFrameMapping`).  The last refusal `vspaceMapFreshRefusalAt`
reads. -/
theorem vspaceMapFromFrameCap_of_epochExhausted (tid : SeLe4n.ThreadId) (ec : Concurrency.CoreId)
    (args : VSpaceMapArgs) (st : SystemState) (frameSlot : CSpaceAddr) (frameCap : Capability)
    (frame : FrameObject) (rid : SeLe4n.ObjId) (root : VSpaceRoot)
    (hRes : resolveVSpaceMapFrame tid args st = .ok (frameSlot, frameCap, frame))
    (hFA : frameMappingAdmissible frameCap frame args.perms = .ok ())
    (hWin : args.vaddr.inUserWindow = true)
    (hLive : capabilityMappingLive st frameCap = false)
    (hReady : Architecture.asidTranslationReady st args.asid args.vaddr = true)
    (hV : validateVSpaceMapPermsForMemoryKind frame.base args.perms st.machine.memoryMap =
      .ok args.perms)
    (hCanon : args.vaddr.isCanonical = true)
    (hBound : frame.base.toNat < 2 ^ st.machine.physicalAddressWidth)
    (hPg : frame.base.toNat % Architecture.pageBytes = 0)
    (hWx : args.perms.wxCompliant = true)
    (hAl : Architecture.pageMappingAligned args.vaddr frame.base = true)
    (hRA : Architecture.resolveAsidRoot st args.asid = some (rid, root))
    (hFresh : root.mappings[args.vaddr]? = none)
    (hRoom : mapEpochRoomFor frame.mapEpoch = false) :
    vspaceMapFromFrameCap tid ec args st = .error .resourceExhausted := by
  obtain ⟨_, frameObjId, _, _, hTgt, hFrame, _, _⟩ :=
    resolveVSpaceMapFrame_ok_authorised tid args st frameSlot frameCap frame hRes
  have hFid : frameCapObjId frameCap = frameObjId := by unfold frameCapObjId; rw [hTgt]
  have hFr : st.objects[frameObjId]? = some (.frame frame) :=
    (SystemState.getFrame?_eq_some_iff st frameObjId frame).1 hFrame
  obtain ⟨hLk, hR, hAs⟩ := Architecture.resolveAsidRoot_some_implies_obj st args.asid rid root hRA
  have hVa := Architecture.resolveAsidRoot_some_ne_invalid hRA
  have hH : st.asidHolds args.asid rid = true := SystemState.asidHolds_of_asidLookup hLk
  have hNe : rid ≠ frameObjId := by
    intro h; rw [h, hFr] at hR; cases hR
  have hKR : st.objects.findsKey rid = true :=
    RHTable.findsKey_of_get? (by rw [← RHTable_getElem?_eq_get?]; exact hR)
  have hStep := vspaceMapPageCheckedWithShootdownFromStatePerCore_eq_stepAt ec args.asid args.vaddr
    frame.base args.perms rid root st hR hAs hVa hH hFresh hWx hAl hCanon hBound hPg
  let f := rootWithMapping args.vaddr frame.base args.perms
  let st3 := vspaceMapStepAt ec args.asid args.vaddr frame.base args.perms rid st
  obtain ⟨hO3, hA3⟩ := vspaceMapStepAt_objects ec args.asid args.vaddr frame.base args.perms rid st
  let sR := st.storeVSpaceRootWith rid f
  have hOR : sR.objects = st.objects.insert rid (.vspaceRoot (f root)) :=
    SystemState.storeVSpaceRootWith_objects hR f
  have hRR : sR.objects[rid]? = some (.vspaceRoot (f root)) := by
    rw [hOR, RHTable_getElem?_eq_get?, RHTable.get?_insert_self_of_findsKey _ hKR]
  have hKeep : ∀ x, (∀ t, sR.objects[x]? ≠ some (KernelObject.pageTable t)) →
      st3.objects[x]? = sR.objects[x]? := fun x hX => by
    rw [hO3]; exact Architecture.writeSlotEntryState_get?_of_not_table (by decide) hX
  have hR3 : st3.objects[rid]? = some (.vspaceRoot (f root)) := by
    rw [hKeep rid (fun t h => by rw [hRR] at h; cases h), hRR]
  have hFrR : sR.objects[frameObjId]? = some (.frame frame) := by
    rw [hOR, RHTable_getElem?_eq_get?, RHTable.get?_insert_ne_of_findsKey _ _ hKR hNe]
    exact hFr
  have hFr3 : st3.objects[frameObjId]? = some (.frame frame) := by
    rw [hKeep frameObjId (fun t h => by rw [hFrR] at h; cases h), hFrR]
  have hA3' : st3.asidPools = st.asidPools := by
    rw [hA3, SystemState.storeVSpaceRootWith_asidPools]
  have hP3 : ∀ oid, st3.asidPoolAt? oid = st.asidPoolAt? oid := fun oid => by
    have hW : st3.asidPoolAt? oid = (Architecture.writeSlotEntryState rid 4
        (Architecture.leafEntryIndex args.vaddr)
        (Architecture.userPageDescriptorValue frame.base args.perms) 0 sR).asidPoolAt? oid := by
      unfold SystemState.asidPoolAt?; rw [hO3]
    rw [hW, Architecture.writeSlotEntryState_asidPoolAt? oid (by decide)]
    unfold SystemState.asidPoolAt?
    by_cases hk : rid = oid
    · subst hk; rw [hRR, hR]
    · rw [hOR, RHTable_getElem?_eq_get?, RHTable.get?_insert_ne_of_findsKey _ _ hKR hk,
        ← RHTable_getElem?_eq_get?]
  have hH3 : st3.asidHolds args.asid rid = true := by
    refine SystemState.asidHolds_of_asidLookup ?_
    rw [SystemState.asidLookup_congr (SystemState.asidPoolView_congr hA3' hP3)]
    exact SystemState.asidLookup_of_asidHolds hH
  have hRes3 := resolveAsidRoot_of_holds (root := f root) hVa hH3 hR3 hAs
  have hTag : tagFrameMapping args.asid args.vaddr frameObjId args.perms st3 =
      .error .resourceExhausted := by
    unfold tagFrameMapping
    rw [show st3.getFrame? frameObjId = some frame by simp only [SystemState.getFrame?, hFr3],
      hRes3]
    simp only [hRoom, Bool.not_false, ↓reduceIte]
  unfold vspaceMapFromFrameCap
  rw [hRes]
  dsimp only
  rw [hFA]
  dsimp only
  simp only [hWin, hLive, hReady, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hV]
  dsimp only
  rw [hStep]
  dsimp only
  rw [hFid, hTag]

-- ============================================================================
-- The instruction-cache unify
-- ============================================================================

/-- WS-ZA ZA5.4: **the unify's checks**: the ASID resolves and maps `vaddr`
(`vspaceUnifyInstructionPage`'s two refusals). -/
def vspaceUnifyAdmittedAt (st : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) :
    Bool :=
  match Architecture.resolveAsidRoot st asid with
  | some (_, root) => (VSpaceRoot.lookup root vaddr).isSome
  | none => false

/-- WS-ZA ZA5.4: **an admitted unify's writes**: the domain-wide invalidate and
its record on the emission ledger.  The identity when the checks refuse. -/
noncomputable def vspaceUnifyPerformAt (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (st : SystemState) :
    SystemState :=
  match Architecture.resolveAsidRoot st asid with
  | some (_, root) =>
    match VSpaceRoot.lookup root vaddr with
    | some (paddr, _) =>
      Architecture.recordIcacheMaintenance
        (Architecture.icInvalidateBroadcast st Architecture.icBroadcastReach (.unifyPage paddr))
        (.unifyPage paddr)
    | none => st
  | none => st

/-- WS-ZA ZA6.35: `vspaceUnifyPerformAt` as compiled.  The ledger is empty at
every entry (the seam drains it), so the operand is recorded first, written
over the drained ledger's cells (`Architecture.recordIcacheUnifyCells`), and the
broadcast reads it back from the ledger: neither builds an operand or a list
cell.  The record and the broadcast write different fields, so their order is
the specification's (`vspaceUnifyPerformAt_eq_cells`).  A ledger that is not
empty takes the specification's writes. -/
def vspaceUnifyPerformAtCells (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (st : SystemState) : SystemState :=
  match Architecture.resolveAsidRoot st asid with
  | some (_, root) =>
    match VSpaceRoot.lookup root vaddr with
    | some (paddr, _) =>
      match st.pendingIcacheMaintenance with
      | [] =>
        let st1 := Architecture.recordIcacheUnifyCells st paddr
        match st1.pendingIcacheMaintenance with
        | op :: _ => Architecture.icInvalidateBroadcast st1 Architecture.icBroadcastReach op
        | [] => Architecture.icInvalidateBroadcast st1 Architecture.icBroadcastReach
            (.unifyPage paddr)
      | _ :: _ =>
        Architecture.recordIcacheMaintenance
          (Architecture.icInvalidateBroadcast st Architecture.icBroadcastReach (.unifyPage paddr))
          (.unifyPage paddr)
    | none => st
  | none => st

@[csimp] theorem vspaceUnifyPerformAt_eq_cells :
    @vspaceUnifyPerformAt = @vspaceUnifyPerformAtCells := by
  funext asid vaddr st
  unfold vspaceUnifyPerformAt vspaceUnifyPerformAtCells
  split
  · split
    · next paddr _ _ =>
      cases hP : st.pendingIcacheMaintenance with
      | nil =>
        dsimp only
        rw [Architecture.recordIcacheUnifyCells_eq st paddr hP,
          Architecture.recordIcacheMaintenance_of_nil hP]
        rfl
      | cons _ _ => rfl
    · rfl
  · rfl

/-- **WS-ZA ZA5.4: an admitted unify is its writes.** -/
theorem vspaceUnifyInstructionPage_of_admitted (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (st : SystemState) (hA : vspaceUnifyAdmittedAt st asid vaddr = true) :
    Architecture.vspaceUnifyInstructionPage asid vaddr st =
      .ok ((), vspaceUnifyPerformAt asid vaddr st) := by
  unfold vspaceUnifyAdmittedAt at hA
  unfold Architecture.vspaceUnifyInstructionPage vspaceUnifyPerformAt
  cases hR : Architecture.resolveAsidRoot st asid with
  | none => simp [hR] at hA
  | some p =>
    obtain ⟨_, root⟩ := p
    simp only [hR] at hA ⊢
    cases hL : VSpaceRoot.lookup root vaddr with
    | none => simp [hL] at hA
    | some e => rfl

-- ============================================================================
-- The page-table map and unmap
-- ============================================================================

/-- The parent entry's store reads only the page tables, so two states with
the same page tables agree on it. -/
theorem slotStore?_congr {s t : SystemState}
    (h : ∀ id, s.getPageTable? id = t.getPageTable? id) (r : VSpaceRoot) (level index : Nat) :
    Architecture.slotStore? s r level index = Architecture.slotStore? t r level index := by
  unfold Architecture.slotStore? Architecture.tablePageAt?
  simp only [h]

/-- WS-ZA ZA5.4: the level `.pageTableMap` installs at — the shallowest the
walk to `vaddr` misses — read as a word (`0` when the root is absent or the walk
is complete; the checks refuse both). -/
@[inline] def pageTableMapLevelAt (st : SystemState) (rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) : Nat :=
  match st.getVSpaceRoot? rootId with
  | some root =>
    match root.missingLevel? vaddr with
    | some level => level
    | none => 0
  | none => 0

/-- WS-ZA ZA5.4: the parent entry's store a table install or removal records
(`slotStore?`), read from the root as stored after the write. -/
@[inline] def rootSlotLedger (st : SystemState) (rootId : SeLe4n.ObjId) (level index : Nat) :
    List Architecture.PhysicalWrite :=
  match st.getVSpaceRoot? rootId with
  | some r => (Architecture.slotStore? st r level index).toList
  | none => []

/-- WS-SX SX53.3 part 3.3: the page a table occupies, read as a word (`0`
when no table is there; the checks refuse that). -/
@[inline] def pageTableBaseAt (st : SystemState) (tableId : SeLe4n.ObjId) : SeLe4n.PAddr :=
  match st.getPageTable? tableId with
  | some t => t.base
  | none => SeLe4n.PAddr.ofNat 0

/-- WS-ZA ZA5.4: **an admitted table install's writes**, each in its object's
slot: the install record in the table, the slot in the root, and the parent
entry's store on the ledger (`pageTableMap`); WS-SX SX53.3 part 3.3: and the
parent's entry naming the table, in place (`writeSlotEntryState`). -/
noncomputable def pageTableMapPerformAt (tableId rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr)
    (st : SystemState) : SystemState :=
  let level := pageTableMapLevelAt st rootId vaddr
  let index := PageTableSlot.indexOf level vaddr
  let base := pageTableBaseAt st tableId
  let st1 := st.storePageTableWith tableId (·.installedAt rootId level index)
  let st2 := st1.storeVSpaceRootWith rootId (·.withTableSlot level index tableId)
  Architecture.writeSlotEntryState rootId level index (Architecture.tableDescriptorValue base)
    (Architecture.tableEntryObjectWord tableId)
    (Architecture.recordPhysicalWrites st2 (rootSlotLedger st2 rootId level index))

/-- WS-ZA ZA5.4: a slot record written over a spare one `s`: out of line, with
its level read back through `s` so that `s` stays live and is the cell written
(as `mappingValueOver`).  Equal to the slot (`slotOver_eq`). -/
@[noinline] def slotOver (s : PageTableSlot) (level index : Nat) (table : SeLe4n.ObjId) :
    PageTableSlot :=
  ⟨if s.level = level then s.level else level, index, table⟩

theorem slotOver_eq (s : PageTableSlot) (level index : Nat) (table : SeLe4n.ObjId) :
    slotOver s level index table = ⟨level, index, table⟩ := by
  unfold slotOver
  split <;> simp_all

/-- WS-ZA ZA5.4: a fresh slot cell, built out of line so that its literal is not
merged with the arm that reuses a spare (as `mappingCellFresh`). -/
@[noinline] def slotCellFresh (level index : Nat) (table : SeLe4n.ObjId) : List PageTableSlot :=
  [⟨level, index, table⟩]

/-- WS-ZA ZA5.4: the one-slot list a table install appends to its root, written
over the table's spare cell `c` (its list cell and its slot record) when it has
one; with none it is built (`slotCellFresh`).  Equal to the fresh cell
(`slotCellOver_eq`). -/
@[noinline] def slotCellOver (c : List PageTableSlot) (level index : Nat) (table : SeLe4n.ObjId) :
    List PageTableSlot :=
  match c with
  | s :: _ => slotOver s level index table :: []
  | [] => slotCellFresh level index table

theorem slotCellOver_eq (c : List PageTableSlot) (level index : Nat) (table : SeLe4n.ObjId) :
    slotCellOver c level index table = [⟨level, index, table⟩] := by
  unfold slotCellOver
  split
  · rw [slotOver_eq]
  · rfl

/-- WS-ZA ZA5.4: the table's record once installed, its spare slot cell handed
to the root (`PageTableObject.with_slotCell`). -/
@[inline] def tableInstalledHanding (rootId : SeLe4n.ObjId) (level index : Nat)
    (t : PageTableObject) : PageTableObject :=
  { t.installedAt rootId level index with slotCell := Squash.mk [] }

/-- WS-ZA ZA5.4: the root once it holds `table` at `(level, index)`, the slot
written over the table's cell `cell` (`slotCellOver`). -/
@[inline] def rootWithTableCell (cell : TableSlotCell) (level index : Nat)
    (table : SeLe4n.ObjId) (r : VSpaceRoot) : VSpaceRoot :=
  Quot.lift (fun c => { r with tables := r.tables ++ slotCellOver c level index table })
    (fun a b _ => by dsimp only; rw [slotCellOver_eq, slotCellOver_eq]) cell

/-- WS-ZA ZA5.4: the spare slot cell of the table at `tableId`, read before the
table's store releases it. -/
@[inline] def tableSlotCellOf (st : SystemState) (tableId : SeLe4n.ObjId) : TableSlotCell :=
  match st.getPageTable? tableId with
  | some t => t.slotCell
  | none => Squash.mk []

/-- WS-ZA ZA5.4: `pageTableMapPerformAt` as compiled: the table's spare slot
cell is read, the table's store releases it, and the root's slot is written over
it, so an install builds no slot (`pageTableMapPerformAt_eq_cells`). -/
def pageTableMapPerformCells (tableId rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr)
    (st : SystemState) : SystemState :=
  let level := pageTableMapLevelAt st rootId vaddr
  let index := PageTableSlot.indexOf level vaddr
  let base := pageTableBaseAt st tableId
  let cell := tableSlotCellOf st tableId
  let st1 := st.storePageTableWith tableId (tableInstalledHanding rootId level index)
  let st2 := st1.storeVSpaceRootWith rootId (rootWithTableCell cell level index tableId)
  Architecture.writeSlotEntryState rootId level index (Architecture.tableDescriptorValue base)
    (Architecture.tableEntryObjectWord tableId)
    (Architecture.recordPhysicalWrites st2 (rootSlotLedger st2 rootId level index))

@[csimp] theorem pageTableMapPerformAt_eq_cells :
    @pageTableMapPerformAt = @pageTableMapPerformCells := by
  funext tableId rootId vaddr st
  unfold pageTableMapPerformAt pageTableMapPerformCells
  have hT : ∀ rootId level index,
      tableInstalledHanding rootId level index = (·.installedAt rootId level index) := by
    intro rootId level index; funext t
    simp only [tableInstalledHanding, PageTableObject.with_slotCell]
  have hR : ∀ (cell : TableSlotCell) level index (table : SeLe4n.ObjId),
      rootWithTableCell cell level index table = (·.withTableSlot level index table) := by
    intro cell level index table; funext r
    induction cell using Squash.ind with
    | h c =>
      simp only [rootWithTableCell, Squash.mk, slotCellOver_eq]
      rfl
  simp only [hT, hR]

/-- WS-SX SX53.3 part 1: **whether the page table at `tableId` carries an
install record**, live or stale, read as its flag: `pageTableMap` refuses such
a table (seL4's `capPTIsMapped`). -/
@[inline] def pageTableRecordedAt (st : SystemState) (tableId : SeLe4n.ObjId) : Bool :=
  match st.getPageTable? tableId with
  | some t => t.installed
  | none => false

/-- WS-ZA ZA5.4: **the table install's checks**, read before any write:
`pageTableMap`'s refusals, exactly (`pageTableMapAdmitted_of_refusalAt_none`).
The table and the root are held, so the object table rewrites each where it
stands at any load. -/
def pageTableMapAdmittedAt (st : SystemState) (tableId rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) : Bool :=
  (match st.getPageTable? tableId with
   | some _ => true
   | none => false) &&
  (match st.getVSpaceRoot? rootId with
   | some root => decide (root.asid ≠ SeLe4n.ASID.invalid) && root.tableBase.isSome &&
       Architecture.rootAsidLive st rootId root && (root.missingLevel? vaddr).isSome
   | none => false) &&
  !pageTableRecordedAt st tableId &&
  Architecture.pageTableAddressable vaddr

open SeLe4n.Kernel.RobinHood in
/-- A root slot written in place after a table store: the specification's store
of the root over the recorded parent entry is the in-slot write followed by the
entry read back from the stored root. -/
theorem storeObject_root_slot_eq_inSlot {st1 : SystemState} {rootId : SeLe4n.ObjId}
    {root : VSpaceRoot} (hR1 : st1.objects[rootId]? = some (.vspaceRoot root))
    (f : VSpaceRoot → VSpaceRoot)
    (level index : Nat) (extra : VSpaceRoot → List Architecture.PhysicalWrite) :
    storeObject rootId (.vspaceRoot (f root))
      (Architecture.recordPhysicalWrites st1
        ((Architecture.slotStore? st1 (f root) level index).toList ++ extra (f root))) =
      .ok ((), Architecture.recordPhysicalWrites (st1.storeVSpaceRootWith rootId f)
        (match (st1.storeVSpaceRootWith rootId f).getVSpaceRoot? rootId with
         | some r => (Architecture.slotStore? (st1.storeVSpaceRootWith rootId f) r level index).toList
             ++ extra r
         | none => [])) := by
  have hInAfterTable := RHTable.findsKey_of_get? (show st1.objects.get? rootId = _ from hR1)
  have hObj2 : (st1.storeVSpaceRootWith rootId f).objects[rootId]? = some (.vspaceRoot (f root)) := by
    rw [SystemState.storeVSpaceRootWith_objects hR1 f, RHTable_getElem?_eq_get?,
      RHTable.get?_insert_self_of_findsKey _ hInAfterTable]
  rw [show (st1.storeVSpaceRootWith rootId f).getVSpaceRoot? rootId = some (f root) by
    simp only [SystemState.getVSpaceRoot?, hObj2]]
  dsimp only
  rw [← slotStore?_congr (storeVSpaceRootWith_getPageTable? hR1 f),
    ← storeVSpaceRootWith_recordPhysicalWrites]
  exact SystemState.storeObject_vspaceRoot_eq_storeVSpaceRootWith
    (st := Architecture.recordPhysicalWrites st1 _) hR1 f

/-- WS-SX SX53.3 part 1: **a table install refused for its record**, read on
the objects in place: the root is found and the table carries an install
record, live or stale, so `pageTableMap` answers seL4's `InvalidCapability 0`
(`capPTIsMapped`, `pageTableMap_of_recordedAt`), the first refusal past the two
lookups, and the arm answers it with no error built by the general form. -/
def pageTableMapRecordedAt (st : SystemState) (tableId rootId : SeLe4n.ObjId) : Bool :=
  (match st.getVSpaceRoot? rootId with
   | some _ => true
   | none => false) &&
  pageTableRecordedAt st tableId

/-- An install the record check reads is refused `InvalidCapability 0`. -/
theorem pageTableMap_of_recordedAt {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {st : SystemState}
    (h : pageTableMapRecordedAt st tableId rootId = true) :
    Architecture.pageTableMap tableId rootId vaddr st = .error (.invalidCapability 0) := by
  unfold pageTableMapRecordedAt pageTableRecordedAt at h
  unfold Architecture.pageTableMap
  cases hT : st.getPageTable? tableId with
  | none => simp [hT] at h
  | some table =>
  cases hR : st.getVSpaceRoot? rootId with
  | none => simp [hT, hR] at h
  | some root =>
  simp only [hT, hR, Bool.true_and] at h
  simp [h]

/-- **A table install refused past the user top**, read on the objects in
place: the table and the root are found, the table is installed nowhere, and
the address is not canonical, so `pageTableMap` answers seL4's
`InvalidArgument 0` (`pageTableMap_of_pastUserTopAt`; a root that owns no
table page answers the same) and the arm answers it with no error built by
the general form (WS-SX SX6.3). -/
def pageTableMapPastUserTopAt (st : SystemState) (tableId rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) : Bool :=
  !vaddr.isCanonical &&
  (match st.getPageTable? tableId with
   | some _ => true
   | none => false) &&
  (match st.getVSpaceRoot? rootId with
   | some root => decide (root.asid ≠ SeLe4n.ASID.invalid)
   | none => false) &&
  !pageTableRecordedAt st tableId

/-- An install the past-the-top check reads is refused `InvalidArgument 0`. -/
theorem pageTableMap_of_pastUserTopAt {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {st : SystemState}
    (h : pageTableMapPastUserTopAt st tableId rootId vaddr = true) :
    Architecture.pageTableMap tableId rootId vaddr st = .error (.invalidArgument 0) := by
  unfold pageTableMapPastUserTopAt at h
  unfold Architecture.pageTableMap
  cases hT : st.getPageTable? tableId with
  | none => simp [hT] at h
  | some table =>
  cases hR : st.getVSpaceRoot? rootId with
  | none => simp [hT, hR] at h
  | some root =>
  simp only [pageTableRecordedAt, hT, hR, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨hC, hV⟩, hLive⟩ := h
  dsimp only
  cases hB : root.tableBase <;> simp [hLive, hC, hV]

open SeLe4n.Kernel.RobinHood in
/-- **WS-ZA ZA5.4: an admitted table install is its writes.** -/
theorem pageTableMap_of_admitted (tableId rootId : SeLe4n.ObjId) (vaddr : SeLe4n.VAddr)
    (st : SystemState) (hA : pageTableMapAdmittedAt st tableId rootId vaddr = true) :
    Architecture.pageTableMap tableId rootId vaddr st =
      .ok ((), pageTableMapPerformAt tableId rootId vaddr st) := by
  unfold pageTableMapAdmittedAt at hA
  cases hGT : st.getPageTable? tableId with
  | none => simp [hGT] at hA
  | some table =>
  cases hGR : st.getVSpaceRoot? rootId with
  | none => simp [hGR] at hA
  | some root =>
  have hT : st.objects[tableId]? = some (.pageTable table) :=
    (SystemState.getPageTable?_eq_some_iff st tableId table).1 hGT
  have hR : st.objects[rootId]? = some (.vspaceRoot root) :=
    (SystemState.getVSpaceRoot?_eq_some_iff st rootId root).1 hGR
  simp only [pageTableRecordedAt, hGT, hGR, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
    Option.isSome_iff_exists, decide_eq_true_eq] at hA
  obtain ⟨⟨⟨⟨⟨hV, hTB⟩, hRL⟩, level, hM⟩, hLive⟩, hAddr⟩ := hA
  have hInT := RHTable.findsKey_of_get? (show st.objects.get? tableId = _ from hT)
  have hRes : (Architecture.resolveAsidRoot st root.asid).isNone = false := by
    rw [Architecture.resolveAsidRoot_of_asidLookup st root.asid rootId root hV
      (Architecture.asidLookup_of_rootAsidLive hRL) hR rfl]; rfl
  have hNe : tableId ≠ rootId := by intro h; rw [h, hR] at hT; cases hT
  have hLv : pageTableMapLevelAt st rootId vaddr = level := by
    unfold pageTableMapLevelAt; rw [hGR]; dsimp only; rw [hM]
  let index := PageTableSlot.indexOf level vaddr
  let st1 := st.storePageTableWith tableId (·.installedAt rootId level index)
  have hS1 : storeObject tableId (.pageTable (table.installedAt rootId level index)) st =
      .ok ((), st1) :=
    SystemState.storeObject_pageTable_eq_storePageTableWith hT
      (fun t => t.installedAt rootId level index)
  have hO1 : st1.objects = st.objects.insert tableId (.pageTable (table.installedAt rootId level index)) :=
    SystemState.storePageTableWith_objects hT (fun t => t.installedAt rootId level index)
  have hR1 : st1.objects[rootId]? = some (.vspaceRoot root) := by
    rw [hO1, RHTable_getElem?_eq_get?, RHTable.get?_insert_ne_of_findsKey _ _ hInT hNe]
    exact hR
  have hS2 := storeObject_root_slot_eq_inSlot hR1
    (fun r => r.withTableSlot level index tableId) level index (fun _ => [])
  simp only [List.append_nil] at hS2
  have hTB' : root.tableBase.isNone = false := by
    cases h : root.tableBase <;> simp_all
  unfold Architecture.pageTableMap
  rw [hGT, hGR]
  dsimp only
  simp only [hLive, hV, hTB', Architecture.pageTableAddressable_isCanonical hAddr, hAddr, hRes, hRL,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hM]
  rw [hS1]
  dsimp only
  rw [hS2]
  dsimp only
  rw [Architecture.writeSlotEntry_eq_state]
  have hBase : pageTableBaseAt st tableId = table.base := by
    unfold pageTableBaseAt; rw [hGT]
  unfold pageTableMapPerformAt rootSlotLedger
  rw [hLv, hBase]

/-- WS-ZA ZA5.4: the table's record once it is installed nowhere. -/
@[inline] def tableUninstalled (t : PageTableObject) : PageTableObject :=
  t.uninstalled

/-- WS-ZA ZA5.4, WS-SX SX42.1: **an admitted table removal's writes**, each in
its object's slot: the record cleared in the table and, when the root still
holds the table, the unmap's writes recorded on the ledger (`detachWrites`,
read off the root before it is written) and the root stored without the table,
the tables beneath it and the translations that passed through it
(`VSpaceRoot.withoutSubtree`; `pageTableUnmap`).  Whether the root holds the
table is read before the first write. -/
noncomputable def pageTableUnmapPerformAt (tableId : SeLe4n.ObjId) (st : SystemState) : SystemState :=
  match st.getPageTable? tableId with
  | some table =>
    match table.installedIn with
    | some inst =>
      let live := Architecture.pageTableInstallLive st tableId
      let st1 := st.storePageTableWith tableId tableUninstalled
      if live then
        match st1.getVSpaceRoot? inst.root with
        | some root =>
          -- WS-SX SX53.3 part 3.3: and the parent's entry cleared in place.
          Architecture.writeSlotEntryState inst.root inst.level inst.index 0 0
            (storeObjectState inst.root (.vspaceRoot (root.withoutSubtree inst tableId))
              (Architecture.performDetachWrites st1 root inst tableId))
        | none => st1
      -- WS-SX SX53.3 part 1: a stale record's unmap zeroes the table's page
      -- (seL4's `clearMemory`), then clears the record.
      else (recordTablePageZero tableId st).storePageTableWith tableId tableUninstalled
    | none => st
  | none => st

/-- WS-ZA ZA5.4: **the table removal's checks**, read before any write:
`pageTableUnmap`'s refusal (no table), exactly (`pageTableUnmapRefusalAt`).  The
table and the root it is removed from are held, so the object table rewrites
each where it stands at any load.  WS-SX SX42.1: a table something still
translates through is unmapped, as seL4's `performPageTableInvocationUnmap`
unmaps it, so nothing here asks whether it is in use. -/
def pageTableUnmapAdmittedAt (st : SystemState) (tableId : SeLe4n.ObjId) : Bool :=
  (st.getPageTable? tableId).isSome

open SeLe4n.Kernel.RobinHood in
/-- **WS-ZA ZA5.4: an admitted table removal is its writes.** -/
theorem pageTableUnmap_of_admitted (tableId : SeLe4n.ObjId) (st : SystemState)
    (hA : pageTableUnmapAdmittedAt st tableId = true) :
    Architecture.pageTableUnmap tableId st = .ok ((), pageTableUnmapPerformAt tableId st) := by
  unfold pageTableUnmapAdmittedAt at hA
  cases hGT : st.getPageTable? tableId with
  | none => simp [hGT] at hA
  | some table =>
  have hT : st.objects[tableId]? = some (.pageTable table) :=
    (SystemState.getPageTable?_eq_some_iff st tableId table).1 hGT
  have hS1 : storeObject tableId (.pageTable table.uninstalled) st =
      .ok ((), st.storePageTableWith tableId tableUninstalled) :=
    SystemState.storeObject_pageTable_eq_storePageTableWith hT tableUninstalled
  have hS0 : storeObject tableId (.pageTable table.uninstalled)
      (Architecture.recordPhysicalWrites st [.zeroPage table.base]) =
      .ok ((), (recordTablePageZero tableId st).storePageTableWith tableId tableUninstalled) := by
    rw [recordTablePageZero_eq]
    unfold Architecture.tablePageZero?
    rw [hGT]
    exact SystemState.storeObject_pageTable_eq_storePageTableWith
      (by rw [Architecture.recordPhysicalWrites_objects]; exact hT) tableUninstalled
  have hInT := RHTable.findsKey_of_get? (show st.objects.get? tableId = _ from hT)
  unfold Architecture.pageTableUnmap pageTableUnmapPerformAt
  rw [hGT]
  dsimp only
  cases hI : table.installedIn with
  | none => rfl
  | some inst =>
  dsimp only
  have hLiveEq : Architecture.pageTableInstallLive st tableId =
      (st.getVSpaceRoot? inst.root).any (·.tables.contains (inst.slotFor tableId)) := by
    unfold Architecture.pageTableInstallLive; rw [hGT]; dsimp only; rw [hI]
  rw [hLiveEq]
  cases hGR : st.getVSpaceRoot? inst.root with
  | none => simp only [Option.any_none, Bool.false_eq_true, ↓reduceIte]; exact hS0
  | some root =>
  simp only [Option.any_some]
  by_cases hC : root.tables.contains (inst.slotFor tableId) = true
  · have hR : st.objects[inst.root]? = some (.vspaceRoot root) :=
      (SystemState.getVSpaceRoot?_eq_some_iff st inst.root root).1 hGR
    have hNe : tableId ≠ inst.root := by intro h; rw [h, hR] at hT; cases hT
    let st1 := st.storePageTableWith tableId tableUninstalled
    have hO1 : st1.objects = st.objects.insert tableId (.pageTable (tableUninstalled table)) :=
      SystemState.storePageTableWith_objects hT tableUninstalled
    have hR1 : st1.getVSpaceRoot? inst.root = some root := by
      rw [SystemState.getVSpaceRoot?_eq_some_iff, hO1, RHTable_getElem?_eq_get?,
        RHTable.get?_insert_ne_of_findsKey _ _ hInT hNe]
      exact hR
    simp only [hC, ↓reduceIte]
    rw [hS1]
    dsimp only
    rw [hR1]
    dsimp only
    rw [storeObject_eq_storeObjectState]
    exact Architecture.writeSlotEntry_eq_state _ _ _ _ _ _
  · simp only [hC, Bool.false_eq_true, ↓reduceIte]
    exact hS0

/-- WS-SX SX42.1: **every translation beneath the table at `(level, index)`
erased from a root as compiled**, one per turn of the fuel, as
`Architecture.eraseBeneath` erases them, each erased cell handed back to the
root's spare translation cells (`rootWithoutTranslationCell`), which the next
map writes over.  Equal to the erase (`rootEraseTranslationsBeneath_eq`). -/
def rootEraseTranslationsBeneath (level index : Nat) : Nat → VSpaceRoot → VSpaceRoot
  | 0, r => r
  | n + 1, r =>
    if h : Architecture.slotBeneathFrom r.mappings.slots level index 0 < r.mappings.slots.size then
      match r.mappings.slots[Architecture.slotBeneathFrom r.mappings.slots level index 0] with
      | some e => rootEraseTranslationsBeneath level index n (rootWithoutTranslationCell e.key r)
      | none => r
    else r

theorem rootEraseTranslationsBeneath_eq (level index : Nat) :
    ∀ (n : Nat) (r : VSpaceRoot), rootEraseTranslationsBeneath level index n r =
      { r with mappings := Architecture.eraseBeneath level index n r.mappings }
  | 0, r => rfl
  | n + 1, r => by
    unfold rootEraseTranslationsBeneath Architecture.eraseBeneath
    split
    · split
      · next e he =>
        rw [rootEraseTranslationsBeneath_eq level index n, rootWithoutTranslationCell_eq, he]
      · next he => rw [he]
    · rfl

/-- WS-SX SX42.1: **every epoch beneath the table at `(level, index)` erased
from a root as compiled**, each erased cell handed back to the root's spare
epoch cells (`rootWithoutEpochCells`).  Equal to the erase
(`rootEraseEpochsBeneath_eq`). -/
def rootEraseEpochsBeneath (level index : Nat) : Nat → VSpaceRoot → VSpaceRoot
  | 0, r => r
  | n + 1, r =>
    if h : Architecture.slotBeneathFrom r.mappingEpochs.slots level index 0 <
        r.mappingEpochs.slots.size then
      match r.mappingEpochs.slots[Architecture.slotBeneathFrom r.mappingEpochs.slots level index 0] with
      | some e => rootEraseEpochsBeneath level index n (rootWithoutEpochCells e.key r)
      | none => r
    else r

theorem rootEraseEpochsBeneath_eq (level index : Nat) :
    ∀ (n : Nat) (r : VSpaceRoot), rootEraseEpochsBeneath level index n r =
      { r with mappingEpochs := Architecture.eraseBeneath level index n r.mappingEpochs }
  | 0, r => rfl
  | n + 1, r => by
    unfold rootEraseEpochsBeneath Architecture.eraseBeneath
    split
    · split
      · next e he =>
        rw [rootEraseEpochsBeneath_eq level index n, rootWithoutEpochCells_eq, he]
      · next he => rw [he]
    · rfl

/-- WS-SX SX42.1: **the root an unmap leaves, written in place**: its slot list
split, the removed slots' cells kept in transit (`rootWithoutTablesBeneathCell`),
and the translations and epochs beneath the table erased in their tables, each
erased cell handed back to the root's spares (`rootEraseTranslationsBeneath`,
`rootEraseEpochsBeneath`), so a later map of any of them builds nothing.  Out of
line, so the root arrives exclusive.  Equal to the specification
(`rootWithoutSubtreeCell_eq`). -/
@[noinline] def rootWithoutSubtreeCell (level index : Nat) (table : SeLe4n.ObjId)
    (r : VSpaceRoot) : VSpaceRoot :=
  let r1 := rootWithoutTablesBeneathCell level index table r
  let nm := r1.mappings.size
  let ne := r1.mappingEpochs.size
  rootEraseEpochsBeneath level index ne (rootEraseTranslationsBeneath level index nm r1)

theorem rootWithoutSubtreeCell_eq (rootId : SeLe4n.ObjId) (level index : Nat)
    (table : SeLe4n.ObjId) :
    rootWithoutSubtreeCell level index table =
      (·.withoutSubtree ⟨rootId, level, index⟩ table) := by
  funext r
  unfold rootWithoutSubtreeCell
  rw [rootEraseEpochsBeneath_eq, rootEraseTranslationsBeneath_eq,
    show rootWithoutTablesBeneathCell level index table = _ from
    rootWithoutTablesBeneathCell_eq ⟨rootId, level, index⟩ table]
  rfl

/-- WS-SX SX42.1: **the unmap of `table`, installed at `(level, index)` of the
root at `rootId`, written in place**: the parent entry's store, the table's
own page's zeroing and the ASID invalidate recorded one by one, read off the root
before it is written, the ASID's entries retired on every core's modelled view
(`Architecture.tlbInvalidateAsidBroadcast`), then the root rewritten in its slot
(`rootWithoutSubtreeCell`) and each removed table's slot cell handed back to it
(`handRootSpareCells`, at most as many as the root held).  Out of line, so the state arrives exclusive.
Equal to the specification's store of the unmapped root over its writes
(`unmapTableAt_eq`). -/
@[noinline] def unmapTableAt (rootId : SeLe4n.ObjId) (level index : Nat) (table : SeLe4n.ObjId)
    (st : SystemState) : SystemState :=
  match st.getVSpaceRoot? rootId with
  | some root =>
    let fuel := root.tables.length
    -- the binding is read before the first write, so no write holds `st`
    let live := Architecture.rootAsidLive st rootId root
    let st1 := recordDetachSlotStore st root level index table
    let st2 := recordTablePageZero table st1
    let st4 := if live then
        Architecture.tlbInvalidateAsidBroadcast
          (st2.recordPhysicalWrite (.invalidateAsid root.asid)) root.asid
      else st2
    handRootSpareCells (st4.storeVSpaceRootWith rootId (rootWithoutSubtreeCell level index table))
      rootId fuel
  | none => st

theorem unmapTableAt_eq (inst : PageTableInstall) (table : SeLe4n.ObjId) (st : SystemState)
    (root : VSpaceRoot) (hR : st.getVSpaceRoot? inst.root = some root) :
    unmapTableAt inst.root inst.level inst.index table st =
      storeObjectState inst.root (.vspaceRoot (root.withoutSubtree inst table))
        (Architecture.performDetachWrites st root inst table) := by
  have hO : st.objects[inst.root]? = some (.vspaceRoot root) :=
    (SystemState.getVSpaceRoot?_eq_some_iff st inst.root root).1 hR
  have hO2 : (Architecture.performDetachWrites st root inst table).objects[inst.root]? =
      some (.vspaceRoot root) := by
    rw [Architecture.performDetachWrites_objects]
    exact hO
  unfold storeObjectState
  rw [SystemState.storeObject_vspaceRoot_eq_storeVSpaceRootWith hO2
    (fun r => r.withoutSubtree inst table)]
  dsimp only
  unfold unmapTableAt handRootSpareCells
  rw [hR]
  dsimp only
  rw [recordDetachSlotStore_eq, recordTablePageZero_eq, rootWithoutSubtreeCell_eq inst.root]
  unfold Architecture.performDetachWrites Architecture.detachWrites
  rw [Architecture.recordPhysicalWrites_append, Architecture.recordPhysicalWrites_append]
  split
  · rfl
  · rw [Architecture.recordPhysicalWrites_nil]; rfl

/-- WS-ZA ZA5.4, WS-SX SX42.1: `pageTableUnmapPerformAt` as compiled: the
install read as words under its flag, the unmap written in place
(`unmapTableAt`), each removed table's slot cell handed back to it
(`handRootSpareCells`), so a removal builds nothing, however many translations
or tables it takes out, and a later install of any of them builds nothing
either (`pageTableUnmapPerformAt_eq_cells`). -/
def pageTableUnmapPerformCells (tableId : SeLe4n.ObjId) (st : SystemState) : SystemState :=
  match st.getPageTable? tableId with
  | some table =>
    if table.installed then
      let rootId := table.installRoot
      let level := table.installLevel
      let index := table.installIndex
      let live := Architecture.pageTableInstallLive st tableId
      if live then
        Architecture.writeSlotEntryState rootId level index 0 0
          (unmapTableAt rootId level index tableId (st.storePageTableWith tableId tableUninstalled))
      else (recordTablePageZero tableId st).storePageTableWith tableId tableUninstalled
    else st
  | none => st

@[csimp] theorem pageTableUnmapPerformAt_eq_cells :
    @pageTableUnmapPerformAt = @pageTableUnmapPerformCells := by
  funext tableId st
  unfold pageTableUnmapPerformAt pageTableUnmapPerformCells
  split
  · next table _ =>
    unfold PageTableObject.installedIn
    cases table.installed
    · rfl
    · simp only [↓reduceIte]
      split
      · cases hR : (st.storePageTableWith tableId tableUninstalled).getVSpaceRoot?
            table.installRoot with
        | none =>
          simp only [unmapTableAt, hR]
          exact (Architecture.writeSlotEntryState_of_root_none hR).symm
        | some root =>
          exact congrArg (Architecture.writeSlotEntryState _ _ _ 0 0)
            (unmapTableAt_eq ⟨table.installRoot, table.installLevel, table.installIndex⟩
              tableId _ root hR).symm
      · rfl
  · rfl

/-- **WS-SX SX42.1 (D71): the frame records an unmap leaves stale are dead.**
seL4's `performPageTableInvocationUnmap` leaves every frame capability whose
mapping passed through the table with its record (`capFMappedASID`), and so
does the unmap here.  Such a record names the address space's ASID and an
address beneath the table; after the unmap the address space maps nothing
there, and when its ASID binds it the ASID resolves to it alone (the unmap
writes no pool slot), so the record reads as not live
(`capabilityMappingLive`): no teardown removes anything for it and no map
refuses over it.  It stays dead, since a frame never hands out an epoch twice
(`FrameObject.mapEpoch`): a later mapping of the frame at the same address
carries a new epoch, which the stale record does not name.  A root its ASID
no longer binds (a pool delete unbound it, as seL4's `deleteASIDPool` does)
is out of scope: its records resolve through the ASID's next owner, as seL4's
`capFMappedASID` does, and seL4's own unmap there checks the frame's address
(`checkMappingPPtr`) where seLe4n checks its epoch. -/
theorem pageTableUnmap_ok_recordsDead {tableId : SeLe4n.ObjId} {st st' : SystemState}
    (hW : teardownWellFormed st) {table : PageTableObject} {inst : PageTableInstall}
    {root : VSpaceRoot} (hT : st.getPageTable? tableId = some table)
    (hI : table.installedIn = some inst) (hR : st.getVSpaceRoot? inst.root = some root)
    (hLive : root.tables.contains (inst.slotFor tableId) = true)
    (h : Architecture.pageTableUnmap tableId st = .ok ((), st'))
    (hBound : st.asidLookup root.asid = some inst.root)
    (cap : Capability) (m : FrameMapping) (hm : cap.mapping = some m) (hA : m.asid = root.asid)
    (hB : Architecture.addressBeneath inst.level inst.index m.vaddr = true) :
    capabilityMappingLive st' cap = false := by
  obtain ⟨⟨r', hRoot', hr'⟩, -, -⟩ := Architecture.pageTableUnmap_ok_live hW.1 hT hI hR hLive h
  have hMap : r'.mappings = (root.withoutSubtree inst tableId).mappings := by rw [← hr']
  have hRo := (SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR
  have hKK := hW.2.2.2.2.2.2.2.2 inst.root root hRo
  unfold capabilityMappingLive capabilityMappedPage
  rw [hm]
  cases hTg : cap.target with
  | object fid =>
    dsimp only
    cases st'.getFrame? fid with
    | none => rfl
    | some f =>
      dsimp only [Option.map_some]
      unfold mappedPageLive
      dsimp only
      cases hRes : Architecture.resolveAsidRoot st' m.asid with
      | none => rfl
      | some pr =>
        obtain ⟨rid, r⟩ := pr
        obtain ⟨hL', hObj, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st' m.asid rid r hRes
        dsimp only
        have hrid : rid = inst.root := by
          rw [Architecture.pageTableUnmap_ok_asidLookup hW.1 hT hI hR hLive h,
            hA, hBound] at hL'
          exact (Option.some.inj hL').symm
        subst hrid
        rw [hRoot'] at hObj; cases hObj
        simp [VSpaceRoot.lookup, hMap, Architecture.withoutSubtree_mappings_beneath hKK.1 hB]
  | _ => rfl

end SeLe4n.Kernel
