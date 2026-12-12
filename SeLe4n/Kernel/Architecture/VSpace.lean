-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.State
import SeLe4n.Kernel.Architecture.HardwareTables
import SeLe4n.Kernel.Architecture.TableEntryWrite

/-!
WS-C3 proof-surface note:

TPI-001 — CLOSED (X1-K). VSpace determinism is established by four round-trip
functional-correctness theorems in `VSpaceInvariant.lean`:
  - `vspaceLookup_after_map`: map then lookup returns the mapped address
  - `vspaceLookup_map_other`: map at vaddr does not affect other lookups
  - `vspaceLookup_after_unmap`: unmap then lookup returns translationFault
  - `vspaceLookup_unmap_other`: unmap at vaddr does not affect other lookups

Object-level tautologies (`f x = f x` via `rfl`) are NOT accepted as semantic
evidence. The four round-trip theorems above provide genuine semantic contracts
that establish determinism through functional correctness.

Historical: Originally tracked via TPI-001 (the TPI registry has been
absorbed into closed workstreams).
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- WS-G3/F-P06/U2-H: Locate the root object id carrying `asid` via O(1) hash lookup.
    Falls back to object-store validation to ensure the entry is still a valid VSpaceRoot.
    U2-H: Rejects ASIDs ≥ `maxASID` (65536 on ARM64) as a defense-in-depth
    check — invalid ASIDs cannot appear in the ASID table, but the guard makes
    this explicit.

    WS-SX SX53.2 part 3: `ASID.invalid` resolves to no root, as seL4's
    `findVSpaceForASID` finds none for `asidInvalid` (pool 0's entry 0 is never
    assigned).  A root of ASID `0` is unassigned, or the kernel's own address
    space (`globalVSpaceRoot`), which no ASID names. -/
@[inline]
def resolveAsidRoot (st : SystemState) (asid : SeLe4n.ASID) : Option (SeLe4n.ObjId × VSpaceRoot) :=
  if asid = SeLe4n.ASID.invalid then none else
  match st.asidLookup asid with
  | some oid =>
    match st.getVSpaceRoot? oid with
    | some root => if root.asid = asid then some (oid, root) else none
    | none => none
  | none => none

/-- WS-SX SX53.3 part 3.5.2: **a write below the top level resolves every ASID
as before**: it stores a page table alone, so every binding and every root is
kept (the frame map's and unmap's leaf entry write). -/
theorem resolveAsidRoot_writeSlotEntry_deep {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hL : 1 < level) (hInv : st.objects.invExt)
    (h : writeSlotEntry rootId level index d e st = .ok ((), st')) (asid : SeLe4n.ASID) :
    resolveAsidRoot st' asid = resolveAsidRoot st asid := by
  unfold resolveAsidRoot
  rw [writeSlotEntry_deep_asidLookup hL hInv h]
  simp only [writeSlotEntry_deep_getVSpaceRoot? hL hInv h]

/-- WS-SX SX53.2 part 3: **an ASID that resolves is assigned.** -/
theorem resolveAsidRoot_some_ne_invalid {st : SystemState} {asid : SeLe4n.ASID}
    {p : SeLe4n.ObjId × VSpaceRoot} (h : resolveAsidRoot st asid = some p) :
    asid ≠ SeLe4n.ASID.invalid := by
  intro hEq; subst hEq; simp [resolveAsidRoot] at h

@[simp] theorem resolveAsidRoot_invalid (st : SystemState) :
    resolveAsidRoot st SeLe4n.ASID.invalid = none := by
  simp [resolveAsidRoot]

/-- **WS-BP BP7.1 (`v0.36.12`): the address space `asid` names can take a mapping
at `vaddr`** — its root's walk is complete there (`VSpaceRoot.translationReady`).
An ASID that resolves to no root answers `true`: that case is the mapping's own
refusal to make (`.asidNotBound`), not this one's. -/
def asidTranslationReady (st : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) : Bool :=
  match resolveAsidRoot st asid with
  | some (_, root) => root.translationReady vaddr
  | none => true

/-- WS-SX SX53.3 part 3.6: **seL4's refusal of a frame map whose walk stops
short**: `decodeARMFrameInvocation` (`ARMPageMap`) refuses a map where
`lookupPTSlot`'s `ptBitsLeft` is not the frame's page bits with
`seL4_FailedLookup`, `failedLookupWasSource = false` and the lookup fault
`lookup_fault_missing_capability_new(ptBitsLeft)`, the bits here
`VSpaceRoot.walkBitsLeft`.  The specification; the arms answer it through
`mapWalkRefused`, whose every branch is a constant result. -/
noncomputable def mapWalkRefusal (root : VSpaceRoot) (vaddr : SeLe4n.VAddr) : KernelError :=
  .failedLookup false (.missingCapability (root.walkBitsLeft vaddr))

/-- **The refusal is seL4's**: a failed lookup that was not the source's, its
lookup fault a missing capability with the bits the walk left. -/
theorem mapWalkRefusal_eq (root : VSpaceRoot) (vaddr : SeLe4n.VAddr) :
    mapWalkRefusal root vaddr =
      .failedLookup false (.missingCapability (root.walkBitsLeft vaddr)) := rfl

/-- **The refusal's reply words, in seL4's message-register order**
(`setMRs_syscall_error`, then `setMRs_lookup_failure`): three words, `MR0` the
`wasSource` flag 0, `MR1` the lookup-fault type `seL4_MissingCapability` (2) and
`MR2` the bits left; nothing past them. -/
theorem mapWalkRefusal_payload (root : VSpaceRoot) (vaddr : SeLe4n.VAddr) :
    (mapWalkRefusal root vaddr).payloadLength = 3 ∧
    (mapWalkRefusal root vaddr).payloadWord 0 = 0 ∧
    (mapWalkRefusal root vaddr).payloadWord 1 = 2 ∧
    (mapWalkRefusal root vaddr).payloadWord 2 = (root.walkBitsLeft vaddr).toUInt64 ∧
    (mapWalkRefusal root vaddr).payloadWord 3 = 0 := by
  rw [mapWalkRefusal_eq]
  simp [KernelError.payloadLength, KernelError.payloadWord, LookupFault.wordCount,
    LookupFault.word, LookupFault.typeWord]

/-- **The refusal as the arms answer it**: the error result itself, one
constant per branch of the walk (`mapWalkRefused_eq`), so a refused map builds
neither the error nor the result that carries it. -/
def mapWalkRefused {α : Type} (root : VSpaceRoot) (vaddr : SeLe4n.VAddr) :
    Except KernelError α :=
  if root.tableBase.isNone then .error (.failedLookup false (.missingCapability 39))
  else if !VSpaceRoot.slotPresentIn 1 (PageTableSlot.indexOf 1 vaddr) root.tables then
    .error (.failedLookup false (.missingCapability 39))
  else if !VSpaceRoot.slotPresentIn 2 (PageTableSlot.indexOf 2 vaddr) root.tables then
    .error (.failedLookup false (.missingCapability 30))
  else if !VSpaceRoot.slotPresentIn 3 (PageTableSlot.indexOf 3 vaddr) root.tables then
    .error (.failedLookup false (.missingCapability 21))
  else .error (.failedLookup false (.missingCapability 12))

@[simp] theorem mapWalkRefused_eq {α : Type} (root : VSpaceRoot) (vaddr : SeLe4n.VAddr) :
    (mapWalkRefused root vaddr : Except KernelError α) = .error (mapWalkRefusal root vaddr) := by
  unfold mapWalkRefused mapWalkRefusal VSpaceRoot.walkBitsLeft
  split <;> (try split) <;> (try split) <;> (try split) <;> rfl

/-- **The map's refusal where the walk to `vaddr` in the address space `asid`
names stops short** (`mapWalkRefusal` of the root it resolves to).  An ASID that
resolves to no root is the map's `.asidNotBound`, which the arm answers first;
the walk check answers `true` there (`asidTranslationReady`), so this
function's answer for it is never read. -/
noncomputable def asidWalkRefusal (st : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) :
    KernelError :=
  match resolveAsidRoot st asid with
  | some (_, root) => mapWalkRefusal root vaddr
  | none => .asidNotBound

/-- `asidWalkRefusal` as the live arm answers it: the error result itself,
each branch a constant (`asidWalkRefused_eq`). -/
def asidWalkRefused {α : Type} (st : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) :
    Except KernelError α :=
  match resolveAsidRoot st asid with
  | some (_, root) => mapWalkRefused root vaddr
  | none => .error .asidNotBound

@[simp] theorem asidWalkRefused_eq {α : Type} (st : SystemState) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) :
    (asidWalkRefused st asid vaddr : Except KernelError α) =
      .error (asidWalkRefusal st asid vaddr) := by
  unfold asidWalkRefused asidWalkRefusal
  cases resolveAsidRoot st asid with
  | none => rfl
  | some p => exact mapWalkRefused_eq _ _

/-- **The refusal reads the address space alone**: two states whose ASID
resolves to roots with the same table page and table slots answer the same
refusal, so its words tell the caller nothing but the shape of the walk in the
address space its own capability names. -/
theorem asidWalkRefusal_congr {st₁ st₂ : SystemState} {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} {id₁ id₂ : SeLe4n.ObjId} {r₁ r₂ : VSpaceRoot}
    (h₁ : resolveAsidRoot st₁ asid = some (id₁, r₁))
    (h₂ : resolveAsidRoot st₂ asid = some (id₂, r₂))
    (hBase : r₁.tableBase = r₂.tableBase) (hTables : r₁.tables = r₂.tables) :
    asidWalkRefusal st₁ asid vaddr = asidWalkRefusal st₂ asid vaddr := by
  unfold asidWalkRefusal mapWalkRefusal VSpaceRoot.walkBitsLeft
  rw [h₁, h₂]
  simp only [hBase, hTables]

/-- **The leaf table of the walk to `vaddr`**: the page table the root `asid`
resolves to holds at its level-3 slot for the address, the table whose entry
for the page seL4's `storePTE` writes on a map and invalidates on an unmap;
`none` where the ASID resolves to no root or the root holds no such table.
What a frame map's or unmap's footprint locks beside the root
(`Concurrency.lockSet_vspaceMap`, `Concurrency.lockSet_vspaceUnmap`).  It
names the footprint the specification proves the map and unmap stay inside; no
compiled path computes it, since the live seam derives no map or unmap lock set
at decode time. -/
noncomputable def leafTableAt? (st : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) :
    Option SeLe4n.ObjId :=
  match resolveAsidRoot st asid with
  | some (_, root) => (root.slotAt? 3 (PageTableSlot.indexOf 3 vaddr)).map (·.table)
  | none => none

/-- **A root ready for a mapping at `vaddr` has its leaf table**: the walk is
complete, so its level-3 slot for the address is present. -/
theorem leafTableAt?_of_translationReady {st : SystemState} {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} {rootId : SeLe4n.ObjId} {root : VSpaceRoot}
    (hR : resolveAsidRoot st asid = some (rootId, root))
    (hReady : asidTranslationReady st asid vaddr = true) :
    ∃ s, root.slotAt? 3 (PageTableSlot.indexOf 3 vaddr) = some s ∧
      leafTableAt? st asid vaddr = some s.table := by
  unfold asidTranslationReady at hReady
  rw [hR] at hReady
  unfold VSpaceRoot.translationReady VSpaceRoot.walkComplete VSpaceRoot.translationLevels at hReady
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hReady
  obtain ⟨-, -, -, h3⟩ := hReady
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h3
  refine ⟨s, hs, ?_⟩
  unfold leafTableAt?
  rw [hR]
  simp [hs]

/-- WS-H11/A-05: Default physical address space bound (ARM64 52-bit LPA maximum).
    Used as the upper bound for model-level reasoning. Platform-specific bounds
    (e.g., 40-bit for the RPi5's Cortex-A76) are enforced via `physicalAddressBoundForConfig`.

    **Proof-layer default only** — production code must use
    `physicalAddressBoundForConfig` (explicit config) or
    `vspaceMapPageCheckedWithFlushFromState` (reads `st.machine.physicalAddressWidth`
    from runtime state). The syscall dispatch path (API.lean) wires through the
    state-aware variant, so all user-facing operations enforce the platform-specific
    bound. Direct use of `physicalAddressBound` is appropriate only in model-level
    theorems where the concrete platform is irrelevant.

    AI6-C (M-13): `physicalAddressBound` (2^52) is the proof-layer default
    only. Internal helpers that use this constant do not need platform-specific
    bounds because they are never called directly from user-facing dispatch.
    Production dispatch always routes through `st.machine.physicalAddressWidth`,
    which resolves to the platform's actual PA width (40 on the BCM2712, whose
    Cortex-A76 PEs report `ID_AA64MMFR0_EL1.PARange = 0b0010`; the binding said
    44 until the v0.36.2 audit). -/
def physicalAddressBound : Nat := 2^52

/-- U2-D/U-H07: Platform-specific physical address bound derived from `MachineConfig`.
    The BCM2712 (RPi5) has a 40-bit PA — its Cortex-A76 PEs report
    `ID_AA64MMFR0_EL1.PARange = 0b0010` — meaning addresses in [2^40, 2^52) pass the
    default model bound but are invalid on hardware (the binding declared 44 until the
    v0.36.2 audit, admitting [2^40, 2^44) the PE answers with an Address size fault).
    This function provides the platform bound. -/
def physicalAddressBoundForConfig (config : MachineConfig) : Nat :=
  2^config.physicalAddressWidth

/-- U2-D: Well-formedness: platform PA width must not exceed ARM64 LPA maximum (52 bits). -/
theorem physicalAddressBoundForConfig_le_default (config : MachineConfig)
    (h : config.physicalAddressWidth ≤ 52) :
    physicalAddressBoundForConfig config ≤ physicalAddressBound := by
  unfold physicalAddressBoundForConfig physicalAddressBound
  exact Nat.pow_le_pow_right (by omega) h

/-- **WS-BP BP7.2**: a page mapping names a page-aligned physical and virtual
address.  `VSpaceRoot.mapPage` refuses anything else; `vspaceMapPage` asks this
first so the caller is answered `.alignmentError` rather than the
`.targetSlotOccupied` (seL4's `seL4_DeleteFirst`) an occupied entry is answered. -/
def pageMappingAligned (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) : Bool :=
  paddr.toNat % pageBytes == 0 && vaddr.toNat % pageBytes == 0

/-- A mapping `VSpaceRoot.mapPage` accepted names page-aligned addresses — the
fact that discharges `vspaceMapPage`'s alignment guard after a successful
`mapPage`. -/
theorem pageMappingAligned_of_mapPage {root root' : VSpaceRoot} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions}
    (hMap : root.mapPage vaddr paddr perms = some root') :
    pageMappingAligned vaddr paddr = true := by
  simp [pageMappingAligned, pageBytes, VSpaceRoot.mapPage_pageAligned hMap,
    VSpaceRoot.mapPage_vaddrAligned hMap]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- WS-H11/S6-B/V4-E: Core VSpace map transition — page table only, no TLB flush.

**Internal proof decomposition helper.** This function operates on the page table
without touching the TLB. It is used by invariant proofs that need to reason
about page table updates independently from TLB effects.

**All external callers must use `vspaceMapPageWithFlush` or
`vspaceMapPageCheckedWithFlush`** to maintain `tlbConsistent` on hardware.
Direct use of this function in production dispatch paths will cause stale TLB
entries on ARM64 (use-after-unmap vulnerability).

V4-E/M-HW-4: Proof-accessible but not for direct dispatch — use
`vspaceMapPageWithFlush` or `vspaceMapPageCheckedWithFlush` instead. -/
def vspaceMapPage (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions := PagePermissions.readOnly) : Kernel Unit :=
  fun st =>
    match resolveAsidRoot st asid with
    | none => .error .asidNotBound
    | some (rootId, root) =>
        if !perms.wxCompliant then .error .policyDenied
        -- PR #845 review (P2): reject an unaligned physical address *here* so
        -- the caller sees `.alignmentError` rather than the `.targetSlotOccupied`
        -- that `VSpaceRoot.mapPage`'s structural guard would otherwise surface.
        -- The guard below it is the defense-in-depth layer, exactly as with
        -- `wxCompliant`; this arm exists to keep the error code honest.  WS-BP
        -- BP7.2: the virtual address likewise — `mapPage` refuses both.
        else if !pageMappingAligned vaddr paddr then .error .alignmentError
        else
          match root.mapPage vaddr paddr perms with
          -- An entry already in use: seL4's `seL4_DeleteFirst` ("Virtual
          -- address already mapped", RISC-V `decodeRISCVFrameInvocation`).  The
          -- model keeps every recorded mapping one the root holds, so a map
          -- onto a live entry is refused rather than overwritten.
          | none => .error .targetSlotOccupied
          | some root' =>
              -- WS-BP BP7.2: the descriptor store that makes memory agree,
              -- recorded for the syscall seam (`mappingStore?`).  WS-SX SX53.3
              -- part 3.5.2: and the page's leaf entry written in place, its
              -- descriptor and a zero second word, as seL4's `storePTE`.
              storeThenWriteEntry rootId (.vspaceRoot root')
                rootId 4 (leafEntryIndex vaddr) (userPageDescriptorValue paddr perms) 0
                (recordPhysicalWrites st (mappingStore? st root' vaddr).toList)

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- WS-H11/A-05/S6-B/V4-E: Address-bounds-checked VSpace map — no TLB flush.

**Internal proof decomposition helper.** Use `vspaceMapPageCheckedWithFlush`
for production paths. See `vspaceMapPage` for rationale.

V4-E/M-HW-4: Proof-accessible but not for direct dispatch — use
`vspaceMapPageCheckedWithFlush` instead. -/
def vspaceMapPageChecked (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions := PagePermissions.readOnly) : Kernel Unit :=
  fun st =>
    if !vaddr.isCanonical then .error .addressOutOfBounds
    else if !(paddr.toNat < physicalAddressBound) then .error .addressOutOfBounds
    -- PR #845 review (P2): a page mapping's physical address must be
    -- **page-aligned**.  ARMv8 block/page descriptors carry only the aligned
    -- base — `PageTable.descriptorToUInt64` masks the low bits — and both HAL
    -- cache-maintenance loops (`ic_invalidate_page_inner_shareable`,
    -- `unify_instruction_page_inner_shareable`) round their operand down to the
    -- containing page.  Accepting an unaligned PA and then silently rounding it
    -- makes the model's recorded operand name a different address than the one
    -- hardware acts on, so the SM7.D reach theorems would be proving something
    -- about `paddr` while the machine maintained `paddr &&& ~0xFFF`.  Rejecting
    -- structurally is the honest fix: an unaligned page mapping is meaningless
    -- on ARMv8, so there is nothing to preserve by accepting it.
    else if paddr.toNat % pageBytes != 0 then .error .alignmentError
    else vspaceMapPage asid vaddr paddr perms st

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- S6-B/V4-E: Core VSpace unmap transition — page table only, no TLB flush.

**Internal proof decomposition helper.** Use `vspaceUnmapPageWithFlush` for
production paths. Direct use without TLB flush creates stale entries on ARM64.

V4-E/M-HW-4: Proof-accessible but not for direct dispatch — use
`vspaceUnmapPageWithFlush` instead. -/
def vspaceUnmapPage (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) : Kernel Unit :=
  fun st =>
    match resolveAsidRoot st asid with
    | none => .error .asidNotBound
    | some (rootId, root) =>
        match root.unmapPage vaddr with
        | none => .error .translationFault
        | some root' =>
            -- WS-BP BP7.2: the invalid descriptor that makes memory agree.
            -- WS-SX SX53.3 part 3.5.2: and the page's leaf entry written
            -- invalid in place, both words zero, as seL4's `InvalidPTE`.
            storeThenWriteEntry rootId (.vspaceRoot root') rootId 4 (leafEntryIndex vaddr) 0 0
              (recordPhysicalWrites st (mappingStore? st root' vaddr).toList)

/-- WS-H11: Deterministic VSpace translation helper returning physical address and permissions. -/
def vspaceLookupFull (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) :
    Kernel (SeLe4n.PAddr × PagePermissions) :=
  fun st =>
    match resolveAsidRoot st asid with
    | none => .error .asidNotBound
    | some (_, root) =>
        match root.lookup vaddr with
        | none => .error .translationFault
        | some entry => .ok (entry, st)

/-- Deterministic VSpace translation helper with explicit failure on unresolved mappings.
Returns only the physical address for backward compatibility. -/
def vspaceLookup (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) : Kernel SeLe4n.PAddr :=
  fun st =>
    match resolveAsidRoot st asid with
    | none => .error .asidNotBound
    | some (_, root) =>
        match root.lookupAddr vaddr with
        | none => .error .translationFault
        | some paddr => .ok (paddr, st)

-- ============================================================================
-- R7-A.3/M-17: TLB-flushing VSpace operations
-- ============================================================================

/-- R7-A.3/M-17/S6-A: **Production entry point** — VSpace map with targeted TLB flush.

    AJ4-B (M-06): Composes page table insertion with a per-(ASID, VAddr) targeted
    TLB flush. Only TLB entries matching `(asid, vaddr)` are invalidated; all other
    cached translations are preserved. This replaces the former full-TLB flush
    (`adapterFlushTlb`) with `adapterFlushTlbByVAddr`, reducing TLB pressure on
    multi-address-space workloads.

    Correctness: `vspaceMapPage` only modifies the VSpaceRoot bound to `asid`, and
    only inserts a mapping at `vaddr`. The targeted flush removes any stale TLB
    entries at `(asid, vaddr)`. Remaining TLB entries are unaffected because:
    - Entries for other ASIDs resolve to unmodified VSpaceRoots
    - Entries for the same ASID but different VAddr resolve to the same VSpaceRoot
      whose other mappings are preserved by HashMap insert frame (`getElem?_insert_ne`)

    All production dispatch paths (syscall API, platform adapters) must use this
    function or `vspaceMapPageCheckedWithFlush`. -/
def vspaceMapPageWithFlush (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions := PagePermissions.readOnly) : Kernel Unit :=
  fun st =>
    match vspaceMapPage asid vaddr paddr perms st with
    | .error e => .error e
    | .ok ((), st') =>
        .ok ((), { st' with tlb := adapterFlushTlbByVAddr st'.tlb asid vaddr })

/-- R7-A.3/M-17/S6-A: **Production entry point** — VSpace unmap with targeted TLB flush.

    AJ4-B (M-06): Composes page table removal with a per-(ASID, VAddr) targeted
    TLB invalidation. After unmapping a virtual address, only TLB entries matching
    `(asid, vaddr)` are cleared, preventing use-after-unmap attacks while preserving
    other cached translations. This replaces the former full-TLB flush.

    Correctness: `vspaceUnmapPage` only modifies the VSpaceRoot bound to `asid`, and
    only erases the mapping at `vaddr`. The targeted flush removes any stale TLB
    entries at `(asid, vaddr)`. Remaining entries are unaffected by HashMap erase
    frame (`getElem?_erase_ne`). -/
def vspaceUnmapPageWithFlush (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) : Kernel Unit :=
  fun st =>
    match vspaceUnmapPage asid vaddr st with
    | .error e => .error e
    | .ok ((), st') =>
        .ok ((), { st' with tlb := adapterFlushTlbByVAddr st'.tlb asid vaddr })

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- R7-A.3/M-17/S6-A: **Production entry point** — address-bounds-checked map with TLB flush.
This is the recommended entry point for user-space-initiated VSpace map operations. -/
def vspaceMapPageCheckedWithFlush (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions := PagePermissions.readOnly) : Kernel Unit :=
  fun st =>
    if !vaddr.isCanonical then .error .addressOutOfBounds
    else if !(paddr.toNat < physicalAddressBound) then .error .addressOutOfBounds
    -- PR #845 review (P2): page-alignment guard, same as the three sibling
    -- checked wrappers.  See `vspaceMapPageChecked` for the rationale; all four
    -- are pinned to agree by `checkedMapWrappers_reject_unaligned`.
    else if paddr.toNat % pageBytes != 0 then .error .alignmentError
    else vspaceMapPageWithFlush asid vaddr paddr perms st

/-- U2-D/U-H07: **Platform-aware production entry point** — bounds-checked map with TLB flush
    using platform-specific physical address width from `MachineConfig`.
    The BCM2712 (RPi5) has a 40-bit PA (its Cortex-A76's `PARange`; the binding said
    44 until the v0.36.2 audit), meaning addresses in [2^40, 2^52) are rejected
    by this function but accepted by the default `vspaceMapPageCheckedWithFlush`.
    Use this function when a `MachineConfig` is available (runtime dispatch paths). -/
noncomputable def vspaceMapPageCheckedWithFlushPlatform (config : MachineConfig)
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions := PagePermissions.readOnly) : Kernel Unit :=
  fun st =>
    if !vaddr.isCanonical then .error .addressOutOfBounds
    else if !(paddr.toNat < physicalAddressBoundForConfig config) then .error .addressOutOfBounds
    -- PR #845 review (P2): page-alignment guard, same as the three sibling
    -- checked wrappers (`checkedMapWrappers_reject_unaligned` pins agreement).
    else if paddr.toNat % pageBytes != 0 then .error .alignmentError
    else vspaceMapPageWithFlush asid vaddr paddr perms st

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- X2-E: **State-aware production entry point** — bounds-checked map with TLB flush
    using `physicalAddressWidth` stored in `SystemState.machine`.
    This avoids requiring a separate `MachineConfig` at the API dispatch site;
    the width is read directly from the live machine state set during boot. -/
def vspaceMapPageCheckedWithFlushFromState (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions := PagePermissions.readOnly) : Kernel Unit :=
  fun st =>
    if !vaddr.isCanonical then .error .addressOutOfBounds
    else if !(paddr.toNat < 2^st.machine.physicalAddressWidth) then .error .addressOutOfBounds
    -- PR #845 review (P2): reject a non-page-aligned physical address.  This is
    -- the **production** entry point (`vspaceMapPageChecked` is the internal
    -- proof-decomposition helper and carries the same guard), so the check has
    -- to live here to reach the live `.vspaceMap` dispatch arm.  See
    -- `vspaceMapPageChecked` for why silently rounding would be unsound: the
    -- descriptor and both HAL cache-maintenance loops use the aligned base, so
    -- the model would record an operand naming an address hardware never acts
    -- on.
    else if paddr.toNat % pageBytes != 0 then .error .alignmentError
    else vspaceMapPageWithFlush asid vaddr paddr perms st

/-- **PR #845 review (P2)**: every checked map wrapper rejects an unaligned
physical address.

The four wrappers each open-code their precondition chain, differing only in
which PA bound they apply (`physicalAddressBound`, a `MachineConfig`, or the
live `SystemState.machine`).  That duplication is exactly how the page-alignment
guard came to be present in two of them and missing from the other two: the
first fix touched `vspaceMapPageChecked` and
`vspaceMapPageCheckedWithFlushFromState`, leaving `…WithFlush` and
`…WithFlushPlatform` able to install an unaligned mapping and recreate the
model/descriptor/cache-operand mismatch.

This theorem is the tripwire against that recurrence: it pins all four to the
same rejection on the same input, so adding a fifth wrapper — or dropping the
guard from any existing one — fails here rather than silently reopening the
hole.  It uses a concrete unaligned PA well inside every bound, so no wrapper
can pass by rejecting on bounds instead. -/
theorem checkedMapWrappers_reject_unaligned
    (config : MachineConfig) (st : SystemState)
    (hCfgBound : 0x2001 < physicalAddressBoundForConfig config)
    (hStBound : 0x2001 < 2^st.machine.physicalAddressWidth)
    (asid : SeLe4n.ASID) (perms : PagePermissions) :
    vspaceMapPageChecked asid (SeLe4n.VAddr.ofNat 4096)
        (SeLe4n.PAddr.ofNat 0x2001) perms st = .error .alignmentError ∧
    vspaceMapPageCheckedWithFlush asid (SeLe4n.VAddr.ofNat 4096)
        (SeLe4n.PAddr.ofNat 0x2001) perms st = .error .alignmentError ∧
    vspaceMapPageCheckedWithFlushPlatform config asid (SeLe4n.VAddr.ofNat 4096)
        (SeLe4n.PAddr.ofNat 0x2001) perms st = .error .alignmentError ∧
    vspaceMapPageCheckedWithFlushFromState asid (SeLe4n.VAddr.ofNat 4096)
        (SeLe4n.PAddr.ofNat 0x2001) perms st = .error .alignmentError := by
  have hAlign : (SeLe4n.PAddr.ofNat 0x2001).toNat % pageBytes ≠ 0 := by decide
  have hCanon : (SeLe4n.VAddr.ofNat 4096).isCanonical = true := by decide
  have hDefBound : (SeLe4n.PAddr.ofNat 0x2001).toNat < physicalAddressBound := by decide
  have hCfg : (SeLe4n.PAddr.ofNat 0x2001).toNat < physicalAddressBoundForConfig config := hCfgBound
  have hSt : (SeLe4n.PAddr.ofNat 0x2001).toNat < 2^st.machine.physicalAddressWidth := hStBound
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [vspaceMapPageChecked, vspaceMapPageCheckedWithFlush,
               vspaceMapPageCheckedWithFlushPlatform,
               vspaceMapPageCheckedWithFlushFromState] <;>
    simp [hCanon, hAlign, hDefBound, hCfg, hSt]

-- ============================================================================
-- V4-J/M-DEF-8: Default permissions documentation
-- ============================================================================

-- ============================================================================
-- T6-L/M-ARCH-4: Targeted TLB flush operations
-- ============================================================================

/-- T6-L/M-ARCH-4: Per-page TLB flush — invalidates all TLB entries for a
    specific (ASID, VAddr) pair. On ARM64 this corresponds to
    `TLBI VAE1, <asid, vaddr>`. Most efficient targeted flush.
    Delegates to `Model.adapterFlushTlbByVAddr`. -/
def tlbFlushByPage (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) : Kernel Unit :=
  fun st => .ok ((), { st with tlb := adapterFlushTlbByVAddr st.tlb asid vaddr })

/-- T6-L: Per-page flush does not affect the non-TLB state. -/
theorem tlbFlushByPage_state_frame (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (st st' : SystemState)
    (hStep : tlbFlushByPage asid vaddr st = .ok ((), st')) :
    st'.objects = st.objects ∧ st'.scheduler = st.scheduler ∧
    st'.machine = st.machine := by
  unfold tlbFlushByPage at hStep
  cases hStep; exact ⟨rfl, rfl, rfl⟩

-- ============================================================================
-- WS-SM SM7.B: TLB-shootdown frame lemmas for the VSpace transitions
-- ============================================================================
-- The base map/unmap/flush operations modify only `objects` (page-table
-- store writes) and `tlb` (the local flush model) — never the
-- `tlbShootdown` posting state.  These frames let the SM7.B wrapper
-- preservation theorems (`…WithShootdown_preserves_pendingBounded`,
-- `TlbShootdownProtocol.lean`) carry the shootdown capacity invariant
-- (the 12th `proofLayerInvariantBundle` conjunct) through the live
-- dispatch paths.

/-- WS-SM SM7.B: `tlbFlushByPage` frames the TLB-shootdown state. -/
theorem tlbFlushByPage_tlbShootdown_eq (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (st st' : SystemState)
    (hStep : tlbFlushByPage asid vaddr st = .ok ((), st')) :
    st'.tlbShootdown = st.tlbShootdown := by
  unfold tlbFlushByPage at hStep
  cases hStep; rfl

/-- WS-SM SM7.B: `vspaceUnmapPage` frames the TLB-shootdown state — the
page-table erase bottoms out in `storeObject`. -/
theorem vspaceUnmapPage_tlbShootdown_eq (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (st st' : SystemState)
    (hStep : vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    st'.tlbShootdown = st.tlbShootdown := by
  unfold vspaceUnmapPage at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · cases hStep
    · obtain ⟨st1, hS, hF⟩ := storeThenWriteEntry_field SystemState.tlbShootdown (fun _ _ => rfl) hStep
      rw [hF]; exact SeLe4n.Model.storeObject_tlbShootdown_eq _ _ _ _ hS

/-- WS-SM SM7.B: `vspaceMapPage` frames the TLB-shootdown state. -/
theorem vspaceMapPage_tlbShootdown_eq (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (st st' : SystemState)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    st'.tlbShootdown = st.tlbShootdown := by
  unfold vspaceMapPage at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · split at hStep
        · cases hStep
        · obtain ⟨st1, hS, hF⟩ := storeThenWriteEntry_field SystemState.tlbShootdown (fun _ _ => rfl) hStep
          rw [hF]; exact SeLe4n.Model.storeObject_tlbShootdown_eq _ _ _ _ hS

/-- WS-SM SM7.B: `vspaceUnmapPageWithFlush` frames the TLB-shootdown
state — the flush composition adds only a `tlb` write. -/
theorem vspaceUnmapPageWithFlush_tlbShootdown_eq (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (st st' : SystemState)
    (hStep : vspaceUnmapPageWithFlush asid vaddr st = .ok ((), st')) :
    st'.tlbShootdown = st.tlbShootdown := by
  unfold vspaceUnmapPageWithFlush at hStep
  revert hStep
  cases hBase : vspaceUnmapPage asid vaddr st with
  | error e => intro hStep; cases hStep
  | ok pair =>
      simp only [Except.ok.injEq, Prod.mk.injEq]
      intro hStep
      rw [← hStep.2]
      exact vspaceUnmapPage_tlbShootdown_eq asid vaddr st pair.2 hBase

/-- WS-SM SM7.F: `vspaceUnmapPage` frames the per-core TLB views — a page
unmap bottoms out in `storeObject`, which never touches `perCoreTlb`. -/
theorem vspaceUnmapPage_perCoreTlb_eq (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (st st' : SystemState)
    (hStep : vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    st'.perCoreTlb = st.perCoreTlb := by
  unfold vspaceUnmapPage at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · cases hStep
    · obtain ⟨st1, hS, hF⟩ := storeThenWriteEntry_field SystemState.perCoreTlb (fun _ _ => rfl) hStep
      rw [hF]; exact SeLe4n.Model.storeObject_perCoreTlb_eq _ _ _ _ hS

/-- WS-SM SM7.F: `vspaceUnmapPageWithFlush` frames the per-core TLB views —
the flush composition adds only a scalar `tlb` write, leaving every core's
`perCoreTlb` view untouched.  This is what makes the initiator's own view
change in `vspaceUnmapPageWithShootdownPerCore` come *exclusively* from the
wrapper's explicit `drainInitiatorPerCoreView` step. -/
theorem vspaceUnmapPageWithFlush_perCoreTlb_eq (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (st st' : SystemState)
    (hStep : vspaceUnmapPageWithFlush asid vaddr st = .ok ((), st')) :
    st'.perCoreTlb = st.perCoreTlb := by
  unfold vspaceUnmapPageWithFlush at hStep
  revert hStep
  cases hBase : vspaceUnmapPage asid vaddr st with
  | error e => intro hStep; cases hStep
  | ok pair =>
      simp only [Except.ok.injEq, Prod.mk.injEq]
      intro hStep
      rw [← hStep.2]
      exact vspaceUnmapPage_perCoreTlb_eq asid vaddr st pair.2 hBase

/-- WS-SM SM7.D: `vspaceUnmapPage` frames the per-core instruction caches — a
page unmap bottoms out in `storeObject`, which never touches `perCoreICache`.
The instruction-side twin of `vspaceUnmapPage_perCoreTlb_eq`: it is what makes
the I-cache change in `vspaceUnmapPageWithShootdownAndIcacheBroadcast` come
*exclusively* from that wrapper's explicit `icInvalidateBroadcast` step. -/
theorem vspaceUnmapPage_perCoreICache_eq (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (st st' : SystemState)
    (hStep : vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    st'.perCoreICache = st.perCoreICache := by
  unfold vspaceUnmapPage at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · cases hStep
    · obtain ⟨st1, hS, hF⟩ := storeThenWriteEntry_field SystemState.perCoreICache (fun _ _ => rfl) hStep
      rw [hF]; exact SeLe4n.Model.storeObject_perCoreICache_eq _ _ _ _ hS

/-- WS-SM SM7.D: `vspaceUnmapPageWithFlush` frames the per-core instruction
caches — the flush composition adds only a scalar `tlb` write. -/
theorem vspaceUnmapPageWithFlush_perCoreICache_eq (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (st st' : SystemState)
    (hStep : vspaceUnmapPageWithFlush asid vaddr st = .ok ((), st')) :
    st'.perCoreICache = st.perCoreICache := by
  unfold vspaceUnmapPageWithFlush at hStep
  revert hStep
  cases hBase : vspaceUnmapPage asid vaddr st with
  | error e => intro hStep; cases hStep
  | ok pair =>
      simp only [Except.ok.injEq, Prod.mk.injEq]
      intro hStep
      rw [← hStep.2]
      exact vspaceUnmapPage_perCoreICache_eq asid vaddr st pair.2 hBase

/-- WS-SM SM7.B: `vspaceMapPageWithFlush` frames the TLB-shootdown state. -/
theorem vspaceMapPageWithFlush_tlbShootdown_eq (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (st st' : SystemState)
    (hStep : vspaceMapPageWithFlush asid vaddr paddr perms st = .ok ((), st')) :
    st'.tlbShootdown = st.tlbShootdown := by
  unfold vspaceMapPageWithFlush at hStep
  revert hStep
  cases hBase : vspaceMapPage asid vaddr paddr perms st with
  | error e => intro hStep; cases hStep
  | ok pair =>
      simp only [Except.ok.injEq, Prod.mk.injEq]
      intro hStep
      rw [← hStep.2]
      exact vspaceMapPage_tlbShootdown_eq asid vaddr paddr perms st pair.2 hBase

/-- WS-SM SM7.B: the state-aware bounds-checked map frames the
TLB-shootdown state. -/
theorem vspaceMapPageCheckedWithFlushFromState_tlbShootdown_eq
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions) (st st' : SystemState)
    (hStep : vspaceMapPageCheckedWithFlushFromState asid vaddr paddr perms st
      = .ok ((), st')) :
    st'.tlbShootdown = st.tlbShootdown := by
  unfold vspaceMapPageCheckedWithFlushFromState at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · exact vspaceMapPageWithFlush_tlbShootdown_eq asid vaddr paddr perms st st' hStep

/-- WS-SM SM7.F: `vspaceMapPage` frames the per-core TLB views — a page
map bottoms out in `storeObject`, which never touches `perCoreTlb`. -/
theorem vspaceMapPage_perCoreTlb_eq (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions) (st st' : SystemState)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    st'.perCoreTlb = st.perCoreTlb := by
  unfold vspaceMapPage at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · split at hStep
        · cases hStep
        · obtain ⟨st1, hS, hF⟩ := storeThenWriteEntry_field SystemState.perCoreTlb (fun _ _ => rfl) hStep
          rw [hF]; exact SeLe4n.Model.storeObject_perCoreTlb_eq _ _ _ _ hS

/-- WS-SM SM7.F: `vspaceMapPageWithFlush` frames the per-core TLB views —
the flush composition adds only a scalar `tlb` write, leaving every core's
`perCoreTlb` view untouched. -/
theorem vspaceMapPageWithFlush_perCoreTlb_eq (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (st st' : SystemState)
    (hStep : vspaceMapPageWithFlush asid vaddr paddr perms st = .ok ((), st')) :
    st'.perCoreTlb = st.perCoreTlb := by
  unfold vspaceMapPageWithFlush at hStep
  revert hStep
  cases hBase : vspaceMapPage asid vaddr paddr perms st with
  | error e => intro hStep; cases hStep
  | ok pair =>
      simp only [Except.ok.injEq, Prod.mk.injEq]
      intro hStep
      rw [← hStep.2]
      exact vspaceMapPage_perCoreTlb_eq asid vaddr paddr perms st pair.2 hBase

/-- WS-SM SM7.D: `vspaceMapPage` frames the per-core instruction caches — a
page map bottoms out in `storeObject`, which never touches `perCoreICache`. -/
theorem vspaceMapPage_perCoreICache_eq (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions) (st st' : SystemState)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    st'.perCoreICache = st.perCoreICache := by
  unfold vspaceMapPage at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · split at hStep
        · cases hStep
        · obtain ⟨st1, hS, hF⟩ := storeThenWriteEntry_field SystemState.perCoreICache (fun _ _ => rfl) hStep
          rw [hF]; exact SeLe4n.Model.storeObject_perCoreICache_eq _ _ _ _ hS

/-- WS-SM SM7.D: `vspaceMapPageWithFlush` frames the per-core instruction
caches. -/
theorem vspaceMapPageWithFlush_perCoreICache_eq (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (st st' : SystemState)
    (hStep : vspaceMapPageWithFlush asid vaddr paddr perms st = .ok ((), st')) :
    st'.perCoreICache = st.perCoreICache := by
  unfold vspaceMapPageWithFlush at hStep
  revert hStep
  cases hBase : vspaceMapPage asid vaddr paddr perms st with
  | error e => intro hStep; cases hStep
  | ok pair =>
      simp only [Except.ok.injEq, Prod.mk.injEq]
      intro hStep
      rw [← hStep.2]
      exact vspaceMapPage_perCoreICache_eq asid vaddr paddr perms st pair.2 hBase

/-- WS-SM SM7.D: the state-aware bounds-checked map frames the per-core
instruction caches. -/
theorem vspaceMapPageCheckedWithFlushFromState_perCoreICache_eq
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions) (st st' : SystemState)
    (hStep : vspaceMapPageCheckedWithFlushFromState asid vaddr paddr perms st
      = .ok ((), st')) :
    st'.perCoreICache = st.perCoreICache := by
  unfold vspaceMapPageCheckedWithFlushFromState at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · exact vspaceMapPageWithFlush_perCoreICache_eq asid vaddr paddr perms st st' hStep

/-- WS-SM SM7.F: the state-aware bounds-checked map frames the per-core TLB
views — the initiator's own view change in
`vspaceMapPageCheckedWithShootdownFromStatePerCore` comes *exclusively* from
that wrapper's explicit drain + fill (a page map bottoms out in `storeObject`,
which never touches `perCoreTlb`). -/
theorem vspaceMapPageCheckedWithFlushFromState_perCoreTlb_eq
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions) (st st' : SystemState)
    (hStep : vspaceMapPageCheckedWithFlushFromState asid vaddr paddr perms st
      = .ok ((), st')) :
    st'.perCoreTlb = st.perCoreTlb := by
  unfold vspaceMapPageCheckedWithFlushFromState at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · exact vspaceMapPageWithFlush_perCoreTlb_eq asid vaddr paddr perms st st' hStep

-- ============================================================================
-- resolveAsidRoot extraction and characterization lemmas (F-08 / TPI-001)
-- ============================================================================

/-- **A bound ASID names exactly one address space**: two roots that their
ASIDs bind (`SystemState.asidLookup`) and that hold one ASID are one root.

WS-SX SX53.2 part 7 (D76): restated from "no two roots hold one assigned
ASID".  seL4's `deleteASIDPool` writes nothing to the roots its pool bound, so
each keeps its ASID (its capability stays mapped); once the pool's slot is made
again and the ASID assigned to another root, two roots hold it, and only the
one it binds is an address space the hardware can reach.  A root that holds no
ASID (`ASID.invalid`) is bound by none. -/
def vspaceAsidRootsUnique (st : SystemState) : Prop :=
  ∀ (oid₁ oid₂ : SeLe4n.ObjId) (root₁ root₂ : VSpaceRoot),
    st.objects[oid₁]? = some (KernelObject.vspaceRoot root₁) →
    st.objects[oid₂]? = some (KernelObject.vspaceRoot root₂) →
    st.asidLookup root₁.asid = some oid₁ →
    st.asidLookup root₂.asid = some oid₂ →
    root₁.asid = root₂.asid →
    oid₁ = oid₂

/-- Every state's bound ASIDs name one root each: the lookup is a function. -/
theorem vspaceAsidRootsUnique_holds (st : SystemState) : vspaceAsidRootsUnique st := by
  intro o1 o2 r1 r2 _ _ h1 h2 he
  rw [he, h2] at h1; exact (Option.some.inj h1).symm

/-- WS-G3: Extract concrete object-store and ASID table facts from a successful
    `resolveAsidRoot` result. Pure definitional — no invariant hypothesis needed. -/
theorem resolveAsidRoot_some_implies_obj
    (st : SystemState) (asid : SeLe4n.ASID)
    (rootId : SeLe4n.ObjId) (root : VSpaceRoot)
    (hResolve : resolveAsidRoot st asid = some (rootId, root)) :
    st.asidLookup asid = some rootId ∧
    st.objects[rootId]? = some (KernelObject.vspaceRoot root) ∧
    root.asid = asid := by
  have hV := resolveAsidRoot_some_ne_invalid hResolve
  unfold resolveAsidRoot SystemState.getVSpaceRoot? at hResolve
  rw [if_neg hV] at hResolve
  cases hTable : st.asidLookup asid with
  | none => simp [hTable] at hResolve
  | some oid =>
      simp only [hTable] at hResolve
      cases hObj : st.objects[oid]? with
      | none => simp [hObj] at hResolve
      | some obj =>
          cases obj with
          | vspaceRoot r =>
              simp only [hObj] at hResolve
              by_cases hAsidEq : r.asid = asid
              · simp only [hAsidEq, ite_true] at hResolve
                have hPairEq := Option.some.inj hResolve
                have hOidEq : oid = rootId := congrArg Prod.fst hPairEq
                have hRootEq : r = root := congrArg Prod.snd hPairEq
                subst hOidEq; subst hRootEq
                exact ⟨rfl, hObj, hAsidEq⟩
              · simp only [hAsidEq, ite_false] at hResolve; cases hResolve
          | tcb _ => simp [hObj] at hResolve
          | cnode _ => simp [hObj] at hResolve
          | endpoint _ => simp [hObj] at hResolve
          | notification _ => simp [hObj] at hResolve
          | untyped _ => simp [hObj] at hResolve
          | schedContext _ => simp [hObj] at hResolve
          | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hResolve

/-- WS-G3/F-P06: Characterization lemma — given the ASID table entry and object-store
    evidence, `resolveAsidRoot` returns exactly the expected root.

    This replaces `resolveAsidRoot_of_unique_root` — no ASID uniqueness or objectIndex
    membership needed, just the table entry and object-store facts. -/
theorem resolveAsidRoot_of_asidLookup
    (st : SystemState) (asid : SeLe4n.ASID)
    (rootId : SeLe4n.ObjId) (root : VSpaceRoot)
    (hValid : asid ≠ SeLe4n.ASID.invalid)
    (hTable : st.asidLookup asid = some rootId)
    (hObj : st.objects[rootId]? = some (KernelObject.vspaceRoot root))
    (hAsid : root.asid = asid) :
    resolveAsidRoot st asid = some (rootId, root) := by
  unfold resolveAsidRoot SystemState.getVSpaceRoot?
  simp [hValid, hTable, hObj, hAsid]

/-- AJ4-B: `vspaceMapPage` does not modify the TLB — page table changes are
    decoupled from TLB state. The TLB is only modified by the subsequent flush
    in `vspaceMapPageWithFlush`. -/
theorem vspaceMapPage_tlb_eq
    (st st' : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    st'.tlb = st.tlb := by
  unfold vspaceMapPage at hStep
  cases hRes : resolveAsidRoot st asid with
  | none => rw [hRes] at hStep; simp at hStep
  | some val =>
    obtain ⟨rootId, root⟩ := val
    rw [hRes] at hStep; simp at hStep
    split at hStep
    · simp at hStep
    · split at hStep
      · simp at hStep
      · cases hMap : root.mapPage vaddr paddr perms with
        | none => rw [hMap] at hStep; simp at hStep
        | some root' =>
          rw [hMap] at hStep; simp at hStep
          obtain ⟨st1, hS, hF⟩ := storeThenWriteEntry_field SystemState.tlb (fun _ _ => rfl) hStep
          rw [hF]; unfold storeObject at hS; cases hS
          rfl

/-- AJ4-B: `vspaceUnmapPage` does not modify the TLB. -/
theorem vspaceUnmapPage_tlb_eq
    (st st' : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (hStep : vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    st'.tlb = st.tlb := by
  unfold vspaceUnmapPage at hStep
  cases hRes : resolveAsidRoot st asid with
  | none => rw [hRes] at hStep; simp at hStep
  | some val =>
    obtain ⟨rootId, root⟩ := val
    rw [hRes] at hStep; simp at hStep
    cases hUnmap : root.unmapPage vaddr with
    | none => rw [hUnmap] at hStep; simp at hStep
    | some root' =>
      rw [hUnmap] at hStep; simp at hStep
      obtain ⟨st1, hS, hF⟩ := storeThenWriteEntry_field SystemState.tlb (fun _ _ => rfl) hStep
      rw [hF]; unfold storeObject at hS; cases hS
      rfl

-- ============================================================================
-- storeObject preservation lemmas for VSpace operations
-- ============================================================================

-- ============================================================================
-- AJ4-B (M-06): Frame lemmas for targeted TLB flush correctness
-- ============================================================================

/-- AJ4-B (M-06): After `vspaceMapPage`, any TLB entry not matching `(asid, vaddr)`
    remains consistent with the post-state.

    Proof strategy:
    - Different ASID: the entry resolves to the same or a vacuously-true root
    - Same ASID, different VAddr: lookup is preserved by HashMap insert frame -/
theorem vspaceMapPage_entry_consistent_frame
    (st stMid : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), stMid))
    (hObjK : st.objects.invExtK)
    (hMappingsWF : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) → root.mappings.invExt)
    (entry : TlbEntry)
    (hNotMatch : ¬(entry.asid = asid ∧ entry.vaddr = vaddr))
    (hConsistPre : ∀ rootId root,
      resolveAsidRoot st entry.asid = some (rootId, root) →
      VSpaceRoot.lookup root entry.vaddr = some (entry.paddr, entry.perms)) :
    ∀ rootId root,
      resolveAsidRoot stMid entry.asid = some (rootId, root) →
      VSpaceRoot.lookup root entry.vaddr = some (entry.paddr, entry.perms) := by
  -- Extract intermediate values from vspaceMapPage
  unfold vspaceMapPage at hStep
  cases hRes : resolveAsidRoot st asid with
  | none => rw [hRes] at hStep; simp at hStep
  | some val =>
    obtain ⟨rootId₀, root₀⟩ := val
    have ⟨hAsidTbl, hObjRoot, hRootAsidEq⟩ := resolveAsidRoot_some_implies_obj st asid rootId₀ root₀ hRes
    rw [hRes] at hStep; simp at hStep
    split at hStep
    · simp at hStep
    · rename_i hWx
      split at hStep
      case isTrue hUnaligned => simp at hStep
      cases hMapPage : root₀.mapPage vaddr paddr perms with
      | none => rw [hMapPage] at hStep; simp at hStep
      | some root' =>
        rw [hMapPage] at hStep; simp at hStep
        obtain ⟨stS, hStep, hW⟩ := storeThenWriteEntry_ok hStep
        have hResW := resolveAsidRoot_writeSlotEntry_deep (by decide)
          (storeObject_preserves_objects_invExt (recordPhysicalWrites st _) _ _ _ hObjK.1 hStep) hW
        simp only [hResW]
        -- hStep : storeObject rootId₀ (.vspaceRoot root') st = .ok ((), stS)
        have hRoot'Asid : root'.asid = asid := by
          unfold VSpaceRoot.mapPage at hMapPage
          split at hMapPage
          · simp at hMapPage  -- AK3-B: !perms.wxCompliant case
          · split at hMapPage
            · simp at hMapPage  -- PR #845 review (P2): unaligned-paddr case
            · split at hMapPage
              · simp at hMapPage  -- already-mapped case
              · simp at hMapPage; subst hMapPage; exact hRootAsidEq
        have hStoreObjSelf := storeObject_objects_eq (recordPhysicalWrites st _) stS rootId₀
          (KernelObject.vspaceRoot root') hObjK.1 hStep
        intro rid r hResolveMid
        by_cases hAsidEq : entry.asid = asid
        · -- Same ASID, different vaddr
          subst hAsidEq
          have hVaddrNe : entry.vaddr ≠ vaddr := fun h => hNotMatch ⟨rfl, h⟩
          have hResolvePost : resolveAsidRoot stS entry.asid = some (rootId₀, root') := by
            apply resolveAsidRoot_of_asidLookup
            · exact resolveAsidRoot_some_ne_invalid hRes
            · rw [storeObject_asidLookup hStep hObjK.1 (SystemState.asidPoolAt?_of_kind hObjRoot) (by simp [KernelObject.objectType])]; exact hAsidTbl
            · exact hStoreObjSelf
            · exact hRoot'Asid
          rw [hResolvePost] at hResolveMid
          simp at hResolveMid; obtain ⟨_, hr⟩ := hResolveMid; subst hr
          -- root'.lookup entry.vaddr = root₀.lookup entry.vaddr (HashMap insert frame)
          have hLookupFrame : root'.lookup entry.vaddr = root₀.lookup entry.vaddr := by
            simp only [VSpaceRoot.lookup, VSpaceRoot.mapPage] at hMapPage ⊢
            split at hMapPage
            · simp at hMapPage  -- AK3-B: !perms.wxCompliant case
            · split at hMapPage
              · simp at hMapPage  -- PR #845 review (P2): unaligned-paddr case
              · split at hMapPage
                · simp at hMapPage
                · simp at hMapPage; subst hMapPage
                  simp only [RHTable_getElem?_eq_get?]
                  exact SeLe4n.Kernel.RobinHood.RHTable.get_after_insert_ne _ _ _ _
                    (by intro h; exact hVaddrNe (eq_of_beq h).symm)
                    (hMappingsWF rootId₀ root₀ hObjRoot)
          rw [hLookupFrame]
          exact hConsistPre rootId₀ root₀ hRes
        · -- Different ASID: prove resolveAsidRoot stS = resolveAsidRoot st
          have hNeAsid : entry.asid ≠ root'.asid := fun h => hAsidEq (h.trans hRoot'Asid)
          -- Show ASID table lookup is preserved
          have hAsidPreserved : stS.asidLookup entry.asid = st.asidLookup entry.asid := by
            rw [storeObject_asidLookup hStep hObjK.1 (SystemState.asidPoolAt?_of_kind hObjRoot) (by simp [KernelObject.objectType])]; rfl
          -- Show resolveAsidRoot is preserved for different ASIDs
          have hResolveEq : resolveAsidRoot stS entry.asid = resolveAsidRoot st entry.asid := by
            simp only [resolveAsidRoot, SystemState.getVSpaceRoot?]; rw [hAsidPreserved]
            by_cases hVe : entry.asid = SeLe4n.ASID.invalid
            · simp only [hVe, ↓reduceIte]
            rw [if_neg hVe, if_neg hVe]
            cases hEntryLookup : st.asidLookup entry.asid with
            | none => rfl
            | some oid =>
              simp only
              by_cases hOidEq : oid = rootId₀
              · subst hOidEq
                rw [hStoreObjSelf, hObjRoot]
                simp only
                have h1 : ¬(root'.asid = entry.asid) := by rw [hRoot'Asid]; exact fun h => hAsidEq h.symm
                have h2 : ¬(root₀.asid = entry.asid) := by rw [hRootAsidEq]; exact fun h => hAsidEq h.symm
                simp [h1, h2]
              · rw [storeObject_objects_ne (recordPhysicalWrites st _) stS rootId₀ oid
                  (KernelObject.vspaceRoot root') hOidEq hObjK.1 hStep]; rfl
          rw [hResolveEq] at hResolveMid
          exact hConsistPre rid r hResolveMid

/-- After `vspaceUnmapPage`, any TLB entry not matching `(asid, vaddr)`
    remains consistent with the post-state.

    Proof strategy (analogous to `vspaceMapPage_entry_consistent_frame`):
    - Different ASID: the entry resolves to the same or a vacuously-true root
    - Same ASID, different VAddr: lookup is preserved by HashMap erase frame -/
theorem vspaceUnmapPage_entry_consistent_frame
    (st stMid : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (hStep : vspaceUnmapPage asid vaddr st = .ok ((), stMid))
    (hObjK : st.objects.invExtK)
    (hMappingsWF : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) → root.mappings.invExt)
    (hMappingsSize : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) → root.mappings.size < root.mappings.capacity)
    (entry : TlbEntry)
    (hNotMatch : ¬(entry.asid = asid ∧ entry.vaddr = vaddr))
    (hConsistPre : ∀ rootId root,
      resolveAsidRoot st entry.asid = some (rootId, root) →
      VSpaceRoot.lookup root entry.vaddr = some (entry.paddr, entry.perms)) :
    ∀ rootId root,
      resolveAsidRoot stMid entry.asid = some (rootId, root) →
      VSpaceRoot.lookup root entry.vaddr = some (entry.paddr, entry.perms) := by
  -- Extract intermediate values from vspaceUnmapPage
  unfold vspaceUnmapPage at hStep
  cases hRes : resolveAsidRoot st asid with
  | none => rw [hRes] at hStep; simp at hStep
  | some val =>
    obtain ⟨rootId₀, root₀⟩ := val
    have ⟨hAsidTbl, hObjRoot, hRootAsidEq⟩ := resolveAsidRoot_some_implies_obj st asid rootId₀ root₀ hRes
    rw [hRes] at hStep; simp at hStep
    cases hUnmapPage : root₀.unmapPage vaddr with
    | none => rw [hUnmapPage] at hStep; simp at hStep
    | some root' =>
      rw [hUnmapPage] at hStep; simp at hStep
      obtain ⟨stS, hStep, hW⟩ := storeThenWriteEntry_ok hStep
      have hResW := resolveAsidRoot_writeSlotEntry_deep (by decide)
        (storeObject_preserves_objects_invExt (recordPhysicalWrites st _) _ _ _ hObjK.1 hStep) hW
      simp only [hResW]
      -- hStep : storeObject rootId₀ (.vspaceRoot root') st = .ok ((), stS)
      have hRoot'Asid : root'.asid = asid := by
        unfold VSpaceRoot.unmapPage at hUnmapPage
        split at hUnmapPage <;> simp at hUnmapPage
        subst hUnmapPage; exact hRootAsidEq
      have hStoreObjSelf := storeObject_objects_eq (recordPhysicalWrites st _) stS rootId₀
        (KernelObject.vspaceRoot root') hObjK.1 hStep
      intro rid r hResolveMid
      by_cases hAsidEq : entry.asid = asid
      · -- Same ASID, different vaddr
        subst hAsidEq
        have hVaddrNe : entry.vaddr ≠ vaddr := fun h => hNotMatch ⟨rfl, h⟩
        have hResolvePost : resolveAsidRoot stS entry.asid = some (rootId₀, root') := by
          apply resolveAsidRoot_of_asidLookup
          · exact resolveAsidRoot_some_ne_invalid hRes
          · rw [storeObject_asidLookup hStep hObjK.1 (SystemState.asidPoolAt?_of_kind hObjRoot) (by simp [KernelObject.objectType])]; exact hAsidTbl
          · exact hStoreObjSelf
          · exact hRoot'Asid
        rw [hResolvePost] at hResolveMid
        simp at hResolveMid; obtain ⟨_, hr⟩ := hResolveMid; subst hr
        -- root'.lookup entry.vaddr = root₀.lookup entry.vaddr (HashMap erase frame)
        have hLookupFrame : root'.lookup entry.vaddr = root₀.lookup entry.vaddr := by
          simp only [VSpaceRoot.lookup, VSpaceRoot.unmapPage] at hUnmapPage ⊢
          split at hUnmapPage
          · simp at hUnmapPage
          · simp at hUnmapPage; subst hUnmapPage
            simp only [RHTable_getElem?_eq_get?]
            exact SeLe4n.Kernel.RobinHood.RHTable.get_after_erase_ne _ _ _
              (by intro h; exact hVaddrNe (eq_of_beq h).symm)
              (hMappingsWF rootId₀ root₀ hObjRoot)
              (hMappingsSize rootId₀ root₀ hObjRoot)
        rw [hLookupFrame]
        exact hConsistPre rootId₀ root₀ hRes
      · -- Different ASID: prove resolveAsidRoot stS = resolveAsidRoot st
        have hNeAsid : entry.asid ≠ root'.asid := fun h => hAsidEq (h.trans hRoot'Asid)
        -- Show ASID table lookup is preserved
        have hAsidPreserved : stS.asidLookup entry.asid = st.asidLookup entry.asid := by
          rw [storeObject_asidLookup hStep hObjK.1 (SystemState.asidPoolAt?_of_kind hObjRoot) (by simp [KernelObject.objectType])]; rfl
        -- Show resolveAsidRoot is preserved for different ASIDs
        have hResolveEq : resolveAsidRoot stS entry.asid = resolveAsidRoot st entry.asid := by
          simp only [resolveAsidRoot, SystemState.getVSpaceRoot?]; rw [hAsidPreserved]
          by_cases hVe : entry.asid = SeLe4n.ASID.invalid
          · simp only [hVe, ↓reduceIte]
          rw [if_neg hVe, if_neg hVe]
          cases hEntryLookup : st.asidLookup entry.asid with
          | none => rfl
          | some oid =>
            simp only
            by_cases hOidEq : oid = rootId₀
            · subst hOidEq
              rw [hStoreObjSelf, hObjRoot]
              simp only
              have h1 : ¬(root'.asid = entry.asid) := by rw [hRoot'Asid]; exact fun h => hAsidEq h.symm
              have h2 : ¬(root₀.asid = entry.asid) := by rw [hRootAsidEq]; exact fun h => hAsidEq h.symm
              simp [h1, h2]
            · rw [storeObject_objects_ne (recordPhysicalWrites st _) stS rootId₀ oid
                (KernelObject.vspaceRoot root') hOidEq hObjK.1 hStep]; rfl
        rw [hResolveEq] at hResolveMid
        exact hConsistPre rid r hResolveMid

/-- WS-SM SM7.F (PR #844 review-3): `vspaceUnmapPage` never *unbinds* an ASID —
it erases a page mapping within a root but leaves every ASID→root binding
resolvable.  So an entry whose ASID resolved before the unmap still resolves
after.  The resolution half of the per-core `tlbEntryConsistent` (SM7.F): an
unresolvable ASID is a *stale* (use-after-free) entry, and this lemma proves
the *unmap* is not what makes an ASID unresolvable. -/
theorem vspaceUnmapPage_resolveAsidRoot_isSome
    {st stMid : SystemState} (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (hStep : vspaceUnmapPage asid vaddr st = .ok ((), stMid))
    (hObjK : st.objects.invExtK)
    {a : SeLe4n.ASID} (h : (resolveAsidRoot st a).isSome) :
    (resolveAsidRoot stMid a).isSome := by
  unfold vspaceUnmapPage at hStep
  cases hRes : resolveAsidRoot st asid with
  | none => rw [hRes] at hStep; simp at hStep
  | some val =>
    obtain ⟨rootId₀, root₀⟩ := val
    have ⟨hAsidTbl, hObjRoot, hRootAsidEq⟩ := resolveAsidRoot_some_implies_obj st asid rootId₀ root₀ hRes
    rw [hRes] at hStep; simp at hStep
    cases hUnmapPage : root₀.unmapPage vaddr with
    | none => rw [hUnmapPage] at hStep; simp at hStep
    | some root' =>
      rw [hUnmapPage] at hStep; simp at hStep
      obtain ⟨stS, hStep, hW⟩ := storeThenWriteEntry_ok hStep
      have hResW := resolveAsidRoot_writeSlotEntry_deep (by decide)
        (storeObject_preserves_objects_invExt (recordPhysicalWrites st _) _ _ _ hObjK.1 hStep) hW
      rw [hResW]
      have hRoot'Asid : root'.asid = asid := by
        unfold VSpaceRoot.unmapPage at hUnmapPage
        split at hUnmapPage <;> simp at hUnmapPage
        subst hUnmapPage; exact hRootAsidEq
      have hStoreObjSelf := storeObject_objects_eq (recordPhysicalWrites st _) stS rootId₀
        (KernelObject.vspaceRoot root') hObjK.1 hStep
      by_cases hAsidEq : a = asid
      · subst hAsidEq
        have hResolvePost : resolveAsidRoot stS a = some (rootId₀, root') := by
          apply resolveAsidRoot_of_asidLookup
          · exact resolveAsidRoot_some_ne_invalid hRes
          · rw [storeObject_asidLookup hStep hObjK.1 (SystemState.asidPoolAt?_of_kind hObjRoot) (by simp [KernelObject.objectType])]; exact hAsidTbl
          · exact hStoreObjSelf
          · exact hRoot'Asid
        rw [hResolvePost]; rfl
      · have hNeAsid : a ≠ root'.asid := fun hh => hAsidEq (hh.trans hRoot'Asid)
        have hAsidPreserved : stS.asidLookup a = st.asidLookup a := by
          rw [storeObject_asidLookup hStep hObjK.1 (SystemState.asidPoolAt?_of_kind hObjRoot) (by simp [KernelObject.objectType])]; rfl
        have hResolveEq : resolveAsidRoot stS a = resolveAsidRoot st a := by
          simp only [resolveAsidRoot, SystemState.getVSpaceRoot?]; rw [hAsidPreserved]
          by_cases hVe : a = SeLe4n.ASID.invalid
          · simp only [hVe, ↓reduceIte]
          rw [if_neg hVe, if_neg hVe]
          cases hEntryLookup : st.asidLookup a with
          | none => rfl
          | some oid =>
            simp only
            by_cases hOidEq : oid = rootId₀
            · subst hOidEq
              rw [hStoreObjSelf, hObjRoot]
              simp only
              have h1 : ¬(root'.asid = a) := by rw [hRoot'Asid]; exact fun hh => hAsidEq hh.symm
              have h2 : ¬(root₀.asid = a) := by rw [hRootAsidEq]; exact fun hh => hAsidEq hh.symm
              simp [h1, h2]
            · rw [storeObject_objects_ne (recordPhysicalWrites st _) stS rootId₀ oid
                (KernelObject.vspaceRoot root') hOidEq hObjK.1 hStep]; rfl
        rw [hResolveEq]; exact h

/-- WS-SM SM7.F: a page **map** never unbinds an ASID — if `a` resolved to a
root before the map, it still resolves afterwards (either it is the mapped
ASID, whose binding `storeObject` keeps while replacing only the root object,
or it is a different ASID whose table entry and root object are untouched).
The map analogue of `vspaceUnmapPage_resolveAsidRoot_isSome`; lets the SM7.F.4
map wrapper's frame carry the *conjunction*-form `tlbEntryConsistent` (which,
post-Finding-1, requires the ASID to still resolve). -/
theorem vspaceMapPage_resolveAsidRoot_isSome
    {st stMid : SystemState} (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (hStep : vspaceMapPage asid vaddr paddr perms st = .ok ((), stMid))
    (hObjK : st.objects.invExtK)
    {a : SeLe4n.ASID} (h : (resolveAsidRoot st a).isSome) :
    (resolveAsidRoot stMid a).isSome := by
  unfold vspaceMapPage at hStep
  cases hRes : resolveAsidRoot st asid with
  | none => rw [hRes] at hStep; simp at hStep
  | some val =>
    obtain ⟨rootId₀, root₀⟩ := val
    have ⟨hAsidTbl, hObjRoot, hRootAsidEq⟩ := resolveAsidRoot_some_implies_obj st asid rootId₀ root₀ hRes
    rw [hRes] at hStep; simp at hStep
    split at hStep
    · simp at hStep
    · split at hStep
      case isTrue hUnaligned => simp at hStep
      cases hMapPage : root₀.mapPage vaddr paddr perms with
      | none => rw [hMapPage] at hStep; simp at hStep
      | some root' =>
        rw [hMapPage] at hStep; simp at hStep
        obtain ⟨stS, hStep, hW⟩ := storeThenWriteEntry_ok hStep
        have hResW := resolveAsidRoot_writeSlotEntry_deep (by decide)
          (storeObject_preserves_objects_invExt (recordPhysicalWrites st _) _ _ _ hObjK.1 hStep) hW
        rw [hResW]
        have hRoot'Asid : root'.asid = asid := by
          unfold VSpaceRoot.mapPage at hMapPage
          split at hMapPage
          · simp at hMapPage
          · split at hMapPage
            · simp at hMapPage  -- PR #845 review (P2): unaligned-paddr case
            · split at hMapPage
              · simp at hMapPage
              · simp at hMapPage; subst hMapPage; exact hRootAsidEq
        have hStoreObjSelf := storeObject_objects_eq (recordPhysicalWrites st _) stS rootId₀
          (KernelObject.vspaceRoot root') hObjK.1 hStep
        by_cases hAsidEq : a = asid
        · subst hAsidEq
          have hResolvePost : resolveAsidRoot stS a = some (rootId₀, root') := by
            apply resolveAsidRoot_of_asidLookup
            · exact resolveAsidRoot_some_ne_invalid hRes
            · rw [storeObject_asidLookup hStep hObjK.1 (SystemState.asidPoolAt?_of_kind hObjRoot) (by simp [KernelObject.objectType])]; exact hAsidTbl
            · exact hStoreObjSelf
            · exact hRoot'Asid
          rw [hResolvePost]; rfl
        · have hNeAsid : a ≠ root'.asid := fun hh => hAsidEq (hh.trans hRoot'Asid)
          have hAsidPreserved : stS.asidLookup a = st.asidLookup a := by
            rw [storeObject_asidLookup hStep hObjK.1 (SystemState.asidPoolAt?_of_kind hObjRoot) (by simp [KernelObject.objectType])]; rfl
          have hResolveEq : resolveAsidRoot stS a = resolveAsidRoot st a := by
            simp only [resolveAsidRoot, SystemState.getVSpaceRoot?]; rw [hAsidPreserved]
            by_cases hVe : a = SeLe4n.ASID.invalid
            · simp only [hVe, ↓reduceIte]
            rw [if_neg hVe, if_neg hVe]
            cases hEntryLookup : st.asidLookup a with
            | none => rfl
            | some oid =>
              simp only
              by_cases hOidEq : oid = rootId₀
              · subst hOidEq
                rw [hStoreObjSelf, hObjRoot]
                simp only
                have h1 : ¬(root'.asid = a) := by rw [hRoot'Asid]; exact fun hh => hAsidEq hh.symm
                have h2 : ¬(root₀.asid = a) := by rw [hRootAsidEq]; exact fun hh => hAsidEq hh.symm
                simp [h1, h2]
              · rw [storeObject_objects_ne (recordPhysicalWrites st _) stS rootId₀ oid
                  (KernelObject.vspaceRoot root') hOidEq hObjK.1 hStep]; rfl
          rw [hResolveEq]; exact h

end SeLe4n.Kernel.Architecture
