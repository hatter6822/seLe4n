-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.RefusalReads.Thread

/-!
# The address-space invocations' refusals, read in place

A refused address-space invocation is answered with the refusal its
specification would answer, read from the state before anything is written or
built, so the compiled arm never runs the specification to learn it.  The
unify's admitted predicate is exact, so its reader is total
(`RefusalCarrying.ofCheckedExact`).  The page-table install and removal and the
fresh frame map read their refusals as an `Option`, `none` exactly where their
checks pass (`…_of_refusalAt_none`), so a state neither admitted nor refused is
never reached (`RefusalCarrying.ofCheckedRefusing`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- The instruction-cache unify
-- ============================================================================

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The refusal a unify answers**: an ASID that resolves no root
(`asidNotBound`), or an address its root does not map (`translationFault`). -/
@[inline] def vspaceUnifyRefusalAt (st : SystemState) (asid : SeLe4n.ASID) : KernelError :=
  match Architecture.resolveAsidRoot st asid with
  | some _ => .translationFault
  | none => .asidNotBound

theorem vspaceUnifyInstructionPage_of_refused {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st : SystemState} (h : vspaceUnifyAdmittedAt st asid vaddr = false) :
    Architecture.vspaceUnifyInstructionPage asid vaddr st =
      .error (vspaceUnifyRefusalAt st asid) := by
  unfold vspaceUnifyAdmittedAt at h
  unfold Architecture.vspaceUnifyInstructionPage vspaceUnifyRefusalAt
  cases hR : Architecture.resolveAsidRoot st asid with
  | none => rfl
  | some p =>
    obtain ⟨rid, root⟩ := p
    simp only [hR] at h ⊢
    cases hL : VSpaceRoot.lookup root vaddr with
    | none => rfl
    | some q => simp [hL] at h

-- ============================================================================
-- The page-table install and removal
-- ============================================================================

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The refusal a page-table install answers**, in
`Architecture.pageTableMap`'s order; `none` where its checks pass. -/
@[inline] def pageTableMapRefusalAt (st : SystemState) (tableId rootId : SeLe4n.ObjId)
    (vaddr : SeLe4n.VAddr) : Option KernelError :=
  match st.getPageTable? tableId, st.getVSpaceRoot? rootId with
  | none, _ => some (.invalidCapability 0)
  | _, none => some (.invalidCapability Architecture.pageTableMapRootCapNumber)
  | some table, some root =>
    if table.installed then some (.invalidCapability 0)
    else if root.asid = SeLe4n.ASID.invalid then
      some (.invalidCapability Architecture.pageTableMapRootCapNumber)
    else if root.tableBase.isNone then some (.invalidArgument 0)
    else if !vaddr.isCanonical then some (.invalidArgument 0)
    else if (Architecture.resolveAsidRoot st root.asid).isNone then some .asidNotBound
    else if !Architecture.rootAsidLive st rootId root then
      some (.invalidCapability Architecture.pageTableMapRootCapNumber)
    else if !Architecture.pageTableAddressable vaddr then some .addressOutOfBounds
    else if (root.missingLevel? vaddr).isNone then some .targetSlotOccupied
    else none

/-- **The install's reader is exact**: where it finds no refusal, the install
is admitted. -/
theorem pageTableMapAdmitted_of_refusalAt_none {tableId rootId : SeLe4n.ObjId}
    {vaddr : SeLe4n.VAddr} {st : SystemState}
    (h : pageTableMapRefusalAt st tableId rootId vaddr = none) :
    pageTableMapAdmittedAt st tableId rootId vaddr = true := by
  unfold pageTableMapRefusalAt at h
  cases hT : st.getPageTable? tableId with
  | none => simp [hT] at h
  | some table =>
  cases hR : st.getVSpaceRoot? rootId with
  | none => simp [hT, hR] at h
  | some root =>
  simp only [hT, hR] at h
  unfold pageTableMapAdmittedAt pageTableRecordedAt
  simp only [hT, hR]
  split at h
  · cases h
  rename_i hI
  split at h
  · cases h
  rename_i hV
  split at h
  · cases h
  rename_i hB
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hL
  split at h
  · cases h
  rename_i hA
  split at h
  · cases h
  rename_i hM
  simp only [hI, Bool.not_false, Bool.true_and, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨decide_eq_true hV, by revert hB; cases root.tableBase <;> simp⟩, by simpa using hL⟩, by revert hM; cases root.missingLevel? vaddr <;> simp⟩,
    trivial⟩, by simpa using hA⟩

theorem pageTableMap_of_refusalAt {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr}
    {st : SystemState} {e : KernelError} (h : pageTableMapRefusalAt st tableId rootId vaddr = some e) :
    Architecture.pageTableMap tableId rootId vaddr st = .error e := by
  unfold pageTableMapRefusalAt at h
  unfold Architecture.pageTableMap
  cases hT : st.getPageTable? tableId with
  | none => simp only [hT, Option.some.injEq] at h ⊢; rw [h]
  | some table =>
    cases hR : st.getVSpaceRoot? rootId with
    | none => simp only [hT, hR, Option.some.injEq] at h ⊢; rw [h]
    | some root =>
      simp only [hT, hR] at h ⊢
      cases hM : root.missingLevel? vaddr with
      | none =>
        simp only [hM, Option.isNone_none] at h
        repeat' (split at h)
        all_goals simp_all
      | some level =>
        simp only [hM, Option.isNone_some] at h
        repeat' (split at h)
        all_goals simp_all

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The refusal a page-table removal answers**: a table that is not stored
(`invalidCapability 0`); every other removal succeeds in the specification. -/
@[inline] def pageTableUnmapRefusalAt (st : SystemState) (tableId : SeLe4n.ObjId) :
    Option KernelError :=
  match st.getPageTable? tableId with
  | none => some (.invalidCapability 0)
  | some _ => none

theorem pageTableUnmap_of_refusalAt {tableId : SeLe4n.ObjId} {st : SystemState}
    {e : KernelError} (h : pageTableUnmapRefusalAt st tableId = some e) :
    Architecture.pageTableUnmap tableId st = .error e := by
  unfold pageTableUnmapRefusalAt at h
  unfold Architecture.pageTableUnmap
  cases hT : st.getPageTable? tableId with
  | none => simp only [hT, Option.some.injEq] at h ⊢; rw [h]
  | some _ => simp [hT] at h

-- ============================================================================
-- The fresh frame map
-- ============================================================================

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
open Architecture.SyscallArgDecode in
/-- **The refusals a fresh frame map's checks answer past the frame's own**, in
`vspaceMapFromFrameCap`'s order, for an address whose walk the arm has found
complete or that lies outside the user window (the arm answers a walk that
stops short before this): the user window, the memory kind, the address bounds
and the frame's alignment, the ASID, W^X, the page alignment, and an address
already mapped; `none` where these checks pass. -/
@[inline] def vspaceMapFreshChecksRefusalAt (st : SystemState) (args : VSpaceMapArgs)
    (frame : FrameObject) : Option KernelError :=
  if !args.vaddr.inUserWindow then some .addressOutOfBounds
  else
  match validateVSpaceMapPermsForMemoryKind frame.base args.perms st.machine.memoryMap with
  | .error e => some e
  | .ok _ =>
    if !args.vaddr.isCanonical then some .addressOutOfBounds
    else if !(frame.base.toNat < 2 ^ st.machine.physicalAddressWidth) then
      some .addressOutOfBounds
    else if frame.base.toNat % Architecture.pageBytes != 0 then some .alignmentError
    else
      match Architecture.resolveAsidRoot st args.asid with
      | none => some .asidNotBound
      | some (_, root) =>
        if !args.perms.wxCompliant then some .policyDenied
        else if !Architecture.pageMappingAligned args.vaddr frame.base then some .alignmentError
        else if (root.mappings[args.vaddr]?).isSome then some .targetSlotOccupied
        else none

open Architecture.SyscallArgDecode in
-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The refusal a fresh frame map answers past the frame's own checks**: the
checks' refusals (`vspaceMapFreshChecksRefusalAt`), then a frame whose epoch
counter has no room left (`resourceExhausted`, the epoch tag's refusal,
`tagFrameMapping`); `none` where the map is admitted
(`vspaceMapAdmittedAt_of_freshRefusalAt_none`). -/
@[inline] def vspaceMapFreshRefusalAt (st : SystemState) (args : VSpaceMapArgs)
    (frame : FrameObject) : Option KernelError :=
  match vspaceMapFreshChecksRefusalAt st args frame with
  | some e => some e
  | none => if !mapEpochRoomFor frame.mapEpoch then some .resourceExhausted else none

open Architecture.SyscallArgDecode in
/-- What a fresh map's passed checks establish. -/
theorem vspaceMapFreshChecksRefusalAt_none {st : SystemState} {args : VSpaceMapArgs}
    {frame : FrameObject} (h : vspaceMapFreshChecksRefusalAt st args frame = none) :
    args.vaddr.inUserWindow = true ∧
    validateVSpaceMapPermsForMemoryKind frame.base args.perms st.machine.memoryMap =
      .ok args.perms ∧
    args.vaddr.isCanonical = true ∧
    frame.base.toNat < 2 ^ st.machine.physicalAddressWidth ∧
    frame.base.toNat % Architecture.pageBytes = 0 ∧
    args.perms.wxCompliant = true ∧
    Architecture.pageMappingAligned args.vaddr frame.base = true ∧
    ∃ rid root, Architecture.resolveAsidRoot st args.asid = some (rid, root) ∧
      root.mappings[args.vaddr]? = none := by
  unfold vspaceMapFreshChecksRefusalAt at h
  cases hW : args.vaddr.inUserWindow with
  | false => simp [hW] at h
  | true =>
  simp only [hW, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hK : validateVSpaceMapPermsForMemoryKind frame.base args.perms st.machine.memoryMap with
  | error e => simp [hK] at h
  | ok p =>
  have hp := validateVSpaceMapPermsForMemoryKind_ok_eq _ _ _ _ hK
  subst hp
  simp only [hK] at h
  cases hC : args.vaddr.isCanonical with
  | false => simp [hC] at h
  | true =>
  simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hB : frame.base.toNat < 2 ^ st.machine.physicalAddressWidth
  · simp only [hB, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hA : (frame.base.toNat % Architecture.pageBytes != 0) with
    | true => simp [hA] at h
    | false =>
    simp only [hA, Bool.false_eq_true, ↓reduceIte] at h
    cases hR : Architecture.resolveAsidRoot st args.asid with
    | none => simp [hR] at h
    | some pr =>
    obtain ⟨rid, root⟩ := pr
    simp only [hR] at h
    cases hX : args.perms.wxCompliant with
    | false => simp [hX] at h
    | true =>
    simp only [hX, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hG : Architecture.pageMappingAligned args.vaddr frame.base with
    | false => simp [hG] at h
    | true =>
    simp only [hG, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hMp : root.mappings[args.vaddr]? with
    | some q => simp [hMp] at h
    | none =>
    exact ⟨rfl, rfl, rfl, hB, by simpa using hA, rfl, rfl, rid, root, rfl, hMp⟩
  · simp [hB] at h

/-- A checked map the flush form refuses is refused by the per-core shootdown
form with the same refusal. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore_of_error {ec : Concurrency.CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {paddr : SeLe4n.PAddr}
    {perms : PagePermissions} {st : SystemState} {e : KernelError}
    (h : Architecture.vspaceMapPageCheckedWithFlushFromState asid vaddr paddr perms st = .error e) :
    Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec asid vaddr paddr perms st =
      .error e := by
  unfold Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore
    Architecture.vspaceMapPageCheckedWithShootdownFromState
  simp only [h]

open Architecture.SyscallArgDecode in
/-- A fresh map its checks refuse fails with `vspaceMapFreshChecksRefusalAt`'s
refusal, before any write. -/
theorem vspaceMapFromFrameCap_of_freshChecksRefusalAt {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {args : VSpaceMapArgs} {st : SystemState}
    {frameSlot : CSpaceAddr} {frameCap : Capability} {frame : FrameObject} {e : KernelError}
    (hRes : resolveVSpaceMapFrame tid args st = .ok (frameSlot, frameCap, frame))
    (hFA : frameMappingAdmissible frameCap frame args.perms = .ok ())
    (hLive : capabilityMappingLive st frameCap = false)
    (hReady : (args.vaddr.inUserWindow &&
      !Architecture.asidTranslationReady st args.asid args.vaddr) = false)
    (h : vspaceMapFreshChecksRefusalAt st args frame = some e) :
    vspaceMapFromFrameCap tid ec args st = .error e := by
  unfold vspaceMapFreshChecksRefusalAt at h
  unfold vspaceMapFromFrameCap
  simp only [hRes, hFA, hLive, Bool.false_eq_true, ↓reduceIte]
  cases hW : args.vaddr.inUserWindow with
  | false => simp only [hW, Bool.not_false, ↓reduceIte, Option.some.injEq] at h ⊢; rw [h]
  | true =>
    have hRd : Architecture.asidTranslationReady st args.asid args.vaddr = true := by
      simpa [hW] using hReady
    simp only [hW, hRd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hK : validateVSpaceMapPermsForMemoryKind frame.base args.perms st.machine.memoryMap with
    | error e' => simp only [hK, Option.some.injEq] at h ⊢; rw [h]
    | ok p =>
      have hp := validateVSpaceMapPermsForMemoryKind_ok_eq _ _ _ _ hK
      subst hp
      simp only [hK] at h ⊢
      suffices hF : Architecture.vspaceMapPageCheckedWithFlushFromState args.asid args.vaddr
          frame.base args.perms st = .error e by
        rw [vspaceMapPageCheckedWithShootdownFromStatePerCore_of_error hF]
      unfold Architecture.vspaceMapPageCheckedWithFlushFromState Architecture.vspaceMapPageWithFlush
        Architecture.vspaceMapPage
      cases hC : args.vaddr.isCanonical with
      | false => simp only [hC, Bool.not_false, ↓reduceIte, Option.some.injEq] at h ⊢; rw [h]
      | true =>
        simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hB : frame.base.toNat < 2 ^ st.machine.physicalAddressWidth
        · simp only [hB, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hA : (frame.base.toNat % Architecture.pageBytes != 0) with
          | true => simp only [hA, ↓reduceIte, Option.some.injEq] at h ⊢; rw [h]
          | false =>
            simp only [hA, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hR : Architecture.resolveAsidRoot st args.asid with
            | none => simp only [hR, Option.some.injEq] at h ⊢; rw [h]
            | some pr =>
              obtain ⟨rid, root⟩ := pr
              simp only [hR] at h ⊢
              cases hX : args.perms.wxCompliant with
              | false => simp only [hX, Bool.not_false, ↓reduceIte, Option.some.injEq] at h ⊢; rw [h]
              | true =>
                simp only [hX, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hG : Architecture.pageMappingAligned args.vaddr frame.base with
                | false =>
                  simp only [hG, Bool.not_false, ↓reduceIte, Option.some.injEq] at h ⊢; rw [h]
                | true =>
                  simp only [hG, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hMp : root.mappings[args.vaddr]? with
                  | none => simp [hMp] at h
                  | some q =>
                    simp only [hMp, Option.isSome_some, ↓reduceIte, Option.some.injEq] at h
                    have hNone : root.mapPage args.vaddr frame.base args.perms = none := by
                      unfold VSpaceRoot.mapPage; simp [hX, hMp]
                    simp only [hNone, h]
        · simp only [hB, decide_false, Bool.not_false, ↓reduceIte, Option.some.injEq] at h ⊢
          rw [h]

open Architecture.SyscallArgDecode in
/-- A fresh map `vspaceMapFreshRefusalAt` refuses fails with that refusal,
before any write: a check's refusal (`vspaceMapFromFrameCap_of_freshChecksRefusalAt`),
or the epoch tag's (`vspaceMapFromFrameCap_of_epochExhausted`). -/
theorem vspaceMapFromFrameCap_of_freshRefusalAt {tid : SeLe4n.ThreadId}
    {ec : Concurrency.CoreId} {args : VSpaceMapArgs} {st : SystemState}
    {frameSlot : CSpaceAddr} {frameCap : Capability} {frame : FrameObject} {e : KernelError}
    (hRes : resolveVSpaceMapFrame tid args st = .ok (frameSlot, frameCap, frame))
    (hFA : frameMappingAdmissible frameCap frame args.perms = .ok ())
    (hLive : capabilityMappingLive st frameCap = false)
    (hReady : (args.vaddr.inUserWindow &&
      !Architecture.asidTranslationReady st args.asid args.vaddr) = false)
    (h : vspaceMapFreshRefusalAt st args frame = some e) :
    vspaceMapFromFrameCap tid ec args st = .error e := by
  unfold vspaceMapFreshRefusalAt at h
  cases hC : vspaceMapFreshChecksRefusalAt st args frame with
  | some e' =>
    rw [hC] at h; cases h
    exact vspaceMapFromFrameCap_of_freshChecksRefusalAt hRes hFA hLive hReady hC
  | none =>
    rw [hC] at h
    cases hRm : mapEpochRoomFor frame.mapEpoch with
    | true => simp [hRm] at h
    | false =>
    simp only [hRm, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
    subst h
    obtain ⟨hW, hV, hCan, hB, hPg, hWx, hAl, rid, root, hRA, hFresh⟩ :=
      vspaceMapFreshChecksRefusalAt_none hC
    have hRd : Architecture.asidTranslationReady st args.asid args.vaddr = true := by
      simpa [hW] using hReady
    exact vspaceMapFromFrameCap_of_epochExhausted tid ec args st frameSlot frameCap frame rid root
      hRes hFA hW hLive hRd hV hCan hB hPg hWx hAl hRA hFresh hRm

open Architecture.SyscallArgDecode in
/-- **The fresh map's reader is exact**: past the arm's earlier checks (the
frame's own, the live record, a walk that stops short) and the operand
resolution naming `rootId` as the root `args.asid` resolves to, a state the
reader reads no refusal from is admitted. -/
theorem vspaceMapAdmittedAt_of_freshRefusalAt_none {st : SystemState} {args : VSpaceMapArgs}
    {frameCap : Capability} {frame : FrameObject} {rootId : SeLe4n.ObjId} {r : VSpaceRoot}
    (hFA : frameMappingAdmissible frameCap frame args.perms = .ok ())
    (hLive : capabilityMappingLive st frameCap = false)
    (hReady : (args.vaddr.inUserWindow &&
      !Architecture.asidTranslationReady st args.asid args.vaddr) = false)
    (hResRoot : Architecture.resolveAsidRoot st args.asid = some (rootId, r))
    (h : vspaceMapFreshRefusalAt st args frame = none) :
    vspaceMapAdmittedAt st args frameCap frame rootId = true := by
  unfold vspaceMapFreshRefusalAt at h
  cases hC : vspaceMapFreshChecksRefusalAt st args frame with
  | some e' => rw [hC] at h; cases h
  | none =>
  rw [hC] at h
  have hRm : mapEpochRoomFor frame.mapEpoch = true := by
    cases hRm : mapEpochRoomFor frame.mapEpoch with
    | true => rfl
    | false => simp [hRm] at h
  obtain ⟨hW, hV, hCan, hB, hPg, hWx, hAl, rid, root, hRA, hFresh⟩ :=
    vspaceMapFreshChecksRefusalAt_none hC
  rw [hResRoot] at hRA
  simp only [Option.some.injEq, Prod.mk.injEq] at hRA
  obtain ⟨hE1, hE2⟩ := hRA
  rw [← hE2] at hFresh
  have hRd : Architecture.asidTranslationReady st args.asid args.vaddr = true := by
    simpa [hW] using hReady
  obtain ⟨hLk, hR, hAs⟩ := Architecture.resolveAsidRoot_some_implies_obj st args.asid rootId r hResRoot
  have hVa := Architecture.resolveAsidRoot_some_ne_invalid hResRoot
  have hGR : st.getVSpaceRoot? rootId = some r :=
    (SystemState.getVSpaceRoot?_eq_some_iff st rootId r).2 hR
  unfold vspaceMapAdmittedAt
  simp only [hFA, hW, hLive, hRd, hV, hCan, hB, hPg, hWx, hAl, hGR, hAs, hFresh, hRm,
    SystemState.asidHolds_of_asidLookup hLk]
  simp [hVa]

end SeLe4n.Kernel
