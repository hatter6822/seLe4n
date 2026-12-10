-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.VSpaceUnmapPerform
import SeLe4n.Model.TableReferences
import SeLe4n.Kernel.SchedContext.Invariant.BindingLabels

/-!
# Page teardown — removing a list of mappings through the verified unmap

**WS-BP BP7.1 (`v0.36.7`).**  Destroying a frame capability removes the
mapping that capability made, and destroying a page table's last capability the
mappings it held (`cspaceDeleteSlotFinalising`, `cspaceRevokeCdtFinalising`) —
seL4's `finaliseCap` → `unmapPage`.  The removal is a list of `MappedPage`s, each removed
through the one verified unmap the `.vspaceUnmap` arm runs
(`vspaceUnmapPageWithShootdownAndIcacheBroadcast` — the page-table erase, the
local flush, the `.vae1` shootdown round, the initiator's own per-core drain and
the instruction-cache broadcast for an executable page), so the TLB and cache
discipline a single unmap owes is owed — and paid — per page.

## Only a live translation is removed

A page is removed only while its address space still maps the address to *that*
physical page (`mappedPageLive`).  A frame capability's record can go stale — the
address space unmapped the address through its own capability, or was destroyed
and its ASID reused — and a stale record must remove nothing that is not its
own: the check compares the physical page, as seL4's `unmapPage` compares the
PTE's frame address before it clears it.  The same check makes a repeated entry
harmless, which two records of one mapping would otherwise make fatal.

## The result is a theorem

The pass never refuses (`unmapLivePages_eq_ok_state`), and on a well-formed
state — every mapping table well formed, every root resolved by its own ASID
(`teardownWellFormed`) — no listed page is live after it
(`unmapLivePagesState_clears`, in `PageTeardownClears`).  Before `v0.36.110`
the callers decided that result afterwards and refused if it failed.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- §1  Live pages, and the teardown
-- ============================================================================

/-- **Is this page still mapped where it says?**  The address space the ASID
resolves to maps the virtual address, the translation names this physical page,
and — for a page a capability's record names — the address space's entry
carries the record's mapping epoch (`VSpaceRoot.mappingEpochs`).

The epoch clause is what makes a record identify *its own* mapping (PR #904
review, `v0.36.41`).  Without it, a record gone stale matched any later
translation of the same frame at the same address: an address space destroyed
when its last capability is deleted releases its ASID, a later carve may be handed that ASID,
and another capability to the frame may map it there — deleting the stale
capability then removed a mapping it never made.  The same held inside one
address space after an unmap through the address-space capability.  A page read
off an address space itself (`epoch = none`) is removed whatever made it. -/
def mappedPageLive (st : SystemState) (p : MappedPage) : Bool :=
  match Architecture.resolveAsidRoot st p.asid with
  | some (_, root) =>
    ((root.lookup p.vaddr).map Prod.fst) == some p.paddr &&
      match p.epoch with
      | none => true
      | some e => root.mappingEpochs[p.vaddr]? == some e
  | none => false

/-- WS-ZA ZA5.4: **`mappedPageLive` on a page's words**, for a page a
capability's record names (`epoch = some e`): the ASID's root, its entry at the
address and its epoch at the address are matched where they are read, so no
`MappedPage`, pair or `Option` is built (`mappedPageLive_eq_words`). -/
@[inline] def mappedPageLiveWords (st : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (epoch : Nat) : Bool :=
  match Architecture.resolveAsidRoot st asid with
  | some (_, root) =>
    (match root.mappings.getEntry? vaddr with
     | some e => e.value.1 == paddr
     | none => false) &&
      match root.mappingEpochs.getEntry? vaddr with
      | some e => e.value == epoch
      | none => false
  | none => false

theorem mappedPageLive_eq_words (st : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (epoch : Nat) :
    mappedPageLive st { asid := asid, vaddr := vaddr, paddr := paddr, epoch := some epoch } =
      mappedPageLiveWords st asid vaddr paddr epoch := by
  unfold mappedPageLive mappedPageLiveWords
  cases Architecture.resolveAsidRoot st asid with
  | none => rfl
  | some pr =>
    obtain ⟨_, root⟩ := pr
    dsimp only
    have h1 : root.lookup vaddr = (root.mappings.getEntry? vaddr).map (·.value) := by
      show root.mappings.get? vaddr = _
      rw [SeLe4n.Kernel.RobinHood.RHTable.get?_eq_getEntry?_map]
    have h2 : root.mappingEpochs[vaddr]? = (root.mappingEpochs.getEntry? vaddr).map (·.value) := by
      show root.mappingEpochs.get? vaddr = _
      rw [SeLe4n.Kernel.RobinHood.RHTable.get?_eq_getEntry?_map]
    rw [h1, h2]
    cases root.mappings.getEntry? vaddr <;> cases root.mappingEpochs.getEntry? vaddr <;> rfl

/-- WS-SX SX53.3 part 3.1 (D101): **the bound every mapping epoch stays below**:
a table entry's second word holds the epoch in 64 bits, so a frame's counter
never reaches `2^64`. -/
noncomputable def frameMapEpochBound : Nat := 2 ^ 64

/-- WS-SX SX53.3 part 3.1 (D101): **whether a frame whose counter is `n` can
hand out one more epoch**: the counter it advances to, `n + 1`, stays below
`frameMapEpochBound`.  Decided by a shift, so the compiled check holds no
constant past a machine word (`mapEpochRoomFor_iff`). -/
@[inline] def mapEpochRoomFor (n : Nat) : Bool := (n + 1) >>> 64 == 0

theorem mapEpochRoomFor_iff (n : Nat) :
    mapEpochRoomFor n = true ↔ n + 1 < frameMapEpochBound := by
  unfold mapEpochRoomFor frameMapEpochBound
  rw [beq_iff_eq, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  constructor
  · intro h; rcases h with h | h
    · exact absurd h (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos 64))
    · exact h
  · exact Or.inr

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **PR #904 review (`v0.36.41`): give a capability's new mapping its epoch.**
The frame's current `mapEpoch` is written beside the translation in the address
space the ASID resolves to (`VSpaceRoot.mappingEpochs`), the frame's counter
advances, and the epoch is returned for the capability's record.  Run by
`.vspaceMap` right after the translation is installed, so the address space
resolves (a failure is `.illegalState`, never a partial tag).

WS-SX SX43 (D72): the same frame write sets the frame's sticky mode from the
mapping's rights (`FrameObject.withMappingMode`), so the frame lock the counter already
takes covers it.

WS-SX SX53.3 part 3.1 (D101): a frame whose counter would reach
`frameMapEpochBound` (`2^64`) hands out no epoch: the map is refused with
`resourceExhausted`, before either store, so every epoch handed out and every
counter fits the 64-bit word a table entry holds it in
(`tagFrameMapping_epoch_lt`), and a record's epoch never equals, as a word, the
epoch of a later mapping of its frame (`tagFrameMapping_word_fresh`).  The check
runs after every refusal seL4 makes (the map's checks run before the tag), so
whenever the bound is not hit the answer is seL4's.  The branch is unreachable
in practice: each map advances the counter by one, so reaching it takes `2^64`
maps of one frame, more than five centuries at one map per nanosecond.

WS-SX SX53.3 part 3.5.4: the root's store is followed by the write of the
page's leaf entry in place, its descriptor as the map wrote it and the epoch in
its second word, the word seL4's PTE does not have (a seLe4n hardening beyond
seL4): what the leaf clause reads (`VSpaceRoot.leavesAgree`). -/
def tagFrameMapping (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (frameId : SeLe4n.ObjId) (perms : PagePermissions) : Kernel Nat :=
  fun st =>
    match st.getFrame? frameId, Architecture.resolveAsidRoot st asid with
    | some f, some (rootId, root) =>
      if !mapEpochRoomFor f.mapEpoch then .error .resourceExhausted
      else
      match Architecture.storeThenWriteEntry rootId
          (.vspaceRoot { root with mappingEpochs := root.mappingEpochs.insert vaddr f.mapEpoch })
          rootId 4 (Architecture.leafEntryIndex vaddr)
          (Architecture.mappingDescriptorWord root vaddr) f.mapEpoch.toUInt64 st with
      | .error e => .error e
      | .ok ((), st1) =>
        match storeObject frameId (.frame { f with mapEpoch := f.mapEpoch + 1, writeMode := f.writeMode || perms.write, executeMode := f.executeMode || perms.execute }) st1 with
        | .error e => .error e
        | .ok ((), st2) => .ok (f.mapEpoch, st2)
    | _, _ => .error .illegalState

/-- **The tag, decomposed**: the frame and the address space resolved, the epoch
handed back is the frame's counter before the step, and the step is the root's
store, the write of the page's leaf entry (its descriptor and the epoch) and the
frame's store, in that order. -/
theorem tagFrameMapping_ok (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (frameId : SeLe4n.ObjId) {perms : PagePermissions} (st st' : SystemState) (e : Nat)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) :
    ∃ (f : FrameObject) (rootId : SeLe4n.ObjId) (root : VSpaceRoot) (st1 stW : SystemState),
      st.getFrame? frameId = some f ∧
      Architecture.resolveAsidRoot st asid = some (rootId, root) ∧
      e = f.mapEpoch ∧
      storeObject rootId
        (.vspaceRoot { root with mappingEpochs := root.mappingEpochs.insert vaddr f.mapEpoch })
        st = .ok ((), st1) ∧
      Architecture.writeSlotEntry rootId 4 (Architecture.leafEntryIndex vaddr)
        (Architecture.mappingDescriptorWord root vaddr) f.mapEpoch.toUInt64 st1 = .ok ((), stW) ∧
      storeObject frameId (.frame { f with mapEpoch := f.mapEpoch + 1, writeMode := f.writeMode || perms.write, executeMode := f.executeMode || perms.execute }) stW
        = .ok ((), st') := by
  unfold tagFrameMapping at h
  cases hF : st.getFrame? frameId with
  | none => rw [hF] at h; cases h
  | some f =>
    cases hR : Architecture.resolveAsidRoot st asid with
    | none => rw [hF, hR] at h; cases h
    | some pr =>
      obtain ⟨rootId, root⟩ := pr
      rw [hF, hR] at h
      simp only at h
      cases hRoom : mapEpochRoomFor f.mapEpoch with
      | false => simp [hRoom] at h
      | true =>
      simp only [hRoom, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : Architecture.storeThenWriteEntry rootId
          (.vspaceRoot { root with mappingEpochs := root.mappingEpochs.insert vaddr f.mapEpoch })
          rootId 4 (Architecture.leafEntryIndex vaddr)
          (Architecture.mappingDescriptorWord root vaddr) f.mapEpoch.toUInt64 st with
      | error err => rw [h1] at h; cases h
      | ok p1 =>
        obtain ⟨u, stW⟩ := p1; cases u
        rw [h1] at h
        simp only at h
        obtain ⟨st1, hS, hW⟩ := Architecture.storeThenWriteEntry_ok h1
        cases h2 : storeObject frameId (.frame { f with mapEpoch := f.mapEpoch + 1, writeMode := f.writeMode || perms.write, executeMode := f.executeMode || perms.execute }) stW with
        | error err => rw [h2] at h; cases h
        | ok p2 =>
          obtain ⟨u, st2⟩ := p2; cases u
          rw [h2] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨f, rootId, root, st1, stW, rfl, rfl, rfl, hS, hW, h2⟩

/-- WS-SX SX53.3 part 3.1 (D101): **a tag that succeeds had room**: the frame
it read could advance its counter, which `tagFrameMapping` checks before
either store. -/
theorem tagFrameMapping_room (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (frameId : SeLe4n.ObjId) {perms : PagePermissions} (st st' : SystemState) (e : Nat)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) :
    ∃ f, st.getFrame? frameId = some f ∧ e = f.mapEpoch ∧ mapEpochRoomFor f.mapEpoch = true := by
  obtain ⟨f, _, _, _, _, hF, hR, he, -, -, -⟩ := tagFrameMapping_ok asid vaddr frameId st st' e h
  refine ⟨f, hF, he, ?_⟩
  cases hRoom : mapEpochRoomFor f.mapEpoch with
  | true => rfl
  | false =>
    unfold tagFrameMapping at h
    rw [hF, hR] at h
    simp [hRoom] at h

/-- WS-SX SX53.3 part 3.1 (D101): **every epoch a tag hands out, and every
counter it leaves, is below `2^64`**: the epoch stored beside the translation
and on the capability's record is the frame's counter before the step, and the
counter after it is one more, both below `frameMapEpochBound`, so each fits
the 64-bit word that holds it. -/
theorem tagFrameMapping_epoch_lt (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (frameId : SeLe4n.ObjId) {perms : PagePermissions} (st st' : SystemState) (e : Nat)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) :
    e < frameMapEpochBound ∧ e + 1 < frameMapEpochBound := by
  obtain ⟨f, -, rfl, hRoom⟩ := tagFrameMapping_room asid vaddr frameId st st' e h
  have hLt := (mapEpochRoomFor_iff f.mapEpoch).1 hRoom
  exact ⟨Nat.lt_of_succ_lt hLt, hLt⟩

/-- WS-SX SX53.3 part 3.1 (D101): **a stale record never reads as the new
mapping**: an epoch the frame handed out before (any `e0` below the counter
the tag read) and the epoch the tag hands out differ as 64-bit words, the form
a table entry holds them in.  This is what the refusal at `2^64` buys: past the
bound the counter would wrap, and the record of a mapping long gone would
match a live one. -/
theorem tagFrameMapping_word_fresh (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (frameId : SeLe4n.ObjId) {perms : PagePermissions} (st st' : SystemState) (e : Nat)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st'))
    {e0 : Nat} (h0 : e0 < e) :
    e0 % frameMapEpochBound ≠ e % frameMapEpochBound := by
  have hE := (tagFrameMapping_epoch_lt asid vaddr frameId st st' e h).1
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h0 hE), Nat.mod_eq_of_lt hE]
  exact Nat.ne_of_lt h0

/-- The tag writes neither the scheduler nor the machine — two object stores
and a leaf entry's write. -/
theorem tagFrameMapping_scheduler_machine (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (frameId : SeLe4n.ObjId) {perms : PagePermissions} (st st' : SystemState) (e : Nat)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) :
    st'.scheduler = st.scheduler ∧ st'.machine = st.machine := by
  obtain ⟨_, _, _, st1, stW, -, -, -, h1, hW, h2⟩ := tagFrameMapping_ok asid vaddr frameId st st' e h
  exact ⟨by rw [storeObject_scheduler_eq stW st' _ _ h2, Architecture.writeSlotEntry_scheduler hW,
      storeObject_scheduler_eq st st1 _ _ h1],
    by rw [storeObject_machine_eq stW st' _ _ h2, Architecture.writeSlotEntry_machine hW,
      storeObject_machine_eq st st1 _ _ h1]⟩

/-- **The tag's three writes, with what each one reads**: the root resolved
and the frame are objects of the state, the root's store and the leaf entry's
write keep the object table well formed, and the frame is still there for its
own store (the entry write stores a page table alone). -/
theorem tagFrameMapping_ok_objects (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (frameId : SeLe4n.ObjId) {perms : PagePermissions} {st st' : SystemState} {e : Nat}
    (hObjInv : st.objects.invExt)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) :
    ∃ (f : FrameObject) (rootId : SeLe4n.ObjId) (root : VSpaceRoot) (st1 stW : SystemState),
      Architecture.resolveAsidRoot st asid = some (rootId, root) ∧
      st.objects[rootId]? = some (.vspaceRoot root) ∧
      st.objects[frameId]? = some (.frame f) ∧ frameId ≠ rootId ∧ e = f.mapEpoch ∧
      storeObject rootId
        (.vspaceRoot { root with mappingEpochs := root.mappingEpochs.insert vaddr f.mapEpoch })
        st = .ok ((), st1) ∧
      Architecture.writeSlotEntry rootId 4 (Architecture.leafEntryIndex vaddr)
        (Architecture.mappingDescriptorWord root vaddr) f.mapEpoch.toUInt64 st1 = .ok ((), stW) ∧
      storeObject frameId (.frame { f with mapEpoch := f.mapEpoch + 1, writeMode := f.writeMode || perms.write, executeMode := f.executeMode || perms.execute }) stW
        = .ok ((), st') ∧
      st1.objects.invExt ∧ stW.objects.invExt ∧ stW.objects[frameId]? = some (.frame f) := by
  obtain ⟨f, rootId, root, st1, stW, hF, hR, he, h1, hW, h2⟩ :=
    tagFrameMapping_ok asid vaddr frameId st st' e h
  have hRootPre := (Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hR).2.1
  have hFramePre := (SystemState.getFrame?_eq_some_iff st frameId f).mp hF
  have hNe : frameId ≠ rootId := by
    intro hEq; rw [hEq, hRootPre] at hFramePre; cases hFramePre
  have hInv1 := storeObject_preserves_objects_invExt st st1 _ _ hObjInv h1
  have hFrame1 : st1.objects[frameId]? = some (.frame f) := by
    rw [storeObject_objects_ne st st1 _ _ _ hNe hObjInv h1]; exact hFramePre
  refine ⟨f, rootId, root, st1, stW, hR, hRootPre, hFramePre, hNe, he, h1, hW, h2, hInv1,
    Architecture.writeSlotEntry_preserves_objects_invExt hInv1 hW, ?_⟩
  rw [Architecture.writeSlotEntry_deep_eq_of_not_table (by decide) hInv1 hW
    (fun t e => by rw [hFrame1] at e; cases e)]
  exact hFrame1

/-- **Remove each listed page that is still live**, in order, through the
verified unmap, stopping at the first failure.  A page no longer live is
skipped. -/
noncomputable def unmapLivePages (executingCore : Concurrency.CoreId) :
    List MappedPage → Kernel Unit
  | [] => fun st => .ok ((), st)
  | p :: rest => fun st =>
      if mappedPageLive st p then
        match Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast
            executingCore p.asid p.vaddr st with
        | .error e => .error e
        | .ok ((), st1) => unmapLivePages executingCore rest st1
      else unmapLivePages executingCore rest st

/-- **The state a store leaves.**  `storeObject` never refuses
(`storeObject_isOk`), so a step that cannot fail reads its state off it. -/
@[inline] def storeObjectState (id : SeLe4n.ObjId) (obj : KernelObject) (st : SystemState) :
    SystemState :=
  match storeObject id obj st with
  | .ok ((), st') => st'
  | .error _ => st

theorem storeObject_eq_storeObjectState (id : SeLe4n.ObjId) (obj : KernelObject)
    (st : SystemState) : storeObject id obj st = .ok ((), storeObjectState id obj st) := rfl

/-- WS-ZA ZA5.3: **one page's unmap, as a step that cannot fail.**  The ASID's
root and the root without the page are read before any write; when either is
missing the page is not mapped and the state is left as it is.  Otherwise it is
`vspaceUnmapPageWithShootdownAndIcacheBroadcast` written out: the root stored
without the page, its leaf entry written invalid (WS-SX SX53.3 part 3.5.2), the local flush, the shootdown round, the initiator's drain,
and the instruction-cache broadcast the mapping owes
(`vspaceUnmap_eq_unmapPageState`). -/
def unmapPageState (executingCore : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (st : SystemState) : SystemState :=
  match Architecture.resolveAsidRoot st asid with
  | none => st
  | some (rootId, root) =>
    match root.unmapPage vaddr with
    | none => st
    | some root' =>
      let op? := Architecture.unmapIcacheOperand st asid vaddr
      let st1 := storeObjectState rootId (.vspaceRoot root')
        (Architecture.recordPhysicalWrites st (Architecture.mappingStore? st root' vaddr).toList)
      let st1 := Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr) 0 0 st1
      let inv := Architecture.encodePageInvalidation asid vaddr
      let st2 := Architecture.drainInitiatorPerCoreView
        (Architecture.tlbShootdownBroadcastCoalescing
          { st1 with tlb := adapterFlushTlbByVAddr st1.tlb asid vaddr } executingCore
          (Architecture.shootdownTargets executingCore) inv) executingCore [inv]
      match op? with
      | none => st2
      | some op =>
        Architecture.recordIcacheMaintenance
          (Architecture.icInvalidateBroadcast st2 Architecture.icBroadcastReach op) op

/-- The unmap the teardown runs succeeds as `unmapPageState` wherever the ASID
resolves and its root maps the address. -/
theorem vspaceUnmap_eq_unmapPageState (ec : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (st : SystemState) (rootId : SeLe4n.ObjId) (root root' : VSpaceRoot)
    (hR : Architecture.resolveAsidRoot st asid = some (rootId, root))
    (hU : root.unmapPage vaddr = some root') :
    Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st =
      .ok ((), unmapPageState ec asid vaddr st) := by
  unfold Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast
    Architecture.withIcacheBroadcast Architecture.vspaceUnmapPageWithShootdownPerCore
    Architecture.vspaceUnmapPageWithShootdown Architecture.vspaceUnmapPageWithFlush
    Architecture.vspaceUnmapPage Architecture.withShootdownRound unmapPageState
  rw [hR]
  simp only [hU, Architecture.storeThenWriteEntry_of_store (storeObject_eq_storeObjectState _ _ _)]
  cases Architecture.unmapIcacheOperand st asid vaddr <;> rfl

/-- WS-ZA ZA5.4: **the teardown's unmap, in place where it is admitted** — the
unmap's checks (`vspaceUnmapAdmittedAt`) on the root the ASID resolves to, then
its writes in the root's slot (`vspaceUnmapPerformAt`); any other state runs
`unmapPageState`.  `unmapPageState_eq_inPlace` is the equality, so a revoke or
delete that destroys a mapped frame no longer copies the root to erase it. -/
def unmapPageStateInPlace (executingCore : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (st : SystemState) : SystemState :=
  match Architecture.resolveAsidRoot st asid with
  | none => st
  | some (rootId, _) =>
    if vspaceUnmapAdmittedAt st asid vaddr rootId then
      vspaceUnmapPerformAt executingCore asid vaddr rootId st
    else unmapPageState executingCore asid vaddr st

@[csimp] theorem unmapPageState_eq_inPlace : @unmapPageState = @unmapPageStateInPlace := by
  funext ec asid vaddr st
  unfold unmapPageStateInPlace
  cases hR : Architecture.resolveAsidRoot st asid with
  | none => unfold unmapPageState; rw [hR]
  | some p =>
    obtain ⟨rootId, root⟩ := p
    dsimp only
    split
    · next hA =>
      have hA' := hA
      unfold vspaceUnmapAdmittedAt at hA'
      obtain ⟨-, hObj, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hR
      have hGR : st.getVSpaceRoot? rootId = some root := by
        simp only [SystemState.getVSpaceRoot?, hObj]
      simp only [hGR, Bool.and_eq_true, Option.isSome_iff_exists] at hA'
      obtain ⟨⟨-, e, hE⟩, -⟩ := hA'
      have hU : root.unmapPage vaddr =
          some { root with mappings := root.mappings.erase vaddr,
                           mappingEpochs := root.mappingEpochs.erase vaddr } := by
        unfold VSpaceRoot.unmapPage; rw [hE]
      have h1 := vspaceUnmap_eq_unmapPageState ec asid vaddr st rootId root _ hR hU
      rw [vspaceUnmapPageWithShootdownAndIcacheBroadcast_of_admitted ec asid vaddr rootId st hA] at h1
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h1
      exact h1.symm
    · rfl

/-- **Is the page mapped?**  A live page's ASID resolves and its root maps the
address, so its unmap succeeds. -/
theorem mappedPageLive_unmapPage {st : SystemState} {p : MappedPage}
    (h : mappedPageLive st p = true) :
    ∃ rootId root root', Architecture.resolveAsidRoot st p.asid = some (rootId, root) ∧
      root.unmapPage p.vaddr = some root' := by
  unfold mappedPageLive at h
  cases hR : Architecture.resolveAsidRoot st p.asid with
  | none => rw [hR] at h; cases h
  | some pr =>
    obtain ⟨rootId, root⟩ := pr
    rw [hR] at h
    simp only at h
    cases hL : root.mappings[p.vaddr]? with
    | none =>
      have hN : root.lookup p.vaddr = none := hL
      rw [hN] at h
      simp at h
    | some e =>
      exact ⟨rootId, root, { root with mappings := root.mappings.erase p.vaddr,
                                       mappingEpochs := root.mappingEpochs.erase p.vaddr }, rfl,
        by simp [VSpaceRoot.unmapPage, hL]⟩

/-- WS-ZA ZA5.3: **the teardown, as a step that cannot fail**: each listed page
still live is unmapped (`unmapPageState`), in order; the compiled
`unmapLivePages` (`unmapLivePages_eq_impl`). -/
def unmapLivePagesState (executingCore : Concurrency.CoreId) :
    List MappedPage → SystemState → SystemState
  | [], st => st
  | p :: rest, st =>
      if mappedPageLive st p then
        unmapLivePagesState executingCore rest (unmapPageState executingCore p.asid p.vaddr st)
      else unmapLivePagesState executingCore rest st

theorem unmapLivePages_eq_ok_state (ec : Concurrency.CoreId) :
    ∀ (ps : List MappedPage) (st : SystemState),
      unmapLivePages ec ps st = .ok ((), unmapLivePagesState ec ps st)
  | [], _ => rfl
  | p :: rest, st => by
    unfold unmapLivePages unmapLivePagesState
    split
    · next hL =>
      obtain ⟨rootId, root, root', hR, hU⟩ := mappedPageLive_unmapPage hL
      rw [vspaceUnmap_eq_unmapPageState ec p.asid p.vaddr st rootId root root' hR hU]
      exact unmapLivePages_eq_ok_state ec rest _
    · exact unmapLivePages_eq_ok_state ec rest st

/-- The teardown never refuses: compiled, it is `unmapLivePagesState`. -/
@[inline] def unmapLivePagesImpl (executingCore : Concurrency.CoreId) (ps : List MappedPage) :
    Kernel Unit :=
  fun st => .ok ((), unmapLivePagesState executingCore ps st)

@[csimp] theorem unmapLivePages_eq_impl : @unmapLivePages = @unmapLivePagesImpl := by
  funext ec ps st
  exact unmapLivePages_eq_ok_state ec ps st

-- ============================================================================
-- §2  Frames: what a teardown can change
-- ============================================================================

/-- A table rewritten twice with its entries alone changed is rewritten once
so. -/
theorem pageTable_entriesOnly_trans {t1 t2 t3 : PageTableObject}
    (hFirst : { t2 with entries := t1.entries } = t1) (hSecond : { t3 with entries := t2.entries } = t2) :
    { t3 with entries := t1.entries } = t1 := by
  cases t1; cases t2; cases t3
  simp only [PageTableObject.mk.injEq] at hFirst hSecond ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hFirst
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := hSecond
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, trivial⟩

/-- **A write that touches address translation objects only**: at every key
the object is unchanged, a VSpace root on both sides, or a page table on both
sides with its entries alone changed.  What the table detach does — its root
stores and its parent-entry writes — and what every frame step does: the root
stored and (WS-SX SX53.3 part 3.5.2) the page's leaf entry written, so what one
unmap does, and so what the whole unmap pass does. -/
def vspaceObjectOnlyWrite (st st' : SystemState) : Prop :=
  ∀ oid : SeLe4n.ObjId, st'.objects[oid]? = st.objects[oid]? ∨
    ((∃ r, st.objects[oid]? = some (.vspaceRoot r)) ∧
     (∃ r', st'.objects[oid]? = some (.vspaceRoot r'))) ∨
    (∃ t t', st.objects[oid]? = some (.pageTable t) ∧ st'.objects[oid]? = some (.pageTable t') ∧
      { t' with entries := t.entries } = t)

namespace vspaceObjectOnlyWrite

theorem refl (st : SystemState) : vspaceObjectOnlyWrite st st := fun _ => Or.inl rfl

theorem trans {s1 s2 s3 : SystemState} (hFirst : vspaceObjectOnlyWrite s1 s2)
    (hSecond : vspaceObjectOnlyWrite s2 s3) : vspaceObjectOnlyWrite s1 s3 := by
  intro oid
  rcases hFirst oid with eFirst | ⟨r1, ⟨r2, h2⟩⟩ | ⟨t1, t2, h1, h2, qFirst⟩ <;>
    rcases hSecond oid with eSecond | ⟨⟨r2', h2'⟩, r3⟩ | ⟨u2, u3, g2, g3, qSecond⟩
  · exact Or.inl (eSecond.trans eFirst)
  · exact Or.inr (Or.inl ⟨⟨r2', by rw [← eFirst]; exact h2'⟩, r3⟩)
  · exact Or.inr (Or.inr ⟨u2, u3, by rw [← eFirst]; exact g2, g3, qSecond⟩)
  · exact Or.inr (Or.inl ⟨r1, ⟨r2, by rw [eSecond]; exact h2⟩⟩)
  · exact Or.inr (Or.inl ⟨r1, r3⟩)
  · rw [h2] at g2; cases g2
  · exact Or.inr (Or.inr ⟨t1, t2, h1, by rw [eSecond]; exact h2, qFirst⟩)
  · rw [h2] at h2'; cases h2'
  · rw [h2] at g2; cases g2
    exact Or.inr (Or.inr ⟨t1, u3, h1, g3, pageTable_entriesOnly_trans qFirst qSecond⟩)

/-- A table after an address-translation-only write was a table before, with
its entries alone changed. -/
theorem pageTable_back {st st' : SystemState} (h : vspaceObjectOnlyWrite st st')
    {oid : SeLe4n.ObjId} {t' : PageTableObject} (ht : st'.objects[oid]? = some (.pageTable t')) :
    ∃ t, st.objects[oid]? = some (.pageTable t) ∧ { t' with entries := t.entries } = t := by
  rcases h oid with e | ⟨-, ⟨r, hr⟩⟩ | ⟨t, t2, h1, h2, hq⟩
  · exact ⟨t', by rw [← e]; exact ht, by cases t'; rfl⟩
  · rw [ht] at hr; cases hr
  · rw [ht] at h2; cases h2; exact ⟨t, h1, hq⟩

/-- A key holding neither a VSpace root nor a page table after an
address-translation-only write is unchanged. -/
theorem eq_of_not_translation' {st st' : SystemState} (h : vspaceObjectOnlyWrite st st')
    {oid : SeLe4n.ObjId} (hNotRoot : ∀ r, st'.objects[oid]? ≠ some (.vspaceRoot r))
    (hNotTable : ∀ t, st'.objects[oid]? ≠ some (.pageTable t)) :
    st'.objects[oid]? = st.objects[oid]? := by
  rcases h oid with e | ⟨-, ⟨r, hr⟩⟩ | ⟨_, t', -, ht', -⟩
  · exact e
  · exact absurd hr (hNotRoot r)
  · exact absurd ht' (hNotTable t')

/-- An address-translation-only write keeps every pool object. -/
theorem asidPoolAt? {st st' : SystemState} (h : vspaceObjectOnlyWrite st st')
    (oid : SeLe4n.ObjId) : st'.asidPoolAt? oid = st.asidPoolAt? oid := by
  unfold SystemState.asidPoolAt?
  rcases h oid with e | ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩ | ⟨_, _, h1, h2, -⟩
  · rw [e]
  · rw [hr, hr']
  · rw [h1, h2]

/-- ...so, keeping the table, it keeps the pool view. -/
theorem asidPoolView {st st' : SystemState} (h : vspaceObjectOnlyWrite st st')
    (hT : st'.asidPools = st.asidPools) : st'.asidPoolView = st.asidPoolView :=
  SystemState.asidPoolView_congr hT h.asidPoolAt?


/-- **An address-translation-only write keeps every slot's binding words** (WS-SX
SX15.1): a VSpace root and a page table hold none. -/
theorem objBindingWords {st st' : SystemState} (h : vspaceObjectOnlyWrite st st')
    (oid : SeLe4n.ObjId) : objBindingWords st'.objects[oid]? = objBindingWords st.objects[oid]? := by
  rcases h oid with e | ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ | ⟨_, _, h1, h2, -⟩
  · rw [e]
  · rw [h1, h2]; rfl
  · rw [h1, h2]; rfl

end vspaceObjectOnlyWrite

/-- **The parent-entry write touches address translation objects only**: a root
with its top level alone changed, or a table with its entries alone changed. -/
theorem writeSlotEntry_vspaceObjectOnlyWrite {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st')) :
    vspaceObjectOnlyWrite st st' := fun oid => by
  rcases Architecture.writeSlotEntry_objects_shape hInv h oid with hE | ⟨r, h1, h2⟩ | ⟨t, h1, h2⟩
  · exact Or.inl hE
  · exact Or.inr (Or.inl ⟨⟨r, h1⟩, ⟨_, h2⟩⟩)
  · exact Or.inr (Or.inr ⟨t, _, h1, h2, by cases t; rfl⟩)

/-- **What the tag can change**: the scheduler and the machine are untouched, the
object store stays well-formed, and at every key the object is unchanged, or a
VSpace root on both sides, or a frame on both sides, or (WS-SX SX53.3 part
3.5.4, the leaf entry's write) a page table on both sides with its entries
alone changed — so a CNode, a TCB and every other kind survive it exactly. -/
theorem tagFrameMapping_ok_frame (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (frameId : SeLe4n.ObjId) {perms : PagePermissions} (st st' : SystemState) (e : Nat)
    (hObjInv : st.objects.invExt)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) :
    st'.objects.invExt ∧ st'.scheduler = st.scheduler ∧ st'.machine = st.machine ∧
    ∀ oid : SeLe4n.ObjId, st'.objects[oid]? = st.objects[oid]? ∨
      ((∃ r, st.objects[oid]? = some (.vspaceRoot r)) ∧
        (∃ r', st'.objects[oid]? = some (.vspaceRoot r'))) ∨
      ((∃ g, st.objects[oid]? = some (.frame g)) ∧
        (∃ g', st'.objects[oid]? = some (.frame g'))) ∨
      (∃ t t', st.objects[oid]? = some (.pageTable t) ∧ st'.objects[oid]? = some (.pageTable t') ∧
        { t' with entries := t.entries } = t) := by
  obtain ⟨f, rootId, root, st1, stW, hF, hR, -, h1, hW, h2⟩ :=
    tagFrameMapping_ok asid vaddr frameId st st' e h
  have hInv1 := storeObject_preserves_objects_invExt st st1 _ _ hObjInv h1
  have hInvW := Architecture.writeSlotEntry_preserves_objects_invExt hInv1 hW
  have hInv2 := storeObject_preserves_objects_invExt stW st' _ _ hInvW h2
  have hRootPre := (Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hR).2.1
  have hFramePre := (SystemState.getFrame?_eq_some_iff st frameId f).mp hF
  have hOW := writeSlotEntry_vspaceObjectOnlyWrite hInv1 hW
  obtain ⟨hS, hM⟩ := tagFrameMapping_scheduler_machine asid vaddr frameId st st' e h
  refine ⟨hInv2, hS, hM, fun oid => ?_⟩
  by_cases hF' : oid = frameId
  · subst hF'
    exact Or.inr (Or.inr (Or.inl ⟨⟨f, hFramePre⟩, ⟨_, storeObject_objects_eq stW st' _ _ hInvW h2⟩⟩))
  · rw [storeObject_objects_ne stW st' _ _ _ hF' hInvW h2]
    by_cases hR' : oid = rootId
    · subst hR'
      have hRo1 := storeObject_objects_eq st st1 _ _ hObjInv h1
      rw [Architecture.writeSlotEntry_deep_eq_of_not_table (by decide) hInv1 hW
        (fun t e => by rw [hRo1] at e; cases e), hRo1]
      exact Or.inr (Or.inl ⟨⟨root, hRootPre⟩, ⟨_, rfl⟩⟩)
    · have hE1 := storeObject_objects_ne st st1 _ _ _ hR' hObjInv h1
      rcases hOW oid with e | ⟨⟨r, hr⟩, hr'⟩ | ⟨t, t', ht, ht', hq⟩
      · exact Or.inl (by rw [e, hE1])
      · exact Or.inr (Or.inl ⟨⟨r, by rw [← hE1]; exact hr⟩, hr'⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨t, t', by rw [← hE1]; exact ht, ht', hq⟩))

/-- **The parent-entry write writes the object table alone.** -/
theorem writeSlotEntryState_eq_with (rootId : SeLe4n.ObjId) (level index : Nat) (d e : UInt64)
    (st : SystemState) :
    Architecture.writeSlotEntryState rootId level index d e st =
      { st with objects := (Architecture.writeSlotEntryState rootId level index d e st).objects } :=
  Architecture.writeSlotEntry_ok_with (Architecture.writeSlotEntry_eq_state rootId level index d e st)

/-- The parent-entry write moves no bookkeeping ghost: it is one same-kind
store, or nothing. -/
theorem writeSlotEntryState_ghostsKept (rootId : SeLe4n.ObjId) (level index : Nat) (d e : UInt64)
    (st : SystemState) :
    SystemState.ghostsKept (Architecture.writeSlotEntryState rootId level index d e st) st := by
  rcases Architecture.writeSlotEntry_cases (Architecture.writeSlotEntry_eq_state rootId level index d e st) with
    hE | ⟨r, -, hR, hS⟩ | ⟨t, -, -, hT, hS⟩
  · rw [hE]; exact .refl _
  · exact .storeObject_sameKind hS hR (by simp only [KernelObject.objectType])
      (by simp only [KernelObject.objectType]; decide)
  · exact .storeObject_sameKind hS hT (by simp only [KernelObject.objectType])
      (by simp only [KernelObject.objectType]; decide)

/-- The parent-entry write keeps the ASID pool table. -/
theorem writeSlotEntryState_asidPools (rootId : SeLe4n.ObjId) (level index : Nat) (d e : UInt64)
    (st : SystemState) :
    (Architecture.writeSlotEntryState rootId level index d e st).asidPools = st.asidPools := by
  have hWith := Architecture.writeSlotEntry_ok_with (Architecture.writeSlotEntry_eq_state rootId level index d e st)
  rw [hWith]

/-- The parent-entry write keeps every ASID pool object. -/
theorem writeSlotEntryState_poolsKeptFrom (rootId : SeLe4n.ObjId) (level index : Nat) (d e : UInt64)
    (st : SystemState) :
    SystemState.poolsKeptFrom (Architecture.writeSlotEntryState rootId level index d e st) st :=
  fun hI => (Architecture.writeSlotEntry_kindPreservingWrite hI
    (Architecture.writeSlotEntry_eq_state rootId level index d e st)).ghosts.asidPoolObjects hI

/-- WS-SX SX53.2 part 8: **a write that touches address-space objects only**:
at every key the object is unchanged, a VSpace root on both sides, or an ASID
pool on both sides.  What an ASID assign does — its pool's entry and its root —
unlike the frame steps' writes (`vspaceObjectOnlyWrite`), no page table. -/
def addressSpaceOnlyWrite (st st' : SystemState) : Prop :=
  ∀ oid : SeLe4n.ObjId, st'.objects[oid]? = st.objects[oid]? ∨
    ((∃ r, st.objects[oid]? = some (.vspaceRoot r)) ∧
     (∃ r', st'.objects[oid]? = some (.vspaceRoot r'))) ∨
    ((∃ p, st.objects[oid]? = some (.asidPool p)) ∧
     (∃ p', st'.objects[oid]? = some (.asidPool p')))

/-- **One page-table unmap** stores a VSpace root at the key the ASID resolved
to, which held a VSpace root; nothing else moves in the object store. -/
theorem vspaceUnmapPage_ok_frame (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (st st' : SystemState) (hObjInv : st.objects.invExt)
    (hStep : Architecture.vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    st'.objects.invExt ∧ vspaceObjectOnlyWrite st st' ∧ st'.scheduler = st.scheduler := by
  unfold Architecture.vspaceUnmapPage at hStep
  cases hRes : Architecture.resolveAsidRoot st asid with
  | none => rw [hRes] at hStep; cases hStep
  | some pr =>
    obtain ⟨rootId, root⟩ := pr
    rw [hRes] at hStep
    simp only at hStep
    cases hUn : root.unmapPage vaddr with
    | none => rw [hUn] at hStep; cases hStep
    | some root' =>
      rw [hUn] at hStep
      simp only at hStep
      obtain ⟨stS, hS, hW⟩ := Architecture.storeThenWriteEntry_ok hStep
      obtain ⟨_, hObj, _⟩ :=
        Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hRes
      have hInvS := storeObject_preserves_objects_invExt (Architecture.recordPhysicalWrites st _) _ _ _ hObjInv hS
      refine ⟨Architecture.writeSlotEntry_preserves_objects_invExt hInvS hW, ?_,
        by rw [Architecture.writeSlotEntry_scheduler hW]; have h := storeObject_scheduler_eq _ _ _ _ hS; exact h⟩
      refine vspaceObjectOnlyWrite.trans (fun oid => ?_) (writeSlotEntry_vspaceObjectOnlyWrite hInvS hW)
      by_cases hK : oid = rootId
      · subst hK
        exact Or.inr (Or.inl ⟨⟨root, hObj⟩, ⟨root', storeObject_objects_eq (Architecture.recordPhysicalWrites st _) _ _ _ hObjInv hS⟩⟩)
      · exact Or.inl (storeObject_objects_ne (Architecture.recordPhysicalWrites st _) _ _ _ _ hK hObjInv hS)

/-- **The verified unmap the `.vspaceUnmap` arm runs** changes the object store
exactly as its page-table erase does: the local flush, the shootdown round, the
initiator's drain and the instruction-cache broadcast write only TLB, shootdown
and cache state. -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_frame
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (st st' : SystemState) (hObjInv : st.objects.invExt)
    (hStep : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) :
    st'.objects.invExt ∧ vspaceObjectOnlyWrite st st' ∧ st'.scheduler = st.scheduler := by
  unfold Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast at hStep
  cases hK : Architecture.vspaceUnmapPageWithShootdownPerCore ec asid vaddr st with
  | error e =>
    rw [(Architecture.withIcacheBroadcast_error_iff _ _ st e).mpr hK] at hStep
    cases hStep
  | ok pr =>
    obtain ⟨u, stK⟩ := pr; cases u
    obtain ⟨hObjsK, -, hSchedK, -⟩ := Architecture.withIcacheBroadcast_frame hK hStep
    unfold Architecture.vspaceUnmapPageWithShootdownPerCore at hK
    cases hS : Architecture.vspaceUnmapPageWithShootdown ec asid vaddr st with
    | error e => rw [hS] at hK; cases hK
    | ok pr2 =>
      obtain ⟨u2, stS⟩ := pr2; cases u2
      rw [hS] at hK
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hK
      subst hK
      unfold Architecture.vspaceUnmapPageWithShootdown at hS
      cases hF : Architecture.vspaceUnmapPageWithFlush asid vaddr st with
      | error e => rw [hF] at hS; cases hS
      | ok pr3 =>
        obtain ⟨u3, stF⟩ := pr3; cases u3
        rw [hF] at hS
        simp only [Architecture.withShootdownRound_total, Except.ok.injEq, Prod.mk.injEq,
          true_and] at hS
        subst hS
        unfold Architecture.vspaceUnmapPageWithFlush at hF
        cases hU : Architecture.vspaceUnmapPage asid vaddr st with
        | error e => rw [hU] at hF; cases hF
        | ok pr4 =>
          obtain ⟨u4, stU⟩ := pr4; cases u4
          rw [hU] at hF
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hF
          subst hF
          obtain ⟨hInvU, hWU, hSchU⟩ := vspaceUnmapPage_ok_frame asid vaddr st stU hObjInv hU
          have hObjs : st'.objects = stU.objects := hObjsK
          have hSch : st'.scheduler = stU.scheduler := hSchedK
          refine ⟨hObjs ▸ hInvU, fun oid => ?_, hSch.trans hSchU⟩
          rw [hObjs]; exact hWU oid

/-- **One page-table map** stores a VSpace root at the key the ASID resolved to,
which held a VSpace root; nothing else moves in the object store.  The map's twin
of `vspaceUnmapPage_ok_frame`. -/
theorem vspaceMapPage_ok_frame (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (st st' : SystemState) (hObjInv : st.objects.invExt)
    (hStep : Architecture.vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    st'.objects.invExt ∧ vspaceObjectOnlyWrite st st' ∧ st'.scheduler = st.scheduler := by
  unfold Architecture.vspaceMapPage at hStep
  cases hRes : Architecture.resolveAsidRoot st asid with
  | none => rw [hRes] at hStep; cases hStep
  | some pr =>
    obtain ⟨rootId, root⟩ := pr
    rw [hRes] at hStep
    simp only at hStep
    split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · cases hMp : root.mapPage vaddr paddr perms with
        | none => rw [hMp] at hStep; cases hStep
        | some root' =>
          rw [hMp] at hStep
          simp only at hStep
          obtain ⟨stS, hS, hW⟩ := Architecture.storeThenWriteEntry_ok hStep
          obtain ⟨_, hObj, _⟩ :=
            Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hRes
          have hInvS := storeObject_preserves_objects_invExt (Architecture.recordPhysicalWrites st _) _ _ _ hObjInv hS
          refine ⟨Architecture.writeSlotEntry_preserves_objects_invExt hInvS hW, ?_,
            by rw [Architecture.writeSlotEntry_scheduler hW]; have h := storeObject_scheduler_eq _ _ _ _ hS; exact h⟩
          refine vspaceObjectOnlyWrite.trans (fun oid => ?_) (writeSlotEntry_vspaceObjectOnlyWrite hInvS hW)
          by_cases hK : oid = rootId
          · subst hK
            exact Or.inr (Or.inl ⟨⟨root, hObj⟩, ⟨root', storeObject_objects_eq (Architecture.recordPhysicalWrites st _) _ _ _ hObjInv hS⟩⟩)
          · exact Or.inl (storeObject_objects_ne (Architecture.recordPhysicalWrites st _) _ _ _ _ hK hObjInv hS)

/-- **The verified map the `.vspaceMap` arm runs** changes the object store
exactly as its page-table write does: the bounds guards write nothing, and the
local flush, the remap shootdown round, the initiator's drain and its fill write
only TLB and shootdown state. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_frame
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (st st' : SystemState) (hObjInv : st.objects.invExt)
    (hStep : Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec asid vaddr
      paddr perms st = .ok ((), st')) :
    st'.objects.invExt ∧ vspaceObjectOnlyWrite st st' ∧ st'.scheduler = st.scheduler := by
  unfold Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore at hStep
  cases hS : Architecture.vspaceMapPageCheckedWithShootdownFromState ec asid vaddr paddr
      perms st with
  | error e => rw [hS] at hStep; cases hStep
  | ok pr =>
    obtain ⟨u, stM⟩ := pr; cases u
    rw [hS] at hStep
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
    -- The drain and the fill write `perCoreTlb` alone.
    have hTail : st'.objects = stM.objects ∧ st'.scheduler = stM.scheduler := by
      subst hStep
      unfold Architecture.tlbFillOnCore Architecture.drainInitiatorPerCoreView
      split
      · exact ⟨rfl, rfl⟩
      · exact ⟨(Architecture.tlbInsertOnCore_frame _ _ _).1,
          (Architecture.tlbInsertOnCore_frame _ _ _).2.2.1⟩
    unfold Architecture.vspaceMapPageCheckedWithShootdownFromState at hS
    dsimp only at hS
    cases hF : Architecture.vspaceMapPageCheckedWithFlushFromState asid vaddr paddr perms st with
    | error e => rw [hF] at hS; cases hS
    | ok pr2 =>
      obtain ⟨u2, stF⟩ := pr2; cases u2
      rw [hF] at hS
      simp only at hS
      -- The optional round writes shootdown state alone.
      have hRound : stM.objects = stF.objects ∧ stM.scheduler = stF.scheduler := by
        split at hS
        · rw [Architecture.withShootdownRound_total] at hS
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
          subst hS
          exact ⟨(Architecture.tlbShootdownBroadcastCoalescing_frame stF ec _ _).1,
            (Architecture.tlbShootdownBroadcastCoalescing_frame stF ec _ _).2.1⟩
        · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
          subst hS; exact ⟨rfl, rfl⟩
      unfold Architecture.vspaceMapPageCheckedWithFlushFromState at hF
      split at hF
      · cases hF
      · split at hF
        · cases hF
        · split at hF
          · cases hF
          · unfold Architecture.vspaceMapPageWithFlush at hF
            cases hB : Architecture.vspaceMapPage asid vaddr paddr perms st with
            | error e => rw [hB] at hF; cases hF
            | ok pr3 =>
              obtain ⟨u3, stB⟩ := pr3; cases u3
              rw [hB] at hF
              simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hF
              subst hF
              obtain ⟨hInvB, hWB, hSchB⟩ :=
                vspaceMapPage_ok_frame asid vaddr paddr perms st stB hObjInv hB
              have hObjs : st'.objects = stB.objects := hTail.1.trans hRound.1
              refine ⟨hObjs ▸ hInvB, fun oid => ?_, hTail.2.trans (hRound.2.trans hSchB)⟩
              rw [hObjs]; exact hWB oid

/-- **The teardown** is a VSpace-root-only write that keeps the scheduler and the
object table's invariant. -/
theorem unmapLivePages_ok_frame (ec : Concurrency.CoreId) :
    ∀ (ps : List MappedPage) (st st' : SystemState),
      st.objects.invExt →
      unmapLivePages ec ps st = .ok ((), st') →
      st'.objects.invExt ∧ vspaceObjectOnlyWrite st st' ∧ st'.scheduler = st.scheduler
  | [], st, st', hInv, hStep => by
      simp only [unmapLivePages, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      subst hStep
      exact ⟨hInv, vspaceObjectOnlyWrite.refl _, rfl⟩
  | p :: rest, st, st', hInv, hStep => by
      simp only [unmapLivePages] at hStep
      split at hStep
      · cases h1 : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast
            ec p.asid p.vaddr st with
        | error e => rw [h1] at hStep; cases hStep
        | ok pr =>
          obtain ⟨u, st1⟩ := pr; cases u
          rw [h1] at hStep
          obtain ⟨hInv1, hW1, hS1⟩ :=
            vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_frame ec p.asid p.vaddr
              st st1 hInv h1
          obtain ⟨hInv2, hW2, hS2⟩ := unmapLivePages_ok_frame ec rest st1 st' hInv1 hStep
          exact ⟨hInv2, hW1.trans hW2, hS2.trans hS1⟩
      · exact unmapLivePages_ok_frame ec rest st st' hInv hStep

/-- One page's unmap writes no ASID pool slot. -/
theorem unmapPageState_asidPools (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (st : SystemState) : (unmapPageState ec asid vaddr st).asidPools = st.asidPools := by
  unfold unmapPageState
  split
  · rfl
  · next rootId _ _ =>
    split
    · rfl
    · next root' _ =>
      dsimp only
      have hW := writeSlotEntryState_asidPools rootId 4 (Architecture.leafEntryIndex vaddr) 0 0
        (storeObjectState rootId (.vspaceRoot root')
          (Architecture.recordPhysicalWrites st (Architecture.mappingStore? st root' vaddr).toList))
      generalize Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr) 0 0 _ = X at hW ⊢
      split <;> exact hW.trans rfl

/-- WS-SX SX53.2 part 8: **one page's unmap keeps every ASID pool object**: it
stores the root the ASID resolves to, as a root, and its leaf table, as a
table. -/
theorem unmapPageState_poolsKeptFrom (ec : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (st : SystemState) :
    SystemState.poolsKeptFrom (unmapPageState ec asid vaddr st) st := by
  unfold unmapPageState
  split
  · exact .refl _
  · next rootId root hR =>
    split
    · exact .refl _
    · next root' _ =>
      have hO := (Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hR).2.1
      have hP : SystemState.poolsKeptFrom (storeObjectState rootId (.vspaceRoot root')
          (Architecture.recordPhysicalWrites st (Architecture.mappingStore? st root' vaddr).toList))
          st :=
        (SystemState.poolsKeptFrom.storeObject_of_kind (old := .vspaceRoot root)
          (obj := .vspaceRoot root') (storeObject_eq_storeObjectState _ _ _)
          (by rw [Architecture.recordPhysicalWrites_objects]; exact hO) rfl).trans
          (SystemState.poolsKeptFrom.of_objects_eq (Architecture.recordPhysicalWrites_objects st
            (Architecture.mappingStore? st root' vaddr).toList))
      have hP := (writeSlotEntryState_poolsKeptFrom rootId 4 (Architecture.leafEntryIndex vaddr) 0 0 _).trans hP
      dsimp only
      generalize Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr) 0 0 _ = X at hP ⊢
      split <;> exact hP

/-- ...and the unmap pass. -/
theorem unmapLivePagesState_poolsKeptFrom (ec : Concurrency.CoreId) :
    ∀ (ps : List MappedPage) (st : SystemState),
      SystemState.poolsKeptFrom (unmapLivePagesState ec ps st) st
  | [], _ => .refl _
  | p :: rest, st => by
    unfold unmapLivePagesState
    split
    · exact (unmapLivePagesState_poolsKeptFrom ec rest _).trans
        (unmapPageState_poolsKeptFrom ec p.asid p.vaddr st)
    · exact unmapLivePagesState_poolsKeptFrom ec rest st

/-- The unmap pass writes no ASID pool slot. -/
theorem unmapLivePagesState_asidPools (ec : Concurrency.CoreId) :
    ∀ (ps : List MappedPage) (st : SystemState),
      (unmapLivePagesState ec ps st).asidPools = st.asidPools
  | [], _ => rfl
  | p :: rest, st => by
    unfold unmapLivePagesState
    split
    · exact (unmapLivePagesState_asidPools ec rest _).trans (unmapPageState_asidPools ..)
    · exact unmapLivePagesState_asidPools ec rest st

/-- The map writes no ASID pool slot. -/
theorem vspaceMapPage_asidPools (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions) {st st' : SystemState}
    (h : Architecture.vspaceMapPage asid vaddr paddr perms st = .ok ((), st')) :
    st'.asidPools = st.asidPools := by
  unfold Architecture.vspaceMapPage at h
  repeat' split at h
  all_goals first
    | exact absurd h (by simp)
    | (obtain ⟨_, hS, hF⟩ := Architecture.storeThenWriteEntry_field SystemState.asidPools
          (fun _ _ => rfl) h
       exact hF.trans ((storeObject_asidPools hS).trans rfl))

/-- The unmap writes no ASID pool slot. -/
theorem vspaceUnmapPage_asidPools (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    {st st' : SystemState} (h : Architecture.vspaceUnmapPage asid vaddr st = .ok ((), st')) :
    st'.asidPools = st.asidPools := by
  unfold Architecture.vspaceUnmapPage at h
  repeat' split at h
  all_goals first
    | exact absurd h (by simp)
    | (obtain ⟨_, hS, hF⟩ := Architecture.storeThenWriteEntry_field SystemState.asidPools
          (fun _ _ => rfl) h
       exact hF.trans ((storeObject_asidPools hS).trans rfl))

/-- **The checked per-core map writes no ASID pool slot**: the map, the flush,
the round, the drain and the fill. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore_asidPools
    (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions) {st st' : SystemState}
    (h : Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore ec
      asid vaddr paddr perms st = .ok ((), st')) : st'.asidPools = st.asidPools := by
  unfold Architecture.vspaceMapPageCheckedWithShootdownFromStatePerCore at h
  split at h
  · exact absurd h (by simp)
  · next stRound hRound =>
    rw [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hs⟩ := h
    subst hs
    have hR : stRound.asidPools = st.asidPools := by
      unfold Architecture.vspaceMapPageCheckedWithShootdownFromState at hRound
      simp only [] at hRound
      split at hRound
      · exact absurd hRound (by simp)
      · next stFlush hFlush =>
        have hF : stFlush.asidPools = st.asidPools := by
          unfold Architecture.vspaceMapPageCheckedWithFlushFromState
            Architecture.vspaceMapPageWithFlush at hFlush
          split at hFlush
          · exact absurd hFlush (by simp)
          · split at hFlush
            · exact absurd hFlush (by simp)
            · split at hFlush
              · exact absurd hFlush (by simp)
              · split at hFlush
                · exact absurd hFlush (by simp)
                · next stMap hMap =>
                  rw [Except.ok.injEq, Prod.mk.injEq] at hFlush
                  obtain ⟨-, hs⟩ := hFlush
                  rw [← hs]
                  exact vspaceMapPage_asidPools asid vaddr paddr perms (st' := stMap) hMap
        split at hRound
        · unfold Architecture.withShootdownRound at hRound
          rw [Except.ok.injEq, Prod.mk.injEq] at hRound
          obtain ⟨-, hs⟩ := hRound
          subst hs
          exact hF
        · rw [Except.ok.injEq, Prod.mk.injEq] at hRound
          obtain ⟨-, hs⟩ := hRound
          subst hs
          exact hF
    unfold Architecture.tlbFillOnCore
    split
    · exact hR
    · rw [(Architecture.tlbInsertOnCore_eq_with _ _ _).choose_spec]; exact hR

/-- The teardown writes no ASID pool slot, as it compiles. -/
theorem unmapLivePages_ok_asidPools (ec : Concurrency.CoreId) (ps : List MappedPage) {st st' : SystemState}
    (h : unmapLivePages ec ps st = .ok ((), st')) : st'.asidPools = st.asidPools := by
  rw [unmapLivePages_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  exact unmapLivePagesState_asidPools ec ps st

/-- One page's unmap writes no ASID pool slot: the root's store, the flush, the
round, the drain and the instruction-cache broadcast. -/
theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_asidPools (ec : Concurrency.CoreId)
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) {st st' : SystemState}
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : st'.asidPools = st.asidPools := by
  unfold Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast at h
  cases hK : Architecture.vspaceUnmapPageWithShootdownPerCore ec asid vaddr st with
  | error e =>
    rw [(Architecture.withIcacheBroadcast_error_iff _ _ st e).mpr hK] at h
    cases h
  | ok pr =>
    obtain ⟨u, stK⟩ := pr; cases u
    obtain ⟨-, hA, -⟩ := Architecture.withIcacheBroadcast_frame hK h
    rw [hA]
    unfold Architecture.vspaceUnmapPageWithShootdownPerCore at hK
    cases hS : Architecture.vspaceUnmapPageWithShootdown ec asid vaddr st with
    | error e => rw [hS] at hK; cases hK
    | ok pr2 =>
      obtain ⟨u2, stS⟩ := pr2; cases u2
      rw [hS] at hK
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hK
      subst hK
      unfold Architecture.vspaceUnmapPageWithShootdown at hS
      cases hF : Architecture.vspaceUnmapPageWithFlush asid vaddr st with
      | error e => rw [hF] at hS; cases hS
      | ok pr3 =>
        obtain ⟨u3, stF⟩ := pr3; cases u3
        rw [hF] at hS
        simp only [Architecture.withShootdownRound_total, Except.ok.injEq, Prod.mk.injEq,
          true_and] at hS
        subst hS
        unfold Architecture.vspaceUnmapPageWithFlush at hF
        cases hU : Architecture.vspaceUnmapPage asid vaddr st with
        | error e => rw [hU] at hF; cases hF
        | ok pr4 =>
          obtain ⟨u4, stU⟩ := pr4; cases u4
          rw [hU] at hF
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hF
          subst hF
          have hUA : stU.asidPools = st.asidPools := by
            unfold Architecture.vspaceUnmapPage at hU
            repeat' split at hU
            all_goals first
              | exact absurd hU (by simp)
              | (obtain ⟨_, hS, hF⟩ := Architecture.storeThenWriteEntry_field SystemState.asidPools
                    (fun _ _ => rfl) hU
                 exact hF.trans ((storeObject_asidPools hS).trans rfl))
          exact hUA

end SeLe4n.Kernel
