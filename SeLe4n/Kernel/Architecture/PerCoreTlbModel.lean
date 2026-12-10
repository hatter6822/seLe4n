-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.TlbModel
import SeLe4n.Kernel.Architecture.TlbShootdownProtocol
import SeLe4n.Model.Object.Unshare

/-!
# WS-SM SM7.C — Per-core TLB model

The SMP generalisation of the single-core TLB model (`TlbModel.lean`).
`SystemState.tlb` is the boot core's abstract TLB view (WS-H11/M-17);
under SMP each PE caches translations in its own TLB, so an invalidation
issued on one core does not reach another core's TLB without the SM7.B
shootdown protocol.  SM7.C mounts a per-core `Vector TlbState numCores`
(`SystemState.perCoreTlb`, SM7.C.1) and defines the per-core model
operations over it:

* **SM7.C.2** `tlbInsertOnCore` — the hardware page-table walker filling
  one core's TLB with a fresh translation.
* **SM7.C.3** `tlbInvalidateOnCore` — a local (this-core) invalidation
  (`applyTlbInvalidation` on core `c`'s view only).
* **SM7.C.4** `tlbInvalidateOnAllCores` — the cross-core broadcast, which
  posts to the SM7.A `tlbShootdown` state **and** evolves every core's
  view exactly as Theorem 3.3.1's `shootdownRoundViews` prescribes, so
  the mounted field is a genuine consumer of the shootdown state machine.

The theorems:

* **SM7.C.5** `tlbInvalidationConsistent_perCore` — every core's view is
  consistent with the page tables (the per-core lift of `tlbConsistent`;
  the 13th `proofLayerInvariantBundle` conjunct — see `Invariant.lean`).
* **SM7.C.6** `tlbShootdown_invalidates_perCore` — the corollary of
  Theorem 3.3.1 mounted on `perCoreTlb`: after a covering
  `tlbInvalidateOnAllCores` no core retains a covered (stale) entry.
* **SM7.C.7** `tlbConsistency_cross_subsystem` — the cross-subsystem
  capstone tying the shootdown protocol, the per-core TLB model, and the
  VSpace page tables: a covering invalidation both removes every stale
  entry on every core (the SMP-C4 use-after-unmap closure) and preserves
  per-core consistency.

Design: the SM4.B **path-a** discipline — `tlbOnCore` / `setTlbOnCore`
accessors over the `Vector`, a `@[simp]` store/load algebra, per-core
`ext_perCoreTlb`, and a boot-quiescent default (`default_tlbOnCore`).  The
per-core view function the broadcast evolves is the protocol's
`shootdownRoundViews`, so Theorem 3.3.1
(`tlbShootdownBroadcast_invalidatesAllCores`) instantiates on the mounted
field mechanically.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

-- ============================================================================
-- SM7.C.1 — Per-core TLB view accessors (SM4.B path-a discipline)
-- ============================================================================

/-- **WS-SM SM7.C.1**: read core `c`'s TLB view from the mounted per-core
vector.  The `Fin numCores`-indexed accessor of the SM4.B path-a
discipline. -/
def tlbOnCore (st : SystemState) (c : CoreId) : TlbState :=
  st.perCoreTlb.get c

/-- **WS-SM SM7.C.1**: write core `c`'s TLB view, leaving every other
core's slot and every non-`perCoreTlb` field unchanged (SM4.B path-a
setter). -/
def setTlbOnCore (st : SystemState) (c : CoreId) (t : TlbState) : SystemState :=
  { st with perCoreTlb := st.perCoreTlb.set c.val t c.isLt }

/-- **WS-SM SM7.C.1**: reading the slot just written returns the written
view. -/
@[simp] theorem setTlbOnCore_tlbOnCore_self (st : SystemState) (c : CoreId)
    (t : TlbState) :
    tlbOnCore (setTlbOnCore st c t) c = t := by
  simp [tlbOnCore, setTlbOnCore]

/-- **WS-SM SM7.C.1**: writing core `c`'s slot leaves every other core's
view unchanged — the per-core frame property. -/
theorem setTlbOnCore_tlbOnCore_ne (st : SystemState) {c c' : CoreId}
    (t : TlbState) (h : c ≠ c') :
    tlbOnCore (setTlbOnCore st c t) c' = tlbOnCore st c' := by
  simp only [tlbOnCore, setTlbOnCore]
  exact SeLe4n.PerCoreVector.get_set_ne st.perCoreTlb c c' t h

/-- **WS-SM SM7.C.1**: the setter touches only `perCoreTlb` — every other
`SystemState` field frames (all `rfl`, the record-update shape). -/
@[simp] theorem setTlbOnCore_objects (st : SystemState) (c : CoreId) (t : TlbState) :
    (setTlbOnCore st c t).objects = st.objects := rfl
@[simp] theorem setTlbOnCore_asidPools (st : SystemState) (c : CoreId) (t : TlbState) :
    (setTlbOnCore st c t).asidPools = st.asidPools := rfl
@[simp] theorem setTlbOnCore_scheduler (st : SystemState) (c : CoreId) (t : TlbState) :
    (setTlbOnCore st c t).scheduler = st.scheduler := rfl
@[simp] theorem setTlbOnCore_machine (st : SystemState) (c : CoreId) (t : TlbState) :
    (setTlbOnCore st c t).machine = st.machine := rfl
@[simp] theorem setTlbOnCore_tlb (st : SystemState) (c : CoreId) (t : TlbState) :
    (setTlbOnCore st c t).tlb = st.tlb := rfl
@[simp] theorem setTlbOnCore_tlbShootdown (st : SystemState) (c : CoreId) (t : TlbState) :
    (setTlbOnCore st c t).tlbShootdown = st.tlbShootdown := rfl

/-- **WS-SM SM7.C.1**: per-core view writes at *distinct* cores commute —
each touches only its own slot, so the order two cores' views are updated
in is immaterial.  This is the vector-level independence the live
catch-up fold's order-independence rides
(`handleTlbShootdownReqOnCorePerCore_comm`): on real hardware the targets'
handlers run concurrently, in whatever order their SGIs land. -/
theorem setTlbOnCore_comm {c₁ c₂ : CoreId} (h : c₁ ≠ c₂) (st : SystemState)
    (t₁ t₂ : TlbState) :
    setTlbOnCore (setTlbOnCore st c₁ t₁) c₂ t₂ =
      setTlbOnCore (setTlbOnCore st c₂ t₂) c₁ t₁ := by
  have hv : (st.perCoreTlb.set c₁.val t₁ c₁.isLt).set c₂.val t₂ c₂.isLt =
      (st.perCoreTlb.set c₂.val t₂ c₂.isLt).set c₁.val t₁ c₁.isLt := by
    refine SeLe4n.PerCoreVector.ext ?_
    intro i
    by_cases hi₁ : i = c₁
    · subst hi₁
      rw [SeLe4n.PerCoreVector.get_set_ne _ c₂ i t₂ (Ne.symm h),
          SeLe4n.PerCoreVector.get_set_eq, SeLe4n.PerCoreVector.get_set_eq]
    · by_cases hi₂ : i = c₂
      · subst hi₂
        rw [SeLe4n.PerCoreVector.get_set_eq,
            SeLe4n.PerCoreVector.get_set_ne _ c₁ i t₁ (fun he => hi₁ he.symm),
            SeLe4n.PerCoreVector.get_set_eq]
      · rw [SeLe4n.PerCoreVector.get_set_ne _ c₂ i t₂ (fun he => hi₂ he.symm),
            SeLe4n.PerCoreVector.get_set_ne _ c₁ i t₁ (fun he => hi₁ he.symm),
            SeLe4n.PerCoreVector.get_set_ne _ c₁ i t₁ (fun he => hi₁ he.symm),
            SeLe4n.PerCoreVector.get_set_ne _ c₂ i t₂ (fun he => hi₂ he.symm)]
  show ({ st with perCoreTlb :=
      (st.perCoreTlb.set c₁.val t₁ c₁.isLt).set c₂.val t₂ c₂.isLt } : SystemState) =
    { st with perCoreTlb :=
      (st.perCoreTlb.set c₂.val t₂ c₂.isLt).set c₁.val t₁ c₁.isLt }
  rw [hv]

/-- **WS-SM SM7.C.1**: at boot every core's TLB view is empty. -/
@[simp] theorem default_tlbOnCore (c : CoreId) :
    tlbOnCore (default : SystemState) c = TlbState.empty :=
  default_perCoreTlb c

-- ============================================================================
-- SM7.C.2 — tlbInsertOnCore (models the hardware translation walker)
-- ============================================================================

/-- **WS-ZA ZA5.2**: whether a view already caches `e` — a walk compared by
the entries' own decidable equality, with no closure and no value built. -/
def tlbEntriesHold : List TlbEntry → TlbEntry → Bool
  | [], _ => false
  | x :: xs, e => if x = e then true else tlbEntriesHold xs e

theorem tlbEntriesHold_iff (l : List TlbEntry) (e : TlbEntry) :
    tlbEntriesHold l e = true ↔ e ∈ l := by
  induction l with
  | nil => simp [tlbEntriesHold]
  | cons x xs ih =>
    unfold tlbEntriesHold
    by_cases h : x = e
    · subst h; simp
    · rw [if_neg h, ih, List.mem_cons]
      exact ⟨Or.inr, fun hm => hm.elim (fun he => absurd he.symm h) id⟩

/-- WS-ZA ZA5.2: whether `entries` holds the entry a walk of `vaddr` in
`asid` would cache (`tlbWalkEntry`'s shape, generation 0), compared field by
field so the entry is never built. -/
def tlbEntriesHoldWalked : List TlbEntry → SeLe4n.ASID → VAddr → PAddr →
    PagePermissions → Bool
  | [], _, _, _, _ => false
  | x :: xs, asid, vaddr, paddr, perms =>
    if x.asid = asid ∧ x.vaddr = vaddr ∧ x.paddr = paddr ∧ x.perms = perms ∧
        x.asidGeneration = 0 then true
    else tlbEntriesHoldWalked xs asid vaddr paddr perms

theorem tlbEntriesHoldWalked_eq (l : List TlbEntry) (asid : SeLe4n.ASID) (vaddr : VAddr)
    (paddr : PAddr) (perms : PagePermissions) :
    tlbEntriesHoldWalked l asid vaddr paddr perms =
      tlbEntriesHold l { asid := asid, vaddr := vaddr, paddr := paddr, perms := perms } := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold tlbEntriesHoldWalked tlbEntriesHold
    rw [ih]
    congr 1
    obtain ⟨a, v, p, m, g⟩ := x
    simp only [TlbEntry.mk.injEq]

/-- **WS-SM SM7.C.2**: the hardware page-table walker's effect — core `c`
caches a fresh translation `entry` in its own TLB.  Models a TLB fill on
a walk that resolved `(entry.asid, entry.vaddr)`; the entry is prepended
to core `c`'s view (associative-cache membership, order-immaterial).

**WS-ZA ZA5.2: a translation already cached is not cached twice.**  A TLB
holds one entry per translation, and so does this view: a fill whose entry
the core already holds leaves the state as it is.  Before this the fill
prepended unconditionally, so every decode that read an IPC-buffer overflow
slot grew the executing core's view by one entry — refused syscalls included —
and the view, which no invalidation of an unrelated page shrinks, grew without
bound under a user loop of such syscalls.  With the check, a core's view holds
each translation at most once, so it is bounded by the translations live
mappings resolve to, and a repeated fill writes nothing. -/
def tlbInsertOnCore (st : SystemState) (c : CoreId) (entry : TlbEntry) :
    SystemState :=
  if tlbEntriesHold (tlbOnCore st c).entries entry then st
  else setTlbOnCore st c { entries := entry :: (tlbOnCore st c).entries }

/-- **WS-ZA ZA5.2**: after a fill, core `c`'s view holds exactly the entries
it held before, and the inserted one — whichever branch the fill took. -/
theorem mem_tlbInsertOnCore_self {st : SystemState} {c : CoreId}
    {entry e : TlbEntry} :
    e ∈ (tlbOnCore (tlbInsertOnCore st c entry) c).entries ↔
      e = entry ∨ e ∈ (tlbOnCore st c).entries := by
  unfold tlbInsertOnCore
  split
  · rename_i h
    have hMem : entry ∈ (tlbOnCore st c).entries := (tlbEntriesHold_iff _ _).mp h
    constructor
    · exact Or.inr
    · rintro (rfl | h')
      · exact hMem
      · exact h'
  · simp only [setTlbOnCore_tlbOnCore_self, List.mem_cons]

/-- **WS-ZA ZA5.2**: a fill of a translation the core already caches writes
nothing. -/
theorem tlbInsertOnCore_of_mem {st : SystemState} {c : CoreId} {entry : TlbEntry}
    (h : entry ∈ (tlbOnCore st c).entries) : tlbInsertOnCore st c entry = st := by
  unfold tlbInsertOnCore
  rw [if_pos ((tlbEntriesHold_iff _ _).mpr h)]

/-- **WS-ZA ZA5.2**: a fill never lengthens a core's view past one more entry,
and a repeated fill leaves it as it is — the view holds no translation twice
that it did not already hold twice. -/
theorem tlbInsertOnCore_idem (st : SystemState) (c : CoreId) (entry : TlbEntry) :
    tlbInsertOnCore (tlbInsertOnCore st c entry) c entry = tlbInsertOnCore st c entry :=
  tlbInsertOnCore_of_mem (mem_tlbInsertOnCore_self.mpr (Or.inl rfl))

/-- **WS-SM SM7.C.2**: after a fill, core `c`'s view contains the inserted
entry. -/
theorem tlbInsertOnCore_mem (st : SystemState) (c : CoreId) (entry : TlbEntry) :
    entry ∈ (tlbOnCore (tlbInsertOnCore st c entry) c).entries :=
  mem_tlbInsertOnCore_self.mpr (Or.inl rfl)

/-- **WS-SM SM7.C.2**: a fill on core `c` leaves every other core's view
unchanged — a hardware walk is a local event (the SMP asymmetry the
shootdown protocol later closes). -/
theorem tlbInsertOnCore_tlbOnCore_ne (st : SystemState) {c c' : CoreId}
    (entry : TlbEntry) (h : c ≠ c') :
    tlbOnCore (tlbInsertOnCore st c entry) c' = tlbOnCore st c' := by
  unfold tlbInsertOnCore
  split
  · rfl
  · exact setTlbOnCore_tlbOnCore_ne st _ h

/-- **WS-SM SM7.C.2**: a fill touches only the TLB model — objects,
scheduler, machine, ASID table, and shootdown state all frame. -/
theorem tlbInsertOnCore_frame (st : SystemState) (c : CoreId) (entry : TlbEntry) :
    (tlbInsertOnCore st c entry).objects = st.objects ∧
    (tlbInsertOnCore st c entry).asidPools = st.asidPools ∧
    (tlbInsertOnCore st c entry).scheduler = st.scheduler ∧
    (tlbInsertOnCore st c entry).machine = st.machine ∧
    (tlbInsertOnCore st c entry).tlbShootdown = st.tlbShootdown := by
  unfold tlbInsertOnCore
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **WS-ZA ZA5.2**: a fill is a `perCoreTlb`-only state update, on either
branch. -/
theorem tlbInsertOnCore_eq_with (st : SystemState) (c : CoreId) (entry : TlbEntry) :
    ∃ t, tlbInsertOnCore st c entry = { st with perCoreTlb := t } := by
  unfold tlbInsertOnCore
  split
  · exact ⟨st.perCoreTlb, rfl⟩
  · exact ⟨_, rfl⟩

@[simp] theorem tlbInsertOnCore_objects (st : SystemState) (c : CoreId) (entry : TlbEntry) :
    (tlbInsertOnCore st c entry).objects = st.objects := (tlbInsertOnCore_frame st c entry).1

@[simp] theorem tlbInsertOnCore_asidPools (st : SystemState) (c : CoreId) (entry : TlbEntry) :
    (tlbInsertOnCore st c entry).asidPools = st.asidPools := (tlbInsertOnCore_frame st c entry).2.1

@[simp] theorem tlbInsertOnCore_scheduler (st : SystemState) (c : CoreId) (entry : TlbEntry) :
    (tlbInsertOnCore st c entry).scheduler = st.scheduler := (tlbInsertOnCore_frame st c entry).2.2.1

@[simp] theorem tlbInsertOnCore_machine (st : SystemState) (c : CoreId) (entry : TlbEntry) :
    (tlbInsertOnCore st c entry).machine = st.machine := (tlbInsertOnCore_frame st c entry).2.2.2.1

-- ============================================================================
-- SM7.C.3 — tlbInvalidateOnCore (local, this-core invalidation)
-- ============================================================================

/-- **WS-SM SM7.C.3**: a local TLB invalidation on core `c` — retires the
operand `op` on core `c`'s view only (the non-broadcast `TLBI` a PE runs
against its own TLB).  Under SMP this reaches exactly one core; the
cross-core reach is `tlbInvalidateOnAllCores`. -/
noncomputable def tlbInvalidateOnCore (st : SystemState) (c : CoreId) (op : TlbInvalidation) :
    SystemState :=
  setTlbOnCore st c (applyTlbInvalidation (tlbOnCore st c) op)

/-- **WS-SM SM7.C.3**: a local invalidation removes every covered entry
from core `c`'s view. -/
theorem tlbInvalidateOnCore_removes {op : TlbInvalidation} {e : TlbEntry}
    (h : tlbEntryMatches op e = true) (st : SystemState) (c : CoreId) :
    e ∉ (tlbOnCore (tlbInvalidateOnCore st c op) c).entries := by
  simp only [tlbInvalidateOnCore, setTlbOnCore_tlbOnCore_self]
  exact applyTlbInvalidation_removes h _

/-- **WS-SM SM7.C.3**: a local invalidation on core `c` leaves every other
core's view stale — the precise SMP hazard (`tlbInvalidateOnAllCores`
closes it). -/
theorem tlbInvalidateOnCore_tlbOnCore_ne (st : SystemState) {c c' : CoreId}
    (op : TlbInvalidation) (h : c ≠ c') :
    tlbOnCore (tlbInvalidateOnCore st c op) c' = tlbOnCore st c' :=
  setTlbOnCore_tlbOnCore_ne st _ h

/-- **WS-SM SM7.C.3**: a local invalidation never adds entries to core
`c`'s view — every surviving entry was already present.  The
consistency-monotonicity witness (SM7.C.5/C.7 use it). -/
theorem tlbInvalidateOnCore_subset (st : SystemState) (c : CoreId)
    (op : TlbInvalidation) {e : TlbEntry}
    (h : e ∈ (tlbOnCore (tlbInvalidateOnCore st c op) c).entries) :
    e ∈ (tlbOnCore st c).entries := by
  simp only [tlbInvalidateOnCore, setTlbOnCore_tlbOnCore_self] at h
  exact mem_of_mem_applyTlbInvalidation h

/-- **WS-SM SM7.C.3**: a local invalidation touches only the TLB model —
objects, scheduler, machine, ASID table, and shootdown state all frame. -/
theorem tlbInvalidateOnCore_frame (st : SystemState) (c : CoreId)
    (op : TlbInvalidation) :
    (tlbInvalidateOnCore st c op).objects = st.objects ∧
    (tlbInvalidateOnCore st c op).asidPools = st.asidPools ∧
    (tlbInvalidateOnCore st c op).scheduler = st.scheduler ∧
    (tlbInvalidateOnCore st c op).machine = st.machine ∧
    (tlbInvalidateOnCore st c op).tlbShootdown = st.tlbShootdown :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- SM7.C.4 — tlbInvalidateOnAllCores (cross-core broadcast via the protocol)
-- ============================================================================

/-- **WS-SM SM7.C.4** (broadcast frame): the SM7.B `tlbShootdownBroadcast`
posts only to the shootdown state — every core's TLB *view* frames (the
initiator's own invalidation and the targets' handler retirements are the
separate steps `tlbInvalidateOnAllCores` composes below). -/
theorem tlbShootdownBroadcast_perCoreTlb {st st' : SystemState}
    {initiator : CoreId} {targets : List CoreId} {op : TlbInvalidation}
    {sgis : List (CoreId × SgiKind)}
    (h : tlbShootdownBroadcast st initiator targets op = some (st', sgis)) :
    st'.perCoreTlb = st.perCoreTlb := by
  unfold tlbShootdownBroadcast at h
  cases hfold : targets.foldlM
      (fun s c => enqueueShootdown s c (roundDescriptor st.tlbShootdown initiator op))
      (beginShootdownRoundFor st.tlbShootdown initiator targets) with
  | none => rw [hfold] at h; cases h
  | some posted =>
      rw [hfold] at h; injection h with h; rw [Prod.mk.injEq] at h
      obtain ⟨hst, _⟩ := h; subst hst; rfl

/-- **WS-SM SM7.C.4** (broadcast frame): the broadcast frames the ASID
table — page-table resolution (`resolveAsidRoot`) is unchanged, so TLB
consistency transports across a broadcast. -/
theorem tlbShootdownBroadcast_asidPools {st st' : SystemState}
    {initiator : CoreId} {targets : List CoreId} {op : TlbInvalidation}
    {sgis : List (CoreId × SgiKind)}
    (h : tlbShootdownBroadcast st initiator targets op = some (st', sgis)) :
    st'.asidPools = st.asidPools := by
  unfold tlbShootdownBroadcast at h
  cases hfold : targets.foldlM
      (fun s c => enqueueShootdown s c (roundDescriptor st.tlbShootdown initiator op))
      (beginShootdownRoundFor st.tlbShootdown initiator targets) with
  | none => rw [hfold] at h; cases h
  | some posted =>
      rw [hfold] at h; injection h with h; rw [Prod.mk.injEq] at h
      obtain ⟨hst, _⟩ := h; subst hst; rfl

/-- **WS-SM SM7.C.4**: the cross-core TLB invalidation.  Runs the SM7.B
shootdown broadcast (opening a round on the SM7.A `tlbShootdown` state and
returning the exact `.tlbShootdownReq` SGI list) **and** evolves every
core's TLB view exactly as the protocol's per-core view function
`shootdownRoundViews` prescribes — the initiator applies the operand
locally (step 3), each target at its handler acknowledgment (step 4).

This is what wires the mounted `perCoreTlb` field into the shootdown
state machine: the same round both posts to `tlbShootdown` and retires
the operand on every reached core's view.  Fail-closed (`none`) exactly
when the broadcast's posting fold overflows — unreachable from a
quiescent state (`tlbInvalidateOnAllCores_isSome_of_quiescent`).

**This is the eager _view-outcome abstraction_, NOT a completed round**
(PR #844 P2): it posts the round (leaving the targets' descriptors
pending and their acks down) while *eagerly* showing the resulting views,
so the post-state deliberately has the views ahead of the ack protocol —
it exists to state the SM7.C.6/C.7 *view* theorems (`tlbShootdown_invalidates_perCore`
/ `tlbConsistency_cross_subsystem`: "after a covering invalidation no core
retains a covered entry").  The **operative, drains-at-ack** round — the one
the live `completeShootdownRounds` seam realises, which evolves each target's
view *at* its handler acknowledgment and leaves the round quiescent — is
`shootdownRoundPerCore` (with `shootdownRoundPerCore_invalidates_perCore`
/ `_preserves_tlbInvalidationConsistent_perCore` / `shootdownRoundPerCore_cross_subsystem`
the faithful completed-round counterparts).  Do not read a `tlbInvalidateOnAllCores`
post-state as a real intermediate protocol state. -/
def tlbInvalidateOnAllCores (st : SystemState) (initiator : CoreId)
    (targets : List CoreId) (op : TlbInvalidation) :
    Option (SystemState × List (CoreId × SgiKind)) :=
  match tlbShootdownBroadcast st initiator targets op with
  | none => none
  | some (posted, sgis) =>
      some ({ posted with
        perCoreTlb := shootdownRoundViews posted.perCoreTlb initiator targets op },
        sgis)

/-- **WS-SM SM7.C.4** (decomposition): a successful cross-core invalidation
is exactly the broadcast's posted state with every core's view stepped by
`shootdownRoundViews` over the pre-state views. -/
theorem tlbInvalidateOnAllCores_spec {st st' : SystemState}
    {initiator : CoreId} {targets : List CoreId} {op : TlbInvalidation}
    {sgis : List (CoreId × SgiKind)}
    (h : tlbInvalidateOnAllCores st initiator targets op = some (st', sgis)) :
    ∃ posted, tlbShootdownBroadcast st initiator targets op = some (posted, sgis) ∧
      st' = { posted with
        perCoreTlb := shootdownRoundViews st.perCoreTlb initiator targets op } := by
  unfold tlbInvalidateOnAllCores at h
  cases hb : tlbShootdownBroadcast st initiator targets op with
  | none => rw [hb] at h; cases h
  | some pair =>
      obtain ⟨p, psgis⟩ := pair
      rw [hb] at h; injection h with h; rw [Prod.mk.injEq] at h
      obtain ⟨hst, hsgi⟩ := h
      refine ⟨p, ?_, ?_⟩
      · rw [hsgi]
      · rw [← hst, tlbShootdownBroadcast_perCoreTlb hb]

/-- **WS-SM SM7.C.4**: the post-state's per-core views are the round's
`shootdownRoundViews` over the pre-state views — the exact vector
Theorem 3.3.1 quantifies over, now mounted on the real field. -/
theorem tlbInvalidateOnAllCores_perCoreTlb {st st' : SystemState}
    {initiator : CoreId} {targets : List CoreId} {op : TlbInvalidation}
    {sgis : List (CoreId × SgiKind)}
    (h : tlbInvalidateOnAllCores st initiator targets op = some (st', sgis)) :
    st'.perCoreTlb = shootdownRoundViews st.perCoreTlb initiator targets op := by
  obtain ⟨posted, _, hst⟩ := tlbInvalidateOnAllCores_spec h
  rw [hst]

/-- **WS-SM SM7.C.4**: the emitted SGI list is exactly the broadcast's —
one `.tlbShootdownReq` per target, in target order. -/
theorem tlbInvalidateOnAllCores_sgis {st st' : SystemState}
    {initiator : CoreId} {targets : List CoreId} {op : TlbInvalidation}
    {sgis : List (CoreId × SgiKind)}
    (h : tlbInvalidateOnAllCores st initiator targets op = some (st', sgis)) :
    sgis = targets.map (fun c => (c, SgiKind.tlbShootdownReq)) := by
  obtain ⟨posted, hb, _⟩ := tlbInvalidateOnAllCores_spec h
  exact tlbShootdownBroadcast_sgis hb

/-- **WS-SM SM7.C.4**: the cross-core invalidation frames the page-table
subsystem — objects and the ASID table are unchanged, so `resolveAsidRoot`
is preserved (the coherence half of `tlbConsistency_cross_subsystem`). -/
theorem tlbInvalidateOnAllCores_objects {st st' : SystemState}
    {initiator : CoreId} {targets : List CoreId} {op : TlbInvalidation}
    {sgis : List (CoreId × SgiKind)}
    (h : tlbInvalidateOnAllCores st initiator targets op = some (st', sgis)) :
    st'.objects = st.objects := by
  obtain ⟨posted, hb, hst⟩ := tlbInvalidateOnAllCores_spec h
  rw [hst]
  show posted.objects = st.objects
  exact (tlbShootdownBroadcast_frame hb).1

theorem tlbInvalidateOnAllCores_asidPools {st st' : SystemState}
    {initiator : CoreId} {targets : List CoreId} {op : TlbInvalidation}
    {sgis : List (CoreId × SgiKind)}
    (h : tlbInvalidateOnAllCores st initiator targets op = some (st', sgis)) :
    st'.asidPools = st.asidPools := by
  obtain ⟨posted, hb, hst⟩ := tlbInvalidateOnAllCores_spec h
  rw [hst]
  show posted.asidPools = st.asidPools
  exact tlbShootdownBroadcast_asidPools hb

/-- **WS-SM SM7.C.4**: from a quiescent shootdown state the cross-core
invalidation always succeeds — the plan §4.1 capacity-sufficiency argument
lifted to the per-core model op (via
`tlbShootdownBroadcast_isSome_of_quiescent`). -/
theorem tlbInvalidateOnAllCores_isSome_of_quiescent {st : SystemState}
    (hq : shootdownQuiescent st.tlbShootdown) (initiator : CoreId)
    {targets : List CoreId} (hnd : targets.Nodup) (op : TlbInvalidation) :
    (tlbInvalidateOnAllCores st initiator targets op).isSome := by
  unfold tlbInvalidateOnAllCores
  have h := tlbShootdownBroadcast_isSome_of_quiescent hq initiator hnd op
  obtain ⟨pair, hpair⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨posted, psgis⟩ := pair
  rw [hpair]
  rfl

-- ============================================================================
-- SM7.C.5 — tlbInvalidationConsistent_perCore (the per-core TLB invariant)
-- ============================================================================

/-- **WS-SM SM7.C.5** (SM7.F, PR #844 review-3): a single cached entry is
consistent with the current page tables — its ASID **must resolve** to a root
*and* the root's lookup must match the cached mapping.  This is an existential
conjunction, **not** an implication: an entry whose ASID no longer resolves (a
use-after-free entry — its VSpace root is gone, so `resolveAsidRoot` returns
`none`) is **stale**, not vacuously consistent.  The
implication form accepted such an entry (the premise being unsatisfiable), so
the per-core invariant would have failed to flag a real use-after-retype
state; requiring resolution closes that.  The per-entry kernel of the SM7.F
per-core invariant (the scalar `tlbConsistent` in `TlbModel.lean` keeps the
weaker implication form — same pre-existing vacuity, tracked out of SM7.F
scope). -/
def tlbEntryConsistent (st : SystemState) (e : TlbEntry) : Prop :=
  ∃ rootId root, resolveAsidRoot st e.asid = some (rootId, root) ∧
    VSpaceRoot.lookup root e.vaddr = some (e.paddr, e.perms)

/-- **WS-SM SM7.C.5**: a single cached entry is *allowed* on core `c` — it is
either consistent with the current page tables, or **covered by a pending
shootdown descriptor targeting `c`** (a stale entry is admissible exactly when
a shootdown is already scheduled to retire it).  This is the per-entry kernel
of the SM7.F.2 pending-aware invariant. -/
def tlbEntryOk (st : SystemState) (c : CoreId) (e : TlbEntry) : Prop :=
  tlbEntryConsistent st e ∨
    ∃ desc ∈ st.tlbShootdown.pendingOnCore c, tlbEntryMatches desc.op e = true

/-- **WS-SM SM7.C.5** (SM7.F.2 — the honest, pending-aware form): the per-core
TLB consistency invariant.  On *every* core, *every* cached entry is either
consistent with the current page tables or covered by a pending shootdown
descriptor for that core.  This is the invariant genuinely preserved once the
model holds real fills (SM7.F): the initiator-atomic unmap
`vspaceUnmapPageWithShootdownPerCore` makes an entry stale **and** covers it
atomically — retiring the operand on the *initiator's own* view
(`drainInitiatorPerCoreView`, the *consistent* disjunct there) while posting a
covering descriptor to each *remote* target (`shootdownTargets`, the *pending*
disjunct there) — and the `.tlbShootdownReq` handler drains a remote core's
whole queue, so its survivors must be consistent (the consistent disjunct).
Note the plain `vspaceUnmapPageWithShootdown` posts covering descriptors to the
remote targets *only* (`shootdownTargets` excludes the initiator); it is the
`PerCore` wrapper that additionally retires the initiator's own view, so the
initiator is never left stale-and-uncovered in the committed intermediate state
(PR #844 review-2 P2 — `…PerCore_preserves_tlbInvalidationConsistent_perCore`).
It weakens the v0.32.80 unconditional `∀ c, tlbConsistent st (tlbOnCore st c)`
— which was only vacuously true (empty views) and false for a populated
pending-round state — to the form that holds across every reachable kernel
state.  The 13th `proofLayerInvariantBundle` conjunct (`Invariant.lean`). -/
def tlbInvalidationConsistent_perCore (st : SystemState) : Prop :=
  ∀ c : CoreId, ∀ e ∈ (tlbOnCore st c).entries, tlbEntryOk st c e

/-- WS-SX SX53.2 part 7: **no core caches a stale root's translations** — a
root whose ASID does not name it (its pool deleted, seL4's `deleteASIDPool`)
has no TLB entry on any core that reads its mappings.  Every cached entry
tagged with its ASID either agrees with the root the ASID names now, which is
another root, or is covered by a shootdown pending on that core.  Derived from
the per-core consistency invariant, which reads entries through the binding
(`resolveAsidRoot`): the pool delete posts a round for every bound ASID, and no
gate maps into a root its ASID does not name. -/
theorem tlbInvalidationConsistent_perCore.staleRoot {st : SystemState}
    (h : tlbInvalidationConsistent_perCore st) {rid : SeLe4n.ObjId} {root : VSpaceRoot}
    (hStale : st.asidLookup root.asid ≠ some rid) (c : CoreId) {e : TlbEntry}
    (he : e ∈ (tlbOnCore st c).entries) (hA : e.asid = root.asid) :
    (∃ rid' r', rid' ≠ rid ∧ st.asidLookup e.asid = some rid' ∧
        st.getVSpaceRoot? rid' = some r' ∧ VSpaceRoot.lookup r' e.vaddr = some (e.paddr, e.perms)) ∨
      ∃ desc ∈ st.tlbShootdown.pendingOnCore c, tlbEntryMatches desc.op e = true := by
  rcases h c e he with ⟨rid', r', hRes, hL⟩ | hP
  · left
    unfold resolveAsidRoot at hRes
    split at hRes
    · cases hRes
    · split at hRes
      · rename_i _ hLk
        split at hRes
        · rename_i _ hR
          split at hRes
          · cases hRes
            exact ⟨_, _, fun hEq => hStale (hEq ▸ hA ▸ hLk), hLk, hR, hL⟩
          · cases hRes
        · cases hRes
      · cases hRes
  · exact Or.inr hP

/-- **WS-SM SM7.C.5** (the transport lever): `tlbEntryOk` carries across a
frame that preserves the page tables (`objects` + `asidPools` ⇒ the same
`resolveAsidRoot`) and does not *drop* any pending descriptor for `c`
(pending-superset).  Every preservation proof rides this: an invalidation
removes entries (survivors keep their witness) and never shrinks the page
tables or the pending set below what covers a stale survivor. -/
theorem tlbEntryOk_of_frame {st st' : SystemState} {c : CoreId} {e : TlbEntry}
    (hObjects : st'.objects = st.objects)
    (hAsidTable : st'.asidPools = st.asidPools)
    (hPend : ∀ d ∈ st.tlbShootdown.pendingOnCore c,
      d ∈ st'.tlbShootdown.pendingOnCore c)
    (h : tlbEntryOk st c e) : tlbEntryOk st' c e := by
  rcases h with hCon | ⟨desc, hmem, hmatch⟩
  · obtain ⟨rootId, root, hResolve, hLookup⟩ := hCon
    refine Or.inl ⟨rootId, root, ?_, hLookup⟩
    unfold resolveAsidRoot SystemState.getVSpaceRoot? at hResolve ⊢
    rw [hObjects, SystemState.asidLookup_of_objects_eq hAsidTable hObjects]; exact hResolve
  · exact Or.inr ⟨desc, hPend desc hmem, hmatch⟩

/-- **WS-SM SM7.C.5**: the common case of `tlbEntryOk_of_frame` — an op that
frames the page tables **and** the shootdown state entirely (equality) carries
`tlbEntryOk` unchanged. -/
theorem tlbEntryOk_of_frame_eq {st st' : SystemState} {c : CoreId} {e : TlbEntry}
    (hObjects : st'.objects = st.objects) (hAsidTable : st'.asidPools = st.asidPools)
    (hShoot : st'.tlbShootdown = st.tlbShootdown)
    (h : tlbEntryOk st c e) : tlbEntryOk st' c e :=
  tlbEntryOk_of_frame hObjects hAsidTable (fun d hd => by rw [hShoot]; exact hd) h

/-- **WS-SM SM7.C.5**: per-entry consistency carries across a page-table frame
(`objects` + `asidPools` ⇒ the same `resolveAsidRoot`). -/
theorem tlbEntryConsistent_of_frame {st st' : SystemState} {e : TlbEntry}
    (hObjects : st'.objects = st.objects) (hAsidTable : st'.asidPools = st.asidPools)
    (h : tlbEntryConsistent st e) : tlbEntryConsistent st' e := by
  obtain ⟨rootId, root, hResolve, hLookup⟩ := h
  refine ⟨rootId, root, ?_, hLookup⟩
  unfold resolveAsidRoot SystemState.getVSpaceRoot? at hResolve ⊢
  rw [hObjects, SystemState.asidLookup_of_objects_eq hAsidTable hObjects]; exact hResolve

/-- **WS-SM SM7.F.2**: on a **quiescent** shootdown state (no pending
descriptors), the pending disjunct of `tlbEntryOk` is unavailable, so every
admissible entry is in fact consistent.  The bridge the round-level capstones
use: a covering invalidation from a quiescent consistent state keeps every
survivor consistent. -/
theorem tlbEntryConsistent_of_ok_of_quiescent {st : SystemState} {c : CoreId}
    {e : TlbEntry} (hq : shootdownQuiescent st.tlbShootdown) (h : tlbEntryOk st c e) :
    tlbEntryConsistent st e := by
  rcases h with hc | ⟨desc, hmem, _⟩
  · exact hc
  · rw [hq.1 c] at hmem; simp at hmem

/-- **WS-SM SM7.F.2** (the drain-survivor lever): an entry that *survives*
`applyTlbInvalidations t ops` is matched by **none** of the applied operands —
invalidation only removes, so a survivor was present after every operand's
application, hence never removed by any.  This is what proves the
`.tlbShootdownReq` handler's survivors consistent: a survivor cannot have been
covered by a (drained) pending descriptor, so it must ride the consistent
disjunct. -/
theorem applyTlbInvalidations_survivor_not_matched :
    ∀ (ops : List TlbInvalidation) (t : TlbState) (e : TlbEntry),
      e ∈ (applyTlbInvalidations t ops).entries →
      ∀ op ∈ ops, tlbEntryMatches op e = false := by
  intro ops
  induction ops with
  | nil => intro _ _ _ op hop; simp at hop
  | cons op' ops' ih =>
    intro t e he op hop
    rw [applyTlbInvalidations_cons] at he
    rcases List.mem_cons.mp hop with heq | hmem
    · subst heq
      have he1 : e ∈ (applyTlbInvalidation t op).entries := mem_of_mem_applyTlbInvalidations he
      cases hb : tlbEntryMatches op e with
      | false => rfl
      | true => exact absurd he1 (applyTlbInvalidation_removes hb t)
    · exact ih (applyTlbInvalidation t op') e he op hmem

/-- **WS-SM SM7.C.5**: at boot the per-core TLB invariant holds vacuously —
every core's view is empty (`default_tlbOnCore`), so there is no entry to
witness.  The bundle boot witness. -/
theorem default_tlbInvalidationConsistent_perCore :
    tlbInvalidationConsistent_perCore (default : SystemState) := by
  intro c e he
  rw [default_tlbOnCore] at he
  simp [TlbState.empty] at he

/-- **WS-SM SM7.C.5**: the per-core invariant projects to the boot core — each
of the boot core's cached entries is admissible (consistent or pending-covered). -/
theorem tlbInvalidationConsistent_perCore_bootCore {st : SystemState}
    (h : tlbInvalidationConsistent_perCore st) :
    ∀ e ∈ (tlbOnCore st bootCoreId).entries, tlbEntryOk st bootCoreId e :=
  h bootCoreId

/-- **WS-SM SM7.C.5** (consistency monotonicity + page-table frame): a TLB
view that is a subset of a consistent view, read against a state with the
*same* page tables (`objects` + `asidPools`, hence the same
`resolveAsidRoot`), is itself consistent.  This is the lever every
invalidation-preserves-consistency proof uses: invalidation only removes
entries and never touches the page tables. -/
theorem tlbConsistent_of_subset_of_state_frame {st st' : SystemState}
    {t t' : TlbState}
    (hObjects : st'.objects = st.objects)
    (hAsidTable : st'.asidPools = st.asidPools)
    (hSub : ∀ e ∈ t'.entries, e ∈ t.entries)
    (hConsist : tlbConsistent st t) :
    tlbConsistent st' t' := by
  intro entry hMem rootId root hResolve
  have hResolve' : resolveAsidRoot st entry.asid = some (rootId, root) := by
    unfold resolveAsidRoot SystemState.getVSpaceRoot? at hResolve ⊢
    rw [SystemState.asidLookup_of_objects_eq hAsidTable hObjects, hObjects] at hResolve
    exact hResolve
  exact hConsist entry (hSub entry hMem) rootId root hResolve'

/-- **WS-SM SM7.C.5**: a local invalidation on core `c` preserves the
per-core invariant — retiring an operand only removes entries (never adds
one, never changes the page tables), so every core's view stays
consistent.  Invalidation is *always* safe. -/
theorem tlbInvalidateOnCore_preserves_tlbInvalidationConsistent_perCore
    (st : SystemState) (c : CoreId) (op : TlbInvalidation)
    (h : tlbInvalidationConsistent_perCore st) :
    tlbInvalidationConsistent_perCore (tlbInvalidateOnCore st c op) := by
  intro c' e he
  have hpre : e ∈ (tlbOnCore st c').entries := by
    by_cases hcc : c = c'
    · subst hcc; exact tlbInvalidateOnCore_subset st c op he
    · rw [tlbInvalidateOnCore_tlbOnCore_ne st op hcc] at he; exact he
  exact tlbEntryOk_of_frame_eq
    (tlbInvalidateOnCore_frame st c op).1
    (tlbInvalidateOnCore_frame st c op).2.1
    (tlbInvalidateOnCore_frame st c op).2.2.2.2
    (h c' e hpre)

/-- **WS-SM SM7.C.5** (the insert half of the model's safety story): the
hardware translation walker preserves the per-core invariant **provided it
caches only a translation that matches the current page tables** — exactly
what a real page-table walk resolves.  Together with
`tlbInvalidateOnCore_preserves_…` this closes the model's consistency story:
the walker never caches a stale entry, and invalidation never breaks
consistency.  The `hEntry` hypothesis is the walker's contract (a walk that
resolved `(entry.asid, entry.vaddr)` to `(entry.paddr, entry.perms)`). -/
theorem tlbInsertOnCore_preserves_tlbInvalidationConsistent_perCore
    (st : SystemState) (c : CoreId) (entry : TlbEntry)
    (hConsist : tlbInvalidationConsistent_perCore st)
    (hEntry : tlbEntryConsistent st entry) :
    tlbInvalidationConsistent_perCore (tlbInsertOnCore st c entry) := by
  have hObj : (tlbInsertOnCore st c entry).objects = st.objects :=
    (tlbInsertOnCore_frame st c entry).1
  have hAsid : (tlbInsertOnCore st c entry).asidPools = st.asidPools :=
    (tlbInsertOnCore_frame st c entry).2.1
  have hShoot : (tlbInsertOnCore st c entry).tlbShootdown = st.tlbShootdown :=
    (tlbInsertOnCore_frame st c entry).2.2.2.2
  intro c' e he
  by_cases hcc : c = c'
  · subst hcc
    rcases mem_tlbInsertOnCore_self.mp he with heq | hmemOld
    · -- the fresh entry: consistent by construction (hEntry + page-table frame).
      subst heq
      exact Or.inl (tlbEntryConsistent_of_frame hObj hAsid hEntry)
    · exact tlbEntryOk_of_frame_eq hObj hAsid hShoot (hConsist c e hmemOld)
  · have hpre : e ∈ (tlbOnCore st c').entries := by
      rw [tlbInsertOnCore_tlbOnCore_ne st entry hcc] at he; exact he
    exact tlbEntryOk_of_frame_eq hObj hAsid hShoot (hConsist c' e hpre)

-- ============================================================================
-- SM7.C.6 — tlbShootdown_invalidates_perCore (Theorem 3.3.1, mounted)
-- ============================================================================

/-- **WS-SM SM7.C.6** (`tlbShootdown_invalidates_perCore`): the corollary
of Theorem 3.3.1 (`tlbShootdownBroadcast_invalidatesAllCores`) on the
mounted per-core field.  After a `tlbInvalidateOnAllCores` whose target
set covers every non-initiator core, **no core** retains any entry the
operand covers — the SMP-C4 use-after-unmap closure at the per-core TLB
model.  The proof is the mechanical instantiation the SM7.B design
promised: `tlbInvalidateOnAllCores`'s post-state per-core views are
exactly the `shootdownRoundViews` vector Theorem 3.3.1 quantifies over. -/
theorem tlbShootdown_invalidates_perCore
    (st : SystemState) (initiator : CoreId) {targets : List CoreId}
    (hcov : ∀ c : CoreId, c ≠ initiator → c ∈ targets)
    (op : TlbInvalidation) {st' : SystemState}
    {sgis : List (CoreId × SgiKind)}
    (h : tlbInvalidateOnAllCores st initiator targets op = some (st', sgis)) :
    ∀ (c : CoreId) {e : TlbEntry}, tlbEntryMatches op e = true →
      e ∉ (tlbOnCore st' c).entries := by
  intro c e he
  simp only [tlbOnCore, tlbInvalidateOnAllCores_perCoreTlb h]
  exact tlbShootdownBroadcast_invalidatesAllCores st.perCoreTlb initiator hcov op c he

-- ============================================================================
-- SM7.C.7 — tlbConsistency_cross_subsystem (the memory-subsystem capstone)
-- ============================================================================

/-- **WS-SM SM7.C.7** (`tlbConsistency_cross_subsystem`): the
cross-subsystem capstone tying the SM7.B **shootdown protocol**, the
SM7.C **per-core TLB model**, and the **VSpace page tables**.  A covering
cross-core invalidation, applied to a per-core-consistent state:

1. **removes every covered (stale) entry on every core** — the SMP-C4
   safety guarantee (no core caches a translation the operand retired);
2. **preserves per-core consistency** — the broadcast frames the page
   tables (`objects` + `asidPools` ⇒ `resolveAsidRoot` unchanged) and
   only removes entries, so every core's surviving view still matches the
   page tables.

Together: the shootdown subsystem keeps the per-core TLB model coherent
with the VSpace subsystem across cores.  This is the memory-subsystem
(protocol × TLB-model × page-table) analogue of the kernel-subsystem
`crossSubsystemInvariant` bridges. -/
theorem tlbConsistency_cross_subsystem
    (st : SystemState) (initiator : CoreId) {targets : List CoreId}
    (hq : shootdownQuiescent st.tlbShootdown)
    (hcov : ∀ c : CoreId, c ≠ initiator → c ∈ targets)
    (op : TlbInvalidation)
    (hConsist : tlbInvalidationConsistent_perCore st)
    {st' : SystemState} {sgis : List (CoreId × SgiKind)}
    (h : tlbInvalidateOnAllCores st initiator targets op = some (st', sgis)) :
    (∀ (c : CoreId) {e : TlbEntry}, tlbEntryMatches op e = true →
        e ∉ (tlbOnCore st' c).entries) ∧
    tlbInvalidationConsistent_perCore st' := by
  refine ⟨tlbShootdown_invalidates_perCore st initiator hcov op h, ?_⟩
  intro c e he
  -- The op only removes; the broadcast frames the page tables.  From a
  -- quiescent state every pre-entry is consistent, so every survivor is too.
  have hpre : e ∈ (tlbOnCore st c).entries := by
    simp only [tlbOnCore] at he ⊢
    rw [tlbInvalidateOnAllCores_perCoreTlb h, shootdownRoundViews_get] at he
    split at he
    · exact mem_of_mem_applyTlbInvalidation he
    · exact he
  refine Or.inl (tlbEntryConsistent_of_frame
    (tlbInvalidateOnAllCores_objects h) (tlbInvalidateOnAllCores_asidPools h) ?_)
  exact tlbEntryConsistent_of_ok_of_quiescent hq (hConsist c e hpre)

-- ============================================================================
-- SM7.C.4 (total form) — tlbInvalidateOnAllCoresCoalescing
-- ============================================================================

/-- **WS-SM SM7.C.4** (SM7.F, PR #844 review-3): the *faithful* per-core view
step of the coalescing round.  Each target retires the operand the round
actually posts to it: `op` when the enqueue fits, but a **full flush**
(`.vmalle1`) when that target's queue was already at capacity so the posting
coalesced to a `.vmalle1` (matching `enqueueShootdownOrCoalesce`, whose
overflow branch replaces the whole queue with one `.vmalle1`).  The initiator
retires `op` locally.

The overflow decision **threads the evolving shootdown state** `sd` alongside
the views — exactly mirroring `postShootdownRoundCoalescing` — so a *duplicate*
target that reaches capacity only on its second visit is correctly full-flushed
(the fix for PR #844 review-3: consulting the fixed pre-round state would apply
`op` twice and leave an op-unrelated entry the handler would drain).  Pass the
round's actual posting base (`beginShootdownRoundFor sd`) so the threaded state
tracks the real per-target queues.  On any non-overflowing base (in particular
every base from which the strict form's posting fold succeeds) this collapses to
`shootdownRoundViews` (`shootdownRoundViewsCoalescing_eq_shootdownRoundViews`).

**WS-SM SM7.F.3**: the posted descriptor is an explicit parameter rather
than rebuilt from `sd`, because `sd` here is the round's *opened* base
(`beginShootdownRoundFor …`) while the descriptor's generation belongs to
the state the round was opened *from*.  The view outcome does not depend
on the descriptor's contents at all — only the queue *lengths* the
threading tracks — but naming it keeps this fold operand-for-operand
identical to `postShootdownRoundCoalescing`, which is the property the
`_eq_strict` bridge rests on. -/
def shootdownRoundViewsCoalescing (views : Vector TlbState numCores)
    (sd : TlbShootdownState) (d : TlbShootdownDescriptor) (initiator : CoreId)
    (targets : List CoreId) (op : TlbInvalidation) : Vector TlbState numCores :=
  (targets.foldl
    (fun (p : Vector TlbState numCores × TlbShootdownState) c =>
      (setTlbViewOnCore p.1 c (applyTlbInvalidation (p.1.get c)
        (if maxPendingPerCore ≤ (p.2.pendingOnCore c).length
         then TlbInvalidation.vmalle1 else op)),
       enqueueShootdownOrCoalesce p.2 c d))
    (setTlbViewOnCore views initiator
      (applyTlbInvalidation (views.get initiator) op), sd)).1

/-- **WS-SM SM7.F** (fold lemma): whenever the posting fold succeeds (every
enqueue in it fit — no coalescing), every target's effective operand is `op` at
its visit, so the threaded coalescing view fold's view part equals the plain
`op` fold.  Threading `sd` handles duplicates: a duplicate that would overflow
on a later visit makes the *posting fold* fail, so it is excluded here. -/
theorem foldl_shootdownRoundViewsCoalescing_eq (d : TlbShootdownDescriptor)
    (op : TlbInvalidation) :
    ∀ (targets : List CoreId) (base : Vector TlbState numCores)
      (sd : TlbShootdownState),
      (targets.foldlM (fun s c => enqueueShootdown s c d) sd).isSome →
      (targets.foldl
        (fun (p : Vector TlbState numCores × TlbShootdownState) c =>
          (setTlbViewOnCore p.1 c (applyTlbInvalidation (p.1.get c)
            (if maxPendingPerCore ≤ (p.2.pendingOnCore c).length
             then TlbInvalidation.vmalle1 else op)),
           enqueueShootdownOrCoalesce p.2 c d))
        (base, sd)).1 =
      targets.foldl (fun vs c =>
        setTlbViewOnCore vs c (applyTlbInvalidation (vs.get c) op)) base := by
  intro targets
  induction targets with
  | nil => intro base _ _; rfl
  | cons t ts ih =>
    intro base sd hsucc
    rw [List.foldlM_cons] at hsucc
    cases henq : enqueueShootdown sd t d with
    | none => rw [henq] at hsucc; simp at hsucc
    | some sd1 =>
      have ht : (sd.pendingOnCore t).length < maxPendingPerCore := by
        unfold enqueueShootdown at henq
        split at henq
        · assumption
        · simp at henq
      rw [henq] at hsucc
      rw [List.foldl_cons, List.foldl_cons]
      rw [if_neg (show ¬ maxPendingPerCore ≤ (sd.pendingOnCore t).length by omega)]
      have hcoal : enqueueShootdownOrCoalesce sd t d = sd1 := by
        unfold enqueueShootdownOrCoalesce; rw [henq]
      rw [hcoal]
      exact ih _ sd1 hsucc

/-- **WS-SM SM7.F**: on a base whose posting fold succeeds (no overflow) the
faithful coalescing view equals the plain `shootdownRoundViews` — the two forms
agree exactly where the strict `tlbInvalidateOnAllCores` succeeds (the
divergence is *only* the overflow full-flush the finding asked for). -/
theorem shootdownRoundViewsCoalescing_eq_shootdownRoundViews
    (views : Vector TlbState numCores) (sd : TlbShootdownState)
    (d : TlbShootdownDescriptor) (initiator : CoreId) (targets : List CoreId)
    (op : TlbInvalidation)
    (hsucc : (targets.foldlM (fun s c => enqueueShootdown s c d) sd).isSome) :
    shootdownRoundViewsCoalescing views sd d initiator targets op =
      shootdownRoundViews views initiator targets op := by
  unfold shootdownRoundViewsCoalescing shootdownRoundViews
  exact foldl_shootdownRoundViewsCoalescing_eq d op targets _ sd hsucc

/-- **WS-SM SM7.F**: a successful `enqueueShootdown` posting fold means every
target's pre-fold queue was below capacity — a target at capacity would make
its own enqueue fail closed (`none`), short-circuiting the fold.  (Duplicate
targets are covered: a duplicate's *first* visit sees the pre-fold queue, so
its success bounds the pre-fold length.) -/
theorem foldlM_enqueueShootdown_pre_lt {d : TlbShootdownDescriptor} :
    ∀ {targets : List CoreId} {st : TlbShootdownState},
      (targets.foldlM (fun s c => enqueueShootdown s c d) st).isSome →
      ∀ c ∈ targets, (st.pendingOnCore c).length < maxPendingPerCore := by
  intro targets
  induction targets with
  | nil => intro _ _ c hc; simp at hc
  | cons t ts ih =>
    intro st hsome c hc
    rw [List.foldlM_cons] at hsome
    cases henq : enqueueShootdown st t d with
    | none => rw [henq] at hsome; simp at hsome
    | some st1 =>
      have ht : (st.pendingOnCore t).length < maxPendingPerCore := by
        unfold enqueueShootdown at henq
        split at henq
        · assumption
        · simp at henq
      rw [henq] at hsome
      -- `some st1 >>= k` reduces to `k st1` definitionally in `Option`,
      -- so `hsome` is the tail fold's `isSome`.
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact ht
      · have hIH := ih hsome c hmem
        by_cases hct : c = t
        · subst hct; exact ht
        · rwa [enqueueShootdown_frame_pending henq hct] at hIH

/-- **WS-SM SM7.C.4** (total form): the coalescing cross-core invalidation
— the analogue of the SM7.B `tlbShootdownBroadcastCoalescing` for the
per-core model.  Unlike the strict `tlbInvalidateOnAllCores` (fail-closed
`none` on a full queue), this **never fails**: at capacity the posting
collapses to a covered full flush (`postShootdownRoundCoalescing`), so a
live caller that batches past `maxPendingPerCore` can never fail a syscall.
The per-core view evolution is the *faithful* `shootdownRoundViewsCoalescing`
(SM7.F, PR #844 review-3): where a target overflowed, its view is full-flushed
to match the coalesced `.vmalle1`, not merely `op`-invalidated.  The two forms
agree wherever the strict form succeeds (no overflow —
`tlbInvalidateOnAllCoresCoalescing_eq_strict`). -/
def tlbInvalidateOnAllCoresCoalescing (st : SystemState) (initiator : CoreId)
    (targets : List CoreId) (op : TlbInvalidation) :
    SystemState × List (CoreId × SgiKind) :=
  ({ tlbShootdownBroadcastCoalescing st initiator targets op with
      perCoreTlb := shootdownRoundViewsCoalescing st.perCoreTlb
        (beginShootdownRoundFor st.tlbShootdown initiator targets)
        (roundDescriptor st.tlbShootdown initiator op)
        initiator targets op },
    targets.map (fun c => (c, SgiKind.tlbShootdownReq)))

/-- **WS-SM SM7.C.4**: the coalescing form's per-core views are the faithful
`shootdownRoundViewsCoalescing` vector (full flush on overflow), threaded from
the round's real posting base (`beginShootdownRoundFor`). -/
theorem tlbInvalidateOnAllCoresCoalescing_perCoreTlb (st : SystemState)
    (initiator : CoreId) (targets : List CoreId) (op : TlbInvalidation) :
    (tlbInvalidateOnAllCoresCoalescing st initiator targets op).1.perCoreTlb =
      shootdownRoundViewsCoalescing st.perCoreTlb
        (beginShootdownRoundFor st.tlbShootdown initiator targets)
        (roundDescriptor st.tlbShootdown initiator op)
        initiator targets op := rfl

/-- **WS-SM SM7.C.4**: the coalescing form frames the page-table
subsystem — objects and the ASID table are unchanged (the coalescing
broadcast touches only `tlbShootdown`, and the view update only
`perCoreTlb`). -/
theorem tlbInvalidateOnAllCoresCoalescing_frame (st : SystemState)
    (initiator : CoreId) (targets : List CoreId) (op : TlbInvalidation) :
    (tlbInvalidateOnAllCoresCoalescing st initiator targets op).1.objects =
      st.objects ∧
    (tlbInvalidateOnAllCoresCoalescing st initiator targets op).1.asidPools =
      st.asidPools := ⟨rfl, rfl⟩

/-- **WS-SM SM7.C.4**: wherever the strict `tlbInvalidateOnAllCores`
succeeds (always from a quiescent state), the coalescing form commits the
identical state and SGI list — the theorems quantify over the strict form,
the runtime posts through the total form. -/
theorem tlbInvalidateOnAllCoresCoalescing_eq_strict {st st' : SystemState}
    {initiator : CoreId} {targets : List CoreId} {op : TlbInvalidation}
    {sgis : List (CoreId × SgiKind)}
    (h : tlbInvalidateOnAllCores st initiator targets op = some (st', sgis)) :
    tlbInvalidateOnAllCoresCoalescing st initiator targets op = (st', sgis) := by
  obtain ⟨posted, hb, hst⟩ := tlbInvalidateOnAllCores_spec h
  have hsgi := tlbInvalidateOnAllCores_sgis h
  -- strict success ⇒ the round's posting fold succeeds (no coalescing) ⇒ the
  -- faithful threaded view collapses to the plain op fold.
  have hfold : (targets.foldlM
      (fun s c => enqueueShootdown s c (roundDescriptor st.tlbShootdown initiator op))
      (beginShootdownRoundFor st.tlbShootdown initiator targets)).isSome := by
    unfold tlbShootdownBroadcast at hb
    cases hf : targets.foldlM
        (fun s c => enqueueShootdown s c (roundDescriptor st.tlbShootdown initiator op))
        (beginShootdownRoundFor st.tlbShootdown initiator targets) with
    | none => rw [hf] at hb; simp at hb
    | some _ => rfl
  unfold tlbInvalidateOnAllCoresCoalescing
  rw [shootdownRoundViewsCoalescing_eq_shootdownRoundViews st.perCoreTlb
        (beginShootdownRoundFor st.tlbShootdown initiator targets)
        (roundDescriptor st.tlbShootdown initiator op)
        initiator targets op hfold,
      tlbShootdownBroadcastCoalescing_eq_strict hb, hst, hsgi]

-- ============================================================================
-- SM7.C.5 (runtime checkability) — decidable per-core consistency
-- ============================================================================

/-- **WS-SM SM7.C.5**: an executable Boolean check of single-view TLB
consistency.  The `∀ rootId root, resolveAsidRoot … = some … → …` clause of
`tlbConsistent` is not `Fintype`-decidable (`ObjId`/`VSpaceRoot` are
infinite), so a `Decidable` instance needs this computable witness: for
each cached entry, if its ASID resolves to a root the cached mapping must
match the root's lookup; an entry whose ASID resolves to nothing is
vacuously consistent. -/
def tlbConsistentCheck (st : SystemState) (tlb : TlbState) : Bool :=
  tlb.entries.all (fun e =>
    match resolveAsidRoot st e.asid with
    | some (_, root) => VSpaceRoot.lookup root e.vaddr == some (e.paddr, e.perms)
    | none => true)

/-- **WS-SM SM7.C.5**: the executable check is sound *and* complete for
`tlbConsistent` — it decides it. -/
theorem tlbConsistentCheck_iff (st : SystemState) (tlb : TlbState) :
    tlbConsistentCheck st tlb = true ↔ tlbConsistent st tlb := by
  unfold tlbConsistentCheck tlbConsistent
  rw [List.all_eq_true]
  constructor
  · intro h e hMem rootId root hResolve
    have he := h e hMem
    rw [hResolve] at he
    simpa using he
  · intro h e hMem
    cases hR : resolveAsidRoot st e.asid with
    | none => rfl
    | some pair =>
        obtain ⟨rootId, root⟩ := pair
        simp only [beq_iff_eq]
        exact h e hMem rootId root hR

instance (st : SystemState) (tlb : TlbState) : Decidable (tlbConsistent st tlb) :=
  decidable_of_iff _ (tlbConsistentCheck_iff st tlb)

/-- **WS-SM SM7.C.5**: an executable Boolean check of single-entry
consistency (the per-entry kernel of `tlbConsistentCheck`). -/
def tlbEntryConsistentCheck (st : SystemState) (e : TlbEntry) : Bool :=
  match resolveAsidRoot st e.asid with
  | some (_, root) => VSpaceRoot.lookup root e.vaddr == some (e.paddr, e.perms)
  | none => false

/-- **WS-SM SM7.C.5**: the per-entry consistency check decides `tlbEntryConsistent`
(SM7.F: an unresolvable ASID checks `false` — a stale use-after-retype entry). -/
theorem tlbEntryConsistentCheck_iff (st : SystemState) (e : TlbEntry) :
    tlbEntryConsistentCheck st e = true ↔ tlbEntryConsistent st e := by
  unfold tlbEntryConsistentCheck tlbEntryConsistent
  cases hR : resolveAsidRoot st e.asid with
  | none => simp
  | some pair =>
      obtain ⟨rId, rt⟩ := pair
      simp only [beq_iff_eq]
      constructor
      · intro h; exact ⟨rId, rt, rfl, h⟩
      · rintro ⟨rid, r, hres, hlk⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl⟩ := hres; exact hlk

/-- **WS-SM SM7.C.5** (SM7.F.2): an executable Boolean check of the per-entry
*admissibility* predicate `tlbEntryOk` — consistent, or covered by a pending
descriptor for `c`. -/
def tlbEntryOkCheck (st : SystemState) (c : CoreId) (e : TlbEntry) : Bool :=
  tlbEntryConsistentCheck st e ||
    (st.tlbShootdown.pendingOnCore c).any (fun desc => tlbEntryMatches desc.op e)

/-- **WS-SM SM7.C.5**: the per-entry admissibility check decides `tlbEntryOk`. -/
theorem tlbEntryOkCheck_iff (st : SystemState) (c : CoreId) (e : TlbEntry) :
    tlbEntryOkCheck st c e = true ↔ tlbEntryOk st c e := by
  unfold tlbEntryOkCheck tlbEntryOk
  rw [Bool.or_eq_true, tlbEntryConsistentCheck_iff, List.any_eq_true]

/-- **WS-SM SM7.C.5** (SM7.F.2): an executable Boolean check of the pending-aware
per-core invariant — every core's every entry is admissible.  This is what
makes the **13th `proofLayerInvariantBundle` conjunct** runtime-verifiable,
exactly as the 12th (`pendingBounded`) is (`SmpTlbShootdownSuite` §5 probes it
on concrete states). -/
def tlbInvalidationConsistentCheck_perCore (st : SystemState) : Bool :=
  allCores.all (fun c => (tlbOnCore st c).entries.all (fun e => tlbEntryOkCheck st c e))

/-- **WS-SM SM7.C.5**: the per-core check decides the per-core invariant. -/
theorem tlbInvalidationConsistentCheck_perCore_iff (st : SystemState) :
    tlbInvalidationConsistentCheck_perCore st = true ↔
      tlbInvalidationConsistent_perCore st := by
  unfold tlbInvalidationConsistentCheck_perCore tlbInvalidationConsistent_perCore
  have hmem : ∀ c : CoreId, c ∈ allCores := by intro c; simp [allCores]
  constructor
  · intro h c e he
    rw [← tlbEntryOkCheck_iff]
    rw [List.all_eq_true] at h
    have hc := h c (hmem c)
    rw [List.all_eq_true] at hc
    exact hc e he
  · intro h
    rw [List.all_eq_true]
    intro c _
    rw [List.all_eq_true]
    intro e he
    rw [tlbEntryOkCheck_iff]
    exact h c e he

instance (st : SystemState) : Decidable (tlbInvalidationConsistent_perCore st) :=
  decidable_of_iff _ (tlbInvalidationConsistentCheck_perCore_iff st)

-- ============================================================================
-- SM7.C operational layer — the per-core drain the live seam runs
--
-- SM7.B's live shootdown handler (`handleTlbShootdownReqOnCore`) and its
-- round evolve the single boot-core view `SystemState.tlb`.  This layer is
-- the *per-core* generalisation: each core's handler drains *its own*
-- posted queue onto *its own* `perCoreTlb` view, so the mounted field
-- evolves by the REAL per-descriptor drain — not a parallel argument-driven
-- re-computation.  It is what the live `completeShootdownRounds` seam runs,
-- and its per-core view result is proven **equal** to the abstract
-- `shootdownRoundViews` vector Theorem 3.3.1 quantifies over.
-- ============================================================================

/-- **WS-SM SM7.C**: the SM7.B single-view handler frames the per-core TLB
model — it writes `st.tlb` and `st.tlbShootdown`, never `perCoreTlb`. -/
@[simp] theorem handleTlbShootdownReqOnCore_perCoreTlb_eq (st : SystemState)
    (c : CoreId) :
    (handleTlbShootdownReqOnCore st c).perCoreTlb = st.perCoreTlb := rfl

/-- **WS-SM SM7.C** (operational per-core handler): the `.tlbShootdownReq`
handler on the per-core model.  Runs the SM7.B single-view handler (drain
`c`'s queue, retire the drained operands on `st.tlb`, acknowledge `c`) AND
retires the *same* drained operands on core `c`'s own `perCoreTlb` view.
The two commit the identical `tlb` / `tlbShootdown` effect, so wiring it
into the live seam is trace-safe; the per-core drain is what makes
`perCoreTlb` operative. -/
def handleTlbShootdownReqOnCorePerCore (st : SystemState) (c : CoreId) :
    SystemState :=
  setTlbOnCore (handleTlbShootdownReqOnCore st c) c
    (applyTlbInvalidations (tlbOnCore st c)
      ((drainShootdowns st.tlbShootdown c).1.map (·.op)))

/-- **WS-SM SM7.C**: the per-core handler's `tlb` effect is exactly the
SM7.B single-view handler's (the trace-safety anchor). -/
@[simp] theorem handleTlbShootdownReqOnCorePerCore_tlb_eq (st : SystemState)
    (c : CoreId) :
    (handleTlbShootdownReqOnCorePerCore st c).tlb =
      (handleTlbShootdownReqOnCore st c).tlb := rfl

/-- **WS-SM SM7.C**: the per-core handler's shootdown-state effect is
exactly the SM7.B single-view handler's. -/
@[simp] theorem handleTlbShootdownReqOnCorePerCore_tlbShootdown_eq
    (st : SystemState) (c : CoreId) :
    (handleTlbShootdownReqOnCorePerCore st c).tlbShootdown =
      (handleTlbShootdownReqOnCore st c).tlbShootdown := rfl

/-- **WS-SM SM7.C**: the per-core handler retires `c`'s drained operands on
`c`'s own view. -/
theorem handleTlbShootdownReqOnCorePerCore_tlbOnCore_self (st : SystemState)
    (c : CoreId) :
    tlbOnCore (handleTlbShootdownReqOnCorePerCore st c) c =
      applyTlbInvalidations (tlbOnCore st c)
        ((drainShootdowns st.tlbShootdown c).1.map (·.op)) := by
  simp [handleTlbShootdownReqOnCorePerCore]

/-- **WS-SM SM7.C**: the per-core handler leaves every other core's view
untouched — a handler is a local (this-core) event. -/
theorem handleTlbShootdownReqOnCorePerCore_tlbOnCore_ne (st : SystemState)
    {c c' : CoreId} (h : c ≠ c') :
    tlbOnCore (handleTlbShootdownReqOnCorePerCore st c) c' = tlbOnCore st c' := by
  rw [handleTlbShootdownReqOnCorePerCore, setTlbOnCore_tlbOnCore_ne _ _ h]
  simp only [tlbOnCore, handleTlbShootdownReqOnCore_perCoreTlb_eq]

/-- **WS-SM SM7.C**: the per-core handler's `perCoreTlb` effect as a single
per-core-view write (the SM4.B path-a `set` form the fold reasons over). -/
theorem handleTlbShootdownReqOnCorePerCore_perCoreTlb (st : SystemState)
    (c : CoreId) :
    (handleTlbShootdownReqOnCorePerCore st c).perCoreTlb =
      setTlbViewOnCore st.perCoreTlb c
        (applyTlbInvalidations (tlbOnCore st c)
          ((drainShootdowns st.tlbShootdown c).1.map (·.op))) := by
  simp only [handleTlbShootdownReqOnCorePerCore, setTlbOnCore,
    handleTlbShootdownReqOnCore_perCoreTlb_eq, setTlbViewOnCore]

/-- **WS-SM SM7.C** (operational fidelity / non-vacuity bridge): on a state
whose queue at `c` is exactly the round's posted descriptor — what
`tlbShootdownBroadcast_posts_singleton` establishes — the per-core handler's
real drain retires exactly one application of the round's operand on `c`'s
view.  This ties the REAL per-core drain to the abstract `shootdownRoundViews`
step (`applyTlbInvalidation (view c) op`); it is *not* an axiomatised
re-computation. -/
theorem handleTlbShootdownReqOnCorePerCore_applies_posted_op {st : SystemState}
    {c : CoreId} {op : TlbInvalidation}
    (hpend : (st.tlbShootdown.pendingOnCore c).map (·.op) = [op]) :
    tlbOnCore (handleTlbShootdownReqOnCorePerCore st c) c =
      applyTlbInvalidation (tlbOnCore st c) op := by
  rw [handleTlbShootdownReqOnCorePerCore_tlbOnCore_self, drainShootdowns_fst,
      hpend]
  rfl

/-- **WS-SM SM7.C**: the per-core handler never adds an entry to any core's
view — every core's post-view is a subset of its pre-view (invalidation
only removes).  The monotonicity the consistency-preservation proof rides. -/
theorem handleTlbShootdownReqOnCorePerCore_subset (st : SystemState)
    (c c' : CoreId) {e : TlbEntry}
    (h : e ∈ (tlbOnCore (handleTlbShootdownReqOnCorePerCore st c) c').entries) :
    e ∈ (tlbOnCore st c').entries := by
  by_cases hcc : c = c'
  · subst hcc
    rw [handleTlbShootdownReqOnCorePerCore_tlbOnCore_self] at h
    exact mem_of_mem_applyTlbInvalidations h
  · rw [handleTlbShootdownReqOnCorePerCore_tlbOnCore_ne st hcc] at h
    exact h

/-- **WS-SM SM7.C**: the per-core handler touches only the TLB model + the
shootdown state — objects, the ASID table, scheduler, and machine frame, so
`resolveAsidRoot` is preserved. -/
theorem handleTlbShootdownReqOnCorePerCore_frame (st : SystemState)
    (c : CoreId) :
    (handleTlbShootdownReqOnCorePerCore st c).objects = st.objects ∧
    (handleTlbShootdownReqOnCorePerCore st c).asidPools = st.asidPools :=
  ⟨rfl, rfl⟩

/-- **WS-SM SM7.C**: the per-core handler preserves the per-core invariant
— it only removes entries, and it frames the page tables. -/
theorem handleTlbShootdownReqOnCorePerCore_preserves_tlbInvalidationConsistent_perCore
    (st : SystemState) (c : CoreId)
    (h : tlbInvalidationConsistent_perCore st) :
    tlbInvalidationConsistent_perCore (handleTlbShootdownReqOnCorePerCore st c) := by
  have hObj := (handleTlbShootdownReqOnCorePerCore_frame st c).1
  have hAsid := (handleTlbShootdownReqOnCorePerCore_frame st c).2
  intro c' e he
  have hpre : e ∈ (tlbOnCore st c').entries :=
    handleTlbShootdownReqOnCorePerCore_subset st c c' he
  by_cases hcc : c = c'
  · -- Core `c`'s queue is drained to empty, so the pending disjunct is gone:
    -- a survivor of the drain must be *consistent* (it was not covered by any
    -- drained pending descriptor, or it would have been removed).
    subst hcc
    rw [handleTlbShootdownReqOnCorePerCore_tlbOnCore_self] at he
    rcases h c e hpre with hCon | ⟨desc, hmemDesc, hmatch⟩
    · exact Or.inl (tlbEntryConsistent_of_frame hObj hAsid hCon)
    · exfalso
      have hopmem : desc.op ∈ (drainShootdowns st.tlbShootdown c).1.map (·.op) := by
        rw [drainShootdowns_fst]; exact List.mem_map_of_mem hmemDesc
      have hnot := applyTlbInvalidations_survivor_not_matched _ _ _ he desc.op hopmem
      rw [hnot] at hmatch
      exact absurd hmatch (by decide)
  · -- Every other core's view and its pending queue are untouched.
    refine tlbEntryOk_of_frame hObj hAsid ?_ (h c' e hpre)
    intro d hd
    rw [handleTlbShootdownReqOnCorePerCore_tlbShootdown_eq,
        handleTlbShootdownReqOnCore_tlbShootdown_eq,
        completeShootdownOnCore_frame_pending _ (Ne.symm hcc)]
    exact hd

/-- **WS-SM SM7.C** (the initiator's local step, per-core): the SM7.B
initiator local invalidation (step 3) lifted to also retire the operand on
the *initiator's own* `perCoreTlb` view. -/
def tlbShootdownLocalPerCore (st : SystemState) (initiator : CoreId)
    (op : TlbInvalidation) : SystemState :=
  setTlbOnCore (tlbShootdownLocal st op) initiator
    (applyTlbInvalidation (tlbOnCore st initiator) op)

/-- **WS-SM SM7.C**: the per-core local step's `tlb` effect equals the
SM7.B single-view local step's. -/
@[simp] theorem tlbShootdownLocalPerCore_tlb_eq (st : SystemState)
    (initiator : CoreId) (op : TlbInvalidation) :
    (tlbShootdownLocalPerCore st initiator op).tlb =
      (tlbShootdownLocal st op).tlb := rfl

/-- **WS-SM SM7.C**: the per-core local step frames the shootdown state. -/
@[simp] theorem tlbShootdownLocalPerCore_tlbShootdown_eq (st : SystemState)
    (initiator : CoreId) (op : TlbInvalidation) :
    (tlbShootdownLocalPerCore st initiator op).tlbShootdown =
      st.tlbShootdown := rfl

/-- **WS-SM SM7.C**: the per-core local step's `perCoreTlb` effect as a
single per-core-view write. -/
theorem tlbShootdownLocalPerCore_perCoreTlb (st : SystemState)
    (initiator : CoreId) (op : TlbInvalidation) :
    (tlbShootdownLocalPerCore st initiator op).perCoreTlb =
      setTlbViewOnCore st.perCoreTlb initiator
        (applyTlbInvalidation (tlbOnCore st initiator) op) := by
  simp only [tlbShootdownLocalPerCore, setTlbOnCore, setTlbViewOnCore]
  rfl

/-- **WS-SM SM7.C** (the per-core fold's view result): folding the per-core
handler over targets — each of which holds exactly the round's posted
descriptor (`(pendingOnCore c).map (·.op) = [op]`) — evolves `perCoreTlb`
by the abstract `shootdownRoundViews` per-target step over the *real*
drain.  This is the operational-fidelity lemma: the live per-core drain and
the abstract view vector coincide, step for step (not by shared arguments). -/
theorem foldl_handleTlbShootdownReqOnCorePerCore_perCoreTlb {op : TlbInvalidation} :
    ∀ (targets : List CoreId), targets.Nodup →
    ∀ (st : SystemState),
      (∀ c ∈ targets, (st.tlbShootdown.pendingOnCore c).map (·.op) = [op]) →
      (targets.foldl handleTlbShootdownReqOnCorePerCore st).perCoreTlb =
        targets.foldl (fun vs c =>
          setTlbViewOnCore vs c (applyTlbInvalidation (vs.get c) op))
          st.perCoreTlb := by
  intro targets
  induction targets with
  | nil => intro _ st _; rfl
  | cons t ts ih =>
    intro hnd st hpost
    rw [List.nodup_cons] at hnd
    obtain ⟨htnotin, htsnd⟩ := hnd
    rw [List.foldl_cons, List.foldl_cons]
    have hpost' : ∀ c ∈ ts,
        ((handleTlbShootdownReqOnCorePerCore st t).tlbShootdown.pendingOnCore c).map
          (·.op) = [op] := by
      intro c hc
      have hct : c ≠ t := fun h => htnotin (h ▸ hc)
      rw [handleTlbShootdownReqOnCorePerCore_tlbShootdown_eq,
          handleTlbShootdownReqOnCore_tlbShootdown_eq,
          completeShootdownOnCore_frame_pending _ hct]
      exact hpost c (List.mem_cons_of_mem _ hc)
    rw [ih htsnd (handleTlbShootdownReqOnCorePerCore st t) hpost']
    have ht : (st.tlbShootdown.pendingOnCore t).map (·.op) = [op] :=
      hpost t (List.mem_cons_self ..)
    have hstep : (handleTlbShootdownReqOnCorePerCore st t).perCoreTlb =
        setTlbViewOnCore st.perCoreTlb t
          (applyTlbInvalidation (st.perCoreTlb.get t) op) := by
      rw [handleTlbShootdownReqOnCorePerCore_perCoreTlb, drainShootdowns_fst, ht]
      rfl
    rw [hstep]

/-- **WS-SM SM7.C** (the per-core fold's `tlb`/`tlbShootdown` bridge): the
per-core handler fold and the SM7.B single-view handler fold produce the
*same* `tlb` and `tlbShootdown` from states that agree on those two fields
— the per-core drain adds nothing observable to the single-view model.
This is what makes swapping the live catch-up fold to the per-core handler
trace-safe. -/
theorem foldl_handleTlbShootdownReqOnCorePerCore_agrees :
    ∀ (targets : List CoreId) (s1 s2 : SystemState),
      s1.tlb = s2.tlb → s1.tlbShootdown = s2.tlbShootdown →
      (targets.foldl handleTlbShootdownReqOnCorePerCore s1).tlb =
        (targets.foldl handleTlbShootdownReqOnCore s2).tlb ∧
      (targets.foldl handleTlbShootdownReqOnCorePerCore s1).tlbShootdown =
        (targets.foldl handleTlbShootdownReqOnCore s2).tlbShootdown := by
  intro targets
  induction targets with
  | nil => intro s1 s2 h1 h2; exact ⟨h1, h2⟩
  | cons t ts ih =>
    intro s1 s2 h1 h2
    rw [List.foldl_cons, List.foldl_cons]
    refine ih (handleTlbShootdownReqOnCorePerCore s1 t)
      (handleTlbShootdownReqOnCore s2 t) ?_ ?_
    · simp only [handleTlbShootdownReqOnCorePerCore_tlb_eq,
        handleTlbShootdownReqOnCore_tlb_eq, h1, h2]
    · simp only [handleTlbShootdownReqOnCorePerCore_tlbShootdown_eq,
        handleTlbShootdownReqOnCore_tlbShootdown_eq, h2]

/-- **WS-SM SM7.C** (the per-core fold frames the page tables): folding the
per-core handler over any target list leaves `objects` and `asidPools`
unchanged. -/
theorem foldl_handleTlbShootdownReqOnCorePerCore_frame :
    ∀ (targets : List CoreId) (st : SystemState),
      (targets.foldl handleTlbShootdownReqOnCorePerCore st).objects = st.objects ∧
      (targets.foldl handleTlbShootdownReqOnCorePerCore st).asidPools = st.asidPools := by
  intro targets
  induction targets with
  | nil => intro st; exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    intro st
    rw [List.foldl_cons]
    obtain ⟨ho, ha⟩ := ih (handleTlbShootdownReqOnCorePerCore st t)
    exact ⟨ho.trans (handleTlbShootdownReqOnCorePerCore_frame st t).1,
           ha.trans (handleTlbShootdownReqOnCorePerCore_frame st t).2⟩

-- ============================================================================
-- SM7.C — Per-core handler commutativity (live catch-up order-independence)
-- ============================================================================
-- SM7.B proved the *single-view* handler commutes
-- (`handleTlbShootdownReqOnCore_comm`) so the catch-up fold's visit order is
-- a convention.  Since v0.32.81 the live `completeShootdownRounds` seam folds
-- the **per-core** handler, so the claim must hold for that handler: on real
-- hardware the targets take their `.tlbShootdownReq` SGIs concurrently and
-- retire in whatever order the GIC delivers them, while the model commits one
-- deterministic fold order.  These two theorems are what make the model's
-- order a faithful representative of every hardware interleaving.

/-- **WS-SM SM7.C**: the SM7.B single-view handler and a per-core view write
commute *definitionally* — the handler writes `tlb` / `tlbShootdown`, the
setter writes `perCoreTlb`, and the handler reads neither of the setter's
fields.  The field-disjointness lever of the commutativity proof below. -/
theorem handleTlbShootdownReqOnCore_setTlbOnCore_comm (st : SystemState)
    (a b : CoreId) (t : TlbState) :
    handleTlbShootdownReqOnCore (setTlbOnCore st a t) b =
      setTlbOnCore (handleTlbShootdownReqOnCore st b) a t := rfl

/-- **WS-SM SM7.C**: per-core `.tlbShootdownReq` handler steps at *distinct*
cores commute.  Each drains only its own queue, acknowledges only its own
flag, retires only its own per-core view, and the shared `tlb` retire-filters
intersect commutatively — so the live catch-up fold computes the same state
for every visit order, which is what lets one deterministic model fold stand
for every concurrent hardware interleaving.  The per-core analogue of
`handleTlbShootdownReqOnCore_comm` (SM7.B), for the handler the live seam
actually runs. -/
theorem handleTlbShootdownReqOnCorePerCore_comm {c₁ c₂ : CoreId} (h : c₁ ≠ c₂)
    (st : SystemState) :
    handleTlbShootdownReqOnCorePerCore (handleTlbShootdownReqOnCorePerCore st c₁) c₂ =
      handleTlbShootdownReqOnCorePerCore (handleTlbShootdownReqOnCorePerCore st c₂) c₁ := by
  -- Each side's *second* step reads the other core's pre-state view and queue
  -- (both framed by the first step), so the two per-core view writes are the
  -- same on both sides.
  have hview₂ : tlbOnCore (handleTlbShootdownReqOnCorePerCore st c₁) c₂ =
      tlbOnCore st c₂ := handleTlbShootdownReqOnCorePerCore_tlbOnCore_ne st h
  have hview₁ : tlbOnCore (handleTlbShootdownReqOnCorePerCore st c₂) c₁ =
      tlbOnCore st c₁ := handleTlbShootdownReqOnCorePerCore_tlbOnCore_ne st (Ne.symm h)
  have hq₂ : (drainShootdowns
      (handleTlbShootdownReqOnCorePerCore st c₁).tlbShootdown c₂).1 =
      (drainShootdowns st.tlbShootdown c₂).1 := by
    rw [drainShootdowns_fst, drainShootdowns_fst,
        handleTlbShootdownReqOnCorePerCore_tlbShootdown_eq,
        handleTlbShootdownReqOnCore_tlbShootdown_eq,
        completeShootdownOnCore_frame_pending st.tlbShootdown (Ne.symm h)]
  have hq₁ : (drainShootdowns
      (handleTlbShootdownReqOnCorePerCore st c₂).tlbShootdown c₁).1 =
      (drainShootdowns st.tlbShootdown c₁).1 := by
    rw [drainShootdowns_fst, drainShootdowns_fst,
        handleTlbShootdownReqOnCorePerCore_tlbShootdown_eq,
        handleTlbShootdownReqOnCore_tlbShootdown_eq,
        completeShootdownOnCore_frame_pending st.tlbShootdown h]
  show setTlbOnCore (handleTlbShootdownReqOnCore
      (setTlbOnCore (handleTlbShootdownReqOnCore st c₁) c₁ _) c₂) c₂ _ = _
  rw [handleTlbShootdownReqOnCore_setTlbOnCore_comm, hview₂, hq₂]
  show setTlbOnCore (setTlbOnCore (handleTlbShootdownReqOnCore
      (handleTlbShootdownReqOnCore st c₁) c₂) c₁ _) c₂ _ =
    setTlbOnCore (handleTlbShootdownReqOnCore
      (setTlbOnCore (handleTlbShootdownReqOnCore st c₂) c₂ _) c₁) c₁ _
  rw [handleTlbShootdownReqOnCore_setTlbOnCore_comm, hview₁, hq₁,
      setTlbOnCore_comm h, handleTlbShootdownReqOnCore_comm h]

/-- **WS-SM SM7.C**: adjacent-transposition form — swapping the first two
(distinct) targets of the per-core catch-up fold changes nothing.  With
`handleTlbShootdownReqOnCorePerCore_comm` this makes every visit order of a
`Nodup` target list compute the same state (by induction on adjacent
transpositions), the per-core analogue of
`foldl_handleTlbShootdownReqOnCore_swap`. -/
theorem foldl_handleTlbShootdownReqOnCorePerCore_swap {c₁ c₂ : CoreId}
    (h : c₁ ≠ c₂) (rest : List CoreId) (st : SystemState) :
    (c₁ :: c₂ :: rest).foldl handleTlbShootdownReqOnCorePerCore st =
      (c₂ :: c₁ :: rest).foldl handleTlbShootdownReqOnCorePerCore st := by
  simp only [List.foldl_cons]
  rw [handleTlbShootdownReqOnCorePerCore_comm h]

/-- **WS-SM SM7.C**: one complete shootdown round on the per-core model —
the SM7.B `shootdownRound` (broadcast → initiator local → target handlers)
with the initiator's local step and every target's handler evolving
`perCoreTlb` per-core.  This is the round the live `completeShootdownRounds`
seam runs; its `tlb`/`tlbShootdown` effect equals `shootdownRound`'s (the
bridge), and its `perCoreTlb` effect equals `shootdownRoundViews`. -/
def shootdownRoundPerCore (st : SystemState) (initiator : CoreId)
    (targets : List CoreId) (op : TlbInvalidation) : Option SystemState :=
  match tlbShootdownBroadcast st initiator targets op with
  | none => none
  | some (posted, _) =>
      some (targets.foldl handleTlbShootdownReqOnCorePerCore
        (tlbShootdownLocalPerCore posted initiator op))

/-- **WS-SM SM7.C** (decomposition): a successful per-core round is the
target-handler fold over the initiator's per-core local step on the
broadcast's posted state. -/
theorem shootdownRoundPerCore_spec {st final : SystemState}
    {initiator : CoreId} {targets : List CoreId} {op : TlbInvalidation}
    (h : shootdownRoundPerCore st initiator targets op = some final) :
    ∃ posted sgis, tlbShootdownBroadcast st initiator targets op = some (posted, sgis) ∧
      final = targets.foldl handleTlbShootdownReqOnCorePerCore
        (tlbShootdownLocalPerCore posted initiator op) := by
  unfold shootdownRoundPerCore at h
  cases hb : tlbShootdownBroadcast st initiator targets op with
  | none => rw [hb] at h; cases h
  | some pair =>
      obtain ⟨posted, psgis⟩ := pair
      rw [hb] at h; injection h with h
      exact ⟨posted, psgis, rfl, h.symm⟩

/-- **WS-SM SM7.C** (operative Theorem 3.3.1's view result): the per-core
round's `perCoreTlb` — evolved by the REAL per-descriptor drain — equals the
abstract `shootdownRoundViews` vector, so the mounted field's live evolution
IS the vector Theorem 3.3.1 quantifies over.  Requires the round to open
from quiescence with distinct targets (the SM7.B round-serialisation
regime). -/
theorem shootdownRoundPerCore_perCoreTlb {st final : SystemState}
    {initiator : CoreId} {targets : List CoreId} {op : TlbInvalidation}
    (hq : shootdownQuiescent st.tlbShootdown) (hnd : targets.Nodup)
    (h : shootdownRoundPerCore st initiator targets op = some final) :
    final.perCoreTlb = shootdownRoundViews st.perCoreTlb initiator targets op := by
  obtain ⟨posted, sgis, hb, hfinal⟩ := shootdownRoundPerCore_spec h
  subst hfinal
  -- Each target's queue in `posted` is exactly the round's descriptor.
  have hsingle : ∀ c ∈ targets,
      ((tlbShootdownLocalPerCore posted initiator op).tlbShootdown.pendingOnCore c).map
        (·.op) = [op] := by
    intro c hc
    rw [tlbShootdownLocalPerCore_tlbShootdown_eq,
        tlbShootdownBroadcast_posts_singleton hq hnd hb c hc]
    rfl
  rw [foldl_handleTlbShootdownReqOnCorePerCore_perCoreTlb targets hnd _ hsingle,
      tlbShootdownLocalPerCore_perCoreTlb]
  unfold shootdownRoundViews
  simp only [tlbOnCore, tlbShootdownBroadcast_perCoreTlb hb]

/-- **WS-SM SM7.C** (the bridge, A4): the per-core round's `tlb` effect is
exactly the SM7.B single-view `shootdownRound`'s — the two TLB models agree
on the boot-core-visible view for *every* round, not just at boot. -/
theorem shootdownRoundPerCore_tlb_eq {st : SystemState}
    {initiator : CoreId} {targets : List CoreId} {op : TlbInvalidation}
    {final finalSingle : SystemState}
    (h : shootdownRoundPerCore st initiator targets op = some final)
    (hs : shootdownRound st initiator targets op = some finalSingle) :
    final.tlb = finalSingle.tlb ∧ final.tlbShootdown = finalSingle.tlbShootdown := by
  obtain ⟨posted, sgis, hb, hfinal⟩ := shootdownRoundPerCore_spec h
  -- `shootdownRound` uses the same broadcast, so the same `posted`.
  have hs' : finalSingle = targets.foldl handleTlbShootdownReqOnCore
      (tlbShootdownLocal posted op) := by
    unfold shootdownRound at hs
    rw [hb] at hs; injection hs with hs; exact hs.symm
  subst hfinal; subst hs'
  exact foldl_handleTlbShootdownReqOnCorePerCore_agrees targets
    (tlbShootdownLocalPerCore posted initiator op) (tlbShootdownLocal posted op)
    rfl rfl

/-- **WS-SM SM7.C** (operative Theorem 3.3.1, `shootdownRoundPerCore`): after
a covering per-core round — the round the live seam runs — **no core**
retains any entry the operand covers.  This is Theorem 3.3.1 realised on the
mounted field by the real per-core drain: it composes
`shootdownRoundPerCore_perCoreTlb` (the drain equals the view vector) with
`tlbShootdownBroadcast_invalidatesAllCores` (the vector removes every
covered entry). -/
theorem shootdownRoundPerCore_invalidates_perCore {st final : SystemState}
    {initiator : CoreId} {targets : List CoreId} {op : TlbInvalidation}
    (hq : shootdownQuiescent st.tlbShootdown) (hnd : targets.Nodup)
    (hcov : ∀ c : CoreId, c ≠ initiator → c ∈ targets)
    (h : shootdownRoundPerCore st initiator targets op = some final) :
    ∀ (c : CoreId) {e : TlbEntry}, tlbEntryMatches op e = true →
      e ∉ (tlbOnCore final c).entries := by
  intro c e he
  simp only [tlbOnCore, shootdownRoundPerCore_perCoreTlb hq hnd h]
  exact tlbShootdownBroadcast_invalidatesAllCores st.perCoreTlb initiator hcov op c he

/-- **WS-SM SM7.C**: the per-core round frames the page tables. -/
theorem shootdownRoundPerCore_frame {st final : SystemState}
    {initiator : CoreId} {targets : List CoreId} {op : TlbInvalidation}
    (h : shootdownRoundPerCore st initiator targets op = some final) :
    final.objects = st.objects ∧ final.asidPools = st.asidPools := by
  obtain ⟨posted, sgis, hb, hfinal⟩ := shootdownRoundPerCore_spec h
  subst hfinal
  obtain ⟨ho, ha⟩ := foldl_handleTlbShootdownReqOnCorePerCore_frame targets
    (tlbShootdownLocalPerCore posted initiator op)
  refine ⟨ho.trans ?_, ha.trans ?_⟩
  · show posted.objects = st.objects; exact (tlbShootdownBroadcast_frame hb).1
  · show posted.asidPools = st.asidPools; exact tlbShootdownBroadcast_asidPools hb

/-- **WS-SM SM7.C**: the per-core round preserves the per-core invariant —
invalidation only removes entries and the round frames the page tables. -/
theorem shootdownRoundPerCore_preserves_tlbInvalidationConsistent_perCore
    {st final : SystemState} {initiator : CoreId} {targets : List CoreId}
    {op : TlbInvalidation}
    (hq : shootdownQuiescent st.tlbShootdown) (hnd : targets.Nodup)
    (hConsist : tlbInvalidationConsistent_perCore st)
    (h : shootdownRoundPerCore st initiator targets op = some final) :
    tlbInvalidationConsistent_perCore final := by
  intro c e he
  -- final.perCoreTlb.get c = shootdownRoundViews (st.perCoreTlb) …, which only removes.
  have hpre : e ∈ (tlbOnCore st c).entries := by
    simp only [tlbOnCore, shootdownRoundPerCore_perCoreTlb hq hnd h,
      shootdownRoundViews_get] at he
    split at he
    · exact mem_of_mem_applyTlbInvalidation he
    · exact he
  refine Or.inl (tlbEntryConsistent_of_frame
    (shootdownRoundPerCore_frame h).1 (shootdownRoundPerCore_frame h).2 ?_)
  exact tlbEntryConsistent_of_ok_of_quiescent hq (hConsist c e hpre)

-- ============================================================================
-- SM7.C live catch-up — the initiator's own per-core drain (PR #844 P1)
--
-- The live `completeShootdownRounds` fold drains every *non-initiator*
-- target's posted queue (`shootdownTargets execCore` excludes the initiator).
-- But the initiator's `tlbiForSharing` loop runs an inner-shareable broadcast,
-- which reaches the issuing PE too — so the initiator's own per-core view must
-- also retire the operands.  The scalar boot-core `st.tlb` was already retired
-- in the dispatch, so the initiator's per-core drain is `perCoreTlb`-only and
-- therefore trace-safe.  This closes the SM7.C.1 asymmetry the SM7.B single-view
-- model could not express (one `st.tlb` conflated all cores).
-- ============================================================================

/-- **WS-SM SM7.C** (initiator local drain, `perCoreTlb`-only): retire `ops` on
core `c`'s own per-core view.  The inner-shareable `tlbiForSharing` broadcast
reaches the issuing PE, so the initiator retires the operands on its own view;
the scalar `st.tlb` boot-core view was already retired in the dispatch, so this
touches `perCoreTlb` **only** (`st.tlb` / `st.tlbShootdown` frame — trace-safe). -/
noncomputable def drainInitiatorPerCoreView (st : SystemState) (c : CoreId)
    (ops : List TlbInvalidation) : SystemState :=
  setTlbOnCore st c (applyTlbInvalidations (tlbOnCore st c) ops)

/-- **WS-SM SM7.C**: the initiator drain is `perCoreTlb`-only — `st.tlb` frames. -/
@[simp] theorem drainInitiatorPerCoreView_tlb (st : SystemState) (c : CoreId)
    (ops : List TlbInvalidation) :
    (drainInitiatorPerCoreView st c ops).tlb = st.tlb := rfl

/-- **WS-SM SM7.C**: the initiator drain frames the shootdown state. -/
@[simp] theorem drainInitiatorPerCoreView_tlbShootdown (st : SystemState)
    (c : CoreId) (ops : List TlbInvalidation) :
    (drainInitiatorPerCoreView st c ops).tlbShootdown = st.tlbShootdown := rfl

/-- **WS-SM SM7.C**: the initiator drain frames the page-table subsystem. -/
theorem drainInitiatorPerCoreView_frame (st : SystemState) (c : CoreId)
    (ops : List TlbInvalidation) :
    (drainInitiatorPerCoreView st c ops).objects = st.objects ∧
    (drainInitiatorPerCoreView st c ops).asidPools = st.asidPools := ⟨rfl, rfl⟩

/-- **WS-SM SM7.C**: after the initiator drain, the initiator's own view has
retired the operands. -/
theorem drainInitiatorPerCoreView_tlbOnCore_self (st : SystemState) (c : CoreId)
    (ops : List TlbInvalidation) :
    tlbOnCore (drainInitiatorPerCoreView st c ops) c =
      applyTlbInvalidations (tlbOnCore st c) ops := by
  simp [drainInitiatorPerCoreView]

/-- WS-ZA ZA5.4: **the initiator's drain of one page invalidation** at
`(asid, vaddr)` — `drainInitiatorPerCoreView` of the encoded operand alone. -/
noncomputable def drainInitiatorPageOnCore (st : SystemState) (c : CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) : SystemState :=
  drainInitiatorPerCoreView st c [encodePageInvalidation asid vaddr]

/-- Does the page operand of encoded ASID `a` and address `v` cover `e`? -/
@[inline] def pageEntryMatches (a : UInt16) (v : UInt64) (e : TlbEntry) : Bool :=
  a == UInt16.ofNat e.asid.toNat && v == UInt64.ofNat e.vaddr.toNat

/-- Does the page operand of `a` and `v` cover any entry of `es`?  A first-order loop. -/
def anyPageEntryMatches (a : UInt16) (v : UInt64) : List TlbEntry → Bool
  | [] => false
  | e :: es => pageEntryMatches a v e || anyPageEntryMatches a v es

theorem anyPageEntryMatches_eq (a : UInt16) (v : UInt64) :
    ∀ es, anyPageEntryMatches a v es = anyTlbEntryMatches (.vae1 a v) es
  | [] => rfl
  | e :: es => by
    simp only [anyPageEntryMatches, anyTlbEntryMatches, anyPageEntryMatches_eq a v es]; rfl

/-- WS-ZA ZA5.4: the drain of the entries `m` covers over the entries `es` still
to visit, `kept` holding the entries kept so far (last first) and `spare` the
core's spare cells: a covered entry moves, with its list cell, onto the spares;
any other moves onto `kept`.  At the end core `c`'s view is `kept` turned back
into its order, and its spares are `spare`.  Each step moves a cell it was
handed, so the drain builds none (`tlbDrainLoop_eq`); specialised at each call,
so `m` is never built as a closure. -/
@[specialize] def tlbDrainLoop (st : SystemState) (c : CoreId) (m : TlbEntry → Bool)
    (kept spare : List TlbEntry) : List TlbEntry → SystemState
  | [] =>
    { st with
      perCoreTlb := st.perCoreTlb.set c.val { entries := kept.reverse } c.isLt
      perCoreTlbSpare := st.perCoreTlbSpare.set c.val (Squash.mk spare) c.isLt }
  | e :: es =>
    if m e then tlbDrainLoop st c m kept (e :: spare) es
    else tlbDrainLoop st c m (e :: kept) spare es

theorem tlbDrainLoop_eq (st : SystemState) (c : CoreId) (m : TlbEntry → Bool) :
    ∀ (es kept spare : List TlbEntry),
      tlbDrainLoop st c m kept spare es =
        setTlbOnCore st c { entries := kept.reverse ++ es.filter (fun e => !m e) }
  | [], kept, spare => by
    unfold tlbDrainLoop setTlbOnCore
    simp only [List.filter_nil, List.append_nil]
    cases st
    simp only [SystemState.mk.injEq, and_true, true_and]
    exact Vector.ext fun _ _ => Subsingleton.elim _ _
  | e :: es, kept, spare => by
    unfold tlbDrainLoop
    split
    · next h =>
      rw [tlbDrainLoop_eq st c m es kept (e :: spare), List.filter_cons]
      simp [h]
    · next h =>
      rw [tlbDrainLoop_eq st c m es (e :: kept) spare, List.filter_cons]
      simp [h]

/-- WS-ZA ZA5.4: core `c`'s view drained of the entries `m` covers: the view and
the spares are read before the view's slot is cleared, so the drain
(`tlbDrainLoop`) owns every cell it moves. -/
@[inline] def tlbDrainWith (st : SystemState) (c : CoreId) (m : TlbEntry → Bool) :
    SystemState :=
  let es := (tlbOnCore st c).entries
  let sp := st.perCoreTlbSpare.get c
  let st0 := setTlbOnCore st c { entries := [] }
  Quot.lift (fun spare => tlbDrainLoop st0 c m [] spare es)
    (fun x y _ => by dsimp only; rw [tlbDrainLoop_eq, tlbDrainLoop_eq]) sp

theorem tlbDrainWith_eq (st : SystemState) (c : CoreId) (m : TlbEntry → Bool) :
    tlbDrainWith st c m =
      setTlbOnCore st c { entries := (tlbOnCore st c).entries.filter (fun e => !m e) } := by
  unfold tlbDrainWith
  induction st.perCoreTlbSpare.get c using Squash.ind with
  | h l =>
    show tlbDrainLoop _ c m [] l _ = _
    rw [tlbDrainLoop_eq]
    unfold setTlbOnCore
    simp only [List.reverse_nil, List.nil_append, Vector.set_set]

/-- Does the operand of encoded ASID `a` cover `e`: the page at `v` of that
ASID when `page`, every page of it otherwise?  The page form is
`pageEntryMatches`, the ASID form `asidEntryMatches`. -/
@[inline] def operandEntryMatches (a : UInt16) (page : Bool) (v : UInt64) (e : TlbEntry) :
    Bool :=
  a == UInt16.ofNat e.asid.toNat && (!page || v == UInt64.ofNat e.vaddr.toNat)

/-- Does the ASID operand of encoded ASID `a` cover `e`? -/
@[inline] def asidEntryMatches (a : UInt16) (e : TlbEntry) : Bool :=
  a == UInt16.ofNat e.asid.toNat

/-- Does the ASID operand of `a` cover any entry of `es`?  A first-order loop. -/
def anyAsidEntryMatches (a : UInt16) : List TlbEntry → Bool
  | [] => false
  | e :: es => asidEntryMatches a e || anyAsidEntryMatches a es

theorem anyAsidEntryMatches_eq (a : UInt16) :
    ∀ es, anyAsidEntryMatches a es = anyTlbEntryMatches (.aside1 a) es
  | [] => rfl
  | e :: es => by
    simp only [anyAsidEntryMatches, anyTlbEntryMatches, anyAsidEntryMatches_eq a es]; rfl

/-- WS-ZA ZA5.4, WS-SX SX42.1: core `c`'s view drained of the operand of
encoded ASID `a` (the page at `v` when `page`, the whole ASID otherwise), out
of line (`tlbDrainWith`).  One drain serves both operands, so neither builds
its operand as a value. -/
@[noinline] def tlbDrainOperand (st : SystemState) (c : CoreId) (a : UInt16) (page : Bool)
    (v : UInt64) : SystemState :=
  tlbDrainWith st c (operandEntryMatches a page v)

theorem tlbDrainOperand_eq (st : SystemState) (c : CoreId) (a : UInt16) (page : Bool)
    (v : UInt64) :
    tlbDrainOperand st c a page v =
      setTlbOnCore st c
        { entries := (tlbOnCore st c).entries.filter
            (fun e => !operandEntryMatches a page v e) } :=
  tlbDrainWith_eq st c _

/-- Writing core `c`'s view back as it is leaves the state as it is. -/
theorem setTlbOnCore_tlbOnCore (st : SystemState) (c : CoreId) :
    setTlbOnCore st c (tlbOnCore st c) = st := by
  unfold setTlbOnCore tlbOnCore
  cases st
  simp only [SystemState.mk.injEq, and_true, true_and]
  apply Vector.ext
  intro i hi
  by_cases e : i = c.val
  · subst e; simp [SeLe4n.PerCoreVector.get_eq_getElem]
  · simp [Ne.symm e]

/-- WS-ZA ZA5.4: core `c`'s view with invalidation `op` retired, out of line: a
view `op` does not touch is left where it is, and one it touches is drained in
place, its covered entries' cells becoming the core's spares (`tlbDrainWith`). -/
@[noinline] def tlbRetireOnCore (st : SystemState) (c : CoreId) (op : TlbInvalidation) :
    SystemState :=
  if anyTlbEntryMatches op (tlbOnCore st c).entries then
    tlbDrainWith st c (tlbEntryMatches op)
  else st

theorem tlbRetireOnCore_eq (st : SystemState) (c : CoreId) (op : TlbInvalidation) :
    tlbRetireOnCore st c op = setTlbOnCore st c (applyTlbInvalidation (tlbOnCore st c) op) := by
  unfold tlbRetireOnCore applyTlbInvalidation
  split
  · exact tlbDrainWith_eq st c _
  · next h =>
    rw [Bool.not_eq_true, anyTlbEntryMatches_eq_false] at h
    rw [List.filter_eq_self.2 (fun e he => by simp [h e he])]
    exact (setTlbOnCore_tlbOnCore st c).symm

@[csimp] theorem tlbInvalidateOnCore_eq_retire : @tlbInvalidateOnCore = @tlbRetireOnCore := by
  funext st c op
  exact (tlbRetireOnCore_eq st c op).symm

/-- WS-ZA ZA5.4: core `c`'s view with every operand of `ops` retired in turn,
each in place (`tlbRetireOnCore`), so every entry an operand covers becomes one
of the core's spares. -/
def tlbRetireOpsOnCore (st : SystemState) (c : CoreId) :
    List TlbInvalidation → SystemState
  | [] => st
  | op :: ops => tlbRetireOpsOnCore (tlbRetireOnCore st c op) c ops

theorem tlbRetireOpsOnCore_eq (c : CoreId) :
    ∀ (st : SystemState) (ops : List TlbInvalidation),
      tlbRetireOpsOnCore st c ops = setTlbOnCore st c (applyTlbInvalidations (tlbOnCore st c) ops)
  | st, [] => (setTlbOnCore_tlbOnCore st c).symm
  | st, op :: ops => by
    unfold tlbRetireOpsOnCore
    rw [tlbRetireOpsOnCore_eq c _ ops, tlbRetireOnCore_eq, setTlbOnCore_tlbOnCore_self]
    unfold setTlbOnCore applyTlbInvalidations
    simp only [Vector.set_set, List.foldl_cons]

/-- WS-ZA ZA5.4: the initiator's drain of a list of operands (an ASID retired by
a retype, the teardown's page operands) retires each in place, keeping the cells
it removes as the core's spares. -/
@[csimp] theorem drainInitiatorPerCoreView_eq_retire :
    @drainInitiatorPerCoreView = @tlbRetireOpsOnCore := by
  funext st c ops
  exact (tlbRetireOpsOnCore_eq c st ops).symm

/-- WS-ZA ZA5.4: the initiator's local step with its own view's operand retired
in place (`tlbRetireOnCore`). -/
def tlbShootdownLocalPerCoreRetire (st : SystemState) (initiator : CoreId)
    (op : TlbInvalidation) : SystemState :=
  tlbRetireOnCore (tlbShootdownLocal st op) initiator op

@[csimp] theorem tlbShootdownLocalPerCore_eq_retire :
    @tlbShootdownLocalPerCore = @tlbShootdownLocalPerCoreRetire := by
  funext st i op
  unfold tlbShootdownLocalPerCore tlbShootdownLocalPerCoreRetire
  rw [tlbRetireOnCore_eq]
  rfl

/-- WS-ZA ZA5.4: `drainInitiatorPageOnCore` as compiled — the operand's words
compared with the view's entries, a view the operand does not touch left where
it is, and one it touches drained in place (`tlbDrainOperand`): the covered
entries' cells become the core's spares, so no operand, list, view or cell is
built. -/
@[inline] def drainInitiatorPageOnCoreWords (st : SystemState) (c : CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) : SystemState :=
  if anyPageEntryMatches (UInt16.ofNat asid.toNat) (UInt64.ofNat vaddr.toNat)
      (tlbOnCore st c).entries then
    tlbDrainOperand st c (UInt16.ofNat asid.toNat) true (UInt64.ofNat vaddr.toNat)
  else st

@[csimp] theorem drainInitiatorPageOnCore_eq_words :
    @drainInitiatorPageOnCore = @drainInitiatorPageOnCoreWords := by
  funext st c asid vaddr
  unfold drainInitiatorPageOnCore drainInitiatorPageOnCoreWords
  split
  · rw [tlbDrainOperand_eq]; rfl
  · next h =>
    rw [anyPageEntryMatches_eq, Bool.not_eq_true, anyTlbEntryMatches_eq_false] at h
    unfold drainInitiatorPerCoreView
    have hT : applyTlbInvalidations (tlbOnCore st c) [encodePageInvalidation asid vaddr] =
        tlbOnCore st c := by
      show applyTlbInvalidation (tlbOnCore st c) (encodePageInvalidation asid vaddr) = _
      unfold applyTlbInvalidation
      rw [List.filter_eq_self.2 (fun e he => by simp [encodePageInvalidation, h e he])]
    rw [hT]
    unfold setTlbOnCore tlbOnCore
    cases st
    simp only [SystemState.mk.injEq, and_true, true_and]
    apply Vector.ext
    intro i hi
    by_cases e : i = c.val
    · subst e; simp [SeLe4n.PerCoreVector.get_eq_getElem]
    · simp [Ne.symm e]

/-- **WS-SM SM7.C**: the initiator drain leaves every other core's view
untouched. -/
theorem drainInitiatorPerCoreView_tlbOnCore_ne (st : SystemState)
    {c c' : CoreId} (ops : List TlbInvalidation) (h : c ≠ c') :
    tlbOnCore (drainInitiatorPerCoreView st c ops) c' = tlbOnCore st c' :=
  setTlbOnCore_tlbOnCore_ne st _ h

/-- **WS-SM SM7.C**: the initiator drain never adds an entry to any view. -/
theorem drainInitiatorPerCoreView_subset (st : SystemState) (c c' : CoreId)
    (ops : List TlbInvalidation) {e : TlbEntry}
    (h : e ∈ (tlbOnCore (drainInitiatorPerCoreView st c ops) c').entries) :
    e ∈ (tlbOnCore st c').entries := by
  by_cases hcc : c = c'
  · subst hcc
    rw [drainInitiatorPerCoreView_tlbOnCore_self] at h
    exact mem_of_mem_applyTlbInvalidations h
  · rw [drainInitiatorPerCoreView_tlbOnCore_ne st ops hcc] at h
    exact h

/-- **WS-SM SM7.C**: the initiator drain preserves the per-core invariant —
invalidation only removes entries and frames the page tables. -/
theorem drainInitiatorPerCoreView_preserves_tlbInvalidationConsistent_perCore
    (st : SystemState) (c : CoreId) (ops : List TlbInvalidation)
    (h : tlbInvalidationConsistent_perCore st) :
    tlbInvalidationConsistent_perCore (drainInitiatorPerCoreView st c ops) := by
  intro c' e he
  have hpre : e ∈ (tlbOnCore st c').entries :=
    drainInitiatorPerCoreView_subset st c c' ops he
  have hShoot : (drainInitiatorPerCoreView st c ops).tlbShootdown = st.tlbShootdown := rfl
  exact tlbEntryOk_of_frame_eq
    (drainInitiatorPerCoreView_frame st c ops).1
    (drainInitiatorPerCoreView_frame st c ops).2 hShoot (h c' e hpre)

/-- **WS-SM SM7.C**: folding the per-core handler over a target list leaves the
view of any core NOT in that list unchanged — a handler is a this-core event.
The initiator (excluded from `shootdownTargets`) is such a core. -/
theorem foldl_handleTlbShootdownReqOnCorePerCore_tlbOnCore_notMem :
    ∀ (cs : List CoreId) (st : SystemState) (c : CoreId), c ∉ cs →
      tlbOnCore (cs.foldl handleTlbShootdownReqOnCorePerCore st) c = tlbOnCore st c := by
  intro cs
  induction cs with
  | nil => intro st c _; rfl
  | cons t ts ih =>
    intro st c hnotin
    rw [List.mem_cons, not_or] at hnotin
    obtain ⟨hne, hnotin'⟩ := hnotin
    rw [List.foldl_cons, ih (handleTlbShootdownReqOnCorePerCore st t) c hnotin']
    exact handleTlbShootdownReqOnCorePerCore_tlbOnCore_ne st (Ne.symm hne)

/-- **WS-SM SM7.C**: folding the per-core handler over any target list preserves
the per-core invariant (every step does — `_preserves_…`). -/
theorem foldl_handleTlbShootdownReqOnCorePerCore_preserves_consistent :
    ∀ (cs : List CoreId) (st : SystemState),
      tlbInvalidationConsistent_perCore st →
      tlbInvalidationConsistent_perCore (cs.foldl handleTlbShootdownReqOnCorePerCore st) := by
  intro cs
  induction cs with
  | nil => intro st h; exact h
  | cons t ts ih =>
    intro st h
    rw [List.foldl_cons]
    exact ih _ (handleTlbShootdownReqOnCorePerCore_preserves_tlbInvalidationConsistent_perCore st t h)

/-- **WS-SM SM7.C** (the live per-core catch-up — PR #844 P1): the complete
per-core model effect of a live shootdown round's catch-up.  Drains every
non-initiator target's posted queue onto its own view
(`handleTlbShootdownReqOnCorePerCore`) **and** retires the round's operands on
the *initiator's* own view (`drainInitiatorPerCoreView` — the inner-shareable
broadcast reaches the issuing PE).  This is exactly what
`SyscallDispatchEntry.completeShootdownRounds` runs.  Its `tlb` / `tlbShootdown`
effect is definitionally the SM7.B single-view target-fold's (the initiator
drain is `perCoreTlb`-only), so wiring it into the live seam is trace-safe;
adding the initiator drain closes the SM7.C.1 asymmetry the single-view model
could not express. -/
def shootdownCatchUpPerCore (st : SystemState) (execCore : CoreId)
    (ops : List TlbInvalidation) : SystemState :=
  drainInitiatorPerCoreView
    ((shootdownTargets execCore).foldl handleTlbShootdownReqOnCorePerCore st)
    execCore ops

/-- **WS-SM SM7.C**: the live catch-up's `tlb` effect is the target fold's. -/
@[simp] theorem shootdownCatchUpPerCore_tlb (st : SystemState)
    (execCore : CoreId) (ops : List TlbInvalidation) :
    (shootdownCatchUpPerCore st execCore ops).tlb =
      ((shootdownTargets execCore).foldl handleTlbShootdownReqOnCorePerCore st).tlb := rfl

/-- **WS-SM SM7.C**: the live catch-up's shootdown-state effect is the target
fold's. -/
@[simp] theorem shootdownCatchUpPerCore_tlbShootdown (st : SystemState)
    (execCore : CoreId) (ops : List TlbInvalidation) :
    (shootdownCatchUpPerCore st execCore ops).tlbShootdown =
      ((shootdownTargets execCore).foldl handleTlbShootdownReqOnCorePerCore st).tlbShootdown := rfl

/-- **WS-SM SM7.C** (trace-safety — PR #844 P1): the live catch-up's `tlb` /
`tlbShootdown` effect equals the SM7.B **single-view** target fold's — the
initiator per-core drain adds nothing observable.  This is what keeps the
golden trace byte-identical after wiring the initiator drain into the live
seam: the field that additionally evolves (`perCoreTlb`) is projection-invisible
(`perCoreTlb_write_preserves_projection`). -/
theorem shootdownCatchUpPerCore_agrees_singleView (st : SystemState)
    (execCore : CoreId) (ops : List TlbInvalidation) :
    (shootdownCatchUpPerCore st execCore ops).tlb =
      ((shootdownTargets execCore).foldl handleTlbShootdownReqOnCore st).tlb ∧
    (shootdownCatchUpPerCore st execCore ops).tlbShootdown =
      ((shootdownTargets execCore).foldl handleTlbShootdownReqOnCore st).tlbShootdown := by
  rw [shootdownCatchUpPerCore_tlb, shootdownCatchUpPerCore_tlbShootdown]
  exact foldl_handleTlbShootdownReqOnCorePerCore_agrees (shootdownTargets execCore) st st rfl rfl

/-- **WS-SM SM7.C** (faithfulness — PR #844 P1): after the live catch-up the
*initiator's* own per-core view has retired the round's operands — the fix the
review asked for.  The target fold excludes the initiator
(`shootdownTargets` filters it out), so the drain reads the initiator's
pre-round view. -/
theorem shootdownCatchUpPerCore_initiator_view (st : SystemState)
    (execCore : CoreId) (ops : List TlbInvalidation) :
    tlbOnCore (shootdownCatchUpPerCore st execCore ops) execCore =
      applyTlbInvalidations (tlbOnCore st execCore) ops := by
  unfold shootdownCatchUpPerCore
  rw [drainInitiatorPerCoreView_tlbOnCore_self]
  have hnotin : execCore ∉ shootdownTargets execCore := by
    rw [mem_shootdownTargets_iff]; exact fun h => h rfl
  rw [foldl_handleTlbShootdownReqOnCorePerCore_tlbOnCore_notMem
    (shootdownTargets execCore) st execCore hnotin]

/-- **WS-SM SM7.C**: the live catch-up preserves the per-core invariant — both
the target fold and the initiator drain do. -/
theorem shootdownCatchUpPerCore_preserves_tlbInvalidationConsistent_perCore
    (st : SystemState) (execCore : CoreId) (ops : List TlbInvalidation)
    (h : tlbInvalidationConsistent_perCore st) :
    tlbInvalidationConsistent_perCore (shootdownCatchUpPerCore st execCore ops) := by
  unfold shootdownCatchUpPerCore
  exact drainInitiatorPerCoreView_preserves_tlbInvalidationConsistent_perCore _ _ _
    (foldl_handleTlbShootdownReqOnCorePerCore_preserves_consistent _ st h)

/-- **WS-SM SM7.C.7** (operative cross-subsystem capstone — PR #844 P2): the
memory-subsystem capstone on the **operative** round `shootdownRoundPerCore` —
the one the live seam realises, which drains each target's queue at its handler
acknowledgment (not the eager `tlbInvalidateOnAllCores` *view-outcome
abstraction*).  A covering round on a per-core-consistent state both removes
every covered entry on every core AND preserves per-core consistency — the
completed-round analogue of `tlbConsistency_cross_subsystem`. -/
theorem shootdownRoundPerCore_cross_subsystem {st final : SystemState}
    {initiator : CoreId} {targets : List CoreId} {op : TlbInvalidation}
    (hq : shootdownQuiescent st.tlbShootdown) (hnd : targets.Nodup)
    (hcov : ∀ c : CoreId, c ≠ initiator → c ∈ targets)
    (hConsist : tlbInvalidationConsistent_perCore st)
    (h : shootdownRoundPerCore st initiator targets op = some final) :
    (∀ (c : CoreId) {e : TlbEntry}, tlbEntryMatches op e = true →
        e ∉ (tlbOnCore final c).entries) ∧
    tlbInvalidationConsistent_perCore final :=
  ⟨shootdownRoundPerCore_invalidates_perCore hq hnd hcov h,
   shootdownRoundPerCore_preserves_tlbInvalidationConsistent_perCore hq hnd hConsist h⟩

-- ============================================================================
-- SM7.F.3 — The generation-selective per-core catch-up (the live seam)
--
-- `shootdownCatchUpPerCore` drains each target's *whole* queue.  Under the
-- round-serialisation contract that is exactly this commit's own work, but
-- the catch-up is a second atomic commit taken after the round lock was
-- released, so a concurrently-committed round can have posted into those
-- queues in between.  The window forms below drain exactly the generations
-- this commit's own rounds minted, leaving a concurrent round's descriptors
-- pending for its own catch-up.  `…_eq_…` shows the two coincide whenever
-- every queued descriptor belongs to this commit, which is what carries the
-- whole SM7.C theorem surface (Theorem 3.3.1 included) to the live seam.
-- ============================================================================

/-- **WS-SM SM7.F.3**: the per-core `.tlbShootdownReq` handler restricted to
this commit's own round window — the SM7.B window handler
(`handleTlbShootdownReqOnCoreInWindow`) plus the retire of the *same*
drained operands on core `c`'s own `perCoreTlb` view. -/
noncomputable def handleTlbShootdownReqOnCorePerCoreInWindow (st : SystemState) (c : CoreId)
    (lo hi : Nat) : SystemState :=
  setTlbOnCore (handleTlbShootdownReqOnCoreInWindow st c lo hi) c
    (applyTlbInvalidations (tlbOnCore st c)
      ((drainShootdownsInWindow st.tlbShootdown c lo hi).1.map (·.op)))

/-- WS-ZA ZA5.4: retire the operands of descriptors `ds` on view `t`, read off
the descriptors directly rather than through a mapped operand list. -/
def applyDescriptorOps (t : TlbState) : List TlbShootdownDescriptor → TlbState
  | [] => t
  | d :: ds => applyDescriptorOps (applyTlbInvalidation t d.op) ds

theorem applyTlbInvalidations_map_op (t : TlbState) (ds : List TlbShootdownDescriptor) :
    applyTlbInvalidations t (ds.map (·.op)) = applyDescriptorOps t ds := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih => exact ih _

/-- WS-ZA ZA5.4: core `c`'s view with every descriptor of `ds` retired in turn,
each in place (`tlbRetireOnCore`). -/
def tlbRetireDescriptorsOnCore (st : SystemState) (c : CoreId) :
    List TlbShootdownDescriptor → SystemState
  | [] => st
  | d :: ds => tlbRetireDescriptorsOnCore (tlbRetireOnCore st c d.op) c ds

theorem tlbRetireDescriptorsOnCore_eq (c : CoreId) :
    ∀ (st : SystemState) (ds : List TlbShootdownDescriptor),
      tlbRetireDescriptorsOnCore st c ds =
        setTlbOnCore st c (applyDescriptorOps (tlbOnCore st c) ds)
  | st, [] => (setTlbOnCore_tlbOnCore st c).symm
  | st, d :: ds => by
    unfold tlbRetireDescriptorsOnCore applyDescriptorOps
    rw [tlbRetireDescriptorsOnCore_eq c _ ds, tlbRetireOnCore_eq, setTlbOnCore_tlbOnCore_self]
    unfold setTlbOnCore
    simp only [Vector.set_set]

/-- Does the drained list `ds` open with an ASID round's descriptor?  Read
without taking the list. -/
def asidDescriptorsFirst (ds : @& List TlbShootdownDescriptor) : Bool :=
  match ds with
  | d :: _ => d.op.toOpTag == 2
  | [] => false

/-- The drained descriptors `ds` kept as the ASID-round spare, out of line so
the state is a cell of its own that this writes in place. -/
@[noinline] def keepAsidDescriptors (st : SystemState) (ds : List TlbShootdownDescriptor) :
    SystemState :=
  { st with shootdownAsidDescriptorSpare := Squash.mk ds }

/-- WS-ZA ZA5.4: the drained descriptors returned to the pools they were lent
from, each cell to its own (`routeCells`), so the page rounds and collapses
after write over their cells, and no pool grows past what boot provisioned it
with.  WS-UC UC1: an ASID round's drained descriptors are kept as the
ASID-round spare (`keepAsidDescriptors`), so the next ASID round (a VSpace
root's final delete) writes over theirs.  The state itself
(`stashShootdownDescriptors_eq`). -/
@[inline] def stashShootdownDescriptors (st : SystemState)
    (ds : List TlbShootdownDescriptor) : SystemState :=
  if asidDescriptorsFirst ds then keepAsidDescriptors st ds else routeCells st ds

theorem stashShootdownDescriptors_eq (st : SystemState) (ds : List TlbShootdownDescriptor) :
    stashShootdownDescriptors st ds = st := by
  unfold stashShootdownDescriptors keepAsidDescriptors
  split
  · exact SystemState.with_shootdownAsidDescriptorSpare st _
  · exact routeCells_eq st ds

/-- Each cell of a commit's posted operands `ops` returned to the pool its
operand belongs to, in the cell's own memory (`pushCellCapped`): a page
operand's to the operand pool, the full invalidate's to the collapse operand
cell; any other cell is dropped.  Neither pool is pushed past the capacity boot
provisions it with (a commit's page operands with every queue full,
`maxPendingPerCore + 1`, for the operand pool; one, for the collapse cell, a
commit's operands having no repeats), so a list the pools never lent (one the
seam built for a commit outside their shape) cannot make them grow.  The state
itself (`routeOpsCells_eq`). -/
def routeOpsCells (st : SystemState) : List TlbInvalidation → SystemState
  | [] => st
  | xs@(x :: rest) =>
    if isPageOp x then
      let sp := st.shootdownOpsSpare
      let st0 := { st with shootdownOpsSpare := Squash.mk [] }
      routeOpsCells
        (Quot.lift (fun pool => { st0 with shootdownOpsSpare :=
            (Squash.mk (pushCellCapped (maxPendingPerCore + 1) xs pool)) })
          (fun _ _ _ => by dsimp only; rw [SystemState.with_shootdownOpsSpare,
            SystemState.with_shootdownOpsSpare]) sp) rest
    else if isFullOp x then
      let sp := st.shootdownCollapseOpsSpare
      let st0 := { st with shootdownCollapseOpsSpare := Squash.mk [] }
      routeOpsCells
        (Quot.lift (fun pool => { st0 with shootdownCollapseOpsSpare :=
            (Squash.mk (pushCellCapped 1 xs pool)) })
          (fun _ _ _ => by dsimp only; rw [SystemState.with_shootdownCollapseOpsSpare,
            SystemState.with_shootdownCollapseOpsSpare]) sp) rest
    else routeOpsCells st rest

theorem routeOpsCells_eq : ∀ (st : SystemState) (ops : List TlbInvalidation),
    routeOpsCells st ops = st
  | _, [] => rfl
  | st, x :: rest => by
    unfold routeOpsCells
    split
    · rw [routeOpsCells_eq]
      exact squash_lift_eq_of_forall _ (fun _ => by
        rw [SystemState.with_shootdownOpsSpare, SystemState.with_shootdownOpsSpare])
    · split
      · rw [routeOpsCells_eq]
        exact squash_lift_eq_of_forall _ (fun _ => by
          rw [SystemState.with_shootdownCollapseOpsSpare,
            SystemState.with_shootdownCollapseOpsSpare])
      · exact routeOpsCells_eq st rest

/-- Does `ops` open with an ASID operand?  Read without taking the list. -/
def asidOpsFirst (ops : @& List TlbInvalidation) : Bool :=
  match ops with
  | o :: _ => o.toOpTag == 2
  | [] => false

/-- `ops` kept as the ASID-round operand spare, out of line so the state is a
cell of its own that this writes in place. -/
@[noinline] def keepAsidOps (st : SystemState) (ops : List TlbInvalidation) : SystemState :=
  { st with shootdownAsidOpsSpare := Squash.mk ops }

/-- WS-ZA ZA5.4: a commit's operand list returned to the pools the seam lent
its cells from (`routeOpsCells`), so the next commit's seam writes its
operands over those cells; WS-UC UC1: an ASID operand's list is kept as the
ASID-round operand spare (`keepAsidOps`).  The state itself
(`stashShootdownOps_eq`). -/
@[inline] def stashShootdownOps (st : SystemState) (ops : List TlbInvalidation) : SystemState :=
  if asidOpsFirst ops then keepAsidOps st ops else routeOpsCells st ops

theorem stashShootdownOps_eq (st : SystemState) (ops : List TlbInvalidation) :
    stashShootdownOps st ops = st := by
  unfold stashShootdownOps keepAsidOps
  split
  · exact SystemState.with_shootdownAsidOpsSpare st _
  · exact routeOpsCells_eq st ops

/-- WS-ZA ZA5.4: the descriptor pool, `n` page descriptors built at boot so
every page round, the first of an entry or a later one, finds cells to write
over.  Their words read the round generation `gen` and their place, so the
compiler cannot hoist them into a shared constant whose cells would never be
the rounds' own. -/
@[noinline] def seedShootdownDescriptors (gen : Nat) : Nat → List TlbShootdownDescriptor
  | 0 => []
  | n + 1 =>
    { op := .vae1 (UInt16.ofNat (gen + n)) (UInt64.ofNat (gen + n)), initiator := bootCoreId,
      generation := gen } :: seedShootdownDescriptors gen n

/-- The collapse descriptors, `n` full-invalidate descriptors built at boot as
`seedShootdownDescriptors` is, so a queue's collapse writes over one. -/
@[noinline] def seedCollapseDescriptors (gen : Nat) : Nat → List TlbShootdownDescriptor
  | 0 => []
  | n + 1 =>
    { op := .vmalle1, initiator := bootCoreId, generation := gen + n } ::
      seedCollapseDescriptors gen n

/-- WS-ZA ZA5.4: the operand pool, `n` page operands built at boot as
`seedShootdownDescriptors` is. -/
@[noinline] def seedShootdownOps (gen : Nat) : Nat → List TlbInvalidation
  | 0 => []
  | n + 1 => .vae1 (UInt16.ofNat (gen + n)) (UInt64.ofNat (gen + n)) :: seedShootdownOps gen n

/-- The collapse operand cells, `n` full invalidates built at boot; `gen` is
read so the compiler cannot hoist the cells into a shared constant. -/
@[noinline] def seedCollapseOps (gen : Nat) : Nat → List TlbInvalidation
  | 0 => []
  | n + 1 => (if gen + n = 0 then .vmalle1 else .vmalle1) :: seedCollapseOps gen n

/-- WS-UC UC1: the ASID-round counterparts of `seedShootdownDescriptors` and
`seedShootdownOps`, so the first VSpace-root delete after boot finds an ASID
round's cells to write over. -/
@[noinline] def seedShootdownAsidDescriptors (gen : Nat) : List TlbShootdownDescriptor :=
  [{ op := .aside1 (UInt16.ofNat gen), initiator := bootCoreId, generation := gen }]

@[noinline] def seedShootdownAsidOps (gen : Nat) : List TlbInvalidation :=
  [.aside1 (UInt16.ofNat gen)]

/-- WS-ZA ZA5.4: the shootdown record rebuilt with its own cells: the boot's
record is the shared initial constant, so the first round's writes would copy
its record and both vectors.  Each field passes through `opaqueId`, so the
compiler builds fresh cells rather than handing back the record. -/
@[noinline] def freshShootdownState (sd : TlbShootdownState) : TlbShootdownState :=
  { pendingShootdowns := sd.pendingShootdowns.map opaqueId,
    shootdownAck := sd.shootdownAck.map opaqueId,
    roundGeneration := opaqueId sd.roundGeneration }

theorem freshShootdownState_eq (sd : TlbShootdownState) : freshShootdownState sd = sd := by
  have h1 : (opaqueId : List TlbShootdownDescriptor → List TlbShootdownDescriptor) = id := rfl
  have h2 : (opaqueId : Nat → Nat) = id := rfl
  cases sd
  simp [freshShootdownState, h1, h2, opaqueId]

/-- WS-ZA ZA5.4: **the shootdown state prepared at boot**: the shootdown record
gets its own cells (`freshShootdownState`) and the spares are seeded, so the
first page unmap after boot writes its round over these cells as every later
one writes over the cells the round before it retired.  The state itself
(`withShootdownSparesSeeded_eq`). -/
def withShootdownSparesSeeded (st : SystemState) : SystemState :=
  let st0 := { st with tlbShootdown := freshShootdownState st.tlbShootdown }
  let gen := st0.tlbShootdown.roundGeneration
  stashShootdownOps
    (stashShootdownOps
      (stashShootdownOps
        (stashShootdownDescriptors
          (stashShootdownDescriptors
            (stashShootdownDescriptors st0
              (seedShootdownDescriptors gen (numCores * maxPendingPerCore)))
            (seedCollapseDescriptors gen numCores))
          (seedShootdownAsidDescriptors gen))
        (seedShootdownOps gen (maxPendingPerCore + 1)))
      (seedCollapseOps gen 1))
    (seedShootdownAsidOps gen)

theorem withShootdownSparesSeeded_eq (st : SystemState) : withShootdownSparesSeeded st = st := by
  unfold withShootdownSparesSeeded
  dsimp only
  rw [stashShootdownOps_eq, stashShootdownOps_eq, stashShootdownOps_eq,
    stashShootdownDescriptors_eq, stashShootdownDescriptors_eq, stashShootdownDescriptors_eq,
    freshShootdownState_eq]

/-- WS-ZA ZA5.4: the window per-core handler as it runs — the queue is drained
once and every field of the state written once, so the shootdown record, the
scalar view and the per-core views are all updated in place, and the drained
descriptors become the descriptor spare (`stashShootdownDescriptors`).
`handleTlbShootdownReqOnCorePerCoreInWindow_eq_once` is the equality. -/
def handleTlbShootdownReqOnCorePerCoreInWindowOnce (st : SystemState) (c : CoreId)
    (lo hi : Nat) : SystemState :=
  let r := drainShootdownsInWindow st.tlbShootdown c lo hi
  stashShootdownDescriptors
    (tlbRetireDescriptorsOnCore
      { st with
          tlb := applyDescriptorOps st.tlb r.1,
          tlbShootdown := acknowledgeShootdown r.2 c hi } c r.1) r.1

@[csimp] theorem handleTlbShootdownReqOnCorePerCoreInWindow_eq_once :
    @handleTlbShootdownReqOnCorePerCoreInWindow = @handleTlbShootdownReqOnCorePerCoreInWindowOnce := by
  funext st c lo hi
  simp only [handleTlbShootdownReqOnCorePerCoreInWindow, handleTlbShootdownReqOnCorePerCoreInWindowOnce,
    stashShootdownDescriptors_eq, tlbRetireDescriptorsOnCore_eq, handleTlbShootdownReqOnCoreInWindow, tlbShootdownDrainOnCoreInWindow,
    tlbShootdownAckOnCore, setTlbOnCore, tlbOnCore, applyTlbInvalidations_map_op]

/-- WS-ZA ZA5.4: the per-core handler as it runs: the queue drained once, the
shootdown record and scalar view written once, core `c`'s view retiring
each drained descriptor in place (`tlbRetireDescriptorsOnCore`), and the drained
descriptors kept as the descriptor spare. -/
def handleTlbShootdownReqOnCorePerCoreOnce (st : SystemState) (c : CoreId) : SystemState :=
  let r := drainShootdowns st.tlbShootdown c
  stashShootdownDescriptors
    (tlbRetireDescriptorsOnCore
      { st with
          tlb := applyDescriptorOps st.tlb r.1,
          tlbShootdown := acknowledgeShootdown r.2 c st.tlbShootdown.roundGeneration } c r.1) r.1

@[csimp] theorem handleTlbShootdownReqOnCorePerCore_eq_once :
    @handleTlbShootdownReqOnCorePerCore = @handleTlbShootdownReqOnCorePerCoreOnce := by
  funext st c
  simp only [handleTlbShootdownReqOnCorePerCore, handleTlbShootdownReqOnCorePerCoreOnce,
    stashShootdownDescriptors_eq, tlbRetireDescriptorsOnCore_eq, handleTlbShootdownReqOnCore, tlbShootdownDrainOnCore,
    tlbShootdownAckOnCore, setTlbOnCore, tlbOnCore, applyTlbInvalidations_map_op]

/-- **WS-SM SM7.F.3**: the window per-core handler's `tlb` effect is exactly
the single-view window handler's — the trace-safety anchor. -/
@[simp] theorem handleTlbShootdownReqOnCorePerCoreInWindow_tlb_eq
    (st : SystemState) (c : CoreId) (lo hi : Nat) :
    (handleTlbShootdownReqOnCorePerCoreInWindow st c lo hi).tlb =
      (handleTlbShootdownReqOnCoreInWindow st c lo hi).tlb := rfl

/-- **WS-SM SM7.F.3**: the window per-core handler's shootdown-state effect
is exactly the single-view window handler's. -/
@[simp] theorem handleTlbShootdownReqOnCorePerCoreInWindow_tlbShootdown_eq
    (st : SystemState) (c : CoreId) (lo hi : Nat) :
    (handleTlbShootdownReqOnCorePerCoreInWindow st c lo hi).tlbShootdown =
      (handleTlbShootdownReqOnCoreInWindow st c lo hi).tlbShootdown := rfl

/-- **WS-SM SM7.F.3**: the window per-core handler retires `c`'s drained
operands on `c`'s own view. -/
theorem handleTlbShootdownReqOnCorePerCoreInWindow_tlbOnCore_self
    (st : SystemState) (c : CoreId) (lo hi : Nat) :
    tlbOnCore (handleTlbShootdownReqOnCorePerCoreInWindow st c lo hi) c =
      applyTlbInvalidations (tlbOnCore st c)
        ((drainShootdownsInWindow st.tlbShootdown c lo hi).1.map (·.op)) := by
  simp [handleTlbShootdownReqOnCorePerCoreInWindow]

/-- **WS-SM SM7.F.3**: the window per-core handler is a this-core event. -/
theorem handleTlbShootdownReqOnCorePerCoreInWindow_tlbOnCore_ne
    (st : SystemState) {c c' : CoreId} (lo hi : Nat) (h : c ≠ c') :
    tlbOnCore (handleTlbShootdownReqOnCorePerCoreInWindow st c lo hi) c' =
      tlbOnCore st c' := by
  rw [handleTlbShootdownReqOnCorePerCoreInWindow, setTlbOnCore_tlbOnCore_ne _ _ h]
  rfl

/-- **WS-SM SM7.F.3**: the window per-core handler frames the page tables. -/
theorem handleTlbShootdownReqOnCorePerCoreInWindow_frame (st : SystemState)
    (c : CoreId) (lo hi : Nat) :
    (handleTlbShootdownReqOnCorePerCoreInWindow st c lo hi).objects = st.objects ∧
    (handleTlbShootdownReqOnCorePerCoreInWindow st c lo hi).asidPools =
      st.asidPools := ⟨rfl, rfl⟩

/-- **WS-SM SM7.F.3 (the bridge)**: on a core whose queue holds only this
commit's own descriptors, the window per-core handler **is** the SM7.C
whole-queue per-core handler. -/
theorem handleTlbShootdownReqOnCorePerCoreInWindow_eq_handle {st : SystemState}
    {c : CoreId} {lo hi : Nat}
    (hall : ∀ d ∈ st.tlbShootdown.pendingOnCore c,
      inRoundWindow lo hi d.generation = true)
    (hhi : hi = st.tlbShootdown.roundGeneration) :
    handleTlbShootdownReqOnCorePerCoreInWindow st c lo hi =
      handleTlbShootdownReqOnCorePerCore st c := by
  rw [handleTlbShootdownReqOnCorePerCoreInWindow,
      handleTlbShootdownReqOnCorePerCore,
      handleTlbShootdownReqOnCoreInWindow_eq_handle hall hhi,
      drainShootdownsInWindow_eq_drainShootdowns hall]

/-- **WS-SM SM7.F.3**: the window per-core handler never adds an entry to any
view — invalidation only removes. -/
theorem handleTlbShootdownReqOnCorePerCoreInWindow_subset (st : SystemState)
    (c c' : CoreId) (lo hi : Nat) {e : TlbEntry}
    (h : e ∈ (tlbOnCore (handleTlbShootdownReqOnCorePerCoreInWindow st c lo hi)
      c').entries) : e ∈ (tlbOnCore st c').entries := by
  by_cases hcc : c = c'
  · subst hcc
    rw [handleTlbShootdownReqOnCorePerCoreInWindow_tlbOnCore_self] at h
    exact mem_of_mem_applyTlbInvalidations h
  · rw [handleTlbShootdownReqOnCorePerCoreInWindow_tlbOnCore_ne st lo hi hcc] at h
    exact h

/-- **WS-SM SM7.F.3 (race freedom, per-core form)**: a descriptor posted by a
round outside this commit's window is still pending after the window per-core
handler.  The property that makes the model's quiescence claim honest under
concurrent rounds. -/
theorem handleTlbShootdownReqOnCorePerCoreInWindow_preserves_foreign
    {st : SystemState} {c : CoreId} {lo hi : Nat} {d : TlbShootdownDescriptor}
    (hmem : d ∈ st.tlbShootdown.pendingOnCore c)
    (hout : inRoundWindow lo hi d.generation = false) :
    d ∈ (handleTlbShootdownReqOnCorePerCoreInWindow st c lo
      hi).tlbShootdown.pendingOnCore c :=
  handleTlbShootdownReqOnCoreInWindow_preserves_foreign hmem hout

/-- **WS-SM SM7.F.3**: the window per-core handler preserves the pending-aware
per-core TLB invariant (the 13th `proofLayerInvariantBundle` conjunct).

A survivor of the drain is admissible for the same reason the whole-queue
handler's survivors are: it was admissible before, and if its witness was a
*pending* descriptor that this drain retired, the retire removed the entry —
so a survivor's witness is either untouched (still pending, outside the
window) or its consistent disjunct. -/
theorem handleTlbShootdownReqOnCorePerCoreInWindow_preserves_tlbInvalidationConsistent_perCore
    (st : SystemState) (c : CoreId) (lo hi : Nat)
    (h : tlbInvalidationConsistent_perCore st) :
    tlbInvalidationConsistent_perCore
      (handleTlbShootdownReqOnCorePerCoreInWindow st c lo hi) := by
  intro c' e he
  have hpre : e ∈ (tlbOnCore st c').entries :=
    handleTlbShootdownReqOnCorePerCoreInWindow_subset st c c' lo hi he
  have hframe := handleTlbShootdownReqOnCorePerCoreInWindow_frame st c lo hi
  rcases h c' e hpre with hcon | ⟨d, hd, hmatch⟩
  · exact Or.inl (tlbEntryConsistent_of_frame hframe.1 hframe.2 hcon)
  · -- The witness descriptor is either outside the window (still pending) or
    -- inside it (then the drain retired its operand on `c`'s own view, so `e`
    -- could not have survived there; on any other core the queue is framed).
    by_cases hw : inRoundWindow lo hi d.generation = true
    · by_cases hcc : c' = c
      · subst hcc
        exfalso
        rw [handleTlbShootdownReqOnCorePerCoreInWindow_tlbOnCore_self] at he
        have hopMem : d.op ∈ (drainShootdownsInWindow st.tlbShootdown c' lo hi).1.map (·.op) :=
          List.mem_map.mpr ⟨d, (mem_drainShootdownsInWindow_fst_iff st.tlbShootdown
            c' lo hi d).mpr ⟨hd, hw⟩, rfl⟩
        exact applyTlbInvalidations_removes hopMem hmatch _ he
      · refine Or.inr ⟨d, ?_, hmatch⟩
        rw [handleTlbShootdownReqOnCorePerCoreInWindow_tlbShootdown_eq,
            handleTlbShootdownReqOnCoreInWindow_tlbShootdown_eq,
            completeShootdownOnCoreInWindow_frame_pending _ hcc]
        exact hd
    · refine Or.inr ⟨d, ?_, hmatch⟩
      by_cases hcc : c' = c
      · subst hcc
        exact handleTlbShootdownReqOnCorePerCoreInWindow_preserves_foreign hd
          (by simpa using hw)
      · rw [handleTlbShootdownReqOnCorePerCoreInWindow_tlbShootdown_eq,
            handleTlbShootdownReqOnCoreInWindow_tlbShootdown_eq,
            completeShootdownOnCoreInWindow_frame_pending _ hcc]
        exact hd

/-- **WS-SM SM7.F.3**: folding the window per-core handler over any target
list preserves the pending-aware per-core invariant. -/
theorem foldl_handleTlbShootdownReqOnCorePerCoreInWindow_preserves_consistent
    (lo hi : Nat) :
    ∀ (cs : List CoreId) (st : SystemState),
      tlbInvalidationConsistent_perCore st →
      tlbInvalidationConsistent_perCore
        (cs.foldl (fun s c => handleTlbShootdownReqOnCorePerCoreInWindow s c lo hi) st) := by
  intro cs
  induction cs with
  | nil => intro st h; exact h
  | cons t ts ih =>
    intro st h
    rw [List.foldl_cons]
    exact ih _ (handleTlbShootdownReqOnCorePerCoreInWindow_preserves_tlbInvalidationConsistent_perCore
      st t lo hi h)

/-- **WS-SM SM7.F.3**: folding the window per-core handler leaves the view of
any core NOT in the target list unchanged — the initiator is such a core. -/
theorem foldl_handleTlbShootdownReqOnCorePerCoreInWindow_tlbOnCore_notMem
    (lo hi : Nat) :
    ∀ (cs : List CoreId) (st : SystemState) (c : CoreId), c ∉ cs →
      tlbOnCore (cs.foldl
        (fun s c' => handleTlbShootdownReqOnCorePerCoreInWindow s c' lo hi) st) c =
        tlbOnCore st c := by
  intro cs
  induction cs with
  | nil => intro st c _; rfl
  | cons t ts ih =>
    intro st c hnotin
    rw [List.mem_cons, not_or] at hnotin
    obtain ⟨hne, hnotin'⟩ := hnotin
    rw [List.foldl_cons, ih (handleTlbShootdownReqOnCorePerCoreInWindow st t lo hi)
      c hnotin']
    exact handleTlbShootdownReqOnCorePerCoreInWindow_tlbOnCore_ne st lo hi (Ne.symm hne)

/-- **WS-SM SM7.F.3**: a descriptor outside this commit's window survives the
*whole* target fold, not just one step — the fold-level race-freedom lemma. -/
theorem foldl_handleTlbShootdownReqOnCorePerCoreInWindow_preserves_foreign
    (lo hi : Nat) {d : TlbShootdownDescriptor}
    (hout : inRoundWindow lo hi d.generation = false) :
    ∀ (cs : List CoreId) (st : SystemState) (c : CoreId),
      d ∈ st.tlbShootdown.pendingOnCore c →
      d ∈ (cs.foldl
        (fun s c' => handleTlbShootdownReqOnCorePerCoreInWindow s c' lo hi)
        st).tlbShootdown.pendingOnCore c := by
  intro cs
  induction cs with
  | nil => intro st c h; exact h
  | cons t ts ih =>
    intro st c h
    rw [List.foldl_cons]
    refine ih _ c ?_
    by_cases hct : c = t
    · subst hct
      exact handleTlbShootdownReqOnCorePerCoreInWindow_preserves_foreign h hout
    · rw [handleTlbShootdownReqOnCorePerCoreInWindow_tlbShootdown_eq,
          handleTlbShootdownReqOnCoreInWindow_tlbShootdown_eq,
          completeShootdownOnCoreInWindow_frame_pending _ hct]
      exact h

/-- **WS-SM SM7.F.3 (the live per-core catch-up)**: the complete per-core model
effect of a live shootdown round's catch-up, restricted to the round window the
commit itself opened.

This is exactly what `SyscallDispatchEntry.completeShootdownRounds` runs.  It
drains every non-initiator target's *own* posted descriptors onto that core's
view (`handleTlbShootdownReqOnCorePerCoreInWindow`) and retires the round's
operands on the *initiator's* own view (`drainInitiatorPerCoreView` — the
inner-shareable broadcast reaches the issuing PE).  Its `tlb` / `tlbShootdown`
effect is definitionally the single-view window fold's (the initiator drain is
`perCoreTlb`-only), so wiring it into the live seam is trace-safe. -/
def shootdownCatchUpPerCoreInWindow (st : SystemState) (execCore : CoreId)
    (ops : List TlbInvalidation) (lo hi : Nat) : SystemState :=
  drainInitiatorPerCoreView
    ((shootdownTargets execCore).foldl
      (fun s c => handleTlbShootdownReqOnCorePerCoreInWindow s c lo hi) st)
    execCore ops

/-- The live catch-up on the commit's collapsed operands, with the operand list
`posted` returned to the pools the seam lent its cells from
(`stashShootdownOps`), as one call: out of line, so the state it takes from the
kernel's state cell is the only value the catch-up and the return write, and
the seam's own frame holds nothing they share.  The collapsed list is computed
here, from `posted`, so it is dropped before the return walks `posted`'s cells
(a list with no full invalidate collapses to itself).  Equal to the catch-up
(`shootdownCatchUpStashingOps_eq`). -/
@[noinline] def shootdownCatchUpStashingOps (st : SystemState) (execCore : CoreId)
    (lo hi : Nat) (posted : List TlbInvalidation) : SystemState :=
  stashShootdownOps
    (shootdownCatchUpPerCoreInWindow st execCore (collapseShootdownOps posted) lo hi) posted

theorem shootdownCatchUpStashingOps_eq (st : SystemState) (execCore : CoreId)
    (lo hi : Nat) (posted : List TlbInvalidation) :
    shootdownCatchUpStashingOps st execCore lo hi posted =
      shootdownCatchUpPerCoreInWindow st execCore (collapseShootdownOps posted) lo hi := by
  unfold shootdownCatchUpStashingOps
  exact stashShootdownOps_eq _ _

/-- **WS-SM SM7.F.3 (the bridge)**: whenever every descriptor queued on every
core belongs to this commit's own window — the round-serialisation regime the
SM7.A/B contract establishes — the window catch-up **is** the SM7.C whole-queue
catch-up.  Every landed catch-up theorem therefore applies unchanged to the
live seam; the window form only differs when a concurrently-committed round has
descriptors in flight, which is precisely the case the SM7.B v0.32.79 debt was
about. -/
theorem shootdownCatchUpPerCoreInWindow_eq_catchUp {st : SystemState}
    {execCore : CoreId} {ops : List TlbInvalidation} {lo hi : Nat}
    (hall : ∀ (c : CoreId), ∀ d ∈ st.tlbShootdown.pendingOnCore c,
      inRoundWindow lo hi d.generation = true)
    (hhi : hi = st.tlbShootdown.roundGeneration) :
    shootdownCatchUpPerCoreInWindow st execCore ops lo hi =
      shootdownCatchUpPerCore st execCore ops := by
  unfold shootdownCatchUpPerCoreInWindow shootdownCatchUpPerCore
  -- The two folds agree step by step: at each visited core the queue still
  -- holds only in-window descriptors (the drain only removes, and the frames
  -- carry the property to the other cores).
  suffices h : ∀ (cs : List CoreId) (s : SystemState),
      (∀ (c : CoreId), ∀ d ∈ s.tlbShootdown.pendingOnCore c,
        inRoundWindow lo hi d.generation = true) →
      hi = s.tlbShootdown.roundGeneration →
      cs.foldl (fun s c => handleTlbShootdownReqOnCorePerCoreInWindow s c lo hi) s =
        cs.foldl handleTlbShootdownReqOnCorePerCore s by
    rw [h (shootdownTargets execCore) st hall hhi]
  intro cs
  induction cs with
  | nil => intro s _ _; rfl
  | cons t ts ih =>
    intro s hs hg
    rw [List.foldl_cons, List.foldl_cons,
        handleTlbShootdownReqOnCorePerCoreInWindow_eq_handle (hs t) hg]
    refine ih _ (fun c d hd => ?_) (by
      rw [handleTlbShootdownReqOnCorePerCore_tlbShootdown_eq,
          handleTlbShootdownReqOnCore_tlbShootdown_eq,
          completeShootdownOnCore_roundGeneration]
      exact hg)
    -- After the whole-queue handler at `t`, `t`'s queue is empty and every
    -- other core's is framed.
    by_cases hct : c = t
    · subst hct
      rw [handleTlbShootdownReqOnCorePerCore_tlbShootdown_eq,
          handleTlbShootdownReqOnCore_tlbShootdown_eq,
          completeShootdownOnCore_pendingOnCore_self] at hd
      cases hd
    · rw [handleTlbShootdownReqOnCorePerCore_tlbShootdown_eq,
          handleTlbShootdownReqOnCore_tlbShootdown_eq,
          completeShootdownOnCore_frame_pending _ hct] at hd
      exact hs c d hd

/-- **WS-SM SM7.F.3**: the window catch-up's `tlb` effect is the window target
fold's — the initiator drain is `perCoreTlb`-only. -/
@[simp] theorem shootdownCatchUpPerCoreInWindow_tlb (st : SystemState)
    (execCore : CoreId) (ops : List TlbInvalidation) (lo hi : Nat) :
    (shootdownCatchUpPerCoreInWindow st execCore ops lo hi).tlb =
      ((shootdownTargets execCore).foldl
        (fun s c => handleTlbShootdownReqOnCorePerCoreInWindow s c lo hi) st).tlb := rfl

/-- **WS-SM SM7.F.3**: the window catch-up's shootdown-state effect is the
window target fold's. -/
@[simp] theorem shootdownCatchUpPerCoreInWindow_tlbShootdown (st : SystemState)
    (execCore : CoreId) (ops : List TlbInvalidation) (lo hi : Nat) :
    (shootdownCatchUpPerCoreInWindow st execCore ops lo hi).tlbShootdown =
      ((shootdownTargets execCore).foldl
        (fun s c => handleTlbShootdownReqOnCorePerCoreInWindow s c lo hi) st).tlbShootdown :=
  rfl

/-- **WS-SM SM7.F.3 (faithfulness)**: after the window catch-up the
*initiator's* own per-core view has retired the round's operands — the target
fold excludes the initiator, so the drain reads the initiator's pre-round
view. -/
theorem shootdownCatchUpPerCoreInWindow_initiator_view (st : SystemState)
    (execCore : CoreId) (ops : List TlbInvalidation) (lo hi : Nat) :
    tlbOnCore (shootdownCatchUpPerCoreInWindow st execCore ops lo hi) execCore =
      applyTlbInvalidations (tlbOnCore st execCore) ops := by
  unfold shootdownCatchUpPerCoreInWindow
  rw [drainInitiatorPerCoreView_tlbOnCore_self]
  have hnotin : execCore ∉ shootdownTargets execCore := by
    rw [mem_shootdownTargets_iff]; exact fun h => h rfl
  rw [foldl_handleTlbShootdownReqOnCorePerCoreInWindow_tlbOnCore_notMem lo hi
    (shootdownTargets execCore) st execCore hnotin]

/-- **WS-SM SM7.F.3 (the headline race-freedom theorem — the SM7.B v0.32.79
model-fidelity debt closed)**: a descriptor posted by a **concurrently
committed round** — one whose generation lies outside this commit's window — is
still pending after this commit's catch-up.

The model can therefore never report a core clean of an invalidation whose
`.tlbShootdownReq` SGI has not yet fired: the other round's own catch-up, and
only it, retires that descriptor. -/
theorem shootdownCatchUpPerCoreInWindow_preserves_foreign {st : SystemState}
    {execCore : CoreId} {ops : List TlbInvalidation} {lo hi : Nat}
    {c : CoreId} {d : TlbShootdownDescriptor}
    (hmem : d ∈ st.tlbShootdown.pendingOnCore c)
    (hout : inRoundWindow lo hi d.generation = false) :
    d ∈ (shootdownCatchUpPerCoreInWindow st execCore ops lo
      hi).tlbShootdown.pendingOnCore c :=
  foldl_handleTlbShootdownReqOnCorePerCoreInWindow_preserves_foreign lo hi hout
    (shootdownTargets execCore) st c hmem

/-- **WS-SM SM7.F.3**: the window catch-up preserves the pending-aware per-core
invariant — both the target fold and the initiator drain do. -/
theorem shootdownCatchUpPerCoreInWindow_preserves_tlbInvalidationConsistent_perCore
    (st : SystemState) (execCore : CoreId) (ops : List TlbInvalidation)
    (lo hi : Nat) (h : tlbInvalidationConsistent_perCore st) :
    tlbInvalidationConsistent_perCore
      (shootdownCatchUpPerCoreInWindow st execCore ops lo hi) := by
  unfold shootdownCatchUpPerCoreInWindow
  exact drainInitiatorPerCoreView_preserves_tlbInvalidationConsistent_perCore _ _ _
    (foldl_handleTlbShootdownReqOnCorePerCoreInWindow_preserves_consistent lo hi _ st h)

-- ============================================================================
-- SM7.C/SM7.F.3 — Invariant-bundle carriage (`pendingBounded`, the 12th
-- `proofLayerInvariantBundle` conjunct) across the per-core catch-up
--
-- SM7.B carried the 12th conjunct through the *single-view* handler
-- (`handleTlbShootdownReqOnCore{,InWindow}_preserves_pendingBounded`), but
-- v0.32.81 swapped the live catch-up fold to the **per-core** handler and
-- v0.32.105 restricted it to the commit's round window, so the conjunct now
-- has to be carried on the transition the seam actually runs.
--
-- Every step here is definitional on the `tlbShootdown` field: the per-core
-- handlers write only `perCoreTlb` on top of their single-view counterparts
-- (`…_tlbShootdown_eq` is `rfl`) and `drainInitiatorPerCoreView` writes only
-- the initiator's view (`drainInitiatorPerCoreView_tlbShootdown` is `rfl`), so
-- the bound rides the SM7.B lemmas unchanged rather than being re-derived.
-- ============================================================================

/-- **WS-SM SM7.C**: the operational per-core handler preserves the pending
bound — its shootdown-state effect is the single-view handler's, which only
drains. -/
theorem handleTlbShootdownReqOnCorePerCore_preserves_pendingBounded
    {st : SystemState} (hB : pendingBounded st.tlbShootdown) (c : CoreId) :
    pendingBounded (handleTlbShootdownReqOnCorePerCore st c).tlbShootdown := by
  rw [handleTlbShootdownReqOnCorePerCore_tlbShootdown_eq]
  exact handleTlbShootdownReqOnCore_preserves_pendingBounded hB c

/-- **WS-SM SM7.F.3**: the window-restricted per-core handler preserves the
pending bound.  A window drain removes a *sub*list of the whole-queue drain, so
the bound survives the descriptors it deliberately leaves behind. -/
theorem handleTlbShootdownReqOnCorePerCoreInWindow_preserves_pendingBounded
    {st : SystemState} (hB : pendingBounded st.tlbShootdown) (c : CoreId)
    (lo hi : Nat) :
    pendingBounded
      (handleTlbShootdownReqOnCorePerCoreInWindow st c lo hi).tlbShootdown := by
  rw [handleTlbShootdownReqOnCorePerCoreInWindow_tlbShootdown_eq]
  exact handleTlbShootdownReqOnCoreInWindow_preserves_pendingBounded hB c lo hi

/-- **WS-SM SM7.F.3**: the catch-up fold over the round's targets preserves the
pending bound. -/
theorem foldl_handleTlbShootdownReqOnCorePerCoreInWindow_preserves_pendingBounded
    (lo hi : Nat) (cs : List CoreId) {st : SystemState}
    (hB : pendingBounded st.tlbShootdown) :
    pendingBounded
      (cs.foldl (fun s c => handleTlbShootdownReqOnCorePerCoreInWindow s c lo hi)
        st).tlbShootdown := by
  induction cs generalizing st with
  | nil => simpa using hB
  | cons t rest ih =>
    rw [List.foldl_cons]
    exact ih (handleTlbShootdownReqOnCorePerCoreInWindow_preserves_pendingBounded hB t lo hi)

/-- **WS-SM SM7.F.3**: the live catch-up
(`SyscallDispatchEntry.completeShootdownRounds`) carries the **12th
`proofLayerInvariantBundle` conjunct**.  The initiator drain touches only
`perCoreTlb`, so the bound is exactly the target fold's. -/
theorem shootdownCatchUpPerCoreInWindow_preserves_pendingBounded
    {st : SystemState} (hB : pendingBounded st.tlbShootdown) (execCore : CoreId)
    (ops : List TlbInvalidation) (lo hi : Nat) :
    pendingBounded
      (shootdownCatchUpPerCoreInWindow st execCore ops lo hi).tlbShootdown := by
  unfold shootdownCatchUpPerCoreInWindow
  rw [drainInitiatorPerCoreView_tlbShootdown]
  exact foldl_handleTlbShootdownReqOnCorePerCoreInWindow_preserves_pendingBounded
    lo hi (shootdownTargets execCore) hB

/-- **WS-SM SM7.F.3 (PR #854 review)**: the per-core handler preserves the
**15th `proofLayerInvariantBundle` conjunct**. -/
theorem handleTlbShootdownReqOnCorePerCore_preserves_ackBounded
    {st : SystemState} (hW : ackBounded st.tlbShootdown) (c : CoreId) :
    ackBounded (handleTlbShootdownReqOnCorePerCore st c).tlbShootdown := by
  rw [handleTlbShootdownReqOnCorePerCore_tlbShootdown_eq]
  exact handleTlbShootdownReqOnCore_preserves_ackBounded hW c

/-- **WS-SM SM7.F.3 (PR #854 review)**: the window per-core handler frames the
round counter — it acknowledges, it never opens. -/
theorem handleTlbShootdownReqOnCorePerCoreInWindow_roundGeneration
    (st : SystemState) (c : CoreId) (lo hi : Nat) :
    (handleTlbShootdownReqOnCorePerCoreInWindow st c lo hi).tlbShootdown.roundGeneration
      = st.tlbShootdown.roundGeneration := by
  rw [handleTlbShootdownReqOnCorePerCoreInWindow_tlbShootdown_eq]
  exact completeShootdownOnCoreInWindow_frame_roundGeneration _ _ _ _

/-- **WS-SM SM7.F.3 (PR #854 review)**: the window per-core handler preserves
well-formedness, for a window that does not reach past the round counter. -/
theorem handleTlbShootdownReqOnCorePerCoreInWindow_preserves_ackBounded
    {st : SystemState} (hW : ackBounded st.tlbShootdown) (c : CoreId)
    {lo hi : Nat} (hhi : hi ≤ st.tlbShootdown.roundGeneration) :
    ackBounded
      (handleTlbShootdownReqOnCorePerCoreInWindow st c lo hi).tlbShootdown := by
  rw [handleTlbShootdownReqOnCorePerCoreInWindow_tlbShootdown_eq]
  exact completeShootdownOnCoreInWindow_preserves_ackBounded hW c hhi

/-- **WS-SM SM7.F.3 (PR #854 review)**: the catch-up fold preserves
well-formedness.  The window bound stays below the counter along the whole
fold because every step frames it. -/
theorem foldl_handleTlbShootdownReqOnCorePerCoreInWindow_preserves_ackBounded
    (lo hi : Nat) (cs : List CoreId) {st : SystemState}
    (hW : ackBounded st.tlbShootdown)
    (hhi : hi ≤ st.tlbShootdown.roundGeneration) :
    ackBounded
      (cs.foldl (fun s c => handleTlbShootdownReqOnCorePerCoreInWindow s c lo hi)
        st).tlbShootdown := by
  induction cs generalizing st with
  | nil => simpa using hW
  | cons t rest ih =>
    rw [List.foldl_cons]
    refine ih (handleTlbShootdownReqOnCorePerCoreInWindow_preserves_ackBounded hW t hhi) ?_
    rw [handleTlbShootdownReqOnCorePerCoreInWindow_roundGeneration]
    exact hhi

/-- **WS-SM SM7.F.3 (PR #854 review)**: the live catch-up
(`SyscallDispatchEntry.completeShootdownRounds`) carries the **15th
`proofLayerInvariantBundle` conjunct**.  The initiator drain touches only
`perCoreTlb`, so the property is exactly the target fold's. -/
theorem shootdownCatchUpPerCoreInWindow_preserves_ackBounded
    {st : SystemState} (hW : ackBounded st.tlbShootdown) (execCore : CoreId)
    (ops : List TlbInvalidation) {lo hi : Nat}
    (hhi : hi ≤ st.tlbShootdown.roundGeneration) :
    ackBounded
      (shootdownCatchUpPerCoreInWindow st execCore ops lo hi).tlbShootdown := by
  unfold shootdownCatchUpPerCoreInWindow
  rw [drainInitiatorPerCoreView_tlbShootdown]
  exact foldl_handleTlbShootdownReqOnCorePerCoreInWindow_preserves_ackBounded
    lo hi (shootdownTargets execCore) hW hhi

/-- **WS-SM SM7.F.3 (PR #854 review)**: the whole-queue per-core catch-up
preserves well-formedness too, so the conjunct does not depend on which drain
the seam runs. -/
theorem shootdownCatchUpPerCore_preserves_ackBounded
    {st : SystemState} (hW : ackBounded st.tlbShootdown) (execCore : CoreId)
    (ops : List TlbInvalidation) :
    ackBounded (shootdownCatchUpPerCore st execCore ops).tlbShootdown := by
  unfold shootdownCatchUpPerCore
  rw [drainInitiatorPerCoreView_tlbShootdown]
  suffices h : ∀ (cs : List CoreId) (s : SystemState),
      ackBounded s.tlbShootdown →
      ackBounded
        (cs.foldl handleTlbShootdownReqOnCorePerCore s).tlbShootdown from
    h (shootdownTargets execCore) st hW
  intro cs
  induction cs with
  | nil => intro s h; exact h
  | cons t rest ih =>
    intro s h
    rw [List.foldl_cons]
    exact ih _ (handleTlbShootdownReqOnCorePerCore_preserves_ackBounded h t)

/-- **WS-SM SM7.C**: the whole-queue per-core catch-up (the v0.32.81 live form,
superseded by the window form above) preserves the pending bound too, so the
conjunct does not depend on which drain the seam runs. -/
theorem shootdownCatchUpPerCore_preserves_pendingBounded
    {st : SystemState} (hB : pendingBounded st.tlbShootdown) (execCore : CoreId)
    (ops : List TlbInvalidation) :
    pendingBounded (shootdownCatchUpPerCore st execCore ops).tlbShootdown := by
  unfold shootdownCatchUpPerCore
  rw [drainInitiatorPerCoreView_tlbShootdown]
  suffices h : ∀ (cs : List CoreId) (s : SystemState),
      pendingBounded s.tlbShootdown →
      pendingBounded
        (cs.foldl handleTlbShootdownReqOnCorePerCore s).tlbShootdown from
    h (shootdownTargets execCore) st hB
  intro cs
  induction cs with
  | nil => intro s hs; simpa using hs
  | cons t rest ih =>
    intro s hs
    rw [List.foldl_cons]
    exact ih _ (handleTlbShootdownReqOnCorePerCore_preserves_pendingBounded hs t)

-- ============================================================================
-- SM7.F.1 — Translation-walk fill seam (PR #844 review-2 P2, Comment 2)
--
-- The hardware TLB *fill*: on a memory access whose translation misses the
-- TLB, the page-table walker resolves the address and caches the translation.
-- The v0.32.80–83 model only ever *drained* `perCoreTlb` on the live path
-- (invalidations/shootdowns), never filled it, so a real cached translation
-- could not be represented.  `tlbFillOnCore` is the fill: it resolves
-- `(asid, vaddr)` through the CURRENT page tables and caches the
-- *consistent-by-construction* translation, so a walk can never install a
-- stale entry.  This is the operative primitive the live wiring (SM7.F.4) will
-- use; the honest pending-aware invariant it needs is SM7.F.2, and round-
-- generation-tagged catch-up is SM7.F.3 (see the plan §SM7.F).
-- ============================================================================

/-- **WS-SM SM7.F.1**: the translation a page-table walk resolves for
`(asid, vaddr)` against the current page tables — `some entry` iff the address
is mapped (`resolveAsidRoot` → `VSpaceRoot.lookup` both succeed), and the
resulting entry's `(paddr, perms)` are exactly the walked mapping (so it is
consistent by construction). -/
def tlbWalkEntry (st : SystemState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) :
    Option TlbEntry :=
  match resolveAsidRoot st asid with
  | none => none
  | some p =>
    match p.2.lookup vaddr with
    | none => none
    | some q => some { asid := asid, vaddr := vaddr, paddr := q.1, perms := q.2 }

/-- **WS-SM SM7.F.1**: a walked entry satisfies the `tlbInsertOnCore` walker
contract — for its own `(asid, vaddr)`, the current page tables resolve to
exactly its `(paddr, perms)`.  This is what makes a fill consistency-safe. -/
theorem tlbWalkEntry_matches (st : SystemState) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) {entry : TlbEntry}
    (h : tlbWalkEntry st asid vaddr = some entry) :
    tlbEntryConsistent st entry := by
  unfold tlbWalkEntry at h
  cases hres : resolveAsidRoot st asid with
  | none => simp [hres] at h
  | some p =>
    cases hlk : p.2.lookup vaddr with
    | none => simp [hres, hlk] at h
    | some q =>
      simp only [hres, hlk, Option.some.injEq] at h
      subst h
      exact ⟨p.1, p.2, hres, hlk⟩

/-- **WS-SM SM7.F.1** (the fill): the hardware page-table walker fills core
`c`'s TLB with the translation it resolved for `(asid, vaddr)`.  On a mapped
address it caches the consistent-by-construction entry (`tlbWalkEntry`); on an
unmapped address it caches nothing.  Unlike the raw `tlbInsertOnCore` (which
accepts an arbitrary entry), a `tlbFillOnCore` result is always page-table
consistent, so it is the fill the live translation path can use soundly. -/
noncomputable def tlbFillOnCore (st : SystemState) (c : CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) : SystemState :=
  match tlbWalkEntry st asid vaddr with
  | none => st
  | some entry => tlbInsertOnCore st c entry

/-- WS-ZA ZA5.4: the walked entry of a translation written over the cell `r` (a
core's spare): out of line, so `r` is the only cell the compiler can write it
into, and its generation reads back through `r` so that `r` stays live, since an
update of every field would drop `r` and build a fresh cell.  Equal to the walked
entry of those fields (`tlbEntryOverwrite_eq`). -/
@[noinline] def tlbEntryOverwrite (r : TlbEntry) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions) : TlbEntry :=
  { asid, vaddr, paddr, perms,
    asidGeneration := if r.asidGeneration = 0 then r.asidGeneration else 0 }

theorem tlbEntryOverwrite_eq (r : TlbEntry) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions) :
    tlbEntryOverwrite r asid vaddr paddr perms =
      { asid := asid, vaddr := vaddr, paddr := paddr, perms := perms } := by
  unfold tlbEntryOverwrite; split <;> simp_all

/-- WS-ZA ZA5.4: the walked entry of a translation, built fresh (a core with no
spare cell).  Out of line, so it is built only here. -/
@[noinline] def tlbEntryOfFields (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions) : TlbEntry :=
  { asid, vaddr, paddr, perms }

/-- WS-ZA ZA5.4: core `c`'s spare cells replaced by `v`, out of line, so the
state is written in place by the one update.  The spares are logically one
value, so this is the state itself (`setTlbSpareOnCore_eq`). -/
def setTlbSpareOnCore (st : SystemState) (c : CoreId) (v : Squash (List TlbEntry)) :
    SystemState :=
  { st with perCoreTlbSpare := st.perCoreTlbSpare.set c.val v c.isLt }

theorem setTlbSpareOnCore_eq (st : SystemState) (c : CoreId) (v : Squash (List TlbEntry)) :
    setTlbSpareOnCore st c v = st :=
  SystemState.with_perCoreTlbSpare _ _

/-- WS-ZA ZA5.4: core `c`'s view with the walked entry of a translation on its
front, given the core's spare cells `spare`, which the caller has taken out of
their slot so nothing else holds them: the first spare and its list cell become
the new entry and its cell.  With no spare, the entry is built.  The view is
read before the state is handed on, and each write is a single-field update out
of line, so the state is written in place. -/
@[inline] def tlbPushFrom (st : SystemState) (c : CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (spare : List TlbEntry) : SystemState :=
  match spare with
  | r :: rest =>
    let es := (tlbOnCore st c).entries
    setTlbOnCore (setTlbSpareOnCore st c (Squash.mk rest)) c
      { entries := tlbEntryOverwrite r asid vaddr paddr perms :: es }
  | [] =>
    setTlbOnCore st c { entries := tlbEntryOfFields asid vaddr paddr perms :: (tlbOnCore st c).entries }

theorem tlbPushFrom_eq (st : SystemState) (c : CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (spare : List TlbEntry) :
    tlbPushFrom st c asid vaddr paddr perms spare =
      setTlbOnCore st c
        { entries := { asid := asid, vaddr := vaddr, paddr := paddr, perms := perms } ::
            (tlbOnCore st c).entries } := by
  unfold tlbPushFrom tlbEntryOfFields
  cases spare with
  | nil => rfl
  | cons r rest => simp only [tlbEntryOverwrite_eq, setTlbSpareOnCore_eq]

/-- WS-ZA ZA5.4: core `c`'s view with the walked entry of a translation on its
front, out of line: the core's spares are read and their slot cleared before
they are matched, so the entry and its cell are the core's first spare when it
has one (`tlbPushFrom`). -/
@[noinline] def tlbPushWalked (st : SystemState) (c : CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) (perms : PagePermissions) : SystemState :=
  let sp := st.perCoreTlbSpare.get c
  Quot.lift (tlbPushFrom (setTlbSpareOnCore st c (Squash.mk [])) c asid vaddr paddr perms)
    (fun a b _ => by rw [tlbPushFrom_eq, tlbPushFrom_eq]) sp

theorem tlbPushWalked_eq (st : SystemState) (c : CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) (perms : PagePermissions) :
    tlbPushWalked st c asid vaddr paddr perms =
      setTlbOnCore st c
        { entries := { asid := asid, vaddr := vaddr, paddr := paddr, perms := perms } ::
            (tlbOnCore st c).entries } := by
  unfold tlbPushWalked
  induction st.perCoreTlbSpare.get c using Squash.ind with
  | h l =>
    show tlbPushFrom _ c asid vaddr paddr perms l = _
    rw [tlbPushFrom_eq, setTlbSpareOnCore_eq]

/-- WS-ZA ZA5.4: **`tlbFillOnCore` as compiled** — the walk's ASID table, root
and mapping read in place, the view searched field by field
(`tlbEntriesHoldWalked`), and a new entry written over one of the core's spare
cells (`tlbPushWalked`), so a fill on a core with a spare allocates nothing; the
ASID's root is read as its entry's word (`SystemState.asidEntryWordAt`), so no
`Option` is built.
`ASID.invalid` fills nothing, as `resolveAsidRoot` resolves no root under it
(WS-SX SX53.2 part 3). -/
@[inline] def tlbFillOnCoreWords (st : SystemState) (c : CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) : SystemState :=
  if asid = SeLe4n.ASID.invalid then st else
  let w := st.asidEntryWordAt asid
  if w = 0 then st else
    match st.getVSpaceRoot? (SeLe4n.ObjId.ofNat (w - 1)) with
    | none => st
    | some root =>
      if root.asid = asid then
        match root.lookup vaddr with
        | none => st
        | some q =>
          if tlbEntriesHoldWalked (tlbOnCore st c).entries asid vaddr q.1 q.2 then st
          else tlbPushWalked st c asid vaddr q.1 q.2
      else st

@[csimp] theorem tlbFillOnCore_eq_words : @tlbFillOnCore = @tlbFillOnCoreWords := by
  funext st c asid vaddr
  unfold tlbFillOnCore tlbFillOnCoreWords tlbWalkEntry resolveAsidRoot
  by_cases hI : asid = SeLe4n.ASID.invalid
  · simp only [hI, if_true]
  simp only [hI, if_false]
  rw [SystemState.asidLookup_eq_entryWord]
  unfold SeLe4n.Model.asidEntryRoot?
  by_cases hW : st.asidEntryWordAt asid = 0
  · simp only [hW, if_true]
  simp only [hW, if_false]
  generalize SeLe4n.ObjId.ofNat (st.asidEntryWordAt asid - 1) = oid
  cases hV : st.getVSpaceRoot? oid with
  | none => rfl
  | some root =>
  dsimp only
  by_cases hEq : root.asid = asid
  · simp only [hEq, if_true]
    cases hL : root.lookup vaddr with
    | none => rfl
    | some q =>
      dsimp only
      unfold tlbInsertOnCore
      rw [tlbEntriesHoldWalked_eq, tlbPushWalked_eq]
  · simp only [hEq, if_false]

/-- **WS-SM SM7.F.1**: a fill frames the page-table subsystem + the shootdown
state — it only touches `perCoreTlb`. -/
theorem tlbFillOnCore_frame (st : SystemState) (c : CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) :
    (tlbFillOnCore st c asid vaddr).objects = st.objects ∧
    (tlbFillOnCore st c asid vaddr).asidPools = st.asidPools ∧
    (tlbFillOnCore st c asid vaddr).tlbShootdown = st.tlbShootdown := by
  unfold tlbFillOnCore
  cases tlbWalkEntry st asid vaddr with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some entry =>
    exact ⟨(tlbInsertOnCore_frame st c entry).1,
           (tlbInsertOnCore_frame st c entry).2.1,
           (tlbInsertOnCore_frame st c entry).2.2.2.2⟩

/-- **WS-SM SM7.F.1**: a fill on core `c` leaves every other core's view
unchanged — a hardware walk is a local event (the SMP asymmetry). -/
theorem tlbFillOnCore_tlbOnCore_ne (st : SystemState) {c c' : CoreId}
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (h : c ≠ c') :
    tlbOnCore (tlbFillOnCore st c asid vaddr) c' = tlbOnCore st c' := by
  unfold tlbFillOnCore
  cases tlbWalkEntry st asid vaddr with
  | none => rfl
  | some entry => exact tlbInsertOnCore_tlbOnCore_ne st entry h

/-- **WS-SM SM7.F.1** (the fill is consistency-safe): a translation-walk fill
preserves the per-core invariant — it caches only a mapping it resolved from
the current page tables, so the fresh entry is consistent by construction
(`tlbWalkEntry_matches` discharges the `tlbInsertOnCore_preserves_…` walker
contract).  Because the fill never installs a stale entry, wiring it into the
live path (SM7.F.4) will preserve consistency in the quiescent state — the
honest pending-aware form is SM7.F.2. -/
theorem tlbFillOnCore_preserves_tlbInvalidationConsistent_perCore
    (st : SystemState) (c : CoreId) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (h : tlbInvalidationConsistent_perCore st) :
    tlbInvalidationConsistent_perCore (tlbFillOnCore st c asid vaddr) := by
  unfold tlbFillOnCore
  cases hw : tlbWalkEntry st asid vaddr with
  | none => exact h
  | some entry =>
    exact tlbInsertOnCore_preserves_tlbInvalidationConsistent_perCore st c entry h
      (tlbWalkEntry_matches st asid vaddr hw)

-- ============================================================================
-- SM7.F (initiator-atomic seam) — the shootdown-aware unmap that retires the
-- initiator's own per-core view *atomically* with the round posting
-- (PR #844 review-2 P2 closure).
-- ============================================================================

/-- **WS-SM SM7.F**: the entry-level page-table frame for a page
`vspaceUnmapPageWithFlush`.  An entry whose `(asid, vaddr)` is **not** the
unmapped pair stays consistent across the unmap — the unmap changes exactly the
erased mapping, and the scalar flush touches no page table.  The per-core lift
of the scalar `vspaceUnmapPageWithFlush_preserves_tlbConsistent` (via the raw
`vspaceUnmapPage_entry_consistent_frame`). -/
theorem vspaceUnmapPageWithFlush_tlbEntryConsistent_frame
    {st stF : SystemState} (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (hObjK : st.objects.invExtK)
    (hMappingsWF : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) → root.mappings.invExt)
    (hMappingsSize : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) →
        root.mappings.size < root.mappings.capacity)
    (hStep : vspaceUnmapPageWithFlush asid vaddr st = .ok ((), stF))
    {e : TlbEntry} (hNotMatch : ¬(e.asid = asid ∧ e.vaddr = vaddr))
    (hCon : tlbEntryConsistent st e) :
    tlbEntryConsistent stF e := by
  unfold vspaceUnmapPageWithFlush at hStep
  revert hStep
  cases hBase : vspaceUnmapPage asid vaddr st with
  | error e' => intro hStep; cases hStep
  | ok pair =>
      simp only [Except.ok.injEq, Prod.mk.injEq]
      intro hStep
      have hObj : stF.objects = pair.2.objects := by rw [← hStep.2]
      have hAsid : stF.asidPools = pair.2.asidPools := by rw [← hStep.2]
      -- the pre-state conjunction gives the resolution witness AND the implication
      -- form the (implication-shaped) VSpace frame lemma consumes
      obtain ⟨rid, r, hres_st, hlk_st⟩ := hCon
      have hImplPre : ∀ rootId root, resolveAsidRoot st e.asid = some (rootId, root) →
          VSpaceRoot.lookup root e.vaddr = some (e.paddr, e.perms) := by
        intro rootId root hR
        rw [hres_st, Option.some.injEq, Prod.mk.injEq] at hR
        obtain ⟨rfl, rfl⟩ := hR; exact hlk_st
      have hImplMid : ∀ rootId root, resolveAsidRoot pair.2 e.asid = some (rootId, root) →
          VSpaceRoot.lookup root e.vaddr = some (e.paddr, e.perms) :=
        vspaceUnmapPage_entry_consistent_frame st pair.2 asid vaddr hBase
          hObjK hMappingsWF hMappingsSize e hNotMatch hImplPre
      -- the unmap never unbinds an ASID: `e.asid` still resolves post-unmap
      have hIsSomeMid : (resolveAsidRoot pair.2 e.asid).isSome :=
        vspaceUnmapPage_resolveAsidRoot_isSome asid vaddr hBase hObjK 
          (Option.isSome_iff_exists.mpr ⟨(rid, r), hres_st⟩)
      obtain ⟨⟨rid', r'⟩, hres_mid⟩ := Option.isSome_iff_exists.mp hIsSomeMid
      exact tlbEntryConsistent_of_frame hObj hAsid
        ⟨rid', r', hres_mid, hImplMid rid' r' hres_mid⟩

/-- **WS-SM SM7.F** (the initiator-atomic seam — PR #844 review-2 P2 closure):
the shootdown-aware page unmap that retires the *initiator's own* per-core view
**atomically** with the round posting.  `vspaceUnmapPageWithShootdown` erases
the page-table entry, flushes the initiator's scalar TLB, and posts covering
descriptors to the **remote** targets (`shootdownTargets executingCore`, which
*excludes* the initiator).  This wrapper additionally retires the operand on the
initiator's own `perCoreTlb` view (`drainInitiatorPerCoreView`), modelling the
initiator's local `tlbi` — which real hardware executes synchronously as part of
the round.  Without this atomic step the initiator's own view would be stale
**and** uncovered (its queue holds no descriptor for the operand) until the
deferred catch-up commit, so the pending-aware invariant
(`tlbInvalidationConsistent_perCore`) would be false in the committed
intermediate state.  Trace-safe: `perCoreTlb` is not in `projectState`. -/
def vspaceUnmapPageWithShootdownPerCore (executingCore : CoreId)
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) : Kernel Unit :=
  fun st =>
    match vspaceUnmapPageWithShootdown executingCore asid vaddr st with
    | .error e => .error e
    | .ok ((), st') =>
        .ok ((), drainInitiatorPerCoreView st' executingCore
          [encodePageInvalidation asid vaddr])

/-- **WS-SM SM7.F** (the per-core reasoning behind the theorem below): from a
quiescent, per-core-consistent pre-state, the committed post-state of the
initiator-atomic unmap — initiator view retired (`drainInitiatorPerCoreView`)
over the round posting (`tlbShootdownBroadcastCoalescing`) over the unmap-flush
`stF` — satisfies the pending-aware per-core invariant. -/
theorem vspaceUnmapPageWithShootdownPerCore_preserves_of_flush
    {executingCore : CoreId} {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st stF : SystemState}
    (hq : shootdownQuiescent st.tlbShootdown)
    (hConsist : tlbInvalidationConsistent_perCore st)
    (hObjK : st.objects.invExtK)
    (hMappingsWF : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) → root.mappings.invExt)
    (hMappingsSize : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) →
        root.mappings.size < root.mappings.capacity)
    (hUF' : vspaceUnmapPageWithFlush asid vaddr st = .ok ((), stF)) :
    tlbInvalidationConsistent_perCore
      (drainInitiatorPerCoreView
        (tlbShootdownBroadcastCoalescing stF executingCore
          (shootdownTargets executingCore) (encodePageInvalidation asid vaddr))
        executingCore [encodePageInvalidation asid vaddr]) := by
  -- every per-core view frames across the unmap-flush + broadcast
  have hview : ∀ d,
      tlbOnCore (tlbShootdownBroadcastCoalescing stF executingCore
        (shootdownTargets executingCore) (encodePageInvalidation asid vaddr)) d =
        tlbOnCore st d := by
    intro d
    show stF.perCoreTlb.get d = st.perCoreTlb.get d
    rw [vspaceUnmapPageWithFlush_perCoreTlb_eq asid vaddr st stF hUF']
  -- from quiescence every pre-state admissible entry is in fact consistent
  have hAllCon : ∀ d, ∀ e' ∈ (tlbOnCore st d).entries, tlbEntryConsistent st e' :=
    fun d e' hmem => tlbEntryConsistent_of_ok_of_quiescent hq (hConsist d e' hmem)
  -- the committed post-state frames the page tables (structure-update defeq)
  have hObjPost : (drainInitiatorPerCoreView
      (tlbShootdownBroadcastCoalescing stF executingCore
        (shootdownTargets executingCore) (encodePageInvalidation asid vaddr))
      executingCore [encodePageInvalidation asid vaddr]).objects = stF.objects := rfl
  have hAsidPost : (drainInitiatorPerCoreView
      (tlbShootdownBroadcastCoalescing stF executingCore
        (shootdownTargets executingCore) (encodePageInvalidation asid vaddr))
      executingCore [encodePageInvalidation asid vaddr]).asidPools = stF.asidPools := rfl
  intro c e he
  by_cases hc : c = executingCore
  · -- initiator core: the wrapper retired the operand on this view
    subst c
    rw [drainInitiatorPerCoreView_tlbOnCore_self] at he
    have hmemB := mem_of_mem_applyTlbInvalidations he
    rw [hview executingCore] at hmemB
    have hnm : tlbEntryMatches (encodePageInvalidation asid vaddr) e = false :=
      applyTlbInvalidations_survivor_not_matched
        [encodePageInvalidation asid vaddr] _ e he
        (encodePageInvalidation asid vaddr) (by simp)
    have hNotMatch : ¬(e.asid = asid ∧ e.vaddr = vaddr) := by
      rintro ⟨hA, hV⟩
      rw [encodePageInvalidation_matches asid vaddr hA hV] at hnm
      cases hnm
    have hConF : tlbEntryConsistent stF e :=
      vspaceUnmapPageWithFlush_tlbEntryConsistent_frame asid vaddr hObjK 
        hMappingsWF hMappingsSize hUF' hNotMatch (hAllCon executingCore e hmemB)
    exact Or.inl (tlbEntryConsistent_of_frame hObjPost hAsidPost hConF)
  · -- remote core: view unchanged, but the round posted a covering descriptor
    rw [drainInitiatorPerCoreView_tlbOnCore_ne _
      [encodePageInvalidation asid vaddr] (Ne.symm hc)] at he
    rw [hview c] at he
    by_cases hb : tlbEntryMatches (encodePageInvalidation asid vaddr) e = true
    · -- matched ⇒ now stale ⇒ rides the posted descriptor (pending disjunct)
      right
      have hpendEq : (drainInitiatorPerCoreView
          (tlbShootdownBroadcastCoalescing stF executingCore
            (shootdownTargets executingCore) (encodePageInvalidation asid vaddr))
          executingCore [encodePageInvalidation asid vaddr]).tlbShootdown.pendingOnCore c =
          (postShootdownRoundCoalescing stF.tlbShootdown executingCore
            (shootdownTargets executingCore)
            (encodePageInvalidation asid vaddr)).pendingOnCore c := rfl
      have hcov := postShootdownRoundCoalescing_covered stF.tlbShootdown
        executingCore (shootdownTargets_nodup executingCore)
        (encodePageInvalidation asid vaddr) c
        ((mem_shootdownTargets_iff executingCore c).mpr hc)
      rcases hcov with hdirect | ⟨d', hd'mem, hd'op⟩
      · refine ⟨roundDescriptor stF.tlbShootdown executingCore
          (encodePageInvalidation asid vaddr), ?_, hb⟩
        rw [hpendEq]; exact hdirect
      · refine ⟨d', ?_, ?_⟩
        · rw [hpendEq]; exact hd'mem
        · rw [hd'op]; exact tlbEntryMatches_vmalle1 e
    · -- not matched ⇒ still consistent (consistent disjunct)
      have hNotMatch : ¬(e.asid = asid ∧ e.vaddr = vaddr) := by
        rintro ⟨hA, hV⟩
        exact hb (encodePageInvalidation_matches asid vaddr hA hV)
      have hConF : tlbEntryConsistent stF e :=
        vspaceUnmapPageWithFlush_tlbEntryConsistent_frame asid vaddr hObjK 
          hMappingsWF hMappingsSize hUF' hNotMatch (hAllCon c e he)
      exact Or.inl (tlbEntryConsistent_of_frame hObjPost hAsidPost hConF)

/-- **WS-SM SM7.F**: the initiator-atomic unmap **preserves the pending-aware
per-core TLB invariant** from a quiescent shootdown state — the precondition the
live seam always satisfies (each round is drained + acknowledged in its catch-up
before the next syscall, so `st.tlbShootdown` is quiescent at every dispatch).

Per core:
* the **initiator** (`executingCore`) has the operand retired on its own view by
  the wrapper's `drainInitiatorPerCoreView`, so every survivor is a non-matching
  entry whose consistency rides the unmap page-table frame
  (`vspaceUnmapPageWithFlush_tlbEntryConsistent_frame`) — the *consistent*
  disjunct;
* a **remote** core keeps its view unchanged (its own SGI handler retires it in
  the catch-up), but the round posts a covering descriptor to it
  (`postShootdownRoundCoalescing_covered`), so a now-stale matching entry rides
  the *pending* disjunct while a non-matching entry rides the *consistent* one.

This is the theorem the SM7.F.2 invariant docstring's preservation story names:
the operation makes an entry stale **and** covers it (locally by invalidation,
remotely by a posted descriptor) atomically with the transition — so the 13th
`proofLayerInvariantBundle` conjunct is *never* false in the committed
intermediate state (PR #844 review-2 P2). -/
theorem vspaceUnmapPageWithShootdownPerCore_preserves_tlbInvalidationConsistent_perCore
    {executingCore : CoreId} {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {st st' : SystemState}
    (hq : shootdownQuiescent st.tlbShootdown)
    (hConsist : tlbInvalidationConsistent_perCore st)
    (hObjK : st.objects.invExtK)
    (hMappingsWF : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) → root.mappings.invExt)
    (hMappingsSize : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) →
        root.mappings.size < root.mappings.capacity)
    (hStep : vspaceUnmapPageWithShootdownPerCore executingCore asid vaddr st =
      .ok ((), st')) :
    tlbInvalidationConsistent_perCore st' := by
  unfold vspaceUnmapPageWithShootdownPerCore at hStep
  cases hUF : vspaceUnmapPageWithFlush asid vaddr st with
  | error e =>
      rw [(vspaceUnmapPageWithShootdown_error_iff executingCore asid vaddr st e).mpr hUF]
        at hStep
      simp at hStep
  | ok pair =>
      have hUF' : vspaceUnmapPageWithFlush asid vaddr st = .ok ((), pair.2) := hUF
      rw [vspaceUnmapPageWithShootdown_ok executingCore asid vaddr hUF'] at hStep
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      subst hStep
      exact vspaceUnmapPageWithShootdownPerCore_preserves_of_flush hq hConsist hObjK
        hMappingsWF hMappingsSize hUF'

-- ============================================================================
-- SM7.F.4(a)+(b)(ii) (initiator-atomic map seam + live fill) — the shootdown-
-- aware map that retires any stale initiator entry *and* caches the freshly-
-- established translation on the executing core's own per-core view.
-- ============================================================================

/-- **WS-SM SM7.F**: the entry-level page-table frame for a checked page
`vspaceMapPageCheckedWithFlushFromState`.  An entry whose `(asid, vaddr)` is
**not** the mapped pair stays consistent across the map — the map changes exactly
the newly-mapped entry, the bounds guards touch no page table, and the scalar
flush touches no page table.  The per-core lift of the raw
`vspaceMapPage_entry_consistent_frame`, carrying the *conjunction*-form
`tlbEntryConsistent` (post-Finding-1) via `vspaceMapPage_resolveAsidRoot_isSome`
(a map never unbinds an ASID). -/
theorem vspaceMapPageCheckedWithFlushFromState_tlbEntryConsistent_frame
    {st stF : SystemState} (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (hObjK : st.objects.invExtK)
    (hMappingsWF : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) → root.mappings.invExt)
    (hStep : vspaceMapPageCheckedWithFlushFromState asid vaddr paddr perms st
      = .ok ((), stF))
    {e : TlbEntry} (hNotMatch : ¬(e.asid = asid ∧ e.vaddr = vaddr))
    (hCon : tlbEntryConsistent st e) :
    tlbEntryConsistent stF e := by
  unfold vspaceMapPageCheckedWithFlushFromState at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · -- hStep : vspaceMapPageWithFlush asid vaddr paddr perms st = .ok ((), stF)
        unfold vspaceMapPageWithFlush at hStep
        revert hStep
        cases hBase : vspaceMapPage asid vaddr paddr perms st with
        | error e' => intro hStep; cases hStep
        | ok pair =>
            simp only [Except.ok.injEq, Prod.mk.injEq]
            intro hStep
            have hObj : stF.objects = pair.2.objects := by rw [← hStep.2]
            have hAsid : stF.asidPools = pair.2.asidPools := by rw [← hStep.2]
            obtain ⟨rid, r, hres_st, hlk_st⟩ := hCon
            have hImplPre : ∀ rootId root, resolveAsidRoot st e.asid = some (rootId, root) →
                VSpaceRoot.lookup root e.vaddr = some (e.paddr, e.perms) := by
              intro rootId root hR
              rw [hres_st, Option.some.injEq, Prod.mk.injEq] at hR
              obtain ⟨rfl, rfl⟩ := hR; exact hlk_st
            have hImplMid : ∀ rootId root, resolveAsidRoot pair.2 e.asid = some (rootId, root) →
                VSpaceRoot.lookup root e.vaddr = some (e.paddr, e.perms) :=
              vspaceMapPage_entry_consistent_frame st pair.2 asid vaddr paddr perms hBase
                hObjK hMappingsWF e hNotMatch hImplPre
            have hIsSomeMid : (resolveAsidRoot pair.2 e.asid).isSome :=
              vspaceMapPage_resolveAsidRoot_isSome asid vaddr paddr perms hBase hObjK 
                (Option.isSome_iff_exists.mpr ⟨(rid, r), hres_st⟩)
            obtain ⟨⟨rid', r'⟩, hres_mid⟩ := Option.isSome_iff_exists.mp hIsSomeMid
            exact tlbEntryConsistent_of_frame hObj hAsid
              ⟨rid', r', hres_mid, hImplMid rid' r' hres_mid⟩

/-- **WS-SM SM7.F.4(a)+(b)(ii)** (the initiator-atomic map seam + live fill): the
shootdown-aware page map that (1) retires any prior `(asid, vaddr)` translation
on the *initiator's own* per-core view and (2) caches the freshly-established
translation on the executing core.  `vspaceMapPageCheckedWithShootdownFromState`
installs the page-table entry, flushes the initiator's scalar TLB, and — on the
remap direction only — posts covering descriptors to the **remote** targets
(`shootdownTargets executingCore`, which *excludes* the initiator).  This wrapper
adds two `perCoreTlb`-only steps on the executing core: a
`drainInitiatorPerCoreView` (retiring any stale `(asid, vaddr)` entry the
initiator cached — a no-op today, since a *successful* checked map is always
fresh, `vspaceMapPageCheckedWithFlushFromState_ok_fresh`; kept as the
defense-in-depth mirror of the base wrapper's dead remap branch) followed by a
`tlbFillOnCore` (**SM7.F.4(a)**: the live fill — the executing core caches the
translation it just established, so `perCoreTlb` finally holds a *real* entry on
the live syscall path, making the per-core model operative instead of vacuous).
The fill is *consistent by construction* (`tlbWalkEntry` resolves the current
page tables).  Trace-safe: both steps touch only `perCoreTlb`, which is not in
`projectState`. -/
def vspaceMapPageCheckedWithShootdownFromStatePerCore (executingCore : CoreId)
    (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr)
    (perms : PagePermissions := PagePermissions.readOnly) : Kernel Unit :=
  fun st =>
    match vspaceMapPageCheckedWithShootdownFromState executingCore asid vaddr paddr
        perms st with
    | .error e => .error e
    | .ok ((), stM) =>
        .ok ((), tlbFillOnCore
          (drainInitiatorPerCoreView stM executingCore
            [encodePageInvalidation asid vaddr])
          executingCore asid vaddr)

/-- **WS-SM SM7.F.4**: the initiator-atomic map **preserves the pending-aware
per-core TLB invariant** from a quiescent shootdown state — the precondition the
live seam always satisfies (each round is drained + acknowledged in its catch-up
before the next syscall).  A *successful* checked map is always **fresh**
(`vspaceMapPageCheckedWithFlushFromState_ok_fresh`: `mapPage` rejects an occupied
vaddr), so:

* no shootdown is posted (the base wrapper commits exactly the flush-map,
  `vspaceMapPageCheckedWithShootdownFromState_fresh_inert`), leaving the shootdown
  state quiescent;
* every pre-existing cached entry (on any core) is *non-matching* for the freshly-
  mapped `(asid, vaddr)` — a matching entry would be consistent (quiescence), hence
  its address already translated, contradicting freshness — so it rides the map's
  entry-consistency frame (`…_tlbEntryConsistent_frame`) into the post-state;
* the executing core's `tlbFillOnCore` caches only the freshly-resolved,
  consistent-by-construction translation.

So every entry in the committed post-state is page-table consistent (the
*consistent* disjunct); the 13th `proofLayerInvariantBundle` conjunct holds
atomically with the transition. -/
theorem vspaceMapPageCheckedWithShootdownFromStatePerCore_preserves_tlbInvalidationConsistent_perCore
    {executingCore : CoreId} {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {paddr : SeLe4n.PAddr} {perms : PagePermissions} {st st' : SystemState}
    (hq : shootdownQuiescent st.tlbShootdown)
    (hConsist : tlbInvalidationConsistent_perCore st)
    (hObjK : st.objects.invExtK)
    (hMappingsWF : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) → root.mappings.invExt)
    (hStep : vspaceMapPageCheckedWithShootdownFromStatePerCore executingCore asid
      vaddr paddr perms st = .ok ((), st')) :
    tlbInvalidationConsistent_perCore st' := by
  unfold vspaceMapPageCheckedWithShootdownFromStatePerCore at hStep
  -- a successful checked map is always fresh, so the shootdown wrapper commits
  -- exactly the base flush-map — extract that flush-map witness `stFlush`
  cases hFlush : vspaceMapPageCheckedWithFlushFromState asid vaddr paddr perms st with
  | error e =>
      rw [show vspaceMapPageCheckedWithShootdownFromState executingCore asid vaddr
            paddr perms st = .error e by
          unfold vspaceMapPageCheckedWithShootdownFromState; rw [hFlush]] at hStep
      simp at hStep
  | ok pairF =>
      obtain ⟨u, stFlush⟩ := pairF; cases u
      have hFresh : vspaceHasTranslation st asid vaddr = false :=
        vspaceMapPageCheckedWithFlushFromState_ok_fresh asid vaddr paddr perms hFlush
      have hWrap : vspaceMapPageCheckedWithShootdownFromState executingCore asid
          vaddr paddr perms st = .ok ((), stFlush) := by
        rw [vspaceMapPageCheckedWithShootdownFromState_fresh_inert executingCore asid
          vaddr paddr perms st hFresh, hFlush]
      rw [hWrap] at hStep
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      subst hStep
      -- (1) the flush-map output is per-core consistent: every cached entry frames
      have hFlushConsist : tlbInvalidationConsistent_perCore stFlush := by
        intro c e he
        -- the map is a `perCoreTlb` frame, so `e` was in `st`'s view
        have hview : tlbOnCore stFlush c = tlbOnCore st c := by
          show stFlush.perCoreTlb.get c = st.perCoreTlb.get c
          rw [vspaceMapPageCheckedWithFlushFromState_perCoreTlb_eq asid vaddr paddr
            perms st stFlush hFlush]
        rw [hview] at he
        -- quiescence ⇒ the pre-state entry is genuinely consistent
        have hConSt : tlbEntryConsistent st e :=
          tlbEntryConsistent_of_ok_of_quiescent hq (hConsist c e he)
        -- fresh ⇒ `e` is not the mapped `(asid, vaddr)` pair
        have hNotMatch : ¬(e.asid = asid ∧ e.vaddr = vaddr) := by
          rintro ⟨hA, hV⟩
          obtain ⟨rid, r, hres, hlk⟩ := hConSt
          rw [hA] at hres; rw [hV] at hlk
          simp [vspaceHasTranslation, hres, hlk] at hFresh
        exact Or.inl (vspaceMapPageCheckedWithFlushFromState_tlbEntryConsistent_frame
          asid vaddr paddr perms hObjK hMappingsWF hFlush hNotMatch hConSt)
      -- (2) the drain preserves it, and (3) the fill adds a consistent-by-
      -- construction entry, so the committed post-state is per-core consistent
      exact tlbFillOnCore_preserves_tlbInvalidationConsistent_perCore _ _ _ _
        (drainInitiatorPerCoreView_preserves_tlbInvalidationConsistent_perCore _ _ _
          hFlushConsist)

-- ============================================================================
-- The inner-shareable ASID invalidation (`TLBI ASIDE1IS`)
-- ============================================================================

/-- WS-SX SX42.1: **`op` retired on each of `cores`' views in turn**
(`tlbInvalidateOnCore`). -/
noncomputable def tlbInvalidateOnCores (st : SystemState) (op : TlbInvalidation) :
    List CoreId → SystemState
  | [] => st
  | c :: cs => tlbInvalidateOnCores (tlbInvalidateOnCore st c op) op cs

/-- Retiring an operand on a list of cores writes the per-core views alone. -/
theorem tlbInvalidateOnCores_eq_with (op : TlbInvalidation) :
    ∀ (st : SystemState) (cs : List CoreId),
      tlbInvalidateOnCores st op cs =
        { st with perCoreTlb := (tlbInvalidateOnCores st op cs).perCoreTlb }
  | st, [] => rfl
  | st, c :: cs => by
    unfold tlbInvalidateOnCores
    rw [tlbInvalidateOnCores_eq_with op _ cs]
    rfl

/-- An entry left on a core's view after `op` is retired on `cores` was there
before, and `op` does not cover it when the core is one of `cores`. -/
theorem mem_tlbInvalidateOnCores {op : TlbInvalidation} {c : CoreId} {e : TlbEntry} :
    ∀ (st : SystemState) (cs : List CoreId),
      e ∈ (tlbOnCore (tlbInvalidateOnCores st op cs) c).entries →
        e ∈ (tlbOnCore st c).entries ∧ (c ∈ cs → tlbEntryMatches op e = false)
  | st, [], h => ⟨h, fun hc => absurd hc List.not_mem_nil⟩
  | st, c0 :: cs, h => by
    unfold tlbInvalidateOnCores at h
    obtain ⟨h1, h2⟩ := mem_tlbInvalidateOnCores _ cs h
    by_cases hcc : c0 = c
    · subst hcc
      simp only [tlbInvalidateOnCore, setTlbOnCore_tlbOnCore_self] at h1
      have h1' := (mem_applyTlbInvalidation_iff _ op e).1 h1
      exact ⟨h1'.1, fun _ => h1'.2⟩
    · rw [tlbInvalidateOnCore_tlbOnCore_ne st op hcc] at h1
      refine ⟨h1, fun hc => ?_⟩
      rcases List.mem_cons.1 hc with hc | hc
      · exact absurd hc.symm hcc
      · exact h2 hc

/-- WS-SX SX42.1: **the inner-shareable invalidation of ASID `asid`**
(`TLBI ASIDE1IS`, the `PhysicalWrite.invalidateAsid` the HAL performs).  It
completes on every core before the issuing core goes on (the barrier after
it), so the model retires the ASID's entries on the scalar view and on every
core's view at once, and posts nothing to the shootdown state. -/
noncomputable def tlbInvalidateAsidBroadcast (st : SystemState) (asid : SeLe4n.ASID) :
    SystemState :=
  tlbInvalidateOnCores { st with tlb := adapterFlushTlbByAsid st.tlb asid }
    (encodeAsidInvalidation asid) allCores

/-- The broadcast writes the scalar view and the per-core views alone. -/
theorem tlbInvalidateAsidBroadcast_eq_with (st : SystemState) (asid : SeLe4n.ASID) :
    tlbInvalidateAsidBroadcast st asid =
      { st with tlb := adapterFlushTlbByAsid st.tlb asid,
                perCoreTlb := (tlbInvalidateAsidBroadcast st asid).perCoreTlb } := by
  unfold tlbInvalidateAsidBroadcast
  rw [tlbInvalidateOnCores_eq_with]

@[simp] theorem tlbInvalidateAsidBroadcast_objects (st : SystemState) (asid : SeLe4n.ASID) :
    (tlbInvalidateAsidBroadcast st asid).objects = st.objects := by
  rw [tlbInvalidateAsidBroadcast_eq_with]
@[simp] theorem tlbInvalidateAsidBroadcast_asidPools (st : SystemState) (asid : SeLe4n.ASID) :
    (tlbInvalidateAsidBroadcast st asid).asidPools = st.asidPools := by
  rw [tlbInvalidateAsidBroadcast_eq_with]
@[simp] theorem tlbInvalidateAsidBroadcast_scheduler (st : SystemState) (asid : SeLe4n.ASID) :
    (tlbInvalidateAsidBroadcast st asid).scheduler = st.scheduler := by
  rw [tlbInvalidateAsidBroadcast_eq_with]
@[simp] theorem tlbInvalidateAsidBroadcast_machine (st : SystemState) (asid : SeLe4n.ASID) :
    (tlbInvalidateAsidBroadcast st asid).machine = st.machine := by
  rw [tlbInvalidateAsidBroadcast_eq_with]

@[simp] theorem tlbInvalidateAsidBroadcast_tlbShootdown (st : SystemState) (asid : SeLe4n.ASID) :
    (tlbInvalidateAsidBroadcast st asid).tlbShootdown = st.tlbShootdown := by
  rw [tlbInvalidateAsidBroadcast_eq_with]

@[simp] theorem tlbInvalidateAsidBroadcast_tlb (st : SystemState) (asid : SeLe4n.ASID) :
    (tlbInvalidateAsidBroadcast st asid).tlb = adapterFlushTlbByAsid st.tlb asid := by
  rw [tlbInvalidateAsidBroadcast_eq_with]

/-- The broadcast moves none of the bookkeeping ghosts. -/
theorem tlbInvalidateAsidBroadcast_ghostsKept (st : SystemState) (asid : SeLe4n.ASID) :
    SystemState.ghostsKept (tlbInvalidateAsidBroadcast st asid) st := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [tlbInvalidateAsidBroadcast_eq_with] <;>
    first | rfl | exact Nat.le_refl _ | (intro h; exact ⟨h, fun _ => rfl⟩)

/-- An entry left on any core's view after the broadcast was there before, of
another ASID. -/
theorem mem_tlbInvalidateAsidBroadcast {st : SystemState} {asid : SeLe4n.ASID} {c : CoreId}
    {e : TlbEntry} (h : e ∈ (tlbOnCore (tlbInvalidateAsidBroadcast st asid) c).entries) :
    e ∈ (tlbOnCore st c).entries ∧ e.asid ≠ asid := by
  obtain ⟨h1, h2⟩ := mem_tlbInvalidateOnCores _ _ h
  refine ⟨h1, fun hA => ?_⟩
  have := h2 (mem_allCores c)
  simp [encodeAsidInvalidation, tlbEntryMatches, hA] at this

/-- WS-SX SX43 (review): the ASID operand of encoded ASID `a` retired on core
`c`'s view as compiled: a view holding none of the ASID's entries is left where
it is, and one holding some is drained in place (`tlbDrainOperand`), its covered
entries' cells becoming the core's spares, so no operand, view or cell is
built.  Equal to the specification (`tlbDrainAsidOnCore_eq`). -/
def tlbDrainAsidOnCore (st : SystemState) (c : CoreId) (a : UInt16) : SystemState :=
  if anyAsidEntryMatches a (tlbOnCore st c).entries then tlbDrainOperand st c a false 0
  else st

/-- WS-SX SX42.1: the ASID operand of encoded ASID `a` retired on each of
`cores`' views as compiled, one view at a time (`tlbDrainAsidOnCore`). -/
def tlbDrainAsidOnCores (st : SystemState) (a : UInt16) : List CoreId → SystemState
  | [] => st
  | c :: cs => tlbDrainAsidOnCores (tlbDrainAsidOnCore st c a) a cs

theorem tlbDrainAsidOnCore_eq (st : SystemState) (c : CoreId) (a : UInt16) :
    tlbDrainAsidOnCore st c a = tlbInvalidateOnCore st c (.aside1 a) := by
    unfold tlbDrainAsidOnCore
    rw [tlbInvalidateOnCore_eq_retire, tlbRetireOnCore_eq]
    split
    · next h =>
      rw [tlbDrainOperand_eq]
      unfold applyTlbInvalidation
      congr 3
      funext e
      simp [operandEntryMatches, tlbEntryMatches]
    · next h =>
      rw [anyAsidEntryMatches_eq, Bool.not_eq_true, anyTlbEntryMatches_eq_false] at h
      have hT : applyTlbInvalidation (tlbOnCore st c) (.aside1 a) = tlbOnCore st c := by
        unfold applyTlbInvalidation
        rw [List.filter_eq_self.2 (fun e he => by simp [h e he])]
      rw [hT, setTlbOnCore_tlbOnCore]

theorem tlbDrainAsidOnCores_eq (a : UInt16) :
    ∀ (st : SystemState) (cs : List CoreId),
      tlbDrainAsidOnCores st a cs = tlbInvalidateOnCores st (.aside1 a) cs
  | st, [] => rfl
  | st, c :: cs => by
    unfold tlbDrainAsidOnCores tlbInvalidateOnCores
    rw [tlbDrainAsidOnCores_eq a _ cs, tlbDrainAsidOnCore_eq]

/-- WS-SX SX42.1: `tlbInvalidateAsidBroadcast` as compiled: the scalar view
flushed and the ASID's words compared with each core's view in place
(`tlbDrainAsidOnCores`). -/
def tlbInvalidateAsidBroadcastWords (st : SystemState) (asid : SeLe4n.ASID) : SystemState :=
  tlbDrainAsidOnCores { st with tlb := adapterFlushTlbByAsid st.tlb asid }
    (UInt16.ofNat asid.toNat) allCores

@[csimp] theorem tlbInvalidateAsidBroadcast_eq_words :
    @tlbInvalidateAsidBroadcast = @tlbInvalidateAsidBroadcastWords := by
  funext st asid
  unfold tlbInvalidateAsidBroadcast tlbInvalidateAsidBroadcastWords
  rw [tlbDrainAsidOnCores_eq]
  rfl

end SeLe4n.Kernel.Architecture
