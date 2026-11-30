-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Operations.ScrubAndUntyped
import SeLe4n.Model.Object.Unshare
import SeLe4n.Kernel.Architecture.TlbShootdownProtocol
import SeLe4n.Kernel.Architecture.PerCoreTlbModel
import SeLe4n.Kernel.Architecture.PerCoreCacheModel

/-!
A released ASID's TLB shootdown round (`asidReleaseRound`): one local
`TLBI ASIDE1` and one coalescing `.aside1` round to the remote cores, which the
final-delete retire posts for an address-space root it erases, with its framing
lemmas; and the carve's clean-to-PoU discharge for a zeroed frame.

WS-ZA ZA5.4 part 14 retired the in-place retype this module was written for
(`lifecycleRetypeWithCleanup`, `lifecycleRetypeDirectWithCleanup` and their
shootdown, per-core and instruction-cache wrappers): every object is now carved
from an untyped.  What remains is what the retire and the carve consume.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- A released ASID's shootdown round
-- ============================================================================

/-- **WS-SM SM7.F.4(b)(iii)** (one released ASID's round): one
`tlbFlushByASIDWithShootdown` — the local `TLBI ASIDE1`, which retires the
ASID's entries on the scalar view and on the executing core's own view
(`Architecture.tlbInvalidateOnCore`, WS-SX SX43 review), then the coalescing
`.aside1` round to the remote targets.  The final-delete retire posts it for an
address-space root it erases (`retireRecordedObject`), so every PE leaves the
root before the next carve can hand its page out. -/
noncomputable def asidReleaseRound (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (a : SeLe4n.ASID) (s : SystemState) : SystemState :=
  Architecture.tlbShootdownBroadcastCoalescing
    (Architecture.tlbInvalidateOnCore { s with tlb := adapterFlushTlbByAsid s.tlb a }
      executingCore (Architecture.encodeAsidInvalidation a))
    executingCore (Architecture.shootdownTargets executingCore)
    (Architecture.encodeAsidInvalidation a)

/-- WS-UC UC1: **`asidReleaseRound` as it runs** — the executing core's view
drained in place (`Architecture.tlbDrainAsidOnCores`), then the round written
over the ASID-round spare (`Architecture.tlbShootdownBroadcastAsid`), so a
VSpace root's final delete builds neither the round's operand, its descriptor,
its queue cell nor a view.  `asidReleaseRound_eq_impl` is the equality. -/
def asidReleaseRoundImpl (executingCore : SeLe4n.Kernel.Concurrency.CoreId)
    (a : SeLe4n.ASID) (s : SystemState) : SystemState :=
  Architecture.tlbShootdownBroadcastAsid
    (Architecture.tlbDrainAsidOnCores { s with tlb := adapterFlushTlbByAsid s.tlb a }
      (UInt16.ofNat a.toNat) [executingCore])
    executingCore (Architecture.shootdownTargets executingCore) a

@[csimp] theorem asidReleaseRound_eq_impl : @asidReleaseRound = @asidReleaseRoundImpl := by
  funext executingCore a s
  unfold asidReleaseRound asidReleaseRoundImpl
  rw [Architecture.tlbShootdownBroadcastAsid_eq, Architecture.tlbDrainAsidOnCores_eq]
  rfl

-- ----------------------------------------------------------------------------
-- WS-SM SM7.F.4(b)(iii): what the round writes
-- ----------------------------------------------------------------------------

/-- **WS-SM SM7.F.4(b)(iii)**: the round frames the object store. -/
theorem asidReleaseRound_objects
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (a : SeLe4n.ASID) (s : SystemState) :
    (asidReleaseRound executingCore a s).objects = s.objects := by
  unfold asidReleaseRound
  rw [(Architecture.tlbShootdownBroadcastCoalescing_frame _ _ _ _).1]
  rfl

/-- **WS-SM SM8.B.2**: the round frames the scheduler.

TLB maintenance is not scheduling: the step writes the scalar `tlb` and posts to
`tlbShootdown`, and neither is a per-core observable slot. -/
theorem asidReleaseRound_scheduler
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (a : SeLe4n.ASID) (s : SystemState) :
    (asidReleaseRound executingCore a s).scheduler = s.scheduler := by
  unfold asidReleaseRound
  rw [(Architecture.tlbShootdownBroadcastCoalescing_frame _ _ _ _).2.1]
  rfl

/-- **WS-SM SM8.B.2**: the round frames the machine, register banks
included. -/
theorem asidReleaseRound_machine
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (a : SeLe4n.ASID) (s : SystemState) :
    (asidReleaseRound executingCore a s).machine = s.machine := by
  unfold asidReleaseRound
  rw [(Architecture.tlbShootdownBroadcastCoalescing_frame _ _ _ _).2.2.1]
  rfl

/-- **WS-SM SM7.F.4(b)(iii)**: the round frames the ASID table. -/
theorem asidReleaseRound_asidTable
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (a : SeLe4n.ASID) (s : SystemState) :
    (asidReleaseRound executingCore a s).asidTable = s.asidTable := rfl

/-- **WS-SM SM7.F.4(b)(iii)**: the round's shootdown effect is the coalescing
round posting. -/
theorem asidReleaseRound_tlbShootdown
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (a : SeLe4n.ASID) (s : SystemState) :
    (asidReleaseRound executingCore a s).tlbShootdown =
      Architecture.postShootdownRoundCoalescing s.tlbShootdown executingCore
        (Architecture.shootdownTargets executingCore)
        (Architecture.encodeAsidInvalidation a) := rfl

/-- WS-SX SX43 (review): **the round keeps every core's cached translations
admissible** (`tlbInvalidationConsistent_perCore`) when every cached entry of
another ASID is consistent beforehand.  The released ASID's own entries leave
the executing core's view in the local invalidation and are covered on every
other core by the round's descriptor (`postShootdownRoundCoalescing_covered`);
the round writes no page table, so an entry of another ASID stays consistent. -/
theorem asidReleaseRound_preserves_tlbInvalidationConsistent_perCore
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (a : SeLe4n.ASID) {s : SystemState}
    (hOther : ∀ c, ∀ e ∈ (Architecture.tlbOnCore s c).entries, e.asid ≠ a →
      Architecture.tlbEntryConsistent s e) :
    Architecture.tlbInvalidationConsistent_perCore (asidReleaseRound executingCore a s) := by
  intro c e he
  have hMatch : ∀ {e : TlbEntry}, e.asid = a →
      Architecture.tlbEntryMatches (Architecture.encodeAsidInvalidation a) e = true := by
    intro e hA; simp [Architecture.encodeAsidInvalidation, Architecture.tlbEntryMatches, hA]
  have hFr : ∀ {e : TlbEntry}, Architecture.tlbEntryConsistent s e →
      Architecture.tlbEntryConsistent (asidReleaseRound executingCore a s) e :=
    Architecture.tlbEntryConsistent_of_frame (asidReleaseRound_objects _ _ _)
      (asidReleaseRound_asidTable _ _ _)
  have he1 : e ∈ (Architecture.tlbOnCore (Architecture.tlbInvalidateOnCore
      { s with tlb := adapterFlushTlbByAsid s.tlb a } executingCore
      (Architecture.encodeAsidInvalidation a)) c).entries := he
  by_cases hc : c = executingCore
  · subst hc
    simp only [Architecture.tlbInvalidateOnCore, Architecture.setTlbOnCore_tlbOnCore_self] at he1
    obtain ⟨hmem, hnm⟩ := (Architecture.mem_applyTlbInvalidation_iff _ _ e).1 he1
    have hne : e.asid ≠ a := fun hA => by rw [hMatch hA] at hnm; cases hnm
    exact Or.inl (hFr (hOther c e hmem hne))
  · rw [Architecture.tlbInvalidateOnCore_tlbOnCore_ne _ _ (Ne.symm hc)] at he1
    have hmem : e ∈ (Architecture.tlbOnCore s c).entries := he1
    by_cases hA : e.asid = a
    · right
      rcases Architecture.postShootdownRoundCoalescing_covered s.tlbShootdown executingCore
          (Architecture.shootdownTargets_nodup executingCore)
          (Architecture.encodeAsidInvalidation a) c
          ((Architecture.mem_shootdownTargets_iff executingCore c).mpr hc) with hd | ⟨d', hd', hop⟩
      · exact ⟨_, hd, hMatch hA⟩
      · exact ⟨d', hd', by rw [hop]; exact Architecture.tlbEntryMatches_vmalle1 e⟩
    · exact Or.inl (hFr (hOther c e hmem hA))

/-- **WS-BP post-landing audit (`v0.36.32`)** (the carve's obligation
discharged): the scrub of a RAM frame records one write, and that write's own
maintenance discharges the `.carveScrub` clean-to-PoU obligation over exactly
the page the scrub zeroes.

The clean rides **on** the scrub's physical write — the HAL performs
`PhysicalWrite.icacheMaintenance` as the last step of `apply_physical_write` —
because the zero is itself a deferred write the seam performs, and a clean
recorded as a separate ledger entry could be emitted in some order other than
right after the zero it cleans.  It would
be **false** at the pre-`v0.36.32` model, where the zeroing owed nothing and a
thread could map a freshly carved frame executable with its zeroes still in the
data cache and its previous owner's bytes at the Point of Unification. -/
theorem carveZeroFrame_discharges_carveScrub_obligation (st : SystemState)
    (frame : FrameObject) (hRam : frame.isDevice = false) :
    ∃ w op, (carveZeroFrame st frame).pendingPhysicalWrites =
        st.pendingPhysicalWrites ++ [w] ∧
      w.icacheMaintenance = some op ∧
      Architecture.dischargesPoUClean op frame.base SeLe4n.pageBytes = true := by
  obtain ⟨op, hOp, hDis⟩ := Architecture.zeroPage_discharges_obligation frame.base
  exact ⟨.zeroPage frame.base, op, carveZeroFrame_pendingPhysicalWrites st frame hRam,
    hOp, hDis⟩

end SeLe4n.Kernel
