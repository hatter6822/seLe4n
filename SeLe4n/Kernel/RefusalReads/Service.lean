-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.RefusalReads.VSpace

/-!
# The service revoke's refusal, read in place

A refused service revoke is answered with the refusal its specification
(`revokeServiceChecked`) would answer, read before anything is written or
built: the caller's label not flowing to the endpoint's (`flowDenied`), or an
endpoint that records no registration (`objectNotFound`).  The revoke's
admitted predicate is exact, so the reader is total
(`RefusalCarrying.ofCheckedExact`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The refusal a service revoke answers**, in `revokeServiceChecked`'s
order. -/
@[inline] def revokeServiceRefusal (ctx : LabelingContext) (caller : SeLe4n.ThreadId)
    (epId : SeLe4n.ObjId) : KernelError :=
  if serviceEndpointWriteAdmitted ctx caller epId then .objectNotFound else .flowDenied

theorem revokeServiceChecked_of_refused {ctx : LabelingContext} {caller : SeLe4n.ThreadId}
    {epId : SeLe4n.ObjId} {st : SystemState}
    (h : (serviceEndpointWriteAdmitted ctx caller epId && recordedRegistrationPresent st epId) =
      false) :
    revokeServiceChecked ctx caller epId st = .error (revokeServiceRefusal ctx caller epId) := by
  unfold revokeServiceChecked revokeServiceRefusal
  cases hW : serviceEndpointWriteAdmitted ctx caller epId with
  | false => rfl
  | true =>
    simp only [hW, Bool.true_and, ↓reduceIte] at h ⊢
    unfold recordedRegistrationPresent at h
    unfold revokeServiceByRecordedRegistration
    cases hO : st.getObject? epId with
    | none => rfl
    | some o =>
      simp only [hO] at h ⊢
      cases o <;> try rfl
      rename_i ep
      simp only at h ⊢
      rw [h]

end SeLe4n.Kernel
