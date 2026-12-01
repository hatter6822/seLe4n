-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.ContextLenders.Stage
import SeLe4n.Kernel.FaultEntry
import SeLe4n.Kernel.PerCoreRescheduleEntry

/-! # The entries that lend nothing keep the lenders' flow

WS-SX SX8.  The reschedule interrupt and the FP/SIMD access write thread
records, the scheduler and the machine, and no reply object or context, so
each is a lenders' stage outright; the only premise is the store's invariant at
the state the entry runs from, which the intermediate frames read
(`LendersPremises.invExt`).  The entries that can lend or link a caller (the
syscall, the interrupt's bound signal, the fault delivery) take the full
`LendersPremises` there. -/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

namespace chainObjectsKept

theorem perCoreRescheduleStep (st : SystemState) (coreId : UInt64) (hInv : st.objects.invExt) :
    chainObjectsKept st (_root_.SeLe4n.Kernel.perCoreRescheduleStep st coreId) := by
  unfold _root_.SeLe4n.Kernel.perCoreRescheduleStep
  split
  · split
    · rename_i hR; exact handleRescheduleSgiOnCore hInv hR
    · exact refl _
  · exact refl _

theorem fpAccessOnCore (st : SystemState) (c : CoreId) (live : Option FpContext)
    (hInv : st.objects.invExt) : chainObjectsKept st (Architecture.fpAccessOnCore st c live).2 := by
  have hSet : ∀ (s : SystemState) (t? : Option SeLe4n.ThreadId), chainObjectsKept st s →
      chainObjectsKept st (Architecture.setFpOwner s c t?) := fun s _ F =>
    F.trans (of_objects_eq rfl)
  unfold Architecture.fpAccessOnCore
  split
  · exact refl _
  · split
    · exact refl _
    · split
      · exact refl _
      · split
        · exact refl _
        · dsimp only
          apply hSet
          split
          · unfold Architecture.writeFpContextToTcb
            exact updateTcb _ _ _ hInv
          · exact refl _

end chainObjectsKept

/-- The FP/SIMD switch keeps the store's invariant: a thread record's write. -/
theorem fpAccessOnCore_invExt (st : SystemState) (c : CoreId) (live : Option FpContext)
    (hInv : st.objects.invExt) : (Architecture.fpAccessOnCore st c live).2.objects.invExt := by
  have hSet : ∀ (s : SystemState) (t? : Option SeLe4n.ThreadId), s.objects.invExt →
      (Architecture.setFpOwner s c t?).objects.invExt := fun _ _ h => h
  unfold Architecture.fpAccessOnCore
  split
  · exact hInv
  · split
    · exact hInv
    · split
      · exact hInv
      · split
        · exact hInv
        · dsimp only
          apply hSet
          split
          · unfold Architecture.writeFpContextToTcb
            exact SystemState.updateTcb_preserves_objects_invExt _ _ _ hInv
          · exact hInv

end SeLe4n.Kernel
