-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.RoutedArms.Report

/-!
# The signal route's arm, out of line

The routed entry's `.signal` arm (`syscallEntryCheckedK`) as its own function:
the operand's address crosses as a word, the state owned, and the result is the
state with its report pushed (`RoutedArms.Report`).  No badge crosses: the one
the signal ORs in is read from the operand's capability in its slot
(`Capability.signalBadge`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The signal arm**: `dispatchOperandCheckedK` on the operand, the signal's
gate, arm and taint step (`signalOperandArmThenTaintR`), its results reported. -/
@[noinline] def signalRoutedArm (ctx : LabelingContext) (executingCore : Concurrency.CoreId)
    (tid : SeLe4n.ThreadId) (capWord : UInt64) (xc : Nat) (st : SystemState) : SystemState :=
  dispatchOperandCheckedKW .notificationSignal (SeLe4n.CPtr.ofWord capWord) tid executingCore xc
    (signalOperandArmThenTaintR ctx tid executingCore (syscallRequiredRight .notificationSignal))
    st entryReportGeneral (entryReportPushOk 1) (entryReportPushErrorW 1)
    entryReportLookup entryReportLookupAtW

end SeLe4n.Kernel
