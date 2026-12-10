-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.NotificationPreservation.Signal
import SeLe4n.Kernel.IPC.Invariant.NotificationPreservation.Wait

/-! # Notification Preservation — Re-Export Hub (AN3-D)

Split per AN3-D (IPC-M03 / Theme 4.7):
* `Signal` — `ipcInvariant`, `schedulerInvariantBundle`,
  `ipcSchedulerContractPredicates` preservation for
  `notificationSignal`/`notificationWait`
* `Wait` — `badgeWellFormed`, `notificationWaiterConsistent`,
  `blockedThreadsPendingMessageConsistent` preservation + frame lemmas

All theorems preserved unchanged; no renames, no reorderings.
-/
