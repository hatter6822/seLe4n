-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Model.State

/-!
# The entry's report word: its push and its pop

The routed syscall entry (`syscallEntryCheckedK`) runs each syscall's arm out
of line, one function per route (`RoutedArms`), so the kernel is compiled once
per arm and never once per entry.  An arm's boundary carries machine words and
the state passed owned, and its result is the state alone: a returned record,
`Except` or pair would be a heap cell on every syscall.  What the arm decided
-- which continuation of the continued entry its result is for, and whether it
committed or refused, with which error -- is a small code the arm pushes onto
the state's report word (`MachineState.entryReport`) and the entry pops.  A
refusal's payload rides beside the code as its five payload words, one stack
per word (`MachineState.entryReportWord0`–`4`), so the entry hands a refusal
on as its discriminant and words (`entryReportOutcomeW`) and builds no error
(D2b).  A stack is its top word, an unboxed `UInt64` field, and the words
beneath it (`MachineState.entryReportBelow0`–`4`, radix `2^64`): a payload
word is a full machine word, and a `Nat` at or above `2^63` is a heap cell, so
no payload word on the refusal path is ever a `Nat`.

The push is a multiplication and an addition, the pop a division, so a push
followed by its pop is the identity on every state, whatever the word held
before (`popEntryReport_pushEntryReport`): the state the entry continues with
is the arm's own, and no frame property of any arm is needed for it.  Every
committed state holds what its entry was handed (`0` from boot), so the word
stays a small number and its arithmetic boxes nothing; the words beneath each
payload top stay `0`, which the push and the pop keep with no conversion
(`reportBelowPushFast`, `reportStackPopFast`).

The delete loop hands its exit on the same way (`deleteRunOfReport`): the loop
is a recursion, so whatever it returns is built before its caller can take it
apart, and an exit that returned an `Except` would be two heap cells on every
delete.  Its exits push a code instead, and the arm pops it.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- The report word's radix: one code below it per push.  A code is the
continuation's kind (`0` the entry's own refusals and the routes with no
operand, `1` an operand arm's result, `2` an operand slot holding no capability
user space may hold, `3` a failed lookup at an address) plus
four times the error's discriminant plus one, or the kind alone for a
committed result (`entryReportError_lt`). -/
def entryReportBase : Nat := 256

/-- The payload stacks' radix: one machine word per push. -/
def entryReportWordBase : Nat := 2 ^ 64

/-- The words beneath a payload stack's top once `top` is pushed under a new
word: `top` joins the words `below` it, radix `2^64`.  The top itself stays a
`UInt64` field (`MachineState.entryReportWord0`), so a push never makes a
payload word a `Nat`; only a second report pushed over a first moves the first
one's word here. -/
noncomputable def reportBelowPush (below : Nat) (top : UInt64) : Nat :=
  below * entryReportWordBase + top.toNat

/-- `reportBelowPush` as it runs.  Over an empty stack (`below = 0`, `top =
0`, every state the entry holds) it is `0` with no conversion at all; over a
pending report it takes `top` in its two 32-bit halves, each a scalar `Nat`,
so not even this path turns a full-width word into a `Nat` cell. -/
def reportBelowPushFast (below : Nat) (top : UInt64) : Nat :=
  if top = 0 ∧ below = 0 then 0
  else below * entryReportWordBase +
    ((top >>> 32).toNat * 2 ^ 32 + (top &&& 0xFFFFFFFF).toNat)

theorem uint64_toNat_halves (w : UInt64) :
    (w >>> 32).toNat * 2 ^ 32 + (w &&& 0xFFFFFFFF).toNat = w.toNat := by
  have h1 : (w >>> 32).toNat = w.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight]
    simp [Nat.shiftRight_eq_div_pow]
  have h2 : (w &&& 0xFFFFFFFF).toNat = w.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and]
    have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  rw [h1, h2, Nat.mul_comm]
  exact Nat.div_add_mod _ _

@[csimp] theorem reportBelowPush_eq_fast : @reportBelowPush = @reportBelowPushFast := by
  funext below top
  unfold reportBelowPush reportBelowPushFast
  rw [uint64_toNat_halves]
  split
  · next h => obtain ⟨h1, h2⟩ := h; subst h1; subst h2; rfl
  · rfl

/-- Pop the words beneath a payload stack's top. -/
noncomputable def reportStackPop (a : Nat) : Nat := a / entryReportWordBase

/-- `reportStackPop` as it runs: a stack holding one word pops to empty with no
division by the radix. -/
def reportStackPopFast (a : Nat) : Nat :=
  if a < entryReportWordBase then 0 else a / entryReportWordBase

@[csimp] theorem reportStackPop_eq_fast : @reportStackPop = @reportStackPopFast := by
  funext a
  unfold reportStackPop reportStackPopFast
  split
  · next h => exact Nat.div_eq_of_lt h
  · rfl

/-- The top word a pop restores from the words beneath it. -/
@[inline] def reportBelowTop (below : Nat) : UInt64 := UInt64.ofNat below

theorem reportStackPop_push (a : Nat) (w : UInt64) :
    reportStackPop (reportBelowPush a w) = a := by
  have hw : w.toNat < entryReportWordBase := w.toNat_lt
  have hb : 0 < entryReportWordBase := by decide
  unfold reportStackPop reportBelowPush
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hw, Nat.zero_add]

theorem reportBelowTop_push (a : Nat) (w : UInt64) : reportBelowTop (reportBelowPush a w) = w := by
  unfold reportBelowTop reportBelowPush entryReportWordBase
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w.toNat_lt]

/-- **Push** `code` and the payload words `w0`–`w4` onto the state's report.
Out of line, so each arm's many result sites call it with the state they hold,
which it updates in place. -/
@[noinline] def _root_.SeLe4n.Model.SystemState.pushEntryReport (code : Nat)
    (w0 w1 w2 w3 w4 : UInt64) (st : SystemState) : SystemState :=
  { st with machine := { st.machine with
      entryReport := st.machine.entryReport * entryReportBase + code
      entryReportWord0 := w0
      entryReportBelow0 := reportBelowPush st.machine.entryReportBelow0 st.machine.entryReportWord0
      entryReportWord1 := w1
      entryReportBelow1 := reportBelowPush st.machine.entryReportBelow1 st.machine.entryReportWord1
      entryReportWord2 := w2
      entryReportBelow2 := reportBelowPush st.machine.entryReportBelow2 st.machine.entryReportWord2
      entryReportWord3 := w3
      entryReportBelow3 := reportBelowPush st.machine.entryReportBelow3 st.machine.entryReportWord3
      entryReportWord4 := w4
      entryReportBelow4 := reportBelowPush st.machine.entryReportBelow4 st.machine.entryReportWord4 } }

/-- The code on top of the state's report word. -/
@[inline] def _root_.SeLe4n.Model.SystemState.entryReportCode (st : SystemState) : Nat :=
  st.machine.entryReport % entryReportBase

/-- **Pop** the state's report: the word and the stacks the push found. -/
@[noinline] def _root_.SeLe4n.Model.SystemState.popEntryReport (st : SystemState) : SystemState :=
  { st with machine := { st.machine with
      entryReport := st.machine.entryReport / entryReportBase
      entryReportWord0 := reportBelowTop st.machine.entryReportBelow0
      entryReportBelow0 := reportStackPop st.machine.entryReportBelow0
      entryReportWord1 := reportBelowTop st.machine.entryReportBelow1
      entryReportBelow1 := reportStackPop st.machine.entryReportBelow1
      entryReportWord2 := reportBelowTop st.machine.entryReportBelow2
      entryReportBelow2 := reportStackPop st.machine.entryReportBelow2
      entryReportWord3 := reportBelowTop st.machine.entryReportBelow3
      entryReportBelow3 := reportStackPop st.machine.entryReportBelow3
      entryReportWord4 := reportBelowTop st.machine.entryReportBelow4
      entryReportBelow4 := reportStackPop st.machine.entryReportBelow4 } }

theorem _root_.SeLe4n.Model.SystemState.entryReportCode_pushEntryReport {code : Nat}
    {w0 w1 w2 w3 w4 : UInt64} (st : SystemState) (h : code < entryReportBase) :
    (st.pushEntryReport code w0 w1 w2 w3 w4).entryReportCode = code := by
  simp only [SystemState.entryReportCode, SystemState.pushEntryReport]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt h

/-- The payload words on top of the report, as the push put them. -/
theorem _root_.SeLe4n.Model.SystemState.entryReportWords_pushEntryReport {code : Nat}
    {w0 w1 w2 w3 w4 : UInt64} (st : SystemState) :
    let s := st.pushEntryReport code w0 w1 w2 w3 w4
    s.machine.entryReportWord0 = w0 ∧ s.machine.entryReportWord1 = w1 ∧
      s.machine.entryReportWord2 = w2 ∧ s.machine.entryReportWord3 = w3 ∧
      s.machine.entryReportWord4 = w4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **A push followed by its pop is the identity**, on every state. -/
theorem _root_.SeLe4n.Model.SystemState.popEntryReport_pushEntryReport {code : Nat}
    {w0 w1 w2 w3 w4 : UInt64} (st : SystemState) (h : code < entryReportBase) :
    (st.pushEntryReport code w0 w1 w2 w3 w4).popEntryReport = st := by
  have hb : 0 < entryReportBase := by decide
  have hq : (st.machine.entryReport * entryReportBase + code) / entryReportBase =
      st.machine.entryReport := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt h, Nat.zero_add]
  simp only [SystemState.popEntryReport, SystemState.pushEntryReport, hq, reportStackPop_push,
    reportBelowTop_push]

end SeLe4n.Kernel
