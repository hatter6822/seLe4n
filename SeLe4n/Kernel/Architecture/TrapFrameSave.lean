-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.State
import SeLe4n.Kernel.Architecture.InFlightContext

/-!
# WS-BP BP7.3 — the whole outgoing frame, saved at every kernel entry

A thread's context is its general-purpose registers `x0`–`x30`, its stack
pointer (`SP_EL0`), its program counter (`ELR_EL1`) and its processor state
(`SPSR_EL1`).  The trap assembly saves every one of them into the in-flight
`TrapFrame` (`rust/sele4n-hal/src/trap.S`), and until this cut the Lean kernel
read back only the syscall window — `x0`–`x5` and `x7`
(`Platform.FFI.writeFfiRegistersToTcb`) — so the executing core's register bank
(`MachineState.regsOnCore`) and the thread's saved `registerContext` were stale
for `x6`, `x8`–`x30`, `SP`, `PC` and the flags.  A context switch saves the
outgoing thread from that bank (`saveOutgoingContextOnCore`), so a thread
switched out and back in would have resumed with another state.

`saveTrapFrameOnCore` is the fix: at every kernel entry that can switch threads,
the whole frame — handed over by the HAL in one call as the core's persistent
`InFlightContext`, whose fields are the `TrapFrame` layout, and copied out of it
(`InFlightContext.snapshot`) — is written into **both** the executing core's bank and the
current thread's `registerContext`, so `contextMatchesCurrentOnCore` holds on
the state the transition runs on and a switch saves exactly the registers the
thread trapped with.

## Only a thread's frame is saved

A frame is a thread's only when the trap was taken **from EL0** (`SPSR_EL1.M[3:0]
= 0b0000`, `EL0t`, `trapFromEl0`).  A timer interrupt taken while the kernel
itself is running — an idle core waiting at EL1 — carries the kernel's own
registers, and writing those into a thread would hand the kernel's stack
pointer and return address to user mode.  Such a frame saves nothing.

## Word layout

Words `0`–`30` are `x0`–`x30`, `31` is `SP_EL0`, `32` is `ELR_EL1`, `33` is
`SPSR_EL1` and `34` is `TPIDR_EL0` — the order of `TrapFrame`'s fields, which
the HAL's `trap_frame_context` copies in the same order.

`TPIDR_EL0` is in the layout because EL0 writes it with no trap, so it is part
of a thread's context whether the model names it or not: a switch that leaves it
in the core hands one thread's value to the next.  It was absent until v0.36.30,
and every other register EL0 can write is either in this layout or in the lazily
switched FP/SIMD context (WS-BP BP7.9).
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

/-- **Was the trap taken from EL0?**  `SPSR_EL1.M[3:0] = 0b0000` (`EL0t`): the
frame is a thread's.  Any other mode is the kernel's own. -/
def trapFromEl0 (rf : SeLe4n.RegisterFile) : Bool :=
  rf.pstate % 16 == 0

/-- **WS-BP BP7.3: save the frame a thread trapped with.**  When the trap was
taken from EL0 and core `c` runs a thread with a TCB, both the core's register
bank and the thread's saved `registerContext` become `rf`; otherwise nothing is
written. -/
def saveTrapFrameOnCore (st : SystemState) (c : CoreId) (rf : SeLe4n.RegisterFile) :
    SystemState :=
  if trapFromEl0 rf then
    match st.scheduler.currentOnCore c with
    | some tid =>
      match st.getTcb? tid with
      | some _ =>
        let st1 := st.updateTcb tid fun t => { t with registerContext := rf }
        { st1 with machine := st1.machine.setRegsOnCore c rf }
      | none => st
    | none => st
  else st

/-- **PR #904 review (`v0.36.41`): save a vacated core's frame into the thread
that was running there.**  A remote deschedule clears core `c`'s `current` slot
while `c`'s hardware still runs the thread at EL0, so the next exception `c`
takes from EL0 carries that thread's live registers and the slot names nobody.
`saveTrapFrameOnCore` saves nothing then (it is keyed on the slot), and the
frame used to be dropped — the thread later resumed from its stale saved
context, rewinding or corrupting it.  This step writes the frame into the core's
**resident** thread (`MachineState.residentOnCore`), the thread the core's last
restore resumed; the bank is left alone, since no thread is current on `c`.

`saved` is the context to record, which is the trapped frame except for a
syscall — the syscall entry passes the frame rewound to the `SVC`
(`restartAtSvc`), so the thread re-issues the syscall its remote deschedule
interrupted rather than resuming past it with its arguments as a result. -/
def saveVacatedFrameOnCore (st : SystemState) (c : CoreId) (rf saved : SeLe4n.RegisterFile) :
    SystemState :=
  if trapFromEl0 rf then
    match st.scheduler.currentOnCore c, st.machine.residentOnCore c with
    | none, some tid =>
      match st.getTcb? tid with
      | some _ => st.updateTcb tid fun t => { t with registerContext := saved }
      | none => st
    | _, _ => st
  else st

/-- **The frame of a syscall, rewound to its `SVC`** — the program counter four
bytes back, so a resume re-issues the syscall (`Platform.FFI.svcFaultIP`'s
arithmetic, on the saved context). -/
def restartAtSvc (rf : SeLe4n.RegisterFile) : SeLe4n.RegisterFile :=
  { rf with pc := rf.pc - 4 }

/-- The rewind is exact for a frame taken by an `SVC`: its return address is the
instruction after the `SVC`, so it is at least `4` and the subtraction does not
wrap. -/
theorem restartAtSvc_pc_toNat (rf : SeLe4n.RegisterFile) (h : 4 ≤ rf.pc.toNat) :
    (restartAtSvc rf).pc.toNat = rf.pc.toNat - 4 := by
  simp only [restartAtSvc]
  rw [UInt64.toNat_sub_of_le _ _ (by simpa [UInt64.le_iff_toNat_le] using h)]
  rfl

/-- **The save an entry performs**: the frame the HAL handed over, if it
published one (`Platform.FFI.ffiTrapContext`); a handler with no frame saves
nothing.  The words are copied out of the in-flight object (`snapshot`), which
the core's next trap rewrites.  The current thread's frame is
`saveTrapFrameOnCore`'s; a vacated core's is the resident thread's
(`saveVacatedFrameOnCore`). -/
noncomputable def saveCapturedTrapFrame (st : SystemState) (c : CoreId) :
    Option InFlightContext → SystemState
  | none => st
  | some ic =>
    let rf := ic.snapshot
    saveVacatedFrameOnCore (saveTrapFrameOnCore st c rf) c rf rf

/-- **The syscall entry's save**: `saveCapturedTrapFrame`, with a vacated core's
frame rewound to the `SVC` (`restartAtSvc`). -/
noncomputable def saveCapturedSyscallFrame (st : SystemState) (c : CoreId) :
    Option InFlightContext → SystemState
  | none => st
  | some ic =>
    let rf := ic.snapshot
    saveVacatedFrameOnCore (saveTrapFrameOnCore st c rf) c rf (restartAtSvc rf)

/-- A core with a current thread saves nothing through the vacated path. -/
theorem saveVacatedFrameOnCore_of_current (st : SystemState) (c : CoreId)
    (rf saved : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId)
    (hCur : st.scheduler.currentOnCore c = some tid) :
    saveVacatedFrameOnCore st c rf saved = st := by
  unfold saveVacatedFrameOnCore; split <;> simp [hCur]

/-- **The payoff**: on a vacated core, a frame from EL0 is saved into the
resident thread's context — nothing is dropped. -/
theorem saveVacatedFrameOnCore_saves (st : SystemState) (c : CoreId)
    (rf saved : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hEl0 : trapFromEl0 rf = true) (hCur : st.scheduler.currentOnCore c = none)
    (hRes : st.machine.residentOnCore c = some tid) (hTcb : st.getTcb? tid = some tcb)
    (hInv : st.objects.invExt) :
    (saveVacatedFrameOnCore st c rf saved).getTcb? tid =
      some { tcb with registerContext := saved } := by
  simp only [saveVacatedFrameOnCore, hEl0, hCur, hRes, hTcb, if_true]
  rw [SystemState.updateTcb_getTcb?_self st tid _ hInv, hTcb]; rfl

/-- The vacated save writes no scheduler state. -/
theorem saveVacatedFrameOnCore_scheduler (st : SystemState) (c : CoreId)
    (rf saved : SeLe4n.RegisterFile) :
    (saveVacatedFrameOnCore st c rf saved).scheduler = st.scheduler := by
  unfold saveVacatedFrameOnCore
  split
  · split
    · split
      · simp [SystemState.updateTcb_scheduler]
      · rfl
    · rfl
  · rfl

/-- A frame taken at EL1 saves nothing. -/
theorem saveTrapFrameOnCore_of_not_el0 (st : SystemState) (c : CoreId)
    (rf : SeLe4n.RegisterFile) (h : trapFromEl0 rf = false) :
    saveTrapFrameOnCore st c rf = st := by
  simp [saveTrapFrameOnCore, h]

/-- A core running no thread saves nothing. -/
theorem saveTrapFrameOnCore_of_idle (st : SystemState) (c : CoreId)
    (rf : SeLe4n.RegisterFile) (h : st.scheduler.currentOnCore c = none) :
    saveTrapFrameOnCore st c rf = st := by
  unfold saveTrapFrameOnCore; split <;> simp [h]

/-- **The save, when it writes**: the current thread's TCB with its
`registerContext` replaced, and the core's bank. -/
theorem saveTrapFrameOnCore_eq_of_current (st : SystemState) (c : CoreId)
    (rf : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hEl0 : trapFromEl0 rf = true) (hCur : st.scheduler.currentOnCore c = some tid)
    (hTcb : st.getTcb? tid = some tcb) :
    saveTrapFrameOnCore st c rf =
      let st1 := st.updateTcb tid fun t => { t with registerContext := rf }
      { st1 with machine := st1.machine.setRegsOnCore c rf } := by
  simp [saveTrapFrameOnCore, hEl0, hCur, hTcb]

/-- The save writes no scheduler state. -/
theorem saveTrapFrameOnCore_scheduler (st : SystemState) (c : CoreId)
    (rf : SeLe4n.RegisterFile) :
    (saveTrapFrameOnCore st c rf).scheduler = st.scheduler := by
  unfold saveTrapFrameOnCore
  split
  · split
    · split
      · simp [SystemState.updateTcb_scheduler]
      · rfl
    · rfl
  · rfl

/-- The save is either the identity or a TCB rewrite followed by a bank write:
every field but `objects` and `machine` is the input's. -/
theorem saveTrapFrameOnCore_frame (st : SystemState) (c : CoreId)
    (rf : SeLe4n.RegisterFile) :
    saveTrapFrameOnCore st c rf = st ∨
    ∃ tid tcb, trapFromEl0 rf = true ∧ st.scheduler.currentOnCore c = some tid ∧
      st.getTcb? tid = some tcb ∧
      saveTrapFrameOnCore st c rf =
        { st.updateTcb tid (fun t => { t with registerContext := rf }) with
            machine := st.machine.setRegsOnCore c rf } := by
  by_cases hEl0 : trapFromEl0 rf = true
  · cases hCur : st.scheduler.currentOnCore c with
    | none => exact Or.inl (saveTrapFrameOnCore_of_idle st c rf hCur)
    | some tid =>
      cases hTcb : st.getTcb? tid with
      | none => left; simp [saveTrapFrameOnCore, hEl0, hCur, hTcb]
      | some tcb =>
        right
        refine ⟨tid, tcb, hEl0, rfl, hTcb, ?_⟩
        rw [saveTrapFrameOnCore_eq_of_current st c rf tid tcb hEl0 hCur hTcb]
        simp [SystemState.updateTcb_machine]
  · exact Or.inl (saveTrapFrameOnCore_of_not_el0 st c rf (by simpa using hEl0))

/-- The object store stays well-formed. -/
theorem saveTrapFrameOnCore_preserves_objects_invExt (st : SystemState) (c : CoreId)
    (rf : SeLe4n.RegisterFile) (hInv : st.objects.invExt) :
    (saveTrapFrameOnCore st c rf).objects.invExt := by
  rcases saveTrapFrameOnCore_frame st c rf with h | ⟨tid, tcb, _, _, _, h⟩
  · rw [h]; exact hInv
  · rw [h]; exact SystemState.updateTcb_preserves_objects_invExt st tid _ hInv

/-- **The payoff**: after a save the core's bank is the frame, and the current
thread's saved context is the same frame. -/
theorem saveTrapFrameOnCore_saves (st : SystemState) (c : CoreId)
    (rf : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hEl0 : trapFromEl0 rf = true) (hCur : st.scheduler.currentOnCore c = some tid)
    (hTcb : st.getTcb? tid = some tcb) (hInv : st.objects.invExt) :
    (saveTrapFrameOnCore st c rf).machine.regsOnCore c = rf ∧
    (saveTrapFrameOnCore st c rf).getTcb? tid = some { tcb with registerContext := rf } := by
  rw [saveTrapFrameOnCore_eq_of_current st c rf tid tcb hEl0 hCur hTcb]
  refine ⟨by simp, ?_⟩
  show (st.updateTcb tid fun t => { t with registerContext := rf }).getTcb? tid = _
  rw [SystemState.updateTcb_getTcb?_self st tid _ hInv, hTcb]; rfl

/-- `trapFromEl0` of the snapshot, read from the in-flight object's field. -/
@[inline] def InFlightContext.fromEl0 (ic : @& InFlightContext) : Bool :=
  ic.pstate % 16 == 0

theorem trapFromEl0_snapshot (ic : InFlightContext) :
    trapFromEl0 ic.snapshot = ic.fromEl0 := rfl

/-- WS-CV CV3.1: a TCB whose saved context is rewritten with the in-flight
words (`snapshotInto`), rewound to the `SVC` when `rewind` is set. -/
@[inline] def saveInFlightIntoTcb (ic : @& InFlightContext) (rewind : Bool) (t : TCB) : TCB :=
  let rf := ic.snapshotInto t.registerContext
  { t with registerContext := if rewind then restartAtSvc rf else rf }

/-- WS-CV CV3.1: **the compiled save.**  The words are written into the
register files the state already owns — the thread's context in its object
slot (`modifyObject`) and the core's bank in its slot (`modifyRegsOnCore`) —
rather than into a new file, so on an exclusively owned state each holder's
file is written in place and the save allocates nothing.  The two holders keep
one file each: a file both held would be shared, and `snapshotInto` would copy
it.  `rewind` selects the syscall entry's rewound vacated-core save. -/
def saveCapturedFrameImpl (rewind : Bool) (st : SystemState) (c : CoreId) :
    Option InFlightContext → SystemState
  | none => st
  | some ic =>
    if ic.fromEl0 then
      match st.scheduler.currentOnCore c with
      | some tid =>
        match st.getTcb? tid with
        | some _ =>
          let st1 := st.modifyObject tid.toObjId (SystemState.mapTcbObject (saveInFlightIntoTcb ic false))
          { st1 with machine := st1.machine.modifyRegsOnCore c ic.snapshotInto }
        | none => st
      | none =>
        match st.machine.residentOnCore c with
        | some tid => st.updateTcb tid (saveInFlightIntoTcb ic rewind)
        | none => st
    else st

/-- `saveCapturedTrapFrame` as compiled. -/
def saveCapturedTrapFrameImpl (st : SystemState) (c : CoreId) :
    Option InFlightContext → SystemState :=
  saveCapturedFrameImpl false st c

/-- `saveCapturedSyscallFrame` as compiled. -/
def saveCapturedSyscallFrameImpl (st : SystemState) (c : CoreId) :
    Option InFlightContext → SystemState :=
  saveCapturedFrameImpl true st c

theorem saveInFlightIntoTcb_eq (ic : InFlightContext) (rewind : Bool) :
    saveInFlightIntoTcb ic rewind = fun t =>
      { t with registerContext := if rewind then restartAtSvc ic.snapshot else ic.snapshot } := by
  funext t; simp only [saveInFlightIntoTcb, InFlightContext.snapshotInto_eq]

/-- The compiled save is the specified one, for either rewind. -/
theorem saveCapturedFrameImpl_eq (rewind : Bool) (st : SystemState) (c : CoreId)
    (ic : InFlightContext) :
    saveCapturedFrameImpl rewind st c (some ic) =
      let rf := ic.snapshot
      saveVacatedFrameOnCore (saveTrapFrameOnCore st c rf) c rf
        (if rewind then restartAtSvc rf else rf) := by
  by_cases hEl0 : ic.fromEl0 = true
  · cases hCur : st.scheduler.currentOnCore c with
    | some tid =>
      show _ = saveVacatedFrameOnCore _ _ _ _
      rw [saveVacatedFrameOnCore_of_current _ c _ _ tid
        (by rw [saveTrapFrameOnCore_scheduler, hCur])]
      unfold saveCapturedFrameImpl saveTrapFrameOnCore
      dsimp only
      rw [if_pos hEl0, trapFromEl0_snapshot, if_pos hEl0, hCur]
      dsimp only
      cases hT : st.getTcb? tid with
      | some t =>
        have hx := (SystemState.getTcb?_eq_some_iff st tid t).mp hT
        have hMod : st.modifyObject tid.toObjId
            (SystemState.mapTcbObject (saveInFlightIntoTcb ic false)) =
            st.updateTcb tid (saveInFlightIntoTcb ic false) := by
          rw [SystemState.updateTcb_eq_impl]; unfold SystemState.updateTcbImpl; rw [hx]
        dsimp only
        rw [hMod, saveInFlightIntoTcb_eq, MachineState.modifyRegsOnCore_eq,
          InFlightContext.snapshotInto_eq]
        rfl
      | none => rfl
    | none =>
      show _ = saveVacatedFrameOnCore _ _ _ _
      rw [saveTrapFrameOnCore_of_idle st c _ hCur]
      unfold saveCapturedFrameImpl saveVacatedFrameOnCore
      dsimp only
      rw [if_pos hEl0, trapFromEl0_snapshot, if_pos hEl0, hCur]
      dsimp only
      cases hRes : st.machine.residentOnCore c with
      | some tid =>
        dsimp only
        rw [saveInFlightIntoTcb_eq]
        cases hT : st.getTcb? tid with
        | some t => rfl
        | none => exact SystemState.updateTcb_eq_self_of_none hT _
      | none => rfl
  · have hF : ic.fromEl0 = false := by simpa using hEl0
    show _ = saveVacatedFrameOnCore _ _ _ _
    rw [saveTrapFrameOnCore_of_not_el0 st c _ (by rw [trapFromEl0_snapshot, hF])]
    unfold saveCapturedFrameImpl saveVacatedFrameOnCore
    dsimp only
    rw [trapFromEl0_snapshot, hF]
    rfl

@[csimp] theorem saveCapturedTrapFrame_eq_impl :
    @saveCapturedTrapFrame = @saveCapturedTrapFrameImpl := by
  funext st c f
  cases f with
  | none => rfl
  | some ic => exact (saveCapturedFrameImpl_eq false st c ic).symm

@[csimp] theorem saveCapturedSyscallFrame_eq_impl :
    @saveCapturedSyscallFrame = @saveCapturedSyscallFrameImpl := by
  funext st c f
  cases f with
  | none => rfl
  | some ic => exact (saveCapturedFrameImpl_eq true st c ic).symm

end SeLe4n.Kernel.Architecture
