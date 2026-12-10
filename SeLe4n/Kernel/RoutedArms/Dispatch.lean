-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.RoutedArms.Signal
import SeLe4n.Kernel.RoutedArms.Wait
import SeLe4n.Kernel.RoutedArms.Yield
import SeLe4n.Kernel.RoutedArms.Send
import SeLe4n.Kernel.RoutedArms.Call
import SeLe4n.Kernel.RoutedArms.Reply
import SeLe4n.Kernel.RoutedArms.Receive
import SeLe4n.Kernel.RoutedArms.ReplyRecv
import SeLe4n.Kernel.RoutedArms.Invocation
import SeLe4n.Kernel.RoutedArms.OverflowOne
import SeLe4n.Kernel.RoutedArms.SendLong
import SeLe4n.Kernel.RoutedArms.CallLong
import SeLe4n.Kernel.RoutedArms.ReplyLong
import SeLe4n.Kernel.RoutedArms.ReplyRecvLong
import SeLe4n.Kernel.RoutedArms.Transferring
import SeLe4n.Kernel.RoutedArms.Audited
import SeLe4n.Kernel.RoutedArms.Overflowed

/-!
# The routed entry, a dispatch over out-of-line arms

`syscallEntryRoutedK` is the continued entry `syscallEntryCheckedK` compiled
as a small dispatch: the same checks before the route, the same route, and
each route's arm a call (`RoutedArms.*`) that takes machine words and the state
owned and returns the state with its report pushed, which one join point pops
and hands to the continuation the report names (`entryReportOutcome`).  The
continued entry is the specification, and this its compiled form
(`syscallEntryCheckedK_eq_routed`), so an entry that inlines the continued
entry holds one dispatch and one copy of its continuations rather than the
whole kernel.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The routed entry, dispatched**: `syscallEntryCheckedK`'s checks and
route, each arm called out of line and its report handed on at one join
point (`finish`).  The entry's own refusals are reported the same way, so the
continuations are compiled once. -/
@[inline] def syscallEntryRoutedWith {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (finish : SyscallId → UInt64 → SystemState → β) : β :=
  if isInsecureDefaultContext ctx then
    finish .yield 0 (entryReportGeneral (.error (.policyDenied, st)))
  else
  match st.scheduler.currentOnCore executingCore with
  | none => finish .yield 0 (entryReportGeneral (.error (.illegalState, st)))
  | some tid =>
    match st.getObject? tid.toObjId with
    | some (.tcb tcb) =>
      match hRt : SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall
              (threadOperationCode st tid SeLe4n.arm64DefaultLayout tcb.registerContext)
              SeLe4n.arm64DefaultLayout tcb.registerContext 32 with
      | .signal capAddr =>
        finish .notificationSignal capAddr.word
          (signalRoutedArm ctx executingCore tid capAddr.word (routedExtraCapCount .notificationSignal tcb.registerContext) st)
      | .wait capAddr =>
        finish .notificationWait capAddr.word (waitRoutedArm ctx executingCore tid capAddr.word (routedExtraCapCount .notificationWait tcb.registerContext) st)
      | .yield => finish .yield 0 (yieldRoutedArm executingCore st)
      | .send capAddr msgInfo =>
        finish .send capAddr.word
          (sendRoutedArm ctx executingCore tid capAddr.word (syscallExtraCapCount .send msgInfo.extraCaps) msgInfo.length st)
      | .call capAddr msgInfo =>
        finish .call capAddr.word
          (callRoutedArm ctx executingCore tid capAddr.word (syscallExtraCapCount .call msgInfo.extraCaps) msgInfo.length st)
      | .reply capAddr msgInfo =>
        finish .reply capAddr.word
          (replyRoutedArm ctx executingCore tid capAddr.word (syscallExtraCapCount .reply msgInfo.extraCaps) msgInfo.length msgInfo.extraCaps
            msgInfo.label st)
      | .receive capAddr canReply replyAddr =>
        finish .receive capAddr.word
          (receiveRoutedArm ctx executingCore tid capAddr.word (routedExtraCapCount .receive tcb.registerContext) canReply replyAddr.word st)
      | .replyRecv capAddr msgInfo =>
        finish .replyRecv capAddr.word
          (replyRecvRoutedArm ctx executingCore tid capAddr.word (syscallExtraCapCount .replyRecv msgInfo.extraCaps) msgInfo.length
            msgInfo.extraCaps msgInfo.label st)
      | .invoke sid capAddr =>
        finish sid capAddr.word (invocationRoutedArm ctx executingCore tid sid capAddr.word (routedExtraCapCount sid tcb.registerContext) st)
      | .overflowOne sid capAddr =>
        finish sid capAddr.word (overflowOneRoutedArm ctx executingCore tid sid capAddr.word (routedExtraCapCount sid tcb.registerContext) st)
      | .sendLong capAddr msgInfo =>
        finish .send capAddr.word
          (sendLongRoutedArm ctx executingCore tid capAddr.word (syscallExtraCapCount .send msgInfo.extraCaps) msgInfo.length st)
      | .callLong capAddr msgInfo =>
        finish .call capAddr.word
          (callLongRoutedArm ctx executingCore tid capAddr.word (syscallExtraCapCount .call msgInfo.extraCaps) msgInfo.length st)
      | .replyLong capAddr msgInfo =>
        finish .reply capAddr.word
          (replyLongRoutedArm ctx executingCore tid capAddr.word (syscallExtraCapCount .reply msgInfo.extraCaps) msgInfo.length msgInfo.extraCaps
            msgInfo.label st)
      | .replyRecvLong capAddr msgInfo =>
        finish .replyRecv capAddr.word
          (replyRecvLongRoutedArm ctx executingCore tid capAddr.word (syscallExtraCapCount .replyRecv msgInfo.extraCaps) msgInfo.length
            msgInfo.extraCaps msgInfo.label st)
      | .transferring sid capAddr msgInfo =>
        finish sid capAddr.word
          (transferringRoutedArm ctx executingCore tid sid capAddr.word (syscallExtraCapCount sid msgInfo.extraCaps) msgInfo.length st)
      | .audited sid capAddr =>
        finish sid capAddr.word (auditedRoutedArm ctx executingCore tid sid capAddr.word (routedExtraCapCount sid tcb.registerContext) st)
      | .overflowed sid capAddr len =>
        finish sid capAddr.word
          (overflowedRoutedArm ctx executingCore tid sid capAddr.word (routedExtraCapCount sid tcb.registerContext) len st)
      | .shortArgs sid capAddr =>
        finish sid capAddr.word (shortArgsRoutedArm executingCore tid sid capAddr.word (routedExtraCapCount sid tcb.registerContext) st)
      | .refused e => finish .yield 0 (entryReportGeneral (.error (e, st)))
      | .viaDecode =>
        absurd hRt (SeLe4n.Kernel.Architecture.RegisterDecode.registerRoutedSyscall_viaDecode _)
    | some _ => finish .yield 0 (entryReportGeneral (.error (.illegalState, st)))
    | none => finish .yield 0 (entryReportGeneral (.error (.objectNotFound, st)))

/-- **The routed entry**, its reports handed on by `entryReportOutcome` into
continuations on results. -/
@[inline] def syscallEntryRoutedK {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (kGen kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : SyscallId → SeLe4n.CPtr → KernelError → SystemState → β) : β :=
  syscallEntryRoutedWith ctx executingCore st fun sid capWord s =>
    entryReportOutcome kGen kRes (kLook sid (SeLe4n.CPtr.ofWord capWord))
      (fun w e s => kLook sid (SeLe4n.CPtr.ofWord w) e s) s

/-- The lookup report handed on by a `finish` that hands each report to its
continuation answers the operand dispatch's two lookup questions as the lookup
continuation at the address it names does (`dispatchOperandCheckedK_congr_lookup`). -/
private theorem finish_lookupFor {β : Type} (finish : SyscallId → UInt64 → SystemState → β)
    (kLook : SyscallId → SeLe4n.CPtr → KernelError → SystemState → β)
    (hL : ∀ sid w e s, finish sid w (entryReportLookup e s) = kLook sid (SeLe4n.CPtr.ofWord w) e s)
    (hRL : ∀ sid w rw lf s, finish sid w (entryReportLookupAt rw lf s) =
      kLook sid (SeLe4n.CPtr.ofWord rw) (.failedLookup false lf) s)
    (sid : SyscallId) (w : UInt64) :
    (∀ s, finish sid w (entryReportLookupFor (SeLe4n.CPtr.ofWord w) (.invalidCapability 0) s) =
      kLook sid (SeLe4n.CPtr.ofWord w) (.invalidCapability 0) s) ∧
    (∀ a lf s, finish sid w (entryReportLookupFor a (.failedLookup false lf) s) =
      kLook sid a (.failedLookup false lf) s) :=
  ⟨fun s => hL sid w _ s, fun a lf s => hRL sid w a.word lf s⟩

/-- An operand route's arm, reported and handed on by any `finish` that hands
each report to its continuation, is the continued entry's operand dispatch into
those continuations. -/
private theorem finish_operand {β : Type} (finish : SyscallId → UInt64 → SystemState → β)
    (kGen kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : SyscallId → SeLe4n.CPtr → KernelError → SystemState → β)
    (hG : ∀ sid w r, finish sid w (entryReportGeneral r) = kGen r)
    (hR : ∀ sid w r, finish sid w (entryReportResolved r) = kRes r)
    (hL : ∀ sid w e s, finish sid w (entryReportLookup e s) = kLook sid (SeLe4n.CPtr.ofWord w) e s)
    (hRL : ∀ sid w rw lf s, finish sid w (entryReportLookupAt rw lf s) =
      kLook sid (SeLe4n.CPtr.ofWord rw) (.failedLookup false lf) s)
    (sid sid' : SyscallId) (w : UInt64) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat)
    (arm : Option Capability → RefusalCarrying Unit) (st : SystemState) :
    finish sid w
        (dispatchOperandCheckedK sid' (SeLe4n.CPtr.ofWord w) tid executingCore xc arm st
          entryReportGeneral entryReportResolved entryReportLookupFor) =
      dispatchOperandCheckedK sid' (SeLe4n.CPtr.ofWord w) tid executingCore xc arm st kGen kRes
        (kLook sid) := by
  rw [dispatchOperandCheckedK_map (finish sid w)]
  simp only [hG, hR]
  exact dispatchOperandCheckedK_congr_lookup _ _ _ _ _ _ _ _ _ _ _
    (finish_lookupFor finish kLook hL hRL sid w).1 (finish_lookupFor finish kLook hL hRL sid w).2

/-- A receive route's arm, its reply capability's failed lookup reported under
kind `3`, reported and handed on, is the continued entry's operand dispatch with
that failure handed to the lookup continuation at the reply capability's
address. -/
private theorem finish_operandReply {β : Type} (finish : SyscallId → UInt64 → SystemState → β)
    (kGen kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : SyscallId → SeLe4n.CPtr → KernelError → SystemState → β)
    (hG : ∀ sid w r, finish sid w (entryReportGeneral r) = kGen r)
    (hR : ∀ sid w r, finish sid w (entryReportResolved r) = kRes r)
    (hL : ∀ sid w e s, finish sid w (entryReportLookup e s) = kLook sid (SeLe4n.CPtr.ofWord w) e s)
    (hRL : ∀ sid w rw lf s, finish sid w (entryReportLookupAt rw lf s) =
      kLook sid (SeLe4n.CPtr.ofWord rw) (.failedLookup false lf) s)
    (sid sid' : SyscallId) (w : UInt64) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat)
    (arm : Option Capability → RefusalCarrying Unit)
    (st : SystemState) (names : Bool) (replyAddr : SeLe4n.CPtr) (replyWord : UInt64) :
    finish sid w
        (dispatchOperandCheckedK sid' (SeLe4n.CPtr.ofWord w) tid executingCore xc arm st
          entryReportGeneral
          (replyLookupRefusal names tid replyAddr entryReportResolved (entryReportLookupAt replyWord))
          entryReportLookupFor) =
      dispatchOperandCheckedK sid' (SeLe4n.CPtr.ofWord w) tid executingCore xc arm st kGen
        (replyLookupRefusal names tid replyAddr kRes
          (fun lf s => kLook sid (SeLe4n.CPtr.ofWord replyWord) (.failedLookup false lf) s))
        (kLook sid) := by
  rw [dispatchOperandCheckedK_map (finish sid w)]
  simp only [hG, replyLookupRefusal_map, hR, hRL]
  exact dispatchOperandCheckedK_congr_lookup _ _ _ _ _ _ _ _ _ _ _
    (finish_lookupFor finish kLook hL hRL sid w).1 (finish_lookupFor finish kLook hL hRL sid w).2

/-- A lookup report at an address the operand dispatch may name -- the
operand's own, or any address with a failed lookup -- handed on by a `finish`
that hands each report to its continuation. -/
private theorem finish_lookupFor_at {β : Type} (finish : SyscallId → UInt64 → SystemState → β)
    (kLook : SyscallId → SeLe4n.CPtr → KernelError → SystemState → β)
    (hL : ∀ sid w e s, finish sid w (entryReportLookup e s) = kLook sid (SeLe4n.CPtr.ofWord w) e s)
    (hRL : ∀ sid w rw lf s, finish sid w (entryReportLookupAt rw lf s) =
      kLook sid (SeLe4n.CPtr.ofWord rw) (.failedLookup false lf) s)
    (sid : SyscallId) (w : UInt64) (a : SeLe4n.CPtr) (e : KernelError) (s : SystemState)
    (h : a = SeLe4n.CPtr.ofWord w ∨ ∃ lf, e = .failedLookup false lf) :
    finish sid w (entryReportLookupFor a e s) = kLook sid a e s := by
  rcases h with rfl | ⟨lf, rfl⟩
  · unfold entryReportLookupFor
    cases e with
    | failedLookup b lf =>
      cases b
      · exact hRL sid w _ lf s
      · exact hL sid w _ s
    | _ => exact hL sid w _ s
  · exact hRL sid w a.word lf s

/-- The routed reply-receive's after-reply outcome, reported and handed on by a
`finish` that hands each report to its continuation, is the outcome into those
continuations (`replyRecvRoutedK`). -/
private theorem finish_replyRecvRoutedK {β : Type} (finish : SyscallId → UInt64 → SystemState → β)
    (kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : SyscallId → SeLe4n.CPtr → KernelError → SystemState → β)
    (hR : ∀ sid w r, finish sid w (entryReportResolved r) = kRes r)
    (hL : ∀ sid w e s, finish sid w (entryReportLookup e s) = kLook sid (SeLe4n.CPtr.ofWord w) e s)
    (hRL : ∀ sid w rw lf s, finish sid w (entryReportLookupAt rw lf s) =
      kLook sid (SeLe4n.CPtr.ofWord rw) (.failedLookup false lf) s)
    (ctx : LabelingContext) (w : UInt64) (msgRegs : Array SeLe4n.RegValue)
    (replyCPtr : SeLe4n.CPtr) (len extraCaps label : Nat) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (st : SystemState) (X : SystemState) :
    finish .replyRecv w
        (replyRecvRoutedK ctx
          (replyRecvRoutedDecode (SeLe4n.CPtr.ofWord w) msgRegs replyCPtr len extraCaps label)
          tid executingCore st entryReportResolved entryReportLookupFor X) =
      replyRecvRoutedK ctx
        (replyRecvRoutedDecode (SeLe4n.CPtr.ofWord w) msgRegs replyCPtr len extraCaps label)
        tid executingCore st kRes (kLook .replyRecv) (finish .replyRecv w X) := by
  unfold replyRecvRoutedK
  cases hRo : replyRecvRefusedOnEntry? ctx
      (replyRecvRoutedDecode (SeLe4n.CPtr.ofWord w) msgRegs replyCPtr len extraCaps label)
      tid st with
  | none => rfl
  | some q =>
    obtain ⟨gate, rid, pc, b, g⟩ := q
    obtain ⟨tcb, _, _, hG, -, -⟩ := replyRecvRefusedOnEntry?_some hRo
    dsimp only
    have hGa : gate.capAddr = SeLe4n.CPtr.ofWord w := by rw [hG]; rfl
    unfold replyRecvAfterReplyOutcome
    generalize replyRecvRoutedR ctx _ tid executingCore (fun s => .error (.illegalState, s)) st = r
    rcases r with ⟨ke, s⟩ | v
    · dsimp only
      have hX : (replyRecvRoutedDecode (SeLe4n.CPtr.ofWord w) msgRegs replyCPtr len extraCaps
          label).msgInfo.extraCaps = extraCaps := rfl
      have hI : (replyRecvRoutedDecode (SeLe4n.CPtr.ofWord w) msgRegs replyCPtr len extraCaps
          label).syscallId = .replyRecv := rfl
      simp only [hX, hI]
      have hRF : ∀ (o : Option (SeLe4n.CPtr × LookupFault)),
          finish .replyRecv w (match o with
            | some (ra, lf) => entryReportLookupFor ra (.failedLookup false lf) s
            | none => entryReportResolved (.error (ke, s))) =
          (match o with
            | some (ra, lf) => kLook .replyRecv ra (.failedLookup false lf) s
            | none => kRes (.error (ke, s))) := by
        intro o
        cases o with
        | none => exact hR _ _ _
        | some p => obtain ⟨ra, lf⟩ := p; exact hRL _ _ ra.word lf s
      cases syscallOperandLookup SyscallId.replyRecv gate
          (syscallExtraCapCount SyscallId.replyRecv extraCaps) st with
      | ok _ => exact hRF _
      | error _ =>
        dsimp only
        cases hS : syscallOperandLookup SyscallId.replyRecv gate
            (syscallExtraCapCount SyscallId.replyRecv extraCaps) s with
        | ok _ => exact hRF _
        | error p =>
          obtain ⟨a, e'⟩ := p
          dsimp only
          by_cases hE : e' = ke
          · rw [if_pos hE, if_pos hE]
            apply finish_lookupFor_at finish kLook hL hRL
            rcases syscallOperandLookup_error_cases _ _ _ _ _ _ hS with ⟨ha, -⟩ | ⟨f, hf, -⟩
            · exact .inl (ha.trans hGa)
            · exact .inr ⟨f, hf⟩
          · rw [if_neg hE, if_neg hE]
            exact hRF _
    · exact hR _ _ _

/-- **The routed entry is the continued entry**, for every `finish` that hands
each report to its continuation: the routed dispatch with its reports handed on
is the continued entry into those continuations. -/
theorem syscallEntryRoutedWith_eq {β : Type} (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (st : SystemState)
    (finish : SyscallId → UInt64 → SystemState → β)
    (kGen kRes : Except (KernelError × SystemState) (Unit × SystemState) → β)
    (kLook : SyscallId → SeLe4n.CPtr → KernelError → SystemState → β)
    (hG : ∀ sid w r, finish sid w (entryReportGeneral r) = kGen r)
    (hR : ∀ sid w r, finish sid w (entryReportResolved r) = kRes r)
    (hL : ∀ sid w e s, finish sid w (entryReportLookup e s) = kLook sid (SeLe4n.CPtr.ofWord w) e s)
    (hRL : ∀ sid w rw lf s, finish sid w (entryReportLookupAt rw lf s) =
      kLook sid (SeLe4n.CPtr.ofWord rw) (.failedLookup false lf) s) :
    syscallEntryRoutedWith ctx executingCore st finish =
      syscallEntryCheckedK ctx executingCore st kGen kRes kLook := by
  symm
  unfold syscallEntryRoutedWith syscallEntryCheckedK
  by_cases hI : isInsecureDefaultContext ctx = true
  · simp only [hI, if_true, hG]
  simp only [hI, Bool.false_eq_true, if_false]
  cases hC : st.scheduler.currentOnCore executingCore with
  | none => simp only [hG]
  | some tid =>
  cases hO : st.getObject? tid.toObjId with
  | none => simp only [hO, hG]
  | some o =>
  simp only [hO]
  cases o with
  | tcb tcb =>
    dsimp only
    symm
    split
    next capAddr hRt =>
      rw [hRt]; symm
      simp only [signalRoutedArm, dispatchOperandCheckedKW_report,
        finish_operand finish kGen kRes kLook hG hR hL hRL]; rfl
    next capAddr hRt =>
      rw [hRt]; symm
      simp only [waitRoutedArm, dispatchOperandCheckedKW_report,
        finish_operand finish kGen kRes kLook hG hR hL hRL]; rfl
    next hRt =>
      rw [hRt]; symm
      simp only [yieldRoutedArm, hG]
      cases yieldOnCoreR st executingCore <;> rfl
    next capAddr msgInfo hRt =>
      rw [hRt]; symm
      rw [routedExtraCapCount_of_route (capAddr := capAddr) (msgInfo := msgInfo) _ hRt (by simp)]
      simp only [sendRoutedArm, dispatchOperandCheckedKW_report,
        hO, finish_operand finish kGen kRes kLook hG hR hL hRL]; rfl
    next capAddr msgInfo hRt =>
      rw [hRt]; symm
      rw [routedExtraCapCount_of_route (capAddr := capAddr) (msgInfo := msgInfo) _ hRt (by simp)]
      simp only [callRoutedArm, dispatchOperandCheckedKW_report,
        hO, finish_operand finish kGen kRes kLook hG hR hL hRL]; rfl
    next capAddr msgInfo hRt =>
      rw [hRt]; symm
      rw [routedExtraCapCount_of_route (capAddr := capAddr) (msgInfo := msgInfo) _ hRt (by simp)]
      simp only [replyRoutedArm, dispatchOperandCheckedKW_report,
        hO, finish_operand finish kGen kRes kLook hG hR hL hRL]; rfl
    next capAddr canReply replyAddr hRt =>
      rw [hRt]; symm
      simp only [receiveRoutedArm, dispatchOperandCheckedKW_reportReply,
        finish_operandReply finish kGen kRes kLook hG hR hL hRL]; rfl
    next capAddr msgInfo hRt =>
      rw [hRt]; symm
      simp only [show routedExtraCapCount .replyRecv tcb.registerContext = 0 from rfl,
        show syscallExtraCapCount .replyRecv msgInfo.extraCaps = 0 from rfl]
      rw [replyRecvRoutedArm_eq ctx executingCore tid capAddr.word _ _ _ st hC]
      simp only [hO, finish_replyRecvRoutedK finish kRes kLook hR hL hRL,
        finish_operandReply finish kGen kRes kLook hG hR hL hRL]; rfl
    next sid capAddr hRt =>
      rw [hRt]; symm
      simp only [invocationRoutedArm, dispatchOperandCheckedKW_report,
        hO,
        finish_operand finish kGen kRes kLook hG hR hL hRL]; rfl
    next sid capAddr hRt =>
      rw [hRt]; symm
      simp only [overflowOneRoutedArm, dispatchOperandCheckedKW_report, hO]
      rw [ipcBufferReadMrK_comp (finish _ _)]
      simp only [shortArgsRoutedArm, dispatchOperandCheckedKW_report,
        finish_operand finish kGen kRes kLook hG hR hL hRL]
      rfl
    next capAddr msgInfo hRt =>
      rw [hRt]; symm
      rw [routedExtraCapCount_of_route (capAddr := capAddr) (msgInfo := msgInfo) _ hRt (by simp)]
      simp only [sendLongRoutedArm, dispatchOperandCheckedKW_report,
        sendRoutedArm, hO, ipcBufferReadMrK_comp (finish _ _),
        finish_operand finish kGen kRes kLook hG hR hL hRL]
      rfl
    next capAddr msgInfo hRt =>
      rw [hRt]; symm
      rw [routedExtraCapCount_of_route (capAddr := capAddr) (msgInfo := msgInfo) _ hRt (by simp)]
      simp only [callLongRoutedArm, dispatchOperandCheckedKW_report,
        callRoutedArm, hO, ipcBufferReadMrK_comp (finish _ _),
        finish_operand finish kGen kRes kLook hG hR hL hRL]
      rfl
    next capAddr msgInfo hRt =>
      rw [hRt]; symm
      rw [routedExtraCapCount_of_route (capAddr := capAddr) (msgInfo := msgInfo) _ hRt (by simp)]
      simp only [replyLongRoutedArm, dispatchOperandCheckedKW_report,
        replyRoutedArm, hO, ipcBufferReadMrK_comp (finish _ _),
        finish_operand finish kGen kRes kLook hG hR hL hRL]
      rfl
    next capAddr msgInfo hRt =>
      rw [hRt]; symm
      simp only [show routedExtraCapCount .replyRecv tcb.registerContext = 0 from rfl,
        show syscallExtraCapCount .replyRecv msgInfo.extraCaps = 0 from rfl]
      rw [replyRecvLongRoutedArm_eq ctx executingCore tid capAddr.word _ _ _ st hC]
      simp only [hO, ipcBufferReadMrK_comp (finish _ _),
        replyRecvRoutedArm_eq ctx executingCore tid capAddr.word _ _ _ st hC,
        finish_replyRecvRoutedK finish kRes kLook hR hL hRL,
        finish_operandReply finish kGen kRes kLook hG hR hL hRL]
      rfl
    next sid capAddr msgInfo hRt =>
      rw [hRt]; symm
      rw [routedExtraCapCount_of_route (capAddr := capAddr) (msgInfo := msgInfo) _ hRt (by simp)]
      by_cases hS : msgInfo.length ≤ 4
      · simp only [transferringRoutedArm, dispatchOperandCheckedKW_report,
        hO, hS, ↓reduceIte, finish_operand finish kGen kRes kLook hG hR hL hRL]; rfl
      · simp only [transferringRoutedArm, dispatchOperandCheckedKW_report,
        hO, hS, ↓reduceIte,
          ipcBufferReadMrK_comp (finish _ _), finish_operand finish kGen kRes kLook hG hR hL hRL]
        rfl
    next sid capAddr hRt =>
      rw [hRt]; symm
      simp only [auditedRoutedArm, dispatchOperandCheckedKW_report,
        hO, finish_operand finish kGen kRes kLook hG hR hL hRL]; rfl
    next sid capAddr len hRt =>
      rw [hRt]; symm
      obtain ⟨-, -, -, -, -, hOv, -⟩ :=
        Architecture.RegisterDecode.decodeSyscallArgsFromState_of_routedOverflowed st tid _ _ 32
          sid capAddr len hRt
      dsimp only
      rw [overflowedRoutedArm_eq ctx executingCore tid sid capAddr.word _ len st hOv]
      simp only [overflowedLongArmWith, dispatchOperandCheckedKW_report,
        shortArgsRoutedArm, hO,
        ipcBufferReadMrK_comp (finish _ _), finish_operand finish kGen kRes kLook hG hR hL hRL]
      rfl
    next sid capAddr hRt =>
      rw [hRt]; symm
      simp only [shortArgsRoutedArm, dispatchOperandCheckedKW_report,
        finish_operand finish kGen kRes kLook hG hR hL hRL]; rfl
    next e hRt =>
      rw [hRt]; symm
      simp only [hG]
    next hRt =>
      exact absurd hRt (Architecture.RegisterDecode.registerRoutedSyscall_viaDecode _)
  | _ => simp only [hG]

/-- **The routed entry is the continued entry**, for every continuation: the
compiled form `syscallEntryCheckedK` runs as. -/
@[csimp] theorem syscallEntryCheckedK_eq_routed :
    @syscallEntryCheckedK = @syscallEntryRoutedK := by
  funext β ctx executingCore st kGen kRes kLook
  unfold syscallEntryRoutedK
  exact (syscallEntryRoutedWith_eq ctx executingCore st _ kGen kRes kLook
    (fun _ _ r => entryReportOutcome_general _ _ _ _ r)
    (fun _ _ r => entryReportOutcome_resolved _ _ _ _ r)
    (fun _ _ e s => entryReportOutcome_lookup _ _ _ _ e s)
    (fun _ _ rw lf s => entryReportOutcome_lookupAt _ _ _ _ rw lf s)).symm

end SeLe4n.Kernel
