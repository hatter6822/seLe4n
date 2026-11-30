/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.EndpointCallInPlace
import SeLe4n.Kernel.IPC.CrossCore.DeliveredInPlace

/-!
# The call that links no reply, written in place

seL4's `sendIPC`, `EPState_Recv`, `do_call`: a call that meets a waiting
receiver which stashed no reply object, or through a capability with neither
`Grant` nor `GrantReply`, delivers its message as a send does (the receiver's
stash dropped, `reply_unlink`) and leaves its caller `Inactive`
(`setThreadState(thread, ThreadState_Inactive)`), with no reply and no
donation (`endpointCallOnCore_noReply_eq`).  The specification reaches each
write through a step that may refuse; here the send rendezvous's checks
(`sendWakesInPlace`) rule every refusal out before the first write, and the
writes run on a state nothing else holds: the send rendezvous with the receiver
woken holding no message (`storeSendRendezvousReady`), the caller taken off its
core and made `Inactive` (`storeCallNoReplyReady`), then the message's frame
written into the receiver's saved registers (`performCallNoReplyDelivered`).
No message is built and none is held.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood SeLe4n.Kernel.Concurrency

/-- **Whether a call meeting the receiver `rt` links no reply**: the payload may
not link one (`SendPayload.canLinkReply`, the capability's `Grant ||
GrantReply`), or the receiver stashed none.  `callRendezvousLinks` asked of the
receiver's TCB in hand. -/
@[inline] def callLinksNoReply (linkReply : Bool) (rt : TCB) : Bool :=
  !(linkReply && rt.pendingReceiveReplyCode != 0)

theorem callRendezvousLinks_false_of {st : SystemState} {r : SeLe4n.ThreadId} {rt : TCB}
    {payload : SendPayload} (hT : st.getTcb? r = some rt)
    (h : callLinksNoReply payload.canLinkReply rt = true) :
    callRendezvousLinks st r payload = false := by
  unfold callLinksNoReply at h
  unfold callRendezvousLinks
  rw [hT]
  simpa only [Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true] using h

/-- The caller's TCB as the call's arms ask for it (`lookupTcb`), read from the
in-place guard's two scalar tests: the id is not the reserved one and the store
holds a TCB there. -/
theorem lookupTcb_isSome_of {st : SystemState} {tid : SeLe4n.ThreadId}
    (hR : tid.isReserved = false) (h : (st.getTcb? tid).isSome = true) :
    (lookupTcb st tid).isSome = true := by
  unfold lookupTcb
  simp only [hR, Bool.false_eq_true, ↓reduceIte, h]

theorem getTcb?_isSome_of_lookupTcb {st : SystemState} {tid : SeLe4n.ThreadId}
    (h : (lookupTcb st tid).isSome = true) : (st.getTcb? tid).isSome = true := by
  unfold lookupTcb at h
  split at h
  · cases h
  · exact h

/-- The caller's deschedule on its own core and its `Inactive` write: the last
two writes of a call that links no reply, its program counter moved to its
restart PC when `rewind` (`TCB.inactiveAfterCall`, `SendPayload.rewindsCaller`). -/
@[inline] def descheduleInactive (X : SystemState) (caller : SeLe4n.ThreadId) (rewind : Bool)
    (core : CoreId) : SystemState :=
  (removeRunnableOnCore X caller core).updateTcb caller (TCB.inactiveAfterCall rewind)

/-- **WS-SX SX45: the caller is left `Inactive` at its restart PC** — the TCB
the deschedule leaves is the descheduled one with its program counter at its
restart PC when it rewinds (`TCB.inactiveAfterCall`), so a later resume re-issues the call,
as seL4's `restart` and `activateThread` do (`setNextPC(getRestartPC)`). -/
theorem descheduleInactive_getTcb?_caller (X : SystemState) (caller : SeLe4n.ThreadId)
    (rewind : Bool) (core : CoreId) (hInv : X.objects.invExt) :
    (descheduleInactive X caller rewind core).getTcb? caller =
      ((removeRunnableOnCore X caller core).getTcb? caller).map (TCB.inactiveAfterCall rewind) :=
  SystemState.updateTcb_getTcb?_self _ _ _ (removeRunnableOnCore_objects_invExt X caller core hInv)

/-- **WS-SX SX45: the restart-PC write lands on no current thread of the
executing core** — the caller is off `core`'s current slot before its record
is written, so the core's bank is not the caller's and `contextMatchesCurrent`
reads no saved register the write changed there. -/
theorem descheduleInactive_currentOnCore_ne_caller (X : SystemState)
    (caller : SeLe4n.ThreadId) (rewind : Bool) (core : CoreId) :
    (descheduleInactive X caller rewind core).scheduler.currentOnCore core ≠ some caller := by
  unfold descheduleInactive
  rw [SystemState.updateTcb_scheduler]
  exact removeRunnableOnCore_currentOnCore_ne_self X caller core

/-- **The no-reply call's writes, the receiver woken holding no message**: the
send rendezvous's (`storeSendRendezvousReady`), the receiver woken on its home
core, the caller descheduled and `Inactive`, at its restart PC when `rewind`. -/
@[noinline] def storeCallNoReplyReady (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rewind : Bool) (nextCode : Nat) (core : CoreId) :
    SystemState :=
  descheduleInactive (wakeThread (storeSendRendezvousReady st endpointId r nextCode) r core).1
    caller rewind core

theorem storeCallNoReplyReady_noResizeDue (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rewind : Bool) (nextCode : Nat) (core : CoreId)
    (hNo : st.objects.noResizeDue) :
    (storeCallNoReplyReady st endpointId caller r rewind nextCode core).objects.noResizeDue := by
  unfold storeCallNoReplyReady descheduleInactive storeSendRendezvousReady
  exact updateTcb_noResizeDue _ _ _ (removeRunnableOnCore_noResizeDue _ _ _
    (wakeThread_noResizeDue _ _ _ (storeSendRendezvousWith_noResizeDue _ _ _ _ _ hNo)))

/-- The send rendezvous holding its message is the rendezvous woken holding
none, the message written in afterwards. -/
theorem storeSendRendezvous_eq_hold (st : SystemState) (endpointId : SeLe4n.ObjId)
    (r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (msg : IpcMessage)
    (hNo : st.objects.noResizeDue) :
    storeSendRendezvous st endpointId r next msg =
      (storeSendRendezvousReady st endpointId r (ThreadId.optCode next)).mapTcbInPlace r
        (holdMessage msg) := by
  unfold storeSendRendezvousReady
  rw [SeLe4n.ThreadId.ofOptCode_optCode, storeSendRendezvous_eq_with,
    show receiveCompleteTcb msg = holdMessage msg ∘ receiveReadyTcb from rfl,
    storeSendRendezvousWith_comp _ _ _ _ _ _ hNo]

/-- **The no-reply call holds its message in one write**: its writes with the
receiver holding the message are its writes with the receiver holding none,
the message written in afterwards. -/
theorem storeCallNoReply_eq_hold (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rewind : Bool) (next : Option SeLe4n.ThreadId)
    (msg : IpcMessage) (core : CoreId) (hNo : st.objects.noResizeDue) :
    descheduleInactive (wakeThread (storeSendRendezvous st endpointId r next msg) r core).1
        caller rewind core =
      (storeCallNoReplyReady st endpointId caller r rewind (ThreadId.optCode next) core).mapTcbInPlace r
        (holdMessage msg) := by
  have hNo0 : (storeSendRendezvousReady st endpointId r (ThreadId.optCode next)).objects.noResizeDue :=
    storeSendRendezvousWith_noResizeDue st endpointId r
      (ThreadId.ofOptCode (ThreadId.optCode next)) receiveReadyTcb hNo
  have hNo1 := wakeThread_noResizeDue _ r core hNo0
  have hNo2 := removeRunnableOnCore_noResizeDue _ caller core hNo1
  unfold storeCallNoReplyReady descheduleInactive
  rw [storeSendRendezvous_eq_hold _ _ _ _ _ hNo, wakeThread_msg _ _ _ _ _ _ _ hNo0]
  dsimp only
  rw [removeRunnableOnCore_msg, updateTcb_msg r id (fun _ => some msg) id _ caller (TCB.inactiveAfterCall rewind) hNo2
    (fun _ _ => rfl)]

/-- **The call that links no reply, in place**: under the send rendezvous's
checks (`sendWakesInPlace`) the specification's call that links no reply
(`endpointCallOnCore_noReply_eq`) is the in-place send rendezvous, the
receiver's wake and the caller's `Inactive` deschedule. -/
theorem callNoReply_inPlace (st : SystemState) (endpointId : SeLe4n.ObjId) (ep : Endpoint)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (payload : SendPayload) (msg : IpcMessage)
    (core : CoreId)
    (hM : sendPayloadMessage st caller payload = msg)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.receiveQ.head = some r)
    (hT : st.objects[r.toObjId]? = some (.tcb rt))
    (hLinks : callRendezvousLinks st r payload = false)
    (hG : sendWakesInPlace st endpointId r rt.queueNext = true)
    (hC : (lookupTcb st caller).isSome = true) :
    endpointCallOnCore endpointId caller payload core st =
      (descheduleInactive (wakeThread (storeSendRendezvous st endpointId r rt.queueNext msg) r
          core).1 caller payload.rewindsCaller core,
       .ok (wakeThread (storeSendRendezvous st endpointId r rt.queueNext msg) r core).2) := by
  subst hM
  have h := sendRendezvous_inPlace_eq st endpointId ep r rt
    (sendPayloadMessage st caller payload) hE hH hT hG
  rcases hPop : endpointQueuePopHead endpointId true st with e | ⟨r', t0, st'⟩
  · rw [hPop] at h; cases h
  · rw [hPop] at h
    dsimp only at h
    rcases hSt : storeTcbReceiveComplete st' r' (some (sendPayloadMessage st caller payload)) with e | st''
    · rw [hSt] at h; cases h
    · rw [hSt] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨ct, hct⟩ := Option.isSome_iff_exists.mp hC
      exact endpointCallOnCore_noReply_eq endpointId caller payload core st ep r' t0 st' _ hE hH
        hLinks hPop hSt ct hct

/-- **The call dispatch that links no reply, in place**: with no capability to
transfer, the dispatch is the in-place no-reply call with an empty transfer
summary -- no donation and no priority walk, as seL4's `sendIPC` lends nothing
to a call that pushes no reply. -/
theorem callDispatch_noReply_inPlace (st : SystemState) (endpointId : SeLe4n.ObjId)
    (ep : Endpoint) (caller r : SeLe4n.ThreadId) (rt : TCB) (payload : SendPayload)
    (msg : IpcMessage) (core : CoreId)
    (hM : sendPayloadMessage st caller payload = msg)
    (hReq : sendCapRequest st endpointId caller payload = none)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.receiveQ.head = some r)
    (hT : st.objects[r.toObjId]? = some (.tcb rt))
    (hLinks : callRendezvousLinks st r payload = false)
    (hG : sendWakesInPlace st endpointId r rt.queueNext = true)
    (hC : (lookupTcb st caller).isSome = true) :
    endpointCallCrossCoreDispatch endpointId caller payload core st =
      (descheduleInactive (wakeThread (storeSendRendezvous st endpointId r rt.queueNext msg) r
          core).1 caller payload.rewindsCaller core,
       .ok ({ results := #[] },
         (wakeThread (storeSendRendezvous st endpointId r rt.queueNext msg) r core).2)) := by
  have hEp : st.getEndpoint? endpointId = some ep :=
    (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr hE
  unfold endpointCallCrossCoreDispatch
  rw [endpointCallWithCapsOnCore_no_caps _ _ _ _ _ hReq,
    callNoReply_inPlace st endpointId ep caller r rt payload msg core hM hE hH hT hLinks hG hC]
  simp only [hEp, hH, hLinks, Except.map, Bool.false_eq_true, ↓reduceIte]

/-- The checked form: under the flow gate, the in-place no-reply call. -/
theorem callDispatchChecked_noReply_inPlace (ctx : LabelingContext) (st : SystemState)
    (endpointId : SeLe4n.ObjId) (ep : Endpoint) (caller r : SeLe4n.ThreadId) (rt : TCB)
    (payload : SendPayload) (msg : IpcMessage) (core : CoreId)
    (hM : sendPayloadMessage st caller payload = msg)
    (hReq : sendCapRequest st endpointId caller payload = none)
    (hE : st.objects[endpointId]? = some (.endpoint ep)) (hH : ep.receiveQ.head = some r)
    (hT : st.objects[r.toObjId]? = some (.tcb rt))
    (hLinks : callRendezvousLinks st r payload = false)
    (hG : sendWakesInPlace st endpointId r rt.queueNext = true)
    (hC : (lookupTcb st caller).isSome = true)
    (hFlow : endpointFlowGate ctx endpointId (ctx.threadLabelOf caller)
      (ctx.endpointLabelOf endpointId) = true) :
    endpointCallCrossCoreDispatchChecked ctx endpointId caller payload core st =
      (descheduleInactive (wakeThread (storeSendRendezvous st endpointId r rt.queueNext msg) r
          core).1 caller payload.rewindsCaller core,
       .ok ({ results := #[] },
         (wakeThread (storeSendRendezvous st endpointId r rt.queueNext msg) r core).2)) := by
  unfold endpointCallCrossCoreDispatchChecked
  rw [if_pos hFlow]
  exact callDispatch_noReply_inPlace st endpointId ep caller r rt payload msg core hM hReq hE hH
    hT hLinks hG hC

/-- **The no-reply call, delivered**: the receiver woken holding no message,
the caller descheduled and `Inactive` at its restart PC (a system call's message
read in its registers, so it rewinds), then the message's frame written into
the receiver's saved registers, which the wake made ready.  The frame enters
as its six words, read from the caller's registers before the call: the
caller's own register file is the one the rewind writes, so no reference to it
may be held across that write, which would copy it. -/
@[noinline] def performCallNoReplyDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (nextCode : Nat) (core : CoreId)
    (w0 w1 w2 w3 w4 w5 : UInt64) : SystemState :=
  (storeCallNoReplyReady st endpointId caller r true nextCode core).mapTcbInPlace r
    (withFrameWords w0 w1 w2 w3 w4 w5)

/-- **The staged no-reply call is the delivered one** for a message of at most
four words read in the caller's registers, the receiver ready after the
rendezvous (`storeCallNoReplyReady_ready`). -/
theorem stageWokenDelivery_callNoReply (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId)
    (hNo : st.objects.noResizeDue) (hSz : Architecture.regMessageLength layout len ≤ 4)
    (hReady : ∃ t, (storeCallNoReplyReady st endpointId caller r true (ThreadId.optCode next)
      core).getTcb? r = some t ∧ t.ipcState = .ready) :
    Architecture.stageWokenDelivery
        (descheduleInactive (wakeThread (storeSendRendezvous st endpointId r next
          { registers := Architecture.regMessageBody layout rf len,
            badge := SeLe4n.Badge.opt badgeWord badged }) r core).1 caller true core)
        (some r) 0 =
      let f := Architecture.regMessageFrameW layout rf len badgeWord badged
      performCallNoReplyDelivered st endpointId caller r (ThreadId.optCode next) core
        f.x0 f.x1 f.x2 f.x3 f.x4 f.x5 := by
  have hNoS := storeCallNoReplyReady_noResizeDue st endpointId caller r true (ThreadId.optCode next)
    core hNo
  obtain ⟨t, hT, hR⟩ := hReady
  unfold performCallNoReplyDelivered
  rw [storeCallNoReply_eq_hold _ _ _ _ _ _ _ _ hNo,
    Architecture.stageWokenDelivery_some,
    stageDeliveredMessage_holdMessage _ _ _ hNoS
      (by rw [Architecture.regMessageBody_size]; exact hSz),
    Architecture.returnFrameOfMessage_regMessageBody, ← Architecture.regMessageFrameW_eq]
  unfold writeDeliveredFrameIfReady
  rw [hT]
  simp only [hR, ↓reduceIte]

end SeLe4n.Kernel
