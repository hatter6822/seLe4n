/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.DeliveryCommute
import SeLe4n.Kernel.Architecture.RegisterMessage
import SeLe4n.Kernel.IPC.CrossCore.NotificationSignal

/-!
# The delivered message written straight into the receiver's registers

WS-ZA ZA4.7.  The specification's call and reply wake the receiver holding the
message (`pendingMessage := some msg`), walk the priority chain, and then stage
the message into the receiver's return frame, dropping it
(`Architecture.stageDeliveredMessage`).  A message of at most four words writes
no IPC-buffer word, so its whole delivery is the frame.  The holding write
commutes with every write in between (`DeliveryCommute`), so the fast paths
wake the receiver without the message and write the frame at the end
(`writeDeliveredFrameIfReady`): no message is built and none is held.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood SeLe4n.Kernel.Concurrency

/-- The write that holds a delivered message in the receiver's TCB. -/
abbrev holdMessage (msg : IpcMessage) : TCB → TCB :=
  TCB.withMessageSlots id (fun _ => some msg) id

theorem mapTcbInPlace_eq_self_of_getTcb?_none (st : SystemState) (t : SeLe4n.ThreadId)
    (g : TCB → TCB) (h : st.getTcb? t = none) : st.mapTcbInPlace t g = st := by
  unfold SystemState.mapTcbInPlace
  cases hg : st.objects.get? t.toObjId with
  | none => rw [RHTable.mapValueAt_of_get?_none hg]
  | some o =>
    have hid : KernelObject.mapTcb g o = id o := by
      cases o with
      | tcb u =>
        exfalso
        have : st.getTcb? t = some u :=
          (SystemState.getTcb?_eq_some_iff st t u).mpr
            (by simpa only [SeLe4n.RHTable_getElem?_eq_get?] using hg)
        rw [h] at this; cases this
      | _ => rfl
    rw [RHTable.mapValueAt_congr hg hid, RHTable.mapValueAt_id]

theorem messageOverflowWrites_of_size_le (st : SystemState) (tcb : TCB) (msg : IpcMessage)
    (h : msg.registers.size ≤ 4) : Architecture.messageOverflowWrites st tcb msg = [] := by
  unfold Architecture.messageOverflowWrites
  rw [List.drop_eq_nil_of_le (by simpa using h)]
  rfl

/-- The delivered frame's six words written into a thread's saved registers as
seL4's transfer writes them (`RegisterFile.stageDeliveredWords`: the message
registers only below the delivered length), the held message dropped:
`TCB.withDeliveredFrame` with the frame's words as arguments, so the write
captures six machine words and no frame record. -/
@[inline] def withFrameWords (w0 w1 w2 w3 w4 w5 : UInt64) (t : TCB) : TCB :=
  { t with registerContext := t.registerContext.stageDeliveredWords w0 w1 w2 w3 w4 w5,
           pendingMessage := none }

/-- **The delivered frame, written into a ready thread's saved registers**; a
thread that is not ready is handed to `otherwise`, and a key holding no thread
is left alone.  What the specification's stage does to a thread holding a
message of at most four words (`stageDeliveredMessage_holdMessage`). -/
@[inline] def writeDeliveredFrameIfReady (st : SystemState) (r : SeLe4n.ThreadId)
    (f : Architecture.SyscallReturnFrame) (otherwise : Unit → SystemState) : SystemState :=
  match st.getTcb? r with
  | some t => if t.ipcState = .ready then
        st.mapTcbInPlace r (withFrameWords f.x0 f.x1 f.x2 f.x3 f.x4 f.x5)
      else otherwise ()
  | none => st

/-- **Staging a held message is writing its frame**: a thread holding a message of at most four words stages exactly the frame
`writeDeliveredFrameIfReady` writes, with the message never held. -/
theorem stageDeliveredMessage_holdMessage (X : SystemState) (r : SeLe4n.ThreadId)
    (msg : IpcMessage) (hSz : msg.registers.size ≤ 4) :
    Architecture.stageDeliveredMessage (X.mapTcbInPlace r (holdMessage msg)) r 0 =
      writeDeliveredFrameIfReady X r (Architecture.returnFrameOfMessage msg 0 0)
        (fun _ => X.mapTcbInPlace r (holdMessage msg)) := by
  unfold Architecture.stageDeliveredMessage writeDeliveredFrameIfReady
  rw [SystemState.getTcb?_mapTcbInPlace, if_pos rfl]
  cases hT : X.getTcb? r with
  | none => exact mapTcbInPlace_eq_self_of_getTcb?_none X r _ hT
  | some t =>
    simp only [Option.map_some, TCB.withMessageSlots_ipcState, TCB.withMessageSlots_pendingMessage]
    split
    · rw [messageOverflowWrites_of_size_le _ _ _ hSz, Architecture.recordPhysicalWrites_nil]
      unfold Architecture.writeDeliveredFrameToTcb
      rw [SystemState.updateTcb_eq_mapTcbInPlace (X.mapTcbInPlace r (holdMessage msg)) _ _,
        SystemState.mapTcbInPlace_mapTcbInPlace]
      rfl
    · rfl

/-- An object update that leaves every TCB alone commutes with a delivery. -/
theorem modifyObject_msg (r : SeLe4n.ThreadId) (ρ : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
    (μ : Option IpcMessage → Option IpcMessage) (st : SystemState) (x : SeLe4n.ObjId)
    (F : KernelObject → KernelObject)
    (hF : ∀ o, F (KernelObject.mapTcb (TCB.withMessageSlots ρ μ π) o) =
      KernelObject.mapTcb (TCB.withMessageSlots ρ μ π) (F o)) :
    (st.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)).modifyObject x F =
      (st.modifyObject x F).mapTcbInPlace r (TCB.withMessageSlots ρ μ π) := by
  rw [SystemState.modifyObject_eq_mapValueAt (st.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) _ _,
    SystemState.modifyObject_eq_mapValueAt _ _ _]
  exact SystemState.mapTcbInPlace_swap_objects st r _ x F (fun _ => hF)

/-- The receiver a call or a reply wakes, ready, with no message held. -/
@[inline] def receiverReady (t : TCB) : TCB :=
  (TCB.setIpcState { t with pendingMessage := none } .ready)

theorem holdMessage_receiverReady (msg : IpcMessage) :
    holdMessage msg ∘ receiverReady = callReceiverTcb msg := rfl

/-- `storeCallRendezvous` with the receiver woken holding no message. -/
@[noinline] def storeCallRendezvousReady (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (nextCode : Nat) (rid : SeLe4n.ReplyId)
    (core : Concurrency.CoreId) : SystemState :=
  let s2 := (storePopHead st endpointId true r (ThreadId.ofOptCode nextCode)).updateTcb r
    receiverReady
  let s3 := enqueueRunnableOnCore s2 (determineTargetCore s2 r) r
  let s5 := (s3.updateTcb caller (callCallerTcb endpointId r)).modifyObject rid.toObjId
    (replyWithCaller caller)
  let s7 := (s5.updateTcb caller (fun t => { t with replyObjectCode := SeLe4n.ReplyId.optCode (some rid) })).updateTcb r
    (fun t => { t with pendingReceiveReplyCode := 0 })
  (removeRunnableOnCore s7 caller core).linkReplyWaiter caller r

/-- **The call rendezvous holds its message in one write**: the receiver woken
with the message is the receiver woken without it, the message written in
afterwards. -/
theorem storeCallRendezvous_eq_hold (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (msg : IpcMessage) (core : Concurrency.CoreId)
    (hNe : caller ≠ r) :
    storeCallRendezvous st endpointId caller r next rid msg core =
      (storeCallRendezvousReady st endpointId caller r (ThreadId.optCode next) rid
        core).mapTcbInPlace r (holdMessage msg) := by
  unfold storeCallRendezvous storeCallRendezvousReady
  rw [SeLe4n.ThreadId.ofOptCode_optCode]
  dsimp only
  have hHold : (storePopHead st endpointId true r next).updateTcb r (callReceiverTcb msg) =
      ((storePopHead st endpointId true r next).updateTcb r receiverReady).mapTcbInPlace r
        (holdMessage msg) := by
    rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
      SystemState.updateTcb_eq_mapTcbInPlace _ _ _, SystemState.mapTcbInPlace_mapTcbInPlace,
      holdMessage_receiverReady]
  generalize (storePopHead st endpointId true r next).updateTcb r receiverReady = s2 at hHold
  rw [hHold, determineTargetCore_msg, enqueueRunnableOnCore_msg _ _ _ _ _ _ _]
  generalize enqueueRunnableOnCore s2 (determineTargetCore s2 r) r = s3
  rw [updateTcb_msg _ _ _ _ _ _ _ (fun h => absurd h hNe)]
  generalize s3.updateTcb caller (callCallerTcb endpointId r) = s4
  rw [modifyObject_msg _ _ _ _ _ _ (fun o => by cases o <;> rfl)]
  generalize s4.modifyObject rid.toObjId (replyWithCaller caller) = s5
  rw [updateTcb_msg _ _ _ _ _ _ _ (fun h => absurd h hNe)]
  generalize s5.updateTcb caller (fun t => { t with replyObjectCode := SeLe4n.ReplyId.optCode (some rid) }) = s6
  rw [updateTcb_msg _ _ _ _ _ _ _ ?_, removeRunnableOnCore_msg, linkReplyWaiter_msg]
  intros; rfl

/-- The fallback of a delivery: the message built and held, as the
specification holds it.  Kept out of line so the message record is built only
on this path, never shared with the frame's reads. -/
@[noinline] def holdDeliveredBody (X : SystemState) (r : SeLe4n.ThreadId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badge : Option SeLe4n.Badge) : SystemState :=
  X.mapTcbInPlace r (holdMessage
    { registers := Architecture.regMessageBody layout rf len, badge := badge })

/-- **The call rendezvous, delivered**: the receiver woken without the message,
the priority walk, then the message's frame written into the receiver's saved
registers.  The message is built only where the receiver is, unexpectedly, not
ready (`writeDeliveredFrameIfReady`'s `otherwise`). -/
@[noinline] def performCallDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (nextCode : Nat) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : Concurrency.CoreId) : SystemState :=
  let X := (PriorityInheritance.propagatePipChainCrossCore
    (storeCallRendezvousReady st endpointId caller r nextCode rid core) r core).1
  writeDeliveredFrameIfReady X r (Architecture.regMessageFrameW layout rf len badgeWord badged)
    (fun _ => holdDeliveredBody X r layout rf len (SeLe4n.Badge.opt badgeWord badged))

/-- **The staged call rendezvous is the delivered one** for a message of at most
four words. -/
theorem stageWokenDelivery_performCallRendezvous (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : Concurrency.CoreId) (hNe : caller ≠ r)
    (hSz : Architecture.regMessageLength layout len ≤ 4) :
    Architecture.stageWokenDelivery
        (performCallRendezvous st endpointId caller r next rid
          { registers := Architecture.regMessageBody layout rf len,
            badge := SeLe4n.Badge.opt badgeWord badged } core)
        (some r) 0 =
      performCallDelivered st endpointId caller r (ThreadId.optCode next) rid layout rf len
        badgeWord badged core := by
  unfold performCallRendezvous performCallDelivered
  rw [Architecture.regMessageFrameW_eq, storeCallRendezvous_eq_hold _ _ _ _ _ _ _ _ hNe,
    propagatePipChainCrossCore_msg _ _ _ _ _ _ _, Architecture.stageWokenDelivery_some,
    stageDeliveredMessage_holdMessage _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz),
    Architecture.returnFrameOfMessage_regMessageBody]
  rfl

/-- `storeReplyLeg` with the caller woken holding no message. -/
@[inline] def storeReplyLegReady (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) : SystemState :=
  let s1 := st.updateTcb c receiverReady
  let s2 := enqueueRunnableOnCore s1 (determineTargetCore s1 c) c
  (s2.modifyObject rid.toObjId replyConsumedObject).updateTcb c
    (fun t => { t with replyObjectCode := 0 })

/-- `storeReplyRendezvous` with the caller woken holding no message. -/
@[noinline] def storeReplyRendezvousReady (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) : SystemState :=
  (storeReplyLegReady st c rid).unlinkReplyWaiter c server

theorem storeReplyRendezvous_eq_hold (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage) :
    storeReplyRendezvous st c server rid msg =
      (storeReplyRendezvousReady st c server rid).mapTcbInPlace c (holdMessage msg) := by
  unfold storeReplyRendezvous storeReplyRendezvousReady storeReplyLeg storeReplyLegReady
  dsimp only
  have hHold : st.updateTcb c (callReceiverTcb msg) =
      (st.updateTcb c receiverReady).mapTcbInPlace c (holdMessage msg) := by
    rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
      SystemState.updateTcb_eq_mapTcbInPlace _ _ _, SystemState.mapTcbInPlace_mapTcbInPlace,
      holdMessage_receiverReady]
  generalize st.updateTcb c receiverReady = s1 at hHold
  rw [hHold, determineTargetCore_msg, enqueueRunnableOnCore_msg _ _ _ _ _ _ _]
  generalize enqueueRunnableOnCore s1 (determineTargetCore s1 c) c = s2
  rw [modifyObject_msg _ _ _ _ _ _ (fun o => by cases o <;> rfl)]
  generalize s2.modifyObject rid.toObjId replyConsumedObject = s3
  rw [updateTcb_msg _ _ _ _ _ _ _ ?_, unlinkReplyWaiter_msg]
  intros; rfl


/-- The reply leg holding a message is the leg woken holding none, then the
message held. -/
theorem storeReplyLeg_eq_hold (st : SystemState) (c : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (msg : IpcMessage) :
    storeReplyLeg st c rid msg = (storeReplyLegReady st c rid).mapTcbInPlace c (holdMessage msg) := by
  unfold storeReplyLeg storeReplyLegReady
  dsimp only
  have hHold : st.updateTcb c (callReceiverTcb msg) =
      (st.updateTcb c receiverReady).mapTcbInPlace c (holdMessage msg) := by
    rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
      SystemState.updateTcb_eq_mapTcbInPlace _ _ _, SystemState.mapTcbInPlace_mapTcbInPlace,
      holdMessage_receiverReady]
  generalize st.updateTcb c receiverReady = s1 at hHold
  rw [hHold, determineTargetCore_msg, enqueueRunnableOnCore_msg _ _ _ _ _ _ _]
  generalize enqueueRunnableOnCore s1 (determineTargetCore s1 c) c = s2
  rw [modifyObject_msg _ _ _ _ _ _ (fun o => by cases o <;> rfl)]
  generalize s2.modifyObject rid.toObjId replyConsumedObject = s3
  rw [updateTcb_msg _ _ _ _ _ _ _ ?_]
  intros; rfl

/-- A TCB rewrite in its slot leaves every Reply and SchedContext as it was,
so the state before it is a donation-chain frame of the state after it. -/
theorem donationChainFrame_of_mapTcbInPlace_rev (st : SystemState) (t : SeLe4n.ThreadId)
    (g : TCB → TCB) : donationChainFrame (st.mapTcbInPlace t g) st where
  replyLinks oid := by
    rw [SystemState.objects_mapTcbInPlace]
    split
    · cases st.objects[oid]? with
      | none => rfl
      | some o => cases o <;> rfl
    · rfl
  stackHeads oid := by
    rw [SystemState.objects_mapTcbInPlace]
    split
    · cases st.objects[oid]? with
      | none => rfl
      | some o => cases o <;> rfl
    · rfl
  callerKept oid r' h hc := by
    refine ⟨r', ?_, hc⟩
    rw [SystemState.objects_mapTcbInPlace]
    split
    · rw [h]; rfl
    · exact h

/-- **The reply leg with the caller woken holding no message keeps the
donation chain**, on a caller recording no server whose reply object heads no
frame: it is the message-carrying leg less one TCB write
(`storeReplyLeg_eq_hold`), which touches no Reply and no SchedContext. -/
theorem storeReplyLegReady_preserves_donationChainWellFormed (st : SystemState)
    (c : SeLe4n.ThreadId) (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId)
    (core : Concurrency.CoreId)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep none)
    (hRO : ct.replyObject = some rid)
    (hG : replyWakesInPlace st c ct rid = true)
    (hObjInv : st.objects.invExt)
    (hChain : donationChainWellFormed st) :
    donationChainWellFormed (storeReplyLegReady st c rid) := by
  have h := storeReplyLeg_preserves_donationChainWellFormed st c ct ep rid
    { registers := #[] } core (by simp) hT hIpc hRO hG hObjInv hChain
  rw [storeReplyLeg_eq_hold _ _ _ _] at h
  exact donationChainWellFormed_of_frame (donationChainFrame_of_mapTcbInPlace_rev _ _ _) h

/-- **The in-place reply keeps the donation chain**, its caller woken with no
message held: the reply that holds the message keeps it
(`storeReplyRendezvous_preserves_donationChainWellFormed`), and the message is
one TCB write on top of this state (`storeReplyRendezvous_eq_hold`), which
touches no Reply and no SchedContext. -/
theorem storeReplyRendezvousReady_preserves_donationChainWellFormed (st : SystemState)
    (c server : SeLe4n.ThreadId) (ct : TCB) (ep : SeLe4n.ObjId) (rid : SeLe4n.ReplyId)
    (core : Concurrency.CoreId)
    (hT : st.objects[c.toObjId]? = some (.tcb ct))
    (hIpc : ct.ipcState = .blockedOnReply ep (some server))
    (hRO : ct.replyObject = some rid)
    (hG : replyWakesInPlace st c ct rid = true)
    (hObjInv : st.objects.invExt)
    (hChain : donationChainWellFormed st) :
    donationChainWellFormed (storeReplyRendezvousReady st c server rid) := by
  have h := storeReplyRendezvous_preserves_donationChainWellFormed st c server ct ep rid
    { registers := #[] } core (by simp) hT hIpc hRO hG hObjInv hChain
  rw [storeReplyRendezvous_eq_hold _ _ _ _ _] at h
  exact donationChainWellFormed_of_frame (donationChainFrame_of_mapTcbInPlace_rev _ _ _) h

/-- **The reply, delivered**: the caller woken without the message, the
server's priority walk, then the reply's frame written into the caller's saved
registers. -/
@[noinline] def performReplyDelivered (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : Concurrency.CoreId) : SystemState :=
  let X := (PriorityInheritance.propagatePipChainCrossCore
    (storeReplyRendezvousReady st c server rid) server core).1
  writeDeliveredFrameIfReady X c (Architecture.regMessageFrameW layout rf len badgeWord badged)
    (fun _ => holdDeliveredBody X c layout rf len (SeLe4n.Badge.opt badgeWord badged))

/-- **The reply rendezvous is the delivered one** for a message of at most four
words. -/
theorem performReplyRendezvous_eq_delivered (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : Concurrency.CoreId)
    (hSz : Architecture.regMessageLength layout len ≤ 4) :
    performReplyRendezvous st c server rid
        { registers := Architecture.regMessageBody layout rf len,
          badge := SeLe4n.Badge.opt badgeWord badged }
        core =
      performReplyDelivered st c server rid layout rf len badgeWord badged core := by
  unfold performReplyRendezvous performReplyDelivered
  rw [Architecture.regMessageFrameW_eq, storeReplyRendezvous_eq_hold _ _ _ _ _, propagatePipChainCrossCore_msg _ _ _ _ _ _ _,
    stageDeliveredMessage_holdMessage _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz),
    Architecture.returnFrameOfMessage_regMessageBody]
  rfl

/-- A call rendezvous carrying more than four words: held and staged as the
specification does.  Out of line, so the woken receiver it names is built only
on this path and never hoisted ahead of the length test (WS-ZA ZA4.7). -/
@[noinline] def callRendezvousStaged (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (nextCode : Nat) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badge : Option SeLe4n.Badge)
    (core : Concurrency.CoreId) : SystemState :=
  Architecture.stageWokenDelivery
    (performCallRendezvous st endpointId caller r (ThreadId.ofOptCode nextCode) rid
      { registers := Architecture.regMessageBody layout rf len, badge := badge } core)
    (some r) 0

/-- The checked call arm's rendezvous: a message of at most four words is
delivered straight into the receiver's registers (`performCallDelivered`), a
longer one is held and staged as the specification does
(`callRendezvousStaged`). -/
@[inline] def callRendezvousDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (nextCode : Nat) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : Concurrency.CoreId) : SystemState :=
  if Architecture.regMessageLength layout len ≤ 4 then
    performCallDelivered st endpointId caller r nextCode rid layout rf len badgeWord badged
      core
  else callRendezvousStaged st endpointId caller r nextCode rid layout rf len
    (SeLe4n.Badge.opt badgeWord badged) core

theorem callTakesReplyInPlace_ne {st : SystemState} {endpointId : SeLe4n.ObjId}
    {caller r : SeLe4n.ThreadId} {rt : TCB} {rid : SeLe4n.ReplyId}
    (h : callTakesReplyInPlace st endpointId caller r rt rid = true) : caller ≠ r := by
  simp only [callTakesReplyInPlace, Bool.and_eq_true] at h
  exact bne_iff_ne.mp h.1.1.1.1.1.1.1.2

theorem callRendezvousDelivered_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : Concurrency.CoreId) (hG : callTakesReplyInPlace st endpointId caller r rt rid = true) :
    callRendezvousDelivered st endpointId caller r rt.queueNextCode rid layout rf len badgeWord
        badged core =
      Architecture.stageWokenDelivery
        (performCallRendezvous st endpointId caller r rt.queueNext rid
          { registers := Architecture.regMessageBody layout rf len,
            badge := SeLe4n.Badge.opt badgeWord badged } core)
        (some r) 0 := by
  unfold callRendezvousDelivered
  split
  · next hSz =>
    rw [← TCB.optCode_queueNext]
    exact (stageWokenDelivery_performCallRendezvous _ _ _ _ _ _ _ _ _ _ _ _
       (callTakesReplyInPlace_ne hG) hSz).symm
  · unfold callRendezvousStaged; rfl

/-- The rendezvous of a reply longer than four words, its message read from the
registers where it runs.  Out of line: the read (`Architecture.regMessageBody`)
is a closure over the register file, and an inlined copy lets the compiler
build that closure at the entry of every arm that inlines the rendezvous, on
its in-place paths too. -/
@[noinline] def performReplyRendezvousRegs (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : Concurrency.CoreId) : SystemState :=
  performReplyRendezvous st c server rid
    { registers := Architecture.regMessageBody layout rf len,
      badge := SeLe4n.Badge.opt badgeWord badged } core

/-- The checked reply arm's rendezvous: a reply of at most four words is
delivered straight into the caller's registers (`performReplyDelivered`). -/
@[inline] def replyRendezvousDelivered (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool)
    (core : Concurrency.CoreId) : SystemState :=
  if Architecture.regMessageLength layout len ≤ 4 then
    performReplyDelivered st c server rid layout rf len badgeWord badged core
  else performReplyRendezvousRegs st c server rid layout rf len badgeWord badged core

theorem replyRendezvousDelivered_eq (st : SystemState) (c server : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId) :
    replyRendezvousDelivered st c server rid layout rf len badgeWord badged core =
      performReplyRendezvous st c server rid
        { registers := Architecture.regMessageBody layout rf len,
          badge := SeLe4n.Badge.opt badgeWord badged }
        core := by
  unfold replyRendezvousDelivered
  split
  · next hSz => exact (performReplyRendezvous_eq_delivered _ _ _ _ _ _ _ _ _ _ hSz).symm
  · rfl

/-! ### Send -/

/-- The send rendezvous's writes, the popped receiver's last write `g`: the
specification's `storeSendRendezvous` with `g := receiveCompleteTcb msg`. -/
@[inline] def storeSendRendezvousWith (st : SystemState) (endpointId : SeLe4n.ObjId)
    (head : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (g : TCB → TCB) : SystemState :=
  let s1 := st.modifyObject endpointId (popEndpoint true (ThreadId.optCode next))
  let s2 := match next with
    | none => s1
    | some n => s1.updateTcb n tcbAsQueueHead
  (s2.updateTcb head tcbOffQueue).updateTcb head g

theorem storeSendRendezvous_eq_with (st : SystemState) (endpointId : SeLe4n.ObjId)
    (head : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (msg : IpcMessage) :
    storeSendRendezvous st endpointId head next msg =
      storeSendRendezvousWith st endpointId head next (receiveCompleteTcb msg) := rfl

theorem storeSendRendezvousWith_comp (st : SystemState) (endpointId : SeLe4n.ObjId)
    (head : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (f g : TCB → TCB) :
    storeSendRendezvousWith st endpointId head next (f ∘ g) =
      (storeSendRendezvousWith st endpointId head next g).mapTcbInPlace head f := by
  unfold storeSendRendezvousWith
  dsimp only
  generalize st.modifyObject endpointId (popEndpoint true (ThreadId.optCode next)) = s1
  generalize (match next with
      | none => s1
      | some n => s1.updateTcb n tcbAsQueueHead) = s2
  generalize s2.updateTcb head tcbOffQueue = s3
  rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _,
    SystemState.updateTcb_eq_mapTcbInPlace _ _ _, SystemState.mapTcbInPlace_mapTcbInPlace]

/-- A wake commutes with a message-slot write. -/
theorem wakeThread_msg (r : SeLe4n.ThreadId) (ρ : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
    (μ : Option IpcMessage → Option IpcMessage) (π : Nat → Nat)
    (st : SystemState) (t : SeLe4n.ThreadId) (core : CoreId) :
    wakeThread (st.mapTcbInPlace r (TCB.withMessageSlots ρ μ π)) t core =
      ((wakeThread st t core).1.mapTcbInPlace r (TCB.withMessageSlots ρ μ π),
        (wakeThread st t core).2) := by
  unfold wakeThread
  dsimp only
  rw [determineTargetCore_msg, enqueueRunnableOnCore_msg _ _ _ _ _ _ _]
  rcases getTcb?_msg_cases r ρ μ π st t with h | ⟨_, h⟩ <;> rw [h]
  cases st.getTcb? t <;> rfl

/-- The receiver a send wakes, ready, holding no message and no stashed reply. -/
@[inline] def receiveReadyTcb (t : TCB) : TCB :=
  (TCB.setIpcState { t with pendingMessage := none, pendingReceiveReplyCode := 0 } .ready)

/-- The receiver made ready, its message slots as they were. -/
@[inline] def ipcReadyTcb (t : TCB) : TCB := (t.setIpcState .ready)

/-- A message delivered with the receiver's stashed reply dropped: the
specification's receive completion past the ready state. -/
abbrev receiveCompleteSlots (msg : IpcMessage) : TCB → TCB :=
  TCB.withMessageSlots id (fun _ => some msg) (fun _ => 0)

/-- The receiver's message slots emptied. -/
abbrev clearMessageSlots : TCB → TCB :=
  TCB.withMessageSlots id (fun _ => none) (fun _ => 0)

theorem receiveCompleteTcb_eq_slots (msg : IpcMessage) :
    receiveCompleteTcb msg = receiveCompleteSlots msg ∘ ipcReadyTcb := rfl

theorem receiveReadyTcb_eq_slots : receiveReadyTcb = clearMessageSlots ∘ ipcReadyTcb := rfl

theorem holdMessage_clearMessageSlots (msg : IpcMessage) :
    holdMessage msg ∘ clearMessageSlots = receiveCompleteSlots msg := rfl

/-- `storeSendRendezvous` with the receiver woken holding no message. -/
@[noinline] def storeSendRendezvousReady (st : SystemState) (endpointId : SeLe4n.ObjId)
    (head : SeLe4n.ThreadId) (nextCode : Nat) : SystemState :=
  storeSendRendezvousWith st endpointId head (ThreadId.ofOptCode nextCode) receiveReadyTcb

/-- **The send rendezvous, delivered**: the receiver woken without the message,
then the message's frame written into its saved registers.  The message is
built only where the receiver is, unexpectedly, not ready. -/
@[noinline] def performSendDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (r : SeLe4n.ThreadId) (nextCode : Nat)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : CoreId) : SystemState :=
  let X := (wakeThread (storeSendRendezvousReady st endpointId r nextCode) r core).1
  writeDeliveredFrameIfReady X r (Architecture.regMessageFrameW layout rf len badgeWord badged)
    (fun _ => holdDeliveredBody X r layout rf len (SeLe4n.Badge.opt badgeWord badged))

/-! ### A signal waking a waiter

seL4's `sendSignal` writes the badge into the woken waiter's badge register and
transfers no message (`TCB.signalWoken`), so the wake's in-place writes
(`storeSignalWoken`) are the whole delivery: nothing is staged after it. -/

/-- **A signal's wake, out of line**: the head waiter popped, woken with the
badge in its badge register (`storeSignalWoken`), and made runnable.  The
successor arrives as its code, so no `Option` is built. -/
@[noinline] def performSignalWoken (st : SystemState) (notificationId : SeLe4n.ObjId)
    (waiter : SeLe4n.ThreadId) (nextCode : Nat) (badge : SeLe4n.Badge) (core : CoreId) :
    SystemState :=
  (wakeThread (detachNtfnHeadCode
    ((st.modifyObject notificationId (signalPoppedObjectCode nextCode)).updateTcb waiter
      (TCB.signalWoken badge)) waiter nextCode) waiter core).1

/-- WS-ZA ZA4.7: **the out-of-line signal wake is the specification's.** -/
theorem signalWoken_eq_perform (st : SystemState) (notificationId : SeLe4n.ObjId)
    (waiter : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (core : CoreId) :
    (wakeThread (storeSignalWoken st notificationId waiter next badge) waiter core).1 =
      performSignalWoken st notificationId waiter (ThreadId.optCode next) badge core := by
  unfold performSignalWoken
  rw [storeSignalWoken, detachNtfnHead_eq_code, signalPoppedObject_eq_code]

end SeLe4n.Kernel
