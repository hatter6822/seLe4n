/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReceiveAnswerCommute

/-!
# The `.replyRecv` tail: what the stage reads, and the post-receive donation

WS-SX SX31.  Answering the replied-to caller before the receive leg instead of
after it needs two facts about the steps between: they commute with the
answer's slot write (`ReceiveAnswerCommute`, extended here to the post-receive
donation, the holder's deschedule and the priority hand-off), and they leave
what the stage reads off the caller -- its IPC state and its pending message --
as it was (`answerReadsKept`).  The second is what lets the stage computed on
the receive's entry state be the stage computed on the tail's result.

Every store here is at a present key, where it is a write in its slot: an
insert at a present key never resizes.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood SeLe4n.Kernel.Concurrency

/-- What the stage reads off the answered thread: its IPC state and its message. -/
def tcbAnswerReads (t : TCB) : ThreadIpcState × Option IpcMessage := (t.ipcState, t.pendingMessage)

/-- The answered thread's IPC state and message, read off an object. -/
def answerReadsOf : Option KernelObject → Option (ThreadIpcState × Option IpcMessage)
  | some (.tcb t) => some (tcbAnswerReads t)
  | _ => none

/-- **A step that keeps what the stage reads off `c`.** -/
def answerReadsKept (c : SeLe4n.ThreadId) (X Y : SystemState) : Prop :=
  (Y.getTcb? c).map tcbAnswerReads = (X.getTcb? c).map tcbAnswerReads

namespace answerReadsKept
variable {c : SeLe4n.ThreadId}
theorem refl (X : SystemState) : answerReadsKept c X X := rfl
theorem trans {X Y W : SystemState} (h1 : answerReadsKept c X Y) (h2 : answerReadsKept c Y W) :
    answerReadsKept c X W := Eq.trans h2 h1

end answerReadsKept

theorem getTcb?_map_answerReads (X : SystemState) (c : SeLe4n.ThreadId) :
    (X.getTcb? c).map tcbAnswerReads = answerReadsOf (X.objects[c.toObjId]?) := by
  unfold SystemState.getTcb?
  cases X.objects[c.toObjId]? with
  | none => rfl
  | some o => cases o <;> rfl

theorem answerReadsKept_of_objects {c : SeLe4n.ThreadId} {X Y : SystemState}
    (h : answerReadsOf (Y.objects[c.toObjId]?) = answerReadsOf (X.objects[c.toObjId]?)) :
    answerReadsKept c X Y := by
  unfold answerReadsKept; rw [getTcb?_map_answerReads, getTcb?_map_answerReads, h]

theorem answerReadsKept_iff_objects {c : SeLe4n.ThreadId} {X Y : SystemState} :
    answerReadsKept c X Y ↔ answerReadsOf (Y.objects[c.toObjId]?) = answerReadsOf (X.objects[c.toObjId]?) := by
  unfold answerReadsKept; rw [getTcb?_map_answerReads, getTcb?_map_answerReads]

theorem mapTcbInPlace_answerReadsKept (c x : SeLe4n.ThreadId) (X : SystemState) (g : TCB → TCB)
    (hg : x = c → ∀ t, tcbAnswerReads (g t) = tcbAnswerReads t) :
    answerReadsKept c X (X.mapTcbInPlace x g) := by
  unfold answerReadsKept
  rw [SystemState.getTcb?_mapTcbInPlace]
  split
  · next h => cases X.getTcb? c <;> simp [hg h]
  · rfl

theorem updateTcb_answerReadsKept (c x : SeLe4n.ThreadId) (X : SystemState) (g : TCB → TCB)
    (hg : x = c → ∀ t, tcbAnswerReads (g t) = tcbAnswerReads t) :
    answerReadsKept c X (X.updateTcb x g) := by
  rw [SystemState.updateTcb_eq_mapTcbInPlace _ _ _]
  exact mapTcbInPlace_answerReadsKept c x X g hg

theorem objects_insert_present (X : SystemState) (k : SeLe4n.ObjId) (o0 o : KernelObject)
    (hk : X.objects[k]? = some o0) (y : SeLe4n.ObjId) :
    (X.objects.insert k o)[y]? = if k == y then some o else X.objects[y]? := by
  have hg : X.objects.get? k = some o0 := by simpa only [RHTable_getElem?_eq_get?] using hk
  simp only [RHTable_getElem?_eq_get?]
  rw [RHTable.insert_eq_mapValueAt_of_findsKey _ (RHTable.findsKey_of_get? hg), RHTable.get?_mapValueAt]
  split
  · next h => have := beq_iff_eq.mp h; subst this; rw [hg]; rfl
  · rfl

theorem insert_answerReadsKept (c : SeLe4n.ThreadId) (X : SystemState) (k : SeLe4n.ObjId)
    (o0 o : KernelObject) (hk : X.objects[k]? = some o0)
    (hw : k = c.toObjId → answerReadsOf (some o) = answerReadsOf (some o0)) :
    answerReadsKept c X { X with objects := X.objects.insert k o } := by
  apply answerReadsKept_of_objects
  show answerReadsOf ((X.objects.insert k o)[c.toObjId]?) = _
  rw [objects_insert_present X k o0 o hk]
  split
  · next he => have := beq_iff_eq.mp he; rw [hw this, ← hk, this]
  · rfl

theorem storeObject_answerReadsKept (c : SeLe4n.ThreadId) (X Y : SystemState) (k : SeLe4n.ObjId)
    (o0 o : KernelObject) (hk : X.objects[k]? = some o0)
    (hw : k = c.toObjId → answerReadsOf (some o) = answerReadsOf (some o0))
    (h : storeObject k o X = .ok ((), Y)) : answerReadsKept c X Y := by
  unfold storeObject at h; cases h
  exact insert_answerReadsKept c X k o0 o hk hw

theorem modifyTcb_answerReadsKept (c x : SeLe4n.ThreadId) (X Y : SystemState) (g : TCB → TCB)
    (hg : x = c → ∀ t, tcbAnswerReads (g t) = tcbAnswerReads t)
    (h : modifyTcb X x g = .ok Y) : answerReadsKept c X Y := by
  by_cases hR : x.isReserved = true
  · unfold modifyTcb lookupTcb at h; simp only [hR, ↓reduceIte] at h; cases h
  · have hR' : x.isReserved = false := by simpa using hR
    cases hT : X.getTcb? x with
    | none => unfold modifyTcb lookupTcb at h; simp only [hR', hT, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | some tcb =>
      rw [modifyTcb_eq_updateTcb g hR' hT (storeLeavesIndexAndTypes_tcb_of_getTcb? hT)] at h
      cases h
      exact updateTcb_answerReadsKept c x X g hg

theorem answerReadsKept_of_agreeOffRunLinks {c : SeLe4n.ThreadId} {X Y : SystemState}
    (h : Y.objectsAgreeOffRunLinks X) : answerReadsKept c X Y := by
  apply answerReadsKept_of_objects
  have e := h c.toObjId
  revert e
  cases Y.objects[c.toObjId]? with
  | none => cases X.objects[c.toObjId]? <;> simp
  | some o' =>
    cases X.objects[c.toObjId]? with
    | none => simp
    | some o =>
      intro e
      simp only [Option.map_some, Option.some.injEq] at e
      cases o' <;> cases o <;> simp_all [KernelObject.withoutRunLinks, answerReadsOf, tcbAnswerReads]
      exact ⟨TCB.proj_eq_of_withoutRunLinks_eq TCB.ipcState e,
        TCB.proj_eq_of_withoutRunLinks_eq TCB.pendingMessage e⟩


theorem storeTcbQueueLinks_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState) (t : SeLe4n.ThreadId)
    (p : Option SeLe4n.ThreadId) (pp : Option QueuePPrev) (n : Option SeLe4n.ThreadId)
    (h : storeTcbQueueLinks Z t p pp n = .ok Z') : answerReadsKept c Z Z' :=
  modifyTcb_answerReadsKept c t Z Z' (fun tcb => tcbWithQueueLinks tcb p pp n) (fun _ _ => rfl) h

theorem endpointQueuePopHead_answerReadsKept (c : SeLe4n.ThreadId) (Z : SystemState) (k : SeLe4n.ObjId)
    (isRecv : Bool) (t : SeLe4n.ThreadId) (tcb : TCB) (Z' : SystemState)
    (h : endpointQueuePopHead k isRecv Z = .ok (t, tcb, Z')) : answerReadsKept c Z Z' := by
  unfold endpointQueuePopHead at h
  cases hO : Z.getObject? k with
  | none => rw [hO] at h; cases h
  | some o =>
    rw [hO] at h
    cases o with
    | endpoint ep =>
      have hk : Z.objects[k]? = some (.endpoint ep) := hO
      have hL : ∀ e : Endpoint, storeLeavesIndexAndTypes Z k (KernelObject.endpoint e).objectType = true :=
        fun e => by unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hk]; rfl
      have hE : ∀ e : Endpoint, answerReadsKept c Z { Z with objects := Z.objects.insert k (.endpoint e) } :=
        fun e => insert_answerReadsKept c Z k _ (.endpoint e) hk (fun _ => rfl)
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · rw [storeObject_eq_of_leaves (hL _)] at h
          dsimp only at h
          split at h
          · cases h
          · rename_i Zb hZb
            split at h
            · cases h
            · rename_i Zc hZc
              cases h
              refine answerReadsKept.trans ?_ (storeTcbQueueLinks_answerReadsKept c _ _ _ _ _ _ hZc)
              split at hZb
              · cases hZb; exact hE _
              · split at hZb
                · cases hZb
                · exact (hE _).trans (storeTcbQueueLinks_answerReadsKept c _ _ _ _ _ _ hZb)
    | _ => cases h

theorem ne_toObjId {c x : SeLe4n.ThreadId} (h : x ≠ c) : x.toObjId = c.toObjId → False :=
  fun e => h (SeLe4n.ThreadId.toObjId_injective _ _ e)

theorem storeTcbIpcStateAndMessage_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState)
    (t : SeLe4n.ThreadId) (s : ThreadIpcState) (m : Option IpcMessage)
    (hc : t ≠ c) (h : storeTcbIpcStateAndMessage Z t s m = .ok Z') : answerReadsKept c Z Z' := by
  unfold storeTcbIpcStateAndMessage at h
  exact modifyTcb_answerReadsKept c t Z Z' _ (fun e => absurd e hc) h

theorem linkReply_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState) (rid : SeLe4n.ReplyId)
    (x : SeLe4n.ThreadId) (h : SystemState.linkReply rid x Z = .ok ((), Z')) :
    answerReadsKept c Z Z' := by
  unfold SystemState.linkReply at h
  cases hR : Z.getReply? rid with
  | none => rw [hR] at h; cases h
  | some y =>
    rw [hR] at h
    dsimp only at h
    split at h
    · exact storeObject_answerReadsKept c Z Z' _ _ _ ((SystemState.getReply?_eq_some_iff _ _ _).mp hR) (by intro; rfl) h
    · cases h

theorem linkCallerReply_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState) (x : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (hc : x ≠ c)
    (h : SystemState.linkCallerReply x rid Z = .ok ((), Z')) : answerReadsKept c Z Z' := by
  unfold SystemState.linkCallerReply at h
  cases hL : SystemState.linkReply rid x Z with
  | error e => rw [hL] at h; cases h
  | ok p =>
    obtain ⟨⟨⟩, Za⟩ := p
    rw [hL] at h
    refine (linkReply_answerReadsKept c Z Za rid x hL).trans ?_
    dsimp only at h
    cases hT : Za.getTcb? x with
    | none => rw [hT] at h; cases h
    | some tcb =>
      rw [hT] at h
      dsimp only at h
      split at h
      · exact storeObject_answerReadsKept c Za Z' _ _ _ ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) (fun e => absurd e (ne_toObjId hc)) h
      · cases h

theorem linkReplyWaiter_answerReadsKept (c : SeLe4n.ThreadId) (Z : SystemState) (w s : SeLe4n.ThreadId) :
    answerReadsKept c Z (Z.linkReplyWaiter w s) :=
  answerReadsKept_of_agreeOffRunLinks (SystemState.linkReplyWaiter_objectsAgreeOffRunLinks Z w s)

theorem removeRunnableOnCore_answerReadsKept (c : SeLe4n.ThreadId) (Z : SystemState)
    (t : SeLe4n.ThreadId) (k : CoreId) : answerReadsKept c Z (removeRunnableOnCore Z t k) :=
  answerReadsKept_of_agreeOffRunLinks (removeRunnableOnCore_objectsAgreeOffRunLinks Z t k)

theorem enqueueRunnableOnCore_answerReadsKept (c : SeLe4n.ThreadId) (Z : SystemState) (k : CoreId)
    (t : SeLe4n.ThreadId) (hc : t ≠ c) :
    answerReadsKept c Z (enqueueRunnableOnCore Z k t) := by
  unfold enqueueRunnableOnCore
  cases hW : Z.getTcbWitnessed? t with
  | none => exact .refl _
  | some p =>
    obtain ⟨tcb, hT⟩ := p
    dsimp only
    split
    · exact .refl _
    · exact (insert_answerReadsKept c Z t.toObjId _ _ ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)
        (fun e => absurd e (ne_toObjId hc))).trans
        (answerReadsKept_of_agreeOffRunLinks (SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks _ _ _ _))

theorem wakeThread_answerReadsKept (c : SeLe4n.ThreadId) (Z : SystemState) (t : SeLe4n.ThreadId)
    (k : CoreId) (hc : t ≠ c) :
    answerReadsKept c Z (wakeThread Z t k).1 :=
  enqueueRunnableOnCore_answerReadsKept c Z _ t hc

theorem tcbStore_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState) (x : SeLe4n.ThreadId) (t v : TCB)
    (hL : lookupTcb Z x = some t) (hv : tcbAnswerReads v = tcbAnswerReads t)
    (h : storeObject x.toObjId (.tcb v) Z = .ok ((), Z')) : answerReadsKept c Z Z' :=
  storeObject_answerReadsKept c Z Z' _ (.tcb t) _
    ((SystemState.getTcb?_eq_some_iff _ _ _).mp (getTcb?_of_lookupTcb _ _ _ hL))
    (fun _ => by simp only [answerReadsOf, hv]) h

theorem replyStore_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState) (rid : SeLe4n.ReplyId)
    (g : Reply → Reply)
    (h : (match Z.getReply? rid with
      | some x => match storeObject rid.toObjId (.reply (g x)) Z with
        | Except.error e => Except.error e
        | Except.ok ((), st') => Except.ok st'
      | none => (Except.error KernelError.objectNotFound : Except KernelError SystemState)) = .ok Z') :
    answerReadsKept c Z Z' := by
  cases hR : Z.getReply? rid with
  | none => rw [hR] at h; cases h
  | some x =>
    rw [hR] at h
    dsimp only at h
    cases hS : storeObject rid.toObjId (.reply (g x)) Z with
    | error e => rw [hS] at h; cases h
    | ok p =>
      obtain ⟨⟨⟩, Za⟩ := p
      rw [hS] at h; cases h
      exact storeObject_answerReadsKept c Z _ _ _ _ ((SystemState.getReply?_eq_some_iff _ _ _).mp hR)
        (by intro; rfl) hS

theorem storeDonationHeadClear_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState)
    (rid? : Option SeLe4n.ReplyId)
    (h : storeDonationHeadClear rid? Z = .ok Z') : answerReadsKept c Z Z' := by
  rcases rid? with _ | rid
  · cases h; exact .refl _
  · exact replyStore_answerReadsKept c Z Z' rid _ h

theorem storeReplyReHead_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState)
    (scId : SeLe4n.SchedContextId) (rid? : Option SeLe4n.ReplyId)
    (h : storeReplyReHead scId rid? Z = .ok Z') : answerReadsKept c Z Z' := by
  rcases rid? with _ | rid
  · cases h; exact .refl _
  · exact replyStore_answerReadsKept c Z Z' rid _ h

theorem storeDonationHeadPop_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState)
    (scId : SeLe4n.SchedContextId) (head? : Option (SeLe4n.ReplyId × Reply))
    (h : storeDonationHeadPop scId head? Z = .ok Z') : answerReadsKept c Z Z' := by
  rcases head? with _ | ⟨rid, x⟩
  · cases h; exact .refl _
  · simp only [storeDonationHeadPop] at h
    cases h1 : storeDonationHeadClear (some rid) Z with
    | error e => rw [h1] at h; cases h
    | ok Za =>
      rw [h1] at h
      exact (storeDonationHeadClear_answerReadsKept c Z Za _ h1).trans
        (storeReplyReHead_answerReadsKept c Za Z' scId _ h)

theorem keepDonatedSchedContext_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState)
    (holder : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (n : Option SeLe4n.ThreadId)
    (h : keepDonatedSchedContext Z holder scId n = .ok Z') : answerReadsKept c Z Z' := by
  unfold keepDonatedSchedContext at h
  cases hS : Z.getSchedContext? scId with
  | none => rw [hS] at h; cases h
  | some sc =>
    rw [hS] at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hH : donationHeadOf? Z scId sc with
        | error e => rw [hH] at h; cases h
        | ok head? =>
          rw [hH] at h
          dsimp only at h
          rw [storeObject_eq_of_leaves (storeLeaves_schedContext hS _)] at h
          have hF1 := insert_answerReadsKept c Z _ _
            (.schedContext (donationSeverSchedContext sc (head?.bind fun p => p.snd.prev)))
            (objects_of_getSchedContext? hS) (fun _ => rfl)
          dsimp only at h
          cases hP : storeDonationHeadPop scId head? _ with
          | error e => rw [hP] at h; cases h
          | ok Zb =>
            rw [hP] at h
            have hF2 := hF1.trans (storeDonationHeadPop_answerReadsKept c _ _ scId head? hP)
            dsimp only at h
            cases hL : lookupTcb Zb holder with
            | none => rw [hL] at h; cases h
            | some ht =>
              rw [hL] at h
              dsimp only at h
              split at h
              · cases h
              · cases hC : storeObject holder.toObjId _ Zb with
                | error e => rw [hC] at h; cases h
                | ok p =>
                  obtain ⟨⟨⟩, Zc⟩ := p
                  rw [hC] at h
                  cases h
                  exact hF2.trans (tcbStore_answerReadsKept c _ _ _ _ _ hL (by rfl) hC)

theorem returnDonatedSchedContext_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState)
    (server : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId)
    (n : Option SeLe4n.ThreadId)
    (h : returnDonatedSchedContext Z server scId owner n = .ok Z') : answerReadsKept c Z Z' := by
  unfold returnDonatedSchedContext at h
  cases hS : Z.getSchedContext? scId with
  | none => rw [hS] at h; cases h
  | some sc =>
    rw [hS] at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases hH : donationHeadOf? Z scId sc with
          | error e => rw [hH] at h; cases h
          | ok head? =>
            rw [hH] at h
            dsimp only at h
            rw [storeObject_eq_of_leaves (storeLeaves_schedContext hS _)] at h
            have hF1 := insert_answerReadsKept c Z _ _
              (.schedContext (donationReturnSchedContext sc owner (head?.bind fun p => p.snd.prev)))
              (objects_of_getSchedContext? hS) (fun _ => rfl)
            dsimp only at h
            cases hP : storeDonationHeadPop scId head? _ with
            | error e => rw [hP] at h; cases h
            | ok Zb =>
              rw [hP] at h
              have hF2 := hF1.trans (storeDonationHeadPop_answerReadsKept c _ _ scId head? hP)
              dsimp only at h
              cases hL : lookupTcb Zb owner with
              | none => rw [hL] at h; cases h
              | some ct =>
                rw [hL] at h
                dsimp only at h
                cases hC : storeObject owner.toObjId _ Zb with
                | error e => rw [hC] at h; cases h
                | ok p =>
                  obtain ⟨⟨⟩, Zc⟩ := p
                  rw [hC] at h
                  have hF3 := hF2.trans (tcbStore_answerReadsKept c _ _ _ _ _ hL (by rfl) hC)
                  dsimp only at h
                  cases hL3 : lookupTcb Zc server with
                  | none => rw [hL3] at h; cases h
                  | some st' =>
                    rw [hL3] at h
                    dsimp only at h
                    cases hC3 : storeObject server.toObjId _ Zc with
                    | error e => rw [hC3] at h; cases h
                    | ok p =>
                      obtain ⟨⟨⟩, Zd⟩ := p
                      rw [hC3] at h
                      cases h
                      refine hF3.trans ((tcbStore_answerReadsKept c _ _ _ _ _ hL3 (by rfl) hC3).trans ?_)
                      apply answerReadsKept_of_objects
                      rw [markKeyChangeFrom_objects, markKeyChangeFrom_objects]

theorem answerReadsKept_of_getTcb? {c : SeLe4n.ThreadId} {X Y : SystemState}
    (h : Y.getTcb? c = X.getTcb? c) : answerReadsKept c X Y := by
  unfold answerReadsKept; rw [h]

theorem migrateSchedContextReplenishment_answerReadsKept (c : SeLe4n.ThreadId) (Z : SystemState)
    (scId : SeLe4n.SchedContextId) (a b : CoreId) :
    answerReadsKept c Z (migrateSchedContextReplenishment Z scId a b) :=
  answerReadsKept_of_getTcb? ((migrateSchedContextReplenishment_agree Z scId a b).getTcb? c)

theorem popHeldReplyHead_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId)
    (h : popHeldReplyHead Z holder scId owner = .ok Z') : answerReadsKept c Z Z' := by
  unfold popHeldReplyHead returnDonatedSchedContextResolved keepDonatedSchedContextResolved at h
  split at h
  · cases hN : replyStackOuterCaller? Z scId with
    | error e => rw [hN] at h; cases h
    | ok n => rw [hN] at h; exact returnDonatedSchedContext_answerReadsKept c Z Z' holder scId owner n h
  · cases hN : replyStackOuterCaller? Z scId with
    | error e => rw [hN] at h; cases h
    | ok n => rw [hN] at h; exact keepDonatedSchedContext_answerReadsKept c Z Z' holder scId n h

theorem cleanupPreReceiveDonationChecked_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState)
    (x : SeLe4n.ThreadId) (h : cleanupPreReceiveDonationChecked Z x = .ok Z') :
    answerReadsKept c Z Z' := by
  unfold cleanupPreReceiveDonationChecked at h
  cases hL : lookupTcb Z x with
  | none => rw [hL] at h; cases h; exact .refl _
  | some t =>
    rw [hL] at h
    dsimp only at h
    split at h
    · exact popHeldReplyHead_answerReadsKept c Z Z' x _ _ h
    all_goals (cases h; exact .refl _)

theorem cleanupPreReceiveDonationMigrated_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState)
    (x : SeLe4n.ThreadId) (h : cleanupPreReceiveDonationMigrated Z x = .ok Z') :
    answerReadsKept c Z Z' := by
  obtain ⟨Zc, hC, rfl⟩ := cleanupPreReceiveDonationMigrated_ok_decompose h
  refine (cleanupPreReceiveDonationChecked_answerReadsKept c Z Zc x hC).trans ?_
  unfold preReceiveReturnMigration
  split
  · exact migrateSchedContextReplenishment_answerReadsKept c _ _ _ _
  · exact .refl _

theorem recordReplyStasher_answerReadsKept (c : SeLe4n.ThreadId) (Z : SystemState) (code : Nat)
    (t : SeLe4n.ThreadId) :
    answerReadsKept c Z (Z.recordReplyStasher code t) := by
  unfold SystemState.recordReplyStasher
  rcases code with _ | k
  · exact .refl _
  · dsimp only
    cases hR : Z.getReply? ⟨k⟩ with
    | none => exact .refl _
    | some x =>
      dsimp only
      rw [storeObject_eq_of_leaves (storeLeaves_reply hR _)]
      exact insert_answerReadsKept c Z _ _ _ ((SystemState.getReply?_eq_some_iff _ _ _).mp hR)
        (by intro; rfl)

theorem endpointQueueEnqueue_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState) (k : SeLe4n.ObjId)
    (isRecv : Bool) (t : SeLe4n.ThreadId)
    (h : endpointQueueEnqueue k isRecv t Z = .ok Z') : answerReadsKept c Z Z' := by
  unfold endpointQueueEnqueue at h
  cases hO : Z.getObject? k with
  | none => rw [hO] at h; cases h
  | some o =>
    rw [hO] at h
    cases o with
    | endpoint ep =>
      have hk : Z.objects[k]? = some (.endpoint ep) := hO
      have hL : ∀ e : Endpoint, storeLeavesIndexAndTypes Z k (KernelObject.endpoint e).objectType = true :=
        fun e => by unfold storeLeavesIndexAndTypes storeKeepsKind; rw [hk]; rfl
      have hE : ∀ e : Endpoint, answerReadsKept c Z { Z with objects := Z.objects.insert k (.endpoint e) } :=
        fun e => insert_answerReadsKept c Z k _ (.endpoint e) hk (fun _ => rfl)
      dsimp only at h
      cases hLt : lookupTcb Z t with
      | none => rw [hLt] at h; cases h
      | some tcb =>
        rw [hLt] at h
        dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · rw [storeObject_eq_of_leaves (hL _)] at h
              exact (hE _).trans (storeTcbQueueLinks_answerReadsKept c _ _ _ _ _ _ h)
            · split at h
              · cases h
              · rw [storeObject_eq_of_leaves (hL _)] at h
                dsimp only at h
                split at h
                · cases h
                · rename_i Zb hS
                  exact ((hE _).trans (storeTcbQueueLinks_answerReadsKept c _ _ _ _ _ _ hS)).trans
                    (storeTcbQueueLinks_answerReadsKept c _ _ _ _ _ _
                       h)
    | _ => cases h

theorem endpointReceiveDualOnCore_answerReadsKept_of_sender (c : SeLe4n.ThreadId) (Z : SystemState)
    (k : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (rid : Option SeLe4n.ReplyId) (ec : CoreId) (ep : Endpoint)
    (s : SeLe4n.ThreadId) (hE : Z.getEndpoint? k = some ep) (hS : ep.sendQ.head = some s)
    (hs : s ≠ c) (ht : tid ≠ c) :
    answerReadsKept c Z (endpointReceiveDualOnCore k tid rid ec Z).1 := by
  have hk : Z.objects[k]? = some (.endpoint ep) := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
  unfold endpointReceiveDualOnCore
  rw [hE]
  dsimp only
  rw [hS]
  dsimp only
  cases hP : endpointQueuePopHead k false Z with
  | error e => exact .refl _
  | ok p =>
    obtain ⟨sender, stcb, Za⟩ := p
    have hsend : sender = s := endpointQueuePopHead_popped_eq_head k false Z Za ep sender s stcb hk
      (by simp [hS]) hP
    subst hsend
    have hF1 := endpointQueuePopHead_answerReadsKept c Z k false sender stcb Za hP
    dsimp only
    split
    · simp only [↓reduceIte]
      split
      · cases h2 : storeTcbIpcStateAndMessage Za sender (.blockedOnReply k (some tid)) none with
        | error e => exact .refl _
        | ok Zb =>
          have hF2 := hF1.trans (storeTcbIpcStateAndMessage_answerReadsKept c Za Zb _ _ _ hs h2)
          cases rid with
          | none => exact .refl _
          | some rid =>
            dsimp only
            cases h3 : SystemState.linkCallerReply sender rid Zb with
            | error e => exact .refl _
            | ok p3 =>
              obtain ⟨⟨⟩, Zc⟩ := p3
              have hF3 := hF2.trans (linkCallerReply_answerReadsKept c Zb Zc sender rid hs h3)
              dsimp only
              cases h4 : storeTcbIpcStateAndMessage Zc tid .ready _ with
              | error e => exact .refl _
              | ok Zd =>
                exact (hF3.trans (storeTcbIpcStateAndMessage_answerReadsKept c Zc Zd _ _ _ ht h4)).trans
                  (linkReplyWaiter_answerReadsKept c Zd sender tid)
      · cases h2 : storeTcbIpcStateAndMessage Za sender .ready none with
        | error e => exact .refl _
        | ok Zb =>
          have hF2 := hF1.trans (storeTcbIpcStateAndMessage_answerReadsKept c Za Zb _ _ _ hs h2)
          dsimp only
          cases h4 : storeTcbIpcStateAndMessage (Zb.updateTcb sender (TCB.inactiveAfterCall true))
              tid .ready _ with
          | error e => exact .refl _
          | ok Zd =>
            exact (hF2.trans (updateTcb_answerReadsKept c sender Zb _ (fun e => absurd e hs))).trans
              (storeTcbIpcStateAndMessage_answerReadsKept c _ Zd _ _ _ ht h4)
    · simp only [↓reduceIte, Bool.false_eq_true]
      cases h2 : storeTcbIpcStateAndMessage Za sender .ready none with
      | error e => exact .refl _
      | ok Zb =>
        have hF2 := hF1.trans (storeTcbIpcStateAndMessage_answerReadsKept c Za Zb _ _ _ hs h2)
        dsimp only
        cases h4 : storeTcbIpcStateAndMessage (wakeThread Zb sender ec).1 tid .ready _ with
        | error e => exact .refl _
        | ok Zd =>
          exact (hF2.trans (wakeThread_answerReadsKept c Zb sender ec hs)).trans
            (storeTcbIpcStateAndMessage_answerReadsKept c _ Zd _ _ _ ht h4)

/-- **The receive body keeps what the stage reads off a thread that is neither
the receiver nor its send queue's head.** -/
theorem endpointReceiveDualOnCore_answerReadsKept (c : SeLe4n.ThreadId) (Z : SystemState) (k : SeLe4n.ObjId)
    (tid : SeLe4n.ThreadId) (rid : Option SeLe4n.ReplyId) (ec : CoreId)
    (hHead : receiveRendezvousSender? Z k ≠ some c) (ht : tid ≠ c) :
    answerReadsKept c Z (endpointReceiveDualOnCore k tid rid ec Z).1 := by
  cases hE : Z.getEndpoint? k with
  | none =>
    unfold endpointReceiveDualOnCore
    rw [hE]
    dsimp only
    split <;> exact .refl _
  | some ep =>
    cases hS : ep.sendQ.head with
    | some s =>
      have hs : s ≠ c := fun e => hHead (by unfold receiveRendezvousSender?; rw [hE]; simp [hS, e])
      exact endpointReceiveDualOnCore_answerReadsKept_of_sender c Z k tid rid ec ep s hE hS hs ht
    | none =>
      unfold endpointReceiveDualOnCore
      rw [hE]
      dsimp only
      rw [hS]
      dsimp only
      cases hC : cleanupPreReceiveDonationMigrated Z tid with
      | error e => exact .refl _
      | ok Zc =>
        have hFC := cleanupPreReceiveDonationMigrated_answerReadsKept c Z Zc tid hC
        dsimp only
        cases hQ : endpointQueueEnqueue k true tid Zc with
        | error e => exact .refl _
        | ok Zq =>
          have hFQ := hFC.trans (endpointQueueEnqueue_answerReadsKept c Zc Zq k true tid hQ)
          dsimp only
          cases hB : storeTcbIpcStateAndMessage Zq tid (.blockedOnReceive k) none with
          | error e => exact .refl _
          | ok Zb =>
            have hFB := hFQ.trans (storeTcbIpcStateAndMessage_answerReadsKept c Zq Zb _ _ _ ht hB)
            dsimp only
            cases hT : Zb.getTcb? tid with
            | none =>
              exact hFB.trans (removeRunnableOnCore_answerReadsKept c Zb tid ec)
            | some rTcb =>
              dsimp only
              split
              · have hFS := hFB.trans (recordReplyStasher_answerReadsKept c Zb (SeLe4n.ReplyId.optCode rid) tid)
                have hT' : (Zb.recordReplyStasher (SeLe4n.ReplyId.optCode rid) tid).getTcb? tid = some rTcb := by
                  rw [recordReplyStasher_getTcb?_inPlace _ _ _ _, hT]
                cases hO : storeObject tid.toObjId (.tcb { rTcb with
                    pendingReceiveReplyCode := SeLe4n.ReplyId.optCode rid })
                    (Zb.recordReplyStasher (SeLe4n.ReplyId.optCode rid) tid) with
                | error e => exact .refl _
                | ok p =>
                  obtain ⟨⟨⟩, Zs⟩ := p
                  exact (hFS.trans (storeObject_answerReadsKept c _ Zs _ _ _
                    ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT')
                    (fun e => absurd e (ne_toObjId ht)) hO)).trans
                    (removeRunnableOnCore_answerReadsKept c Zs tid ec)
              · exact .refl _

namespace answerReadsKept
variable {c : SeLe4n.ThreadId} {Z s : SystemState}

theorem mapValueAt (h : answerReadsKept c Z s) (k : SeLe4n.ObjId) (F : KernelObject → KernelObject)
    (hF : ∀ o, s.objects[k]? = some o → answerReadsOf (some (F o)) = answerReadsOf (some o)) :
    answerReadsKept c Z { s with objects := s.objects.mapValueAt k F } := by
  refine (h.trans (answerReadsKept_of_objects ?_))
  show answerReadsOf ((s.objects.mapValueAt k F)[c.toObjId]?) = _
  simp only [RHTable_getElem?_eq_get?, RHTable.get?_mapValueAt]
  split
  · next hk =>
    have hk' : k = c.toObjId := beq_iff_eq.mp hk
    subst hk'
    cases hg : s.objects.get? c.toObjId with
    | none => rfl
    | some o =>
      simp only [Option.map_some]
      exact hF o (by simpa only [RHTable_getElem?_eq_get?] using hg)
  · rfl

theorem setSlotLinkWords (h : answerReadsKept c Z s) (o : SeLe4n.ObjId) (sl : SeLe4n.Slot) (f : LinkField)
    (x w : Nat) : answerReadsKept c Z (s.setSlotLinkWords o sl f x w) := by
  rw [setSlotLinkWords_eq_modifyObject _ _ _ _ _ _, SystemState.modifyObject_eq_mapValueAt _ _ _]
  exact h.mapValueAt o _ (fun o' _ => by cases o' <;> rfl)

theorem linkAddChild (h : answerReadsKept c Z s) (p q : SlotRef) :
    answerReadsKept c Z (s.linkAddChild p q) := by
  unfold SystemState.linkAddChild
  dsimp only
  split <;> (repeat apply answerReadsKept.setSlotLinkWords) <;> exact h

theorem cdtAddChild (h : answerReadsKept c Z s) (p q : SlotRef) (op : DerivationOp) :
    answerReadsKept c Z (s.cdtAddChild p q op) :=
  answerReadsKept.linkAddChild (s := s.modifyCdt _) h p q

theorem storeObject_cnode {s' : SystemState} (h : answerReadsKept c Z s) (k : SeLe4n.ObjId) (cn0 cn : CNode)
    (hk : s.objects[k]? = some (.cnode cn0)) (hS : storeObject k (.cnode cn) s = .ok ((), s')) :
    answerReadsKept c Z s' :=
  h.trans (storeObject_answerReadsKept c s s' k _ _ hk (by intro; rfl) hS)

theorem storeCNodeWith (h : answerReadsKept c Z s) (k : SeLe4n.ObjId) (f : CNode → CNode) :
    answerReadsKept c Z (s.storeCNodeWith k f) := by
  rcases SystemState.storeCNodeWith_cases s k f with ⟨cn, hk, hS⟩ | e
  · exact h.storeObject_cnode k cn (f cn) hk hS
  · rw [e]; exact h

theorem untypedSourceSetFull (h : answerReadsKept c Z s) (src : CSpaceAddr) (cap : Capability) :
    answerReadsKept c Z (SeLe4n.Kernel.untypedSourceSetFull s src cap) :=
  untypedSourceSetFull_of (P := answerReadsKept c Z) h (fun _ => h.storeCNodeWith _ _)

theorem ipcTransferSingleCap {s' : SystemState} (h : answerReadsKept c Z s)
    (cap : Capability) (src : SlotRef) (dst : CSpaceAddr)
    (hT : SeLe4n.Kernel.ipcTransferSingleCap cap src dst s = .ok ((), s')) : answerReadsKept c Z s' := by
  obtain ⟨_, s2, -, -, -, hIns, rfl⟩ := ipcTransferSingleCap_ok_cases hT
  obtain ⟨cn, hC, -, -, hS⟩ := cspaceInsertSlot_ok_decompose _ _ _ _ hIns
  exact ((h.storeObject_cnode _ cn _ ((SystemState.getCNode?_eq_some_iff _ _ _).mp hC)
    hS).cdtAddChild _ _ _).untypedSourceSetFull _ _

theorem recordUnwrappedBadge (h : answerReadsKept c Z s) (rtcb : TCB) (i : Nat) (b : SeLe4n.Badge) :
    answerReadsKept c Z (SeLe4n.Kernel.recordUnwrappedBadge s rtcb i b) := by
  have hO := recordUnwrappedBadge_objects s rtcb i b
  exact h.trans (answerReadsKept_of_objects (by rw [hO]))

end answerReadsKept

/-- **The capability transfer keeps what the stage reads off every thread.** -/
theorem receiveTransferCaps_answerReadsKept (c : SeLe4n.ThreadId)
    (req : Option (Capability × Array SeLe4n.CPtr))
    (endpointId : Option SeLe4n.ObjId) (target? : Option (TCB × Option CSpaceAddr))
    {Z Z' : SystemState} {r : CapTransferSummary}
    (h : receiveTransferCaps req endpointId target? Z = .ok (r, Z')) : answerReadsKept c Z Z' := by
  have hK : answerReadsKept c Z Z := .refl _
  unfold receiveTransferCaps at h
  rcases req with _ | ⟨root, addrs⟩
  · cases h; exact hK
  · simp only [] at h
    split at h
    · cases h; exact hK
    · rcases target? with _ | ⟨rtcb, slot?⟩
      · cases h; exact hK
      · exact ipcUnwrapCapsLoop_rel (fun a b => answerReadsKept c Z b → answerReadsKept c Z a)
          (fun _ h => h) (fun _ _ _ h1 h2 h => h1 (h2 h)) _ _ rtcb
          (fun s i b h => h.recordUnwrappedBadge rtcb i b) _ _ _ _ _ _ _
          (fun _ _ _ _ _ _ hT h => h.ipcTransferSingleCap _ _ _ hT) h hK

/-- **The capability-carrying receive keeps what the stage reads off a thread
that is neither the receiver nor its send queue's head.** -/
theorem endpointReceiveDualWithCapsOnCore_answerReadsKept (c : SeLe4n.ThreadId) (Z : SystemState)
    (k : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (rid : Option SeLe4n.ReplyId) (ec : CoreId)
    (hHead : receiveRendezvousSender? Z k ≠ some c) (ht : tid ≠ c) :
    answerReadsKept c Z (endpointReceiveDualWithCapsOnCore k tid rid ec Z).1 := by
  have hF := endpointReceiveDualOnCore_answerReadsKept c Z k tid rid ec hHead ht
  unfold endpointReceiveDualWithCapsOnCore
  dsimp only
  cases hR : endpointReceiveDualOnCore k tid rid ec Z with
  | mk Za res =>
    rw [hR] at hF
    cases res with
    | error e => exact hF
    | ok p =>
      obtain ⟨sid, sgi⟩ := p
      dsimp only
      split
      · exact hF
      · cases hT : receiveTransferCaps (receiveCapRequest Z k) (some k) (receiverCapTarget? Z tid) Za with
        | error e => exact hF
        | ok q =>
          obtain ⟨sm, Zb⟩ := q
          exact hF.trans (receiveTransferCaps_answerReadsKept c _ _ _ hT)

theorem answerReadsKept_of_releaseAgree {c : SeLe4n.ThreadId} {X Y : SystemState}
    (h : Y.objectsAgreeOffReleaseLinks X) : answerReadsKept c X Y :=
  answerReadsKept_of_getTcb? (h.getTcb? c)

theorem updateSchedContext_answerReadsKept (c : SeLe4n.ThreadId) (Z : SystemState)
    (scId : SeLe4n.SchedContextId) (f : SchedContext → SchedContext) :
    answerReadsKept c Z (Z.updateSchedContext scId f) := by
  rw [SystemState.updateSchedContext_eq_impl]
  unfold SystemState.updateSchedContextImpl
  split
  · rw [SystemState.modifyObject_eq_mapValueAt _ _ _]
    exact answerReadsKept.mapValueAt (.refl _) _ _ (fun o _ => by cases o <;> rfl)
  · exact .refl _

theorem schedContextReturnLinks_answerReadsKept (c : SeLe4n.ThreadId) (Z : SystemState)
    (vS : SeLe4n.ValidObjId) (tid : SeLe4n.ThreadId) :
    answerReadsKept c Z (schedContextReturnLinks Z vS tid) := by
  rw [schedContextReturnLinks_eq_impl]
  unfold schedContextReturnLinksImpl
  cases Z.getSchedContext? (SeLe4n.SchedContextId.ofObjId vS.val) with
  | none => exact .refl _
  | some _ =>
    cases Z.getTcb? tid with
    | none => exact .refl _
    | some tcb =>
      dsimp only
      have h1 := updateSchedContext_answerReadsKept c Z (SeLe4n.SchedContextId.ofObjId vS.val)
        (fun sc => { sc with boundThreadCode := 0 })
      have h2 := h1.trans (updateTcb_answerReadsKept c tid _
        (fun t => { t with scBindingScCode := 0, scBindingOwnerCode := 0 }) (fun _ _ => rfl))
      refine h2.trans (answerReadsKept_of_objects ?_)
      rw [markKeyChangeParts_objects, markCandidacyGainFor_objects]
      split <;> rfl

theorem schedContextReturnPerform_answerReadsKept (c : SeLe4n.ThreadId) (Z : SystemState)
    (vS : SeLe4n.ValidObjId) (tid : SeLe4n.ThreadId) :
    answerReadsKept c Z (schedContextReturnPerform Z vS tid) := by
  unfold schedContextReturnPerform SchedContextOps.purgeReplenishment
  exact (schedContextReturnLinks_answerReadsKept c Z vS tid).trans
    (answerReadsKept_of_releaseAgree (SystemState.releaseRemoveAnywhere_agree _ _))

/-- **The receive's context return keeps what the stage reads off every thread.** -/
theorem receiveReturnSchedContext_answerReadsKept (c : SeLe4n.ThreadId) (blocks : Bool) (Z : SystemState)
    (tid : SeLe4n.ThreadId) :
    answerReadsKept c Z (receiveReturnSchedContext blocks Z tid) := by
  unfold receiveReturnSchedContext
  cases blocks with
  | false => exact .refl _
  | true =>
    simp only [↓reduceIte]
    cases Z.getTcb? tid with
    | none => exact .refl _
    | some t =>
      dsimp only
      split
      · exact .refl _
      unfold maybeReturnSchedContext
      cases Z.getNotification? _ with
      | none => exact .refl _
      | some ntfn =>
        dsimp only
        cases ntfn.schedContext with
        | none => exact .refl _
        | some s =>
          dsimp only
          split
          · split
            · exact schedContextReturnPerform_answerReadsKept c Z _ tid
            · exact .refl _
          · exact .refl _


section PostReceive

variable (r : SeLe4n.ThreadId) (ρ : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
  (μ : Option IpcMessage → Option IpcMessage) (κ : Nat → Nat)

theorem donationPushFrame?_answer (Z : SystemState) (t : TCB) :
    donationPushFrame? (Z.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) t = donationPushFrame? Z t := by
  unfold donationPushFrame?
  cases t.replyObject with
  | none => rfl
  | some rid => dsimp only; rw [getReply?_answer]

theorem donationPushRefusal?_answer (Z : SystemState) (server : SeLe4n.ThreadId)
    (old? : Option SeLe4n.ReplyId) (pushRid : SeLe4n.ReplyId) :
    donationPushRefusal? (Z.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) server old? pushRid =
      donationPushRefusal? Z server old? pushRid := by
  unfold donationPushRefusal?
  have hT : (lookupTcb (Z.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) server).isNone =
      (lookupTcb Z server).isNone := by
    rw [lookupTcb_answer']; cases lookupTcb Z server <;> rfl
  simp only [getReply?_answer, hT]

theorem storeDonationFramePush_answer (Z : SystemState) (scId : SeLe4n.SchedContextId)
    (pushRid : SeLe4n.ReplyId) (pushReply : Reply) (old? : Option SeLe4n.ReplyId)
    (hP : Z.getReply? pushRid ≠ none) :
    storeDonationFramePush scId pushRid pushReply old? (Z.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) =
      (storeDonationFramePush scId pushRid pushReply old? Z).map
        (·.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) := by
  unfold storeDonationFramePush
  split
  · rfl
  · cases hR : Z.getReply? pushRid with
    | none => exact absurd hR hP
    | some x =>
      have hk := (SystemState.getReply?_eq_some_iff _ _ _).mp hR
      rw [storeObject_answer r ρ μ κ Z _ _ _ hk (storeLeaves_reply hR _) (.inr ⟨rfl, rfl⟩),
        storeObject_eq_of_leaves (storeLeaves_reply hR _)]
      dsimp only [mapStepState]
      cases old? with
      | none => rfl
      | some old =>
        dsimp only
        rw [getReply?_answer]
        split
        · rfl
        · rename_i oldR hO
          rw [storeObject_answer r ρ μ κ _ _ _ _ ((SystemState.getReply?_eq_some_iff _ _ _).mp hO)
              (storeLeaves_reply hO _) (.inr ⟨rfl, rfl⟩)]
          cases storeObject old.toObjId (.reply { oldR with next := some (.frame pushRid) }) _ with
          | error e => rfl
          | ok p => obtain ⟨⟨⟩, Zb⟩ := p; rfl

theorem getReply?_after_schedContext_store (Z : SystemState) (scId : SeLe4n.SchedContextId) (sc0 sc : SchedContext)
    (hS : Z.getSchedContext? scId = some sc0) (rid : SeLe4n.ReplyId) :
    SystemState.getReply? { Z with objects := Z.objects.insert scId.toObjId (.schedContext sc) } rid =
      Z.getReply? rid := by
  have hk := objects_of_getSchedContext? hS
  have e := objects_insert_present Z _ _ (.schedContext sc) hk rid.toObjId
  unfold SystemState.getReply?
  by_cases hq : scId.toObjId = rid.toObjId
  · rw [if_pos (beq_iff_eq.mpr hq)] at e
    have e2 : Z.objects[rid.toObjId]? = some (.schedContext sc0) := hq ▸ hk
    simp only [e, e2]
  · rw [if_neg (fun h => hq (beq_iff_eq.mp h))] at e
    simp only [e]

theorem donateSchedContext_answer (Z : SystemState) (client server : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) :
    donateSchedContext (Z.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) client server scId =
      (donateSchedContext Z client server scId).map (·.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) := by
  unfold donateSchedContext
  rw [getSchedContext?_answer]
  cases hS : Z.getSchedContext? scId with
  | none => rfl
  | some sc =>
    dsimp only
    split
    · rfl
    · rw [lookupTcb_answer']
      cases hL : lookupTcb Z client with
      | none => rfl
      | some ct =>
        dsimp only [Option.map]
        rw [donationPushFrame?_answer]
        have hD : donationPushFrame? Z (if r = client then TCB.withAnswerSlots ρ μ id κ ct else ct) =
            donationPushFrame? Z ct := by split <;> rfl
        rw [hD]
        cases hP : donationPushFrame? Z ct with
        | error e => rfl
        | ok q =>
          obtain ⟨pushRid, pushReply⟩ := q
          obtain ⟨-, hR, -⟩ := donationPushFrame?_ok Z ct pushRid pushReply hP
          dsimp only
          rw [donationPushRefusal?_answer]
          cases donationPushRefusal? Z server sc.scReply pushRid
          case some => rfl
          dsimp only
          rw [storeObject_answer r ρ μ κ Z _ _ _ (objects_of_getSchedContext? hS)
              (storeLeaves_schedContext hS _) (.inr ⟨rfl, rfl⟩),
            storeObject_eq_of_leaves (storeLeaves_schedContext hS _)]
          dsimp only [mapStepState]
          rw [storeDonationFramePush_answer r ρ μ κ _ scId pushRid pushReply sc.scReply
            (by rw [getReply?_after_schedContext_store Z scId sc _ hS, hR]; simp)]
          cases hF : storeDonationFramePush scId pushRid pushReply sc.scReply _ with
          | error e => rfl
          | ok Zb =>
            dsimp only [Except.map]
            rw [lookupTcb_answer']
            cases hL2 : lookupTcb Zb client with
            | none => rfl
            | some ct2 =>
              dsimp only [Option.map]
              have h1 := storeObject_tcb_answer r ρ μ κ Zb client ct2
                (fun y => { y with scBindingScCode := 0, scBindingOwnerCode := 0 })
                (getTcb?_of_lookupTcb _ _ _ hL2) (fun _ _ => rfl)
              simp only [] at h1
              rw [h1]
              cases hC : storeObject client.toObjId _ Zb with
              | error e => rfl
              | ok p =>
                obtain ⟨⟨⟩, Zc⟩ := p
                dsimp only [mapStepState]
                rw [lookupTcb_answer']
                cases hL3 : lookupTcb Zc server with
                | none => rfl
                | some st3 =>
                  dsimp only [Option.map]
                  have h2 := storeObject_tcb_answer r ρ μ κ Zc server st3
                    (fun y => { y with
                      scBindingScCode := SeLe4n.Kernel.SchedContextBinding.scCode (.donated scId client),
                      scBindingOwnerCode := SeLe4n.Kernel.SchedContextBinding.ownerCode (.donated scId client) })
                    (getTcb?_of_lookupTcb _ _ _ hL3) (fun _ _ => rfl)
                  simp only [] at h2
                  rw [h2]
                  cases storeObject server.toObjId _ Zc with
                  | error e => rfl
                  | ok p =>
                    obtain ⟨⟨⟩, Zd⟩ := p
                    dsimp only [mapStepState, Except.map]
                    rw [markKeyChangeFrom_answer, markKeyChangeFrom_answer]

theorem callDonationSchedContext?_answer (Z : SystemState) (caller receiver : SeLe4n.ThreadId) :
    callDonationSchedContext? (Z.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) caller receiver =
      callDonationSchedContext? Z caller receiver := by
  unfold callDonationSchedContext?
  rw [lookupTcb_answer']
  cases lookupTcb Z receiver with
  | none => rfl
  | some rt =>
    dsimp only [Option.map]
    have hB : (if r = receiver then TCB.withAnswerSlots ρ μ id κ rt else rt).schedContextBinding =
        rt.schedContextBinding := by split <;> rfl
    rw [hB]
    cases rt.schedContextBinding with
    | unbound =>
      dsimp only
      rw [lookupTcb_answer']
      cases lookupTcb Z caller with
      | none => rfl
      | some ct => dsimp only [Option.map]; split <;> rfl
    | _ => rfl

theorem applyCallDonation_answer (Z : SystemState) (cV rV : SeLe4n.ValidThreadId) :
    applyCallDonation (Z.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) cV rV =
      (applyCallDonation Z cV rV).map (·.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) := by
  unfold applyCallDonation
  dsimp only
  rw [lookupTcb_answer']
  cases lookupTcb Z rV.val with
  | none => rfl
  | some rt =>
    dsimp only [Option.map]
    have hB : (if r = rV.val then TCB.withAnswerSlots ρ μ id κ rt else rt).schedContextBinding =
        rt.schedContextBinding := by split <;> rfl
    rw [hB]
    cases rt.schedContextBinding with
    | unbound =>
      dsimp only
      rw [lookupTcb_answer']
      cases lookupTcb Z cV.val with
      | none => rfl
      | some ct =>
        dsimp only [Option.map]
        have hC : (if r = cV.val then TCB.withAnswerSlots ρ μ id κ ct else ct).schedContextBinding =
            ct.schedContextBinding := by split <;> rfl
        rw [hC]
        cases ct.schedContextBinding.scId? with
        | none => rfl
        | some scId =>
          dsimp only
          rw [donateSchedContextValid_eq, donateSchedContextValid_eq,
            donateSchedContext_answer r ρ μ κ Z _ _ scId]
          cases donateSchedContext Z cV.val rV.val scId <;> rfl
    | _ => rfl

theorem applyRendezvousCallDonation_answer (Z : SystemState) (receiver donor : SeLe4n.ThreadId) :
    applyRendezvousCallDonation (Z.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) receiver donor =
      (applyRendezvousCallDonation Z receiver donor).map (·.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) := by
  unfold applyRendezvousCallDonation
  split
  · rename_i dV rV _ _
    unfold applyCallDonationOnCore
    rw [applyCallDonation_answer r ρ μ κ Z dV rV, callDonationSchedContext?_answer,
      determineTargetCore_answer, determineTargetCore_answer]
    cases applyCallDonation Z dV rV with
    | error e => rfl
    | ok Za =>
      dsimp only [Except.map]
      cases callDonationSchedContext? Z dV.val rV.val with
      | none => rfl
      | some scId => dsimp only; rw [migrateSchedContextReplenishment_mapTcbInPlace]
  · rfl


theorem replyRecvHolderDeschedule_answer (Z : SystemState) (tid holder : SeLe4n.ThreadId) :
    replyRecvHolderDeschedule tid holder (Z.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) =
      (replyRecvHolderDeschedule tid holder Z).mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ) := by
  unfold replyRecvHolderDeschedule
  split
  · rfl
  · unfold descheduleAtPlacement descheduleAt
    rw [placedCoreOf?_answer]
    cases placedCoreOf? Z holder with
    | none => rfl
    | some k => exact removeRunnableOnCore_answer r ρ μ id κ Z holder k

/-- **The post-receive donation commutes with the answer.** -/
theorem replyRecvPostReceiveDonation_answer (tid rs nt : SeLe4n.ThreadId) (ec : CoreId)
    (ret? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (Z : SystemState) :
    replyRecvPostReceiveDonation tid rs nt ec ret? (Z.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) =
      (replyRecvPostReceiveDonation tid rs nt ec ret? Z).map
        (fun p => (p.1, p.2.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ))) := by
  unfold replyRecvPostReceiveDonation
  rw [rendezvousDequeuedCall_answer]
  cases ret? with
  | none =>
    dsimp only
    split
    · rw [applyRendezvousCallDonation_answer r ρ μ κ Z tid nt]
      cases hA : applyRendezvousCallDonation Z tid nt with
      | error e => rfl
      | ok Za =>
        dsimp only [Except.map]
        rw [propagatePipChainCrossCore_answer r ρ μ id κ Za rs ec]
    · dsimp only [Except.map]
      rw [propagatePipChainCrossCore_answer r ρ μ id κ Z rs ec]
  | some p =>
    obtain ⟨scId, holder⟩ := p
    dsimp only
    split
    · rw [replyRecvHolderDeschedule_answer, applyRendezvousCallDonation_answer r ρ μ κ _ tid nt
        ]
      cases hA : applyRendezvousCallDonation (replyRecvHolderDeschedule tid holder Z) tid nt with
      | error e => rfl
      | ok Za =>
        dsimp only [Except.map]
        rw [propagatePipChainCrossCore_answer r ρ μ id κ Za rs ec
          ]
    · dsimp only [Except.map]
      have hD : descheduleAtPlacement (Z.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) holder =
          (descheduleAtPlacement Z holder).mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ) := by
        unfold descheduleAtPlacement descheduleAt
        rw [placedCoreOf?_answer]
        cases placedCoreOf? Z holder with
        | none => rfl
        | some k => exact removeRunnableOnCore_answer r ρ μ id κ Z holder k
      rw [hD, propagatePipChainCrossCore_answer r ρ μ id κ _ rs ec]

end PostReceive
section PostReceiveFrame

theorem updatePipBoostOnCore_answerReadsKept (c : SeLe4n.ThreadId) (s : SystemState) (k : CoreId)
    (t : SeLe4n.ThreadId) :
    answerReadsKept c s (PriorityInheritance.updatePipBoostOnCore s k t) := by
  rw [PriorityInheritance.updatePipBoostOnCore_eq_impl]
  unfold PriorityInheritance.updatePipBoostOnCoreImpl
  split
  · dsimp only
    split
    · exact .refl _
    · have h1 := updateTcb_answerReadsKept c t s
        (fun x => { x with pipBoostCode := PriorityInheritance.computeMaxWaiterCode s t }) (fun _ _ => rfl)
      rw [answerReadsKept_iff_objects, markKeyChangeParts_objects, ← answerReadsKept_iff_objects]
      split
      · exact h1.trans (answerReadsKept_of_agreeOffRunLinks
          (SystemState.runRequeueOnCore_objectsAgreeOffRunLinks _ _ _ _))
      · exact h1
  · exact .refl _

theorem propagatePipChainCrossCore_answerReadsKept (c : SeLe4n.ThreadId) (s : SystemState) (t : SeLe4n.ThreadId)
    (ec : CoreId) :
    answerReadsKept c s (PriorityInheritance.propagatePipChainCrossCore s t ec).1 := by
  rw [PriorityInheritance.propagatePipChainCrossCore_eq_walks]
  dsimp only
  generalize s.objects.size = fuel
  induction fuel generalizing s t with
  | zero => exact .refl _
  | succ n ih =>
    unfold PriorityInheritance.propagatePipChainStateWalk
    split
    · exact (updatePipBoostOnCore_answerReadsKept c s _ t).trans
        (ih _ _)
    · exact updatePipBoostOnCore_answerReadsKept c s _ t

theorem descheduleAtPlacement_answerReadsKept (c : SeLe4n.ThreadId) (Z : SystemState) (t : SeLe4n.ThreadId) :
    answerReadsKept c Z (descheduleAtPlacement Z t) := by
  unfold descheduleAtPlacement descheduleAt
  cases placedCoreOf? Z t with
  | none => exact .refl _
  | some k => exact removeRunnableOnCore_answerReadsKept c Z t k

theorem replyRecvHolderDeschedule_answerReadsKept (c tid holder : SeLe4n.ThreadId) (Z : SystemState) :
    answerReadsKept c Z (replyRecvHolderDeschedule tid holder Z) := by
  unfold replyRecvHolderDeschedule
  split
  · exact .refl _
  · exact descheduleAtPlacement_answerReadsKept c Z holder

theorem storeDonationFramePush_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState)
    (scId : SeLe4n.SchedContextId) (pushRid : SeLe4n.ReplyId) (pushReply : Reply) (old? : Option SeLe4n.ReplyId)
    (hP : Z.getReply? pushRid ≠ none)
    (h : storeDonationFramePush scId pushRid pushReply old? Z = .ok Z') : answerReadsKept c Z Z' := by
  unfold storeDonationFramePush at h
  split at h
  · cases h
  · cases hR : Z.getReply? pushRid with
    | none => exact absurd hR hP
    | some x =>
      have hk := (SystemState.getReply?_eq_some_iff _ _ _).mp hR
      rw [storeObject_eq_of_leaves (storeLeaves_reply hR _)] at h
      have hF1 := fun (y : Reply) => insert_answerReadsKept c Z pushRid.toObjId _ (.reply y) hk (fun _ => rfl)
      dsimp only at h
      cases old? with
      | none => cases h; exact hF1 _
      | some old =>
        dsimp only at h
        split at h
        · cases h
        · rename_i oldR hO
          cases hS : storeObject old.toObjId (.reply { oldR with next := some (.frame pushRid) }) _ with
          | error e => rw [hS] at h; cases h
          | ok p =>
            obtain ⟨⟨⟩, Zb⟩ := p
            rw [hS] at h; cases h
            exact (hF1 _).trans (storeObject_answerReadsKept c _ _ _ _ _
              ((SystemState.getReply?_eq_some_iff _ _ _).mp hO) (by intro; rfl) hS)

theorem donateSchedContext_answerReadsKept (c : SeLe4n.ThreadId) (Z Z' : SystemState)
    (client server : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId)
    (h : donateSchedContext Z client server scId = .ok Z') : answerReadsKept c Z Z' := by
  unfold donateSchedContext at h
  cases hS : Z.getSchedContext? scId with
  | none => rw [hS] at h; cases h
  | some sc =>
    rw [hS] at h
    dsimp only at h
    split at h
    · cases h
    · cases hL : lookupTcb Z client with
      | none => rw [hL] at h; cases h
      | some ct =>
        rw [hL] at h
        dsimp only at h
        cases hP : donationPushFrame? Z ct with
        | error e => rw [hP] at h; cases h
        | ok q =>
          obtain ⟨pushRid, pushReply⟩ := q
          obtain ⟨-, hR, -⟩ := donationPushFrame?_ok Z ct pushRid pushReply hP
          rw [hP] at h
          dsimp only at h
          cases hAd : donationPushRefusal? Z server sc.scReply pushRid
          case some => rw [hAd] at h; cases h
          rw [hAd] at h
          dsimp only at h
          rw [storeObject_eq_of_leaves (storeLeaves_schedContext hS _)] at h
          have hF1 := fun (y : SchedContext) => insert_answerReadsKept c Z _ _ (.schedContext y)
            (objects_of_getSchedContext? hS) (fun _ => rfl)
          dsimp only at h
          cases hF : storeDonationFramePush scId pushRid pushReply sc.scReply _ with
          | error e => rw [hF] at h; cases h
          | ok Zb =>
            rw [hF] at h
            have hPr : ∀ y : SchedContext, SystemState.getReply?
                { Z with objects := (Z.objects.insert scId.toObjId (.schedContext y)) } pushRid ≠ none := by
              intro y; rw [getReply?_after_schedContext_store Z scId sc _ hS, hR]; simp
            have hF2 := (hF1 _).trans (storeDonationFramePush_answerReadsKept c _ _ scId pushRid pushReply
              sc.scReply (hPr _) hF)
            dsimp only at h
            cases hL2 : lookupTcb Zb client with
            | none => rw [hL2] at h; cases h
            | some ct2 =>
              rw [hL2] at h
              dsimp only at h
              cases hC : storeObject client.toObjId _ Zb with
              | error e => rw [hC] at h; cases h
              | ok p =>
                obtain ⟨⟨⟩, Zc⟩ := p
                rw [hC] at h
                have hF3 := hF2.trans (tcbStore_answerReadsKept c _ _ _ _ _ hL2 (by rfl) hC)
                dsimp only at h
                cases hL3 : lookupTcb Zc server with
                | none => rw [hL3] at h; cases h
                | some st3 =>
                  rw [hL3] at h
                  dsimp only at h
                  cases hC3 : storeObject server.toObjId _ Zc with
                  | error e => rw [hC3] at h; cases h
                  | ok p =>
                    obtain ⟨⟨⟩, Zd⟩ := p
                    rw [hC3] at h
                    cases h
                    refine hF3.trans ((tcbStore_answerReadsKept c _ _ _ _ _ hL3 (by rfl) hC3).trans ?_)
                    apply answerReadsKept_of_objects
                    rw [markKeyChangeFrom_objects, markKeyChangeFrom_objects]

theorem applyRendezvousCallDonation_answerReadsKept (c : SeLe4n.ThreadId) (Z : SystemState)
    (receiver donor : SeLe4n.ThreadId) (Z' : SystemState)
    (h : applyRendezvousCallDonation Z receiver donor = .ok Z') : answerReadsKept c Z Z' := by
  have hA : ∀ cV rV Za, applyCallDonation Z cV rV = .ok Za → answerReadsKept c Z Za := by
    intro cV rV Za h
    unfold applyCallDonation at h
    dsimp only at h
    split at h
    · cases h; exact .refl _
    · split at h
      · split at h
        · cases h; exact .refl _
        · split at h
          · split at h
            · cases h
            · rename_i hD; cases h
              exact donateSchedContext_answerReadsKept c _ _ _ _ _ hD
          · cases h; exact .refl _
      all_goals (cases h; exact .refl _)
  unfold applyRendezvousCallDonation applyCallDonationOnCore at h
  split at h
  · split at h
    · cases h
    · rename_i Za hAD
      split at h <;> cases h
      · exact (hA _ _ _ hAD).trans (migrateSchedContextReplenishment_answerReadsKept c _ _ _ _)
      · exact hA _ _ _ hAD
  · cases h

end PostReceiveFrame

section Tail

theorem replyRecvPostReceiveDonation_answerReadsKept (c tid rs nt : SeLe4n.ThreadId) (ec : CoreId)
    (ret? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (Z Z' : SystemState)
    (h : replyRecvPostReceiveDonation tid rs nt ec ret? Z = .ok ((), Z')) :
    answerReadsKept c Z Z' := by
  unfold replyRecvPostReceiveDonation at h
  cases ret? with
  | none =>
    dsimp only at h
    split at h
    · cases hA : applyRendezvousCallDonation Z tid nt with
      | error e => rw [hA] at h; cases h
      | ok Za =>
        rw [hA] at h; cases h
        exact (applyRendezvousCallDonation_answerReadsKept c _ _ _ _ hA).trans
            (propagatePipChainCrossCore_answerReadsKept c _ _ _)
    · cases h
      exact propagatePipChainCrossCore_answerReadsKept c _ _ _
  | some p =>
    obtain ⟨scId, holder⟩ := p
    dsimp only at h
    split at h
    · cases hA : applyRendezvousCallDonation (replyRecvHolderDeschedule tid holder Z) tid nt with
      | error e => rw [hA] at h; cases h
      | ok Za =>
        rw [hA] at h; cases h
        exact ((replyRecvHolderDeschedule_answerReadsKept c tid holder Z).trans
            (applyRendezvousCallDonation_answerReadsKept c _ _ _ _ hA)).trans
            (propagatePipChainCrossCore_answerReadsKept c _ _ _)
    · cases h
      exact (descheduleAtPlacement_answerReadsKept c Z holder).trans
          (propagatePipChainCrossCore_answerReadsKept c _ _ _)

theorem applyReceiveLegPipHandoff_answer (r : SeLe4n.ThreadId) (ρ : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
    (μ : Option IpcMessage → Option IpcMessage) (κ : Nat → Nat) (Z : SystemState)
    (receiver dequeued walked : SeLe4n.ThreadId) (ec : CoreId) :
    applyReceiveLegPipHandoff (Z.mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ)) receiver dequeued walked ec =
      (applyReceiveLegPipHandoff Z receiver dequeued walked ec).mapTcbInPlace r (TCB.withAnswerSlots ρ μ id κ) := by
  unfold applyReceiveLegPipHandoff applyReceiverPipHandoff
  rw [rendezvousDequeuedCall_answer]
  split
  · rfl
  · split
    · exact propagatePipChainCrossCore_answer r ρ μ id κ Z receiver ec
    · rfl

theorem applyReceiveLegPipHandoff_answerReadsKept (c : SeLe4n.ThreadId) (Z : SystemState)
    (receiver dequeued walked : SeLe4n.ThreadId) (ec : CoreId) :
    answerReadsKept c Z (applyReceiveLegPipHandoff Z receiver dequeued walked ec) := by
  unfold applyReceiveLegPipHandoff applyReceiverPipHandoff
  split
  · exact .refl _
  · split
    · exact propagatePipChainCrossCore_answerReadsKept c Z receiver ec
    · exact .refl _

end Tail

end SeLe4n.Kernel
