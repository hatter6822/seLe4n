-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.State

/-!
# The reply-waiter queues (WS-ZA ZA4.6)

A thread reply-blocked on a server (`TCB.blockingServer?`) is linked into that
server's queue of reply waiters through its own `replyWaiterPrev` /
`replyWaiterNext` links; the server holds the queue's head and its length
(`replyWaitersHead`, `replyWaitersCount`).  Priority inheritance reads the
maximum priority of a server's waiters from this queue, so it never scans the
object store for them.

The queues read five fields of a TCB, its **reply view** (`TCB.replyView`), and
nothing else.  The invariant is stated over the store's views
(`SystemState.replyViews`), so a transition that keeps every view keeps it
(`replyWaitersConsistent.of_views`), and the transitions that change views are
proven over views alone.

`replyWaitersConsistent`: every server's queue is a list of distinct threads,
linked both ways from its head, as long as its count says, whose members are
exactly the threads reply-blocked on that server; a thread reply-blocked on a
server names a live thread; a thread blocked on no server holds no
reply-waiter links; and no thread is reply-blocked on itself.
-/

namespace SeLe4n.Model

open SeLe4n

/-- What the reply-waiter queues read of one TCB: the server it is
reply-blocked on, its two links (as codes), and its own queue's head (as a
code) and length. -/
structure ReplyView where
  server : Option ThreadId
  prevCode : Nat
  nextCode : Nat
  headCode : Nat
  count : Nat
  deriving DecidableEq, Repr

/-- A TCB's reply view. -/
@[inline] def TCB.replyView (t : TCB) : ReplyView :=
  ⟨t.blockingServer?, t.replyWaiterPrevCode, t.replyWaiterNextCode,
    t.replyWaitersHeadCode, t.replyWaitersCount⟩

/-- What the reply-waiter queues read of one object slot. -/
def objReplyView : Option KernelObject → Option ReplyView
  | some (.tcb t) => some t.replyView
  | _ => none

@[simp] theorem objReplyView_tcb (t : TCB) : objReplyView (some (.tcb t)) = some t.replyView := rfl

/-- The reply view of every slot of the store: none for an empty slot or a
non-TCB object, so the slot is read kind-agnostically. -/
def SystemState.replyViews (st : SystemState) (k : ObjId) : Option ReplyView :=
  objReplyView (st.getObject? k)

/-- The views of a store, as a function of slots. -/
abbrev ReplyViews := ObjId → Option ReplyView

namespace ReplyViews

/-- `w` is reply-blocked on `s`. -/
def waiterOf (V : ReplyViews) (w s : ThreadId) : Prop :=
  ∃ v, V w.toObjId = some v ∧ v.server = some s

/-- `l` is the reply-waiter queue that starts at `cur`, its first thread naming
`prev` as its predecessor and its last thread having no successor. -/
def chain (V : ReplyViews) : Option ThreadId → Option ThreadId → List ThreadId → Prop
  | _, cur, [] => cur = none
  | prev, cur, w :: l => cur = some w ∧ ∃ v, V w.toObjId = some v ∧
      ThreadId.ofOptCode v.prevCode = prev ∧ chain V (some w) (ThreadId.ofOptCode v.nextCode) l

/-- `l` is server `s`'s queue, `vs` being `s`'s view. -/
def queue (V : ReplyViews) (s : ThreadId) (vs : ReplyView) (l : List ThreadId) : Prop :=
  V.chain none (ThreadId.ofOptCode vs.headCode) l ∧ l.length = vs.count ∧ l.Nodup ∧
  ∀ w, w ∈ l ↔ V.waiterOf w s

/-- The queues are consistent (module docstring). -/
def consistent (V : ReplyViews) : Prop :=
  (∀ (s : ThreadId) (vs : ReplyView), V s.toObjId = some vs → ∃ l, V.queue s vs l) ∧
  (∀ (w : ThreadId) (vw : ReplyView) (s : ThreadId), V w.toObjId = some vw →
    vw.server = some s → ∃ vs, V s.toObjId = some vs) ∧
  (∀ (w : ThreadId) (vw : ReplyView), V w.toObjId = some vw → vw.server = none →
    vw.prevCode = 0 ∧ vw.nextCode = 0) ∧
  (∀ (w : ThreadId) (vw : ReplyView), V w.toObjId = some vw → vw.server ≠ some w)

/-- **A queue that starts nowhere is empty.** -/
theorem chain_none {V : ReplyViews} {l : List ThreadId} {p : Option ThreadId}
    (h : V.chain p none l) : l = [] := by
  cases l with
  | nil => rfl
  | cons _ _ => obtain ⟨e, -⟩ := h; cases e

end ReplyViews

/-- WS-ZA ZA4.6: **the reply-waiter queues are consistent** (module docstring). -/
def SystemState.replyWaitersConsistent (st : SystemState) : Prop :=
  ReplyViews.consistent st.replyViews

/-- A step that keeps every slot's reply view keeps the queues consistent. -/
theorem SystemState.replyWaitersConsistent.of_views {st st' : SystemState}
    (h : st'.replyViews = st.replyViews) (hc : st.replyWaitersConsistent) :
    st'.replyWaitersConsistent := by
  unfold replyWaitersConsistent; rw [h]; exact hc

/-- **The queues stay consistent when idle views are dropped**: a store whose
every slot keeps its view, or loses a view that waits on no server and heads no
queue, keeps the queues consistent.  No queue can contain a dropped view (each
member waits on its server), and no waiter can name a dropped view as its server
(that server's queue is empty).  What the retire of a quiescent thread does. -/
theorem ReplyViews.consistent_of_erased {V V' : ReplyViews}
    (h : ∀ k, V' k = V k ∨ (V' k = none ∧ ∃ v, V k = some v ∧ v.server = none ∧ v.headCode = 0))
    (hc : V.consistent) : V'.consistent := by
  have hSome : ∀ k v, V' k = some v → V k = some v := fun k v hv => by
    rcases h k with e | ⟨hn, -⟩
    · rw [← e]; exact hv
    · rw [hn] at hv; cases hv
  have hWait : ∀ w s, V'.waiterOf w s ↔ V.waiterOf w s := fun w s => by
    refine ⟨fun ⟨v, hv, hs⟩ => ⟨v, hSome _ _ hv, hs⟩, fun ⟨v, hv, hs⟩ => ?_⟩
    rcases h w.toObjId with e | ⟨-, v', hv', hn, -⟩
    · exact ⟨v, e ▸ hv, hs⟩
    · rw [hv] at hv'; cases hv'; rw [hn] at hs; cases hs
  have hChain : ∀ (l : List ThreadId) (p c : Option ThreadId), V.chain p c l →
      (∀ w ∈ l, V' w.toObjId = V w.toObjId) → V'.chain p c l := by
    intro l
    induction l with
    | nil => intro p c hc' _; exact hc'
    | cons w l ih =>
      intro p c hc' hm
      obtain ⟨hcur, v, hv, hp, hrest⟩ := hc'
      exact ⟨hcur, v, (hm w (List.mem_cons_self ..)).trans hv, hp,
        ih _ _ hrest (fun u hu => hm u (List.mem_cons_of_mem _ hu))⟩
  refine ⟨fun s vs hs => ?_, fun w vw s hw hs => ?_, fun w vw hw hn => ?_, fun w vw hw => ?_⟩
  · obtain ⟨l, hCh, hLen, hNd, hMem⟩ := hc.1 s vs (hSome _ _ hs)
    refine ⟨l, hChain l _ _ hCh (fun w hw => ?_), hLen, hNd, fun w => (hMem w).trans (hWait w s).symm⟩
    obtain ⟨v, hv, hsv⟩ := (hMem w).mp hw
    rcases h w.toObjId with e | ⟨-, v', hv', hn, -⟩
    · exact e
    · rw [hv] at hv'; cases hv'; rw [hn] at hsv; cases hsv
  · obtain ⟨vs, hvs⟩ := hc.2.1 w vw s (hSome _ _ hw) hs
    rcases h s.toObjId with e | ⟨-, v0, hv0, -, hh⟩
    · exact ⟨vs, e.trans hvs⟩
    · exfalso
      rw [hvs] at hv0; cases hv0
      obtain ⟨l, hCh, -, -, hMem⟩ := hc.1 s vs hvs
      have hl : l = [] := by
        cases l with
        | nil => rfl
        | cons u l => rw [hh] at hCh; exact absurd hCh.1 (by simp [ThreadId.ofOptCode])
      subst hl
      exact absurd ((hMem w).mpr ⟨vw, hSome _ _ hw, hs⟩) (List.not_mem_nil)
  · exact hc.2.2.1 w vw (hSome _ _ hw) hn
  · exact hc.2.2.2 w vw (hSome _ _ hw)

/-- The store-level form of `ReplyViews.consistent_of_erased`. -/
theorem SystemState.replyWaitersConsistent.of_views_erased {st st' : SystemState}
    (h : ∀ k, st'.replyViews k = st.replyViews k ∨
      (st'.replyViews k = none ∧ ∃ v, st.replyViews k = some v ∧ v.server = none ∧ v.headCode = 0))
    (hc : st.replyWaitersConsistent) : st'.replyWaitersConsistent :=
  ReplyViews.consistent_of_erased h hc

/-- A TCB at a slot gives that slot its view. -/
theorem SystemState.replyViews_of_tcb {st : SystemState} {k : ObjId} {t : TCB}
    (h : st.objects[k]? = some (.tcb t)) : st.replyViews k = some t.replyView := by
  unfold replyViews getObject?; rw [h]; rfl

/-- A view at a slot is the view of a TCB there. -/
theorem SystemState.tcb_of_replyViews {st : SystemState} {k : ObjId} {v : ReplyView}
    (h : st.replyViews k = some v) : ∃ t, st.objects[k]? = some (.tcb t) ∧ t.replyView = v := by
  unfold replyViews getObject? at h
  cases hO : st.objects[k]? with
  | none => rw [hO] at h; cases h
  | some o =>
    rw [hO] at h
    cases o <;> simp only [objReplyView, Option.some.injEq, reduceCtorEq] at h
    exact ⟨_, rfl, h⟩

/-- No thread waiting on a reply and no queue: every view is unlinked. -/
def ReplyView.idle : ReplyView := ⟨none, 0, 0, 0, 0⟩

/-- **A store in which every thread is unlinked has consistent queues** (each
one empty).  What the boot store and the test witnesses satisfy. -/
theorem SystemState.replyWaitersConsistent_of_idle {st : SystemState}
    (h : ∀ k v, st.replyViews k = some v → v = ReplyView.idle) : st.replyWaitersConsistent := by
  refine ⟨fun s vs hs => ⟨[], ?_, ?_, List.nodup_nil, fun w => ?_⟩, fun w vw s hw hs => ?_,
    fun w vw hw _ => ?_, fun w vw hw hs => ?_⟩
  · rw [h _ _ hs]; rfl
  · rw [h _ _ hs]; rfl
  · refine ⟨fun hm => absurd hm (List.not_mem_nil), fun ⟨v, hv, hsv⟩ => ?_⟩
    rw [h _ _ hv] at hsv; cases hsv
  · rw [h _ _ hw] at hs; cases hs
  · rw [h _ _ hw]; exact ⟨rfl, rfl⟩
  · rw [h _ _ hw] at hs; cases hs

/-- The threads reached from `cur` along successor links, at most `fuel` of them. -/
def SystemState.replyWaitersWalk (st : SystemState) : Nat → Option ThreadId → List ThreadId
  | 0, _ => []
  | _ + 1, none => []
  | n + 1, some w => w :: SystemState.replyWaitersWalk st n ((st.getTcb? w).bind TCB.replyWaiterNext)

/-- A queue is what the walk of its length reads from its start. -/
theorem SystemState.replyWaitersWalk_of_chain {st : SystemState} :
    ∀ {l : List ThreadId} {prev cur : Option ThreadId}, ReplyViews.chain st.replyViews prev cur l →
      st.replyWaitersWalk l.length cur = l
  | [], _, _, _ => rfl
  | w :: l, prev, cur, h => by
    obtain ⟨hc, v, hV, -, hRest⟩ := h
    subst hc
    obtain ⟨tw, hT, rfl⟩ := tcb_of_replyViews hV
    have hG : st.getTcb? w = some tw := (st.getTcb?_eq_some_iff w tw).mpr hT
    simp only [List.length_cons, replyWaitersWalk, hG, Option.bind_some]
    exact congrArg (w :: ·) (replyWaitersWalk_of_chain hRest)

/-- The threads reply-blocked on `s`, read from `s`'s queue: the waiters
priority inheritance takes the maximum of.  Under `replyWaitersConsistent` they
are exactly the threads reply-blocked on `s` (`mem_replyWaitersOf`), each once
(`replyWaitersOf_nodup`). -/
def SystemState.replyWaitersOf (st : SystemState) (s : ThreadId) : List ThreadId :=
  match st.getTcb? s with
  | some ts => st.replyWaitersWalk ts.replyWaitersCount ts.replyWaitersHead
  | none => []

/-- A live server's waiter list is its queue. -/
theorem SystemState.replyWaitersOf_eq_queue {st : SystemState} {s : ThreadId} {ts : TCB}
    {l : List ThreadId} (hT : st.objects[s.toObjId]? = some (.tcb ts))
    (hQ : ReplyViews.queue st.replyViews s ts.replyView l) : st.replyWaitersOf s = l := by
  have hG : st.getTcb? s = some ts := (st.getTcb?_eq_some_iff s ts).mpr hT
  unfold replyWaitersOf; rw [hG]; dsimp only
  have := replyWaitersWalk_of_chain hQ.1
  rw [hQ.2.1] at this; exact this

/-- WS-ZA ZA4.6: **the queue holds exactly the waiters.** -/
theorem SystemState.mem_replyWaitersOf {st : SystemState} (h : st.replyWaitersConsistent)
    {s w : ThreadId} : w ∈ st.replyWaitersOf s ↔ ReplyViews.waiterOf st.replyViews w s := by
  cases hG : st.getTcb? s with
  | some ts =>
    have hT := (st.getTcb?_eq_some_iff s ts).mp hG
    obtain ⟨l, hQ⟩ := h.1 s ts.replyView (replyViews_of_tcb hT)
    rw [replyWaitersOf_eq_queue hT hQ]; exact hQ.2.2.2 w
  | none =>
    unfold replyWaitersOf; rw [hG]
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨vw, hW, hB⟩
    obtain ⟨vs, hS⟩ := h.2.1 w vw s hW hB
    obtain ⟨ts, hT, -⟩ := tcb_of_replyViews hS
    rw [(st.getTcb?_eq_some_iff s ts).mpr hT] at hG; cases hG

/-- Each waiter is in the list once. -/
theorem SystemState.replyWaitersOf_nodup {st : SystemState} (h : st.replyWaitersConsistent)
    (s : ThreadId) : (st.replyWaitersOf s).Nodup := by
  cases hG : st.getTcb? s with
  | some ts =>
    have hT := (st.getTcb?_eq_some_iff s ts).mp hG
    obtain ⟨l, hQ⟩ := h.1 s ts.replyView (replyViews_of_tcb hT)
    rw [replyWaitersOf_eq_queue hT hQ]; exact hQ.2.2.1
  | none => unfold replyWaitersOf; rw [hG]; exact List.nodup_nil

/-- `waiterOf` over a store's views is a TCB reply-blocked on `s`. -/
theorem SystemState.waiterOf_iff {st : SystemState} {w s : ThreadId} :
    ReplyViews.waiterOf st.replyViews w s ↔
      ∃ tw, st.objects[w.toObjId]? = some (.tcb tw) ∧ tw.blockingServer? = some s := by
  constructor
  · rintro ⟨v, hV, hB⟩
    obtain ⟨tw, hT, rfl⟩ := tcb_of_replyViews hV
    exact ⟨tw, hT, hB⟩
  · rintro ⟨tw, hT, hB⟩
    exact ⟨_, replyViews_of_tcb hT, hB⟩

/-- A thread's TCB read through its view. -/
theorem SystemState.getTcb?_map_replyView (st : SystemState) (w : ThreadId) :
    (st.getTcb? w).map TCB.replyView = st.replyViews w.toObjId := by
  unfold getTcb? replyViews getObject?
  cases st.objects[w.toObjId]? with
  | none => rfl
  | some o => cases o <;> rfl

/-- The successor the walk reads is a function of the views. -/
theorem SystemState.getTcb?_bind_replyWaiterNext (st : SystemState) (w : ThreadId) :
    (st.getTcb? w).bind TCB.replyWaiterNext =
      (st.replyViews w.toObjId).bind fun v => ThreadId.ofOptCode v.nextCode := by
  rw [← getTcb?_map_replyView]
  cases st.getTcb? w <;> rfl

/-- **The waiter list is a function of the views**: two stores with the same
reply views list the same waiters, whatever else differs. -/
theorem SystemState.replyWaitersOf_of_replyViews {st st' : SystemState}
    (h : st'.replyViews = st.replyViews) (s : ThreadId) :
    st'.replyWaitersOf s = st.replyWaitersOf s := by
  have hW : st'.replyWaitersWalk = st.replyWaitersWalk := by
    funext n cur
    induction n generalizing cur with
    | zero => rfl
    | succ n ih =>
      cases cur with
      | none => rfl
      | some w =>
        simp only [replyWaitersWalk, getTcb?_bind_replyWaiterNext, h]
        exact congrArg (w :: ·) (ih _)
  have hS : (st'.getTcb? s).map TCB.replyView = (st.getTcb? s).map TCB.replyView := by
    rw [getTcb?_map_replyView, getTcb?_map_replyView, h]
  unfold replyWaitersOf
  rw [hW]
  cases h1 : st'.getTcb? s with
  | none =>
    cases h2 : st.getTcb? s with
    | none => rfl
    | some t => rw [h1, h2] at hS; cases hS
  | some t' =>
    cases h2 : st.getTcb? s with
    | none => rw [h1, h2] at hS; cases hS
    | some t =>
      rw [h1, h2] at hS
      have hv : t'.replyView = t.replyView := Option.some.inj hS
      have hc : t'.replyWaitersCount = t.replyWaitersCount := congrArg ReplyView.count hv
      have hh : t'.replyWaitersHeadCode = t.replyWaitersHeadCode := congrArg ReplyView.headCode hv
      simp only [TCB.replyWaitersHead, hc, hh]

end SeLe4n.Model
