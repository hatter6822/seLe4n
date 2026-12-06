/-
Copyright (c) 2025 seLe4n contributors. All rights reserved.
Released under GPL-3.0-or-later license.

WS-SM SM9.D.7-.D.12: **taint propagation** — how the causal provenance the
laundering detector reads gets onto the objects that hold declassified content.

Three things move a tag, and exactly three:

* **Origination.**  An authorized downgrade tags the object its content lands in
  and the subject that performed it, with that downgrade's own identity.
  Recovered from the trail's own diff (`newlyRecordedEvents`), so a *new*
  declassifying syscall originates tags the day it lands, without a planner of
  its own.
* **Ordinary delivery.**  IPC moves content between objects, so it moves tags:
  the sink joins the source's taint.  Every content-moving syscall declares its
  edges from the pre-state, in `contentFlowEdges`.
* **Consumption.**  A transport whose content is taken (a `.notificationWait`,
  or a signal delivered straight to a waiter) is **cleared**
  (`contentFlowClears`), so the next unrelated badge does not inherit the last
  one's provenance.  No transition re-creates an object at an occupied id:
  every object is carved into a fresh one.

**Where the write happens, and why there.**  `applySyscallTaint` runs once per
syscall, in the **dispatcher** — `API.dispatchSyscallChecked` — on the state it
committed.  The entry inherits it by delegating, so the rule is one sentence
rather than a list of entry points that each have to remember it.

It sat at `syscallEntryChecked` until PR #873 round 6, one layer above the
dispatcher an integrator writing a production user-space entry calls — so an
integrator who did so never reached the seam, and a successful send moved
tagged content with no provenance.  `dispatchSyscallChecked_applies_taint_plan`
pins that no success path skips it.

The placement is at the dispatcher, and keeping the taint write out of the
transitions buys three things a per-arm write does not:

* **one writer.**  `storeObject_declassificationTaint_eq` frames the field, so
  "this is the only writer" is a checkable fact rather than a reading of the
  call graph, and the Tier-1 content-flow gate can enforce it by reach.
* **no churn in the transitions.**  Every IPC transition's frame, invariant and
  non-interference surface is untouched, so the propagation adds no obligation
  to the ~1900-reference invariant surface.  In particular the declassification
  producers still write *only* the trail
  (`authorizeDeclassificationOnCore_frame`), which keeps SM8.C's rule true.
* **a classification whose domain is exhaustive of what it polices.**  Every
  live arm is a `SyscallId`, and `contentFlowClass` is total on it with no
  wildcard, so a new syscall is a missing case at elaboration.  §3.7 of the plan
  warns that totality over the wrong domain proves nothing — which is why the
  *sub*-transition question ("does any callee move content the declared edges do
  not cover?") is answered by reach, in
  `scripts/check_content_flow_coverage.py`, and not by this function.

**The direction the model errs in.**  Every planner over-approximates, and it is
worth naming *which* approximations survive.  A send tags the rendezvous receiver
even when the message carries nothing, and a saturated taint names identities it
never received.  For a detector that is the safe direction — extra reports, never
a missed chain.

The endpoint is **not** among them, and has not been since the model became
content-derived: an endpoint buffers no content of its own (a parked message
lives in the blocked sender's TCB) and a receiver reads the head sender directly,
so an endpoint proxy would be both redundant and *less* precise — it would hand a
receiver the taint of every queued sender rather than of the one it consumed.
`senderTaintEdges` says so in place, and `senderTaintEdges_content_only` is the
checkable form.
-/
import SeLe4n.Kernel.InformationFlow.DeclassifiedSignal
import SeLe4n.Kernel.InformationFlow.Invariant
import SeLe4n.Kernel.Capability.Operations
import SeLe4n.Kernel.Architecture.SyscallArgDecode

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

-- ============================================================================
-- §1  WS-SM SM9.D.7 — the classification
-- ============================================================================

/-- WS-SM SM9.D.7: **how a syscall moves declassified content.**

The classification the propagation planner branches on.  Total on `SyscallId`
with **no wildcard**, so a new syscall is a missing case at elaboration rather
than a silent `.inert`. -/
inductive ContentFlowClass where
  /-- Moves no content between distinct objects.  Either it writes no object at
      all, or its writes are confined to one object (so a taint edge would be a
      self-loop). -/
  | inert
  /-- Delivers content from one object to another; the edges are declared in
      `contentFlowEdges`. -/
  | movesContent
  deriving Repr, DecidableEq

/-- WS-SM SM9.D.7: **the classification of every syscall.**

Written as an exhaustive match with no wildcard: the enumeration is
`SyscallId`'s own, which is exhaustive of the live dispatch arms, so adding a
syscall without deciding how it moves content does not elaborate.

The `.inert` arms are not "assumed harmless".  Each falls into one of three
justified groups:

* **No object write at all** — `.serviceQuery`, `.auditRead`, the two VSpace
  maintenance calls (`.vspaceMap`/`.vspaceUnmap`/`.vspaceUnifyInstruction` move
  page-table entries and cache/TLB state, not object content), `.declassify`
  (which authorizes and records; it moves no bytes — that is SM8.C.9's own
  headline), `.auditDrain` (which removes trail entries).
* **Writes confined to one object** — `cspaceCopy`, `cspaceMove`, `cspaceDelete`
  and `mintReplyCap` all take the CNode from the *capability* and both slots from
  the decoded arguments (`src.cnode = dst.cnode = cnodeId`, verified at the
  arms), so source and sink are the same object and an edge would be a self-loop.
* **Outside the tracked-content scope** — `cspaceMint`, and since `v0.35.190`
  `cspaceRevoke`.  Neither rests on the self-loop claim above, and they reach the
  boundary from opposite sides.

  `cspaceMint`'s slots are same-CNode like its siblings, but unlike them it does
  not merely relocate an existing capability: `decodeCSpaceMintArgs` reads the
  new **badge** and **rights** from the caller's message registers, so a mint
  writes caller-supplied bits into the destination capability.  Those bits are
  *capability metadata* — the authority a capability names, and the identity a
  badged endpoint delivers — not the message/notification payload this model
  tracks as content (`contentTrackedFields`).  Classifying mint `.inert` is
  therefore a statement about the **scope boundary**, and the boundary is
  deliberate: a capability badge is authority-identity, and tracking it as
  content would have to follow every `cspace*` operation and every badged
  delivery.  Recorded as an accepted out-of-scope channel
  (`capabilityBadgeChannel_out_of_scope`) rather than left to a justification
  that does not hold for this arm.

  `cspaceRevoke` is inert on the same scope ground: `cspaceRevokeCdtFinalising`
  walks the CDT across arbitrary CNodes, so the self-loop claim is false of it, but
  it deletes capabilities and writes no content-tracked field (no capability is
  in flight in a parked message since WS-ZA ZA4.7, so revocation has no message
  to rewrite).
* **Scheduler and lifecycle state** — priorities, affinities, binding, suspend
  and resume move no content between objects; they move a thread's *scheduling*
  attributes.  `.tcbSetIPCBuffer` installs a buffer address and a copy of
  the frame's capability in the thread's buffer slot, not the buffer's contents.

No syscall re-creates an object at an id that already holds one — every
object is carved from an untyped into a fresh id — so there is no class that
must forget provenance.  The **eight** content-moving arms are the seven-strong IPC and notification surface plus the
declassifying signal (PR #873 round 8: the count said seven, from before
`.declassifySignal` joined them — the arm whose whole point is that it moves
content, omitted from the inventory that says which arms do). -/
def contentFlowClass : SyscallId → ContentFlowClass
  -- The IPC surface: a message or a badge crosses between objects.
  | .send => .movesContent
  | .receive => .movesContent
  | .call => .movesContent
  | .reply => .movesContent
  | .replyRecv => .movesContent
  | .notificationSignal => .movesContent
  | .notificationWait => .movesContent
  -- WS-SM SM9.C: the data-carrying declassification rides the notification path.
  | .declassifySignal => .movesContent
  -- **WS-BP BP7.1 (`v0.36.5`)**: the untyped carve is inert.  It re-purposes
  -- nothing: the child id must hold no object
  -- (the carve's id is fresh, `carveIdFresh`), so there is no predecessor whose
  -- provenance a replacement could inherit and nothing to clear.  Its writes are
  -- the untyped's child list, the authority capability's free index, the fresh
  -- frame, one capability in the destination CNode and the CDT — none a
  -- content-tracked field — and a RAM frame's page is
  -- zeroed, which moves no principal's bytes anywhere.
  | .untypedRetype => .inert
  -- CSpace: both slots live in the capability's own CNode (verified at the
  -- arms), so any edge would be a self-loop.
  | .cspaceCopy => .inert
  | .cspaceMove => .inert
  | .cspaceMint => .inert
  | .cspaceDelete => .inert
  -- Inert on the *scope* ground `.cspaceMint` rests on, not the self-loop
  -- ground its three siblings above do — `cspaceRevokeCdtFinalising` walks the CDT across
  -- arbitrary CNodes.  It deletes capabilities and writes no content-tracked
  -- field.
  | .cspaceRevoke => .inert
  | .mintReplyCap => .inert
  -- VSpace and cache/TLB maintenance: page-table entries and cache lines, not
  -- object content.
  | .vspaceMap => .inert
  | .vspaceUnmap => .inert
  | .vspaceUnifyInstruction => .inert
  -- Scheduling attributes and thread lifecycle.
  | .tcbSuspend => .inert
  | .tcbResume => .inert
  | .tcbSetPriority => .inert
  | .tcbSetMCPriority => .inert
  | .tcbSetIPCBuffer => .inert
  | .tcbSetAffinity => .inert
  | .tcbSetSpace => .inert
  | .pageTableMap => .inert
  | .pageTableUnmap => .inert
  -- WS-ZA ZA4.3: a yield moves no content; it charges the caller's budget
  -- and re-selects on the executing core.
  | .yield => .inert
  | .tcbBindNotification => .inert
  | .tcbUnbindNotification => .inert
  | .schedContextBind => .inert
  | .schedContextUnbind => .inert
  | .schedContextUnbindObject => .inert
  -- WS-ZA ZA6.9: the Consumed reading is the invoked context's own counter,
  -- read under its capability; no message, badge or capability moves.
  | .schedContextConsumed => .inert
  -- WS-ZA ZA6.29: the yieldTo moves the caller's turn to the context's thread
  -- and returns the context's own counter, read under its capability; no
  -- message, badge or capability moves.
  | .schedContextYieldTo => .inert
  -- WS-ZA ZA6.32: the acknowledge unmasks the line its capability names; no
  -- message, badge or capability moves.
  | .irqHandlerAck => .inert
  -- WS-ZA ZA6.32: the interrupt-control and handler invocations issue, copy or
  -- delete a capability between slots, as the CSpace arms do; no message or
  -- badge moves.
  | .irqControlGet => .inert
  | .asidPoolAssign => .inert
  | .asidControlMakePool => .inert
  | .irqHandlerSetNotification => .inert
  | .irqHandlerClear => .inert
  | .schedContextConfigure => .inert
  -- Services: a registration is a name, not content.
  | .serviceRegister => .inert
  | .serviceRevoke => .inert
  | .serviceQuery => .inert
  -- WS-SM SM8.C.9 / SM9.A: the declassification authority and the audit reader.
  | .declassify => .inert
  | .auditRead => .inert
  | .auditDrain => .inert

/-- WS-SM SM9.D.7: the classification is total — every syscall the ABI admits
has one, by construction.  Stated over `SyscallId.all` so a constructor added
without an arm fails `mem_all` as well as elaboration. -/
theorem contentFlowClass_total (sid : SyscallId) :
    contentFlowClass sid = .inert ∨ contentFlowClass sid = .movesContent := by
  cases sid <;> simp [contentFlowClass]

/-- WS-SM SM9.D.7: the content-moving arms, named.  The list a reader checks
against the propagation planners below, and against the Tier-1 reach gate. -/
theorem contentFlowClass_moves_iff (sid : SyscallId) :
    contentFlowClass sid = .movesContent ↔
      (sid = .send ∨ sid = .receive ∨ sid = .call ∨ sid = .reply ∨ sid = .replyRecv ∨
        sid = .notificationSignal ∨ sid = .notificationWait ∨ sid = .declassifySignal) := by
  cases sid <;> simp [contentFlowClass]

/-- WS-SM SM9.D.13a: **can this syscall append to the declassification trail?**

Deliberately *not* the content-flow class — the two cut the surface differently
and folding them would be wrong in both directions.  `.declassify` moves no
content between objects (it re-labels one in place) yet records the downgrade
that must originate a tag; `.notificationWait` moves content and records nothing.

Total on `SyscallId`, so a constructor added tomorrow cannot elaborate without an
answer here.  The answer is checked rather than trusted: the Tier-1 content-flow
gate walks the elaborated call graph from each dispatch arm and fails the build
on any arm that reaches a writer of `SystemState.declassificationAuditLog` while
this returns `false`.  That is what makes it safe for `applySyscallTaint` to skip
the trail diff on the other 32 arms — the skip is licensed by a checked
reachability fact, not by this list being remembered. -/
def syscallRecordsDeclassification : SyscallId → Bool
  -- WS-SM SM8.C.9: the declassification authority — `declassifyObjectFromCore`
  -- appends the hop it authorized.
  | .declassify => true
  -- WS-SM SM9.C.8: the data-carrying declassification — the ordinary signal
  -- plus that same append.
  | .declassifySignal => true
  -- The audit pair reads and drains the trail; neither appends.  A drain
  -- advances the epoch, which `newlyRecordedEvents` already answers `[]` for.
  | .auditRead | .auditDrain => false
  | .send | .receive | .call | .reply | .replyRecv => false
  | .notificationSignal | .notificationWait => false
  | .cspaceCopy | .cspaceMove | .cspaceMint | .cspaceDelete | .mintReplyCap => false
  | .cspaceRevoke => false
  | .vspaceMap | .vspaceUnmap | .vspaceUnifyInstruction => false
  | .untypedRetype => false
  | .tcbSuspend | .tcbResume | .tcbSetPriority | .tcbSetMCPriority => false
  | .tcbSetIPCBuffer | .tcbSetAffinity | .tcbSetSpace | .pageTableMap | .pageTableUnmap | .yield => false
  | .tcbBindNotification | .tcbUnbindNotification => false
  | .schedContextBind | .schedContextUnbind | .schedContextUnbindObject | .schedContextConfigure | .schedContextConsumed
  | .schedContextYieldTo | .irqHandlerAck | .irqControlGet | .irqHandlerSetNotification | .irqHandlerClear
  | .asidPoolAssign | .asidControlMakePool => false
  | .serviceRegister | .serviceRevoke | .serviceQuery => false

/-- WS-SM SM9.D.13a: **the two arms that record, named.**

The set as a checked value rather than as prose, so widening it is a visible
change to a theorem and not a quiet edit to a `match`. -/
theorem syscallRecordsDeclassification_iff (sid : SyscallId) :
    syscallRecordsDeclassification sid = true ↔
      (sid = .declassify ∨ sid = .declassifySignal) := by
  cases sid <;> simp [syscallRecordsDeclassification]

/-- WS-SM SM9.D.13a: recording and moving content are independent — the reason
this is its own classifier.  `.declassify` records without moving and
`.notificationWait` moves without recording, so neither predicate implies the
other in either direction. -/
theorem syscallRecordsDeclassification_independent_of_class :
    syscallRecordsDeclassification .declassify = true ∧
      contentFlowClass .declassify = .inert ∧
      syscallRecordsDeclassification .notificationWait = false ∧
      contentFlowClass .notificationWait = .movesContent := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- WS-SM SM9.D.7: **what this model tracks as content**, named so the boundary
is a value rather than a claim in prose.

Exactly the payload channels the Tier-1 reach gate scans for
(`scripts/check_content_flow_coverage.py`'s `CONTENT_CHANNELS`): a delivered
message and a delivered badge, the badge being both of its physical fields (a
zero badge differs from no badge only in `hasPendingBadge`).  Anything else an arm writes is out of scope by
this definition — which is what makes `.cspaceMint`'s `.inert` classification a
scope statement rather than the (false, for that arm) self-loop claim. -/
def contentTrackedFields : List (String × String) :=
  [("TCB", "pendingMessage"), ("Notification", "hasPendingBadge"),
   ("Notification", "pendingWord")]

/-- WS-SM SM9.D.7 (**the accepted out-of-scope channel**): a capability's badge
and rights are caller-supplied on a mint, and they are **not** tracked content.

Stated as a theorem rather than left in a docstring so the boundary is checkable
and a future decision to track capability metadata has to delete this — the shape
`UncoveredLockDomain` uses for a registered gap.  Two halves: the mint is
classified `.inert`, and the fields it writes are outside `contentTrackedFields`,
so the classification follows from the scope rather than from a claim about
mint's slots.

The channel this accepts: a subject holding declassified content can encode bits
in a badge it mints into a CNode another subject reads, and the causal detector
will not link the two.  It is bounded by capability authority — the minter needs
a CNode capability with mint rights, and the reader needs that CNode — and
closing it means tracking badge provenance through every `cspace*` operation and
every badged delivery, a threat-model expansion deliberately not taken here. -/
theorem capabilityBadgeChannel_out_of_scope :
    contentFlowClass .cspaceMint = .inert ∧
      ("CNode", "slots") ∉ contentTrackedFields := by
  refine ⟨rfl, ?_⟩
  simp [contentTrackedFields]

-- ============================================================================
-- §2  WS-SM SM9.D.8-.D.11 — the edges
-- ============================================================================

/-- WS-SM SM9.D.8: **one content flow** — the sink joins the source's taint.

Directed, and read from the **pre**-state: the sources are what the objects held
before the transition ran, so a chain of edges within one syscall is a
simultaneous update rather than an order-dependent fold. -/
structure TaintFlowEdge where
  /-- The object receiving content. -/
  sink : SeLe4n.ObjId
  /-- The object the content came from. -/
  source : SeLe4n.ObjId
  deriving Repr, DecidableEq

/-- WS-SM SM9.D.7: **what one syscall does to the taint table** — the edges it
declares and the objects whose provenance it destroys.

Computed entirely from the pre-state and the decoded syscall, so the plan a
syscall runs is a function of what the caller asked for, never of what the
transition happened to do. -/
structure TaintPlan where
  /-- Content flows: `sink ⊔= source`, sources read from the pre-state. -/
  edges : List TaintFlowEdge := []
  /-- Objects whose provenance is forgotten: a consumed transport. -/
  cleared : List SeLe4n.ObjId := []
  /-- Objects the commit's recorded downgrade *names* but whose content it
      **bypassed**, so the fresh event must not be originated onto them.

      Distinct from `cleared`, and the distinction is the point.  A clear is
      destructive — the object held content and now holds none, so its provenance
      goes with it.  A bypass destroys nothing: a signal delivered to a bound TCB
      writes that thread and never touches the notification, so a badge already
      stored there keeps both its content and its provenance, while the *new*
      badge never landed there at all.  Folding the two together would either
      wipe the stored badge's provenance (a missed chain) or tag a notification
      the new badge went nowhere near (a false one). -/
  bypassed : List SeLe4n.ObjId := []
  /-- Targets whose recorded downgrade released **nothing at all**, so the whole
      event originates nothing — not the target, and not the actor either.

      Distinct from `bypassed`, and PR #873 round 9 is why.  A bypass says the
      released content went somewhere *else*: `.declassifySignal` really does
      deliver a badge, so the acting subject really did release content and its
      origination tag is earned; only the notification the delivery went around
      must not be tagged.  A **no-release** event is the other case entirely — a
      bare `.declassify` of an idle transport moves nothing, so an actor tag
      manufactures the same fictitious dependency the target tag did, one hop
      over: the subject carries an identity it never released, its *next*
      downgrade snapshots that identity into `predecessorTags`
      (`declassificationActorTaint` reads the **actor**), and the causal detector
      reports a laundering chain whose first link never carried content.

      Round 7 dropped the target half and left the actor half standing, which is
      why this is a field rather than more entries in `bypassed`: the two lists
      answer different questions and folding them would either re-tag the
      notification `.declassifySignal` bypassed or un-tag the signaller that
      genuinely released. -/
  noRelease : List SeLe4n.ObjId := []
  /-- Can the syscall this plan belongs to **append to the audit trail**?

      Not what it *did* append — that is still recovered from the trail's own
      diff, so a downgrade's identity remains the record it wrote rather than
      anything the planner guessed.  This says only whether the diff is worth
      taking, and it is `false` for the 32 arms whose dispatch provably cannot
      reach a trail writer.

      It exists because the diff is not free.  `newlyRecordedEvents` walks
      `pre.declassificationAuditLog` for its length and then drops that many
      entries off the post-trail, so every successful syscall — an inert
      `.tcbSetPriority`, an ordinary `.send` — paid two O(n) walks over a trail
      bounded only by the SM9.A 256-entry cliff.  On the IPC path that is up to
      ~512 pointer chases per call for a diff that is provably empty.

      **The fail-open shape is real, so it is not left to convention.**  A future
      declassifying syscall that forgot this flag would originate nothing and
      lose every chain through it — a *missed* chain, the direction this module
      must never err in.  So `syscallRecordsDeclassification` is total on
      `SyscallId` (a new constructor cannot elaborate without an answer), its set
      is pinned as a value by `syscallRecordsDeclassification_iff`, and the
      Tier-1 content-flow gate checks that answer against the elaborated call
      graph: an arm that reaches a writer of `declassificationAuditLog` while
      answering `false` fails the build. -/
  originates : Bool := false
  deriving Repr, DecidableEq

/-- WS-SM SM9.D.7: the empty plan — what an `.inert` syscall runs.

Inert *and* non-originating: an arm that records a downgrade is not inert in the
sense that matters here, whatever its content-flow class. -/
def TaintPlan.inert : TaintPlan := {}

/-- WS-SM SM9.D.7: **the operand capability, resolved the way the dispatch
resolves it.**

The planner needs the object the caller named, and the entry has only the raw
`CPtr`.  This is the same resolution `syscallResolveCap` performs — caller's
TCB, its CSpace root capability, `lookupSlot` at 64 bits, then the slot — so the plan is keyed
on the object the arm acts on rather than on a second reading of the operand. -/
def syscallOperandCap? (st : SystemState) (tid : SeLe4n.ThreadId)
    (capPtr : SeLe4n.CPtr) : Option Capability :=
  match st.getTcb? tid with
  | none => none
  | some tcb =>
    match lookupSlot tcb capPtr st with
    | .error _ => none
    | .ok ref => SystemState.lookupSlotCap st ref

/-- **WS-SX SX6.7: the capability a declassification's plan reads** — the
object it releases into, the caller's extra capability 0, resolved as the
dispatch resolves it (`syscallOperandCap?` at extra capability 0's address).  A
declassification invokes the audit-trail capability at `capAddr`; when that
resolves to no capability the call is refused before its arm, and the plan
reads none. -/
def declassifyPlanOperand? (st : SystemState) (tid : SeLe4n.ThreadId)
    (capAddr : SeLe4n.CPtr) (xc : Nat) : Option Capability :=
  match syscallOperandCap? st tid capAddr with
  | none => none
  | some _ =>
    match callerExtraCapAddr? st tid xc 0 with
    | some addr => syscallOperandCap? st tid addr
    | none => none

/-- A declassification's plan operand is a capability only when its invoked
capability resolves to one. -/
theorem declassifyPlanOperand?_some {st : SystemState} {tid : SeLe4n.ThreadId}
    {capAddr : SeLe4n.CPtr} {xc : Nat} {cap : Capability}
    (h : declassifyPlanOperand? st tid capAddr xc = some cap) :
    ∃ c0, syscallOperandCap? st tid capAddr = some c0 := by
  unfold declassifyPlanOperand? at h
  cases h0 : syscallOperandCap? st tid capAddr with
  | none => rw [h0] at h; cases h
  | some c0 => exact ⟨c0, rfl⟩

/-- WS-SX SX6.7: **the capability a signal's plan reads** — the invoked
notification capability of a `.notificationSignal`, extra capability 0 of a
`.declassifySignal` (`declassifyPlanOperand?`). -/
def signalPlanOperand? (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) : Option Capability :=
  if decoded.syscallId = .declassifySignal then
    declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps
  else syscallOperandCap? st tid decoded.capAddr

/-! ### WS-SM SM9.D — the accepted out-of-scope channel: capability provenance

A transfer moves **authority**, not content.  `contentTrackedFields` names the
two fields this model treats as content — `TCB.pendingMessage` and
`Notification.pendingBadge` — and a CNode holds neither, so a CSpace root is not
a thing whose taint the model can derive: it cannot say when that taint dies,
because it does not track what the CNode holds.

Earlier cuts made the root a carrier anyway, and every consequence had to be
patched in turn — the tag was written and read by nothing, then the root fed the
consuming subject, then the two could not compose within one commit.  The one
that cannot be patched is the clear: deleting the capability that carried a tag
leaves the root's tag behind, so a later unrelated transfer out of the same CNode
sources it and attributes an old downgrade to an unrelated receiver.  That is a
specific *unsaturated* false predecessor, which is exactly what
`staleTaint_is_not_saturation` says cannot exist — so the carrier did not merely
cost precision, it falsified a stated property.

**And it was redundant.**  Content chains are recorded where content moves.  If
a subject receives a capability to a notification and later waits on it, the
*wait* declares an edge from that notification, which carries whatever
provenance it holds; if it receives a capability to an endpoint and receives
through it, the receive declares the head-sender edge.  The authority hop moves
no content and needs no edge of its own — the flows it enables are each declared
at the point they happen.

What remains out of scope is stated rather than left implicit, in the shape
`capabilityBadgeChannel_out_of_scope` uses and for the same reason: a future
decision to track capability provenance at slot granularity has to delete
`senderTaintEdges_content_only`, which is the checkable form of "no declared
edge names a CSpace root". -/

/-- WS-SM SM9.D.8: **a sender's edges** — `.send` and `.call`.

The message leaves the sender.  On a rendezvous it reaches the receiver the
transition wakes (`receiveQ.head` at the pre-state, exactly the thread the arms
compute as `wokenReceiver?`); on a blocking send it stays in the sender's own
`pendingMessage`, whose provenance is already the sender's taint, so there is
nothing to propagate at send time.

**The endpoint is not tagged.**  It buffers no content of its own — a parked
message lives in the blocked sender's TCB — and a receiver always reads the head
sender directly (`receiverTaintEdges`), so an endpoint proxy would be redundant
*and* less precise (it would hand a receiver the taint of every queued sender,
not just the one it consumes).  Not declaring it is the content-derived model:
an object's taint reflects the content it currently holds, and an endpoint holds
none.

**Neither is the receiver's CSpace.**  A carried capability moves authority, and
a CNode holds no tracked content — see the out-of-scope note above for why a
root carrier both falsified `staleTaint_is_not_saturation` and was redundant with
the edges declared where content actually flows. -/
def senderTaintEdges (st : SystemState) (tid : SeLe4n.ThreadId) (epId : SeLe4n.ObjId)
    : List TaintFlowEdge :=
  match (st.getEndpoint? epId).bind (·.receiveQ.head) with
  | some receiver => [{ sink := receiver.toObjId, source := tid.toObjId }]
  | none => []

/-- **No declared sender edge names a CSpace root.**

The checkable form of the scope boundary: a send's declared flow is exactly the
content edge to the rendezvous receiver, so nothing writes provenance onto an
object whose content the model does not track — and therefore nothing can leave
a tag on one that no operation is able to clear.

A future decision to track capability provenance at slot granularity has to
delete this theorem, which is the point of stating it. -/
theorem senderTaintEdges_content_only (st : SystemState) (tid : SeLe4n.ThreadId)
    (epId : SeLe4n.ObjId) :
    senderTaintEdges st tid epId =
      match (st.getEndpoint? epId).bind (·.receiveQ.head) with
      | some receiver => [{ sink := receiver.toObjId, source := tid.toObjId }]
      | none => [] := rfl

/-- The notification a receive's bound-signal edge names, as a code: `k + 1`
for the notification `⟨k⟩` bound to the receiver while it holds a word, `0`
when there is none (`boundSignalTaintEdges`).  One reading for the plan and
for the compiled taint step, which captures that notification's words. -/
@[inline] def boundSignalTaintCode (st : SystemState) (tid : SeLe4n.ThreadId) : Nat :=
  match st.getTcb? tid with
  | some t =>
      match t.boundNotificationCode with
      | 0 => 0
      | k + 1 =>
          match st.getNotification? ⟨k⟩ with
          | some ntfn => if ntfn.hasPendingBadge then k + 1 else 0
          | none => 0
  | none => 0

/-- seL4-MCS `receiveIPC`: **the edge of a receive's bound notification** -- a
receive that finds the notification bound to its receiver active completes it
(`completeSignalArm`), moving the notification's word into the receiver.  The
edge is declared whenever that notification holds a word, whether or not its
flow to the receiver admits the completion: the plan is read without the
labelling, and a declared edge the arm does not take only adds provenance, the
direction this module may err in.  The notification is not cleared for the same
reason (a clear the arm did not earn would drop provenance). -/
def boundSignalTaintEdges (st : SystemState) (tid : SeLe4n.ThreadId) : List TaintFlowEdge :=
  match boundSignalTaintCode st tid with
  | 0 => []
  | k + 1 => [{ sink := tid.toObjId, source := ⟨k⟩ }]

/-- WS-SM SM9.D.8: **a receiver's edges** — `.receive` and `.replyRecv`.

Content reaches the receiver directly from the blocked sender at `sendQ.head` —
the thread the arms compute as `wokenSender?` — whether that sender parked in an
earlier syscall or arrives in this rendezvous.  The endpoint is **not** a source:
it holds no content of its own (`senderTaintEdges`), and the head-sender edge is
exact where an endpoint proxy would over-approximate to every queued sender.

**Why a head sender means content actually moves.**  This reads the queue head
and not the message, and that is exact: a sender parked on the send queue keeps
its message in its own saved registers and TCB (WS-ZA ZA4.7), and both receives
deliver `some (blockedSenderMessage …)` of the head they dequeue, so every
dequeued head delivers content.  There is no message-less parked sender for an
edge to over-approximate.

**No CSpace sink is declared here** — for the same reason `senderTaintEdges`
declares none, and it is worth saying which reason that is.  It used to be "the
live receive installs nothing", which was true: the `.receive` arm ran the bare
per-core receive and performed no capability unwrap.  Since PR #873 round 6 it
runs `endpointReceiveDualWithCapsOnCore` and *does* install what a parked sender
was carrying, so that justification is gone.

The one that remains is the standing scope decision: a **CNode holds no tracked
content**, so it is not a taint carrier on either ordering
(`senderTaintEdges_content_only` is the checkable form — no declared edge names a
CSpace root).  Declaring a receiver-CNode sink would write the sender's
provenance into an object this model does not track content in and — because a
CSpace root feeds the consuming subject — hand an unrelated later downgrade an
*unsaturated* predecessor, which is exactly what `staleTaint_is_not_saturation`
forbids.  A future decision to track capability provenance at slot granularity
has to delete `senderTaintEdges_content_only`, and it would restore the sinks on
**both** orderings at once, which is now possible because both orderings transfer. -/
def receiverTaintEdges (st : SystemState) (tid : SeLe4n.ThreadId) (epId : SeLe4n.ObjId) :
    List TaintFlowEdge :=
  boundSignalTaintEdges st tid ++
  match (st.getEndpoint? epId).bind (·.sendQ.head) with
  | some sender => [{ sink := tid.toObjId, source := sender.toObjId }]
  | none => []

/-- WS-SM SM9.D.9: **a replier's edge** — `.reply`.

The reply message travels from the replying server to the caller the reply
object records, which is the thread the arm resolves through `reply.caller`. -/
def replyTaintEdges (st : SystemState) (tid : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) :
    List TaintFlowEdge :=
  match (st.getReply? rid).bind (·.caller) with
  | some caller => [{ sink := caller.toObjId, source := tid.toObjId }]
  | none => []

/-- WS-SM SM9.D.9: **the replyRecv REPLY leg** — the edge the receive-leg pair
cannot carry.

`.replyRecv` is two deliveries in one commit: the receive leg (endpoint /
blocked sender → server, `receiverTaintEdges`) and the reply leg — the server's
message registers delivered to the *previous caller* the reply object records.
The steady-state server loop is exactly the hop that returns declassified
content to a client, so omitting this edge would lose hop 2 of the §3.6 chain
whenever the server replies through `replyRecv` rather than a bare `.reply` —
an under-approximation, the direction a detector must never err in.

The resolution mirrors `resolveReplyRecvReply` step for step: the reply
register's address (`decoded.replyCPtr`, WS-SX SX7.3), the caller's own CSpace at
that slot (`syscallOperandCap?`, the same root/depth/resolver the dispatch
gate carries), the `.replyCap` shape, then `getReply? → reply.caller` — which
is `replyTaintEdges`, so the `.reply` arm and this leg cannot drift apart.
Rights are deliberately not re-checked (the arm requires `.write` and errors
before content moves; a spuriously declared edge on a call that fails is the
safe direction), exactly as `syscallOperandCap?` itself declines to gate.

WS-SX SX6.1: a message naming an extra capability that does not look up skips
the reply leg (seL4-MCS `handleInvocation` with `isBlocking = false`), so it
declares no edge: no content reaches the caller. -/
def replyRecvReplyLegEdges (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) : List TaintFlowEdge :=
  if (callerExtraCapsFault? st tid decoded.msgInfo.extraCaps).isSome then []
  else
    match syscallOperandCap? st tid decoded.replyCPtr with
    | none => []
    | some rcap =>
        match rcap.target with
        | .replyCap rid => replyTaintEdges st tid rid
        | _ => []

/-- WS-SM SM9.D.10: **how a signal actually delivers.**

Three outcomes, and every consumer of a signal's taint effect is derived from
this one classification rather than re-deriving its own.  That is deliberate:
the three consumers — the declared edges, the transport clear, and the
origination filter — disagreed three separate times, each caught in a different
review round, because each re-read `declassifiedSignalReceiver?` and drew its own
conclusion about what the delivery did to the notification.  A single classifier
makes a disagreement between them impossible to write.

* `stored` — no receiver.  The badge lands on the notification and stays there
  until a `.notificationWait` consumes it.
* `toWaiter` — a queued waiter takes the badge directly.  Nothing is stored, so
  the notification ends the commit holding no content.
* `toBound` — a bound TCB parked on an endpoint takes it.  `notificationSignalBound`
  writes that thread's `pendingMessage` and **never touches the notification**,
  so whatever badge it already held is still there afterwards, along with that
  badge's provenance. -/
inductive SignalDelivery where
  /-- No receiver: the badge is stored on the notification. -/
  | stored
  /-- A queued waiter takes it; the notification is left empty. -/
  | toWaiter (w : SeLe4n.ThreadId)
  /-- A bound TCB takes it; the notification is left untouched. -/
  | toBound (t : SeLe4n.ThreadId)
  deriving Repr, DecidableEq

/-- WS-SM SM9.D.10: classify a signal's delivery.

Mirrors `declassifiedSignalReceiver?` exactly — bound target first, then the head
waiter — but keeps the two receiver kinds **distinguishable**, which is the
information `declassifiedSignalReceiver?` discards and which all three consumers
turned out to need. -/
@[inline] def signalDelivery (st : SystemState) (nid : SeLe4n.ObjId) : SignalDelivery :=
  match boundDeliveryTarget? st nid with
  | some (t, _) => .toBound t
  | none =>
    match notificationSignalWaiter? st nid with
    | some w => .toWaiter w
    | none => .stored

/-- WS-SM SM9.D.10: the classification agrees with the resolver the delivery
itself uses, so the plan tags the object the delivery reaches. -/
theorem signalDelivery_agrees_with_receiver (st : SystemState) (nid : SeLe4n.ObjId) :
    (match signalDelivery st nid with
     | .stored => none
     | .toWaiter w => some w
     | .toBound t => some t) = declassifiedSignalReceiver? st nid := by
  unfold signalDelivery declassifiedSignalReceiver?
  cases hb : boundDeliveryTarget? st nid with
  | some p => obtain ⟨t, ep⟩ := p; simp
  | none => cases hw : notificationSignalWaiter? st nid with
            | some w => simp
            | none => simp

/-- WS-SM SM9.D.10: no resolved receiver is exactly the `stored` case — the
bridge between the classifier and the resolver every consumer's hypotheses are
stated against. -/
theorem signalDelivery_stored_of_no_receiver (st : SystemState) (nid : SeLe4n.ObjId)
    (h : declassifiedSignalReceiver? st nid = none) : signalDelivery st nid = .stored := by
  unfold signalDelivery
  cases hb : boundDeliveryTarget? st nid with
  | some p =>
      obtain ⟨t, ep⟩ := p
      rw [declassifiedSignalReceiver?_bound st nid t ep hb] at h
      exact absurd h (by simp)
  | none =>
      cases hw : notificationSignalWaiter? st nid with
      | some w =>
          rw [declassifiedSignalReceiver?_fallthrough st nid hb, hw] at h
          exact absurd h (by simp)
      | none => simp

/-- WS-SM SM9.D.10: **a signaller's edges** — `.notificationSignal` and
`.declassifySignal`.

The badge leaves the signaller for the notification, and — when a waiter or a
bound TCB is there to take it — on to that receiver.  The receiver is resolved
by `declassifiedSignalReceiver?`, the *same* function the delivery's own
footprint resolves (`NonInterferenceCrossCore`), so the object the plan tags is
the object the delivery reaches.

The two orderings write different objects, because a notification's taint
reflects the content it currently holds (the content-derived model).  With a
waiter present the badge is delivered directly and **nothing is stored** — a
waiter and a pending badge are mutually exclusive — so the signaller's content
flows to the receiver (`{receiver, tid}`) and the notification is cleared
(`contentFlowClears`) rather than tagged; the `{receiver, nid}` edge carries a
*declassified* badge's fresh event to the receiver through the origination seed
(`applySyscallTaint`) and is empty for an ordinary signal, whose `nid` holds
nothing.  With no waiter the badge is stored, so the signaller's content joins
onto the notification — where it stays until a `.notificationWait` consumes it. -/
def signalTaintEdges (st : SystemState) (tid : SeLe4n.ThreadId) (nid : SeLe4n.ObjId) :
    List TaintFlowEdge :=
  match signalDelivery st nid with
  | .stored => [{ sink := nid, source := tid.toObjId }]
  | .toWaiter w =>
      [ { sink := w.toObjId, source := tid.toObjId }
      , { sink := w.toObjId, source := nid } ]
  | .toBound t => [{ sink := t.toObjId, source := tid.toObjId }]

/-- WS-SM SM9.D.10: **a waiter's edge** — `.notificationWait`.

The signal-before-wait ordering is why this arm is not optional: with no waiter
present the signal leaves the badge pending on the notification, and it is the
*wait* that moves it to the waiter.  Omitting this edge would lose hop 1 in one
of the two orderings, and the §3.6 chain — downgrade, ordinary delivery,
downgrade — would go undetected exactly half the time.

The wait reads the notification's stored-badge taint, then the notification is
**cleared** (`contentFlowClears`): a wait consumes the whole merged badge, so the
object holds nothing afterwards and its taint must not outlive the content — the
content-derived model, which the clear (running after the flow has read `pre`)
supplies without disturbing what the waiter received. -/
def waitTaintEdges (tid : SeLe4n.ThreadId) (nid : SeLe4n.ObjId) : List TaintFlowEdge :=
  [{ sink := tid.toObjId, source := nid }]

/-- **The edges a syscall declares whatever its receive operand resolves to**:
a `.replyRecv`'s reply leg (`replyRecvReplyLegEdges`), none for every other
syscall.  The reply runs before the receive capability is read (seL4's
`handleInvocation` before `handleRecv`), so the reply's delivery to the caller
does not depend on the receive operand: a receive capability refused on entry
whose reply still answers runs the reply (the after-reply route), and its
content must carry its provenance to the caller there too. -/
def replyRecvOperandFreeEdges (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) : List TaintFlowEdge :=
  if decoded.syscallId = .replyRecv then replyRecvReplyLegEdges st tid decoded else []

/-- WS-SM SM9.D.8-.D.11: **the edges a content-moving syscall declares.**

Keyed on the decoded syscall and the resolved operand, so the plan names the
object the arm acts on.  A capability that does not resolve, or resolves to the
wrong shape, declares nothing the operand would name — which is correct rather
than fail-open: the arm itself rejects such a call with `.invalidCapability`
before any content moves.  The one flow that does not wait for the operand is a
`.replyRecv`'s reply leg (`replyRecvOperandFreeEdges`), which every shape
declares, since its reply runs before its receive capability is read.

The syscall match is **total with no wildcard**, exactly as `contentFlowClass`
is: a syscall added tomorrow fails to elaborate here too, so a ninth
`.movesContent` arm cannot silently run with an empty edge plan — which would
be a missed chain, the one direction this module must never err in.  Only the
per-arm *shape* fallbacks stay wildcards, since they are the wrong-capability
refusals described above, sound for every present and future target shape. -/
def contentFlowEdges (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) : List TaintFlowEdge :=
  match syscallOperandCap? st tid decoded.capAddr with
  | none => replyRecvOperandFreeEdges st tid decoded
  | some cap =>
    match decoded.syscallId with
    | .send =>
        match cap.target with
        | .object epId => senderTaintEdges st tid epId
        | _ => []
    | .call =>
        match cap.target with
        | .object epId => senderTaintEdges st tid epId
        | _ => []
    | .receive =>
        match cap.target with
        | .object epId => receiverTaintEdges st tid epId
        | _ => []
    | .replyRecv =>
        match cap.target with
        | .object epId =>
            receiverTaintEdges st tid epId ++ replyRecvReplyLegEdges st tid decoded
        | _ => replyRecvReplyLegEdges st tid decoded
    | .reply =>
        match cap.target with
        | .replyCap rid => replyTaintEdges st tid rid
        | _ => []
    | .notificationSignal =>
        match cap.target with
        | .object nid => signalTaintEdges st tid nid
        | _ => []
    | .declassifySignal =>
        match declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps with
        | some tcap =>
          match tcap.target with
          | .object nid => signalTaintEdges st tid nid
          | _ => []
        | none => []
    | .notificationWait =>
        match cap.target with
        | .object nid => waitTaintEdges tid nid
        | _ => []
    | .cspaceMint | .cspaceCopy | .cspaceMove | .cspaceDelete | .cspaceRevoke
  | .untypedRetype
    | .vspaceMap | .vspaceUnmap | .serviceRegister | .serviceRevoke | .serviceQuery
    | .schedContextConfigure | .schedContextBind | .schedContextUnbind | .schedContextUnbindObject | .schedContextConsumed
    | .schedContextYieldTo | .irqHandlerAck | .irqControlGet | .irqHandlerSetNotification | .irqHandlerClear
    | .asidPoolAssign | .asidControlMakePool
    | .tcbSuspend | .tcbResume | .tcbSetPriority | .tcbSetMCPriority
    | .tcbSetIPCBuffer | .tcbSetAffinity | .tcbSetSpace | .pageTableMap | .pageTableUnmap | .yield | .tcbBindNotification
    | .tcbUnbindNotification | .mintReplyCap | .vspaceUnifyInstruction
    | .declassify | .auditRead | .auditDrain => []

/-- WS-SM SM9.D.10: **the notification a signal empties**, if any.

A signal has two delivering orderings and they leave the object in different
states.  Delivery to a queued *waiter* stores nothing, so the notification ends
the commit holding no badge and its taint must not outlive that content.
Delivery to a *bound* TCB writes into that thread's `pendingMessage` and leaves
the notification untouched — so whatever badge it already held is still there,
and so is that badge's provenance.  Only the first ordering clears. -/
def signalClearedNotification (st : SystemState) (nid : SeLe4n.ObjId) :
    List SeLe4n.ObjId :=
  match signalDelivery st nid with
  | .toWaiter _ => [nid]
  | .stored => []
  | .toBound _ => []

/-- WS-SM SM9.D.10: **a bound delivery clears nothing** — the notification is not
written by `notificationSignalBound`, so a badge it already held stays, and so
must that badge's provenance. -/
@[simp] theorem signalClearedNotification_bound (st : SystemState) (nid : SeLe4n.ObjId)
    (t : SeLe4n.ThreadId) (ep : SeLe4n.ObjId)
    (h : boundDeliveryTarget? st nid = some (t, ep)) :
    signalClearedNotification st nid = [] := by
  simp [signalClearedNotification, signalDelivery, h]

/-- WS-SM SM9.D.10: **a waiter delivery empties the notification** — nothing is
stored, so its provenance goes with the content. -/
theorem signalClearedNotification_waiter (st : SystemState) (nid : SeLe4n.ObjId)
    (w : SeLe4n.ThreadId) (hb : boundDeliveryTarget? st nid = none)
    (hw : notificationSignalWaiter? st nid = some w) :
    signalClearedNotification st nid = [nid] := by
  simp [signalClearedNotification, signalDelivery, hb, hw]

/-- WS-SM SM9.D.10: **no receiver, no clear** — the badge is stored on the
notification, which is exactly where its taint belongs. -/
theorem signalClearedNotification_of_no_receiver (st : SystemState) (nid : SeLe4n.ObjId)
    (h : declassifiedSignalReceiver? st nid = none) :
    signalClearedNotification st nid = [] := by
  simp [signalClearedNotification, signalDelivery_stored_of_no_receiver st nid h]

/-- WS-SM SM9.D.10: **the notification a signal bypassed**, if any.

The third consumer of `signalDelivery`, and the one whose absence was the round-7
finding.  On the bound path the badge goes straight into the bound thread's
`pendingMessage`; the notification is not written at all, so a downgrade recorded
against it must not be originated onto it.  It is not *cleared* either — a badge
already stored there keeps its content and its provenance — which is why this is
a separate list rather than more entries in `cleared`. -/
def signalBypassedNotification (st : SystemState) (nid : SeLe4n.ObjId) :
    List SeLe4n.ObjId :=
  match signalDelivery st nid with
  | .toBound _ => [nid]
  | .toWaiter _ => []
  | .stored => []

/-- WS-SM SM9.D.13a (PR #873 round 12): **is the downgrade's target holding
tracked content?**

The predicate the origination rests on, stated positively.  `.declassify` carries
no payload — it records that a downgrade of an object's label was authorized, and
moves not one byte (`.declassifySignal` is the data-carrying one, added at SM9.C
for exactly that reason).  So the origination's premise — "the target is where the
released content now lives" — holds only when the target *is* holding content, and
this says when it is.

Reads exactly the kinds `contentTrackedFields` names, because those are what this
model calls content: a notification holds content when it has a pending badge, a
TCB when it has a pending message.  **Everything else holds none**, and that is
the answer rather than an omission — an endpoint carries no payload of its own
(the message lives in the blocked sender's TCB), a CNode holds capabilities, a
VSpace root holds mappings, an untyped holds unformed memory, and none of them is
a channel this model tracks. -/
def declassifyTargetHoldsContent (st : SystemState) (targetId : SeLe4n.ObjId) : Bool :=
  match st.getNotification? targetId with
  | some ntfn => ntfn.pendingBadge.isSome
  | none =>
    match st.getTcb? (SeLe4n.ThreadId.ofNat targetId.toNat) with
    | some tcb => tcb.pendingMessage.isSome
    | none => false

/-- WS-SM SM9.D.13a (PR #873 rounds 7 and 12): **the target a bare downgrade
released nothing into.**

A downgrade that released nothing must originate nothing.  Otherwise the target
takes a fresh, unsaturated identity, a later unrelated write **joins** rather than
replaces it, a delivery carries it onward, and a downgrade behind that carrier
reports a causal predecessor for content that never existed.  That is a
fictitious data dependency, the one thing SM9.D exists to remove — the syntactic
detector it replaced fired on causally unrelated hops, and a tag invented here
puts that failure back inside the causal check.  It is not free either:
`maxTaintTags` is 8, so invented identities crowd out real ones and can saturate a
value to `top`, which matches *every* later identity.

**The default is no-release, and that is the round-12 correction.**  This used to
enumerate the emptiness cases it knew — an idle notification, a message-less TCB —
and keep the origination for every other target, on the reasoning that a skip must
be licensed by positively established emptiness.  That reasoning is right for a
*clear*, where an unjustified removal loses real provenance; it is backwards for an
origination, where the unjustified direction is the extra tag.  And the enumeration
could only ever be a list of remembered kinds: `declassifyObjectFromCore` admits
every object kind that exists, so a downgrade of an endpoint, CNode, VSpace root or
untyped released nothing and originated anyway.

Inverting it fixes that class rather than the three instances of it found so far:
the release is established through `declassifyTargetHoldsContent`, and anything
that predicate cannot establish is bypassed.  A kind this model does not track
content for therefore bypasses **by construction**, and a future kind that does
carry content is bypassed until someone adds it to `contentTrackedFields` — at
which point `declassifyTargetHoldsContent_covers_every_tracked_field` stops
elaborating and names the branch they owe.  The safe default is the one you get by
forgetting.

Bypassed, not cleared: an object that *is* holding content keeps both the content
and its provenance, exactly as on the bound-signal path above. -/
def declassifyBypassedTarget (st : SystemState) (targetId : SeLe4n.ObjId) :
    List SeLe4n.ObjId :=
  if declassifyTargetHoldsContent st targetId then [] else [targetId]

/-- WS-SM SM9.D.13a (PR #873 round 12): **an object of a kind this model tracks no
content for releases nothing.**

The statement the enumerate-the-exceptions shape could not make.  Neither a
notification nor a TCB at that id means no branch of
`declassifyTargetHoldsContent` can establish a release, so the target is bypassed
— endpoints, CNodes, VSpace roots, untypeds, sched contexts and replies included,
and an absent object too (which the arm rejects anyway, so this only makes the
plan agree with the transition). -/
theorem declassifyBypassedTarget_of_untracked_kind (st : SystemState)
    (targetId : SeLe4n.ObjId)
    (hNtfn : st.getNotification? targetId = none)
    (hTcb : st.getTcb? (SeLe4n.ThreadId.ofNat targetId.toNat) = none) :
    declassifyBypassedTarget st targetId = [targetId] := by
  simp [declassifyBypassedTarget, declassifyTargetHoldsContent, hNtfn, hTcb]

/-- WS-SM SM9.D.13a (PR #873 round 12): **the reader covers every tracked content
field**, which is what makes the no-release default safe rather than merely
convenient.

`declassifyTargetHoldsContent` establishes a release from two reads: a TCB's
`pendingMessage`, and a notification's `pendingBadge`, the view over both of its
tracked fields (the flag decides it; a clear flag forces a zero word,
`Notification.pendingWord_cleared`).  If those were a *subset* of `contentTrackedFields` the default would silently drop
real provenance — the under-approximation this module must never make — so the two
have to stay in step.  Stated as an equality on the list rather than as prose:
adding a tracked field breaks this proof, and the fix is to give the
predicate the matching branch, not to edit the expected list. -/
theorem declassifyTargetHoldsContent_covers_every_tracked_field :
    contentTrackedFields =
      [("TCB", "pendingMessage"), ("Notification", "hasPendingBadge"),
       ("Notification", "pendingWord")] := rfl

/-- WS-SM SM9.D.13a (PR #873 round 7): the bare downgrade's bypassed list, at the
operand the arm reads.

Separate from `contentFlowBypassed` rather than an arm of it, because that
function is about what a *content-moving* delivery reached and `.declassify`
moves nothing — folding them would make "inert arms bypass nothing" unprovable
for the twenty-nine arms where it is still exactly true. -/
def declassifyBypassedTargets (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) : List SeLe4n.ObjId :=
  -- Total on `SyscallId` with no wildcard, like the three content-flow
  -- planners: a second bare-downgrade syscall added tomorrow must decide its
  -- idle-target list here or fail to elaborate.
  match decoded.syscallId with
  | .declassify =>
      match declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps with
      | some cap =>
          match cap.target with
          | .object targetId => declassifyBypassedTarget st targetId
          | _ => []
      | none => []
  | .send | .receive | .call | .reply | .replyRecv
  | .notificationSignal | .notificationWait | .declassifySignal
  | .cspaceMint | .cspaceCopy | .cspaceMove | .cspaceDelete | .cspaceRevoke
  | .untypedRetype
  | .vspaceMap | .vspaceUnmap | .serviceRegister | .serviceRevoke | .serviceQuery
  | .schedContextConfigure | .schedContextBind | .schedContextUnbind | .schedContextUnbindObject | .schedContextConsumed
    | .schedContextYieldTo | .irqHandlerAck | .irqControlGet | .irqHandlerSetNotification | .irqHandlerClear
    | .asidPoolAssign | .asidControlMakePool
  | .tcbSuspend | .tcbResume | .tcbSetPriority | .tcbSetMCPriority
  | .tcbSetIPCBuffer | .tcbSetAffinity | .tcbSetSpace | .pageTableMap | .pageTableUnmap | .yield | .tcbBindNotification
  | .tcbUnbindNotification | .mintReplyCap | .vspaceUnifyInstruction
  | .auditRead | .auditDrain => []

/-- WS-SM SM9.D.13a (PR #873 round 7): every arm but `.declassify` bypasses
nothing here — the fact `syscallTaintPlan_eq_inert` rests on. -/
@[simp] theorem declassifyBypassedTargets_of_ne (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (h : decoded.syscallId ≠ .declassify) :
    declassifyBypassedTargets st tid decoded = [] := by
  unfold declassifyBypassedTargets
  cases hSid : decoded.syscallId <;> simp_all

/-- WS-SM SM9.D.10: the objects a content-moving syscall's delivery bypassed. -/
def contentFlowBypassed (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) : List SeLe4n.ObjId :=
  match syscallOperandCap? st tid decoded.capAddr with
  | none => []
  | some cap =>
    -- Total on `SyscallId` with no wildcard, like its two planner siblings: a
    -- new delivering syscall must decide what its delivery bypasses or fail to
    -- elaborate.  Shape fallbacks stay per-arm wrong-capability refusals.
    match decoded.syscallId with
    | .notificationSignal =>
        match cap.target with
        | .object nid => signalBypassedNotification st nid
        | _ => []
    | .declassifySignal =>
        match declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps with
        | some tcap =>
          match tcap.target with
          | .object nid => signalBypassedNotification st nid
          | _ => []
        | none => []
    | .send | .receive | .call | .reply | .replyRecv | .notificationWait
    | .cspaceMint | .cspaceCopy | .cspaceMove | .cspaceDelete | .cspaceRevoke
  | .untypedRetype
    | .vspaceMap | .vspaceUnmap | .serviceRegister | .serviceRevoke | .serviceQuery
    | .schedContextConfigure | .schedContextBind | .schedContextUnbind | .schedContextUnbindObject | .schedContextConsumed
    | .schedContextYieldTo | .irqHandlerAck | .irqControlGet | .irqHandlerSetNotification | .irqHandlerClear
    | .asidPoolAssign | .asidControlMakePool
    | .tcbSuspend | .tcbResume | .tcbSetPriority | .tcbSetMCPriority
    | .tcbSetIPCBuffer | .tcbSetAffinity | .tcbSetSpace | .pageTableMap | .pageTableUnmap | .yield | .tcbBindNotification
    | .tcbUnbindNotification | .mintReplyCap | .vspaceUnifyInstruction
    | .declassify | .auditRead | .auditDrain => []

/-- WS-SM SM9.D.8 (**content-derived transport**): the transport objects a
content-moving syscall *empties*, so an object's taint reflects the content it
currently holds rather than everything that ever passed through it.

A `.notificationWait` consumes the whole pending badge, so the notification is
cleared once the waiter has read it; a signal delivered directly to a *waiter*
stores nothing, so its notification is cleared then too.  Endpoints never appear
here — they hold no content of their own (the message lives in the blocked
sender's TCB) and are not declared as taint sinks at all (`senderTaintEdges`),
so there is nothing on them to clear.

**The bound-delivery path is deliberately not a clear**, and the distinction is
load-bearing rather than fussy.  `boundDeliveryTarget?` requires only an empty
*waiter list* and a bound TCB parked on an endpoint — it says nothing about the
pending badge — and `notificationSignalBound` delivers into that TCB's
`pendingMessage` without touching the notification at all.  So a notification
that already holds a badge keeps it across a bound delivery, and clearing there
would discard the provenance of content the object still stores: a later
`.notificationWait` would then read that badge from an empty source and a
downgrade behind it would record no predecessor.  That is a *missed* chain, the
direction a detector must never err in, so the clear is restricted to the
ordering where delivery provably empties the object.  On the bound path with no
badge stored the clear would have been a no-op anyway
(`TaintMap.clearAt_eq_of_empty`), so nothing is lost by omitting it.

**The parked waiter is deliberately not cleared either.**  `notificationWait`
against an *idle* notification parks the caller and discards the
`pendingMessage` it still held (the atomic clear in `notificationWait`'s idle
branch), and the field going `none` invites the same content-derived reading —
but a TCB is a subject, not a transport, and its taint is *exposure*: the
message was staged into the caller's return frame at the delivering syscall's
boundary (`stageDeliveredMessage`), so the thread has observed the content and
everything it has computed since — this very wait included — derives from it.
Discarding the held copy does not un-observe it.  Clearing the waiter there
would erase provenance of content the thread actually read, and a later
downgrade by that thread would record no predecessor — a missed chain, the
direction this module must never err in.  `endpointReceiveDual`'s block path
discards a stale `pendingMessage` the same way and is not a clear for the same
reason; the only thing that may clear a TCB's taint is its own destruction,
the final delete's retire (`withTaintCleared`), which runs before its id can be
carved again. -/
def contentFlowClears (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) : List SeLe4n.ObjId :=
  match syscallOperandCap? st tid decoded.capAddr with
  | none => []
  | some cap =>
    -- Total on `SyscallId` with no wildcard, like `contentFlowEdges` above: a
    -- new content-moving syscall must decide its cleared transports here or
    -- fail to elaborate, so a consumed transport cannot silently keep stale
    -- provenance.  Shape fallbacks stay per-arm wrong-capability refusals.
    match decoded.syscallId with
    | .notificationWait =>
        match cap.target with
        | .object nid => [nid]
        | _ => []
    | .notificationSignal =>
        match cap.target with
        | .object nid => signalClearedNotification st nid
        | _ => []
    | .declassifySignal =>
        match declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps with
        | some tcap =>
          match tcap.target with
          | .object nid => signalClearedNotification st nid
          | _ => []
        | none => []
    | .send | .receive | .call | .reply | .replyRecv
    | .cspaceMint | .cspaceCopy | .cspaceMove | .cspaceDelete | .cspaceRevoke
  | .untypedRetype
    | .vspaceMap | .vspaceUnmap | .serviceRegister | .serviceRevoke | .serviceQuery
    | .schedContextConfigure | .schedContextBind | .schedContextUnbind | .schedContextUnbindObject | .schedContextConsumed
    | .schedContextYieldTo | .irqHandlerAck | .irqControlGet | .irqHandlerSetNotification | .irqHandlerClear
    | .asidPoolAssign | .asidControlMakePool
    | .tcbSuspend | .tcbResume | .tcbSetPriority | .tcbSetMCPriority
    | .tcbSetIPCBuffer | .tcbSetAffinity | .tcbSetSpace | .pageTableMap | .pageTableUnmap | .yield | .tcbBindNotification
    | .tcbUnbindNotification | .mintReplyCap | .vspaceUnifyInstruction
    | .declassify | .auditRead | .auditDrain => []

/-- WS-SM SM9.D.7: **the plan a syscall runs**, from its classification. -/
def syscallTaintPlan (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) : TaintPlan :=
  -- Set from its own classifier, not from the content-flow class: `.declassify`
  -- is `.inert` and records, so folding the two would silence exactly the arm
  -- whose whole purpose is to record.
  let originates := syscallRecordsDeclassification decoded.syscallId
  match contentFlowClass decoded.syscallId with
  -- PR #873 round 7: an inert arm still carries `bypassed`, because `.declassify`
  -- is inert *and* records — it releases the content an object already holds, so
  -- against an idle target it releases nothing and must originate nothing there.
  -- `contentFlowBypassed` is `[]` for every other inert arm.
  | .inert =>
      { edges := [], cleared := [], bypassed := [],
        noRelease := declassifyBypassedTargets st tid decoded,
        originates }
  | .movesContent => { edges := contentFlowEdges st tid decoded,
                       cleared := contentFlowClears st tid decoded,
                       bypassed := contentFlowBypassed st tid decoded,
                       originates }

/-- **A reply-receive's reply leg, as a plan of its own**: the edge from the
server to the caller its reply answers (`replyRecvReplyLegEdges`), nothing
cleared, bypassed or originated.  The flow a reply-receive whose reply was
delivered carries, whatever its receive leg then did. -/
def replyRecvReplyLegPlan (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) : TaintPlan :=
  { edges := replyRecvReplyLegEdges st tid decoded }

/-- **A reply-receive's receive leg, as a plan of its own**: the edges into the
receiver from its bound notification and from the head sender of the endpoint
it receives on (`receiverTaintEdges`), read on the state the receive runs on,
nothing cleared, bypassed or originated. -/
def replyRecvReceiveLegPlan (st : SystemState) (tid : SeLe4n.ThreadId)
    (epId : SeLe4n.ObjId) : TaintPlan :=
  { edges := receiverTaintEdges st tid epId }

/-- **The reply an answering reply-receive delivered, as a plan of its own**:
the one edge from the server to the caller its reply answered, nothing
cleared, bypassed or originated.  The flow a refused reply-receive carries
where its reply reached the caller. -/
noncomputable def replyRecvAnsweredPlan (prevCaller tid : SeLe4n.ThreadId) : TaintPlan :=
  { edges := [{ sink := prevCaller.toObjId, source := tid.toObjId }] }

/-- **The message a receive copied from the sender it took, as a plan of its
own**: the one edge from that sender into the receiver, nothing cleared,
bypassed or originated.  The flow a refused reply-receive carries where its
receive copied the sender's message; a bound notification's word is never
part of it, since no refusal delivers one. -/
noncomputable def replyRecvReceivedSenderPlan (tid sender : SeLe4n.ThreadId) : TaintPlan :=
  { edges := [{ sink := tid.toObjId, source := sender.toObjId }] }

/-- WS-SM SM9.D.7: an inert syscall plans no content movement — the property the
reach gate checks the *other* half of (that nothing it calls moves content
either).

Stated over the movement fields rather than as `= TaintPlan.inert`, because since
SM9.D.13a the plan also carries whether the arm can record a downgrade, and
`.declassify` is an inert arm that can.  Collapsing the two would have made this
theorem false for the one syscall the provenance layer exists for.

`bypassed` is back in, since PR #873 round 9 moved `.declassify`'s idle-target
list to `noRelease` where it belongs: a bypass says the released content went
somewhere else, and a bare downgrade of an idle target released none.  So no
inert arm bypasses anything, and `noRelease` — which `.declassify` alone can
populate — is the one movement-adjacent field this theorem cannot claim. -/
@[simp] theorem syscallTaintPlan_inert (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (h : contentFlowClass decoded.syscallId = .inert) :
    (syscallTaintPlan st tid decoded).edges = [] ∧
      (syscallTaintPlan st tid decoded).cleared = [] ∧
      (syscallTaintPlan st tid decoded).bypassed = [] := by
  simp [syscallTaintPlan, h]

/-- WS-SM SM9.D.13a: an inert arm that cannot record plans literally nothing —
the pre-SM9.D.13a statement, kept for the 30 arms it still holds of. -/
theorem syscallTaintPlan_eq_inert (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (h : contentFlowClass decoded.syscallId = .inert)
    (hRec : syscallRecordsDeclassification decoded.syscallId = false) :
    syscallTaintPlan st tid decoded = TaintPlan.inert := by
  have hNe : decoded.syscallId ≠ .declassify := by
    intro hEq; rw [hEq] at hRec; simp [syscallRecordsDeclassification] at hRec
  simp [syscallTaintPlan, h, hRec, hNe, TaintPlan.inert]

/-- WS-SM SM9.D.13a: the plan's recording flag **is** the syscall's classifier —
the tie that lets a consumer read either one. -/
@[simp] theorem syscallTaintPlan_originates (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) :
    (syscallTaintPlan st tid decoded).originates =
      syscallRecordsDeclassification decoded.syscallId := by
  simp only [syscallTaintPlan]
  cases h : contentFlowClass decoded.syscallId <;> simp

-- ============================================================================
-- §3  WS-SM SM9.D.12 / SM9.D.13a — applying a plan
-- ============================================================================

/-- WS-SM SM9.D.8: apply the declared flows, reading every source from the
**pre**-state table so the update is simultaneous rather than order-dependent. -/
def applyTaintFlow (pre : TaintMap) (edges : List TaintFlowEdge) (tbl : TaintMap) :
    TaintMap :=
  edges.foldl (fun t e => t.joinAt e.sink (pre e.source)) tbl

/-- WS-SM SM9.D.12: forget the provenance of every destroyed object. -/
def applyTaintClears (cleared : List SeLe4n.ObjId) (tbl : TaintMap) : TaintMap :=
  cleared.foldl (fun t o => t.clearAt o) tbl

/-- WS-SM SM9.D.13a: **the events this syscall recorded**, recovered from the
trail's own diff.

Guarded on the epoch: a drain removes a prefix and advances the epoch, so an
unchanged epoch is exactly the condition under which the post-trail extends the
pre-trail and `drop` names the appended suffix.  No syscall both drains and
appends, and the guard means a future one that did would originate nothing
rather than mis-attribute.

Diff-recovered rather than planned, so a *new* declassifying syscall originates
tags the day it lands: the record it writes is the whole specification of what
its downgrade released.

WS-ZA ZA5.10: stated over the pre-state's epoch and trail length, the two words
the syscall entry reads before the arm runs (`applySyscallTaintAfter`). -/
noncomputable def recordedSince (preEpoch preLength : Nat) (post : SystemState) :
    List DeclassificationEvent :=
  if preEpoch = post.declassificationAuditEpoch then
    post.declassificationAuditLog.drop preLength
  else []

/-- WS-ZA ZA5.10: **the events recorded since a pre-state's epoch and length**,
read off the ring's slots — the post-state's window from `preLength` on,
without building the trail.  `recordedSince` as compiled
(`recordedSince_eq_ring`). -/
def recordedSinceOfRing (preEpoch preLength : Nat) (post : SystemState) :
    List DeclassificationEvent :=
  if preEpoch = post.declassificationAudit.epoch then
    post.declassificationAudit.entriesFrom preLength
  else []

@[csimp] theorem recordedSince_eq_ring : @recordedSince = @recordedSinceOfRing := by
  funext preEpoch preLength post
  simp only [recordedSince, recordedSinceOfRing, AuditRing.entriesFrom_eq_drop,
    SystemState.declassificationAuditLog, SystemState.declassificationAuditEpoch]

/-- WS-SM SM9.D.13a: the events a commit from `pre` to `post` recorded — the
diff since `pre`'s epoch and trail length (`recordedSince`). -/
def newlyRecordedEvents (pre post : SystemState) : List DeclassificationEvent :=
  recordedSince pre.declassificationAuditEpoch pre.declassificationAudit.length post


/-- WS-SM SM9.D.13a: **on a pure append the diff IS the appended suffix.**

The characterisation the origination rests on, so "recovered from the trail's
own diff" is a checked fact rather than a reading of `drop`. -/
theorem newlyRecordedEvents_append (pre post : SystemState)
    (new : DeclassificationAuditLog)
    (hEpoch : pre.declassificationAuditEpoch = post.declassificationAuditEpoch)
    (hLog : post.declassificationAuditLog = pre.declassificationAuditLog ++ new) :
    newlyRecordedEvents pre post = new := by
  unfold newlyRecordedEvents recordedSince
  rw [if_pos hEpoch, hLog, ← AuditRing.length_toList]
  simp

/-- WS-SM SM9.D.13a: **a commit that advanced the epoch originates nothing.**

The drain is the only such commit, and it records no downgrade, so this is
exactly right for every commit the kernel can perform.  The direction matters
and is deliberate: a hypothetical future syscall that both drained and appended
would originate *nothing* rather than mis-attribute a suffix computed against a
trail whose prefix is gone — under-approximating where this module otherwise
over-approximates, which is why the epoch guard is stated here rather than left
to `drop`'s behaviour on a shortened list. -/
theorem newlyRecordedEvents_drained (pre post : SystemState)
    (hEpoch : pre.declassificationAuditEpoch ≠ post.declassificationAuditEpoch) :
    newlyRecordedEvents pre post = [] := by
  simp [newlyRecordedEvents, recordedSince, hEpoch]

/-- WS-SM SM9.D.13a: **a commit that only removes a prefix originates nothing** —
both branches of it.

`newlyRecordedEvents_drained` covers the interesting one, where the epoch moved.
The other is the one an inventory forgets: a drain of zero entries leaves the
trail and the epoch identical, so the epoch guard does *not* fire and the answer
has to come from `drop`'s own behaviour at the list's full length.  Stating both
together is what makes "a drain contributes no origination" a fact about the
transition rather than about the branch someone happened to check. -/
theorem newlyRecordedEvents_of_drop (pre post : SystemState) (k : Nat)
    (hLog : post.declassificationAuditLog = pre.declassificationAuditLog.drop k)
    (hEpoch : post.declassificationAuditEpoch = pre.declassificationAuditEpoch + k) :
    newlyRecordedEvents pre post = [] := by
  unfold newlyRecordedEvents recordedSince
  cases k with
  | zero =>
    have hEq : pre.declassificationAuditEpoch = post.declassificationAuditEpoch := by
      rw [hEpoch]; omega
    rw [if_pos hEq, hLog, ← AuditRing.length_toList]
    simp
  | succ k' =>
    have hNe : pre.declassificationAuditEpoch ≠ post.declassificationAuditEpoch := by
      rw [hEpoch]; omega
    rw [if_neg hNe]

/-- WS-SM SM9.D.13a: **the drain writes the trail and still originates nothing.**

The load-bearing exemption behind `syscallRecordsDeclassification .auditDrain =
false`.  The Tier-1 content-flow gate finds `.auditDrain` reaching a writer of
`declassificationAuditLog` — correctly, since the drain rewrites the field — and
would otherwise report it as an arm that records while claiming not to.  It does
not record: it removes a prefix and advances the epoch by exactly what it removed,
which is the `newlyRecordedEvents_of_drop` shape.  The gate's exemption cites this
theorem, so the exemption cannot outlive its justification. -/
theorem newlyRecordedEvents_auditDrain (ctx : GenericLabelingContext)
    (monitorClearance : Option SecurityDomain) (c : Concurrency.CoreId) (count : Nat)
    (st st' : SystemState) (n : Nat)
    (h : auditDrainVisiblePrefix ctx monitorClearance c count st = .ok (n, st')) :
    newlyRecordedEvents st st' = [] := by
  unfold auditDrainVisiblePrefix at h
  split at h
  · injection h with hPair
    injection hPair with _ hState
    rw [← hState]
    exact newlyRecordedEvents_of_drop _ _
      (min count st.declassificationAudit.length) (AuditRing.toList_dropFront _ _) rfl
  · exact absurd h (by simp)

/-- WS-SM SM9.D.13a: **a downgrade originates its own identity** — on the object
its content landed in, and on the subject that performed it.

The target because that is where the released content now lives; the actor
because a subject that released content at `t` and releases again later is a
laundering candidate, and without this the second downgrade would carry no
predecessor.

**Both premises fail together** (PR #873 round 9).  Each clause says "released
content", so an event that released none earns neither tag — and the two are
dropped as a pair, per event, rather than filtered afterwards by key: the
afterwards-filter cannot tell which event a `(subject, t)` pair came from, which
is how round 7 removed the target half and left the actor half naming an
identity its subject never released. -/
def originationTags (noRelease : List SeLe4n.ObjId)
    (events : List DeclassificationEvent) : List (SeLe4n.ObjId × Nat) :=
  events.flatMap fun e =>
    if noRelease.contains e.targetObject then []
    else [(e.targetObject, e.timestamp), (e.sourceSubject, e.timestamp)]

/-- WS-SM SM9.D.13a: apply the origination tags. -/
def applyOrigination (origins : List (SeLe4n.ObjId × Nat)) (tbl : TaintMap) : TaintMap :=
  origins.foldl (fun t p => t.joinAt p.1 (DeclassificationTaint.singleton p.2)) tbl

/-- WS-ZA ZA5.12: the origination seed at a key reads the map it seeds only at
that key. -/
theorem applyOrigination_congr_at {P Q : TaintMap} {k : SeLe4n.ObjId} :
    ∀ (origins : List (SeLe4n.ObjId × Nat)), P k = Q k →
      applyOrigination origins P k = applyOrigination origins Q k
  | [], h => h
  | p :: rest, h => by
      unfold applyOrigination
      rw [List.foldl_cons, List.foldl_cons]
      refine applyOrigination_congr_at (P := P.joinAt p.1 _) (Q := Q.joinAt p.1 _) rest ?_
      by_cases hk : k = p.1
      · subst hk; rw [TaintMap.joinAt_self, TaintMap.joinAt_self, h]
      · rw [TaintMap.joinAt_ne _ hk, TaintMap.joinAt_ne _ hk, h]

/-- WS-SM SM9.D.13a: **the diff, taken only when the syscall could have appended.**

`newlyRecordedEvents` costs two O(n) walks — `pre`'s length, then a `drop` of that
many off `post` — over a trail bounded only by SM9.A's 256-entry cliff, and the
entry applies a plan on *every* successful syscall.  Inert scheduling, CSpace and
VSpace calls, and the whole IPC path were paying for a diff that is provably empty
for them.

The skip is licensed, not assumed.  `syscallRecordsDeclassification` is total on
`SyscallId`, its set is pinned by `syscallRecordsDeclassification_iff`, and the
Tier-1 content-flow gate fails the build on any dispatch arm that reaches a writer
of `declassificationAuditLog` while classified as non-recording — so an arm is
skipped here only when it demonstrably has nothing to contribute.  For an arm that
*does* record, nothing changes: the tags are still recovered from the trail's own
diff, so what a downgrade originates is still the record it wrote, and a new
declassifying syscall still originates the day it lands. -/
def planOriginationTags (plan : TaintPlan) (pre post : SystemState) :
    List (SeLe4n.ObjId × Nat) :=
  if plan.originates then originationTags plan.noRelease (newlyRecordedEvents pre post) else []

/-- WS-SM SM9.D.13a: a recording plan takes the full diff — the gate is a skip for
the arms that cannot append, never a filter on what a recording one sees. -/
@[simp] theorem planOriginationTags_of_originates (plan : TaintPlan)
    (pre post : SystemState) (h : plan.originates = true) :
    planOriginationTags plan pre post
      = originationTags plan.noRelease (newlyRecordedEvents pre post) := by
  simp [planOriginationTags, h]

/-- WS-SM SM9.D.13a: a non-recording plan originates nothing, without reading the
trail at all. -/
@[simp] theorem planOriginationTags_of_not_originates (plan : TaintPlan)
    (pre post : SystemState) (h : plan.originates = false) :
    planOriginationTags plan pre post = [] := by
  simp [planOriginationTags, h]

/-- WS-SM SM9.D.13a: **the skip changes no result it was allowed to skip.**

The soundness statement in one line: whenever the commit really did append
nothing, the gated tags and the ungated diff agree — so on the 32 non-recording
arms the optimisation is an identity, and on a hypothetical arm that recorded
while classified `false` this is exactly the hypothesis the Tier-1 gate refuses
to let go unchecked. -/
theorem planOriginationTags_eq_of_no_events (plan : TaintPlan) (pre post : SystemState)
    (h : plan.originates = false → newlyRecordedEvents pre post = []) :
    planOriginationTags plan pre post
      = originationTags plan.noRelease (newlyRecordedEvents pre post) := by
  unfold planOriginationTags
  cases hp : plan.originates with
  | true => rfl
  | false => rw [h hp]; simp [originationTags]

/-! ### WS-ZA ZA5.11 / ZA5.12: the step, its guard and its word writes

The taint lives in the object it describes: a thread's or a notification's
taint words (`TCB.taintWords`, `Notification.taintWords`), and since ZA5.12 it
lives nowhere else — `SystemState.declassificationTaint` reads it off the
store.  The step is a fold of per-key joins and clears on the words, each
written in the key's slot (`RHTable.mapValueAt`): a join's words are the join
of the slot's words and the source's (`KernelObject.joinTaintWords`, compiled
on scalars, `TaintWords.join_eq_flat`), a clear writes the carved words.  A
join whose source words name no provenance and a clear of words naming none
are elided before anything else is read, so a step with nothing to move is the
identity and an untainted IPC writes nothing.

**The guard.**  Content only lives in a holder — a thread's `pendingMessage` or
a notification's badge (`contentTrackedFields`) — so a flow or an origination
whose key the committed state does not hold as a thread or a notification
lands on nothing: the slot write leaves every other kind as it is
(`KernelObject.withTaintWords`), and a key with no object is not written.  A
key with no holder reads the empty taint, so an id carved again starts clean.
`taintHolderAt_false_no_content` is the companion that says such a key holds
no tracked content. -/
/-- WS-ZA ZA5.11: **the committed state holds taint words at `k`** — a thread or
a notification is stored there.  A kind-agnostic read (`getObject?`); compiled,
the lookup's `some` meets the match and is never built. -/
@[inline] def taintHolderAt (st : SystemState) (k : SeLe4n.ObjId) : Bool :=
  objHoldsTaint (st.getObject? k)

/-- WS-ZA ZA5.11 (**the guard's companion**): a key the guard drops holds no
tracked content — no thread (so no `pendingMessage`) and no notification (so no
badge) is stored there. -/
theorem taintHolderAt_false_no_content {st : SystemState} {k : SeLe4n.ObjId}
    (h : taintHolderAt st k = false) :
    (∀ t : TCB, st.objects[k]? ≠ some (.tcb t)) ∧
      (∀ n : Notification, st.objects[k]? ≠ some (.notification n)) := by
  unfold taintHolderAt SystemState.getObject? at h
  refine ⟨fun t ht => ?_, fun n hn => ?_⟩
  · rw [ht] at h; cases h
  · rw [hn] at h; cases h

/-- WS-ZA ZA5.11: the plan's flows whose sink the committed state holds. -/
@[inline] def liveTaintEdges (post : SystemState) (edges : List TaintFlowEdge) :
    List TaintFlowEdge :=
  edges.filter (fun e => taintHolderAt post e.sink)

/-- WS-ZA ZA5.11: the origination tags the final pass applies — those landing
on a holder, past the cleared and bypassed keys (`applySyscallTaint`). -/
@[inline] def liveOriginationTags (plan : TaintPlan) (post : SystemState)
    (origins : List (SeLe4n.ObjId × Nat)) : List (SeLe4n.ObjId × Nat) :=
  origins.filter (fun p => taintHolderAt post p.1 && !(plan.cleared ++ plan.bypassed).contains p.1)

/-- A key no flow of the plan sinks into is sunk by none of its live flows. -/
theorem liveTaintEdges_not_mem_sinks (post : SystemState) {edges : List TaintFlowEdge}
    {o : SeLe4n.ObjId} (h : o ∉ edges.map (·.sink)) :
    o ∉ (liveTaintEdges post edges).map (·.sink) := fun hm => by
  obtain ⟨e, he, hEo⟩ := List.mem_map.mp hm
  exact h (List.mem_map.mpr ⟨e, (List.mem_filter.mp he).1, hEo⟩)

/-- WS-ZA ZA5.11 (**the guard drops nothing live**): every flow the plan
declares is applied, or its sink holds no tracked content in the committed
state — so the guard cannot hide a flow into a thread or a notification. -/
theorem liveTaintEdges_mem_or_no_content (post : SystemState) {edges : List TaintFlowEdge}
    {e : TaintFlowEdge} (h : e ∈ edges) :
    e ∈ liveTaintEdges post edges ∨
      ((∀ t : TCB, post.objects[e.sink]? ≠ some (.tcb t)) ∧
        (∀ n : Notification, post.objects[e.sink]? ≠ some (.notification n))) := by
  cases hL : taintHolderAt post e.sink with
  | true => exact .inl (List.mem_filter.mpr ⟨h, hL⟩)
  | false => exact .inr (taintHolderAt_false_no_content hL)

/-- WS-ZA ZA5.11: **the taint the step leaves**: flows (sources read from the
origination-seeded pre-state taint), then clears, then origination — the flows and
the originations on the keys the committed state holds as a thread or a
notification (the guard). -/
def taintStepTable (plan : TaintPlan) (origins : List (SeLe4n.ObjId × Nat))
    (preTaint : TaintMap) (post : SystemState) : TaintMap :=
  applyOrigination (liveOriginationTags plan post origins)
    (applyTaintClears plan.cleared
      (applyTaintFlow (applyOrigination origins preTaint)
        (liveTaintEdges post plan.edges) post.declassificationTaint))

/-- WS-ZA ZA5.11: **one key's slot rewritten in place** by `f`, the store's
in-place slot write (`RHTable.mapValueAt`, the run queue's link write) — no
probe for a free slot, no resize, and a frame that holds on every table.  An
absent key is left as it is. -/
@[inline] def _root_.SeLe4n.Model.SystemState.mapObjectAt (s : SystemState)
    (k : SeLe4n.ObjId) (f : KernelObject → KernelObject) : SystemState :=
  { s with objects := s.objects.mapValueAt k f }

/-- One slot write, at every key: the key it names is its object rewritten,
every other key is as it was — on every table. -/
theorem _root_.SeLe4n.Model.SystemState.mapObjectAt_objects (s : SystemState)
    (k j : SeLe4n.ObjId) (f : KernelObject → KernelObject) :
    (s.mapObjectAt k f).objects[j]? =
      (if k = j then (s.objects[j]?).map f else s.objects[j]?) := by
  unfold SystemState.mapObjectAt
  simp only [RHTable_getElem?_eq_get?, SeLe4n.Kernel.RobinHood.RHTable.get?_mapValueAt,
    beq_iff_eq]

theorem _root_.SeLe4n.Model.SystemState.mapObjectAt_invExt {s : SystemState}
    (hInv : s.objects.invExt) (k : SeLe4n.ObjId) (f : KernelObject → KernelObject) :
    (s.mapObjectAt k f).objects.invExt :=
  SeLe4n.Kernel.RobinHood.RHTable.mapValueAt_invExt _ _ _ hInv

/-- WS-ZA ZA5.12: **a slot write that moves only taint words** keeps the store
equal off its taint words (`SystemState.objectsAgreeOffTaint`). -/
theorem _root_.SeLe4n.Model.SystemState.mapObjectAt_objectsAgreeOffTaint (s : SystemState)
    (k : SeLe4n.ObjId) (f : KernelObject → KernelObject)
    (hf : ∀ o, (f o).eraseTaint = o.eraseTaint) : s.objectsAgreeOffTaint (s.mapObjectAt k f) :=
  fun j => by
    rw [SystemState.mapObjectAt_objects]
    split
    · simp only [Option.map_map, Function.comp_def, hf]
    · rfl

/-- Erasing an object's taint words keeps its kind. -/
@[simp] theorem _root_.SeLe4n.Model.KernelObject.objectType_eraseTaint (o : KernelObject) :
    o.eraseTaint.objectType = o.objectType := by
  cases o <;> rfl

/-- WS-ZA ZA5.12: a store equal off its taint words, under the same lifecycle
metadata, keeps the metadata consistent with the store: no taint write changes
an object's kind. -/
theorem _root_.SeLe4n.Model.SystemState.objectsAgreeOffTaint.objectTypeMetadataConsistent
    {st st' : SystemState} (h : st.objectsAgreeOffTaint st') (hL : st'.lifecycle = st.lifecycle)
    (hC : st.objectTypeMetadataConsistent) : st'.objectTypeMetadataConsistent := by
  intro oid
  have e := congrArg (Option.map KernelObject.objectType) (h oid)
  simp only [Option.map_map, Function.comp_def, KernelObject.objectType_eraseTaint] at e
  unfold SystemState.lookupObjectTypeMeta at *
  rw [hL, e]
  exact hC oid

@[simp] theorem _root_.SeLe4n.Model.SystemState.mapObjectAt_size (s : SystemState)
    (k : SeLe4n.ObjId) (f : KernelObject → KernelObject) :
    (s.mapObjectAt k f).objects.size = s.objects.size :=
  SeLe4n.Kernel.RobinHood.RHTable.mapValueAt_size _ _ _

/-- WS-UC UC3: a taint write keeps the object table's capacity. -/
@[simp] theorem _root_.SeLe4n.Model.SystemState.mapObjectAt_capacity (s : SystemState)
    (k : SeLe4n.ObjId) (f : KernelObject → KernelObject) :
    (s.mapObjectAt k f).objects.capacity = s.objects.capacity :=
  SeLe4n.Kernel.RobinHood.RHTable.mapValueAt_capacity _ _ _

/-- WS-ZA ZA5.12: **the slot's words name no provenance**, read on scalars at
one probe (`taintEmptyAt_eq`): the clear's elision, building no words. -/
@[inline] def taintEmptyAt (s : SystemState) (k : SeLe4n.ObjId) : Bool :=
  match s.getObject? k with
  | some (.tcb t) => t.taintCount == 0 && !t.taintSaturated
  | some (.notification n) => n.taintCount == 0 && !n.taintSaturated
  | some _ | none => true

theorem taintEmptyAt_eq (s : SystemState) (k : SeLe4n.ObjId) :
    taintEmptyAt s k = (s.taintWordsAt k).isEmpty := by
  unfold taintEmptyAt SystemState.taintWordsAt
  rcases s.getObject? k with _ | o
  · rfl
  · cases o <;> rfl

/-- The taint at a key whose words name none is the empty taint. -/
theorem declassificationTaint_of_taintEmptyAt {s : SystemState} {k : SeLe4n.ObjId}
    (h : taintEmptyAt s k = true) : s.declassificationTaint k = DeclassificationTaint.empty := by
  rw [taintEmptyAt_eq] at h
  exact (TaintWords.decode_eq_empty_iff _).mpr h

/-- WS-ZA ZA5.12: the object a capture reads where the store holds none: an
endpoint, which holds no taint words.  A constant, built once when the module
is initialised, so the absent key's read builds nothing. -/
def taintFreeObject : KernelObject := .endpoint {}

/-- WS-ZA ZA5.12: **the object a capture reads its source's words from** — the
object stored at `k`, or, where none is, `taintFreeObject`.  One probe, whose
`Option` the match consumes. -/
@[inline] def taintSourceObjectAt (s : SystemState) (k : SeLe4n.ObjId) : KernelObject :=
  match s.getObject? k with
  | some o => o
  | none => taintFreeObject

theorem taintSourceObjectAt_taintWords (s : SystemState) (k : SeLe4n.ObjId) :
    (taintSourceObjectAt s k).taintWords = s.taintWordsAt k := by
  unfold taintSourceObjectAt SystemState.taintWordsAt
  rcases s.getObject? k with _ | o <;> rfl

/-- One field of an object's taint words, read on its own (`taintWordTag0_eq`). -/
@[inline] def taintWordTag0 (o : KernelObject) : UInt64 :=
  match o with
  | .tcb t => t.taintTag0
  | .notification n => n.taintTag0
  | .endpoint _ | .reply _ | .cnode _ | .vspaceRoot _ | .untyped _ | .schedContext _
  | .frame _ | .pageTable _ | .asidPool _ => 0

theorem taintWordTag0_eq (o : KernelObject) : taintWordTag0 o = o.taintWords.tag0 := by
  cases o <;> rfl

/-- One field of an object's taint words, read on its own (`taintWordTag1_eq`). -/
@[inline] def taintWordTag1 (o : KernelObject) : UInt64 :=
  match o with
  | .tcb t => t.taintTag1
  | .notification n => n.taintTag1
  | .endpoint _ | .reply _ | .cnode _ | .vspaceRoot _ | .untyped _ | .schedContext _
  | .frame _ | .pageTable _ | .asidPool _ => 0

theorem taintWordTag1_eq (o : KernelObject) : taintWordTag1 o = o.taintWords.tag1 := by
  cases o <;> rfl

/-- One field of an object's taint words, read on its own (`taintWordTag2_eq`). -/
@[inline] def taintWordTag2 (o : KernelObject) : UInt64 :=
  match o with
  | .tcb t => t.taintTag2
  | .notification n => n.taintTag2
  | .endpoint _ | .reply _ | .cnode _ | .vspaceRoot _ | .untyped _ | .schedContext _
  | .frame _ | .pageTable _ | .asidPool _ => 0

theorem taintWordTag2_eq (o : KernelObject) : taintWordTag2 o = o.taintWords.tag2 := by
  cases o <;> rfl

/-- One field of an object's taint words, read on its own (`taintWordTag3_eq`). -/
@[inline] def taintWordTag3 (o : KernelObject) : UInt64 :=
  match o with
  | .tcb t => t.taintTag3
  | .notification n => n.taintTag3
  | .endpoint _ | .reply _ | .cnode _ | .vspaceRoot _ | .untyped _ | .schedContext _
  | .frame _ | .pageTable _ | .asidPool _ => 0

theorem taintWordTag3_eq (o : KernelObject) : taintWordTag3 o = o.taintWords.tag3 := by
  cases o <;> rfl

/-- One field of an object's taint words, read on its own (`taintWordTag4_eq`). -/
@[inline] def taintWordTag4 (o : KernelObject) : UInt64 :=
  match o with
  | .tcb t => t.taintTag4
  | .notification n => n.taintTag4
  | .endpoint _ | .reply _ | .cnode _ | .vspaceRoot _ | .untyped _ | .schedContext _
  | .frame _ | .pageTable _ | .asidPool _ => 0

theorem taintWordTag4_eq (o : KernelObject) : taintWordTag4 o = o.taintWords.tag4 := by
  cases o <;> rfl

/-- One field of an object's taint words, read on its own (`taintWordTag5_eq`). -/
@[inline] def taintWordTag5 (o : KernelObject) : UInt64 :=
  match o with
  | .tcb t => t.taintTag5
  | .notification n => n.taintTag5
  | .endpoint _ | .reply _ | .cnode _ | .vspaceRoot _ | .untyped _ | .schedContext _
  | .frame _ | .pageTable _ | .asidPool _ => 0

theorem taintWordTag5_eq (o : KernelObject) : taintWordTag5 o = o.taintWords.tag5 := by
  cases o <;> rfl

/-- One field of an object's taint words, read on its own (`taintWordTag6_eq`). -/
@[inline] def taintWordTag6 (o : KernelObject) : UInt64 :=
  match o with
  | .tcb t => t.taintTag6
  | .notification n => n.taintTag6
  | .endpoint _ | .reply _ | .cnode _ | .vspaceRoot _ | .untyped _ | .schedContext _
  | .frame _ | .pageTable _ | .asidPool _ => 0

theorem taintWordTag6_eq (o : KernelObject) : taintWordTag6 o = o.taintWords.tag6 := by
  cases o <;> rfl

/-- One field of an object's taint words, read on its own (`taintWordTag7_eq`). -/
@[inline] def taintWordTag7 (o : KernelObject) : UInt64 :=
  match o with
  | .tcb t => t.taintTag7
  | .notification n => n.taintTag7
  | .endpoint _ | .reply _ | .cnode _ | .vspaceRoot _ | .untyped _ | .schedContext _
  | .frame _ | .pageTable _ | .asidPool _ => 0

theorem taintWordTag7_eq (o : KernelObject) : taintWordTag7 o = o.taintWords.tag7 := by
  cases o <;> rfl

/-- One field of an object's taint words, read on its own (`taintWordCount_eq`). -/
@[inline] def taintWordCount (o : KernelObject) : Nat :=
  match o with
  | .tcb t => t.taintCount
  | .notification n => n.taintCount
  | .endpoint _ | .reply _ | .cnode _ | .vspaceRoot _ | .untyped _ | .schedContext _
  | .frame _ | .pageTable _ | .asidPool _ => 0

theorem taintWordCount_eq (o : KernelObject) : taintWordCount o = o.taintWords.count := by
  cases o <;> rfl

/-- One field of an object's taint words, read on its own (`taintWordSaturated_eq`). -/
@[inline] def taintWordSaturated (o : KernelObject) : Bool :=
  match o with
  | .tcb t => t.taintSaturated
  | .notification n => n.taintSaturated
  | .endpoint _ | .reply _ | .cnode _ | .vspaceRoot _ | .untyped _ | .schedContext _
  | .frame _ | .pageTable _ | .asidPool _ => false

theorem taintWordSaturated_eq (o : KernelObject) : taintWordSaturated o = o.taintWords.saturated := by
  cases o <;> rfl

/-- WS-ZA ZA5.12: **a source's words, captured as scalars before the arm** —
the ten fields of the words stored at `k` (`SystemState.taintWordsAt`), handed
to `f` one by one, read off the object at one probe.  What a compiled
dispatcher reads of the pre-state's taint: `f` runs the arm and the taint step,
so the arm owns the state it writes and the capture builds no `TaintWords`
(`withTaintWordsAt_eq`).  `f` is applied once, each field read on its own off
the one object, so the compiler has no branch to share the arm between and
builds no closure over the words. -/
@[inline] def withTaintWordsAt {α : Sort _} (s : SystemState) (k : SeLe4n.ObjId)
    (f : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
      Nat → Bool → α) : α :=
  let o := taintSourceObjectAt s k
  f (taintWordTag0 o) (taintWordTag1 o) (taintWordTag2 o) (taintWordTag3 o) (taintWordTag4 o)
    (taintWordTag5 o) (taintWordTag6 o) (taintWordTag7 o) (taintWordCount o)
    (taintWordSaturated o)

/-- The capture hands `f` the fields of the words stored at `k`. -/
theorem withTaintWordsAt_eq {α : Sort _} (s : SystemState) (k : SeLe4n.ObjId)
    (f : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
      Nat → Bool → α) :
    withTaintWordsAt s k f =
      f (s.taintWordsAt k).tag0 (s.taintWordsAt k).tag1 (s.taintWordsAt k).tag2
        (s.taintWordsAt k).tag3 (s.taintWordsAt k).tag4 (s.taintWordsAt k).tag5
        (s.taintWordsAt k).tag6 (s.taintWordsAt k).tag7 (s.taintWordsAt k).count
        (s.taintWordsAt k).saturated := by
  simp only [withTaintWordsAt, taintWordTag0_eq, taintWordTag1_eq, taintWordTag2_eq,
    taintWordTag3_eq, taintWordTag4_eq, taintWordTag5_eq, taintWordTag6_eq, taintWordTag7_eq,
    taintWordCount_eq, taintWordSaturated_eq, taintSourceObjectAt_taintWords]

/-- A capture's ten fields rebuild the words they were read from. -/
@[simp] theorem TaintWords.mk_fields (w : TaintWords) :
    (⟨w.tag0, w.tag1, w.tag2, w.tag3, w.tag4, w.tag5, w.tag6, w.tag7, w.count,
      w.saturated⟩ : TaintWords) = w := rfl

/-- WS-ZA ZA5.12 (**the decode lemma**): the words captured at `k` decode to
the pre-state's taint there — what discharges the source hypothesis of every
fused taint step's compiled-equals-specification proof. -/
theorem decode_taintWordsAt (s : SystemState) (k : SeLe4n.ObjId) :
    (s.taintWordsAt k).decode = s.declassificationTaint k := rfl

/-- WS-ZA ZA5.12: **the slot write of one join, out of line**: the source's
words reach it as scalars, and the slot's rewrite (`KernelObject.joinTaintScalars`)
is the table write's own argument, so the write is specialised to it and no
closure over the words is built — inlined into an arm, the rewrite was floated
above the arm as a closure the generic table write then called. -/
@[noinline] def _root_.SeLe4n.Model.SystemState.joinTaintScalarsAt (s : SystemState)
    (k : SeLe4n.ObjId) (t0 t1 t2 t3 t4 t5 t6 t7 : UInt64) (c : Nat) (sat : Bool) :
    SystemState :=
  s.mapObjectAt k (·.joinTaintScalars t0 t1 t2 t3 t4 t5 t6 t7 c sat)

/-- WS-ZA ZA5.12: **one join**: `w`'s taint joins the words at `k`, written in
the key's slot (`KernelObject.joinTaintWords`) — a thread or a notification;
every other kind, and an absent key, is left as it is (the guard).  The
elision comes first: words that name no provenance read nothing and write
nothing.  Compiled, the source words reach the slot's join as scalars
(`KernelObject.joinTaintScalars`), so the step builds no `TaintWords`. -/
@[inline] def joinTaintAt (s : SystemState) (k : SeLe4n.ObjId) (w : TaintWords) : SystemState :=
  if w.isEmpty then s
  else
    let t0 := w.tag0
    let t1 := w.tag1
    let t2 := w.tag2
    let t3 := w.tag3
    let t4 := w.tag4
    let t5 := w.tag5
    let t6 := w.tag6
    let t7 := w.tag7
    let c := w.count
    let sat := w.saturated
    s.joinTaintScalarsAt k t0 t1 t2 t3 t4 t5 t6 t7 c sat

/-- `joinTaintAt` read as the slot write it is. -/
theorem joinTaintAt_eq (s : SystemState) (k : SeLe4n.ObjId) (w : TaintWords) :
    joinTaintAt s k w = if w.isEmpty then s else s.mapObjectAt k (·.joinTaintWords w) := by
  unfold joinTaintAt
  rfl

/-- WS-ZA ZA5.12: **one clear**: the words at `k` carved clean, elided when they
name no provenance (`taintEmptyAt`).  A clear is not guarded: it writes the
carved words, which a key holding none already reads. -/
@[inline] def clearTaintAt (s : SystemState) (k : SeLe4n.ObjId) : SystemState :=
  if taintEmptyAt s k then s else s.mapObjectAt k (·.withTaintWords {})

/-- WS-ZA ZA5.12: **a join reads only what the words decode to**: two source
words naming one taint join alike. -/
theorem joinTaintAt_congr (s : SystemState) (k : SeLe4n.ObjId) {w v : TaintWords}
    (h : w.decode = v.decode) : joinTaintAt s k w = joinTaintAt s k v := by
  have hE : w.isEmpty = v.isEmpty := by
    rw [Bool.eq_iff_iff, ← TaintWords.decode_eq_empty_iff, ← TaintWords.decode_eq_empty_iff, h]
  rw [joinTaintAt_eq, joinTaintAt_eq, hE]
  have hF : (fun o : KernelObject => o.joinTaintWords w) = (·.joinTaintWords v) := by
    funext o
    unfold KernelObject.joinTaintWords TaintWords.join
    rw [h]
  rw [hF]

/-- WS-ZA ZA5.12: a join of a taint's own words is the join of any words naming
it (`joinTaintAt_congr`, `DeclassificationTaint.decode_toWords`). -/
theorem joinTaintAt_toWords (s : SystemState) (k : SeLe4n.ObjId) (w : TaintWords) :
    joinTaintAt s k w.decode.toWords = joinTaintAt s k w :=
  joinTaintAt_congr s k (DeclassificationTaint.decode_toWords _)

/-- A join of a taint's words is the join of any words decoding to it — how a
fused step's captured words stand in for the specification's source taint. -/
theorem joinTaintAt_toWords_of_decode (s : SystemState) (k : SeLe4n.ObjId)
    {T : DeclassificationTaint} {w : TaintWords} (h : w.decode = T) :
    joinTaintAt s k T.toWords = joinTaintAt s k w :=
  joinTaintAt_congr s k (by rw [DeclassificationTaint.decode_toWords, h])

/-- The object of the thread a taint code names (`SeLe4n.ThreadId.optCode`'s
`s + 1` for thread `s`); for the code `0`, naming none, the object of thread
`0`, which a step taking that code never reads. -/
@[inline] def threadObjOfCode (code : Nat) : SeLe4n.ObjId :=
  (⟨code - 1⟩ : SeLe4n.ThreadId).toObjId

/-- The object of the notification a bound-signal code names
(`boundSignalTaintCode`'s `k + 1` for the notification `⟨k⟩`); for the code `0`,
naming none, the object `⟨0⟩`, which a step taking that code never reads. -/
@[inline] def notifObjOfCode (code : Nat) : SeLe4n.ObjId := ⟨code - 1⟩

/-- The send's taint step, without the plan: the sender's words `wT`, captured
before the arm, join the receiver's taint words (`sendTaintStep_eq`).  It builds
no edge list and no plan record. -/
@[inline] def sendTaintStep (headCode : Nat) (_tid : SeLe4n.ThreadId)
    (wT : TaintWords) (post : SystemState) : SystemState :=
  match headCode with
  | r + 1 =>
      let receiver : SeLe4n.ThreadId := ⟨r⟩
      joinTaintAt post receiver.toObjId wT
  | 0 => post

/-- The receive's taint step, without the plan: the bound notification's words
`wN`, captured before the arm at `notifObjOfCode signalCode`, then the sender's
words `wS`, captured at `threadObjOfCode sourceCode`, join the receiver's taint
words in the order the plan lists their edges (`receiveTaintStep_eq`). -/
@[inline] def receiveTaintStep (signalCode sourceCode : Nat) (tid : SeLe4n.ThreadId)
    (wN wS : TaintWords) (post : SystemState) : SystemState :=
  let p := match signalCode with
    | .succ _ => joinTaintAt post tid.toObjId wN
    | 0 => post
  match sourceCode with
  | .succ _ => joinTaintAt p tid.toObjId wS
  | 0 => p

/-- WS-ZA ZA5.11: **the taint step** — flows, then clears, then origination
(the cleared and bypassed keys left out), each a join or a clear of the words
of its key.  The flows' sources are read from `preTaint`, the pre-state's
taint seeded with this commit's originations. -/
def applyTaintStep (plan : TaintPlan) (origins : List (SeLe4n.ObjId × Nat))
    (preTaint : TaintMap) (post : SystemState) : SystemState :=
  let seed := applyOrigination origins preTaint
  let s₁ := plan.edges.foldl (fun s e => joinTaintAt s e.sink (seed e.source).toWords) post
  let s₂ := plan.cleared.foldl clearTaintAt s₁
  (origins.filter (fun p => !(plan.cleared ++ plan.bypassed).contains p.1)).foldl
    (fun s p => joinTaintAt s p.1 (TaintWords.singletonWords p.2)) s₂

/-- The taint a slot reads after a join: the joined taint at a holder, the
empty taint elsewhere. -/
theorem objTaint_map_joinTaintWords (o : Option KernelObject) (w : TaintWords) :
    objTaint (o.map (·.joinTaintWords w)) =
      if objHoldsTaint o then DeclassificationTaint.join (objTaint o) w.decode
      else DeclassificationTaint.empty := by
  cases o with
  | none => rfl
  | some o =>
    simp only [Option.map_some, objHoldsTaint_some]
    cases hH : o.holdsTaint with
    | true =>
      show ((o.joinTaintWords w).taintWords).decode = _
      unfold KernelObject.joinTaintWords
      rw [KernelObject.taintWords_withTaintWords hH]
      unfold TaintWords.join
      rw [DeclassificationTaint.decode_toWords]
      rfl
    | false =>
      show ((o.joinTaintWords w).taintWords).decode = _
      rw [KernelObject.taintWords_of_not_holdsTaint
        (by rw [KernelObject.holdsTaint_joinTaintWords]; exact hH)]
      rfl

/-- The taint a slot reads after the carved words are written: the empty taint. -/
theorem objTaint_map_eraseTaint (o : Option KernelObject) :
    objTaint (o.map (·.withTaintWords {})) = DeclassificationTaint.empty := by
  cases o with
  | none => rfl
  | some o =>
    show ((o.withTaintWords {}).taintWords).decode = _
    cases hH : o.holdsTaint with
    | true => rw [KernelObject.taintWords_withTaintWords hH]; rfl
    | false =>
      rw [KernelObject.taintWords_of_not_holdsTaint
        (by rw [KernelObject.holdsTaint_withTaintWords]; exact hH)]
      rfl

/-- A slot write that keeps every kind keeps every key's holder probe. -/
theorem taintHolderAt_mapObjectAt (s : SystemState) (k j : SeLe4n.ObjId)
    {f : KernelObject → KernelObject} (hf : ∀ o, (f o).holdsTaint = o.holdsTaint) :
    taintHolderAt (s.mapObjectAt k f) j = taintHolderAt s j := by
  unfold taintHolderAt SystemState.getObject?
  rw [SystemState.mapObjectAt_objects]
  split
  · cases s.objects[j]? with
    | none => rfl
    | some o => simp only [Option.map_some, objHoldsTaint_some, hf]
  · rfl

theorem joinTaintAt_declassificationTaint (s : SystemState) (k : SeLe4n.ObjId)
    (w : TaintWords) :
    (joinTaintAt s k w).declassificationTaint =
      if taintHolderAt s k then s.declassificationTaint.joinAt k w.decode
      else s.declassificationTaint := by
  rw [joinTaintAt_eq]
  by_cases hE : w.isEmpty = true
  · rw [if_pos hE, (TaintWords.decode_eq_empty_iff w).mpr hE,
      TaintMap.joinAt_eq_of_join_eq _ _ _ (DeclassificationTaint.join_empty _)]
    split <;> rfl
  · rw [if_neg hE]
    funext j
    rw [SystemState.taintStored, SystemState.mapObjectAt_objects]
    by_cases hj : k = j
    · subst hj
      rw [if_pos rfl, objTaint_map_joinTaintWords]
      unfold taintHolderAt SystemState.getObject?
      split
      · next hH => rw [TaintMap.joinAt_self, SystemState.taintStored]
      · next hH =>
        rw [SystemState.taintStored, objTaint_of_not_holds (by simpa using hH)]
    · rw [if_neg hj, ← SystemState.taintStored]
      split
      · rw [TaintMap.joinAt_ne _ (Ne.symm hj)]
      · rfl

theorem clearTaintAt_declassificationTaint (s : SystemState) (k : SeLe4n.ObjId) :
    (clearTaintAt s k).declassificationTaint = s.declassificationTaint.clearAt k := by
  unfold clearTaintAt
  split
  · next hE => exact (TaintMap.clearAt_eq_of_empty _ _ (declassificationTaint_of_taintEmptyAt hE)).symm
  · funext j
    rw [SystemState.taintStored, SystemState.mapObjectAt_objects]
    by_cases hj : k = j
    · subst hj; rw [if_pos rfl, objTaint_map_eraseTaint, TaintMap.clearAt_self]
    · rw [if_neg hj, ← SystemState.taintStored, TaintMap.clearAt_ne _ (Ne.symm hj)]

@[simp] theorem taintHolderAt_joinTaintAt (s : SystemState) (k j : SeLe4n.ObjId)
    (w : TaintWords) : taintHolderAt (joinTaintAt s k w) j = taintHolderAt s j := by
  rw [joinTaintAt_eq]
  split
  · rfl
  · exact taintHolderAt_mapObjectAt _ _ _ (KernelObject.holdsTaint_joinTaintWords · w)

@[simp] theorem taintHolderAt_clearTaintAt (s : SystemState) (k j : SeLe4n.ObjId) :
    taintHolderAt (clearTaintAt s k) j = taintHolderAt s j := by
  unfold clearTaintAt
  split
  · rfl
  · exact taintHolderAt_mapObjectAt _ _ _ (KernelObject.holdsTaint_withTaintWords · {})

/-- A relation every step keeps is kept by a fold of steps. -/
theorem foldl_taintStep_rel (R : SystemState → SystemState → Prop)
    (hRefl : ∀ s, R s s) (hTrans : ∀ a b c, R a b → R b c → R a c) ⦃α : Type⦄
    (f : SystemState → α → SystemState) (hf : ∀ s a, R s (f s a)) :
    ∀ (L : List α) (s : SystemState), R s (L.foldl f s)
  | [], s => hRefl s
  | a :: L, s => hTrans _ _ _ (hf s a) (foldl_taintStep_rel R hRefl hTrans f hf L (f s a))

/-- A fold of guarded joins writes the taint the guarded fold of `joinAt`
writes, reading the guard off the state it starts from. -/
theorem foldl_joinTaintAt_declassificationTaint {α : Type _} (key : α → SeLe4n.ObjId)
    (val : α → TaintWords) :
    ∀ (L : List α) (s : SystemState),
      (L.foldl (fun s a => joinTaintAt s (key a) (val a)) s).declassificationTaint =
        (L.filter (fun a => taintHolderAt s (key a))).foldl
          (fun t a => t.joinAt (key a) (val a).decode) s.declassificationTaint
  | [], _ => rfl
  | a :: L, s => by
      rw [List.foldl_cons, foldl_joinTaintAt_declassificationTaint key val L]
      have hH : ∀ j, taintHolderAt (joinTaintAt s (key a) (val a)) j = taintHolderAt s j :=
        fun j => taintHolderAt_joinTaintAt _ _ _ _
      simp only [hH, joinTaintAt_declassificationTaint]
      cases h : taintHolderAt s (key a) <;> simp [h]

theorem foldl_clearTaintAt_declassificationTaint :
    ∀ (L : List SeLe4n.ObjId) (s : SystemState),
      (L.foldl clearTaintAt s).declassificationTaint = applyTaintClears L s.declassificationTaint
  | [], _ => rfl
  | k :: L, s => by
      rw [List.foldl_cons, foldl_clearTaintAt_declassificationTaint L,
        clearTaintAt_declassificationTaint]
      rfl

/-- **The taint step keeps every holder probe**: no word write changes a kind. -/
theorem applyTaintStep_taintHolderAt (plan : TaintPlan) (origins : List (SeLe4n.ObjId × Nat))
    (preTaint : TaintMap) (post : SystemState) (j : SeLe4n.ObjId) :
    taintHolderAt (applyTaintStep plan origins preTaint post) j = taintHolderAt post j := by
  have R := foldl_taintStep_rel (fun s s' => ∀ j, taintHolderAt s' j = taintHolderAt s j)
    (fun _ _ => rfl) (fun _ _ _ h1 h2 j => (h2 j).trans (h1 j))
  unfold applyTaintStep; dsimp only
  refine ((R _ (fun s p j => taintHolderAt_joinTaintAt s _ j _) _ _) j).trans ?_
  refine ((R _ (fun s k j => taintHolderAt_clearTaintAt s k j) _ _) j).trans ?_
  exact (R _ (fun s e j => taintHolderAt_joinTaintAt s _ j _) _ _) j

/-- WS-ZA ZA5.11: **the taint the step leaves is the pipeline's.** -/
@[simp] theorem applyTaintStep_declassificationTaint (plan : TaintPlan)
    (origins : List (SeLe4n.ObjId × Nat)) (preTaint : TaintMap) (post : SystemState) :
    (applyTaintStep plan origins preTaint post).declassificationTaint =
      taintStepTable plan origins preTaint post := by
  have R := foldl_taintStep_rel (fun s s' => ∀ j, taintHolderAt s' j = taintHolderAt s j)
    (fun _ _ => rfl) (fun _ _ _ h1 h2 j => (h2 j).trans (h1 j))
  unfold applyTaintStep taintStepTable; dsimp only
  rw [foldl_joinTaintAt_declassificationTaint, foldl_clearTaintAt_declassificationTaint,
    foldl_joinTaintAt_declassificationTaint]
  have hH : ∀ j, taintHolderAt (plan.cleared.foldl clearTaintAt
      (plan.edges.foldl (fun s e => joinTaintAt s e.sink
        (applyOrigination origins preTaint e.source).toWords) post)) j = taintHolderAt post j :=
    fun j =>
    ((R _ (fun s k j => taintHolderAt_clearTaintAt s k j) _ _) j).trans
      ((R _ (fun s e j => taintHolderAt_joinTaintAt s _ j _) _ _) j)
  simp only [hH, DeclassificationTaint.decode_toWords, TaintWords.singletonWords_eq]
  rw [List.filter_filter]
  rfl

/-- **The taint step writes the store alone.** -/
theorem applyTaintStep_frame (plan : TaintPlan) (origins : List (SeLe4n.ObjId × Nat))
    (preTaint : TaintMap) (post : SystemState) :
    applyTaintStep plan origins preTaint post =
      { post with objects := (applyTaintStep plan origins preTaint post).objects } := by
  have R := foldl_taintStep_rel
    (fun s s' => ∃ O, s' = { s with objects := O })
    (fun s => ⟨s.objects, rfl⟩)
    (fun a b c h1 h2 => by
      obtain ⟨O1, h1⟩ := h1
      obtain ⟨O2, h2⟩ := h2
      exact ⟨O2, by rw [h2, h1]⟩)
  have hJ : ∀ s k w, ∃ O, joinTaintAt s k w = { s with objects := O } :=
    fun s k w => by
      rw [joinTaintAt_eq]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  have hC : ∀ s k, ∃ O, clearTaintAt s k = { s with objects := O } :=
    fun s k => by
      unfold clearTaintAt
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  obtain ⟨O, h⟩ : ∃ O, applyTaintStep plan origins preTaint post = { post with objects := O } := by
    unfold applyTaintStep; dsimp only
    obtain ⟨O1, h1⟩ := R _ (fun s e => hJ s _ _) plan.edges post
    obtain ⟨O2, h2⟩ := R _ (fun s k => hC s k) plan.cleared
      (plan.edges.foldl (fun s e => joinTaintAt s e.sink
        (applyOrigination origins preTaint e.source).toWords) post)
    obtain ⟨O3, h3⟩ := R _ (fun s p => hJ s _ _)
      (origins.filter (fun p => !(plan.cleared ++ plan.bypassed).contains p.1))
      (plan.cleared.foldl clearTaintAt
        (plan.edges.foldl (fun s e => joinTaintAt s e.sink
          (applyOrigination origins preTaint e.source).toWords) post))
    exact ⟨O3, by rw [h3, h2, h1]⟩
  rw [h]

/-- WS-ZA ZA5.11 (**the one frame**): the taint step moves the store only in
its taint words — every key's object, its words erased, is the committed one's. -/
theorem applyTaintStep_objectsAgreeOffTaint (plan : TaintPlan)
    (origins : List (SeLe4n.ObjId × Nat)) (preTaint : TaintMap) (post : SystemState) :
    post.objectsAgreeOffTaint (applyTaintStep plan origins preTaint post) := by
  have hW := SystemState.mapObjectAt_objectsAgreeOffTaint
  have R := foldl_taintStep_rel (fun (s s' : SystemState) => s.objectsAgreeOffTaint s')
    SystemState.objectsAgreeOffTaint.refl (fun _ _ _ h1 h2 => h1.trans h2)
  have hJ : ∀ (s : SystemState) k w, s.objectsAgreeOffTaint (joinTaintAt s k w) := fun s k w => by
    rw [joinTaintAt_eq]
    split
    · exact .refl s
    · exact hW s _ _ (KernelObject.eraseTaint_joinTaintWords · w)
  have hC : ∀ (s : SystemState) k, s.objectsAgreeOffTaint (clearTaintAt s k) := fun s k => by
    unfold clearTaintAt
    split
    · exact .refl s
    · exact hW s _ _ (KernelObject.eraseTaint_withTaintWords · {})
  unfold applyTaintStep; dsimp only
  exact ((R _ (fun s e => hJ s _ _) _ _).trans (R _ (fun s k => hC s k) _ _)).trans
    (R _ (fun s p => hJ s _ _) _ _)

/-- The taint step writes the store's slots alone, so it moves no bookkeeping
ghost. -/
theorem applyTaintStep_ghostsKept (plan : TaintPlan) (origins : List (SeLe4n.ObjId × Nat))
    (preTaint : TaintMap) (post : SystemState) :
    SystemState.ghostsKept (applyTaintStep plan origins preTaint post) post := by
  have R := foldl_taintStep_rel (fun (s s' : SystemState) => SystemState.ghostsKept s' s)
    SystemState.ghostsKept.refl (fun _ _ _ h1 h2 => h2.trans h1)
  have hJ : ∀ (s : SystemState) k w, SystemState.ghostsKept (joinTaintAt s k w) s :=
    fun s k w => by
      rw [joinTaintAt_eq]
      split
      · exact .refl s
      · exact ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun h => ⟨SystemState.mapObjectAt_invExt h _ _,
          (SystemState.mapObjectAt_objectsAgreeOffTaint s k _
            (fun o => KernelObject.eraseTaint_withTaintWords o _)).asidPoolAt?⟩⟩
  have hC : ∀ (s : SystemState) k, SystemState.ghostsKept (clearTaintAt s k) s := fun s k => by
    unfold clearTaintAt
    split
    · exact .refl s
    · exact ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, fun h => ⟨SystemState.mapObjectAt_invExt h _ _,
        (SystemState.mapObjectAt_objectsAgreeOffTaint s k _
          (fun o => KernelObject.eraseTaint_withTaintWords o _)).asidPoolAt?⟩⟩
  unfold applyTaintStep; dsimp only
  exact (R _ (fun s p => hJ s _ _) _ _).trans
    ((R _ (fun s k => hC s k) _ _).trans (R _ (fun s e => hJ s _ _) _ _))

/-- The taint step keeps the store's table invariant. -/
theorem applyTaintStep_invExt (plan : TaintPlan) (origins : List (SeLe4n.ObjId × Nat))
    (preTaint : TaintMap) {post : SystemState} (h : post.objects.invExt) :
    (applyTaintStep plan origins preTaint post).objects.invExt := by
  have R := foldl_taintStep_rel (fun s s' => s.objects.invExt → s'.objects.invExt)
    (fun _ h => h) (fun _ _ _ h1 h2 h => h2 (h1 h))
  have hJ : ∀ s k w, s.objects.invExt → (joinTaintAt s k w).objects.invExt := fun s k w h => by
    rw [joinTaintAt_eq]
    split
    · exact h
    · exact SystemState.mapObjectAt_invExt h _ _
  have hC : ∀ s k, s.objects.invExt → (clearTaintAt s k).objects.invExt := fun s k h => by
    unfold clearTaintAt
    split
    · exact h
    · exact SystemState.mapObjectAt_invExt h _ _
  unfold applyTaintStep; dsimp only
  exact R _ (fun s p => hJ s _ _) _ _ (R _ (fun s k => hC s k) _ _ (R _ (fun s e => hJ s _ _) _ _ h))

/-- The step keeps the store's size: each word write is an in-place slot write. -/
theorem applyTaintStep_size (plan : TaintPlan) (origins : List (SeLe4n.ObjId × Nat))
    (preTaint : TaintMap) (post : SystemState) :
    (applyTaintStep plan origins preTaint post).objects.size = post.objects.size := by
  have R := foldl_taintStep_rel (fun s s' => s'.objects.size = s.objects.size)
    (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
  have hJ : ∀ s k w, (joinTaintAt s k w).objects.size = s.objects.size := fun s k w => by
    rw [joinTaintAt_eq]
    split
    · rfl
    · exact SystemState.mapObjectAt_size _ _ _
  have hC : ∀ s k, (clearTaintAt s k).objects.size = s.objects.size := fun s k => by
    unfold clearTaintAt
    split
    · rfl
    · exact SystemState.mapObjectAt_size _ _ _
  unfold applyTaintStep; dsimp only
  exact (R _ (fun s p => hJ s _ _) _ _).trans
    ((R _ (fun s k => hC s k) _ _).trans (R _ (fun s e => hJ s _ _) _ _))

/-- WS-UC UC3: the taint step keeps the object table's capacity. -/
theorem applyTaintStep_capacity (plan : TaintPlan) (origins : List (SeLe4n.ObjId × Nat))
    (preTaint : TaintMap) (post : SystemState) :
    (applyTaintStep plan origins preTaint post).objects.capacity = post.objects.capacity := by
  have R := foldl_taintStep_rel (fun s s' => s'.objects.capacity = s.objects.capacity)
    (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
  have hJ : ∀ s k w, (joinTaintAt s k w).objects.capacity = s.objects.capacity := fun s k w => by
    rw [joinTaintAt_eq]
    split
    · rfl
    · exact SystemState.mapObjectAt_capacity _ _ _
  have hC : ∀ s k, (clearTaintAt s k).objects.capacity = s.objects.capacity := fun s k => by
    unfold clearTaintAt
    split
    · rfl
    · exact SystemState.mapObjectAt_capacity _ _ _
  unfold applyTaintStep; dsimp only
  exact (R _ (fun s p => hJ s _ _) _ _).trans
    ((R _ (fun s k => hC s k) _ _).trans (R _ (fun s e => hJ s _ _) _ _))

/-- Two folds whose steps agree on every element of the list agree. -/
theorem foldl_congr_of_mem {α β : Type _} {f g : α → β → α} :
    ∀ (l : List β) (a : α), (∀ b ∈ l, ∀ x, f x b = g x b) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, h => by
      rw [List.foldl_cons, List.foldl_cons, h b (List.mem_cons_self ..) a]
      exact foldl_congr_of_mem l _ (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))

/-- WS-ZA ZA5.12: **the step reads its source taint only at the plan's flow
sources**: two source maps agreeing there step alike.  What lets a compiled
dispatcher hand the step the sources' words captured before the arm instead of
the pre-state (`applySyscallTaintAfter_congr`). -/
theorem applyTaintStep_congr (plan : TaintPlan) (origins : List (SeLe4n.ObjId × Nat))
    {P Q : TaintMap} (h : ∀ e ∈ plan.edges, P e.source = Q e.source) (post : SystemState) :
    applyTaintStep plan origins P post = applyTaintStep plan origins Q post := by
  have hSeed : ∀ e ∈ plan.edges,
      applyOrigination origins P e.source = applyOrigination origins Q e.source := by
    intro e he
    exact applyOrigination_congr_at origins (h e he)
  unfold applyTaintStep; dsimp only
  congr 1
  congr 1
  exact foldl_congr_of_mem _ _ (fun e he s => by rw [hSeed e he])

/-- WS-SM SM9.D.7 (**the one writer**): apply a syscall's whole taint effect to
the state the dispatch committed.

Order is flows, then clears, then origination, and each step is where it is for a
reason:

* flows first, and their sources are read from the **pre**-state's taint —
  **seeded with this commit's own origination**, so a syscall that both
  declassifies *and* delivers (`.declassifySignal`, whose delivery to a waiting
  receiver is an ordinary one) carries the fresh event's tag to the object
  the delivery reached.  Without the seed the receiver would read the target's
  pre-event taint and the fresh downgrade would have no successor — a missed
  chain, the direction a detector must never err in.  The seed is a no-op for
  every syscall that records nothing (`originationTags _ [] = []`);
* clears next, so a consumed transport (a `.notificationWait`, or a signal
  delivered directly to a waiter) is emptied to the content it now holds;
* origination last on the committed table, because a downgrade's identity does
  not exist until the event is recorded, and it must land on the object the
  delivery reached — which the flows have just re-tainted.  **Cleared objects are
  excluded from this final pass**: a `.declassifySignal` that delivers straight to
  a waiter records the notification as its `targetObject` while storing no badge
  there, so tagging it would immediately undo the clear the step before and leave
  a fresh, *unsaturated* identity on an object holding nothing — inheritable by
  the next unrelated badge.  The exclusion is only on the final pass; the seed
  above keeps the full tag list, which is what carries the fresh event to the
  receiver that actually took the badge.  `taintWriteKeys` is unaffected, since
  it unions the cleared list in anyway. -/
def applySyscallTaint (plan : TaintPlan) (pre post : SystemState) : SystemState :=
  -- Bound once, and taken only when the plan says the syscall could have
  -- appended.  `newlyRecordedEvents` is `post.log.drop pre.log.length`, so each
  -- evaluation is two O(n) walks with n bounded only at the SM9.A 256-entry
  -- cliff, and `applySyscallTaint` runs on EVERY syscall — inert plans included,
  -- since the entry always applies a plan.  Computing it twice made every syscall
  -- pay four list walks where two suffice; computing it at all made 32 of the 34
  -- arms pay two walks for a diff that is provably empty (SM9.D.13a).
  applyTaintStep plan (planOriginationTags plan pre post) pre.declassificationTaint post

/-- WS-ZA ZA1.1: **the taint step over what it reads of the pre-state**, read
before the arm runs.

`applySyscallTaint` reads three things of the pre-state — the audit epoch and
the trail's length (through `newlyRecordedEvents`) and the taint table.  A dispatcher that
passes the whole pre-state to it after the arm keeps that state alive across
the arm, so every table the arm writes is shared and the runtime copies it
whole.  Passing the three fields instead lets the dispatcher release the
state before the arm (`applySyscallTaintAfter_pre` says the two agree). -/
def applySyscallTaintAfter (plan : TaintPlan) (preEpoch : Nat)
    (preLength : Nat) (preTaint : TaintMap)
    (post : SystemState) : SystemState :=
  applyTaintStep plan
    (if plan.originates then
      originationTags plan.noRelease (recordedSince preEpoch preLength post)
    else [])
    preTaint post

/-- WS-ZA ZA1.1: given the pre-state's own fields, the early-read form is the
taint step. -/
@[simp] theorem applySyscallTaintAfter_pre (plan : TaintPlan) (pre post : SystemState) :
    applySyscallTaintAfter plan pre.declassificationAuditEpoch
        pre.declassificationAudit.length pre.declassificationTaint post =
      applySyscallTaint plan pre post := rfl

/-- WS-ZA ZA5.12: **the flow sources' words, captured before the arm** — one
pair per flow edge, its source and the words stored there.  What the general
compiled dispatcher reads of the pre-state's taint (`sourceTaint`), so the arm
owns the state it writes; the IPC dispatchers capture their one or two sources
as scalars instead. -/
def planSourceWords (plan : TaintPlan) (st : SystemState) : List (SeLe4n.ObjId × TaintWords) :=
  plan.edges.map fun e => (e.source, st.taintWordsAt e.source)

/-- WS-ZA ZA5.12: the taint the captured words name at each source, empty off
them. -/
def sourceTaint (srcs : List (SeLe4n.ObjId × TaintWords)) : TaintMap := fun k =>
  match srcs.lookup k with
  | some w => w.decode
  | none => DeclassificationTaint.empty

theorem lookup_map_source (f : SeLe4n.ObjId → TaintWords) :
    ∀ (l : List TaintFlowEdge) (k : SeLe4n.ObjId), k ∈ l.map (·.source) →
      (l.map fun e => (e.source, f e.source)).lookup k = some (f k)
  | [], _, h => by cases h
  | e :: l, k, h => by
      simp only [List.map_cons, List.lookup_cons]
      by_cases hk : k = e.source
      · subst hk; simp
      · have hb : (k == e.source) = false := by simpa using hk
        rw [hb]
        exact lookup_map_source f l k (by
          simp only [List.map_cons, List.mem_cons] at h
          exact h.resolve_left hk)

/-- WS-ZA ZA5.12 (**the decode lemma**): the captured words name the pre-state's
taint at every flow source. -/
theorem sourceTaint_planSourceWords (plan : TaintPlan) (st : SystemState) :
    ∀ e ∈ plan.edges, sourceTaint (planSourceWords plan st) e.source =
      st.declassificationTaint e.source := by
  intro e he
  unfold sourceTaint planSourceWords
  rw [lookup_map_source (st.taintWordsAt ·) plan.edges e.source (List.mem_map_of_mem he)]
  rfl

/-- WS-ZA ZA5.12: the early-read form reads its source taint only at the plan's
flow sources (`applyTaintStep_congr`). -/
theorem applySyscallTaintAfter_congr (plan : TaintPlan) (preEpoch preLength : Nat)
    {P Q : TaintMap} (h : ∀ e ∈ plan.edges, P e.source = Q e.source) (post : SystemState) :
    applySyscallTaintAfter plan preEpoch preLength P post =
      applySyscallTaintAfter plan preEpoch preLength Q post :=
  applyTaintStep_congr plan _ h post

/-- WS-ZA ZA5.12: the early-read form over the captured source words is the
taint step. -/
theorem applySyscallTaintAfter_planSourceWords (plan : TaintPlan) (pre post : SystemState) :
    applySyscallTaintAfter plan pre.declassificationAuditEpoch pre.declassificationAudit.length
        (sourceTaint (planSourceWords plan pre)) post =
      applySyscallTaint plan pre post := by
  rw [applySyscallTaintAfter_congr plan _ _ (sourceTaint_planSourceWords plan pre)]
  rfl

/-- WS-SM SM9.D.7 (**the frame**): the taint step writes the taint words of the
objects whose taint it moved (WS-ZA ZA5.11, ZA5.12) — and nothing else.

The theorem every carriage argument rides: the entry's propagation step changes
no scheduler slot, no register bank, no trail and no lock, and no object field
but its taint words (`applySyscallTaint_objectsAgreeOffTaint`) — so every
invariant and non-interference result about the dispatch transfers across it. -/
theorem applySyscallTaint_frame (plan : TaintPlan) (pre post : SystemState) :
    applySyscallTaint plan pre post =
      { post with objects := (applySyscallTaint plan pre post).objects } :=
  applyTaintStep_frame _ _ _ _

/-- WS-SM SM9.D.7: the taint the step leaves is the pipeline's. -/
@[simp] theorem applySyscallTaint_declassificationTaint (plan : TaintPlan)
    (pre post : SystemState) :
    (applySyscallTaint plan pre post).declassificationTaint =
      taintStepTable plan (planOriginationTags plan pre post) pre.declassificationTaint post :=
  applyTaintStep_declassificationTaint _ _ _ _

@[simp] theorem applySyscallTaint_scheduler (plan : TaintPlan) (pre post : SystemState) :
    (applySyscallTaint plan pre post).scheduler = post.scheduler := by
  rw [applySyscallTaint_frame]

@[simp] theorem applySyscallTaint_machine (plan : TaintPlan) (pre post : SystemState) :
    (applySyscallTaint plan pre post).machine = post.machine := by
  rw [applySyscallTaint_frame]

/-- The taint pass writes no ASID pool slot. -/
@[simp] theorem applySyscallTaint_asidPools (plan : TaintPlan) (pre post : SystemState) :
    (applySyscallTaint plan pre post).asidPools = post.asidPools := by
  rw [applySyscallTaint_frame]

@[simp] theorem applySyscallTaint_declassificationAuditLog (plan : TaintPlan)
    (pre post : SystemState) :
    (applySyscallTaint plan pre post).declassificationAuditLog =
      post.declassificationAuditLog := by
  rw [applySyscallTaint_frame]

@[simp] theorem applySyscallTaint_declassificationAuditEpoch (plan : TaintPlan)
    (pre post : SystemState) :
    (applySyscallTaint plan pre post).declassificationAuditEpoch =
      post.declassificationAuditEpoch := by
  rw [applySyscallTaint_frame]

@[simp] theorem applySyscallTaint_declassificationRefusals (plan : TaintPlan)
    (pre post : SystemState) :
    (applySyscallTaint plan pre post).declassificationRefusals =
      post.declassificationRefusals := by
  rw [applySyscallTaint_frame]

/-- WS-SM SM9.D.7: an inert plan is the identity — the property that makes "most
syscalls do not touch the table" a fact rather than an expectation.

Since SM9.D.13a this needs **no hypothesis about the trail**.  It used to require
`newlyRecordedEvents pre post = []` because the origination diff was taken
unconditionally, so an inert plan applied to a commit that happened to append
would still have originated onto it.  The plan now carries whether its syscall can
append at all, and `TaintPlan.inert` says it cannot — so the identity is
structural. -/
theorem applySyscallTaint_inert (pre post : SystemState) :
    applySyscallTaint TaintPlan.inert pre post = post := by
  simp [applySyscallTaint, applyTaintStep, planOriginationTags, TaintPlan.inert]

/-- WS-ZA ZA4.3: a yield's plan is the inert plan — it moves no content, records
no declassification and names no bypassed target — so the taint step leaves the
committed state as it is (`applySyscallTaint_inert`). -/
theorem syscallTaintPlan_yield (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (h : decoded.syscallId = .yield) :
    syscallTaintPlan st tid decoded = TaintPlan.inert := by
  simp [syscallTaintPlan, contentFlowClass, syscallRecordsDeclassification,
    declassifyBypassedTargets, h, TaintPlan.inert]

-- ----------------------------------------------------------------------------
-- WS-SM SM9.D.17: per-step key frames, stated next to the steps they frame.
-- Each says the same thing about one fold: a key the step does not name is
-- carried through untouched.  `applySyscallTaint_frame_off_writeKeys` composes
-- the three, and `applySyscallTaint_cleared_empty` uses two of them.
-- ----------------------------------------------------------------------------

private theorem applyTaintFlow_not_mem (pre : TaintMap) (o : SeLe4n.ObjId) :
    ∀ (edges : List TaintFlowEdge) (tbl : TaintMap),
      o ∉ edges.map (fun e => e.sink) → applyTaintFlow pre edges tbl o = tbl o := by
  intro edges
  induction edges with
  | nil => intro tbl _; rfl
  | cons e rest ih =>
    intro tbl h
    have hne : o ≠ e.sink := by
      intro hEq; exact h (by simp [hEq])
    have hrest : o ∉ rest.map (fun e => e.sink) := by
      intro hMem; exact h (by simp [hMem])
    show applyTaintFlow pre rest (tbl.joinAt e.sink (pre e.source)) o = tbl o
    rw [ih _ hrest]
    exact TaintMap.joinAt_ne tbl hne _

private theorem applyTaintClears_not_mem (o : SeLe4n.ObjId) :
    ∀ (cleared : List SeLe4n.ObjId) (tbl : TaintMap),
      o ∉ cleared → applyTaintClears cleared tbl o = tbl o := by
  intro cleared
  induction cleared with
  | nil => intro tbl _; rfl
  | cons c rest ih =>
    intro tbl h
    have hne : o ≠ c := by intro hEq; exact h (by simp [hEq])
    have hrest : o ∉ rest := by intro hMem; exact h (by simp [hMem])
    show applyTaintClears rest (tbl.clearAt c) o = tbl o
    rw [ih _ hrest]
    exact TaintMap.clearAt_ne tbl hne

private theorem applyOrigination_not_mem (o : SeLe4n.ObjId) :
    ∀ (origins : List (SeLe4n.ObjId × Nat)) (tbl : TaintMap),
      o ∉ origins.map (·.fst) → applyOrigination origins tbl o = tbl o := by
  intro origins
  induction origins with
  | nil => intro tbl _; rfl
  | cons g rest ih =>
    intro tbl h
    have hne : o ≠ g.fst := by intro hEq; exact h (by simp [hEq])
    have hrest : o ∉ rest.map (·.fst) := by intro hMem; exact h (by simp [hMem])
    show applyOrigination rest (tbl.joinAt g.fst (DeclassificationTaint.singleton g.snd)) o
        = tbl o
    rw [ih _ hrest]
    exact TaintMap.joinAt_ne tbl hne _

/-- WS-SM SM9.D.12: **a cleared key ends the fold empty** — carried as a
disjunction so the induction can hand the `o = c` case to its own tail. -/
private theorem applyTaintClears_empty_of_mem_or_empty (o : SeLe4n.ObjId) :
    ∀ (cleared : List SeLe4n.ObjId) (tbl : TaintMap),
      (o ∈ cleared ∨ tbl o = DeclassificationTaint.empty) →
      applyTaintClears cleared tbl o = DeclassificationTaint.empty := by
  intro cleared
  induction cleared with
  | nil =>
    intro tbl h
    rcases h with hm | he
    · exact absurd hm (by simp)
    · exact he
  | cons c rest ih =>
    intro tbl h
    show applyTaintClears rest (tbl.clearAt c) o = DeclassificationTaint.empty
    refine ih (tbl.clearAt c) ?_
    by_cases hoc : o = c
    · exact Or.inr (by rw [hoc]; exact TaintMap.clearAt_self tbl c)
    · rcases h with hm | he
      · rcases List.mem_cons.mp hm with hEq | hr
        · exact absurd hEq hoc
        · exact Or.inl hr
      · exact Or.inr (by rw [TaintMap.clearAt_ne tbl hoc]; exact he)

/-- WS-SM SM9.D.12 / SM9.D.10 (**a clear is final within its commit**): an object
the plan empties ends the commit empty — even when the *same* syscall recorded a
downgrade naming that object.

This is what makes the content-derived model hold for a declassifying signal that
delivers straight to a waiter: the notification is the event's `targetObject`, but
it stores no badge, so re-tagging it after the clear would leave a fresh
unsaturated identity on an object holding nothing, inheritable by the next
unrelated badge through it.  The final origination pass therefore skips every
cleared key (`applySyscallTaint`), and this theorem is the checkable form of
that. -/
theorem applySyscallTaint_cleared_empty (plan : TaintPlan) (pre post : SystemState)
    (o : SeLe4n.ObjId) (h : o ∈ plan.cleared) :
    (applySyscallTaint plan pre post).declassificationTaint o =
      DeclassificationTaint.empty := by
  have hOrigF : o ∉ (liveOriginationTags plan post (planOriginationTags plan pre post)).map
      (·.fst) := by
    intro hm
    obtain ⟨q, hq, hqo⟩ := List.mem_map.mp hm
    have hkeep := (List.mem_filter.mp hq).2
    rw [← hqo] at h
    simp [h] at hkeep
  rw [applySyscallTaint_declassificationTaint]
  unfold taintStepTable
  rw [applyOrigination_not_mem o _ _ hOrigF]
  exact applyTaintClears_empty_of_mem_or_empty o plan.cleared _ (Or.inl h)

/-- WS-ZA ZA5.11 (**the one frame**): the syscall's taint step moves the store
only in its taint words. -/
theorem applySyscallTaint_objectsAgreeOffTaint (plan : TaintPlan) (pre post : SystemState) :
    post.objectsAgreeOffTaint (applySyscallTaint plan pre post) :=
  applyTaintStep_objectsAgreeOffTaint _ _ _ _

/-- The syscall's taint step moves no bookkeeping ghost. -/
theorem applySyscallTaint_ghostsKept (plan : TaintPlan) (pre post : SystemState) :
    SystemState.ghostsKept (applySyscallTaint plan pre post) post :=
  applyTaintStep_ghostsKept _ _ _ _

/-- The syscall's taint step keeps the store's table invariant. -/
theorem applySyscallTaint_invExt {plan : TaintPlan} {pre post : SystemState}
    (h : post.objects.invExt) : (applySyscallTaint plan pre post).objects.invExt :=
  applyTaintStep_invExt _ _ _ h

/-- The syscall's taint step keeps the store's size. -/
theorem applySyscallTaint_size (plan : TaintPlan) (pre post : SystemState) :
    (applySyscallTaint plan pre post).objects.size = post.objects.size :=
  applyTaintStep_size _ _ _ _

/-- WS-UC UC3: the propagation keeps the object table's capacity. -/
theorem applySyscallTaint_capacity (plan : TaintPlan) (pre post : SystemState) :
    (applySyscallTaint plan pre post).objects.capacity = post.objects.capacity :=
  applyTaintStep_capacity _ _ _ _

-- ============================================================================
-- §3b  WS-SM SM9.D.8-.D.12 — what propagation establishes
-- ============================================================================

/-- WS-SM SM9.D.8: **the flow fold never forgets** — a tag already at an object
survives every later edge. -/
theorem contains_applyTaintFlow_mono (pre : TaintMap) :
    ∀ (edges : List TaintFlowEdge) (tbl : TaintMap) (o : SeLe4n.ObjId) {t : Nat},
      (tbl o).contains t = true → ((applyTaintFlow pre edges tbl) o).contains t = true := by
  intro edges
  induction edges with
  | nil => intro tbl o t h; simpa [applyTaintFlow] using h
  | cons e rest ih =>
    intro tbl o t h
    simp only [applyTaintFlow, List.foldl_cons]
    exact ih _ o (TaintMap.contains_joinAt_of_contains tbl e.sink o (pre e.source) h)

/-- WS-SM SM9.D.8 (**the propagation property**): a declared edge really moves
the source's provenance to the sink.

Every per-site theorem below is this one instantiated; the site-specific content
is *which* edges the planner declares. -/
theorem contains_applyTaintFlow_of_mem (pre : TaintMap) :
    ∀ (edges : List TaintFlowEdge) (tbl : TaintMap) (e : TaintFlowEdge),
      e ∈ edges → ∀ {t : Nat}, (pre e.source).contains t = true →
        ((applyTaintFlow pre edges tbl) e.sink).contains t = true := by
  intro edges
  induction edges with
  | nil => intro tbl e hMem; exact absurd hMem (by simp)
  | cons e' rest ih =>
    intro tbl e hMem t h
    simp only [applyTaintFlow, List.foldl_cons]
    rcases List.mem_cons.mp hMem with rfl | hRest
    · exact contains_applyTaintFlow_mono pre rest _ e.sink
        (TaintMap.contains_joinAt_of_source tbl e.sink (pre e.source) h)
    · exact ih _ e hRest h

/-- WS-SM SM9.D.12: clearing an object other than `o` leaves `o` alone. -/
theorem contains_applyTaintClears_of_not_mem :
    ∀ (cleared : List SeLe4n.ObjId) (tbl : TaintMap) (o : SeLe4n.ObjId),
      o ∉ cleared → ∀ {t : Nat}, (tbl o).contains t = true →
        ((applyTaintClears cleared tbl) o).contains t = true := by
  intro cleared
  induction cleared with
  | nil => intro tbl o _ t h; simpa [applyTaintClears] using h
  | cons c rest ih =>
    intro tbl o hNot t h
    simp only [applyTaintClears, List.foldl_cons]
    refine ih _ o (fun hm => hNot (List.mem_cons_of_mem _ hm)) ?_
    have hne : o ≠ c := fun hEq => hNot (by rw [hEq]; exact List.mem_cons_self)
    simpa [TaintMap.clearAt_ne tbl hne] using h

/-- WS-SM SM9.D.13a: origination only ever adds — it cannot remove a tag a flow
just established. -/
theorem contains_applyOrigination_mono :
    ∀ (origins : List (SeLe4n.ObjId × Nat)) (tbl : TaintMap) (o : SeLe4n.ObjId) {t : Nat},
      (tbl o).contains t = true → ((applyOrigination origins tbl) o).contains t = true := by
  intro origins
  induction origins with
  | nil => intro tbl o t h; simpa [applyOrigination] using h
  | cons p rest ih =>
    intro tbl o t h
    simp only [applyOrigination, List.foldl_cons]
    exact ih _ o (TaintMap.contains_joinAt_of_contains tbl p.1 o
      (DeclassificationTaint.singleton p.2) h)

/-- WS-SM SM9.D.13a: **origination records the identity it is given.** -/
theorem contains_applyOrigination_of_mem :
    ∀ (origins : List (SeLe4n.ObjId × Nat)) (tbl : TaintMap) (p : SeLe4n.ObjId × Nat),
      p ∈ origins → ((applyOrigination origins tbl) p.1).contains p.2 = true := by
  intro origins
  induction origins with
  | nil => intro tbl p hMem; exact absurd hMem (by simp)
  | cons q rest ih =>
    intro tbl p hMem
    simp only [applyOrigination, List.foldl_cons]
    rcases List.mem_cons.mp hMem with rfl | hRest
    · exact contains_applyOrigination_mono rest _ p.1
        (TaintMap.contains_joinAt_of_source tbl p.1 (DeclassificationTaint.singleton p.2)
          (DeclassificationTaint.contains_singleton_self p.2))
    · exact ih _ p hRest

/-- WS-SM SM9.D.8 (**the headline propagation theorem**): a declared edge moves
the source's provenance to the sink, through the whole applied plan.

The hypothesis is `e.sink ∉ plan.cleared`, not `plan.cleared = []`: a
content-moving plan now empties the transports it consumes (`contentFlowClears` —
a `.notificationWait`, or a signal delivered to a waiter), so a flow whose sink
were one of those cleared objects would genuinely be undone.  Every declared
flow's sink is a *subject* (a TCB, a CNode) or a *stored* notification, none of
which a same-commit clear names, so the per-site corollaries discharge it
directly.

The source is read from the origination-seeded pre-table (`applySyscallTaint`),
which only *adds* tags, so the raw-pre-table hypothesis suffices by monotonicity
(`contains_applyOrigination_mono`). -/
theorem taintPropagation_edge (plan : TaintPlan) (pre post : SystemState)
    (e : TaintFlowEdge) (hMem : e ∈ plan.edges) (hClear : e.sink ∉ plan.cleared)
    (hLive : taintHolderAt post e.sink = true) {t : Nat}
    (hSrc : (pre.declassificationTaint e.source).contains t = true) :
    ((applySyscallTaint plan pre post).declassificationTaint e.sink).contains t = true := by
  rw [applySyscallTaint_declassificationTaint]
  unfold taintStepTable
  refine contains_applyOrigination_mono _ _ e.sink ?_
  refine contains_applyTaintClears_of_not_mem plan.cleared _ e.sink hClear ?_
  exact contains_applyTaintFlow_of_mem
    (applyOrigination (planOriginationTags plan pre post)
      pre.declassificationTaint)
    (liveTaintEdges post plan.edges) post.declassificationTaint e
    (List.mem_filter.mpr ⟨hMem, hLive⟩)
    (contains_applyOrigination_mono _ pre.declassificationTaint e.source hSrc)

/-- WS-SM SM9.D.13a (**origination**): a downgrade recorded by this commit tags
the object its content landed in.

Together with `taintPropagation_edge` this is the whole of how a tag gets onto
an object: a declassification originates it, and ordinary delivery moves it.

**Unless the same commit emptied that object.**  A downgrade whose content was
handed straight to a waiter records the transport as its `targetObject` while
storing nothing there, and the content-derived model says an object that holds
nothing carries no provenance — so the target must not be re-tagged after the
clear (`applySyscallTaint`).  The hypothesis is discharged at every per-site
corollary, because the objects a plan clears and the objects a downgrade targets
coincide only in that delivered-onward case, where
`taintOrigination_target_cleared` states the opposite and the receiver holds the
tag instead. -/
theorem taintOrigination_target (plan : TaintPlan) (pre post : SystemState)
    (ev : DeclassificationEvent) (hMem : ev ∈ newlyRecordedEvents pre post)
    (hRec : plan.originates = true)
    (hClear : ev.targetObject ∉ plan.cleared ++ plan.bypassed)
    (hRel : ev.targetObject ∉ plan.noRelease)
    (hLive : taintHolderAt post ev.targetObject = true) :
    ((applySyscallTaint plan pre post).declassificationTaint ev.targetObject).contains
      ev.timestamp = true := by
  rw [applySyscallTaint_declassificationTaint]
  unfold taintStepTable liveOriginationTags
  rw [planOriginationTags_of_originates plan pre post hRec]
  exact contains_applyOrigination_of_mem _ _ (ev.targetObject, ev.timestamp)
    (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨ev, hMem, by simp [hRel]⟩,
      by simp [hClear, hLive]⟩)

/-- WS-SM SM9.D.13a (**origination, actor half**): a downgrade also tags the
subject that performed it, so a subject that releases content twice carries the
first release's identity into the second's snapshot.

Without this the `.declassify`-then-`.declassify` chain — the simplest laundering
shape there is — would carry no predecessor and go undetected. -/
theorem taintOrigination_actor (plan : TaintPlan) (pre post : SystemState)
    (ev : DeclassificationEvent) (hMem : ev ∈ newlyRecordedEvents pre post)
    (hRec : plan.originates = true)
    (hClear : ev.sourceSubject ∉ plan.cleared ++ plan.bypassed)
    (hRel : ev.targetObject ∉ plan.noRelease)
    (hLive : taintHolderAt post ev.sourceSubject = true) :
    ((applySyscallTaint plan pre post).declassificationTaint ev.sourceSubject).contains
      ev.timestamp = true := by
  rw [applySyscallTaint_declassificationTaint]
  unfold taintStepTable liveOriginationTags
  rw [planOriginationTags_of_originates plan pre post hRec]
  exact contains_applyOrigination_of_mem _ _ (ev.sourceSubject, ev.timestamp)
    (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨ev, hMem, by simp [hRel]⟩,
      by simp [hClear, hLive]⟩)

/-- WS-SM SM9.D.8: the edge a content-moving syscall's plan carries, named once
so every per-site corollary below reads the same resolution. -/
private theorem mem_movesContent_edges {st : SystemState} {tid : SeLe4n.ThreadId}
    {decoded : SyscallDecodeResult} {e : TaintFlowEdge}
    (hClass : contentFlowClass decoded.syscallId = .movesContent)
    (hMem : e ∈ contentFlowEdges st tid decoded) :
    e ∈ (syscallTaintPlan st tid decoded).edges ∧
      (syscallTaintPlan st tid decoded).cleared = contentFlowClears st tid decoded := by
  constructor
  · simp only [syscallTaintPlan, hClass]; exact hMem
  · simp only [syscallTaintPlan, hClass]

-- WS-SM SM9.D.8 (**content-derived**): there is deliberately no
-- `taintPropagation_send_to_endpoint`.  A `.send`/`.call` declares no endpoint
-- sink (`senderTaintEdges`), so it leaves the endpoint's provenance untouched —
-- an endpoint buffers no content of its own, the delivered message rides the
-- direct receiver edge (`taintPropagation_send_to_receiver`) or stays in the
-- blocked sender's TCB, and a receiver reads the head sender directly rather than
-- an endpoint proxy.  This is what closes the stale-endpoint false positive;
-- `SmpInformationFlowSuite` §12 exhibits the untouched endpoint on concrete
-- distinct object ids.

/-- WS-SM SM9.D.8 (**send / call → rendezvous receiver**): when a receiver is
already queued, the sender's provenance reaches it directly.

`receiveQ.head` is the thread the arms themselves compute as `wokenReceiver?`,
so the object the plan tags is the object the delivery wakes. -/
theorem taintPropagation_send_to_receiver (st post : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (cap : Capability) (epId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId)
    (hClass : contentFlowClass decoded.syscallId = .movesContent)
    (hSid : decoded.syscallId = .send ∨ decoded.syscallId = .call)
    (hCap : syscallOperandCap? st tid decoded.capAddr = some cap)
    (hTarget : cap.target = .object epId)
    (hRecv : (st.getEndpoint? epId).bind (·.receiveQ.head) = some receiver)
    (hLive : taintHolderAt post receiver.toObjId = true) {t : Nat}
    (hSender : (st.declassificationTaint tid.toObjId).contains t = true) :
    ((applySyscallTaint (syscallTaintPlan st tid decoded) st post).declassificationTaint
      receiver.toObjId).contains t = true := by
  have hMem : ({ sink := receiver.toObjId, source := tid.toObjId } : TaintFlowEdge) ∈
      contentFlowEdges st tid decoded := by
    simp only [contentFlowEdges, hCap]
    rcases hSid with h | h <;> simp only [h, hTarget] <;> simp [senderTaintEdges, hRecv]
  obtain ⟨hIn, hCleared⟩ := mem_movesContent_edges hClass hMem
  refine taintPropagation_edge _ st post _ hIn ?_ hLive hSender
  rw [hCleared]; rcases hSid with h | h <;> simp [contentFlowClears, hCap, h]

/-- WS-SM SM9.D.8 (**receive / replyRecv ← sender**): a receiver picks up the
provenance of the blocked sender at `sendQ.head` directly — whether that sender
parked in an earlier syscall or arrives in this rendezvous.  The content-derived
model: there is no endpoint proxy to read, and the head-sender edge is exact
where a proxy would over-approximate to every queued sender. -/
theorem taintPropagation_receive_from_sender (st post : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (cap : Capability) (epId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId)
    (hClass : contentFlowClass decoded.syscallId = .movesContent)
    (hSid : decoded.syscallId = .receive ∨ decoded.syscallId = .replyRecv)
    (hCap : syscallOperandCap? st tid decoded.capAddr = some cap)
    (hTarget : cap.target = .object epId)
    (hSender : (st.getEndpoint? epId).bind (·.sendQ.head) = some sender)
    (hLive : taintHolderAt post tid.toObjId = true) {t : Nat}
    (hSrc : (st.declassificationTaint sender.toObjId).contains t = true) :
    ((applySyscallTaint (syscallTaintPlan st tid decoded) st post).declassificationTaint
      tid.toObjId).contains t = true := by
  have hMem : ({ sink := tid.toObjId, source := sender.toObjId } : TaintFlowEdge) ∈
      contentFlowEdges st tid decoded := by
    simp only [contentFlowEdges, hCap]
    rcases hSid with h | h
    · simp [h, hTarget, receiverTaintEdges, hSender]
    · simp only [h, hTarget]
      exact List.mem_append_left _ (by simp [receiverTaintEdges, hSender])
  obtain ⟨hIn, hCleared⟩ := mem_movesContent_edges hClass hMem
  refine taintPropagation_edge _ st post _ hIn ?_ hLive hSrc
  rw [hCleared]; rcases hSid with h | h <;> simp [contentFlowClears, hCap, h]

-- Three receive-side theorems are deliberately GONE, not moved — and PR #873
-- round 8 corrected *why*.  The reason recorded here was "they assert capability
-- provenance on a path that installs nothing", which stopped being true at round
-- 6: both `.receive` arms run `endpointReceiveDualWithCapsOnCore` and install
-- what a parked sender was carrying, and `.replyRecv`'s leg has since joined
-- them.  Leaving that reason in place presented a fixed bug as the justification
-- for an absence it does not justify.
--
-- The reason that actually holds is the standing scope decision `receiverTaintEdges`
-- states above and `senderTaintEdges_content_only` pins: **a CNode holds no
-- tracked content**, so a CSpace root is not a taint carrier on *either*
-- ordering.  Each of the three would have declared one:
--
--   * `taintPropagation_queued_receive_to_cspace` — a receiver-CNode sink.
--   * `taintPropagation_cspace_taints_consumer` — the root-to-subject feedback,
--     which ungated tagged a receiver with an unrelated earlier transfer's
--     provenance on an ordinary capless delivery.
--   * `taintPropagation_transfer_taints_receiver` — the receive-side direct
--     sender-root edge.
--
-- The send ordering does not have them either, for the same reason, so the two
-- orderings agree.  Restoring them is a *scope* change — tracking capability
-- provenance at slot granularity — which would delete
-- `senderTaintEdges_content_only` and restore the sinks on both orderings at
-- once.  It is not a wiring gap, and there is nothing left to wire.

/-- WS-SM SM9.D.9 (**reply → caller**): a reply message carries the replying
server's provenance to the caller the reply object records. -/
theorem taintPropagation_reply_to_caller (st post : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (cap : Capability) (rid : SeLe4n.ReplyId)
    (caller : SeLe4n.ThreadId)
    (hClass : contentFlowClass decoded.syscallId = .movesContent)
    (hSid : decoded.syscallId = .reply)
    (hCap : syscallOperandCap? st tid decoded.capAddr = some cap)
    (hTarget : cap.target = .replyCap rid)
    (hCaller : (st.getReply? rid).bind (·.caller) = some caller)
    (hLive : taintHolderAt post caller.toObjId = true) {t : Nat}
    (hReplier : (st.declassificationTaint tid.toObjId).contains t = true) :
    ((applySyscallTaint (syscallTaintPlan st tid decoded) st post).declassificationTaint
      caller.toObjId).contains t = true := by
  have hMem : ({ sink := caller.toObjId, source := tid.toObjId } : TaintFlowEdge) ∈
      contentFlowEdges st tid decoded := by
    simp only [contentFlowEdges, hCap, hSid, hTarget]
    simp [replyTaintEdges, hCaller]
  obtain ⟨hIn, hCleared⟩ := mem_movesContent_edges hClass hMem
  refine taintPropagation_edge _ st post _ hIn ?_ hLive hReplier
  rw [hCleared]; simp [contentFlowClears, hCap, hSid]

/-- WS-SM SM9.D.9 (**replyRecv → previous caller**): the reply half of the
server's steady-state loop carries the server's provenance to the caller the
reply object records — the hop a receive-leg-only plan would lose.  Whatever
the receive operand resolves to (WS-SX SX36): the reply runs before the receive
capability is read, so its edge does not wait on the operand. -/
theorem taintPropagation_replyRecv_reply_to_prevCaller (st post : SystemState)
    (tid : SeLe4n.ThreadId) (decoded : SyscallDecodeResult) (rcap : Capability)
    (rid : SeLe4n.ReplyId) (prevCaller : SeLe4n.ThreadId)
    (hClass : contentFlowClass decoded.syscallId = .movesContent)
    (hSid : decoded.syscallId = .replyRecv)
    (hXc : callerExtraCapsFault? st tid decoded.msgInfo.extraCaps = none)
    (hRCap : syscallOperandCap? st tid decoded.replyCPtr = some rcap)
    (hRTarget : rcap.target = .replyCap rid)
    (hCaller : (st.getReply? rid).bind (·.caller) = some prevCaller)
    (hLive : taintHolderAt post prevCaller.toObjId = true) {t : Nat}
    (hServer : (st.declassificationTaint tid.toObjId).contains t = true) :
    ((applySyscallTaint (syscallTaintPlan st tid decoded) st post).declassificationTaint
      prevCaller.toObjId).contains t = true := by
  have hLeg : ({ sink := prevCaller.toObjId, source := tid.toObjId } : TaintFlowEdge) ∈
      replyRecvReplyLegEdges st tid decoded := by
    simp only [replyRecvReplyLegEdges, hXc, hRCap, hRTarget, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
    simp [replyTaintEdges, hCaller]
  have hMem : ({ sink := prevCaller.toObjId, source := tid.toObjId } : TaintFlowEdge) ∈
      contentFlowEdges st tid decoded := by
    unfold contentFlowEdges
    cases hCap : syscallOperandCap? st tid decoded.capAddr with
    | none => simpa only [replyRecvOperandFreeEdges, hSid, ↓reduceIte] using hLeg
    | some cap =>
      rcases cap with ⟨target, _, _⟩
      simp only [hSid]
      cases target <;> simp only [List.mem_append] <;> first | exact Or.inr hLeg | exact hLeg
  obtain ⟨hIn, hCleared⟩ := mem_movesContent_edges hClass hMem
  refine taintPropagation_edge _ st post _ hIn ?_ hLive hServer
  rw [hCleared]
  unfold contentFlowClears
  cases syscallOperandCap? st tid decoded.capAddr <;> simp [hSid]

/-- WS-SM SM9.D.10 (**signal → notification, stored**): when no waiter is present
the badge is stored on the notification, so it carries the signaller's provenance
there until a `.notificationWait` consumes it.

Restricted to the no-waiter case (`declassifiedSignalReceiver? = none`): with a
waiter the badge is delivered directly and nothing is stored — the notification
is cleared, not tagged (`contentFlowClears`), which is the content-derived model
and what closes the stale-notification false positive. -/
theorem taintPropagation_signal_to_notification (st post : SystemState)
    (tid : SeLe4n.ThreadId) (decoded : SyscallDecodeResult) (cap : Capability)
    (nid : SeLe4n.ObjId)
    (hClass : contentFlowClass decoded.syscallId = .movesContent)
    (hSid : decoded.syscallId = .notificationSignal ∨ decoded.syscallId = .declassifySignal)
    (hCap : signalPlanOperand? st tid decoded = some cap)
    (hTarget : cap.target = .object nid)
    (hNoWaiter : declassifiedSignalReceiver? st nid = none)
    (hLive : taintHolderAt post nid = true) {t : Nat}
    (hSignaller : (st.declassificationTaint tid.toObjId).contains t = true) :
    ((applySyscallTaint (syscallTaintPlan st tid decoded) st post).declassificationTaint
      nid).contains t = true := by
  have hPlan : contentFlowEdges st tid decoded = signalTaintEdges st tid nid ∧
      contentFlowClears st tid decoded = signalClearedNotification st nid := by
    rcases hSid with h | h
    · simp only [signalPlanOperand?, h, reduceCtorEq, if_false] at hCap
      exact ⟨by simp [contentFlowEdges, hCap, h, hTarget],
        by simp [contentFlowClears, hCap, h, hTarget]⟩
    · simp only [signalPlanOperand?, h, if_true] at hCap
      obtain ⟨c0, h0⟩ := declassifyPlanOperand?_some hCap
      exact ⟨by simp [contentFlowEdges, h0, h, hCap, hTarget],
        by simp [contentFlowClears, h0, h, hCap, hTarget]⟩
  have hMem : ({ sink := nid, source := tid.toObjId } : TaintFlowEdge) ∈
      contentFlowEdges st tid decoded := by
    rw [hPlan.1]
    simp [signalTaintEdges, signalDelivery_stored_of_no_receiver st nid hNoWaiter]
  obtain ⟨hIn, hCleared⟩ := mem_movesContent_edges hClass hMem
  refine taintPropagation_edge _ st post _ hIn ?_ hLive hSignaller
  rw [hCleared, hPlan.2]
  simp [signalClearedNotification_of_no_receiver st nid hNoWaiter]

/-- WS-SM SM9.D.10 (**wait ← notification**): the *other* ordering.

With no waiter present a signal leaves the badge — and its provenance — on the
notification, and it is this arm that moves it to the waiter.  Omitting it would
lose hop 1 of the §3.6 chain in the signal-before-wait ordering, so the detector
would miss the design's own scenario half the time. -/
theorem taintPropagation_wait_from_notification (st post : SystemState)
    (tid : SeLe4n.ThreadId) (decoded : SyscallDecodeResult) (cap : Capability)
    (nid : SeLe4n.ObjId)
    (hClass : contentFlowClass decoded.syscallId = .movesContent)
    (hSid : decoded.syscallId = .notificationWait)
    (hCap : syscallOperandCap? st tid decoded.capAddr = some cap)
    (hTarget : cap.target = .object nid)
    (hNe : tid.toObjId ≠ nid)
    (hLive : taintHolderAt post tid.toObjId = true) {t : Nat}
    (hNotification : (st.declassificationTaint nid).contains t = true) :
    ((applySyscallTaint (syscallTaintPlan st tid decoded) st post).declassificationTaint
      tid.toObjId).contains t = true := by
  have hMem : ({ sink := tid.toObjId, source := nid } : TaintFlowEdge) ∈
      contentFlowEdges st tid decoded := by
    simp only [contentFlowEdges, hCap, hSid, hTarget]
    simp [waitTaintEdges]
  obtain ⟨hIn, hCleared⟩ := mem_movesContent_edges hClass hMem
  refine taintPropagation_edge _ st post _ hIn ?_ hLive hNotification
  rw [hCleared]; simp [contentFlowClears, hCap, hSid, hTarget, hNe]

/-- WS-SM SM9.D.10 (**the consumed transport is emptied**): after a
`.notificationWait` the notification carries **no** provenance.

The content-derived model made checkable: a wait consumes the whole pending
badge, so the object holds nothing afterwards and its taint must not outlive it.
Without this a later, unrelated badge through the same notification would hand
its receiver the previous badge's identity — a specific, unsaturated false
positive, which is exactly what `staleTaint_is_not_saturation` says must not
exist.

No trail hypothesis is needed: the final origination pass skips cleared keys
(`applySyscallTaint_cleared_empty`), so the notification ends empty whatever the
commit recorded — which is the property the bound-delivery ordering needed and
the reason the clear and the origination can no longer fight. -/
theorem waitClearsNotificationTaint (st post : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (cap : Capability) (nid : SeLe4n.ObjId)
    (hClass : contentFlowClass decoded.syscallId = .movesContent)
    (hSid : decoded.syscallId = .notificationWait)
    (hCap : syscallOperandCap? st tid decoded.capAddr = some cap)
    (hTarget : cap.target = .object nid) :
    (applySyscallTaint (syscallTaintPlan st tid decoded) st post).declassificationTaint nid =
      DeclassificationTaint.empty := by
  have hCleared : (syscallTaintPlan st tid decoded).cleared = [nid] := by
    simp only [syscallTaintPlan, hClass]
    simp [contentFlowClears, hCap, hSid, hTarget]
  exact applySyscallTaint_cleared_empty _ st post nid (by rw [hCleared]; simp)

/-- WS-SM SM9.D.10 (**the bound-delivery family, in one place**): on the bound
path the notification is not written, so all three of its taint consumers agree
that nothing about it changes.

Bound delivery produced three separate findings across three review rounds — the
clear, the edge, and the origination — because each consumer re-derived its own
answer from `declassifiedSignalReceiver?`, which cannot tell a bound target from
a waiter.  Deriving all three from `signalDelivery` makes disagreement
unwritable, and this theorem is that agreement stated once. -/
theorem signalDelivery_bound_leaves_notification_alone (st : SystemState)
    (nid : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (t : SeLe4n.ThreadId)
    (h : signalDelivery st nid = .toBound t) :
    signalClearedNotification st nid = [] ∧
    signalBypassedNotification st nid = [nid] ∧
    signalTaintEdges st tid nid = [{ sink := t.toObjId, source := tid.toObjId }] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [signalClearedNotification, signalBypassedNotification, signalTaintEdges, h]

/-- WS-SM SM9.D.10 (**the waiter path, for contrast**): delivery to a queued
waiter empties the notification, so it *is* cleared, is not bypassed, and the
receiver takes both the signaller's content and the notification's entry — the
latter carrying the fresh event through the origination seed. -/
theorem signalDelivery_waiter_empties_notification (st : SystemState)
    (nid : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (w : SeLe4n.ThreadId)
    (h : signalDelivery st nid = .toWaiter w) :
    signalClearedNotification st nid = [nid] ∧
    signalBypassedNotification st nid = [] ∧
    signalTaintEdges st tid nid =
      [ { sink := w.toObjId, source := tid.toObjId }
      , { sink := w.toObjId, source := nid } ] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [signalClearedNotification, signalBypassedNotification, signalTaintEdges, h]

/-- WS-SM SM9.D.13a (PR #873 rounds 7 and 9): **a bare downgrade of an idle
notification releases nothing**, so the fresh identity is originated **nowhere** —
not onto the empty target, and not onto the acting subject either.

Round 7 put the target in `bypassed`, which removed half of it: `originationTags`
also emits `(sourceSubject, timestamp)`, so the actor kept a tag for content it
never released — and since `declassificationActorTaint` snapshots the **actor**,
that subject's *next* downgrade would record the invented identity in
`predecessorTags` and the detector would report a laundering chain whose first
link carried nothing.  Round 9 moved the target to `noRelease`, which drops the
whole event rather than one of its two pairs.

`.declassify` clears nothing and declares no edge, so the notification's taint
and the subject's are both carried through the commit unchanged. -/
theorem declassify_idle_notification_bypassed (st : SystemState)
    (tid : SeLe4n.ThreadId) (decoded : SyscallDecodeResult) (cap : Capability)
    (nid : SeLe4n.ObjId) (ntfn : SeLe4n.Model.Notification)
    (hSid : decoded.syscallId = .declassify)
    (hCap : declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps = some cap)
    (hTarget : cap.target = .object nid)
    (hNtfn : st.getNotification? nid = some ntfn)
    (hIdle : ntfn.pendingBadge = none) :
    (syscallTaintPlan st tid decoded).noRelease = [nid] := by
  simp [syscallTaintPlan, contentFlowClass, hSid, declassifyBypassedTargets, hCap,
    hTarget, declassifyBypassedTarget, declassifyTargetHoldsContent, hNtfn, hIdle]

/-- WS-SM SM9.D.13a (PR #873 round 7): **and a downgrade of a notification that
IS holding a badge originates onto it**, which is what makes the theorem above a
precision fix rather than a hole.

The load-bearing direction.  Skipping origination is an *under*-approximation,
the one this module must never make by accident, so the skip is licensed only by
positively established emptiness — a notification with a pending badge keeps the
tag, and so does the subject that downgraded it, because that is content the
downgrade really released. -/
theorem declassify_pending_notification_not_bypassed (st : SystemState)
    (tid : SeLe4n.ThreadId) (decoded : SyscallDecodeResult) (cap : Capability)
    (nid : SeLe4n.ObjId) (ntfn : SeLe4n.Model.Notification) (b : SeLe4n.Badge)
    (hSid : decoded.syscallId = .declassify)
    (hCap : declassifyPlanOperand? st tid decoded.capAddr decoded.msgInfo.extraCaps = some cap)
    (hTarget : cap.target = .object nid)
    (hNtfn : st.getNotification? nid = some ntfn)
    (hPending : ntfn.pendingBadge = some b) :
    (syscallTaintPlan st tid decoded).noRelease = [] := by
  simp [syscallTaintPlan, contentFlowClass, hSid, declassifyBypassedTargets, hCap,
    hTarget, declassifyBypassedTarget, declassifyTargetHoldsContent, hNtfn, hPending]

/-- WS-SM SM9.D.13a (PR #873 round 9): **a no-release event contributes nothing
to the origin list** — neither its target pair nor its actor pair.

The statement the round-7 fix was missing.  `originationTags` emits two pairs per
event and the `bypassed` filter removes them by *key*, which cannot tell which
event a `(subject, timestamp)` pair came from — so suppressing the target left
the actor tagged with an identity nothing released, and since
`declassificationActorTaint` snapshots the **actor**, that subject's next
downgrade would record the invented identity as its predecessor.

Stated as "the event contributes nothing", which is the property, rather than as
"this key is absent", which is not: a key can also arrive from a *different*
event, and a claim that conflated the two would be false for reasons having
nothing to do with the release. -/
@[simp] theorem originationTags_cons_noRelease (noRelease : List SeLe4n.ObjId)
    (ev : DeclassificationEvent) (events : List DeclassificationEvent)
    (hRel : ev.targetObject ∈ noRelease) :
    originationTags noRelease (ev :: events) = originationTags noRelease events := by
  simp [originationTags, hRel]

/-- WS-SM SM9.D.13a (PR #873 round 9): **and an event that DID release
contributes both pairs** — the load-bearing direction.

Suppression is an under-approximation, the one this module must never make by
accident, so the two theorems are stated together: without this one the first
would also hold of a broken `originationTags` that emitted nothing ever. -/
theorem originationTags_cons_release (noRelease : List SeLe4n.ObjId)
    (ev : DeclassificationEvent) (events : List DeclassificationEvent)
    (hRel : ev.targetObject ∉ noRelease) :
    originationTags noRelease (ev :: events) =
      (ev.targetObject, ev.timestamp) :: (ev.sourceSubject, ev.timestamp) ::
        originationTags noRelease events := by
  simp [originationTags, hRel]

/-- WS-SM SM9.D.10 (**a bypassed object keeps what it had**): the fresh event is
not originated onto a notification the delivery went around, and — unlike a
clear — its existing provenance survives untouched.

This is the round-7 property: the bound path records the notification as the
event's `targetObject`, but the badge never landed there, so tagging it would
attach a fresh unsaturated identity to an object holding either nothing or a
*different*, still-stored badge. -/
theorem bypassedObject_not_originated (plan : TaintPlan) (pre post : SystemState)
    (o : SeLe4n.ObjId) (hBypass : o ∈ plan.bypassed) (hClear : o ∉ plan.cleared)
    (hFlow : o ∉ plan.edges.map (fun e => e.sink)) :
    (applySyscallTaint plan pre post).declassificationTaint o =
      post.declassificationTaint o := by
  have hOrigF : o ∉ (liveOriginationTags plan post (planOriginationTags plan pre post)).map
      (·.fst) := by
    intro hm
    obtain ⟨q, hq, hqo⟩ := List.mem_map.mp hm
    have hkeep := (List.mem_filter.mp hq).2
    rw [← hqo] at hBypass
    simp [hBypass] at hkeep
  rw [applySyscallTaint_declassificationTaint]
  unfold taintStepTable
  rw [applyOrigination_not_mem o _ _ hOrigF,
      applyTaintClears_not_mem o _ _ hClear,
      applyTaintFlow_not_mem _ o _ _ (liveTaintEdges_not_mem_sinks post hFlow)]

/-- WS-SM SM9.D.12 / SM9.D.15 (**the distinction that keeps the residual claim
true**): stale taint is **not** saturation.

The over-approximation SM9.D.15 accepts is the saturating top: an object that
has received more than `maxTaintTags` distinct downgrades names identities it
never received.  Taint that outlives the content it describes would produce a
*different* imprecision — a specific, unsaturated identity attached to an object
that never received anything from it — and the two must not be conflated,
because the claim "the residual imprecision is saturation" would be false the day
it was written.

There is exactly **one** way an object can outlive its content — no transition
re-creates an object at an occupied id, since every object is carved into a
fresh one — and it is closed by a clear rather than a frame:

* a **consumed transport** — a `.notificationWait` takes the whole pending badge,
  and a signal delivered straight to a waiter stores none — so a framed
  notification would hand the *next* unrelated badge's receiver the previous
  one's provenance (`contentFlowClears`).  Endpoints cannot produce this at all,
  because they are not taint sinks: they buffer no content of their own, and a
  receiver reads the head sender directly (`senderTaintEdges`).

With it closed, the residual really is saturation.

Exhibited rather than argued: a table carrying one specific tag at an object,
unsaturated, whose only removal is the clear. -/
theorem staleTaint_is_not_saturation :
    ∃ (tbl : TaintMap) (oid : SeLe4n.ObjId) (t : Nat),
      (tbl oid).saturated = false ∧
      (tbl oid).contains t = true ∧
      ((tbl.clearAt oid) oid).contains t = false := by
  refine ⟨TaintMap.empty.joinAt (SeLe4n.ObjId.ofNat 7) (DeclassificationTaint.singleton 3),
          SeLe4n.ObjId.ofNat 7, 3, by decide, by decide, by decide⟩

-- ============================================================================
-- §3d  WS-SM SM9.D.17 — the write set, and the lock that serialises it
-- ============================================================================

/-! ### The serialization subject is the *key's own lock*.

`SystemState.declassificationTaint` is a table keyed by `ObjId`, represented —
like `SystemState.objects` — as a single field.  That representation is what
makes the question sharp: is a taint write serialised by the coarse table lock
(`stateLevelLock`, hierarchy level 0), or by the lock the transition already
holds on the object the write is keyed at?

The codebase already answers it for the object store, and the answer is the
per-object lock.  `storeObject` writes one key of `SystemState.objects` and no
`lockSet_<τ>` declares the `.objStore` table key for it; that key is reserved for
*structural* table operations, which is why `stateLevelLock` appears in exactly
three footprints before this phase — `lockSet_declassify`, `lockSet_auditRead`
and `lockSet_auditDrain` — all of which write the audit **trail**, a `List`
whose append is genuinely not key-decomposable (both writers read the length,
both write the whole list, and one append is lost).

A keyed table is decomposable, so declaring `stateLevelLock` on the eight
content-moving syscalls would be both inconsistent with the object store's own
discipline and materially worse than it: it puts a single globally-contended
lock on `.send` / `.receive` / `.call` / `.reply` / `.replyRecv` /
`.notificationSignal` / `.notificationWait`, so two cores performing unrelated
IPC on unrelated endpoints would serialise against each other.  For a
microkernel whose IPC path is the product, that is not a footprint refinement —
it is a design regression, and it fails the SM5.J tick-budget reasoning the
`smp_ipc_suite` and `smp_notification_suite` fixtures pin (`|lockSet| · 3 · tCs`
at `tCs = 60µs` fits a 1 ms tick only up to five locks).

So the declared subject is the object's own lock, and what this section supplies
is the fact that makes that declaration checkable rather than asserted: the
**write set** of a plan, and the frame proving the table is untouched outside
it.

**And a *clear* is a write** (PR #873 round 7).  The rule above was applied to
the flow sinks and the origination keys and skipped the third member of
`taintWriteKeys`.  Every `cleared` key is now the notification the invoked
capability names, which the arm already write-locks, so a clear and a delivery
into the same object cannot have disjoint footprints.

**Implementation obligation, registered rather than assumed.**  The model writes
the field whole, so the key-local reading is sound only if the runtime realises
the table as per-object storage — a store at slot `o` for
`TaintMap.set _ o _`.  Until it does, two cores committing disjoint taint keys
from their own pre-states would each write the whole field and the later commit
would discard the other's provenance.  That is precisely the obligation
`SystemState.objects` already carries for `storeObject` under the same
discipline, and it is discharged the same way: by the representation, at SM10.1.

It is carried as `UncoveredLockDomain.taintWordsPerKeyCommit`
(`InformationFlow/FineLockFlow.lean`), not as this paragraph.  A docstring is
something a later cut can enable fine locks without ever reading; the inventory's
completeness theorem is quantified over the *constructors*, so the entry has to
be deleted deliberately — which is only sound once the representation exists. -/

/-- WS-SM SM9.D.17: **the objects a plan's flows write.**

The sink of every declared edge — the object content reaches.  Sources are
*read*, so they are not in the write set (a read lock on the source suffices,
which is what `lockSet_notificationSignal`'s `.read` on the signaller's TCB
already is). -/
def taintFlowSinks (plan : TaintPlan) : List SeLe4n.ObjId :=
  plan.edges.map (·.sink)

/-- WS-SM SM9.D.17: **the objects an origination tags.**

An audit event tags its target and its actor's TCB.  This list is empty unless
the commit appended to the trail, which only `.declassify` and
`.declassifySignal` do — `taintOriginationKeys_nil_of_no_events` is that premise
made checkable.

**Both keys ride their own object locks.**  The earlier reading of this — that
`stateLevelLock`, which those two footprints declare for the trail append,
covered the origination keys as well — does not hold, and the reason is the
decision made immediately above.  `stateLevelLock` serialises a transition
against other *state-level* writers and against nothing else; an ordinary IPC
writing the same object's taint holds only that object's lock and, by that
decision, no state-level lock at all.  Two such commits would have provably
disjoint footprints while both writing one taint key, and 2PL would admit them
concurrently with one update lost.

So `lockSet_declassify` holds the actor TCB in **write** mode and carries the
resolved target's own lock, and `lockSet_declassifySignal` inherits the
notification write from the signal it wraps.
`lockSet_declassify_originationKeys_write_mem` is the checkable form. -/
def taintOriginationKeys (plan : TaintPlan) (pre post : SystemState) : List SeLe4n.ObjId :=
  (planOriginationTags plan pre post).map (·.fst)

/-- WS-SM SM9.D.17: **the full write set** — flow sinks, cleared ids, and
origination targets. -/
def taintWriteKeys (plan : TaintPlan) (pre post : SystemState) : List SeLe4n.ObjId :=
  taintFlowSinks plan ++ plan.cleared ++ taintOriginationKeys plan pre post

/-- WS-SM SM9.D.17: an origination writes nothing when the commit appended no
event — so for the six content-moving syscalls that do not touch the trail the
write set is exactly the declared sinks. -/
@[simp] theorem taintOriginationKeys_nil_of_no_events (plan : TaintPlan)
    (pre post : SystemState) (h : newlyRecordedEvents pre post = []) :
    taintOriginationKeys plan pre post = [] := by
  simp [taintOriginationKeys, planOriginationTags, h, originationTags]

/-- WS-SM SM9.D.13a: an arm that cannot record writes no origination key, without
the trail being consulted — the write-set half of the same skip
`planOriginationTags` performs at the apply. -/
@[simp] theorem taintOriginationKeys_nil_of_not_originates (plan : TaintPlan)
    (pre post : SystemState) (h : plan.originates = false) :
    taintOriginationKeys plan pre post = [] := by
  simp [taintOriginationKeys, planOriginationTags, h]

/-- WS-SM SM9.D.17 (**the key-locality frame**): outside its write set a plan
leaves the taint table literally unchanged.

This is what licenses declaring the propagation under the *object* locks the
transition already holds rather than under `stateLevelLock`: the update at key
`o` is a function of `o`'s own entry and its declared sources, and every key
the plan does not name is carried through untouched. -/
theorem applySyscallTaint_frame_off_writeKeys (plan : TaintPlan)
    (pre post : SystemState) (o : SeLe4n.ObjId)
    (h : o ∉ taintWriteKeys plan pre post) :
    (applySyscallTaint plan pre post).declassificationTaint o =
      post.declassificationTaint o := by
  have hFlow : o ∉ taintFlowSinks plan := fun hm => h (by
    simp only [taintWriteKeys, List.mem_append]; exact Or.inl (Or.inl hm))
  have hClear : o ∉ plan.cleared := fun hm => h (by
    simp only [taintWriteKeys, List.mem_append]; exact Or.inl (Or.inr hm))
  have hOrig : o ∉ taintOriginationKeys plan pre post := fun hm => h (by
    simp only [taintWriteKeys, List.mem_append]; exact Or.inr hm)
  have hOrigF : o ∉ (liveOriginationTags plan post (planOriginationTags plan pre post)).map
      (·.fst) := by
    intro hm
    obtain ⟨q, hq, hqo⟩ := List.mem_map.mp hm
    exact hOrig (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hqo⟩)
  rw [applySyscallTaint_declassificationTaint]
  unfold taintStepTable
  rw [applyOrigination_not_mem o _ _ hOrigF,
      applyTaintClears_not_mem o _ _ hClear,
      applyTaintFlow_not_mem _ o _ _ (liveTaintEdges_not_mem_sinks post hFlow)]

/-- WS-SM SM9.D.17: two plans whose write sets are disjoint touch disjoint keys,
so **applying both preserves each one's result at its own keys** — in either
order, and at every key.

The model-level content of "the object's own lock is a sufficient serialization
subject": with disjoint write sets the two updates are independent, which is
exactly the property a per-object representation realises and a single
whole-field word would not.

Both plans are genuinely applied here.  An earlier form of this theorem bound
`planA` and then concluded only about `planB`, which made it a restatement of
`applySyscallTaint_frame_off_writeKeys` — true, but silent about composition,
and therefore silent about the very thing the footprint argument cites it for.
The composition is taken over a **common** state, since that is the shape two
concurrent commits have. -/
theorem taintWriteKeys_disjoint_updates_independent
    (planA planB : TaintPlan) (pre st : SystemState) (o : SeLe4n.ObjId)
    (hA : o ∈ taintWriteKeys planA pre st)
    (hDisj : ∀ k ∈ taintWriteKeys planA pre st, k ∉ taintWriteKeys planB pre st)
    (hKeysB : taintWriteKeys planB pre (applySyscallTaint planA pre st)
      = taintWriteKeys planB pre st) :
    -- B's application leaves A's key alone …
    (applySyscallTaint planB pre st).declassificationTaint o =
      st.declassificationTaint o ∧
    -- … and A's result at that key survives B being applied on top of it.
    (applySyscallTaint planB pre (applySyscallTaint planA pre st)).declassificationTaint o =
      (applySyscallTaint planA pre st).declassificationTaint o := by
  have hNotB : o ∉ taintWriteKeys planB pre st := hDisj o hA
  refine ⟨applySyscallTaint_frame_off_writeKeys planB pre st o hNotB, ?_⟩
  exact applySyscallTaint_frame_off_writeKeys planB pre (applySyscallTaint planA pre st) o
    (by rw [hKeysB]; exact hNotB)

/-- WS-SM SM9.D.17 (**order-independence at a disjoint key**): with disjoint
write sets, the key `planA` writes ends up carrying `planA`'s value whichever
order the two plans are applied in.

The composition statement the per-object serialization argument actually needs:
not merely that each plan frames the other's keys, but that the *interleaving*
cannot change the outcome — which is what makes two concurrent commits holding
different object locks safe. -/
theorem taintWriteKeys_disjoint_order_independent
    (planA planB : TaintPlan) (pre st : SystemState) (o : SeLe4n.ObjId)
    (hA : o ∈ taintWriteKeys planA pre st)
    (hDisj : ∀ k ∈ taintWriteKeys planA pre st, k ∉ taintWriteKeys planB pre st)
    (hKeysB : taintWriteKeys planB pre (applySyscallTaint planA pre st)
      = taintWriteKeys planB pre st)
    -- `planA`'s effect at its own key is computed from the same inputs either
    -- way: its sources are read from `pre`, and `planB` did not touch `o`.
    (hStable :
      (applySyscallTaint planA pre (applySyscallTaint planB pre st)).declassificationTaint o =
        (applySyscallTaint planA pre st).declassificationTaint o) :
    (applySyscallTaint planB pre (applySyscallTaint planA pre st)).declassificationTaint o =
      (applySyscallTaint planA pre (applySyscallTaint planB pre st)).declassificationTaint o := by
  rw [hStable]
  exact applySyscallTaint_frame_off_writeKeys planB pre (applySyscallTaint planA pre st) o
    (by rw [hKeysB]; exact hDisj o hA)

/-- WS-SM SM9.D.17: **the trail writers are the only originators.**

A syscall that appends no audit event has an empty origination set, so its taint
write set is confined to the objects its own edges and clears name — each of
which the transition itself writes, and each under a declared write lock.

That sentence used to carry an exception: the capability-transfer sink, the
receiver's CSpace root, whose write the send/call footprints have never
declared.  The exception is gone because the sink is — a CNode holds no tracked
content, so it is not a taint carrier at all (see the out-of-scope note in §3a).
The *object* write `ipcUnwrapCaps` performs at that key was always an SM3.B
footprint gap rather than a property of this layer, and **WS-RR RR7.7 + RR7.8
closed it**: the send and call footprints declare the transfer's destination
CSpace root and the state-level lock its CDT write needs, resolved from the same
pre-state expression the transitions evaluate
(`endpointSendDualWithCaps_object_writes_declared`,
`endpointCallWithCaps_object_writes_declared`).  The
`UncoveredLockDomain.capTransferReceiverCnode` entry that recorded it is
deleted.

The two syscalls that *do* append (`.declassify`, `.declassifySignal`) hold
their origination keys under those keys' own object locks —
`lockSet_declassify_originationKeys_write_mem` — not under the state-level lock
the append needs, which orders them against other state-level writers only. -/
theorem taintWriteKeys_of_no_events (plan : TaintPlan) (pre post : SystemState)
    (h : newlyRecordedEvents pre post = []) :
    taintWriteKeys plan pre post = taintFlowSinks plan ++ plan.cleared := by
  simp [taintWriteKeys, taintOriginationKeys_nil_of_no_events plan pre post h]

/-- WS-SM SM9.D.17: an inert syscall writes no key at all.

Hypothesis-free since SM9.D.13a, for the same reason `applySyscallTaint_inert`
is: an inert plan cannot record, so its origination key set is empty without the
trail being consulted. -/
theorem taintWriteKeys_inert (pre post : SystemState) :
    taintWriteKeys TaintPlan.inert pre post = [] := by
  simp [taintWriteKeys, taintOriginationKeys, planOriginationTags, taintFlowSinks,
    TaintPlan.inert]

-- ============================================================================
-- §4  WS-SM SM9.D.6 / SM9.D.18 — the propagation is invisible
-- ============================================================================

/-- WS-SM SM9.D.6: **the propagation write moves no observer's view.**

The store moves only in its taint words (`applySyscallTaint_objectsAgreeOffTaint`),
which the projection strips (`projectState_of_objectsAgreeOffTaint`), and every
other field moves as the frame says (`applySyscallTaint_frame`).  Stated here so
every consumer of the entry seam — the SM8.D bracket, the per-core
non-interference inventory, the SM8.B live-arm results — reads one name rather
than re-deriving it. -/
theorem applySyscallTaint_preserves_projection (ctx : LabelingContext)
    (observer : IfObserver) (plan : TaintPlan) (pre post : SystemState) :
    projectState ctx observer (applySyscallTaint plan pre post) =
      projectState ctx observer post :=
  projectState_of_objectsAgreeOffTaint ctx observer
    (applySyscallTaint_objectsAgreeOffTaint plan pre post)
    (applySyscallTaint_frame plan pre post)

end SeLe4n.Kernel
