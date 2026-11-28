#!/usr/bin/env python3
"""Fail if a live syscall arm moves content its taint classification does not admit.

WS-SM SM9.D.7.  `contentFlowClass` (`InformationFlow/TaintPropagation.lean`) is
a **total** `SyscallId -> ContentFlowClass`, so a new syscall is a missing case
at elaboration.  That is necessary and not sufficient, and WS-SM SM9 §3.7
says why in the sharpest
form the plan reaches: *totality over the wrong domain proves nothing about the
right one*.  `SyscallId` is exhaustive of dispatch **arms**; the taint
propagation is about **sub-transitions**, and no type in the tree enumerates
those.

So the completeness of the classification is established by **reach**, in the
idiom `check_live_arm_per_core_routing.py` already set for exactly this shape of
obligation: start from the live arms, walk the transitive callees through Lean's
elaborated environment, and fail on any arm that reaches a content write its
class does not admit.

Three properties, and each one has caught a different mistake in review:

* **(A) No unclassified content movement.**  An arm classified `.inert` must
  not reach a constant that writes a content channel.
  A missed site here is a detector that misses real laundering — the unsafe
  direction.
* **(B) No vacuous classification.**  An arm classified `.movesContent` must
  reach one.  A classification that claims content movement and declares no
  edges is a lie in the other direction, and it is exactly what a hand-written
  table drifts into.
* **(C) One taint writer.**  The constants that write an object's taint words
  (the ten `taintTag0..7` / `taintCount` / `taintSaturated` fields of `TCB` and
  `Notification`, which hold the provenance since WS-ZA ZA5.12 retired the
  table) must be exactly the declared propagation surface.  This is the
  machine-checked form of SM9.D.12's "frames for every non-content transition":
  rather than hand-writing a frame lemma per transition, the gate establishes
  that no other constant can move those fields at all.  The constructions the
  sweep also reports are derived and only pinned by `TAINT_WORD_CONSTRUCTIONS`;
  their kind is named because a construction and a clear are the same term.

**What a content channel is — a declared scope, not a derivation.**  This model
tracks user *payload*: `TCB.pendingMessage` (the IPC message a thread holds) and
`Notification.pendingBadge` (the badge).  That list is a **threat-model boundary**, and
it is stated on the Lean side as `contentTrackedFields`, which this file's
`CONTENT_CHANNELS` mirrors; `contentFlowClass`'s docstring cites the same
boundary, and `capabilityBadgeChannel_out_of_scope` records the one deliberate
exclusion as a theorem.

The exclusion worth naming, because it is the one an arm could hide behind:
`CNode.slots`.  A capability's badge and rights are caller-supplied on a
`.cspaceMint`, so a mint *does* write caller-controlled bits into a CNode — but
those bits are capability **metadata** (the authority a capability names), not
payload, and tracking them would have to follow every `cspace*` operation and
every badged delivery.  So a cap-slot write is out of scope **by declaration**,
and the classification of an arm that only writes cap slots is a scope statement
rather than a claim that its writes are self-loops.  Changing that decision means
adding the channel here *and* deleting the Lean theorem — one edit, two places
that must agree, rather than a silent widening.

Within the declared scope the probe finds *writes* structurally: an application
of the structure's constructor whose argument at that field's index is neither a
projection of the same record (an unchanged field in a `{ r with ... }` update)
nor a closed term (`none`, `.idle` — a **clear**, which destroys content rather
than moving it).  No spelling of the update can hide from that, which is the
reason detection runs against the elaborated environment and not against source
text.

**Reach, stated honestly.**  Arm bodies come from the source text of the three
dispatch functions — text answers "which functions does this arm name" correctly
— read through the comment-free code view, so a commented-out call cannot add a
root and a docstring cannot remove one.  Everything after that is the elaborated
environment.  The walk is bounded by `--depth`; `--self-test` is the check that
the reach is not vacuous, planting a content write under an inert arm and
requiring the gate to find it.

Usage:  scripts/check_content_flow_coverage.py [--depth N] [--list] [--self-test]
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "scripts"))
import lean_code_view  # noqa: E402  (needs the path insert above)

API = os.path.join(REPO, "SeLe4n", "Kernel", "API.lean")
TAINT = os.path.join(REPO, "SeLe4n", "Kernel", "InformationFlow", "TaintPropagation.lean")

# The two dispatch functions whose arms are the live roots: the capability-only
# tier and the flow-checked dispatcher that matches it first.
DISPATCHERS = ("dispatchCapabilityOnly", "dispatchWithCapChecked")

# WS-SM SM9.D.7 (C): the declared taint-writing surface.  Every other constant
# in the tree must leave the objects' taint words alone — which is what makes
# the apply step "the one writer" a checked fact.  Entries are the propagation
# API itself plus the entry points that apply it.
#
# WS-ZA ZA5.12: the provenance is the taint words of the thread or notification
# it describes, so the surface is the word API: the two field writers
# (`TCB.withTaintWords`, `Notification.withTaintWords`), the object-level write,
# join and erase over them, and the state-level slot write and the per-key join
# and clear (`SystemState.joinTaintScalarsAt`, `joinTaintAt`, `clearTaintAt`).
# Above those sit the spec step's map-level folds (`TaintMap.set` / `joinAt` /
# `clearAt`, `applyTaintFlow`, `applyTaintClears`, `applyOrigination`), which
# compute the provenance a step leaves without writing any state, and the step
# as the dispatchers run it.
DECLARED_TAINT_WRITERS = {
    "SeLe4n.Model.TCB.withTaintWords",
    "SeLe4n.Model.Notification.withTaintWords",
    "SeLe4n.Model.KernelObject.withTaintWords",
    "SeLe4n.Model.KernelObject.joinTaintWords",
    "SeLe4n.Model.KernelObject.joinTaintScalars",
    "SeLe4n.Model.SystemState.joinTaintScalarsAt",
    "SeLe4n.Kernel.TaintMap.set",
    "SeLe4n.Kernel.TaintMap.joinAt",
    "SeLe4n.Kernel.TaintMap.clearAt",
    "SeLe4n.Kernel.applyTaintFlow",
    "SeLe4n.Kernel.applyTaintClears",
    "SeLe4n.Kernel.applyOrigination",
    "SeLe4n.Kernel.applySyscallTaint",
    # WS-ZA: the apply step as the compiled dispatchers run it -- given the
    # pre-state fields it reads (`applySyscallTaintAfter_pre` says the two
    # agree), and the signal arm's step over its own taint case
    # (`signalTaintStep_eq`), and the wait arm's step on the capability its
    # operand resolved to (`waitTaintStep_eq`).  WS-ZA ZA4.7: the send's step
    # (shared by call and reply) and the receive's, each without the plan
    # (`sendTaintStep_eq`, `replyTaintStep_eq`, `receiveTaintStep_eq`), and
    # reply-receive's, the receive's step then the send's
    # (`replyRecvTaintStep_eq`); it writes the words only through those two.
    "SeLe4n.Kernel.applySyscallTaintAfter",
    "SeLe4n.Kernel.signalTaintStep",
    "SeLe4n.Kernel.waitTaintStepOfCap",
    "SeLe4n.Kernel.sendTaintStep",
    "SeLe4n.Kernel.receiveTaintStep",
    "SeLe4n.Kernel.replyRecvTaintStep",
    # WS-ZA ZA5.11: the step as a fold of per-key joins and clears
    # (`joinTaintAt`, `clearTaintAt`); `applyTaintStep` is the fold and
    # `taintStepTable` the map it computes.
    "SeLe4n.Kernel.joinTaintAt",
    "SeLe4n.Kernel.clearTaintAt",
    "SeLe4n.Kernel.applyTaintStep",
    "SeLe4n.Kernel.taintStepTable",
    # WS-ZA ZA5.12: the declassify arms' fused steps (`declassifyTaintStep_eq`,
    # `declassifySignalTaintStep_eq`) and the origination they apply: the
    # window over the trail's new events and the pass that joins each one's tag
    # (`originateWindow`, `originationPass`), and the seed that folds the
    # trail's tags into one key's words (`seedWords`, `seedWordsFrom`).
    "SeLe4n.Kernel.declassifyTaintStep",
    "SeLe4n.Kernel.declassifySignalTaintStep",
    "SeLe4n.Kernel.originateWindow",
    "SeLe4n.Kernel.originationPass",
    "SeLe4n.Kernel.seedWords",
    "SeLe4n.Kernel.seedWordsFrom",
    # WS-SX SX36: the reply-receive's after-reply steps.  The commit's step
    # (`checkedArmTaint`: the entry plan's, or the after-reply route's
    # `replyRecvAfterReplyTaint`), and a refusal's, decided on the state the
    # refusal reports: the reply leg's edge where the caller no longer waits
    # (`replyRecvRefusalTaint`), the receive leg's where the sender no longer
    # waits (`replyRecvReceiveLegRefusalTaint`); and those two without the plan
    # (`replyRecvRefusalTaintStep`, `receiveLegRefusalTaintStep`), the compiled
    # route's (`replyRecvAfterReplyRunR_eq`).  The entry-resolved route's
    # refusal follows the same rule on the entry state
    # (`replyRecvEntryRefusalTaint`), compiled without the plan
    # (`replyRecvEntryRefusalTaintStep`, `replyRecvEntryRefusalTaint_eq_step`),
    # out of line on the captured words (`replyRecvEntryRefusalStepW`,
    # definitionally that step: `replyRecvEntryRefusalStepW_fields`).
    "SeLe4n.Kernel.checkedArmTaint",
    "SeLe4n.Kernel.replyRecvEntryRefusalTaint",
    "SeLe4n.Kernel.replyRecvEntryRefusalTaintStep",
    "SeLe4n.Kernel.replyRecvEntryRefusalStepW",
    "SeLe4n.Kernel.replyRecvAfterReplyTaint",
    "SeLe4n.Kernel.replyRecvRefusalTaint",
    "SeLe4n.Kernel.replyRecvReceiveLegRefusalTaint",
    "SeLe4n.Kernel.replyRecvRefusalTaintStep",
    "SeLe4n.Kernel.receiveLegRefusalTaintStep",
}

# **`v0.35.60`: the FROZEN propagation surface, as mirrors.**
#
# A frozen object carries the **same taint words** as a live one, so the frozen
# mirror's propagation primitives name the same API and check (C) reports them.
# They are not part of the live surface — they rewrite frozen objects, never a
# live `SystemState`'s — so folding them into `DECLARED_TAINT_WRITERS` would
# dilute the live one-writer fact into "one live writer and some others".
#
# They are declared as **mirrors** instead, each naming the live counterpart it
# reproduces — the shape `ReplyStackWriteCensus`'s `.mirrors` constructor already
# uses for exactly this question, and `frozenBranchLiveOperation` for its own.  A
# counterpart named in a comment is a claim nothing reconciles, so the map is
# reconciled in **both** directions: a key the probe no longer reports is stale,
# and a value outside `DECLARED_TAINT_WRITERS` names a live surface that does not
# exist.
#
# Surfaced by promoting `SeLe4n/Kernel/FrozenOps/` into the library root at
# `v0.35.60`.  Before that it was in neither root and in no staged allowlist, so
# it sat outside this gate's derived domain along with five of the six Tier 1
# censuses — which is why `DECLARED_TAINT_CONSUMERS`'s own note below records a
# "frozen/live taint-layer mismatch" that survived until a differential scenario
# could start from a tagged state.  This is that gap given a declaration.
# WS-ZA ZA5.12: the table is gone, and the frozen join and clear
# (`frozenTaintFlow`, `frozenTaintClear`) write the words only through the one
# frozen slot write, which writes a thread's or a notification's words exactly as
# the live object-level write does (`KernelObject.withTaintWords` over the two
# field writers).  So the slot write is the one mirror, and the join and clear
# above it name no member of the API.
DECLARED_FROZEN_TAINT_WRITERS = {
    "private@SeLe4n.Kernel.FrozenOps.frozenMapTaintWords":
        "SeLe4n.Model.TCB.withTaintWords",
}

# The two content channels, as (structure, field) pairs.  Named because they are
# the *subject* the gate is about; the gate then checks that the domain it
# quantifies over — every live arm — is exhaustive of what it polices.
# WS-SM SM9.D.7 (C): definitions that legitimately consume the taint-writing API
# without being part of it — the live entry point that applies a plan, and the
# planner that builds one.  Anything else naming the API is a finding.
DECLARED_TAINT_CONSUMERS = {
    # PR #873 round 6: the seam sits at the **dispatcher**, not at the entry
    # above it.  It used to be the entry, and that was the defect: an
    # integrator writing a production user-space entry calls
    # `dispatchSyscallChecked` directly and never reached a seam sitting one
    # layer up — content moved with no provenance.
    # The dispatcher now applies the plan and the entry inherits it, which is
    # why the entry does not appear here: it names the dispatcher, not the
    # API.  (The unchecked dispatcher that also applied it was retired, owner
    # decision 2026-11-13.)
    "SeLe4n.Kernel.dispatchSyscallChecked",
    # WS-ZA: the arm-then-apply steps inside the checked dispatchers' compiled
    # forms, each form proven equal to the dispatcher it replaces
    # (`dispatchSyscallChecked_eq_impl`; the refusal-carrying signal and wait
    # arms', `waitOperandArmThenTaintR_eq`).
    "SeLe4n.Kernel.dispatchCheckedArmThenTaint",
    # WS-SX SX36: the after-reply route, compiled and specified: its one
    # compiled form (`replyRecvAfterReplyRunR`, proven the specification's by
    # `replyRecvAfterReplyRunR_eq`) and a refusal's taint, the receive leg's
    # step then the reply leg's (`replyRecvAfterReplyRefusalTaint`).
    "SeLe4n.Kernel.replyRecvAfterReplyRunR",
    "SeLe4n.Kernel.replyRecvAfterReplyRefusalTaint",
    # WS-SX SX38: the after-reply route with its reply leg in place, its taint
    # steps on words captured before the reply, proven the compiled form's
    # report (`replyRecvAfterReplyRoute_eq`), and its body on the entry
    # state's reads taken first (`replyRecvAfterReplyRouteOn`).
    "SeLe4n.Kernel.replyRecvAfterReplyRoute",
    "SeLe4n.Kernel.replyRecvAfterReplyRouteOn",
    # And the routed arms' flow refusal, the entry refusal's step on words
    # captured before it, proven the arm's report
    # (`replyRecvRoutedArmK_flowRefused`).
    "SeLe4n.Kernel.replyRecvFlowRefusalReport",
    # And the routed reply-receive's specification in seL4's order, which takes
    # those two steps (`replyRecvRoutedR_eq`; the routed arm runs the compiled
    # route, `replyRecvAfterReplyRoute_routedK`).
    "SeLe4n.Kernel.replyRecvRoutedR",
    # And the entry-resolved route's specification, whose refusal takes the
    # answered caller's and the receive leg's edges
    # (`replyRecvEntryRefusalTaint`), with the conjunct that names it.
    "SeLe4n.Kernel.replyRecvOperandReport",
    "SeLe4n.Kernel.ReplyRecvAnsweringReported",
    # WS-ZA ZA5.12: the declassify arms' fused arm-then-apply steps
    # (`dispatchCheckedArmThenTaintFused_eq`).
    "SeLe4n.Kernel.dispatchCheckedArmThenDeclassifyTaint",
    "SeLe4n.Kernel.dispatchCheckedArmThenDeclassifySignalTaint",
    # WS-ZA ZA5.13: the same steps on the register path -- each routed
    # declassification's admitted writes and its general form, each proven the
    # specification's arm and fused step (`declassifyOperandArmR_eq`,
    # `declassifySignalOperandArmR_eq`).
    "SeLe4n.Kernel.declassifyPerform",
    "SeLe4n.Kernel.declassifyGeneralR",
    "SeLe4n.Kernel.declassifySignalStoredPerform",
    # WS-ZA ZA6.35: the woken and the bound signal's admitted writes in place,
    # each proven the specification's arm (`auditedArmSpec_declassifySignal_woken`,
    # `auditedArmSpec_declassifySignal_bound`).
    "SeLe4n.Kernel.declassifySignalWokenPerform",
    "SeLe4n.Kernel.declassifySignalBoundPerform",
    "SeLe4n.Kernel.declassifySignalGeneralR",
    "SeLe4n.Kernel.signalResolvedArmThenTaintR",
    "SeLe4n.Kernel.waitOperandArmThenTaintR",
    # WS-ZA ZA4.7: the IPC arms' arm-then-apply steps on the register path
    # (`sendOperandArmThenTaintR_eq`, `callOperandArmThenTaintR_eq`,
    # `receiveOperandArmThenTaintR_eq`, `replyOperandArmThenTaintR_eq`,
    # `replyRecvOperandArmThenTaintR_eq`).
    "SeLe4n.Kernel.sendOperandArmThenTaintR",
    "SeLe4n.Kernel.callOperandArmThenTaintR",
    "SeLe4n.Kernel.receiveOperandArmThenTaintR",
    "SeLe4n.Kernel.replyOperandArmThenTaintR",
    "SeLe4n.Kernel.replyRecvOperandArmThenTaintR",
    # The long call's, reply's and reply-receive's and the capability-carrying
    # send's and call's arm-then-apply steps (`callLongOperandArmThenTaintR_eq`,
    # `replyLongOperandArmThenTaintR_eq`, `replyRecvLongOperandArmThenTaintR_eq`,
    # `transferringOperandArmThenTaintR_eq`).
    "SeLe4n.Kernel.callLongOperandArmThenTaintR",
    "SeLe4n.Kernel.replyLongOperandArmThenTaintR",
    "SeLe4n.Kernel.replyRecvLongOperandArmThenTaintR",
    # WS-SX SX36: the reply-receive's arm in continuation form and the routed
    # arms' refusal decoder (`replyRecvOperandArmThenTaintKE_eq`,
    # `replyRecvRoutedRefusal_eq`: the arm's result told apart, the refusal
    # step applied as the arm applies it).
    "SeLe4n.Kernel.replyRecvOperandArmThenTaintKE",
    "SeLe4n.Kernel.replyRecvRoutedRefusal",
    "SeLe4n.Kernel.transferringOperandArmThenTaintR",
    # PR #873 round 16: the builder's provenance seed.  The one-writer rule
    # governs the **propagation** surface -- within a running system only
    # `applySyscallTaint` moves provenance -- and a builder-phase constructor is
    # the other side of that boundary, as `Builder.createObject` writes
    # `objects` without being an object-store transition.
    #
    # It is here because provenance has exactly one genesis: origination by a
    # recording syscall.  Propagation moves what already exists, so from a state
    # where every tag is empty no propagation step is observable at all — which
    # is why the frozen/live taint-layer mismatch survived until a differential
    # scenario could start from a tagged state.  Without a seed the propagation
    # surface is untestable, and an untestable surface is how this branch's
    # divergences kept reaching review.
    "SeLe4n.Model.Builder.withTaint",
    # WS-ZA ZA5.12: the two views off taint.  `KernelObject.eraseTaint` is the
    # object with its words carved clean, the term every "agrees off taint"
    # relation compares (`SystemState.objectsAgreeOffTaint`), and the observer
    # projection erases every object's words (`projectKernelObject_eraseTaint`);
    # each builds a value to compare or to observe, and no state stores it.
    "SeLe4n.Model.KernelObject.eraseTaint",
    "SeLe4n.Kernel.projectKernelObject",
    # The causal-witness theorem's thread, built with the taint words it is
    # given (`chainCausal_not_table_derived`): a fixture of a proof, not a step.
    "private@SeLe4n.Kernel.causalWitnessTcb",
}

# WS-SM SM9.D.17 (audit): the definitions allowed to write an object's taint
# words DIRECTLY (a constructor application whose taint-field argument is not
# that field's own projection).  WS-ZA ZA5.12: the provenance is the ten taint
# fields of a `TCB` and of a `Notification`, and exactly two definitions write
# them, one per structure -- everything else must route through these or leave
# the fields alone.
DECLARED_FIELD_WRITERS = {
    "SeLe4n.Model.TCB.withTaintWords",
    "SeLe4n.Model.Notification.withTaintWords",
}

# The watched fields of (C2), per structure.  Read off the structures' own
# source (`taint_word_fields`), so a taint word added to either structure is
# watched with it, and a structure that has lost its words fails closed rather
# than being swept for nothing.
TAINT_WORD_STRUCTURES = ("TCB", "Notification")

# Definitions that BUILD, CLEAR or READ a thread or a notification rather than
# move its words, each with its kind and what it does.  The SET is derived: it is
# exactly what (C2)'s sweep reports beyond `DECLARED_FIELD_WRITERS`, and this map
# only pins it, reconciled in both directions -- an entry the sweep no longer
# reports is stale and fails, a reported writer outside it is a finding.
#
# Why the CLASSIFICATION is named, not derived: a construction, a clearing
# rebuild and a laundering clear are the same elaborated term (`TCB.mk` with
# closed taint arguments), so only the spelling would tell them apart, and
# spelling is the test PR #873 round 12 retired.
#
# What the code does decide is checked against each kind.  A `builds` or
# `clears` entry must write only CLOSED values at the taint words (no provenance
# comes in: `CF_FIELD_WRITER_OPEN` absent); a `reads` entry is a positional
# destructure whose taint words are bound variables, so it must be reported open
# -- an entry whose kind disagrees with its term fails.
TAINT_WORD_CONSTRUCTIONS = {
    "SeLe4n.Kernel.carvedTcb":
        ("builds", "the thread a retype carves, with no provenance"),
    "SeLe4n.Kernel.CarveRequest.object":
        ("builds", "the object a carve request builds, with no provenance"),
    "SeLe4n.Kernel.CarveRequest.objectImpl":
        ("builds", "the compiled form of `CarveRequest.object`"),
    "SeLe4n.Kernel.CarveRequest.objectW":
        ("builds", "`CarveRequest.object` read off the request's words"),
    "SeLe4n.Kernel.createIdleThread": ("builds", "the boot idle thread"),
    "SeLe4n.Platform.RPi5.rpi5InitialThread": ("builds", "the RPi5 boot thread"),
    "private@SeLe4n.Platform.QemuVirt.notificationEntry":
        ("builds", "a QEMU boot notification"),
    "private@SeLe4n.Platform.RPi5.notificationEntry":
        ("builds", "an RPi5 boot notification"),
    "private@SeLe4n.Kernel.causalWitnessTcb":
        ("builds", "the causal-witness theorem's thread, before its words are written"),
    "private@SeLe4n.Kernel.witnessTcbFresh":
        ("builds", "a witness theorem's fresh thread"),
    "SeLe4n.Kernel.projectKernelObject":
        ("clears", "the observer projection, which erases every object's words"),
    "SeLe4n.Model.TCB.ipcReadView":
        ("clears", "a read view of a thread, with its words erased"),
    "SeLe4n.Model.instDecidableEqNotification.decEq":
        ("reads", "the derived equality, which destructures two notifications"),
    "SeLe4n.Platform.Boot.notificationReferencesReservedIdleSlot":
        ("reads", "a boot reader that destructures a notification"),
    "SeLe4n.Platform.Boot.tcbReferencesReservedIdleSlot":
        ("reads", "a boot reader that destructures a thread"),
}
TAINT_WORD_CONSTRUCTION_KINDS = ("builds", "clears", "reads")

CONTENT_CHANNELS = [
    ("SeLe4n.Model.TCB", "pendingMessage"),
    # The badge is two fields: `Notification.pendingBadge` is a derived
    # `Option` view over the presence flag and the word, not a field.  Both
    # are channels: a pending zero badge differs from none only in the flag.
    ("SeLe4n.Model.Notification", "hasPendingBadge"),
    ("SeLe4n.Model.Notification", "pendingWord"),
]

# WS-SM SM9.D.13a (C3): arms that write the audit trail without being able to
# APPEND to it, each with the theorem that says so.
#
# The reach check below asks "does this arm write `declassificationAudit`",
# which is the detectable question; the one that matters for origination is "can
# this arm make `newlyRecordedEvents` non-empty".  `.auditDrain` separates them:
# it rewrites the field on every successful call, and it removes a prefix while
# advancing the epoch by exactly what it removed — a shape that yields `[]` in
# both branches (`newlyRecordedEvents_of_drop` covers the zero-length drain that
# leaves the epoch guard unfired).
#
# An exemption is only as good as its justification, so the probe asserts the
# named theorem is in the elaborated environment.  Delete the theorem and this
# arm goes back to failing the gate rather than quietly keeping a pass it no
# longer earns.
AUDIT_APPEND_EXEMPT = {
    "auditDrain": "SeLe4n.Kernel.newlyRecordedEvents_auditDrain",
}

# Arms that reach a write to a content-tracked FIELD while moving no tracked
# CONTENT, each with the theorem that says so.  Property (A) is field-granular:
# it asks "does this arm reach a constant that writes `TCB.pendingMessage`", and
# it cannot ask what the write leaves behind; an entry here answers that with a
# theorem.  None is needed today (WS-ZA ZA4.7 retired the revocation sweep that
# rewrote parked messages, the one arm that had one).
#
# Same bite as the append exemption above, in both directions: the probe asserts
# the named theorem is in the elaborated environment, and an exempted arm that
# has stopped reaching a content write is a stale entry that fails rather than
# reading as coverage.
CONTENT_WRITE_EXEMPT: dict[str, str] = {}

# The self-test's planted channel: a field every inert scheduling arm writes
# with an open value (`priority := newPrio`).  If the write detector has stopped
# detecting, planting it flags nothing and the self-test fails — which is the
# whole point, since a gate that has lost its reach reports PASS.
SELF_TEST_CHANNEL = ("SeLe4n.Model.TCB", "priority")

# The self-test's planted rogue writer: a **private** definition that rewrites
# a thread's `taintCount` outright and reaches it through the declared API, so it must be reported by BOTH sweeps — the direct-field one (C2) and the
# API-naming one (C).
#
# Private on purpose.  Lean stores `private def foo` as `_private.<Module>.<n>.foo`,
# which answers `isInternal = true`, and both sweeps filtered on exactly that — so
# a private helper reachable from syscall dispatch could clear or replace provenance
# while the gate reported "one writer" over the 3 872 private definitions it never
# opened.  Planting the rogue *private* rather than *public* is what makes this
# case bite: a public plant passes against the old filter too and would have
# reported PASS on the blind gate.
SELF_TEST_ROGUE = "cfPlantedPrivateTaintWriter"

# A second plant, in the shape a matcher could have hidden: the helper
# **pattern-matches the `TCB`** and rebuilds it with a replacement taint
# count.  Lean puts `TCB.mk` in the generated `.match_1` for this shape as
# well as in the user definition, so it is the case where "the sweep skips
# generated auxiliaries" could have meant "the sweep skips the write".  Planted
# so that stays a checked fact rather than a reading of the elaborator.
SELF_TEST_ROGUE_MATCH = "cfPlantedMatchingTaintWriter"

# A third plant, for the *other* half of the private-name defect.  The two above
# pin the **sweeps**; this one pins **root resolution**.  `cfRoots` names an
# arm's helpers by the stem a human wrote, while Lean stores `private def foo` as
# `_private.<Module>.<n>.foo` — so an arm delegating its only payload write to a
# directly-called private helper produced no seed at all, its reach came back
# empty, and an `.inert` classification was accepted for an arm that moves
# content.  The plant is wired into a synthetic arm below, so the witness
# exercises resolution rather than the sweeps a public plant would also satisfy.
SELF_TEST_ROOT_HELPER = "cfPlantedPrivateArmHelper"
SELF_TEST_ROOT_ARM = "cfSelfTestPrivateRootArm"

# A fourth plant, for the spelling the detector stopped depending on (PR #873
# round 12).  The matcher plant above destructures and then rebuilds with
# `{ t with .. }`, so its unchanged fields are still projections; this one
# rebuilds through `Notification.mk` positionally, so they are the *bound
# variables* of the match and no projection appears anywhere in the term.  That
# is the shape the old `isUpdate` test read as a fresh literal, letting a second
# direct writer pass the one-writer gate.  Generated from the structure's own
# field list rather than hand-written (`structure_fields`): a hand-kept list
# drifts from the structure, and a plant that silently stopped elaborating would
# take the witness with it.
SELF_TEST_ROGUE_REBUILD = "cfPlantedRebuildTaintWriter"

# A fifth plant, for the declaration KIND the sweeps stopped depending on
# (PR #897 review, `v0.35.115`).  All four above are `private def`s, so every one
# of them passes a `.defnInfo`-only sweep once the private-name defect is fixed --
# which is exactly why none of them could show that an `opaque` writer was
# invisible.  An `opaque` is executable, its body is reachable through
# `value? (allowOpaque := true)`, and the pre-fix sweeps reported nothing for this
# shape at all: a writer spelled this way passed check (C2)'s "one live writer".
# Same body as the first plant, so the only thing the case varies is the keyword.
SELF_TEST_ROGUE_OPAQUE = "cfPlantedOpaqueTaintWriter"

# A sixth plant, for the FILTER this gate stopped having (PR #897 review,
# `v0.35.148`).  A substring test stood between the sweeps and their verdict --
# `any(seg in name for seg in (".eq_", ".match_", ".congr", ".below", ...))` --
# and every plant above is named `cfPlanted…`, so not one of them could show what
# it discarded.  This one is named the way a contributor might name a real
# definition: the `eq_` stem is a legal identifier a human may choose, and the
# qualified name then CONTAINS `.eq_`.
#
# The spelling is deliberate and load-bearing: it mirrors
# `ReplyStackWriteCensus`'s `eq_censusWitnessUserNamed` and `eq_1`, planted there
# for exactly this reason against the environment's own answer.  Reintroducing
# the substring filter makes this plant vanish from both sweeps while it goes on
# rewriting the field -- a second live writer, silently excused by its name.
SELF_TEST_ROGUE_USER_NAMED = "eq_cfPlantedUserNamedTaintWriter"

# A seventh and eighth plant, pinning the matcher skip (`cfBodilessOwned`) on
# both sides.  Each matches on a subtype whose predicate writes a thread's
# `taintCount`, so the matcher the compiler mints carries that write in its own
# body.  Owned by a THEOREM, the matcher is erased with the proof and must be
# skipped -- and it must still be found writing, or the skip is witnessed on a
# matcher that writes nothing.  Owned by a DEFINITION with a body, the same shape
# must be inspected: a skip widened to every compiler-minted auxiliary would hide
# a definition's matcher.  The two predicates differ (`0`, `1`) so the compiler
# cannot share one matcher between the owners.
SELF_TEST_PROOF_MATCHER = "cfPlantedProofOwnedMatcher"
SELF_TEST_BODY_MATCHER = "cfPlantedBodyOwnedMatcher"

# Definitions that build a `SystemState` from nothing rather than rewrite one.
# See `cfStateConstructors` in the probe for why this is a named list.  (C3)
# sweeps `declassificationAudit` with the same detector, so a construction of the
# state supplies the trail and is named here.  WS-ZA ZA5.12: the builder's
# provenance seed (`Builder.withTaint`) left this list -- it writes words into an
# object at a key (`SystemState.mapObjectAt`) and builds no state.  The staleness
# check below fails if a name here stops matching a real definition, so this
# list cannot rot into a set of excuses for code that no longer exists.
STATE_CONSTRUCTORS = ["SeLe4n.Model.instInhabitedSystemState"]

SELF_TEST_ROGUE_SRC = f"""
private def {SELF_TEST_ROGUE} (t : SeLe4n.Model.TCB) : SeLe4n.Model.TCB :=
  {{ t with taintCount := (SeLe4n.Model.TCB.withTaintWords t {{}}).taintCount + 1 }}

private def {SELF_TEST_ROGUE_MATCH} (t : SeLe4n.Model.TCB) (c : Nat) :
    SeLe4n.Model.TCB :=
  match t with
  | {{ taintCount := _, .. }} => {{ t with taintCount := c }}

private def {SELF_TEST_ROOT_HELPER} (tcb : SeLe4n.Model.TCB)
    (p : SeLe4n.Priority) : SeLe4n.Model.TCB :=
  {{ tcb with priority := p }}

private opaque {SELF_TEST_ROGUE_OPAQUE} (t : SeLe4n.Model.TCB) :
    Option SeLe4n.Model.TCB :=
  some {{ t with taintCount := (SeLe4n.Model.TCB.withTaintWords t {{}}).taintCount + 1 }}

private def {SELF_TEST_ROGUE_USER_NAMED} (t : SeLe4n.Model.TCB) : SeLe4n.Model.TCB :=
  {{ t with taintCount := (SeLe4n.Model.TCB.withTaintWords t {{}}).taintCount + 1 }}

private theorem {SELF_TEST_PROOF_MATCHER} (t : SeLe4n.Model.TCB)
    (o : {{ u : SeLe4n.Model.TCB // u = {{ t with taintCount := 0 }} }}) : True :=
  match o with
  | ⟨_, _⟩ => trivial

private def {SELF_TEST_BODY_MATCHER} (t : SeLe4n.Model.TCB)
    (o : {{ u : SeLe4n.Model.TCB // u = {{ t with taintCount := 1 }} }}) : SeLe4n.Model.TCB :=
  match o with
  | ⟨u, _⟩ => u
"""

SHAPE = os.path.join(REPO, "SeLe4n", "Kernel", "Architecture", "SyscallReturn.lean")
TYPES = os.path.join(REPO, "SeLe4n", "Model", "Object", "Types.lean")


def structure_fields(name: str) -> list[str]:
    """A structure's field names, in declaration order, read off `Types.lean`.

    The rebuild plant needs every field of `Notification` positionally, and (C2)
    watches every taint word of `TCB` and `Notification`.  Reading the lists
    here keeps both in step with the structures: a field added or reordered
    changes them with it, where a hand-written list would quietly stop
    elaborating, or stop watching a word, and take the witness with it.
    """
    src = code_view(TYPES)
    head = src.index(f"structure {name} where")
    fields: list[str] = []
    for line in src[head:].split("\n")[1:]:
        if not line.strip():
            continue
        if not line.startswith("  "):
            break
        m = re.match(r"^  ([A-Za-z][A-Za-z0-9_']*)\s*:", line)
        if m:
            fields.append(m.group(1))
    return fields


def taint_word_fields() -> dict[str, list[str]]:
    """The taint-word fields of each watched structure: `taint`-prefixed.

    Fails closed on a structure with none, or with a set that differs from the
    other's: the words are one representation (`TaintWords`) stored twice, and a
    structure whose words diverged is a shape this gate does not classify.
    """
    out = {s: [f for f in structure_fields(s) if f.startswith("taint")]
           for s in TAINT_WORD_STRUCTURES}
    for s, fs in out.items():
        if not fs or "taintCount" not in fs:
            raise RuntimeError(
                f"parsed no taint words (no `taintCount`) in `structure {s}`; the "
                "provenance moved and (C2) would sweep for nothing")
    if len({tuple(fs) for fs in out.values()}) != 1:
        raise RuntimeError(
            "the watched structures' taint words differ: "
            + "; ".join(f"{s}: {', '.join(fs)}" for s, fs in out.items()))
    return out


def rebuild_plant_src() -> str:
    """The destructured-rebuild plant, positional so no projection appears."""
    fields = structure_fields("Notification")
    if "taintCount" not in fields:
        raise RuntimeError(
            f"parsed {len(fields)} Notification fields with no `taintCount`; the "
            "structure's shape moved and the rebuild plant cannot be generated")
    binders = ", ".join(f"f{i}" for i in range(len(fields)))
    args = " ".join(
        "c" if f == "taintCount" else f"f{i}"
        for i, f in enumerate(fields))
    return f"""
private def {SELF_TEST_ROGUE_REBUILD} (n : SeLe4n.Model.Notification)
    (c : Nat) : SeLe4n.Model.Notification :=
  match n with
  | ⟨{binders}⟩ => SeLe4n.Model.Notification.mk {args}
"""

PROBE = r"""
import SeLe4n
import SeLe4n.Platform.Staged
import SeLe4n.Testing.DeclarationKind
import Lean.Elab.Command

open Lean Elab Command

private def cfChannels : List (Name × Name) :=
  [@CHANNELS@]

private def cfRoots : List (String × String) :=
  [@ROOTS@]

private def cfTaintApi : List Name :=
  [@TAINTAPI@]

/-- The matcher-skip witnesses' owners (empty outside `--self-test`). -/
private def cfPlantedMatcherOwners : List String := [@MATCHEROWNERS@]

/-- (C2)'s watched fields: each structure's taint words. -/
private def cfTaintWordFields : List (Name × List Name) :=
  [@TAINTWORDFIELDS@]

private def cfJustifications : List Name :=
  [@JUSTIFICATIONS@]

private def cfDepth : Nat := @DEPTH@

@PLANTED@

/-- Total: `Name.getString!` panics on a numeric component and this environment
has well over a hundred thousand constants. -/
private def cfLast : Name -> String
  | .str _ s => s
  | _        => ""

/-- Is `e` the projection of `field` out of *some* record?  Both spellings:
the compiler's `Expr.proj` and an application of the generated projection
function.  An unchanged field of a `{ r with .. }` update is one of these, and
must not be read as a write. -/
private def cfIsProjection (structName field : Name) (idx : Nat) (e : Expr) : Bool :=
  match e with
  | .proj s i _ => s == structName && i == idx
  | _ =>
    match e.getAppFn with
    | .const n _ => n == structName ++ field
    | _ => false

/-- **Is `hit` true of any application subterm?**, asking each distinct subterm
once.

An elaborated `Expr` is a DAG with heavy sharing, and the obvious recursive
predicate walks it as a tree: a subterm reached by k paths is re-examined k
times, which on kernel-sized bodies is the difference between milliseconds and
minutes.  The `||` short-circuit hides this on a body that *does* write the
field -- the walk stops at the first hit -- and not at all on one that does not,
which is the answer this gate needs for the inert arms and for every definition
it sweeps.  So the walk carries the set of subterms already examined: reaching
one again means it was examined and did not hit, because a hit returns
immediately.

`hit` is asked only of applications, which is where both callers' shapes live;
asking it of a bare `.const` constructor would be harmless (no argument at the
field index) but would not match what the uncached form did. -/
private partial def cfAnySubterm (hit : Expr -> Bool) (e : Expr)
    (seen : Std.HashSet Expr) : Bool × Std.HashSet Expr := Id.run do
  if seen.contains e then return (false, seen)
  let mut seen := seen.insert e
  match e with
  | .app .. =>
      if hit e then return (true, seen)
      let r := cfAnySubterm hit e.getAppFn seen
      if r.1 then return (true, r.2)
      seen := r.2
      for a in e.getAppArgs do
        let r := cfAnySubterm hit a seen
        if r.1 then return (true, r.2)
        seen := r.2
      return (false, seen)
  | .lam _ t b _ =>
      let r := cfAnySubterm hit t seen
      if r.1 then return (true, r.2)
      return cfAnySubterm hit b r.2
  | .forallE _ t b _ =>
      let r := cfAnySubterm hit t seen
      if r.1 then return (true, r.2)
      return cfAnySubterm hit b r.2
  | .letE _ t v b _ =>
      let r := cfAnySubterm hit t seen
      if r.1 then return (true, r.2)
      let r2 := cfAnySubterm hit v r.2
      if r2.1 then return (true, r2.2)
      return cfAnySubterm hit b r2.2
  | .mdata _ b => return cfAnySubterm hit b seen
  | .proj _ _ b => return cfAnySubterm hit b seen
  | _ => return (false, seen)

/-- A **write** of one content channel: the constructor applied with an argument
at the field's index that is neither a projection (unchanged) nor a closed term
(a clear -- `none`, `.idle`).  An open term is content coming from somewhere
else, which is precisely what taint has to follow. -/
private def cfScanHit (structName field : Name) (idx : Nat) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const n _ =>
      if n == structName ++ `mk then
        match e.getAppArgs[idx]? with
        | none => false
        | some a =>
            !cfIsProjection structName field idx a && (a.hasLooseBVars || a.hasFVar)
      else false
  | _ => false

private def cfScan (structName field : Name) (idx : Nat) (e : Expr) : Bool :=
  (cfAnySubterm (cfScanHit structName field idx) e {}).1

/-- The channel indices, resolved once. -/
private def cfChannelIdx (env : Environment) : List (Name × Name × Nat) :=
  cfChannels.filterMap fun (structName, field) =>
    match (getStructureFields env structName).findIdx? (· == field) with
    | none => none
    | some idx => some (structName, field, idx)

/-- Prefiltered on the constructor's presence, the same way the field-writer
sweep below is: `cfScanHit` fires only where the application head is
`structName ++ `mk`, so a body whose used-constant set does not contain that
name cannot contain such an application, and the structural walk can be skipped
outright.  The used-constant set costs a fraction of a walk, and the filter is
exact rather than heuristic -- it excludes only bodies where `cfScan` is
provably `false`. -/
private def cfWritesChannel (idxs : List (Name × Name × Nat)) (e : Expr) : Bool :=
  let used := e.getUsedConstants
  idxs.any fun (structName, field, idx) =>
    used.contains (structName ++ `mk) && cfScan structName field idx e

/-- The human-written definition a generated auxiliary belongs to.

**The name a human wrote is recovered from the name the elaborator stored.**
`private def foo` is not stored as `foo`: Lean mangles it to
`_private.<Module>.<n>.foo`, which reports `isInternal = true` **and**
`isInternalDetail = true`.  Both sweeps below once filtered on `isInternal`, so
every private definition in the tree — 11 292 of them — was skipped before its
body was ever inspected.  A private helper that rewrote
`SystemState.declassificationTaint` would therefore have passed the "one writer"
checks by being private, which is the opposite of what privacy should buy a
definition in a gate whose subject is "who writes this field".  The un-mangling
lives here rather than in a helper of its own because the range question below
has to be asked of the name the *environment* holds, not of the un-mangled one.

`Ns.helper.match_1`, `Ns.helper.eq_3`, `Ns.helper._proof_1` all strip back to
`Ns.helper`.  A name with no such suffix is its own owner.

Why attribute rather than skip: a helper that pattern-matches a `SystemState`
before rebuilding it puts the `SystemState.mk` application in the generated
matcher **as well as** in its own body (checked — the self-test plants exactly
that shape).  "As well as" is what makes skipping auxiliaries safe today, and it
is not a property this gate should depend on the elaborator continuing to have.
Scanning the auxiliary and reporting it under its owner keeps the coverage
without turning `applySyscallTaint.match_1` into an undeclared writer. -/
private def cfReservedComponent (s : String) : Bool :=
  s.startsWith "match_" || s.startsWith "eq_" || s.startsWith "proof_"
    || s.startsWith "_" || s == "eq_def" || s == "brecOn"
    || s == "below" || s == "induct" || s == "fun_cases"

private partial def cfStripReserved : Name -> Name
  | .str p s => if cfReservedComponent s then cfStripReserved p else .str p s
  | n => n

/-- `orig`'s owner: itself, unless the COMPILER minted it.

`v0.35.148`: the name narrows and the ENVIRONMENT decides.  This stripped any
component with a reserved prefix, which is a spelling a contributor may choose:
`eq_censusWitnessUserNamed` is a real `private def` in this tree -- planted in
`ReplyStackWriteCensus` precisely because `eq_` is a legal stem -- and under the
superseded reading it was attributed to its PARENT namespace, so a writer named
that way would have been reported under a name it does not have, or filtered as
an internal detail of one.

A declaration the compiler minted carries no source range, which is what
`Lean.declRangeExt` answers and what `KernelTransitionReachabilityCensus.isCompilerGenerated`
already asks one census over.  The prefix test stays as the cheap narrowing --
it runs first, so the extension lookup is reached only for the handful of names
that could be auxiliaries at all -- and the range decides.

The range is asked of `orig`, the constant as the environment holds it, NOT of
its un-mangled user name: `privateToUserName?` maps `_private.M.0.foo` to `M.foo`,
which is not a registered constant, so asking there would answer "no range" for
every private declaration and strip them all. -/
private def cfOwnerName (env : Environment) (orig : Name) : Name :=
  let user := (privateToUserName? orig).getD orig
  if (Lean.declRangeExt.find? env orig).isNone then cfStripReserved user else user

/-- Resolve short names to every non-internal constant whose last component
matches, for **every** stem in one pass.  Ambiguity is harmless here: the walk
is a union, so over-resolving can only widen the reach, never hide a write.

Built as an index rather than a per-stem search.  Resolving one stem means
scanning all 126 700 constants, the 34 arms name some 680 stems between them,
and `run_cmd` bodies run in Lean's *interpreter* -- so the per-stem form was
~86 million interpreted iterations and essentially this gate's whole runtime
(`interpretation took 79.9s` against 3 s of everything else).  One pass fills
the index; a stem is then a hash lookup. -/
private def cfStemIndex (env : Environment) (wanted : Std.HashSet String) :
    Std.HashMap String (Array Name) := Id.run do
  let mut idx : Std.HashMap String (Array Name) := {}
  for (n, _) in env.constants.toList do
    -- PR #873 round 8: keyed on the name a **human wrote**, not on the name the
    -- elaborator stored.  `private def foo` is stored as
    -- `_private.<Module>.<n>.foo` and reports `isInternal`, so filtering on that
    -- dropped every private definition from this index — and `cfRoots` names
    -- arm helpers by their user-facing stem.  An arm whose only payload write
    -- lives in a directly-called private helper therefore produced **no seed**,
    -- its reach was empty, and an `.inert` classification could be accepted for
    -- an arm that moves content.  The round-6 fix taught the *sweeps* to see
    -- private writers; this teaches the *roots* to resolve them, which is the
    -- other half of the same defect.
    --
    -- Generated auxiliaries are attributed to their owner (`cfOwnerName`), so a
    -- helper whose body Lean split into `foo.match_1` is still reachable under
    -- the stem `foo`.  Over-resolving is harmless by the same argument as
    -- ambiguity above: the walk is a union, so a wider seed set can only widen
    -- the reach, never hide a write.
    let owner := cfOwnerName env n
    if !owner.isInternalDetail then
      let c := cfLast owner
      if wanted.contains c then
        idx := idx.insert c ((idx.getD c #[]).push n)
  return idx

/-- The body of a constant that **carries one and is not a proof** -- the one
answer every sweep below reads, rather than each deciding it again.

A proof term is `Prop`-valued and erased, so it executes nothing and cannot be
the step by which an arm reaches a write, nor can it move a field: a theorem
naming the taint API states a property *of* it.  Including proofs could only
widen the reach with constants no arm runs, and they are the majority of the
environment.

**Two things were wrong here until `v0.35.115`, and they are one defect.**  This
function called `value?` **without** `allowOpaque := true`, which hides an
`opaque` body by default -- the hazard `CLAUDE.md` records in as many words, and
which `liveClosure` and `usesDirectly` were both fixed for -- so the reach read
an `opaque` step as a harmless leaf.  And the four sweeps below did not read this
function at all: each matched `.defnInfo` directly, so an `opaque` writer of
`declassificationTaint`, an `opaque` caller of the taint API and an `opaque`
appender to the audit trail were **invisible** to gates whose claims are "one live
writer" and "those arms really cannot append".  The exclusion of a proof and the
exclusion of an `opaque` are two claims and only the first has a reason; the
docstring that stood here conflated them.  `DeclarationKind.bodyBearing` is the
owner of the second, shared with the four Tier 1 censuses that had the same
wildcard (`v0.35.114`). -/
private def cfExecutableValue (ci : ConstantInfo) : Option Expr :=
  if SeLe4n.Testing.DeclarationKind.bodyBearing ci then
    ci.value? (allowOpaque := true)
  else
    none

/-- Is `n` an auxiliary the compiler minted for an owner that carries **no
body** -- a theorem, or a type's own constructor or inductive?

A proof that destructures an existential or a disjunction gets a generated
matcher (`tcb_fwd.match_1`), which is a `defn` and so passes the body-bearing
filter, and whose motive restates the theorem's own hypotheses -- so a theorem
*about* the taint words (`objectsAgreeOffTaint.tcb_fwd`, comparing two threads
off their words) would be reported as a caller of the word API.  The matcher is
used only by its owner's term, and an owner that carries no body executes
nothing of its own: a proof is erased, for the reason `cfExecutableValue` drops
the theorem itself, and a type's minted helpers are its machinery
(`cfStructureMachinery`).  Decided by the environment -- the auxiliary carries
no source range (`cfOwnerName`'s test), and the constant it strips back to,
looked up under the name the environment stores, is present and answers
`bodyBearing` false -- never by the spelling of the name; an owner the lookup
cannot find is not skipped. -/
private def cfBodilessOwned (env : Environment) (n : Name) : Bool :=
  if (Lean.declRangeExt.find? env n).isSome then false
  else
    let owner := cfStripReserved n
    owner != n && (env.find? owner).isSome
      && !SeLe4n.Testing.DeclarationKind.bodyBearingName env owner

/-- Is this a constant whose body belongs to something a human wrote?

Decided on the **owner**, so a generated auxiliary is inspected on behalf of its
definition instead of being dropped, and a constant with no human-written owner
(the matcher of a matcher, a purely internal detail) is still skipped. -/
private def cfInspectable (env : Environment) (n : Name) : Bool :=
  !(cfOwnerName env n).isInternalDetail && !cfBodilessOwned env n

/-- How a writer is reported: the readable name, with private ones marked.

The mark is not cosmetic.  Reporting a private constant under its bare user name
would let `_private.Rogue.0.SeLe4n.Kernel.applySyscallTaint` match the declared
writer list and pass — a private definition impersonating the one writer is
precisely the finding this sweep must not miss. -/
private def cfReportName (env : Environment) (n : Name) : String :=
  let owner := cfOwnerName env n
  if isPrivateName n then s!"private@{owner}" else toString owner

private def cfUsed (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | none => #[]
  | some ci =>
    match cfExecutableValue ci with
    | some v => v.getUsedConstants
    | none => #[]

/-- Bounded transitive closure over the elaborated call graph.

**The frontier is deduplicated as it is built.**  It was not: the membership
test ran against the level's *starting* `seen`, so a constant used by fifty
members of one level passed the filter fifty times, entered the next frontier
fifty times, and was re-expanded fifty times -- and that multiplies again at
every level.  At depth 6 over a kernel-sized graph it was this gate's entire
runtime: 1.1-4.1 s per arm across 34 arms, for reaches of only 1 200-2 500
constants.

The resulting set is unchanged.  A name enters `seen` at the first level that
reaches it either way, so both forms compute "reachable within `depth` hops";
only the number of times each name is expanded differs. -/
private partial def cfClosureGo (env : Environment) (frontier : Array Name) (d : Nat)
    (seen : NameSet) : NameSet × Bool := Id.run do
  match d with
  | 0 => return (seen, !frontier.isEmpty)
  | d + 1 =>
    let mut seen := seen
    let mut fresh : Array Name := #[]
    for m in frontier do
      for u in cfUsed env m do
        if !seen.contains u then
          seen := seen.insert u
          fresh := fresh.push u
    if fresh.isEmpty then return (seen, false)
    return cfClosureGo env fresh d seen

private def cfClosure (env : Environment) (seeds : List Name) (depth : Nat) :
    NameSet × Bool :=
  cfClosureGo env seeds.toArray depth (seeds.foldl (fun s n => s.insert n) ({} : NameSet))

/-- **A direct write of one structure field**: the constructor applied with the
watched field's argument not being that field of an incoming value.

PR #873 round 12: this used to require, additionally, that some *other* argument
be a projection of the same structure -- the thing that distinguishes
`{ st with .. }` from a fresh literal.  That is a test on the **spelling**, and a
helper that pattern-matches the structure into its fields and rebuilds it with
`mk` passes bound variables for the unchanged fields, not projections.  Its
rewrite of the watched field was therefore read as a fresh literal and the
one-writer gate saw nothing.  A detector for a laundering channel cannot be
satisfied by choosing a different way to write the same term, so the spelling test
is gone: every `mk` whose watched argument is not the corresponding projection is
a write, whatever the rest of the application looks like.

What that would otherwise sweep in -- genuine constructions, which write the field
because they write *every* field -- is excluded before the walk by
`cfRewritesState`, from a named list rather than from another reading of the body.

Open or closed: a closed non-projection argument is a silent *clear*, which for a
provenance table is a laundering enabler and must be as visible as a rewrite. -/
private def cfWritesFieldHit (structName field : Name) (idx : Nat) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const n _ =>
      if n == structName ++ `mk then
        match e.getAppArgs[idx]? with
        | none => false
        | some a => !cfIsProjection structName field idx a
      else false
  | _ => false

private def cfWritesField (structName field : Name) (idx : Nat) (e : Expr) : Bool :=
  (cfAnySubterm (cfWritesFieldHit structName field idx) e {}).1

/-- Is `n` the structure's own generated machinery rather than something a human
wrote?  `casesOn`/`recOn`/`brecOn` (`isAuxRecursor`), `noConfusion`
(`isNoConfusion`) and the constructor itself all name `mk` by construction and
write nothing.

Decided on the **owner**, like `cfInspectable`: the constructor carries generated
auxiliaries of its own (`SystemState.mk._flat_ctor` is a `defn`, not a `ctor`, so
the sweeps' body-bearing filter does not skip it), and each is machinery for the
same reason its owner is. -/
private def cfStructureMachinery (env : Environment) (structName n : Name) : Bool :=
  let owner := cfOwnerName env n
  isAuxRecursor env owner || isNoConfusion env owner || owner == structName ++ `mk

/-- Definitions that **construct** a `SystemState` rather than rewrite one.

Dropping the spelling test means a constructor application counts as a write of
every field, which is right for a rewrite and wrong for a construction: something
has to build the first state, and it necessarily supplies the watched field.  The
tree has exactly one such definition, so it is named rather than inferred — the
`RETURN_FRAME_DELIVERY` shape, and for the same reason.  A structural test was tried
first and is the wrong tool: "takes a `SystemState` argument" reads false for
every monadic definition, whose state argument lives inside `Kernel α`.

The list carries bite in `--self-test`: an entry that stops being reported is a
construction that became something else, or a name that no longer exists, and
either way the exemption must not stay. -/
private def cfStateConstructors : List Name := [@STATECTORS@]

/-- **Can this constant rewrite an existing `structName`'s field?** -/
private def cfRewritesState (env : Environment) (structName n : Name) : Bool :=
  !cfStructureMachinery env structName n && !cfStateConstructors.contains n

run_cmd do
  let env <- getEnv

  let idxs := cfChannelIdx env
  for (structName, field) in cfChannels do
    unless idxs.any (fun (s, f, _) => s == structName && f == field) do
      logInfo m!"CF_CHANNEL_UNRESOLVED {structName}.{field}"
  -- (C2) every definition that writes an object's taint words DIRECTLY -- a
  -- constructor application of `TCB` or `Notification` whose argument at a taint
  -- field is not that field's projection -- the write no API-naming check can
  -- see.  One walk per structure, asking every watched index at once.
  let stateName := `SeLe4n.Model.SystemState
  let stateFields := (getStructureFields env stateName).toList
  for (sName, watched) in cfTaintWordFields do
    let all := (getStructureFields env sName).toList
    let idxs : List Nat := watched.filterMap fun f => all.findIdx? (· == f)
    for f in watched do
      if (all.findIdx? (· == f)).isNone then
        logInfo m!"CF_FIELD_UNRESOLVED {sName}.{f}"
    let hit : Expr -> Bool := fun e =>
      idxs.any fun idx =>
        match all[idx]? with
        | some f => cfWritesFieldHit sName f idx e
        | none => false
    let fieldWriters : List Name :=
      env.constants.fold (init := []) fun acc n ci =>
        if !cfInspectable env n || cfStructureMachinery env sName n then acc
        else match cfExecutableValue ci with
          | some value =>
              -- Prefilter on the constructor's presence: an Expr that never
              -- names `S.mk` cannot apply it, and the used-constant set is
              -- cached where a structural walk is not.
              if value.getUsedConstants.contains (sName ++ `mk)
                  && (cfAnySubterm hit value {}).1
              then n :: acc
              else acc
          | none => acc
    -- Which of them write an OPEN value at a taint word -- words that come
    -- from somewhere (`cfScanHit`'s test) rather than a closed constant.  A
    -- construction supplies the defaults, no provenance; a write of open words
    -- is provenance moving, which only the two declared writers may do.
    let openHit : Expr -> Bool := fun e =>
      idxs.any fun idx =>
        match all[idx]? with
        | some f => cfScanHit sName f idx e
        | none => false
    for w in fieldWriters do
      logInfo m!"CF_FIELD_WRITER {cfReportName env w}"
      match (env.find? w).bind cfExecutableValue with
      | some value =>
          if (cfAnySubterm openHit value {}).1 then
            logInfo m!"CF_FIELD_WRITER_OPEN {cfReportName env w}"
      | none => pure ()
    -- The matcher-skip witnesses (`--self-test` only): every compiler-minted
    -- auxiliary of the two planted owners, with whether the sweep inspects it
    -- and whether its body writes a taint word.
    for (n, ci) in env.constants.toList do
      if (Lean.declRangeExt.find? env n).isNone then
        let owner := cfStripReserved n
        if owner != n && cfPlantedMatcherOwners.contains (cfLast owner) then
          let writes :=
            match cfExecutableValue ci with
            | some v => (cfAnySubterm hit v {}).1
            | none => false
          logInfo s!"CF_PLANT_AUX {sName} {cfLast owner} {cfInspectable env n} {writes}"
  -- Every API member must be a constant: a name that resolves to nothing is
  -- swept for nothing, so it is reported rather than read as "no caller".
  for a in cfTaintApi do
    if (env.find? a).isNone then
      logInfo m!"CF_API_UNRESOLVED {a}"
  -- (C) every constant whose value names the taint-writing API.
  -- Only constants with a **body** are reported, and not proofs: a theorem
  -- naming the API states a property of it, and a property cannot move a field.
  -- `cfExecutableValue` is that distinction, decided by the elaborator rather
  -- than by a name pattern -- and it is read here rather than re-decided, which
  -- is what `v0.35.115` fixed: this sweep matched `.defnInfo` directly, so an
  -- `opaque` caller of the API was invisible to a check whose claim is "one live
  -- writer".
  --
  -- **PR #897 review**: and *which* member of the API each one names.  The frozen
  -- mirror map declares one live counterpart per mirror, and reconciling its keys
  -- against this set and its values against the live surface is a presence check
  -- on both sides -- swapping two mirrors' bodies keeps every key reported and
  -- every value declared.  The caller-to-API edge is the relation, so the map is
  -- checked against it rather than against two memberships.
  let writers : List (Name × List Name) :=
    env.constants.fold (init := []) fun acc n ci =>
      if !cfInspectable env n then acc
      else match cfExecutableValue ci with
        | some value =>
            let used := value.getUsedConstants
            let apis := cfTaintApi.filter (fun a => used.contains a)
            if apis.isEmpty then acc else (n, apis) :: acc
        | none => acc
  for (w, apis) in writers do
    logInfo m!"CF_TAINT_WRITER {cfReportName env w}"
    for a in apis do
      logInfo m!"CF_TAINT_EDGE {cfReportName env w} {a}"
  -- (C3) WS-SM SM9.D.13a: **who can append to the audit trail.**
  --
  -- `applySyscallTaint` skips the origination diff for every arm
  -- `syscallRecordsDeclassification` calls non-recording, which is what keeps two
  -- O(n) trail walks off the IPC path.  That skip is only sound if those arms
  -- really cannot append -- and "really cannot" is a reachability fact about the
  -- elaborated call graph, not something a hand-written `match` can be trusted to
  -- remember.  So the same field-write detector runs against
  -- `declassificationAudit` (the ring), and the reach below reports which arms hit one.
  let auditIdx? := stateFields.findIdx? (· == `declassificationAudit)
  if auditIdx?.isNone then
    logInfo m!"CF_FIELD_UNRESOLVED declassificationAudit"
  let auditWriters : NameSet :=
    match auditIdx? with
    | none => {}
    | some auditIdx =>
      env.constants.fold (init := ({} : NameSet)) fun acc n ci =>
        if !cfInspectable env n || !cfRewritesState env stateName n then acc
        else match cfExecutableValue ci with
          | some value =>
              if value.getUsedConstants.contains (stateName ++ `mk)
                  && cfWritesField stateName `declassificationAudit auditIdx value
              then acc.insert n
              else acc
          | none => acc
  for w in auditWriters.toList do
    logInfo m!"CF_AUDIT_WRITER {cfReportName env w}"
  -- The exempted constructions, reported so a stale entry is visible: a name
  -- that no longer writes the trail (or no longer exists) must leave the list.
  match auditIdx? with
  | none => pure ()
  | some auditIdx =>
    for c in cfStateConstructors do
      match (env.find? c).bind cfExecutableValue with
      | some value =>
          if cfWritesField stateName `declassificationAudit auditIdx value then
            logInfo m!"CF_STATE_CTOR {c}"
      | none => pure ()
  -- The theorems the append exemptions below rest on.  An exemption whose
  -- justification has been deleted must stop being an exemption.
  for j in cfJustifications do
    if (env.find? j).isSome then
      logInfo m!"CF_JUSTIFIED {j}"
  -- Shared across arms.  "Does this constant write a content channel?" depends
  -- on the constant and the channel set, neither of which varies per arm, and
  -- the 34 arms' reaches overlap almost entirely -- they are all rooted in the
  -- same kernel core.  Asking it per arm re-walked the same ~2 000 bodies up to
  -- 34 times, which was this gate's runtime.
  let mut writesMemo : Std.HashMap Name Bool := {}
  -- Every stem every arm names, resolved in one pass over the environment.
  let wantedStems : Std.HashSet String :=
    Std.HashSet.emptyWithCapacity.insertMany
      (cfRoots.flatMap fun (_, stems) => (stems.splitOn " ").filter (fun s => s != ""))
  let stemIdx := cfStemIndex env wantedStems
  -- roots: resolve each arm's named callees, then walk.
  for (arm, stems) in cfRoots do
    let stemList := (stems.splitOn " ").filter (fun s => s != "")
    let seeds : List Name := stemList.flatMap fun s => (stemIdx.getD s #[]).toList
    if seeds.isEmpty then
      logInfo m!"CF_NO_ROOT {arm}"
    else
      let (reach, truncated) := cfClosure env seeds cfDepth
      if truncated then
        logInfo m!"CF_TRUNCATED {arm}"
      let mut hits : List Name := []
      for n in reach.toList do
        let w ←
          match writesMemo.get? n with
          | some b => pure b
          | none =>
            let b :=
              match env.find? n with
              | none => false
              | some ci =>
                match cfExecutableValue ci with
                | none => false
                | some v => cfWritesChannel idxs v
            writesMemo := writesMemo.insert n b
            pure b
        if w then hits := n :: hits
      logInfo m!"CF_ARM {arm} {hits.length}"
      for h in hits.take 6 do
        logInfo m!"CF_HIT {arm} {h}"
      -- (C3) the same reach, asked about the trail instead of the channels.
      let auditHits := reach.toList.filter (fun n => auditWriters.contains n)
      logInfo m!"CF_AUDIT_ARM {arm} {auditHits.length}"
      for h in auditHits.take 4 do
        logInfo m!"CF_AUDIT_HIT {arm} {cfReportName env h}"
"""


def return_shapes() -> dict[str, str]:
    """`syscallReturnShape`'s own arms — the WS-RA total map from syscall to
    the shape of the value it hands back."""
    src = code_view(SHAPE)
    m = re.search(r"^def syscallReturnShape", src, re.M)
    if m is None:
        raise RuntimeError("`syscallReturnShape` not found in SyscallReturn.lean")
    body = src[m.end():]
    nxt = re.search(r"\n(?:private )?(?:def|theorem|abbrev|instance)\s", body)
    if nxt is not None:
        body = body[: nxt.start()]
    out = {}
    for arm, shape in re.findall(r"\|\s*\.([A-Za-z][A-Za-z0-9']*)\s*=>\s*\.([A-Za-z]+)", body):
        out[arm] = shape
    if not out:
        raise RuntimeError("`syscallReturnShape` parsed to no arms")
    return out


def code_view(path: str) -> str:
    return lean_code_view.strip(open(path, encoding="utf-8").read())


def arm_key(dispatcher: str, arm: str) -> str:
    """The reachability key: one syscall arm **in one dispatcher**."""
    return f"{dispatcher}::{arm}"


def arm_of(key: str) -> str:
    """The syscall name inside a reachability key."""
    return key.split("::", 1)[1] if "::" in key else key


def dispatcher_of(key: str) -> str:
    """The dispatcher inside a reachability key."""
    return key.split("::", 1)[0] if "::" in key else ""


def split_dispatch_arms(body: str) -> list[tuple[str, str]]:
    """Every `| .<name> =>` arm of a dispatcher body, one entry per constructor.

    A single arm may name several: `| .auditRead | .auditDrain => …`.  Both run
    the same body, so both get an entry over that body.

    PR #873 round 17: the splitter recognised only a constructor *immediately*
    followed by `=>`, so a grouped arm produced no entry for either constructor
    — and its text stayed inside the preceding arm, attributing code to an arm
    that does not run it.  The unchecked dispatcher groups its two audit arms, so
    neither `dispatchWithCap::auditRead` nor `::auditDrain` existed; the
    missing-arm check was satisfied by the *checked* dispatcher's separate
    implementations, and the gate never verified that the unchecked pair stays
    fail-closed.

    `recording_classification` already expanded groups.  Two parsers over the
    same syntax, one of them right, is how this survived — so the splitting is a
    named function with its own witness (`--self-test`) rather than a regex
    inlined at one of its two call sites.
    """
    parts = re.split(
        r"\n\s*\|\s*((?:\.[A-Za-z][A-Za-z0-9']*\s*\|\s*)*"
        r"\.[A-Za-z][A-Za-z0-9']*)\s*=>",
        body)
    out: list[tuple[str, str]] = []
    for i in range(1, len(parts) - 1, 2):
        arms, text = parts[i], parts[i + 1]
        for arm in re.findall(r"\.([A-Za-z][A-Za-z0-9']*)", arms):
            out.append((arm, text))
    return out


def arm_roots() -> dict[str, set[str]]:
    """Root stems per `(dispatcher, arm)`, read off the dispatch arms' own text.

    PR #873 round 10: keyed on the **pair**, not on the syscall alone.  Merging
    `dispatchCapabilityOnly` and `dispatchWithCapChecked`
    under one name let a healthy implementation mask a broken sibling: if the
    checked `.receive` arm stopped reaching its `pendingMessage` write while the
    unchecked one still did, the union kept a content hit and check (B) reported
    success — for the route production actually takes.  Every live
    implementation of a content-moving syscall must satisfy the classification on
    its own.
    """
    src = code_view(API)
    roots: dict[str, set[str]] = {}
    for dispatcher in DISPATCHERS:
        m = re.search(rf"^(?:private )?def {dispatcher}\b", src, re.M)
        if m is None:
            raise RuntimeError(f"dispatcher `{dispatcher}` not found in API.lean")
        body = src[m.start():]
        nxt = re.search(r"\n(?:private )?(?:def|theorem|abbrev|instance)\s", body[1:])
        if nxt is not None:
            body = body[: nxt.start() + 1]
        for arm, text in split_dispatch_arms(body):
            ids = set(re.findall(r"\b([a-z][A-Za-z0-9_']{3,})\b", text))
            roots.setdefault(arm_key(dispatcher, arm), set()).update(ids)
    if not roots:
        raise RuntimeError("no dispatch arms parsed from API.lean")
    return roots


def recording_classification() -> dict[str, bool]:
    """`syscallRecordsDeclassification`'s own arms, read off its source.

    Multi-constructor arms (`| .a | .b => false`) are expanded, since that is how
    the 31 non-recording syscalls are actually written.
    """
    src = code_view(TAINT)
    m = re.search(r"^def syscallRecordsDeclassification : SyscallId → Bool$", src, re.M)
    if m is None:
        raise RuntimeError(
            "`syscallRecordsDeclassification` not found in TaintPropagation.lean")
    body = src[m.end():]
    nxt = re.search(r"\n(?:private )?(?:def|theorem|abbrev|instance)\s", body)
    if nxt is not None:
        body = body[: nxt.start()]
    out: dict[str, bool] = {}
    for arms, verdict in re.findall(
            r"\|\s*((?:\.[A-Za-z][A-Za-z0-9']*\s*\|?\s*)+)=>\s*(true|false)", body):
        for arm in re.findall(r"\.([A-Za-z][A-Za-z0-9']*)", arms):
            out[arm] = (verdict == "true")
    if not out:
        raise RuntimeError("`syscallRecordsDeclassification` parsed to no arms")
    return out


def classification() -> dict[str, str]:
    """`contentFlowClass`'s own arms, read off its source."""
    src = code_view(TAINT)
    m = re.search(r"^def contentFlowClass : SyscallId → ContentFlowClass$", src, re.M)
    if m is None:
        raise RuntimeError("`contentFlowClass` not found in TaintPropagation.lean")
    body = src[m.end():]
    nxt = re.search(r"\n(?:private )?(?:def|theorem|abbrev|instance)\s", body)
    if nxt is not None:
        body = body[: nxt.start()]
    out = {}
    for arm, cls in re.findall(r"\|\s*\.([A-Za-z][A-Za-z0-9']*)\s*=>\s*\.([A-Za-z]+)", body):
        # A class this gate does not know is refused rather than given a
        # default reading: (A) and (B) each decide one class.
        if cls not in ("inert", "movesContent"):
            raise RuntimeError(f"`contentFlowClass` arm `.{arm}` has class `.{cls}`, "
                               f"which this gate does not classify")
        out[arm] = cls
    if not out:
        raise RuntimeError("`contentFlowClass` parsed to no arms")
    return out


def tracked_fields() -> list[tuple[str, str]]:
    """`contentTrackedFields`'s own entries, read off its source.

    The declared threat-model boundary on the Lean side.  `CONTENT_CHANNELS`
    below must name the same fields: the scope is a decision, and a decision
    stated in two places is a decision that drifts unless something compares
    them.  Excluding a channel here while the Lean side still claims it is
    tracked (or the reverse) is exactly the silent widening this gate exists to
    prevent, so a mismatch is a hard failure rather than a warning.
    """
    src = code_view(TAINT)
    m = re.search(r"^def contentTrackedFields : List \(String × String\) :=$", src, re.M)
    if m is None:
        raise RuntimeError("`contentTrackedFields` not found in TaintPropagation.lean")
    body = src[m.end():]
    nxt = re.search(r"\n(?:private )?(?:def|theorem|abbrev|instance)\s", body)
    if nxt is not None:
        body = body[: nxt.start()]
    return re.findall(r'\("([A-Za-z0-9_]+)",\s*"([A-Za-z0-9_]+)"\)', body)


def check_scope_matches_lean() -> list[str]:
    """Compare the probe's channels with the Lean-side declared scope."""
    lean = {(s, f) for s, f in tracked_fields()}
    # `CONTENT_CHANNELS` carries fully-qualified structure names; the Lean list
    # names the structure only, since it is the boundary statement rather than
    # the probe's lookup key.
    probe = {(s.rsplit(".", 1)[-1], f) for s, f in CONTENT_CHANNELS}
    problems = []
    for miss in sorted(lean - probe):
        problems.append(
            f"`contentTrackedFields` declares {miss[0]}.{miss[1]} tracked, but "
            f"CONTENT_CHANNELS does not scan it")
    for extra in sorted(probe - lean):
        problems.append(
            f"CONTENT_CHANNELS scans {extra[0]}.{extra[1]}, but "
            f"`contentTrackedFields` does not declare it tracked")
    return problems


def run_probe(roots: dict[str, set[str]], depth: int, channels,
              plant_rogue: bool = False) -> str:
    quoted_channels = ", ".join(f"(`{s}, `{f})" for s, f in channels)
    quoted_roots = ", ".join(
        '("{}", "{}")'.format(arm, " ".join(sorted(stems)))
        for arm, stems in sorted(roots.items()))
    quoted_api = ", ".join(f"`{n}" for n in sorted(DECLARED_TAINT_WRITERS))
    quoted_just = ", ".join(
        f"`{n}" for n in sorted(set(AUDIT_APPEND_EXEMPT.values())
                                | set(CONTENT_WRITE_EXEMPT.values())))
    quoted_ctors = ", ".join(f"`{n}" for n in sorted(STATE_CONSTRUCTORS))
    quoted_words = ", ".join(
        "(`SeLe4n.Model.{}, [{}])".format(st, ", ".join(f"`{f}" for f in fs))
        for st, fs in sorted(taint_word_fields().items()))
    src = (PROBE
           .replace("@CHANNELS@", quoted_channels)
           .replace("@ROOTS@", quoted_roots)
           .replace("@TAINTAPI@", quoted_api)
           .replace("@JUSTIFICATIONS@", quoted_just)
           .replace("@STATECTORS@", quoted_ctors)
           .replace("@TAINTWORDFIELDS@", quoted_words)
           .replace("@MATCHEROWNERS@",
                    f'"{SELF_TEST_PROOF_MATCHER}", "{SELF_TEST_BODY_MATCHER}"'
                    if plant_rogue else "")
           .replace("@PLANTED@",
                    SELF_TEST_ROGUE_SRC + rebuild_plant_src() if plant_rogue else "")
           .replace("@DEPTH@", str(depth)))
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as fh:
        fh.write(src)
        path = fh.name
    try:
        proc = subprocess.run(["lake", "env", "lean", path],
                              cwd=REPO, capture_output=True, text=True)
    except FileNotFoundError:
        raise RuntimeError(
            "`lake` is not on PATH, so the content-flow probe cannot elaborate.\n"
            "      This gate detects against Lean's elaborated environment and must run\n"
            "      in a tier that has a built toolchain — it is wired into\n"
            "      test_tier1_build.sh, after the builds.  Tier 0 is deliberately\n"
            "      build-free and cannot host it.") from None
    finally:
        os.unlink(path)
    out = proc.stdout + proc.stderr
    if proc.returncode != 0:
        raise RuntimeError(f"the content-flow probe exited {proc.returncode}\n{out[-4000:]}")
    if re.search(r"^.*\.lean:\d+:\d+: error", out, re.M):
        raise RuntimeError(f"the content-flow probe did not elaborate\n{out[-4000:]}")
    return out


def parse(out: str):
    hits = {}
    for arm, n in re.findall(r"CF_ARM (\S+) (\d+)", out):
        hits[arm] = int(n)
    detail = {}
    for arm, name in re.findall(r"CF_HIT (\S+) (\S+)", out):
        detail.setdefault(arm, []).append(name)
    writers = set(re.findall(r"CF_TAINT_WRITER (\S+)", out))
    # PR #897 review: caller -> API edges, so a declared mirror's counterpart can be
    # checked as a RELATION rather than as two independent memberships.
    taint_edges: dict[str, set[str]] = {}
    for caller, api in re.findall(r"CF_TAINT_EDGE (\S+) (\S+)", out):
        taint_edges.setdefault(caller, set()).add(api)
    field_writers = set(re.findall(r"CF_FIELD_WRITER (\S+)", out))
    open_writers = set(re.findall(r"CF_FIELD_WRITER_OPEN (\S+)", out))
    # (structure, owner) -> [(inspected, writes)] per minted auxiliary.
    plant_aux: dict[tuple[str, str], list[tuple[bool, bool]]] = {}
    for st, owner, insp, wr in re.findall(
            r"CF_PLANT_AUX (\S+) (\S+) (true|false) (true|false)", out):
        plant_aux.setdefault((st, owner), []).append((insp == "true", wr == "true"))
    field_unresolved = sorted(set(re.findall(r"CF_FIELD_UNRESOLVED (\S+)", out)))
    api_unresolved = sorted(set(re.findall(r"CF_API_UNRESOLVED (\S+)", out)))
    noroot = set(re.findall(r"CF_NO_ROOT (\S+)", out))
    state_ctors = set(re.findall(r"CF_STATE_CTOR (\S+)", out))
    truncated = set(re.findall(r"CF_TRUNCATED (\S+)", out))
    justified = set(re.findall(r"CF_JUSTIFIED (\S+)", out))
    audit_hits = {arm: int(n) for arm, n in re.findall(r"CF_AUDIT_ARM (\S+) (\d+)", out)}
    audit_detail: dict[str, list[str]] = {}
    for arm, name in re.findall(r"CF_AUDIT_HIT (\S+) (\S+)", out):
        audit_detail.setdefault(arm, []).append(name)
    return (hits, detail, writers, taint_edges, field_writers, field_unresolved,
            api_unresolved, noroot, truncated, audit_hits, audit_detail, justified,
            state_ctors, open_writers, plant_aux)


def main() -> int:
    ap = argparse.ArgumentParser()
    # PR #873 round 10: the default is **fixed-point fuel**, not a horizon.  At
    # 6 hops every arm's walk stopped with an unexpanded frontier and the gate
    # said nothing about it, so an inert arm whose payload write sat behind a
    # seventh helper passed both coverage checks silently.  The reach converges
    # at ~25 hops (2 046..3 358 constants) in about 13 s and the classification
    # is unchanged there, so the walk now runs to a fixed point; this bound only
    # exists so a pathological graph fails loudly instead of hanging.
    ap.add_argument("--depth", type=int, default=200)
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()

    cls = classification()
    roots = arm_roots()
    # Only arms the classification knows about are in scope: an arm name parsed
    # out of the dispatch source that is not a `SyscallId` is a parse artefact,
    # not a syscall.
    roots = {k: v for k, v in roots.items() if arm_of(k) in cls}

    missing = sorted(set(cls) - {arm_of(k) for k in roots})

    # The declared scope must agree with what the probe scans, BEFORE any
    # finding is computed: a scope that has silently narrowed makes every
    # "no unclassified content movement" result below vacuous for the channel
    # it dropped.
    scope_problems = check_scope_matches_lean()
    if scope_problems:
        print("FAIL: the declared content scope and the probe's channels disagree.")
        for p in scope_problems:
            print(f"  {p}")
        print("      The scope is a threat-model boundary stated in two places")
        print("      (`contentTrackedFields` and CONTENT_CHANNELS); they must match.")
        return 1

    channels = list(CONTENT_CHANNELS)
    if args.self_test:
        channels = channels + [SELF_TEST_CHANNEL]
        # The root-resolution witness: a synthetic arm whose only named helper is
        # the planted PRIVATE definition.  If the stem index skips private
        # names this arm resolves to no seed at all, and the assertion below
        # fires — which is exactly what happened before PR #873 round 8.
        roots = dict(roots)
        roots[SELF_TEST_ROOT_ARM] = {SELF_TEST_ROOT_HELPER}
        cls = dict(cls)
        cls[SELF_TEST_ROOT_ARM] = "inert"

    out = run_probe(roots, args.depth, channels, plant_rogue=args.self_test)

    # A declared channel that names no structure field scans nothing, so every
    # verdict below would be vacuous for it: fail closed rather than drop it.
    unresolved = re.findall(r"CF_CHANNEL_UNRESOLVED (\S+)", out)
    if unresolved:
        print("FAIL: content channel(s) that are not structure fields: "
              f"{', '.join(sorted(unresolved))}.")
        print("      A channel the probe cannot resolve is scanned for nothing;")
        print("      name the field the content is stored in.")
        return 1
    (hits, detail, writers, taint_edges, field_writers, field_unresolved,
     api_unresolved, noroot, truncated, audit_hits, audit_detail, justified,
     state_ctors, open_writers, plant_aux) = parse(out)

    failures: list[str] = []

    # PR #873 round 10: **the walk must reach a fixed point.**  `cfClosureGo`
    # used to return its `seen` set when the counter hit zero and say nothing
    # about the frontier it had not expanded, so every reachability verdict was
    # silently "within N hops" rather than "ever" — and an inert arm whose
    # payload or audit-log write moved behind one more helper would have passed
    # both coverage checks.  A truncated walk is now a hard failure, not a
    # quieter answer.
    if truncated:
        print("FAIL: the call-graph walk hit its fuel with an unexpanded frontier")
        print(f"      on arm(s): {', '.join(sorted(truncated))}.")
        print("      Every verdict from a truncated walk is 'no write within N")
        print("      hops', which is not what checks (A)-(C3) claim.  Raise")
        print("      --depth until the walk converges, or find out why the reach")
        print("      does not terminate.")
        return 1

    if args.list:
        for key in sorted(roots):
            print(f"  {key:<52} {cls[arm_of(key)]:<18} content-writes reached: "
                  f"{hits.get(key, 0)}  audit-writes reached: {audit_hits.get(key, 0)}")
        print(f"  taint writers: {len(writers)}")

    if args.self_test:
        # PR #873 round 17: the arm splitter recognised only a constructor
        # immediately followed by `=>`, so a grouped arm produced no entry for
        # either constructor and its text was attributed to the preceding arm.
        # Planted rather than asserted against the live tree, because the live
        # tree only exhibits the shape while some dispatcher happens to group its
        # arms — a witness that stops witnessing when the source is reformatted
        # is the kind of check this gate exists to replace.
        grouped_body = (
            "\n  | .alpha => alphaHelper st\n"
            "  | .auditRead | .auditDrain => auditHelper st\n"
            "  | .omega => omegaHelper st\n")
        split = dict(split_dispatch_arms(grouped_body))
        if "auditRead" not in split or "auditDrain" not in split:
            print("FAIL: --self-test — the arm splitter dropped a grouped arm")
            print("      (`| .auditRead | .auditDrain =>`).  Neither constructor")
            print("      gets a reach key, so the missing-arm check is satisfied by")
            print("      whichever dispatcher spells them separately and the grouped")
            print("      pair is never verified fail-closed.")
            return 1
        if "auditHelper" not in split.get("auditRead", ""):
            print("FAIL: --self-test — a grouped arm's entries do not carry the")
            print("      arm's own body, so each alternative would be classified")
            print("      against code it does not run.")
            return 1
        if "auditHelper" in split.get("alpha", ""):
            print("FAIL: --self-test — a grouped arm's text leaked into the")
            print("      PRECEDING arm, attributing a reach to code that arm never")
            print("      executes.  That is how the old splitter failed: it did not")
            print("      terminate the previous arm at an unrecognised `|`.")
            return 1
        planted = [k for k in roots if cls[arm_of(k)] == "inert" and hits.get(k, 0) > 0]
        if not planted:
            print("FAIL: --self-test planted `TCB.priority` as a content channel and the")
            print("      gate flagged no inert arm.  The write detector has stopped")
            print("      detecting: every production finding below would be a false PASS.")
            return 1
        # PR #873 round 10: the dispatchers must stay SEPARATE keys.  Merging
        # them let a healthy implementation mask a broken sibling.  A collapse
        # back to one key per syscall would be invisible in the verdict, so it
        # is asserted here: every key names its dispatcher, both dispatchers
        # contribute keys, and `.receive` (implemented in the checked
        # dispatcher only) must reach a content write under its own key.
        seen = {dispatcher_of(k) for k in roots if k != SELF_TEST_ROOT_ARM}
        if "" in seen or not set(DISPATCHERS) <= seen:
            print("FAIL: --self-test — the reach keys do not name their")
            print(f"      dispatchers (saw {sorted(seen)}, want {list(DISPATCHERS)}).")
            print("      The reach key has collapsed back to the syscall name, so one")
            print("      dispatcher's healthy arm can again mask a broken sibling.")
            return 1
        recv_keys = [k for k in roots if arm_of(k) == "receive"]
        if not recv_keys:
            print("FAIL: --self-test — `.receive` resolved to no dispatcher")
            print("      implementation at all.")
            return 1
        blind_recv = [k for k in recv_keys if hits.get(k, 0) == 0]
        if blind_recv:
            print("FAIL: --self-test — `.receive` reaches no content write in")
            print(f"      {', '.join(blind_recv)}.  Every live implementation of a")
            print("      content-moving syscall must satisfy the classification on")
            print("      its own; this one does not.")
            return 1

        # Root resolution must reach a PRIVATE helper an arm names.  The two
        # plants above would both be found by a sweep over the whole
        # environment; this one is found only if the arm's stem resolved to the
        # private constant, so it pins the half of the defect the sweeps cannot.
        if SELF_TEST_ROOT_ARM in noroot or hits.get(SELF_TEST_ROOT_ARM, 0) == 0:
            print("FAIL: --self-test — the synthetic arm naming the planted PRIVATE")
            print(f"      helper `{SELF_TEST_ROOT_HELPER}` resolved to no reachable")
            print("      content write.  Root resolution is skipping private")
            print("      definitions, so an arm that delegates its only payload write")
            print("      to a private helper can be classified `.inert` and pass.")
            return 1
        # The field-writer sweep must detect the one real writer: a sweep that
        # has gone blind reports zero unexpected writers for the same reason it
        # would miss a rogue one, so its bite is asserted here rather than
        # trusted.
        if "SeLe4n.Model.TCB.withTaintWords" not in field_writers:
            print("FAIL: --self-test — the direct-field-writer sweep did not detect")
            print("      `TCB.withTaintWords`, which writes a thread's taint words")
            print("      outright.  The sweep is blind: a rogue writer would pass")
            print("      check (C2) for the same reason.")
            return 1
        # …and it must detect one that hides behind `private`.  Both sweeps
        # filtered on `isInternal`, which is true of every private constant, so
        # each opened only public bodies and a private rewrite of the field was
        # invisible to both.  A public plant cannot show this — it passes against
        # the blind filter too — so the plant is private and both sweeps are
        # asserted separately.
        rogue = f"private@{SELF_TEST_ROGUE}"
        if rogue not in field_writers:
            print("FAIL: --self-test — the direct-field-writer sweep did not detect")
            print(f"      the planted PRIVATE writer `{SELF_TEST_ROGUE}`, which")
            print("      rewrites a thread's `taintCount` outright.")
            print("      The sweep is skipping private definitions, so a private")
            print("      helper could launder provenance and still report one writer.")
            return 1
        # …and the destructuring shape, where the elaborator also puts the
        # constructor application inside the generated matcher.
        rogue_match = f"private@{SELF_TEST_ROGUE_MATCH}"
        if rogue_match not in field_writers:
            print("FAIL: --self-test — the direct-field-writer sweep did not detect")
            print(f"      the planted PRIVATE writer `{SELF_TEST_ROGUE_MATCH}`, which")
            print("      pattern-matches the `TCB` before rebuilding it with a")
            print("      replacement taint count.  A helper can hide a write behind a")
            print("      `match` if the sweep only reads unmatched bodies.")
            return 1
        # …and the positional rebuild, where no projection appears at all.  The
        # matcher plant above still writes `{ st with .. }` in its body, so it
        # passed the old spelling test too; this one is the shape that did not,
        # and it is the witness that the detector no longer depends on spelling.
        rogue_rebuild = f"private@{SELF_TEST_ROGUE_REBUILD}"
        if rogue_rebuild not in field_writers:
            print("FAIL: --self-test — the direct-field-writer sweep did not detect")
            print(f"      the planted PRIVATE writer `{SELF_TEST_ROGUE_REBUILD}`, which")
            print("      destructures a `Notification` and rebuilds it positionally")
            print("      through `Notification.mk`.  Its unchanged fields are bound")
            print("      variables rather than projections, so a detector that infers")
            print("      'this is an update' from a projection being present reads the")
            print("      rewrite as a fresh literal — and a second direct writer passes")
            print("      check (C2) by being spelled this way.")
            return 1
        # …and the `opaque` spelling, which is the declaration KIND the sweeps
        # used to filter on rather than a body shape.  All four plants above are
        # `private def`s, so none of them could show this: the sweeps matched
        # `.defnInfo` directly and `ConstantInfo.value?` hides an `opaque` body by
        # default, so a writer spelled this way was invisible to a gate whose
        # claim is "one live writer".
        rogue_opaque = f"private@{SELF_TEST_ROGUE_OPAQUE}"
        if rogue_opaque not in field_writers:
            print("FAIL: --self-test — the direct-field-writer sweep did not detect")
            print(f"      the planted PRIVATE writer `{SELF_TEST_ROGUE_OPAQUE}`, which")
            print("      rewrites the field from an `opaque` declaration.  An `opaque` is")
            print("      executable and its body is reachable through")
            print("      `value? (allowOpaque := true)`, so a sweep that matches")
            print("      `.defnInfo` — or reads `value?` without that flag — lets a")
            print("      second direct writer pass check (C2) by being spelled this way.")
            return 1
        # …and the plant whose NAME resembles a compiler auxiliary.  Every plant
        # above is `cfPlanted…`, so none of them could show what the retired
        # substring filter discarded: it matched on the qualified name, and the
        # names reaching it have already been mapped to their human-written owner
        # by `cfReportName`, so the only thing it could ever discard was a
        # contributor's own definition.  Asserted on BOTH sweeps, because the
        # filter stood in front of both.
        rogue_named = f"private@{SELF_TEST_ROGUE_USER_NAMED}"
        if rogue_named not in field_writers or rogue_named not in writers:
            print("FAIL: --self-test — a planted PRIVATE writer whose name merely")
            print(f"      RESEMBLES a compiler auxiliary (`{SELF_TEST_ROGUE_USER_NAMED}`)")
            print("      was not reported by both sweeps.  `eq_` is a legal stem a")
            print("      contributor may choose, so a substring test over the")
            print("      qualified name excuses a real second writer — and the names")
            print("      reaching such a test are already owners, so every name it")
            print("      can match is one a human wrote.")
            return 1
        # …and every named construction must still be one.  The exemption exists
        # because a constructor application counts as a write of every field, so
        # an entry that stops being reported is a name that no longer builds a
        # state — a stale exemption that would hide the next writer spelled that
        # way.
        stale = [c for c in STATE_CONSTRUCTORS if c not in state_ctors]
        if stale:
            print("FAIL: --self-test — STATE_CONSTRUCTORS names definitions that no")
            print(f"      longer write `declassificationAudit`: {', '.join(stale)}.")
            print("      An exemption that has stopped applying must be deleted, not")
            print("      carried: it exempts nothing and hides whatever takes the name.")
            return 1
        # The matcher skip, pinned on both sides.  The witness reads the
        # minted auxiliaries themselves, since an owner's own body carries the
        # same write and would answer for its matcher in the writer set.
        proof_aux = plant_aux.get(("SeLe4n.Model.TCB", SELF_TEST_PROOF_MATCHER), [])
        body_aux = plant_aux.get(("SeLe4n.Model.TCB", SELF_TEST_BODY_MATCHER), [])
        if not any(w for _, w in proof_aux) or not any(w for _, w in body_aux):
            print("FAIL: --self-test — a matcher-skip plant minted no auxiliary that")
            print(f"      writes a taint word (`{SELF_TEST_PROOF_MATCHER}`: {proof_aux},")
            print(f"      `{SELF_TEST_BODY_MATCHER}`: {body_aux}).  The witness is vacuous:")
            print("      re-plant it so the matcher itself carries the write.")
            return 1
        if any(i for i, w in proof_aux if w):
            print("FAIL: --self-test — the sweep inspects a matcher the compiler minted")
            print(f"      for the THEOREM `{SELF_TEST_PROOF_MATCHER}`.  It is erased with")
            print("      the proof, so a theorem about the taint words reads as a writer.")
            return 1
        if f"private@{SELF_TEST_PROOF_MATCHER}" in field_writers:
            print("FAIL: --self-test — the THEOREM-owned matcher plant was reported as a")
            print("      taint-word writer; the skip is not reaching the sweep.")
            return 1
        if not all(i for i, w in body_aux if w):
            print("FAIL: --self-test — the sweep skips a matcher the compiler minted for")
            print(f"      the DEFINITION `{SELF_TEST_BODY_MATCHER}`, which has a body.  The")
            print("      skip has widened past body-less owners and can hide a writer.")
            return 1
        if f"private@{SELF_TEST_BODY_MATCHER}" not in field_writers:
            print("FAIL: --self-test — the DEFINITION-owned matcher plant was not")
            print("      reported as a taint-word writer.")
            return 1
        if rogue not in writers:
            print("FAIL: --self-test — the API-naming sweep did not detect the")
            print(f"      planted PRIVATE consumer `{SELF_TEST_ROGUE}`, which calls")
            print("      the declared taint-writing API.  A private caller of the")
            print("      API is invisible to check (C) for the same reason.")
            return 1
        # (C3) must have bite.  Its verdict is "no arm records while claiming
        # not to", and a sweep that found no audit writers at all would return
        # that verdict for every arm without having looked — the same vacuous
        # pass the planted channel above exists to rule out.  The two arms that
        # provably do append are the witnesses.
        blind = [a for a in ("declassify", "declassifySignal")
                 if all(audit_hits.get(k, 0) == 0
                        for k in roots if arm_of(k) == a)]
        if blind:
            print("FAIL: --self-test — the audit-trail reach found no writer under")
            print(f"      {', '.join('`.' + a + '`' for a in blind)}, which append on")
            print("      every authorized hop.  Check (C3) has lost its reach, so it")
            print("      would clear an arm that records while declared silent — and")
            print("      `applySyscallTaint` skips the origination diff on that word.")
            return 1
        print(f"PASS: --self-test — the planted channel was detected on "
              f"{len(planted)} inert arm(s); both sweeps detected the declared "
              f"writer, the planted private rogue writer, the one that hides its "
              f"rebuild behind a `match`, the one that rebuilds positionally "
              f"with no projection anywhere and the one spelled `opaque`; a planted "
              f"writer whose NAME resembles a compiler auxiliary was reported "
              f"under its own name rather than its parent; root "
              f"resolution reached a PRIVATE arm helper; `.receive` was checked "
              f"in each of its dispatchers separately; the audit-trail reach "
              f"found the two recording arms.")
        return 0

    # (A) no unclassified content movement
    for key in sorted(roots):
        arm = arm_of(key)
        if arm in CONTENT_WRITE_EXEMPT:
            continue
        if cls[arm] == "inert" and hits.get(key, 0) > 0:
            failures.append(
                f"  `.{arm}` (in `{dispatcher_of(key)}`) is classified "
                f"`.{cls[arm]}` but reaches "
                f"{hits[key]} content write(s): {', '.join(detail.get(key, [])[:4])}")

    # …and the content-write exemption's bite, in both directions.  An exemption
    # whose justification has been deleted exempts nothing and hides whatever
    # takes the name; one whose arm has stopped reaching a content write is a
    # stale entry reading exactly like coverage.
    for arm, thm in sorted(CONTENT_WRITE_EXEMPT.items()):
        if thm not in justified:
            failures.append(
                f"  `.{arm}` is exempted from the content-write check by `{thm}`, "
                f"which is not in the elaborated environment — the exemption has "
                f"outlived its justification")
        if not any(arm_of(k) == arm and hits.get(k, 0) > 0 for k in roots):
            failures.append(
                f"  `.{arm}` is exempted from the content-write check but reaches "
                f"no content write — a stale exemption reads exactly like "
                f"coverage; delete it")

    # (C3) WS-SM SM9.D.13a: the recording classification must match the reach.
    #
    # `applySyscallTaint` skips the origination diff — two O(n) walks of the audit
    # trail — for every arm `syscallRecordsDeclassification` calls non-recording.
    # That skip is what keeps the trail off the IPC hot path, and it is sound only
    # while those arms genuinely cannot append.  An arm that reaches a writer of
    # `declassificationAudit` while classified `false` would record a downgrade
    # and originate nothing from it: a MISSED chain, which is the direction this
    # module must never err in, and it would be silent.
    #
    # So the classification is checked against the call graph rather than trusted.
    # Both directions fail: under-declaring is the unsound one, over-declaring
    # means an arm pays the trail walk for a diff it can never fill, and a set
    # that has drifted either way is a set nobody is reading.
    records = recording_classification()
    for arm, thm in sorted(AUDIT_APPEND_EXEMPT.items()):
        if thm not in justified:
            failures.append(
                f"  `.{arm}` is exempted from the audit-append check by `{thm}`, "
                f"which is not in the elaborated environment — the exemption has "
                f"outlived its justification")
    for key in sorted(roots):
        arm = arm_of(key)
        declared = records.get(arm)
        if declared is None:
            failures.append(
                f"  `.{arm}` has no `syscallRecordsDeclassification` arm, so "
                f"whether its commit can append to the audit trail is undeclared")
            continue
        # An arm that writes the trail without being able to append to it is
        # exempt — but only while the theorem saying so is still there.
        reached = (audit_hits.get(key, 0) > 0
                   and arm not in AUDIT_APPEND_EXEMPT)
        if reached and not declared:
            failures.append(
                f"  `.{arm}` reaches {audit_hits[key]} audit-trail write(s) "
                f"({', '.join(audit_detail.get(key, [])[:3])}) but "
                f"`syscallRecordsDeclassification` says it cannot record — "
                f"`applySyscallTaint` would skip the origination diff and lose "
                f"every causal chain through this arm")
        elif declared and not reached:
            failures.append(
                f"  `.{arm}` (in `{dispatcher_of(key)}`) is declared as "
                f"recording a declassification but "
                f"reaches no writer of `declassificationAudit`, so it pays the "
                f"trail diff on every call for events it cannot produce")

    # (B) no vacuous classification.  A content-moving arm must either write a
    # content channel or deliver through the WS-RA return frame.
    #
    # The excuse used to be derived from `syscallReturnShape` — any arm whose
    # shape was not `.unit` was taken to move content.  That reads the ABI, not
    # the implementation: the shape says a value comes back, never that the value
    # is still drawn from kernel state.  Delete the `pendingMessage` delivery from
    # `.receive` and its `.message` shape is untouched, so the arm would reach
    # zero content writes and still pass — which is exactly the lost-plumbing
    # regression (B) exists to catch.  A constant or empty return frame passes for
    # the same reason.
    #
    # So the excuse is now a named set, and membership is a claim about the
    # implementation.  An arm joins it only when the delivery is established:
    # `.notificationWait` clears the notification's `pendingBadge` — a closed
    # write — and the badge reaches the waiter in `x0`, so no *object* carries it.
    # Adding an arm without that evidence reopens the hole this closes.
    RETURN_FRAME_DELIVERY = {"notificationWait"}
    shapes = return_shapes()
    for key in sorted(roots):
        arm = arm_of(key)
        if cls[arm] == "movesContent" and hits.get(key, 0) == 0:
            if arm not in RETURN_FRAME_DELIVERY:
                shape = shapes.get(arm, "unit")
                failures.append(
                    f"  `.{arm}` is classified `.movesContent`, reaches no content write, "
                    f"and is not an established return-frame delivery (return shape "
                    f"`.{shape}`) — either the classification is wrong or the reach has "
                    f"been lost")

    # (C) one taint writer
    # A *theorem* naming the API states a property of it; only a **definition**
    # can move the field.  That distinction is `cfExecutableValue`'s, decided by
    # the elaborator inside the probe.
    #
    # `v0.35.148`: AND THE SUBSTRING AUXILIARY FILTER IS GONE.  A third filter
    # stood here -- `any(seg in name for seg in (".eq_", ".match_", ".congr",
    # ".below", ...))` -- meant to drop "the compiler's own equation and match
    # auxiliaries".  It could not do that and could do nothing else, because of
    # where it sits:
    #
    # * the probe reports every writer through `cfReportName`, which is
    #   `cfOwnerName` -- the HUMAN-WRITTEN definition a generated auxiliary
    #   belongs to.  So the names reaching this filter have already been mapped
    #   to their owner, and a name it can match is a name a contributor chose;
    # * a generated equation lemma is a `theorem`, which `cfExecutableValue`
    #   excludes before it is ever reported;
    # * `cfInspectable` drops an internal-detail owner upstream of both.
    #
    # Measured: with this filter returning `False` unconditionally the gate's
    # whole output is **byte-identical** -- the same 11 taint writers, the same
    # PASS line -- so it discarded nothing.  What it could discard is a
    # contributor's definition whose qualified name merely CONTAINS a segment,
    # which is PR #897's report (`SeLe4n.Kernel.congruentTaintWriter` matches
    # `.congr`) and which this tree has 13 live instances of, two of them the
    # witnesses `ReplyStackWriteCensus` planted precisely to prove the
    # environment's own answer does NOT filter a user name shaped like a
    # generated one (`eq_censusWitnessUserNamed`, `eq_1`).
    #
    # It is DELETED rather than repointed at an environment predicate, and the
    # measurement is why: asked of this tree, the substring test and
    # `KernelTransitionReachabilityCensus.isCompilerGenerated` disagree in BOTH
    # directions -- 1156 constants the substring calls generated and the
    # environment calls user-written, 2814 the reverse -- so they are not two
    # answers to one question but two different questions, and the one this
    # sweep needs is already answered twice upstream.  A third answer that can
    # only ever be wrong is not a filter; it is a hole with a comment.
    unexpected = sorted(w for w in writers
                        if w not in DECLARED_TAINT_WRITERS
                        and w not in DECLARED_TAINT_CONSUMERS
                        and w not in DECLARED_FROZEN_TAINT_WRITERS)
    if unexpected:
        failures.append(
            "  constants outside the declared propagation surface name the taint-writing "
            "API:\n      " + "\n      ".join(unexpected[:12]))

    # `v0.35.60`: the frozen mirrors are reconciled in BOTH directions.  A key the
    # probe no longer reports is a stale exemption reading exactly like coverage;
    # a value outside the live surface names a counterpart that does not exist.
    stale_frozen = sorted(k for k in DECLARED_FROZEN_TAINT_WRITERS if k not in writers)
    if stale_frozen:
        failures.append(
            "  declared frozen taint mirrors that no longer name the taint-writing API "
            "(stale — delete them, or the exemption reads as coverage):\n      "
            + "\n      ".join(stale_frozen))
    unknown_counterpart = sorted(
        f"{k} -> {v}" for k, v in DECLARED_FROZEN_TAINT_WRITERS.items()
        if v not in DECLARED_TAINT_WRITERS)
    if unknown_counterpart:
        failures.append(
            "  declared frozen taint mirrors naming a live counterpart outside "
            "`DECLARED_TAINT_WRITERS`:\n      " + "\n      ".join(unknown_counterpart))
    # ...and the RELATION, which neither of the two above asks (PR #897 review).  A
    # key is reported for naming *some* member of the taint API and a value is
    # accepted for being *some* member of the live surface, so exchanging two
    # mirrors' bodies -- `frozenTaintFlow` clearing and `frozenTaintClear`
    # joining -- keeps both memberships true and inverts what every frozen content
    # move does to provenance.  *A presence check is not a relation check*: the
    # declared counterpart must be among the edges the mirror itself carries.
    misdirected = sorted(
        f"{k} -> {v} (it names: "
        + (", ".join(sorted(taint_edges.get(k, set()))) or "nothing") + ")"
        for k, v in DECLARED_FROZEN_TAINT_WRITERS.items()
        if k in writers and v not in taint_edges.get(k, set()))
    if misdirected:
        failures.append(
            "  declared frozen taint mirrors whose recorded live counterpart is not an "
            "API the mirror actually names (the edge is the relation; two memberships "
            "are not):\n      " + "\n      ".join(misdirected))

    # (C2) one field writer per structure.  Check (C) sees only constants that
    # NAME the taint API; a definition writing a thread's or a notification's
    # taint words directly in a `{ t with .. }` update names nothing and would
    # escape it — including a closed-term write, which for provenance is a silent
    # clear, a laundering enabler.  The probe therefore scans every definition's
    # elaborated value for a constructor application whose argument at a taint
    # word is not that word's own projection.  What that sweeps in beyond the two
    # writers is the constructions, named in `TAINT_WORD_CONSTRUCTIONS` with what
    # each builds and reconciled in both directions.
    if field_unresolved:
        failures.append(
            "  the probe could not resolve the field index of: "
            + ", ".join(field_unresolved)
            + " — the direct-write sweep ran on nothing for it.  Fails closed.")
    if api_unresolved:
        failures.append(
            "  declared taint-writing API that names no constant (swept for nothing, "
            "so its callers would read as none):\n      "
            + "\n      ".join(api_unresolved))
    # No auxiliary filter here either, and for the same reason: `CF_FIELD_WRITER`
    # is reported through `cfReportName` too, so these names are owners.
    unexpected_field = sorted(w for w in field_writers
                              if w not in DECLARED_FIELD_WRITERS
                              and w not in TAINT_WORD_CONSTRUCTIONS)
    if unexpected_field:
        failures.append(
            "  constants write a thread's or a notification's taint words directly, "
            "outside the declared writers and constructions:\n      "
            + "\n      ".join(unexpected_field[:12]))
    missing_field = sorted(w for w in DECLARED_FIELD_WRITERS if w not in field_writers)
    if missing_field:
        failures.append(
            "  declared taint-word writers the sweep no longer reports (a writer that "
            "writes nothing, or a blind sweep):\n      " + "\n      ".join(missing_field))
    bad_kind = sorted(
        f"{c} ({kind})" for c, (kind, _) in TAINT_WORD_CONSTRUCTIONS.items()
        if kind not in TAINT_WORD_CONSTRUCTION_KINDS
        or (c in field_writers and (c in open_writers) != (kind == "reads")))
    if bad_kind:
        failures.append(
            "  `TAINT_WORD_CONSTRUCTIONS` entries whose kind disagrees with their term "
            "(a `builds`/`clears` entry writes open taint words -- provenance moving "
            "outside the declared writers -- or a `reads` entry writes only closed "
            "ones):\n      " + "\n      ".join(bad_kind))
    stale_ctor = sorted(c for c in TAINT_WORD_CONSTRUCTIONS if c not in field_writers)
    if stale_ctor:
        failures.append(
            "  `TAINT_WORD_CONSTRUCTIONS` entries that no longer build a taint word "
            "(stale — delete them, or the exemption hides the next writer of that "
            "name):\n      " + "\n      ".join(stale_ctor))

    if noroot:
        failures.append(
            "  no callee could be resolved for arm(s): " + ", ".join(sorted(noroot)) +
            "\n      The gate fails closed: an arm whose roots do not resolve is "
            "unchecked, not clean.")

    if missing:
        failures.append(
            "  classified syscalls with no dispatch arm parsed: " + ", ".join(missing) +
            "\n      Either the arm was renamed or the parser has lost its reach.")

    if failures:
        print("FAIL: content-flow coverage (WS-SM SM9.D.7)")
        for f in failures:
            print(f)
        return 1

    moving = len({arm_of(k) for k in roots if cls[arm_of(k)] == "movesContent"})
    by_write = len({arm_of(k) for k in roots
                    if cls[arm_of(k)] == "movesContent" and hits.get(k, 0) > 0})
    recording = len({arm_of(k) for k in roots if records.get(arm_of(k))})
    arms = {arm_of(k) for k in roots}
    print(f"PASS: content-flow coverage — {len(arms)} live arms classified across "
          f"{len(roots)} dispatcher implementation(s); "
          f"{moving} moving content ({by_write} reaching an object content write, "
          f"{moving - by_write} delivering through the return frame); "
          f"{len(arms) - moving} inert or clearing, none reaching a content write "
          f"outside the {len(CONTENT_WRITE_EXEMPT)} exempted by a payload-preservation "
          f"theorem ({', '.join('.' + a for a in sorted(CONTENT_WRITE_EXEMPT))}); "
          f"{recording} recording a declassification, and no other arm reaches an "
          f"audit-trail append.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
