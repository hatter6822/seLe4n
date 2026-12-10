#!/usr/bin/env bash
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck disable=SC1091
source "${SCRIPT_DIR}/test_lib.sh"

parse_common_args "$@"
cd "${REPO_ROOT}"

ensure_lake_available

# Every target this tier builds is built by ONE `lake build`, below, rather than
# one invocation per target in sequence.  Lake schedules the whole graph at
# once, so the staged tier and the elaborator censuses elaborate on cores the
# kernel's own build leaves idle along its critical path, instead of each
# starting only after the previous invocation has finished.  A failing target
# fails the build and Lake names it; every check after the build reads what
# it built.
#
# The package's default targets (`lake build` with no argument).
tier1_targets=(@seLe4n)

# The host static archives: the kernel-entry export check reads them, and the
# boundary layout test links them with the test-only probes' library.
tier1_targets+=(SeLe4n:static SeLe4nExerciser:static SeLe4nBoundaryProbes:static)

# AN7-D.7 (PLT-M07): force the seven staged platform-binding modules into
# the build graph.  Without this, regressions in modules not reached from
# `Main.lean` (e.g., the RPi5 boot VSpaceRoot AN7-D.2) would go undetected
# until a future workstream reaches them.  See `SeLe4n/Platform/Staged.lean`
# for the module list.
tier1_targets+=(SeLe4n.Platform.Staged)

# WS-RR review round 25: the elaborator-backed de-threading census.  The
# module's `run_cmd` walks the elaborated environment — telescopes, named
# arguments, notation and structures already resolved — and fails its own
# elaboration if any `*_preserves/establishes_ipcInvariantFull*` statement
# hypothesises a measured conjunct of its conclusion's state.  It imports
# `Platform.Staged` (the payoff tier is staged), so it must be built as
# its own root; the text gate remains the fast pre-commit approximation.
tier1_targets+=(SeLe4n.Testing.IpcDethreadingEnvironmentCensus)

# PR #889 review round 17: the hardware boot entry's contract, decided by the
# elaborator.  The declaration carrying `@[export lean_kernel_main]` is
# `SeLe4n.Platform.RPi5.kernelMain` (WS-BP BP4.1); this module requires it to boot through
# `bootAndInitialiseRPi5OrHalt` and to install kernel state no other way, over
# the elaborated environment rather than over Lean source text.  Building it IS
# the check -- its `run_cmd` throws, including when no entry exists -- and its
# witnesses (compliant entries and token-preserving deviations) keep it decisive
# on inputs other than the one live entry.  It replaces eleven review rounds of regular expressions in
# `check_kernel_entry_exports.py`, each of which read one more Lean spelling
# wrongly; a resolved constant has one definition and no spelling.
tier1_targets+=(SeLe4n.Testing.BootEntryContract)

# WS-RR RR7.13: every `@[export]` that commits kernel state is classified, and
# the classification is decided by the elaborator rather than by a scanner.
#
# RR7.12 made the syscall seam acquire the footprint `lockSetForSyscall`
# declares.  What keeps that true is that the NEXT seam cannot quietly skip it:
# this census derives the state-committing export set from the environment
# (transitive `getUsedConstants` reachability to a `kernelStateRef` write), and
# reconciles it against a registry in both directions -- an unclassified
# committing seam and a stale registry entry are each a failure.  A body
# recorded as bracketed must reach `BracketSpec.run`; one recorded
# unbracketed must carry a reason.
#
# Building it IS the check.  Its witnesses -- a planted BARE-COMMIT body, a
# commit reached only through a helper, and a read-only body -- keep it from
# passing vacuously, and the bare-commit one is the shape the row exists to
# catch.  Today: seven committing seams, five of them bracketed (the syscall
# seam, the suspend seam and the three per-core scheduler entries).
tier1_targets+=(SeLe4n.Testing.ExportCommitDisciplineCensus)

# WS-BP BP2.2: the kernel's Lean runtime answers a few primitives without an
# operating system -- zero entropy, no file system -- and refuses floating-point
# formatting and `pow`.  Each is sound only if no kernel entry uses the answer.
# This census walks everything every production `@[export]` reaches, through
# bodies and `implemented_by`, and fails if the walk meets `IO.stdGenRef` or a
# constant implemented by one of those symbols.  Building it IS the check; its
# witnesses (a generator read, a fail-closed call through a helper, one through
# `implemented_by`, and a clean body) keep it decisive.
tier1_targets+=(SeLe4n.Testing.RuntimeEnvironmentCensus)

# v0.35.114: which declarations carry a body has ONE answer.  Four of the
# censuses below derive a domain from the environment and each has to decide it
# first; until this module they answered it five ways, and four of those matched
# `.defnInfo` alone and wildcarded the rest, so an `opaque` — executable, and
# seventy-odd of them in this tree's FFI surface — was silently outside four
# derived domains at once.  A domain miss is silent by construction, which is why
# this became one owner rather than four patches.  Building it IS the check: the
# eight-constructor match is exhaustive with no `_`, so a ninth constructor in a
# future toolchain is a build error, and three witnesses (a `def`, an `opaque`,
# a `theorem` control) decide the arms on a real environment.
tier1_targets+=(SeLe4n.Testing.DeclarationKind)

# WS-RR RR7.18: every declared `LockSet` footprint has a size bound, stated at
# the footprint's OWN arity.  The bound is what `boundedWait_under_2pl` and the
# WCRT surface take as a premise, so a footprint without one is a transition
# that reasoning is silent about — and a bound stated at fewer arguments than
# the footprint takes is the same thing wearing the right name, because a
# defaulted trailing `Option` is filled in silently at the citation.  The
# footprint set is derived from the environment; building the module IS the
# check.
tier1_targets+=(SeLe4n.Testing.LockFootprintBoundCensus)

# WS-RR RR8.12 Cut C5: the object census's counterpart for the scheduler domain,
# asking the two questions that domain's economy rests on.  A scheduler
# footprint restates none of `_write_only` / `_pairwise_le` / `_keys_nodup` /
# `_subset` / `mem_..._iff`: they are stated once of `schedFootprintOfCores` and
# inherited BECAUSE each footprint is that function applied to two core lists,
# so a footprint written any other way loses all five silently -- and
# `_keys_nodup` is `LockSet.ofList?`'s own obligation, so the constructor
# then refuses and the arm answers `none`, which is an undeclared arm rather
# than a failure.  And a footprint the syscall resolver names nowhere is one
# nobody acquires: Cut 8a-ii measured thirty-three of the family's forty-seven
# theorems with neither a consumer nor an anchor.  Both are derived from the
# environment and reconciled against the exemption register in both directions;
# building the module IS the check, and its self-test decides every branch.
tier1_targets+=(SeLe4n.Testing.SchedFootprintCensus)

# WS-RM RM5.3: every definition that writes reply-stack data names a chain
# result, or is recorded as a half-step of the composite that does.  `v0.35.4`
# made the reply stack doubly linked and `donationChainWellFormed` says the
# links agree; what keeps that true is that the next writer cannot quietly skip
# it, which is exactly how the reply path came to consume a caller's Reply and
# leave its frame on the stack.  The write-site set is derived from the
# environment and reconciled against the registry in both directions; building
# the module IS the check.
tier1_targets+=(SeLe4n.Testing.ReplyStackWriteCensus)

# WS-SX SX53.3 part 3.7.2: no compiled kernel entry reaches a specification
# dispatcher (`dispatchInvocationBy`, `dispatchCopyBy`, `dispatchMintBy`).  A
# compiled arm that ran one on a refusal held the state shared and copied what
# the specification wrote before it refused, an allocation inside the entry.
# The walk follows the code the compiler compiles from every export and
# initializer, fails on any body it cannot read, and is tested on a witness that
# reaches the dispatcher through a helper; building the module IS the check.
tier1_targets+=(SeLe4n.Testing.SpecificationDispatchUnreached)

# PR #895 review round 5: `scripts/lean_store_read_census.py` decides which
# declaration owns a line and whether that declaration is executable -- two
# structural questions it answers by reading text, because it runs in Tier 0
# before any build.  Three review rounds taught it seven legal Lean spellings it
# had not seen; this module puts both questions to the elaborator, which cannot
# miss one, and fails the build wherever the two disagree.  It is the
# `a Lean question goes to the Lean elaborator` rule applied at the tier that
# can, since the classifier's own tier cannot.
tier1_targets+=(SeLe4n.Testing.StoreReadClassificationCensus)

# WS-RR RR8.12 (third cut): the counterpart of the export-commit census, walked
# the other way.  That one asks how each state-committing `@[export]` commits;
# this one derives every definition that transforms kernel state and asks which
# of them a committing export can reach.  It exists because WS-RR RR8.12 found
# two verified behavioural steps sitting in `cancelIpcBlockingOnCore`, a
# composite no production path calls, while the live `.tcbSuspend` re-composed
# its parts and carried neither -- a permanent denial of service against a
# passive server, and a fact that was true, checkable and unstated.  The
# partition is derived, the non-executed half is pinned by name in both
# directions, and the rows that stand beside a live re-composition carry a pin
# theorem, which is what makes a step added to one side and not the other a
# build failure rather than a reading nobody did.
tier1_targets+=(SeLe4n.Testing.KernelTransitionReachabilityCensus)

# The truncation table is the decodes' word counts: `#assert_decoder_arities`
# reads each listed decode's body and its dispatch arm.  An elaborator command,
# so it runs outside the kernel's import closure.
tier1_targets+=(SeLe4n.Testing.DecoderArityCheck)

# WS-SX SX53.3 (D95): the delete-internal error codes (`preempted`,
# `deleteStuck`) and every number-to-KernelError decoder are confined.
# `#assert_internal_codes_confined` walks the constant closure of the syscall
# entries, stopping at the three delete runs, and fails if an internal
# constructor or a decoder is reachable; inside the runs, the two exits stand
# only as `deleteLoopK` / `zombieDeleteRunK` continuations, and the runs are
# named only in the delete arms of the dispatcher.  A check, not a theorem: see
# D95 in the ABI fidelity plan.
tier1_targets+=(SeLe4n.Testing.InternalCodeConfinement)

# WS-ZA ZA5.12: no compiled path reads the specification's taint map.  The
# stored table is gone; `SystemState.declassificationTaint` decodes the thread
# and notification words at a key and is what the theorems are stated over.
# Walked from every committing `@[export]` along what the compiler runs (a
# `@[csimp]` or `@[implemented_by]` replacement in place of the body it
# replaces), the reader must be unreachable; the specification dispatcher,
# walked into its own body, must reach it, so the census can fire.
tier1_targets+=(SeLe4n.Testing.TaintReaderCompiledReachCensus)

# WS-SX SX48: the kernel's security theorems, by name.  A theorem that states a
# security property is a claim, so it is rooted here rather than left for the
# theorem-liveness gate to report unrooted; each entry must be a theorem, listed
# once, resting on Lean's three axioms at most.
tier1_targets+=(SeLe4n.Testing.SecurityTheoremCensus)

# WS-SX SX49 (D76): the kernel's operation guarantees, by name.  A theorem that
# states what a kernel operation guarantees is a claim; that nothing names it
# says it has no root, not that it is dead, so it is rooted here.  Same check as
# the security census: a theorem, listed once, Lean's three axioms at most.
tier1_targets+=(SeLe4n.Testing.KernelGuaranteeCensus)

# WS-SX SX51: every listed claim states its subject.  Each theorem the security
# census, the kernel-guarantee census and the SMP inventories list must mention,
# in its type, the operation or lock its listing or its name says it is about;
# one that does not is in the census's class ledger, which only shrinks.
tier1_targets+=(SeLe4n.Testing.ClaimSubjectCensus)

run_check "BUILD" lake build "${tier1_targets[@]}"

# WS-RR RR5.16: the archive a kernel image links must define every Lean kernel
# entry the HAL declares as `extern "C"`.  Whether an `@[export]` emits a symbol
# is decided by `SeLe4n.lean`'s import closure, and nothing checked that: before
# RR5.15 three of the five state-committing entries lived in staged-only modules
# and the archive carried a single `T lean_*` symbol.  The staged/production
# partition gate reports which modules are staged, not which symbols link; a
# Tier-3 text anchor on an `@[export]` line is satisfied by a module nothing
# imports.  This asks the question of the object code.
#
# The self-test runs first (token-preserving cases on both derivations), since a
# scan that stopped matching would otherwise report PASS on an empty requirement.
run_check "BUILD" "${SCRIPT_DIR}/check_kernel_entry_exports.py" --self-test
run_check "BUILD" "${SCRIPT_DIR}/check_kernel_entry_exports.py"

# The boundary layout test: the compiled Lean's `RegisterFile` and `FpContext`
# place field `i` at scalar offset `8 · i`, where the HAL reads and writes it.
# The proofs pin that declared position `i` is layout word `i` and the HAL
# refuses an object of any other size; neither reaches a same-size permutation
# applied consistently on one side, or a compiler that lays scalar fields out
# other than in declaration order.  `rust/sele4n-lean-boundary` links the host
# archive the build above made (and the test-only probes' library) with the
# toolchain's runtime and executes the layout in both directions.  It needs
# `cargo` as well as `lake`, and fails rather than skips without either.
run_check "BUILD" "${SCRIPT_DIR}/test_lean_boundary_layout.sh"

# WS-SM SM8.B: no live syscall arm may reach a boot-pinned scheduler primitive.
# PR #861 review rounds 10 and 12 found this defect three times, one syscall per
# round — `.tcbResume`, `.send`, `.tcbSetPriority`/`.tcbSetMCPriority` — each
# fixed on discovery, none found by a gate.  Running the check found four more
# (`.schedContextBind`, `.schedContextConfigure`, `.schedContextUnbind`, and the
# retype destroy path) that no review round had reached.
#
# It lives in Tier 1 rather than Tier 0 because round 29 moved detection to
# Lean's elaborated environment: it runs `lake env lean` over a probe, so it
# needs the build above.  That is also why it must come *after* it, and why
# `SeLe4n.Platform.Staged` is among the build's targets — the probe imports
# `SeLe4n` and `SeLe4n.Platform.Staged`, and a staged per-core primitive is
# invisible without the second.
#
# The self-test runs first: it re-walks the pre-SMP operations and fails if the
# gate no longer detects them, so a gate that has lost its reach fails loudly
# instead of passing everything.
run_check "BUILD" "${SCRIPT_DIR}/check_live_arm_per_core_routing.py" --self-test
run_check "BUILD" "${SCRIPT_DIR}/check_live_arm_per_core_routing.py"

# WS-SM SM9.D.7: no live syscall arm may move content its taint classification
# does not admit.  `contentFlowClass` is total on `SyscallId`, which makes a new
# syscall a missing case at elaboration — necessary, and not sufficient: the
# propagation sites are *sub-transitions*, and no type enumerates those.  So the
# classification's completeness is established by reach, exactly as the
# per-core routing gate above establishes its own.
#
# Three properties: an inert arm reaches no content write, a content-moving arm
# reaches one (or delivers through the WS-RA return frame), and the constants
# that write `SystemState.declassificationTaint` are exactly the declared
# propagation surface — the machine-checked form of SM9.D.12's "a frame for
# every non-content transition".
#
# Tier 1 for the same reason as its sibling: detection runs `lake env lean` over
# a probe that imports both roots, so it needs the builds above.  The self-test
# runs first, planting a content channel every inert scheduling arm writes and
# requiring the gate to find it — a gate whose write detector has stopped
# detecting would otherwise report PASS on everything.
run_check "BUILD" "${SCRIPT_DIR}/check_content_flow_coverage.py" --self-test
run_check "BUILD" "${SCRIPT_DIR}/check_content_flow_coverage.py"

finalize_report
