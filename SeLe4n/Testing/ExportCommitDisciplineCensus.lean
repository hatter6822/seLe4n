-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/
import Lean.Elab.Command
-- Both roots, for the reason `BootEntryContract` records: `SeLe4n` is the
-- production library — the import closure Lake compiles into `SeLe4n:static`,
-- and therefore the set of modules whose `@[export]` can emit a symbol a kernel
-- image links — and `Platform.Staged` pulls the staged modules in beside it.
-- With `Staged` alone, a seam defined in a module only `SeLe4n.lean` imports
-- would read as absent and this census would pass vacuously about it.
import SeLe4n
import SeLe4n.Platform.Staged
-- WS-ZA ZA5.13: the allocation exerciser's library (`SeLe4nExerciser`),
-- outside `SeLe4n.lean`'s closure so the shipped images do not carry it; its
-- boot entries are symbols of the exerciser images' archive, so they are in this
-- environment beside the production ones.
import SeLe4n.Platform.Exerciser

/-!
# WS-RR RR7.13 — every state-committing `@[export]` is classified

RR7.12 made the syscall seam acquire the footprint `lockSetForSyscall` declares
for the operation it runs.  What keeps that true is not the code that does it —
it is that **the next seam cannot quietly skip it**.

The subject is every `@[export]` declaration whose body can reach a kernel-state
commit, and the question is whether that commit runs inside a lock bracket.  The
answers are two, and both are legitimate:

* **bracketed** — the body reaches `BracketSpec.run` (WS-LS LS2.2), so its
  transition is a `BracketSpec`'s step, which cannot be built without the proof
  that its declared footprint covers the step's writes;
* **unbracketed** — it commits without one, which is *sound* (the SM5.I global
  kernel-entry ticket lock still serialises every commit) but is the state
  RR7.12 exists to shrink.  It is admitted only with a **recorded reason**.

The set of state-committing exports is **derived**, not listed: a new seam that
commits and is not classified fails this module's elaboration, which is the
enumeration-versus-derivation shape the key conventions warn about, applied to
the one place a fine-lock claim can silently stop being true.

## Why the elaborator and not a scanner

This is a question about *which constants a declaration's body reaches*, and
`Expr.getUsedConstants` answers it: by the time a declaration is in the
environment its references are resolved constants, and a constant has one
definition.  A text scanner asking the same question has eleven rounds of
review findings against it in `scripts/check_kernel_entry_exports.py`'s history
— a name is not a definition, an alias is not the callee, a comment is not code.
None of those questions can be asked here.

## What the reachability is, exactly

`reachesConstant` is the transitive closure of `getUsedConstants`, which
**over-approximates**: a body that merely mentions a constant in a branch it
never takes still counts as reaching it.  That is the fail-closed direction for
this census — a seam that mentions `modifyGetKernelState` anywhere must be
classified — and it is *not* the direction that would let an unbracketed commit
pass, since the bracket half is checked the same way and a body that mentions
the bracket without running it would be a lie a reader of the registry could
still catch.  Deciding "the commit is *dominated* by the acquire" is a question
about what a program does, and this file does not ask it: PR #889 rounds 18–21
are four consecutive findings against a hand-written analysis that tried.

The walk is fuel-bounded and reports exhaustion as a violation, so a
pathological constant graph fails the census rather than passing it.
-/

namespace SeLe4n.Testing.ExportCommitDisciplineCensus

open Lean Elab Command

/-- The primitives that install kernel state.  Every one is a write to
`Platform.FFI.kernelStateRef`; a body that can reach any of them commits. -/
def commitPrimitives : List Name :=
  [ `SeLe4n.Platform.FFI.modifyGetKernelState
  , `SeLe4n.Platform.FFI.updateKernelState
  , `SeLe4n.Platform.FFI.initialiseKernelState ]

/-- The bracket forms a committing body may run its transition inside.

`Concurrency.BracketSpec.run` is the bracket record's executed path (WS-LS
LS2.2): a seam that reaches it runs a `BracketSpec`, which cannot be built
without the proof that its declared footprint covers its step's writes, so the
type answers "is a footprint declared" and "is it proved to cover" by
construction — the three per-core scheduler entries reach it through
`timerTickBracket` / `rescheduleBracket` and the syscall seam through
`syscallDispatchBracket` (WS-LS LS2.4).  It is the only form: the two word-level
brackets the syscall seams ran until LS2.4 (`runUnderDeclaredLockSet`, RR7.12's
revalidated bracket over `Concurrency.runBracketed`, and SM3's plain
`Concurrency.withLockSet`) are deleted there, so a seam that reaches
`withLockSet` is not bracketed — it writes lock words the proofs no longer
read. -/
def bracketForms : List Name :=
  [ `SeLe4n.Kernel.Concurrency.BracketSpec.run ]

/-- The ghost lock table's operations.  **No state-committing export may reach
any of them** (WS-LS LS2.2): the ghost bracket `BracketSpec.runGhost` and the
table's per-key and fold operations exist for the proofs, and a seam that ran
one would be writing a lock trace the compiled kernel has no words for.  The
census refuses a committing body that reaches one, whatever its recorded
discipline, so the day a seam is pointed at `runGhost` is a build failure. -/
def ghostForms : List Name :=
  [ `SeLe4n.Kernel.Concurrency.BracketSpec.runGhost
  , `SeLe4n.Kernel.Concurrency.withLockSet
  , `SeLe4n.Kernel.Concurrency.LockState.bracket
  , `SeLe4n.Kernel.Concurrency.LockState.bracketDeclared
  , `SeLe4n.Kernel.Concurrency.LockState.acquire
  , `SeLe4n.Kernel.Concurrency.LockState.release
  , `SeLe4n.Kernel.Concurrency.LockState.cancel
  , `SeLe4n.Kernel.Concurrency.LockState.acquireAll
  , `SeLe4n.Kernel.Concurrency.LockState.releaseAll
  , `SeLe4n.Kernel.Concurrency.LockState.cancelAll
  , `SeLe4n.Kernel.Concurrency.LockState.unwindAll ]

/-- How an exported seam commits. -/
inductive CommitDiscipline where
  /-- Its transition runs inside a declared per-object footprint. -/
  | bracketed
  /-- It commits under the SM5.I global kernel-entry lock alone.  Sound, and the
  state RR7.12 exists to shrink — admitted only with a reason recorded here. -/
  | unbracketed (reason : String)
  deriving Inhabited

/-- `true` for a constant this project defines — including the compiler's
auxiliaries (`…match_1`, `…proof_2`) and private declarations, whose mangled
names keep the `SeLe4n` components.

The walk below descends only into these.  A Lean-core or `Std` constant cannot
call back into `SeLe4n`, and where a project body hands a project function to a
core combinator that function is in the *caller's* `getUsedConstants` already —
so confining the descent loses no reachability while keeping the walk over this
kernel's constant graph rather than over the whole toolchain's. -/
def isProjectConstant (n : Name) : Bool :=
  n.components.any (· == `SeLe4n)

/-- `true` when `n`'s body can reach any of `targets`, following project
constants transitively.

Fuel-bounded, and an exhausted walk answers **`true`**: this predicate decides
"must be classified" and "claims a bracket", and in both the conservative answer
is the one that makes the census demand more rather than less.  The fuel counts
the constants the walk *expands* — a project constant seen for the first time —
not every reference it pops: a reference to a constant already expanded, or to a
core one, costs nothing, so the bound is on the closure's size rather than on its
edge count.  The bound is far above the closure of any seam in this tree
(measured at about nine thousand for the syscall entry), so exhaustion means the
graph changed shape and the census should be looked at. -/
partial def reachesAny (env : Environment) (targets : List Name) (n : Name) : Bool :=
  go [n] {} 200000
where
  go (worklist : List Name) (seen : NameSet) (fuel : Nat) : Bool :=
    match fuel, worklist with
    | 0, _ => true            -- fail closed: an exhausted walk answers "reaches"
    | _, [] => false
    | fuel' + 1, c :: rest =>
      if targets.contains c then true
      else if seen.contains c || !isProjectConstant c then go rest seen (fuel' + 1)
      else
        let seen := seen.insert c
        match (env.find? c).bind (·.value? (allowOpaque := true)) with
        | none => go rest seen fuel'
        | some v => go (v.getUsedConstants.toList ++ rest) seen fuel'

/-- `true` when `n` can reach a kernel-state commit. -/
def commitsState (env : Environment) (n : Name) : Bool :=
  reachesAny env commitPrimitives n

/-- `true` when `n` can reach a lock bracket. -/
def runsBracketed (env : Environment) (n : Name) : Bool :=
  reachesAny env bracketForms n

/-- `true` when `n` can reach the ghost lock table (WS-LS LS2.2). -/
def runsGhost (env : Environment) (n : Name) : Bool :=
  reachesAny env ghostForms n

/-- Why `n`'s recorded discipline does not match what its body reaches; `[]`
when it does.

Both directions.  A `bracketed` claim that the body cannot substantiate is the
dangerous one — a reader of the registry would take the seam for covered.  An
`unbracketed` record on a body that *has* since been bracketed is the harmless
one, and is still a failure: the registry is the project's statement of how much
of the kernel is covered, and an out-of-date one understates progress as
silently as it overstates it. -/
def disciplineViolations (env : Environment) (n : Name) (declared : CommitDiscipline) :
    List String :=
  (if runsGhost env n then
    [s!"`{n}` commits kernel state and its body reaches the ghost lock table \
        (`BracketSpec.runGhost` or a `LockState` operation); the ghost bracket is the \
        proofs' alone — a seam runs `BracketSpec.run`"]
   else []) ++
  match declared with
  | .bracketed =>
      if runsBracketed env n then []
      else [s!"`{n}` is recorded as running inside a lock bracket, and its body does not \
              reach `BracketSpec.run`"]
  | .unbracketed reason =>
      if reason.isEmpty then
        [s!"`{n}` is recorded as committing unbracketed with an empty reason; an unbracketed \
            commit is admitted only with one"]
      else if runsBracketed env n then
        [s!"`{n}` is recorded as committing unbracketed, and its body now reaches a lock \
            bracket — the record understates what the kernel covers and must be updated"]
      else []

/-! ## The registry

One entry per state-committing `@[export]`.  The **set** is derived from the
environment and reconciled against this list in both directions below, so a new
committing seam is a failure here on the day it is written — not a silent
addition to the unbracketed majority. -/

/-- Every state-committing `@[export]` of this kernel, with how it commits.

**Five of eleven bracket** since WS-ZA ZA6.32 added the interrupt entry (four of
ten from WS-ZA ZA6.10's retirement of the raw suspend seam until then): the
syscall seam, the three per-core scheduler entries and the interrupt entry.
The six that do not are the two fault-delivery seams, the FP/SIMD access and
the three boot installs, and each names why, so this list is the project's honest
statement of how much of the kernel the fine-lock discipline actually covers —
the figure a release claim has to quote. -/
def commitDisciplineRegistry : List (Name × CommitDiscipline) :=
  [ -- WS-RR RR7.12: the ABI seam, revalidated.  Bracketed for the eight
    -- declared arms and falling back — bit-identically — for the rest.
    (`SeLe4n.Kernel.syscallDispatchCrossCoreEntry, .bracketed)
    -- WS-RR RR7.39: the three per-core scheduler entries.  They commit run-queue
    -- and replenish-queue state, which lives in the `LockKey` domain rather
    -- than the object-lock domain a `LockSet` names — so RR7.39 gave that domain
    -- a runtime and an instance of the shared bracket, and WS-LS LS2.2 made each
    -- a `BracketSpec` (`timerTickBracket`, `rescheduleBracket`) whose proof
    -- field is the footprint's coverage; the entries run `BracketSpec.run`.
  , (`SeLe4n.Kernel.perCoreTimerTickEntry, .bracketed)
  , (`SeLe4n.Kernel.perCoreRescheduleEntry, .bracketed)
    -- Bring-up *is* the reschedule entry (`secondaryKernelMain_eq_perCoreRescheduleEntry`,
    -- by `rfl`), so it acquires the same footprint by construction rather than by
    -- a second declaration.
  , (`SeLe4n.Kernel.secondaryKernelMain, .bracketed)
    -- WS-ZA ZA6.32: the device-interrupt entry, seL4's `handleInterrupt`.  Its
    -- `BracketSpec` (`interruptBracket`) declares the bound-aware signal's
    -- footprint and the executing core's run queue, and the entry runs
    -- `BracketSpec.run`.
  , (`SeLe4n.Kernel.interruptEntry, .bracketed)
    -- The two fault-delivery entries.  A fault is not a syscall, so
    -- `lockSetForSyscall` has no arm for it; its footprint is the `.call`
    -- chain's plus the faulting thread's TCB, and declaring that is WS-RR RR4's
    -- surface extended rather than an existing arm reused.
  , (`SeLe4n.Kernel.faultEntry,
      .unbracketed "fault delivery: a fault is not a syscall, so `lockSetForSyscall` \
        declares no footprint for it; the delivery composes the `.call` chain, whose \
        footprint would have to be resolved from the fault rather than from a decode")
  , (`SeLe4n.Kernel.unknownSyscallEntry,
      .unbracketed "fault delivery: an unknown syscall number is delivered through the \
        same entry, with the same missing declaration")
    -- WS-BP BP7.9: the lazy FP/SIMD switch.  It writes one TCB's saved FP
    -- context and one core's owner slot, which is machine state, not a lock-set
    -- member; like the fault entries it is not a syscall, so no footprint exists.
  , (`SeLe4n.Kernel.fpAccessEntry,
      .unbracketed "FP/SIMD access: EC 0x07 is not a syscall, so `lockSetForSyscall` \
        declares no footprint for it; the switch writes the previous owner's saved \
        FP context and the core's `MachineState.fpOwner` slot, the latter per-core \
        machine state no `LockId` names")
    -- WS-BP BP4.1: the hardware boot entry.  It installs the whole kernel state
    -- once, before any core can enter the kernel, so there is no concurrent
    -- committer for a lock to exclude — which is an ordering fact the HAL
    -- establishes (WS-BP BP4.2: the install runs before the secondaries are
    -- released), not a footprint a lock set could state.
  , (`SeLe4n.Platform.RPi5.kernelMain,
      .unbracketed "boot install: `lean_kernel_main` writes the kernel state and the \
        labeling context once, on the boot core, before any secondary is released \
        (WS-BP BP4.2), so no other committer exists; it replaces the state wholesale \
        rather than committing a transition a footprint could describe")
    -- WS-BP BP8.1: the QEMU `virt` image's boot entry — the same install on
    -- another board, and the same ordering fact: the HAL calls exactly one of
    -- the two entries, the one its `board_qemu_virt` feature selects.
  , (`SeLe4n.Platform.QemuVirt.kernelMain,
      .unbracketed "boot install: `lean_kernel_main_qemu_virt` is `lean_kernel_main` \
        on the QEMU `virt` board — it installs the kernel state once, on the boot core, \
        before any secondary is released, so no other committer exists")
    -- WS-ZA ZA5.13: the allocation exerciser's `virt` image boots its own
    -- labeling through a third entry; the HAL calls it in place of the shipped
    -- `virt` entry only when `smp_exercisers` is built in.
  , (`SeLe4n.Platform.QemuVirt.exerciserKernelMain,
      .unbracketed "boot install: `lean_kernel_main_qemu_virt_exerciser` is the QEMU \
        `virt` install under the exerciser's labeling — it installs the kernel state once, \
        on the boot core, before any secondary is released, so no other committer exists")
    -- WS-RB RB3: the Raspberry Pi 5 exerciser image's entry, in place of the
    -- shipped `lean_kernel_main` when `smp_exercisers` is built in.
  , (`SeLe4n.Platform.RPi5.exerciserKernelMain,
      .unbracketed "boot install: `lean_kernel_main_rpi5_exerciser` is the Raspberry Pi 5 \
        install under the exerciser's deployment and labeling — it installs the kernel state \
        once, on the boot core, before any secondary is released, so no other committer \
        exists") ]

/-- The seams that commit and are recorded as bracketed. -/
def bracketedSeams : List Name :=
  commitDisciplineRegistry.filterMap
    (fun (n, d) => match d with | .bracketed => some n | .unbracketed _ => none)

/-- Where the derived set of state-committing exports and the registry disagree;
`[]` when they are the same set.

**Both directions, and both matter.**  An *unrecorded* seam is the dangerous one:
a new `@[export]` that commits kernel state and is nowhere in the registry has
silently joined the unbracketed majority, which is exactly how a fine-lock claim
stops being true without anyone editing it.  A *stale* entry is the other: the
registry is what the project's coverage figure is read off, so an entry naming a
declaration that no longer commits — or no longer exports — overstates it.

Pure, over two lists, so the reconciliation is self-tested on synthetic inputs
below.  The derived half cannot be exercised in place: planting a committing
`@[export]` to test the census would emit a real symbol into the kernel's
archive. -/
def reconciliationViolations (derived recorded : List Name) : List String :=
  let unrecorded := derived.filter (fun n => !recorded.contains n)
  let stale := recorded.filter (fun n => !derived.contains n)
  (if unrecorded.isEmpty then [] else
    [s!"{unrecorded.length} state-committing `@[export]` declaration(s) are not classified \
        ({unrecorded}).  Every seam that commits kernel state either runs inside a lock \
        bracket or is recorded with the reason it does not"]) ++
  (if stale.isEmpty then [] else
    [s!"{stale.length} registry entr(ies) name declarations that are not state-committing \
        exports of this environment ({stale}) — the registry is what the coverage claim is \
        read off, so a stale entry overstates it"])

/-! ## Witnesses

The census is only as good as its ability to *refuse*, and a census that
accepted everything would read exactly like a passing one.  These are ordinary
private declarations — **not** exported, so they add no symbol and enter no
derived set — held against the same predicate the registry entries are.

Each plants the shape the plan names: a body that commits with no bracket at
all, one that commits through a helper (so the walk must be transitive rather
than one level deep), and one that commits nothing. -/

/-- Commits inside a bracket record (WS-LS LS2.2's executed form). -/
private def censusWitnessSpec : SeLe4n.Kernel.Concurrency.BracketSpec Unit where
  declared := fun _ => none
  step := fun s => ((), s)
  inv := fun _ => True
  covers := fun _ _ _ h => nomatch h

private def censusWitnessBracketedSpec : BaseIO Unit := do
  let _ ← SeLe4n.Platform.FFI.modifyGetKernelState (fun st =>
    let (v, st') := censusWitnessSpec.run st
    (v, st'))
  pure ()

/-- **The ghost commit this gate refuses** (WS-LS LS2.2): a state-committing
body that runs the proven bracket, writing a lock trace the kernel has no
words for.  Held against `ghostForms` whatever discipline is recorded. -/
private def censusWitnessGhostCommit : BaseIO Unit := do
  let _ ← SeLe4n.Platform.FFI.modifyGetKernelState (fun st =>
    let (v, s') := censusWitnessSpec.runGhost SeLe4n.Kernel.Concurrency.bootCoreId
      ⟨st, SeLe4n.Kernel.Concurrency.LockState.unheld⟩
    (v, s'.kernel))
  pure ()

/-- **The bare commit the plan asks this gate to catch**: a state-committing
body with no bracket anywhere in it. -/
private def censusWitnessBareCommit : BaseIO Unit := do
  let _ ← SeLe4n.Platform.FFI.modifyGetKernelState (fun st => ((), st))
  pure ()

/-- Commits through a helper, so a one-level `getUsedConstants` check would miss
it and the transitive walk must not. -/
private def censusWitnessCommitHelper (st : SeLe4n.Model.SystemState) : BaseIO Unit :=
  SeLe4n.Platform.FFI.initialiseKernelState st

private def censusWitnessIndirectCommit : BaseIO Unit :=
  censusWitnessCommitHelper default

/-- Commits nothing: reads the state and returns. -/
private def censusWitnessNoCommit : BaseIO Unit := do
  let _ ← SeLe4n.Platform.FFI.getKernelState
  pure ()

/-! ## Every export returns `BaseIO` of `Unit` or of a C scalar

Post-BP4.5 ABI audit.  The C a Lean `@[export]` compiles to is decided by its
type, and the HAL declares each one against that C.  Lean 4.28 passes no world
argument and wraps no `IO` result: a `BaseIO α` export returns `α`'s own C
representation — a `uint*_t` for a fixed-width scalar, `lean_object*` for
anything boxed.  `scripts/check_kernel_entry_exports.py` holds every HAL
declaration to the generated prototype, and for a `lean_object*` return it
requires the `lean_runtime::LeanBaseIoUnit` wrapper, whose discharge accepts
exactly `lean_box(0)`.  That is sound only if a boxed export result is always
`Unit`, which is a fact about **types**, so the environment decides it here: an
export's telescoped result must be `BaseIO α` with `α` one of `Unit`, `Bool`,
`UInt8`, `UInt16`, `UInt32`, `UInt64` or `USize`, or that scalar bare for a
pure export (`lean_classify_synchronous_exception`).  An `IO` export and a boxed
result are refused rather than read — the spelling is this
project's to choose, so a canonical one is required (round 16's exit). -/

/-- The result types an export may return inside `BaseIO`. -/
def exportResultTypes : List Name :=
  [``Unit, ``Bool, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize]

/-- `none` when `ty`'s telescoped result is `BaseIO α` with `α` in
`exportResultTypes`; otherwise the reason it is not. -/
def exportResultViolation (n : Name) (ty : Expr) : MetaM (Option String) :=
  -- `forallTelescope`, **not** the reducing form: `BaseIO α` unfolds to
  -- `EStateM`, which is itself a function type, so a reducing telescope walks
  -- into the world argument Lean 4.28 no longer passes and never sees `BaseIO`.
  -- The spelling is required to be canonical, so no alias needs unfolding.
  Meta.forallTelescope ty fun _ body => do
    let body ← instantiateMVars body
    let admissible (t : Expr) : Bool :=
      match t with
      | .const a _ => exportResultTypes.contains a
      | _ => false
    match body with
    | .app (.const ``BaseIO _) α =>
        if admissible α then pure none
        else pure (some s!"`{n}` returns `BaseIO {α}`, which crosses the C boundary as a \
          boxed object the HAL cannot discharge; an export returns `BaseIO` of one of \
          {exportResultTypes}")
    | .const a _ =>
        -- A pure export returns its value unwrapped; a C scalar is admissible
        -- (`lean_classify_synchronous_exception` is one), `Unit` pointless.
        if a != ``Unit && exportResultTypes.contains a then pure none
        else pure (some s!"`{n}` is a pure export returning `{a}`, which is not a C scalar")
    | _ => pure (some s!"`{n}`'s result type `{body}` is neither `BaseIO α` nor a C scalar; \
        every `@[export]` of this kernel returns `Unit` or a C scalar, inside `BaseIO` or \
        bare")

private def exportResultWitnessUnit (_x : UInt64) : BaseIO Unit := pure ()
private def exportResultWitnessScalar (x : UInt64) : BaseIO UInt64 := pure x
private def exportResultWitnessBoxed (_x : UInt64) : BaseIO Nat := pure 0
private def exportResultWitnessPure (x : UInt64) : UInt64 := x
private def exportResultWitnessPureBoxed (_x : UInt64) : Nat := 0
private def exportResultWitnessIO (_x : UInt64) : IO Unit := pure ()

run_cmd Command.liftTermElabM do
  let env ← getEnv
  -- The environment is the production one; a seam defined in a module only
  -- `SeLe4n.lean` imports must be visible here or the census would be silent
  -- about exactly the declarations that link.
  unless env.header.moduleNames.contains `SeLe4n do
    throwError "export-commit census: the production library root `SeLe4n` is not in this \
      environment, so a seam defined in a module only it imports would read as absent"
  -- The subjects exist: a census whose commit primitives or bracket forms had
  -- been renamed would classify everything as non-committing and pass.
  for n in commitPrimitives ++ bracketForms ++ ghostForms do
    unless (env.find? n).isSome do
      throwError "export-commit census: `{n}` is not a declaration of this environment, so \
        the property this census decides does not exist"
  -- Witnesses, both directions.
  unless commitsState env ``censusWitnessBareCommit do
    throwError "export-commit census: the bare-commit witness is not seen to commit"
  unless commitsState env ``censusWitnessIndirectCommit do
    throwError "export-commit census: a commit reached through a helper is not seen — the \
      walk is not transitive"
  if commitsState env ``censusWitnessNoCommit then
    throwError "export-commit census: a body that only reads the state is seen to commit"
  unless (disciplineViolations env ``censusWitnessBracketedSpec .bracketed).isEmpty do
    throwError "export-commit census: a body running `BracketSpec.run` was refused as bracketed"
  -- WS-LS LS2.2, the relation broken: the same record run on the ghost path
  -- is refused under every discipline, and a body that never touches the
  -- table is not.
  if (disciplineViolations env ``censusWitnessGhostCommit .bracketed).isEmpty then
    throwError "export-commit census: a commit through `BracketSpec.runGhost` was ACCEPTED \
      — the ghost bracket is the proofs' alone, and the gate does not refuse it"
  if (disciplineViolations env ``censusWitnessGhostCommit (.unbracketed "recorded")).isEmpty then
    throwError "export-commit census: a commit through `BracketSpec.runGhost` was accepted \
      under an unbracketed record"
  if runsGhost env ``censusWitnessBracketedSpec then
    throwError "export-commit census: `BracketSpec.run` is seen to reach the ghost table"
  if runsGhost env ``censusWitnessBareCommit then
    throwError "export-commit census: a bare commit is seen to reach the ghost table"
  if (disciplineViolations env ``censusWitnessBareCommit .bracketed).isEmpty then
    throwError "export-commit census: a BARE COMMIT was accepted as bracketed — the gate \
      does not detect the shape it exists for"
  unless (disciplineViolations env ``censusWitnessBareCommit (.unbracketed "recorded")).isEmpty do
    throwError "export-commit census: a bare commit was refused even with a recorded reason"
  if (disciplineViolations env ``censusWitnessBareCommit (.unbracketed "")).isEmpty then
    throwError "export-commit census: an unbracketed record with an empty reason was accepted"
  if (disciplineViolations env ``censusWitnessBracketedSpec (.unbracketed "stale")).isEmpty then
    throwError "export-commit census: a bracketed body recorded as unbracketed was accepted — \
      the registry may understate coverage silently"
  -- The derived-set reconciliation, on synthetic inputs.  Planting a committing
  -- `@[export]` to exercise it in place would emit a real symbol into the
  -- kernel's archive, so the reconciliation is a pure function and this is its
  -- self-test: an unrecorded seam is caught, a stale entry is caught, and the
  -- agreeing case is not.
  unless (reconciliationViolations [`a, `b] [`a, `b]).isEmpty do
    throwError "export-commit census: agreeing derived/registry sets were reported as \
      disagreeing"
  if (reconciliationViolations [`a, `b] [`a]).isEmpty then
    throwError "export-commit census: an UNRECORDED state-committing export was accepted — \
      the shape this gate exists to catch"
  if (reconciliationViolations [`a] [`a, `b]).isEmpty then
    throwError "export-commit census: a stale registry entry was accepted"
  unless (reconciliationViolations [] []).isEmpty do
    throwError "export-commit census: two empty sets were reported as disagreeing"
  -- The census.  The set is derived; the registry is reconciled against it in
  -- both directions.
  let derived : List Name :=
    env.constants.toList.foldl
      (fun acc (n, _) =>
        if isProjectConstant n && (getExportNameFor? env n).isSome && commitsState env n
        then n :: acc else acc) []
  let recorded : List Name := commitDisciplineRegistry.map (·.1)
  let mismatches := reconciliationViolations derived recorded
  unless mismatches.isEmpty do
    throwError "export-commit census: {mismatches}"
  for (n, d) in commitDisciplineRegistry do
    let violations := disciplineViolations env n d
    unless violations.isEmpty do
      throwError "export-commit census: {violations}"
  -- Post-BP4.5 ABI audit: every export returns `Unit` or a C scalar.
  let typeOf (n : Name) : MetaM Expr := do
    match env.find? n with
    | some info => pure info.type
    | none => throwError "export-result census: `{n}` is not in the environment"
  for n in [``exportResultWitnessUnit, ``exportResultWitnessScalar, ``exportResultWitnessPure] do
    if let some why ← exportResultViolation n (← typeOf n) then
      throwError "export-result census: an admissible witness was refused: {why}"
  for n in [``exportResultWitnessBoxed, ``exportResultWitnessPureBoxed, ``exportResultWitnessIO] do
    if (← exportResultViolation n (← typeOf n)).isNone then
      throwError "export-result census: `{n}` was accepted — the check does not refuse the \
        shape it exists for"
  let mut checked := 0
  for (n, info) in env.constants.toList do
    if isProjectConstant n && (getExportNameFor? env n).isSome then
      checked := checked + 1
      if let some why ← exportResultViolation n info.type then
        throwError "export-result census: {why}"
  if checked == 0 then
    throwError "export-result census: no project `@[export]` was found, so the check \
      decided nothing"
  logInfo m!"export-result census: {checked} project `@[export]`s, each returning `Unit` \
    or a C scalar"
  logInfo m!"export-commit census: {derived.length} state-committing `@[export]` seams, \
    {bracketedSeams.length} of them bracketed ({bracketedSeams}); the rest are recorded \
    unbracketed with reasons"

end SeLe4n.Testing.ExportCommitDisciplineCensus
