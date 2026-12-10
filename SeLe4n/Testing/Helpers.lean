-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Model.State

/-!
# S2-I: Shared Test Helpers

Common test assertion helpers extracted from individual test suites to eliminate
duplication. All test suites should import this module rather than defining
private copies of these functions.
-/

open SeLe4n.Model

namespace SeLe4n.Testing

/-- Boolean assertion with labeled pass/fail output.

AN11-E.9 (TST-M09): a runtime guard rejects empty `tag`/`label` strings
to surface mistaken empty-string callers immediately rather than letting
them produce uninterpretable `[]` output.  Existing call sites all pass
non-empty literals, so the guard is a tightening on the test surface
only. -/
def expectCond (tag : String) (label : String) (cond : Bool) : IO Unit := do
  if tag.isEmpty then
    throw <| IO.userError "expectCond: tag must be non-empty (AN11-E.9 / TST-M09)"
  if label.isEmpty then
    throw <| IO.userError "expectCond: label must be non-empty (AN11-E.9 / TST-M09)"
  if cond then
    IO.println s!"{tag} check passed [{label}]"
  else
    throw <| IO.userError s!"{tag} check failed [{label}]"

/-- Assert that a kernel operation returned an error matching `expected`.
    The optional `msgPrefix` parameter supports suite-specific message formatting.

AN11-E.9 (TST-M09): a runtime guard rejects empty `label`/`msgPrefix`
strings.  Same rationale as `expectCond` — surfaces caller mistakes
immediately rather than producing an unhelpful `[]:` message. -/
def expectError
    (label : String)
    (actual : Except KernelError α)
    (expected : KernelError)
    (msgPrefix : String := "check") : IO Unit := do
  if label.isEmpty then
    throw <| IO.userError "expectError: label must be non-empty (AN11-E.9 / TST-M09)"
  if msgPrefix.isEmpty then
    throw <| IO.userError "expectError: msgPrefix must be non-empty (AN11-E.9 / TST-M09)"
  match actual with
  | .ok _ =>
      throw <| IO.userError s!"{label}: expected error {toString expected}, got success"
  | .error err =>
      if err = expected then
        IO.println s!"{msgPrefix} passed [{label}]: {toString err}"
      else
        throw <| IO.userError s!"{label}: expected {toString expected}, got {toString err}"

/-- Assert that a kernel operation returned `.ok` and return the value. -/
def expectOk
    (label : String)
    (actual : Except KernelError α)
    (msgPrefix : String := "check") : IO α :=
  match actual with
  | .ok value => do
      IO.println s!"{msgPrefix} passed [{label}]"
      pure value
  | .error err =>
      throw <| IO.userError s!"{label}: expected success, got {toString err}"

/-- Assert that a kernel operation returned `.ok` with a state pair. -/
def expectOkState
    (label : String)
    (actual : Except KernelError (α × SystemState))
    (msgPrefix : String := "check") : IO (α × SystemState) :=
  match actual with
  | .ok result => do
      IO.println s!"{msgPrefix} passed [{label}]"
      pure result
  | .error err =>
      throw <| IO.userError s!"{label}: expected success, got {toString err}"

/-- Extract the state from a successful kernel operation, discarding the unit value. -/
def runKernelState
    (label : String)
    (actual : Except KernelError (Unit × SystemState)) : IO SystemState :=
  match actual with
  | .ok (_, st) => pure st
  | .error err =>
      throw <| IO.userError s!"{label}: expected success, got {toString err}"

/-! W5-B: Test fixture OID ranges (prevent collisions between suites).
Each test suite reserves a disjoint range of ObjId values to avoid
accidental interference when suites are run independently.

  Suite                    OID Range   Notes
  MainTraceHarness         1-40        threads: 1-5, objects: 6-40
  OperationChainSuite      200-962     chains use 200+, syscall chains 500+, svc lifecycle 960+
  NegativeStateSuite       6-99        overlaps MainTrace (runs independently)
  FrozenOpsSuite           10-11       frozen kernel monad tests
  FrozenStateSuite         1-7         FrozenMap/FrozenSet unit tests
  FreezeProofSuite         1-20        freeze proof verification
  TwoPhaseArchSuite        1-100       builder-to-freeze-to-execution pipeline
  RobinHoodSuite           N/A         uses RHTable keys, not ObjId
  RadixTreeSuite           N/A         uses CNodeRadix keys, not ObjId
  InformationFlowSuite     1-30        info flow policy checks
  TraceSequenceProbe       1-40        mirrors MainTraceHarness
  SmpSchedulerSuite        100-104     WS-SM SM5.K 4-thread/4-core scheduler fixture
  SmpCancellationSuite     710-715     WS-SM SM6.E cancellation-victim fixtures
  SmpCrossCoreCallSuite    300-420     WS-SM SM6.A cross-core call fixtures
  SmpCrossCoreNtfnSuite    300-604     WS-SM SM6.B cross-core notification fixtures
  SmpCrossCoreReplySuite   300-707     WS-SM SM6.C cross-core reply fixtures
  SmpIpcSuite              800-870     WS-SM SM6.F.1 aggregate cross-core IPC fixtures
                                       (ep/reply/thread 810-844, cap transfer 850-856
                                        (distinct caller/server CNodes), live-API
                                        CSpace 860-864, contention 870)
  SmpNotificationSuite     900-926     WS-SM SM6.F.2 aggregate cross-core notification fixtures
  FaultHandlingSuite       1100-1140   WS-RR RR4.26 fault-IPC fixture (root CNode
                                       1100, VSpace root 1101, handler endpoint
                                       1110, threads 1121-1124, reply 1131)
  SmpInformationFlowSuite  1000-1019   WS-SM SM8.A per-core observable-state fixture
                                       (cspace/vspace roots 1000-1001, low/high
                                        endpoints 1002-1003, low/high services
                                        1004-1005, low/high threads 1010-1013,
                                        mid endpoint 1014, probe CNode 1015)

Suites with overlapping ranges run independently and do not share state. -/

/-- **WS-BP BP0.3/BP0.4**: compare a table this suite emits from Lean
definitions against a checked-in fixture **both** sides of a Lean/Rust pair
read.  The Rust side renders the same table from its own definitions and
compares against the same bytes (`include_str!`), so a change on either side
fails on that side and the diff names the line.

One helper for every such table (the return-shape table, the ABI layout, the
boot map), because the comparison is one relation: exact bytes, the whole file,
the live table printed on mismatch so a deliberate change can be regenerated
from the output, and a missing fixture a failure rather than a skip. -/
def checkSharedFixture (title path rustConsumer : String) (lines : List String) :
    IO Unit := do
  IO.println s!"--- {title} (Lean/Rust shared fixture) ---"
  let expected := String.intercalate "\n" lines ++ "\n"
  if !(← System.FilePath.pathExists path) then
    IO.println s!"  FAIL: shared fixture {path} not found"
    throw (IO.userError s!"missing fixture {path}")
  let actual ← IO.FS.readFile path
  if actual == expected then
    IO.println s!"  PASS: the Lean table matches {path}"
    IO.println s!"        ({rustConsumer} asserts the same bytes)"
  else
    IO.println s!"  FAIL: the Lean table differs from {path}"
    IO.println "        the live table is:"
    for l in lines do
      IO.println s!"          {l}"
    IO.println s!"        regenerate BOTH sides deliberately — {rustConsumer}"
    IO.println "        reads the same file."
    throw (IO.userError s!"shared fixture mismatch: {path}")

/-- **`KernelError.kernelErrorAbiBound` as a value the suites read** (their
label loops' ranges): the bound is a `noncomputable` specification constant, so
the suites read it through this function, equal to it
(`kernelErrorAbiBoundRead_eq`). -/
@[inline] def kernelErrorAbiBoundRead (_ : Unit) : Nat := 61

theorem kernelErrorAbiBoundRead_eq :
    kernelErrorAbiBoundRead () = SeLe4n.Model.KernelError.kernelErrorAbiBound := rfl

end SeLe4n.Testing
