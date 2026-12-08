-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import Lean
import Lean.Compiler.LCNF.ToDecl
import SeLe4n
import SeLe4n.Platform.Staged
import SeLe4n.Platform.Exerciser
import SeLe4n.Testing.CompiledReachAnalysis

/-!
# No compiled kernel entry reaches the specification dispatch

WS-SX SX53.3 part 3.7.2.  The specification dispatchers of the routed
invocations (`dispatchInvocationBy`, `dispatchCopyBy`, `dispatchMintBy`) are
what the compiled arms are proved equal to; a compiled arm never runs one.  A
refusal is answered by a reader of the state, not by running the specification
on a state still held for the refusal (which copies whatever the specification
writes before it refuses).

**The relation checked**: from every `@[export]` and `[init]` declaration of
the project's modules (the C-callable kernel entries and their initialisers),
following the code the compiler compiles, no specification dispatcher is
reached.  The code a constant names is its LCNF body before optimisation
(`Compiler.LCNF.toDecl`, the compiler's own first step, which already puts each
`@[csimp]` replacement in its specification's place); a constant with an
`@[implemented_by]` target is followed to the target only, as the compiler
compiles the target in its place.  Every constant the compiler would inline is
named here before it is inlined, so the walk sees what the optimised code runs.

**Fail closed.**  A project constant whose body the walk cannot read
(`toDecl` refuses it) is a failure, not a leaf.  Only constants with no body to
compile stop the walk: constructors, recursors, inductive types, quotient
primitives, `@[extern]` and `[init]` declarations (`toDecl`'s `.extern`
value), and constants of modules outside the project, which cannot name a
project constant.

**The relation is tested, not the token**: the same walk from a witness
that reaches `dispatchInvocationBy` through an intermediate definition must
find it, and from a witness that does not must not, so the check is seen to
fire on the path it exists to rule out.
-/

namespace SeLe4n.Testing.SpecificationDispatchUnreached

open Lean Elab Command Meta

/-- The specification dispatchers no compiled entry may reach. -/
def specificationDispatchers : Array Name :=
  #[`SeLe4n.Kernel.dispatchInvocationBy, `SeLe4n.Kernel.dispatchCopyBy,
    `SeLe4n.Kernel.dispatchMintBy]

/-- Whether `c` is the project's: defined in a module of the `SeLe4n` package,
or in the module being elaborated. -/
def isProjectConstant (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => (env.header.moduleNames[i.toNat]?.map (·.getRoot == `SeLe4n)).getD true
  | none => env.contains c

/-- Whether `c` has no body for the compiler to compile. -/
def bodiless (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.ctorInfo _) | some (.recInfo _) | some (.inductInfo _) | some (.quotInfo _) => true
  | _ => false

/-- What the walk found: each reached constant with the one it was reached
from, and the constants whose body could not be read. -/
structure Walk where
  parent : Std.HashMap Name Name := {}
  unreadable : Array (Name × String) := #[]

/-- The compiled closure of `roots`: each constant's LCNF body before
optimisation, an `@[implemented_by]` constant's target in its place. -/
def walk (roots : Array Name) : CoreM Walk := do
  let env ← getEnv
  let mut w : Walk := {}
  let mut work : List (Name × Name) := roots.toList.map fun r => (r, r)
  while !work.isEmpty do
    let (c, from_) := work.head!
    work := work.tail!
    if w.parent.contains c then continue
    w := { w with parent := w.parent.insert c from_ }
    if !isProjectConstant env c || bodiless env c then continue
    if let some r := Compiler.getImplementedBy? env c then
      work := (r, c) :: work
      continue
    let r ← tryCatchRuntimeEx
      (Except.ok <$> (Compiler.LCNF.toDecl c).run (phase := .base))
      (fun e => do return Except.error (← e.toMessageData.toString))
    match r with
    | .error msg => w := { w with unreadable := w.unreadable.push (c, msg) }
    | .ok d =>
      match d.value with
      | .code code =>
        work := ((CompiledReachAnalysis.codeConsts code #[]).toList.map (·, c)) ++ work
      | .extern _ => pure ()
  return w

/-- The chain from a root to `n`, root first. -/
partial def pathTo (m : Std.HashMap Name Name) (n : Name) (acc : List Name := []) : List Name :=
  match m.get? n with
  | some p => if p == n then n :: acc else pathTo m p (n :: acc)
  | none => n :: acc

/-- The kernel entries: every `@[export]` and `[init]` declaration (with its
initializer) of the project's imported modules. -/
def entries (env : Environment) : Array Name := Id.run do
  let names := env.header.moduleNames
  let mut out := #[]
  for i in [0:names.size] do
    if names[i]!.getRoot == `SeLe4n then
      out := out ++ CompiledReachAnalysis.envModuleRoots env i
  return out

/-! ### Witnesses -/

open SeLe4n.Kernel SeLe4n.Model in
/-- Reaches the specification dispatch through `witnessHelper`. -/
def witnessHelper (ctx : LabelingContext) (sid : SyscallId) (capAddr : SeLe4n.CPtr) (xc : Nat)
    (layout : SyscallRegisterLayout) (regs : RegisterFile) (tid : SeLe4n.ThreadId)
    (core : Concurrency.CoreId) (cap : Capability) (st : SystemState) :
    Except KernelError (Unit × SystemState) :=
  dispatchInvocationBy ctx sid capAddr xc layout regs tid core cap st

open SeLe4n.Kernel SeLe4n.Model in
def witnessReaches (ctx : LabelingContext) (sid : SyscallId) (capAddr : SeLe4n.CPtr) (xc : Nat)
    (layout : SyscallRegisterLayout) (regs : RegisterFile) (tid : SeLe4n.ThreadId)
    (core : Concurrency.CoreId) (cap : Capability) (st : SystemState) : Bool :=
  match witnessHelper ctx sid capAddr xc layout regs tid core cap st with
  | .ok _ => true
  | .error _ => false

open SeLe4n.Kernel SeLe4n.Model in
/-- Reaches none: the refusal-carrying arm the compiled entry runs. -/
def witnessAvoids (ctx : LabelingContext) (sid : SyscallId) (capAddr : SeLe4n.CPtr) (xc : Nat)
    (layout : SyscallRegisterLayout) (regs : RegisterFile) (tid : SeLe4n.ThreadId)
    (core : Concurrency.CoreId) (cap : Capability) (st : SystemState) : Bool :=
  match dispatchInvocationByR ctx sid capAddr xc layout regs tid core cap st with
  | .ok _ => true
  | .error _ => false

run_cmd Command.liftTermElabM do
  let env ← getEnv
  for d in specificationDispatchers do
    unless env.contains d do
      throwError "specification-dispatch check: `{d}` is not in the environment; the \
        check would pass vacuously."
  let reachedFrom (roots : Array Name) : CoreM (Option Name × Walk) := do
    let w ← walk roots
    return (specificationDispatchers.find? w.parent.contains, w)
  let (hit, _) ← reachedFrom #[`SeLe4n.Testing.SpecificationDispatchUnreached.witnessReaches]
  unless hit.isSome do
    throwError "specification-dispatch check: the witness that reaches \
      `dispatchInvocationBy` through a helper is not found to reach it; a green \
      result would assert nothing."
  let mut failures : Array MessageData := #[]
  let (hit, _) ← reachedFrom #[`SeLe4n.Testing.SpecificationDispatchUnreached.witnessAvoids]
  if let some d := hit then
    failures := failures.push m!"the refusal-carrying arm the compiled entry runs \
      (`dispatchInvocationByR`) reaches `{d}`"
  let roots := entries env
  if roots.isEmpty then
    throwError "specification-dispatch check: no kernel entry was derived; a failed \
      derivation is not an empty one."
  let w ← walk roots
  unless w.parent.contains `SeLe4n.Kernel.dispatchInvocationByR do
    throwError "specification-dispatch check: the kernel entries do not reach the \
      refusal-carrying invocation dispatcher (`dispatchInvocationByR`) the compiled \
      syscall entry runs, so the entries were not derived; a green result would \
      assert nothing."
  for (c, msg) in w.unreadable do
    failures := failures.push m!"the body of `{c}` could not be read ({msg}), \
      reached through {" → ".intercalate ((pathTo w.parent c).map toString)}"
  for d in specificationDispatchers do
    if w.parent.contains d then
      failures := failures.push m!"compiled code reaches the specification dispatch \
        `{d}` through {" → ".intercalate ((pathTo w.parent d).map toString)}"
  unless failures.isEmpty do
    throwError m!"specification-dispatch check: {failures.size} failure(s):\n" ++
      MessageData.joinSep failures.toList "\n"
  logInfo m!"specification-dispatch check: {w.parent.size} constants compiled-reachable \
    from {roots.size} kernel entries, none of them a specification dispatcher"

end SeLe4n.Testing.SpecificationDispatchUnreached
