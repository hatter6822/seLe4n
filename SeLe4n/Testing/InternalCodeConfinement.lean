-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import Lean
import SeLe4n
import SeLe4n.Testing.DeclarationKind

/-!
# The internal codes are confined to the delete arms

WS-SX SX53.3 part 2 (D95).  A syscall arm answers one of the two internal
codes (`KernelError.isInternal`: `preempted`, `deleteStuck`) only from the
delete loop: the delete, the revoke, the IRQ handler clear and the space
change, at the loop's preemption and stuck exits.  The fact is checked over
the code, not proved: a proof would need an error lemma for every arm and
everything it calls, and the seam answers any internal code safely by its
discriminant whatever arm it came from (D95 says why).

`#assert_internal_codes_confined` reads the environment and fails the build
unless:

1. **Outside the delete runs, no arm can make an internal code.**  From the
   entries, the constants each definition names in term position (binder types
   skipped, a `@[csimp]` or `@[implemented_by]` replacement followed beside the
   body) are followed transitively, stopping at the delete runs, at a
   definition whose result type holds no `KernelError` (it can hand no error
   on), and at a definition a listed theorem proves never answers an internal
   code.  The closure must name no internal constructor, no decode that makes
   an error from a number (one that names an internal constructor is found
   the same way), and neither of the delete loop's internal exits.
2. **A delete run reaches the internal codes only through the loop's
   exits.**  Every occurrence of an exit in a run's body is the preemption or
   stuck continuation of the loop, and the run's closure, stopping at the
   exits, names no internal constructor and no decode.
3. **Only the delete arms call a delete run.**  Every definition the entries
   reach that names a run names it only inside an arm of a match on the
   syscall, and each such arm's syscall is one of the listed delete arms;
   every listed arm is found.
4. **Each stopping theorem says what it is trusted for**: its statement is
   `(f …).isInternal = false` for the definition `f` the walk stops at.

Everything the walk cannot classify is followed, so the check over-approximates
and fails closed.
-/

namespace SeLe4n.Testing.InternalCodeConfinement

open Lean Elab Command Meta

/-- The constants a term names in term position: binder types are skipped,
so a match's patterns, which sit in its alternatives' types, are not read. -/
partial def termConsts (e : Expr) (acc : Array Name := #[]) : Array Name :=
  match e with
  | .const n _ => acc.push n
  | .app f a => termConsts a (termConsts f acc)
  | .lam _ _ b _ => termConsts b acc
  | .forallE _ _ b _ => termConsts b acc
  | .letE _ _ v b _ => termConsts b (termConsts v acc)
  | .mdata _ b => termConsts b acc
  | .proj _ _ b => termConsts b acc
  | _ => acc

/-- A definition's body, `none` for anything else: whether it carries one is
`bodyBearing`'s answer. -/
def bodyOf? (env : Environment) (n : Name) : Option Expr :=
  if DeclarationKind.bodyBearingName env n then (env.find? n).bind (·.value? (allowOpaque := true)) else none

/-- What a definition names: its body's term constants and the replacements
the compiler runs in its place. -/
def edges (env : Environment) (n : Name) : Array Name := Id.run do
  let mut out := (bodyOf? env n).map (termConsts ·) |>.getD #[]
  if let some r := (Compiler.CSimp.ext.getState env).map.find? n then out := out.push r
  if let some r := Compiler.getImplementedBy? env n then out := out.push r
  out

/-- The type constants one type constant is built from: an inductive's
constructors' types, a definition's body.  An axiom or an opaque constant is
built from nothing the walk can read, so it is reported as `none`. -/
def typeParts (env : Environment) (n : Name) : Option (Array Name) := do
  let ci ← env.find? n
  if let some i := isInductiveCore? env n then
    return i.ctors.foldl (init := #[]) fun acc c =>
      match env.find? c with
      | some cc => acc ++ cc.type.getUsedConstants
      | none => acc
  if ci.isCtor then return ci.type.getUsedConstants
  -- a definition's body (`bodyBearing`); an opaque constant's is hidden, so
  -- `value?` answers `none` for it
  if DeclarationKind.bodyBearing ci then return (← ci.value?).getUsedConstants
  if ci.isAxiom then none
  -- a theorem, a recursor or a quotient primitive holds no value of the type
  return #[]

/-- **Whether a value of a type built from `starts` can hold a `target`**:
`target` is reachable through the types' parts.  A constant whose parts cannot
be read counts as holding one.  A complete search that finds none clears every
constant it visited (none of them reaches `target`); one that finds it marks
only its start. -/
def holdsFrom (env : Environment) (target : Name) (starts : Array Name) :
    StateM (Std.HashMap Name Bool) Bool := do
  let cache ← get
  let mut seen : Std.HashSet Name := {}
  let mut work := starts
  let mut found := false
  while !work.isEmpty && !found do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n == target then found := true; break
    match cache.get? n with
    | some true => found := true
    | some false => pure ()
    | none =>
      match typeParts env n with
      | none => found := true
      | some ps => work := work ++ ps
  if !found then
    modify fun c => seen.fold (init := c) fun c n => c.insert n false
  return found

/-- **Whether a definition can hand on a `target`**: its result type, past
every argument, can hold one.  A result that is a sort holds none; one with a
bound variable in it (a result whose type an argument chooses) is assumed to. -/
def resultHolds (env : Environment) (target : Name) (n : Name) :
    StateM (Std.HashMap Name Bool) Bool := do
  match env.find? n with
  | none => return true
  | some ci =>
    let r := ci.type.getForallBody
    if r.isSort then return false
    if r.hasLooseBVars then return true
    holdsFrom env target r.getUsedConstants

/-- **The walk**: every constant the roots name, each with the constant it was
first reached from, not going past a constant `stop` names nor a definition
that can hand on no `target`. -/
def walk (env : Environment) (target : Name) (roots : Array Name) (stop : Name → Bool) :
    StateM (Std.HashMap Name Bool) (Std.HashMap Name Name) := do
  let mut seen : Std.HashMap Name Name := {}
  for r in roots do seen := seen.insert r r
  let mut work := roots
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if stop n then continue
    if !(← resultHolds env target n) then continue
    for m in edges env n do
      if !seen.contains m then
        seen := seen.insert m n
        work := work.push m
  return seen

/-- The way the walk reached `n`, from its root. -/
partial def pathTo (seen : Std.HashMap Name Name) (n : Name) (acc : List Name := []) :
    List Name :=
  match seen.get? n with
  | some p => if p == n || acc.length > 64 then n :: acc else pathTo seen p (n :: acc)
  | none => n :: acc

/-- **The exits named anywhere but as the loop's own continuations**: an exit
`(c, i)` may stand only as argument `i` of a loop's application. -/
partial def strayExits (exits : Array (Name × Nat)) (loops : Array Name) (e : Expr)
    (acc : Array Name := #[]) : Array Name :=
  match e with
  | .const n _ => if exits.any (·.1 == n) then acc.push n else acc
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let atLoop := match f with
      | .const h _ => loops.contains h
      | _ => false
    let acc := strayExits exits loops f acc
    (List.range args.size).foldl (init := acc) fun acc i =>
      let a := args[i]!
      match a with
      | .const n _ =>
        if atLoop && exits.any (fun (c, p) => c == n && p == i) then acc
        else strayExits exits loops a acc
      | _ => strayExits exits loops a acc
  | .lam _ d b _ => strayExits exits loops b (strayExits exits loops d acc)
  | .forallE _ d b _ => strayExits exits loops b (strayExits exits loops d acc)
  | .letE _ t v b _ =>
    strayExits exits loops b (strayExits exits loops v (strayExits exits loops t acc))
  | .mdata _ b => strayExits exits loops b acc
  | .proj _ _ b => strayExits exits loops b acc
  | _ => acc

/-- Peel `k` binders off a type, keeping their bodies' bound variables loose. -/
def peel : Nat → Expr → Expr
  | k + 1, .forallE _ _ b _ => peel k b
  | _, e => e

/-- **The patterns of each alternative of a matcher**: read off the matcher's
type, where alternative `k`'s binder type ends in the motive applied to its
patterns. -/
def altPatterns (env : Environment) (matcher : Name) (info : Match.MatcherInfo) :
    Array (Array Expr) := Id.run do
  let some ci := env.find? matcher | return #[]
  let mut t := peel (info.numParams + 1 + info.numDiscrs) ci.type
  let mut out := #[]
  for _ in [0:info.numAlts] do
    match t with
    | .forallE _ d b _ =>
      out := out.push d.getForallBody.getAppArgs
      t := b
    | _ => out := out.push #[]
  out

/-- Whether `e` is a constructor of the inductive `ty`. -/
def isCtorOf (env : Environment) (ty : Name) (e : Expr) : Bool :=
  match e with
  | .const c _ => (isInductiveCore? env ty).any (·.ctors.contains c)
  | _ => false

/-- What the arm scan finds: each place a run is named outside a delete arm,
and the syscall of each arm that names one. -/
structure ArmScan where
  stray : Array String := #[]
  arms : Array Name := #[]

/-- **Where a definition names a run**: inside an alternative of a match on a
`sidType` value, recorded with that alternative's constructor, or anywhere
else, recorded as stray (an alternative with no constructor pattern, a
wildcard, included). -/
partial def armScan (env : Environment) (runs : Array Name) (sidType : Name) (e : Expr) :
    StateM ArmScan Unit := do
  match e with
  | .const n _ =>
    if runs.contains n then modify fun s => { s with stray := s.stray.push s!"{n} outside any arm" }
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let mInfo := match f with
      | .const h _ => (Match.Extension.getMatcherInfo? env h).map (h, ·)
      | _ => none
    match mInfo with
    | some (h, info) =>
      let pats := altPatterns env h info
      let pos? := (List.range info.numDiscrs).find? fun i =>
        pats.any fun ps => (ps[i]?).any (isCtorOf env sidType)
      match pos? with
      | some pos =>
        let altStart := info.numParams + 1 + info.numDiscrs
        for i in [0:args.size] do
          let a := args[i]!
          if altStart ≤ i && i < altStart + info.numAlts then
            if (termConsts a).any runs.contains then
              match (pats[i - altStart]?).bind (·[pos]?) with
              | some (.const c _) =>
                if isCtorOf env sidType (.const c []) then
                  modify fun s => { s with arms := s.arms.push c }
                else modify fun s => { s with stray := s.stray.push s!"an arm of {h} with no syscall pattern" }
              | _ => modify fun s => { s with stray := s.stray.push s!"a wildcard arm of {h}" }
          else armScan env runs sidType a
      | none => do
        armScan env runs sidType f
        for a in args do armScan env runs sidType a
    | none => do
      armScan env runs sidType f
      for a in args do armScan env runs sidType a
  | .lam _ d b _ | .forallE _ d b _ => do armScan env runs sidType d; armScan env runs sidType b
  | .letE _ t v b _ => do
    armScan env runs sidType t; armScan env runs sidType v; armScan env runs sidType b
  | .mdata _ b | .proj _ _ b => armScan env runs sidType b
  | _ => pure ()

/-- **The definition a trusted theorem is about**: its statement, past its
arguments, must be `(f …).isInternal = false`, or `e.isInternal = false` for an
argument `e` that a hypothesis `f … = .error e` names. -/
def trustedSubject? (env : Environment) (isInternal : Name) (thm : Name) : Option Name := do
  -- a theorem: a declaration with a value that is no program (`bodyBearing`)
  let some t := env.find? thm | none
  unless t.hasValue && !DeclarationKind.bodyBearing t do none
  -- the binders' types, outermost first, and the statement past them
  let rec go (e : Expr) (doms : Array Expr) : Array Expr × Expr :=
    match e with
    | .forallE _ d b _ => go b (doms.push d)
    | _ => (doms, e)
  let (doms, body) := go t.type #[]
  let some (_, lhs, rhs) := body.eq? | none
  guard (rhs.isConstOf ``Bool.false)
  guard (lhs.getAppFn.isConstOf isInternal && lhs.getAppNumArgs == 1)
  match lhs.appArg! with
  | .bvar k =>
    -- the binder `e` is `doms[n - 1 - k]`; a hypothesis after it names it
    let n := doms.size
    let ie := n - 1 - k
    let hyp? := (List.range n).find? fun j =>
      ie < j && match doms[j]!.eq? with
        | some (_, l, r) =>
          r.getAppFn.isConstOf ``Except.error && r.appArg! == .bvar (j - 1 - ie) &&
            l.getAppFn.isConst
        | none => false
    let j ← hyp?
    let some (_, l, _) := doms[j]!.eq? | none
    let .const f _ := l.getAppFn | none
    return f
  | x =>
    let .const f _ := x.getAppFn | none
    return f

syntax (name := assertInternalCodesConfined) "#assert_internal_codes_confined"
  &"entries" "[" ident,* "]" &"internal" "[" ident,* "]" &"mark" ident
  &"decoders" "[" ident,* "]" &"runs" "[" ident,* "]" &"exits" "[" ident,* "]"
  &"loops" "[" ident,* "]" &"arms" "[" ident,* "]" &"trusted" "[" ident,* "]"
  &"preemptible" ident : command

/-- The constants a list of identifiers names. -/
def resolveAll (ids : Array Ident) : CommandElabM (Array Name) :=
  ids.mapM fun i => liftCoreM (realizeGlobalConstNoOverloadWithInfo i)

/-- The inductive a constructor builds, refused for anything else. -/
def inductOf (c : Name) : CommandElabM Name := do
  match ← isCtor? c with
  | some ci => return ci.induct
  | none => throwError "#assert_internal_codes_confined: {c} is not a constructor"

@[command_elab assertInternalCodesConfined]
def elabAssertInternalCodesConfined : CommandElab := fun stx => do
  let roots ← resolveAll (stx[3].getSepArgs.map (TSyntax.mk (ks := identKind) ·))
  let internal ← resolveAll (stx[7].getSepArgs.map (TSyntax.mk (ks := identKind) ·))
  let mark ← liftCoreM (realizeGlobalConstNoOverloadWithInfo (TSyntax.mk (ks := identKind) stx[10]))
  let decoders ← resolveAll (stx[13].getSepArgs.map (TSyntax.mk (ks := identKind) ·))
  let runs ← resolveAll (stx[17].getSepArgs.map (TSyntax.mk (ks := identKind) ·))
  let exitNames ← resolveAll (stx[21].getSepArgs.map (TSyntax.mk (ks := identKind) ·))
  let loops ← resolveAll (stx[25].getSepArgs.map (TSyntax.mk (ks := identKind) ·))
  let arms ← resolveAll (stx[29].getSepArgs.map (TSyntax.mk (ks := identKind) ·))
  let trusted ← resolveAll (stx[33].getSepArgs.map (TSyntax.mk (ks := identKind) ·))
  let preemptible ← liftCoreM
    (realizeGlobalConstNoOverloadWithInfo (TSyntax.mk (ks := identKind) stx[36]))
  let env ← getEnv
  if internal.isEmpty || runs.isEmpty || exitNames.size != 2 || loops.isEmpty || arms.isEmpty then
    throwError "#assert_internal_codes_confined: an empty list decides nothing"
  let errTy ← inductOf internal[0]!
  for c in internal do
    unless (← inductOf c) == errTy do throwError "{c} is not a {errTy} constructor"
  let sidTy ← inductOf arms[0]!
  for c in arms do
    unless (← inductOf c) == sidTy do throwError "{c} is not a {sidTy} constructor"
  -- The arm list is a pin: it must be exactly the constructors the code's own
  -- predicate marks preemptible, each reduced to a Boolean literal.
  let some sidInfo := isInductiveCore? env sidTy
    | throwError "#assert_internal_codes_confined: {sidTy} is not an inductive"
  let mut preemptibleArms : Array Name := #[]
  for c in sidInfo.ctors do
    let r ← liftTermElabM <| Meta.whnfD (mkApp (mkConst preemptible) (mkConst c))
    if r.isConstOf ``Bool.true then preemptibleArms := preemptibleArms.push c
    else unless r.isConstOf ``Bool.false do
      throwError "#assert_internal_codes_confined: {preemptible} {c} does not reduce to a Boolean"
  let mut failures : Array MessageData := #[]
  for c in preemptibleArms do
    unless arms.contains c do
      failures := failures.push m!"{preemptible} marks {c} and it is not listed as a delete arm"
  for c in arms do
    unless preemptibleArms.contains c do
      failures := failures.push m!"the delete arm {c} is not marked by {preemptible}"
  -- The exits stand as the loop's stopped and stuck continuations: arguments 2
  -- and 3, after the result type and the finished continuation.
  let exits : Array (Name × Nat) := #[(exitNames[0]!, 2), (exitNames[1]!, 3)]
  -- (4) each trusted theorem's subject
  let mut cuts : Array Name := #[]
  for t in trusted do
    match trustedSubject? env mark t with
    | some f => cuts := cuts.push f
    | none => failures := failures.push m!"{t} does not state `({mark} (f …)) = false`"
  let banned := internal ++ decoders ++ exitNames
  -- (1) outside the runs
  let (seen, cache) := (walk env errTy roots fun n => runs.contains n || cuts.contains n).run {}
  for b in banned do
    if seen.contains b then
      failures := failures.push m!"outside the delete runs, {b} is reached: {pathTo seen b}"
  -- (2) each run reaches the internal codes only through the loop's exits
  let mut cache := cache
  for r in runs do
    match bodyOf? env r with
    | none => failures := failures.push m!"{r} has no body to read"
    | some body =>
      for n in strayExits exits loops body do
        failures := failures.push m!"{r} names {n} other than as the loop's continuation"
    let (seenR, cache') := (walk env errTy #[r] fun n => exitNames.contains n || cuts.contains n).run cache
    cache := cache'
    for b in internal ++ decoders do
      if seenR.contains b then
        failures := failures.push m!"{r} reaches {b} other than through an exit: {pathTo seenR b}"
  -- (3) only the delete arms name a run
  let (seenAll, _) := (walk env errTy roots fun n => runs.contains n).run cache
  let mut found : Array Name := #[]
  for (n, _) in seenAll.toList do
    if runs.contains n then continue
    let some body := bodyOf? env n | continue
    unless (termConsts body).any runs.contains do continue
    let ((), s) := (armScan env runs sidTy body).run {}
    for msg in s.stray do failures := failures.push m!"{n}: a delete run is named in {msg}"
    for a in s.arms do
      if arms.contains a then found := found.push a
      else failures := failures.push m!"{n}: the arm {a} names a delete run and is not a delete arm"
  for a in arms do
    unless found.contains a do failures := failures.push m!"the delete arm {a} names no delete run"
  unless failures.isEmpty do
    throwError m!"#assert_internal_codes_confined: {failures.size} failure(s):\n" ++
      MessageData.joinSep failures.toList "\n"
  logInfo m!"internal codes confined: {seen.size} constants outside the runs, {runs.size} runs, arms {found.toList.eraseDups}"

end SeLe4n.Testing.InternalCodeConfinement

/-! **The check, run.**  The entries are the register-sourced syscall entry's
specification (`syscallEntryChecked`), its refusal-carrying form the seam reads
(`syscallEntryCheckedR`) and the compiled entry (`syscallEntryRoutedWith`).  The
runs are the three arms' delete runs; the exits are the loop's preemption and
stuck answers, in that order; the arms are the four syscalls whose arm runs the
delete loop, a list checked to be exactly the constructors
`invocationPreemptible` marks.  An audit read decodes ledger words into
a refusal record, and each form of it is trusted by its theorem. -/
#assert_internal_codes_confined
  entries [SeLe4n.Kernel.syscallEntryChecked, SeLe4n.Kernel.syscallEntryCheckedR,
    SeLe4n.Kernel.syscallEntryRoutedWith]
  internal [SeLe4n.Model.KernelError.preempted, SeLe4n.Model.KernelError.deleteStuck]
  mark SeLe4n.Model.KernelError.isInternal
  decoders [SeLe4n.Model.KernelError.ofDiscriminant?, SeLe4n.Model.KernelError.ofPayloadWords,
    SeLe4n.Kernel.Architecture.ofErrorLabel?]
  runs [SeLe4n.Kernel.zombieDeleteRunR, SeLe4n.Kernel.cspaceRevokeRunR,
    SeLe4n.Kernel.copyThreadSpacesZombieRunR]
  exits [SeLe4n.Kernel.deleteRunPreempted, SeLe4n.Kernel.deleteRunStuck]
  loops [SeLe4n.Kernel.deleteLoopK, SeLe4n.Kernel.zombieDeleteRunK]
  arms [SeLe4n.Model.SyscallId.cspaceDelete, SeLe4n.Model.SyscallId.cspaceRevoke,
    SeLe4n.Model.SyscallId.irqHandlerClear, SeLe4n.Model.SyscallId.tcbSetSpace]
  trusted [SeLe4n.Kernel.auditReadFastRefusal_not_internal,
    SeLe4n.Kernel.auditReadWord_error_not_internal]
  preemptible SeLe4n.Kernel.invocationPreemptible
