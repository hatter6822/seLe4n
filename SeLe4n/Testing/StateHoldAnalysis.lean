/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import Lean.Compiler.IR.FreeVars
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.IR.ToIRType
import Lean.Compiler.LCNF.MonoTypes
import Lean.Compiler.LCNF.PhaseExt
open Lean IR

namespace SeLe4n.Testing.StateHoldAnalysis

/-- A closure value: the function it applies and how many arguments it has captured. -/
abbrev Label := Name × Nat

/-- What a query finds at a field path: closures built in the closure (`labels`),
and values that enter it from outside the compiled code, by Lean type (`types`). -/
structure Val where
  labels : Array Label := #[]
  types : Array Lean.Expr := #[]
  deriving Inhabited

def Val.union (a b : Val) : Val :=
  { labels := b.labels.foldl (fun a l => if a.contains l then a else a.push l) a.labels
    types := b.types.foldl (fun a t => if a.contains t then a else a.push t) a.types }

def Val.size (v : Val) : Nat := v.labels.size + v.types.size

/-- `none` is "cannot be resolved", which absorbs. -/
def ounion : Option Val → Option Val → Option Val
  | some a, some b => some (a.union b)
  | _, _ => none

/-- Each IR declaration's parameters, and whether it has a body (`false`: an extern). -/
abbrev Sig := Std.HashMap Name (Array Param × Bool)

/-- What binds a variable of a declaration. -/
inductive Def where
  | param (i : Nat)
  | expr (e : IR.Expr)
  /-- a join point's parameter: the arguments the jumps to it pass at its position -/
  | join (args : Array Arg)

structure DeclInfo where
  defs : Std.HashMap Nat Def := {}
  /-- variables whose IR type is a scalar, or a tagged pointer storing one
  (`tagged`): they hold no cell and no closure -/
  scalars : Std.HashSet Nat := {}
  rets : Array Nat := #[]
  sets : Array (Nat × Nat × Nat) := #[]
  /-- each `ap` site: (result var, closure var, args) -/
  aps : Array (Nat × Nat × Array Arg) := #[]

def DeclInfo.bind (d : DeclInfo) (x : Nat) (ty : IRType) (df : Def) : DeclInfo :=
  { d with defs := d.defs.insert x df,
           scalars := if ty.isScalar || ty == .void || ty == .erased || ty == .tagged then d.scalars.insert x else d.scalars }

partial def collect (joins : Std.HashMap Nat (Array Param)) (b : FnBody) (d : DeclInfo) : DeclInfo :=
  match b with
  | .vdecl x ty e k =>
    let d := d.bind x.idx ty (.expr e)
    let d := match e with | .ap y ys => { d with aps := d.aps.push (x.idx, y.idx, ys) } | _ => d
    collect joins k d
  | .jdecl j xs v k =>
    let d := xs.foldl (fun d p => d.bind p.x.idx p.ty (.join #[])) d
    let joins := joins.insert j.idx xs
    collect joins k (collect joins v d)
  | .set x i (.var y) k => collect joins k { d with sets := d.sets.push (x.idx, i, y.idx) }
  | .case _ _ _ cs => cs.foldl (fun d alt => collect joins alt.body d) d
  | .jmp j ys =>
    match joins.get? j.idx with
    | some xs => (xs.zip ys).foldl (fun d (p, y) => match d.defs.get? p.x.idx with
        | some (.join as) => { d with defs := d.defs.insert p.x.idx (.join (as.push y)) }
        | _ => d) d
    | none => d
  | .ret (.var y) => { d with rets := d.rets.push y.idx }
  | .ret _ | .unreachable => d
  | k => collect joins k.body d

def DeclInfo.ofDecl (ps : Array Param) (b : FnBody) : DeclInfo :=
  collect {} b (ps.zipIdx.foldl (fun d (p, i) => d.bind p.x.idx p.ty (.param i)) {})

/-- Every caller of a declaration: (caller, first parameter covered, arguments). -/
abbrev Calls := Std.HashMap Name (Array (Name × Nat × Array Arg))

structure Ctx where
  sig : Sig
  infos : Std.HashMap Name DeclInfo
  calls : Calls
  roots : Std.HashSet Name
  /-- Deeper field paths are not followed: the query answers "unresolved". -/
  pathLimit : Nat
  /-- For a declaration some `pap` makes a closure of: each parameter an applier
  outside the compiled closure (an extern, the runtime) could fill with a value
  that holds a closure.  Such a parameter is never resolved by its known callers
  alone. -/
  openParams : Std.HashMap Name (Array Bool)

abbrev Key := Name × Nat × List Nat

structure RS where
  memo : Std.HashMap Key (Option Val) := {}
  done : Std.HashSet Key := {}
  visiting : Std.HashSet Key := {}
  changed : Bool := false
  fields : Std.HashMap (Lean.Expr × Nat) (Option (Array Lean.Expr)) := {}
  whys : Std.HashMap String Nat := {}
  fnMemo : Std.HashMap Name Bool := {}
  ctorField : Std.HashMap (Name × Nat × List Nat) Bool := {}

abbrev QM := ReaderT Ctx (StateRefT RS CoreM)

def why (w : String) : QM (Option Val) := do
  modify fun s => { s with whys := s.whys.insert w (s.whys.getD w 0 + 1) }
  return none

/-! ## Lean types at the boundary of the compiled code -/

/-- A stand-in for the `k`-th binder of a signature being matched. -/
def placeholder (k : Nat) : Lean.Expr := .fvar ⟨.num `_stateHoldBinder k⟩

def isPlaceholder? : Lean.Expr → Option Nat
  | .fvar ⟨.num `_stateHoldBinder k⟩ => some k
  | _ => none

def hasPlaceholder (e : Lean.Expr) : Bool := (e.find? fun s => (isPlaceholder? s).isSome).isSome

/-- Unfold the head while it is a definition (a type alias), at most `fuel` times. -/
partial def unfoldHead (e : Lean.Expr) (fuel : Nat := 32) : CoreM Lean.Expr := do
  let e := e.headBeta.consumeMData
  if fuel == 0 then return e
  match e.getAppFn with
  | .const c lvls =>
    match (← getEnv).find? c with
    | some info@(.defnInfo _) =>
      unfoldHead ((info.instantiateValueLevelParams! lvls).beta e.getAppArgs) (fuel - 1)
    | _ => return e
  | _ => return e

/-- The value an `ST` or `BaseIO` action yields: the IR passes the world as a token,
so the compiled result is the inner value. -/
def unfoldHeadIfMonad (t : Lean.Expr) : CoreM Lean.Expr := pure t

def monadResult (t : Lean.Expr) : Lean.Expr :=
  match t.getAppFn with
  | .const c _ => if (c == ``ST || c == ``BaseIO) && t.isApp then t.appArg! else t
  | _ => t

/-- Peel up to `n` leading binders of `ty` with placeholders: the body and the binder types. -/
def peelUpTo (ty : Lean.Expr) (n : Nat) : Lean.Expr × Array Lean.Expr := Id.run do
  let mut t := ty
  let mut bts : Array Lean.Expr := #[]
  for k in [0:n] do
    match t with
    | .forallE _ d b _ => bts := bts.push d; t := b.instantiate1 (placeholder k)
    | _ => break
  return (t, bts)

/-- Peel `n` binders of `ty`, substituting `args` (`none`: a placeholder). -/
def peel (ty : Lean.Expr) (args : Array (Option Lean.Expr)) (base : Nat := 0) : Option Lean.Expr := Id.run do
  let mut t := ty
  for h : k in [0:args.size] do
    match t with
    | .forallE _ _ b _ => t := b.instantiate1 ((args[k]).getD (placeholder (base + k)))
    | _ => return none
  return some t

/-- The Lean types the IR's `proj[i]` reads from a value of type `t`: for each
constructor of `t`'s inductive with an object field at `i`, that field's type.
`none` when the type is not an inductive or a field depends on an earlier one. -/
partial def fieldTypes (t : Lean.Expr) (i : Nat) : CoreM (Option (Array Lean.Expr)) := do
  let t ← unfoldHead t
  let .const ind lvls := t.getAppFn | return none
  let env ← getEnv
  let some (.inductInfo ii) := env.find? ind | return none
  let args := t.getAppArgs
  let params := (args.extract 0 ii.numParams).map some
  if let some triv ← Lean.Compiler.LCNF.hasTrivialStructure? ind then
    -- the compiled value is the one field itself
    let some (.ctorInfo ci) := env.find? triv.ctorName | return none
    let some body := peel (ci.instantiateTypeLevelParams lvls) params | return none
    let some fb := peel body ((List.replicate triv.fieldIdx none).toArray) | return none
    let .forallE _ fty _ _ := fb | return none
    if fty.hasLooseBVars || hasPlaceholder fty then return none
    return ← fieldTypes fty i
  let mut out : Array Lean.Expr := #[]
  for ctor in ii.ctors do
    let some (.ctorInfo ci) := env.find? ctor | return none
    let layout ← try pure (some (← IR.getCtorLayout ctor)) catch _ => pure none
    let some layout := layout | return none
    let some k := layout.fieldInfo.findIdx? fun
        | .object j _ => j == i | _ => false
      | continue
    let some body := peel (ci.instantiateTypeLevelParams lvls) params | return none
    let some fb := peel body ((List.replicate k none).toArray) | return none
    let .forallE _ fty _ _ := fb | return none
    if fty.hasLooseBVars || hasPlaceholder fty then return none
    out := out.push fty
  return some out

/-- The types found at `path` below a value of type `t`. -/
partial def typesAt (t : Lean.Expr) (path : List Nat) : CoreM (Option (Array Lean.Expr)) := do
  match path with
  | [] => return some #[t]
  | i :: p =>
    let some fs ← fieldTypes t i | return none
    fs.foldlM (fun acc f => do
      match acc with
      | none => return none
      | some a => match ← typesAt f p with
        | some b => return some (a ++ b)
        | none => return none) (some #[])

/-- First-order matching of a signature's binder type (with placeholders) against
an argument's type. -/
partial def matchType (p t : Lean.Expr) (σ : Std.HashMap Nat Lean.Expr) : Option (Std.HashMap Nat Lean.Expr) :=
  match isPlaceholder? p with
  | some k => match σ.get? k with
    | some u => if u == t then some σ else none
    | none => some (σ.insert k t)
  | none => match p.consumeMData, t.consumeMData with
    | .app f a, .app g b => do matchType a b (← matchType f g σ)
    | .const c _, .const d _ => if c == d then some σ else none
    | p, t => if p == t then some σ else none

/-- Replace each solved placeholder. -/
def substitute (e : Lean.Expr) (σ : Std.HashMap Nat Lean.Expr) : Lean.Expr :=
  e.replace fun s => (isPlaceholder? s).bind σ.get?

/-- The kernel state: an argument that may carry one is a hold's subject. -/
def kernelStateType : Name := `SeLe4n.Model.SystemState

/-- Does a binder of type `d` take a type (its type ends in a sort other than
`Prop`)?  A relation (`α → α → Prop`) or a value does not. -/
def takesType (d : Lean.Expr) : Bool :=
  match d with
  | .forallE _ _ b _ => takesType b
  | .sort .zero => false
  | .sort _ => true
  | _ => false

/-- May a value of type `t` carry the kernel state?  `true` unless the type
shows it cannot: a type variable, a function (it may capture one) or an opaque
type counts as carrying it. -/
partial def mayHoldWith (state : Bool) (t : Lean.Expr) (seen : List Name := [])
    (target : Name := kernelStateType) : StateRefT (Std.HashMap Name Bool) CoreM Bool := do
  let t ← unfoldHead t
  if t.hasLooseBVars || hasPlaceholder t then return true
  match t with
  | .sort _ | .lit _ => return false
  | .forallE .. => return true
  | _ =>
  let .const c _ := t.getAppFn | return true
  if state && c == target then return true
  -- a quotient's value is its carrier's at run time (`Quot.mk` is the identity)
  if c == ``Quot then
    match t.getAppArgs[0]? with
    | some a => return ← mayHoldWith state a seen target
    | none => return true
  let env ← getEnv
  -- an inductive's arguments matter only where its binder takes a type: a value
  -- argument (`BitVec 64`'s width) cannot put the state in its values
  let typeArgs : Array Bool := match env.find? c with
    | some (.inductInfo ii) => Id.run do
      let mut out : Array Bool := #[]
      let mut ty := ii.type
      while true do
        match ty with
        | .forallE _ d b _ => out := out.push (takesType d); ty := b
        | _ => break
      return out
    | _ => #[]
  for h : j in [0:t.getAppArgs.size] do
    if !typeArgs.getD j true then continue
    if ← mayHoldWith state t.getAppArgs[j] seen target then return true
  -- a type the runtime builds in holds only its type arguments' values (an
  -- `Array α` its `α`s; a `Nat`, a `String`, a `UInt8` or a `ByteArray` none)
  if Lean.Compiler.LCNF.isRuntimeBuiltinType c then return false
  if seen.contains c then return false
  -- one answer per question: the key is the query's mode (whether the state
  -- itself counts), its target and the type
  let key := (if state then `«mode:state» else `«mode:closure») ++ target ++ c
  if let some b := (← get).get? key then return b
  let r ← match (← getEnv).find? c with
    | some (.inductInfo ii) => do
      let mut r := false
      for ctor in ii.ctors do
        let some (.ctorInfo ci) := (← getEnv).find? ctor | r := true; break
        -- the compiler's own layout: only an object field holds a value at run
        -- time (a proof is erased, a scalar is unboxed); with no layout, every field counts
        let layout ← try pure (some (← IR.getCtorLayout ctor)) catch _ => pure none
        let mut ty := ci.type
        let mut k := 0
        while true do
          match ty with
          | .forallE _ d b _ =>
            let isObject := match layout with
              | some l => match l.fieldInfo[k - ii.numParams]? with
                | some (.object ..) => true
                | some _ => false
                | none => true
              | none => true
            if k ≥ ii.numParams && isObject then
              if ← mayHoldWith state d (c :: seen) target then r := true; break
            ty := b.instantiate1 (.sort .zero)
            k := k + 1
          | _ => break
        if r then break
      pure r
    | some (.ctorInfo _) | some (.thmInfo _) => pure false
    | _ => pure true
  -- a `false` found under an enclosing type's cut (`seen`) answers only within
  -- that type: the cut may have hidden a path through it, so it is not kept
  if r || seen.isEmpty then modify (·.insert key r)
  return r

def mayHoldState (t : Lean.Expr) : StateRefT (Std.HashMap Name Bool) CoreM Bool := mayHoldWith true t

/-- May a value of type `t` hold (be, or have inside it) a value of type `u`?
`true` unless the types show it cannot: a type variable on either side counts. -/
def mayContain (t u : Lean.Expr) : StateRefT (Std.HashMap Name Bool) CoreM Bool := do
  let u ← unfoldHead u
  -- the head decides it: the arguments of `u` may be unknown (a type variable)
  let .const h _ := u.getAppFn | return true
  mayHoldWith true t [] h

/-- An extern's body is not seen, so its alias summary and its destructive
positions are read from its Lean signature, against the result's type.  A
parameter of a bare type variable is neither written nor looked inside (the
extern is parametric in it): the result may be it or hold it only if the
result's type mentions that variable.  Otherwise the result may be a part of
the parameter where the parameter's type may hold the result's, may hold it
where the result's type may hold the parameter's, and the parameter may be
written in place where the result's type may hold the parameter's type (an
in-place update returns what it wrote).  `none`: the signature does not line up
with the IR's parameters (the caller then fails closed). -/
def externSummary (c : Name) (ps : Array IR.Param) :
    StateRefT (Std.HashMap Name Bool) CoreM (Option (Array (Bool × Bool × Bool) × Array Bool × Array Name)) := do
  let some ci := (← getEnv).find? c | return none
  let (body, bts) := peelUpTo ci.type ps.size
  if bts.size != ps.size then return none
  let r := monadResult body
  -- parametricity: through a type variable the extern cannot reach a value of a
  -- type it names, so a variable stands for a type that holds nothing
  let closeVars (e : Lean.Expr) : Lean.Expr := e.replace fun s => (isPlaceholder? s).map fun _ => .sort .zero
  let mut ra : Array (Bool × Bool × Bool) := #[]
  let mut dw : Array Bool := #[]
  let mut written : Array Name := #[]
  for i in [0:ps.size] do
    let p := ps[i]!
    let pt := bts[i]!
    if !p.ty.isPossibleRef then ra := ra.push (false, false, false); dw := dw.push false; continue
    match isPlaceholder? pt.consumeMData with
    | some k =>
      let m := (r.find? fun s => isPlaceholder? s == some k).isSome
      ra := ra.push (m, m, m); dw := dw.push false
    | none =>
      let part ← mayContain (closeVars pt) r
      let holds ← mayContain (closeVars r) pt
      ra := ra.push (part, holds, holds)
      dw := dw.push (!p.borrow && holds)
      if !p.borrow && holds then
        if let .const h _ := (← unfoldHead pt).getAppFn then written := written.push h
  return some (ra, dw, written)

/-- May a value of type `t` be written in place?  A constructor cell can be (its
`reset`); a value of a type the runtime builds in (`LCNF.builtinRuntimeTypes`:
`Nat`, `Int`, `Array`, …) only through an extern, so only where some extern of
the closure writes one (`written`).  A structure the compiler represents by its
one field is that field.  Anything the type does not show counts. -/
partial def mayBeWritten (written : Array Name) (t : Lean.Expr) (fuel : Nat := 16) : CoreM Bool := do
  let t ← unfoldHead t
  if fuel == 0 then return true
  let .const c lvls := t.getAppFn | return true
  if Lean.Compiler.LCNF.isRuntimeBuiltinType c then return written.contains c
  let some (.inductInfo ii) := (← getEnv).find? c | return true
  if let some triv ← Lean.Compiler.LCNF.hasTrivialStructure? c then
    let some (.ctorInfo ci) := (← getEnv).find? triv.ctorName | return true
    let some body := peel (ci.instantiateTypeLevelParams lvls) ((t.getAppArgs.extract 0 ii.numParams).map some) | return true
    let some fb := peel body ((List.replicate triv.fieldIdx none).toArray) | return true
    let .forallE _ fty _ _ := fb | return true
    if fty.hasLooseBVars || hasPlaceholder fty then return true
    return ← mayBeWritten written fty (fuel - 1)
  return true

/-! ## The closure query -/

def arity (c : Name) : QM (Option Nat) := return ((← read).sig.get? c).map (·.1.size)

def liftTypes (r : CoreM (Option (Array Lean.Expr))) (w : String) : QM (Option Val) := do
  match ← r with
  | some ts => return some { types := ts }
  | none => why w

/-- Is `c` a value that enters the compiled code from outside it: an extern, a
constant with no IR, or one an initializer sets? -/
def isBoundary (c : Name) : QM Bool := do
  let env ← getEnv
  if (getInitFnNameFor? env c).isSome || (getBuiltinInitFnNameFor? env c).isSome then return true
  match (← read).sig.get? c with
  | some (_, true) => return false
  | _ => return true

/-- Does the Lean type of constructor `ctor`'s object field `i`, read at `p`,
show that no closure can be there?  (`false` when it cannot tell.) -/
def ctorFieldClosureFree (ctor : Name) (i : Nat) (p : List Nat) : QM Bool := do
  if let some b := (← get).ctorField.get? (ctor, i, p) then return b
  let b ← (do
    let some (.ctorInfo ci) := (← getEnv).find? ctor | return false
    let layout ← try pure (some (← IR.getCtorLayout ctor)) catch _ => pure none
    let some layout := layout | return false
    let some k := layout.fieldInfo.findIdx? fun
        | .object j _ => j == i | _ => false
      | return false
    let (fb, _) := peelUpTo ci.type (ci.numParams + k)
    let .forallE _ fty _ _ := fb | return false
    if fty.hasLooseBVars || hasPlaceholder fty then return false
    let some ts ← typesAt fty p | return false
    for t in ts do
      let (h, m) ← (mayHoldWith false t).run (← get).fnMemo
      modify fun s => { s with fnMemo := m }
      if h then return false
    return true : QM Bool)
  modify fun s => { s with ctorField := s.ctorField.insert (ctor, i, p) b }
  return b

mutual
/-- The closures found at field `path` of variable `x` of declaration `f`. -/
partial def query (f : Name) (x : Nat) (path : List Nat) : QM (Option Val) := do
  if path.length > (← read).pathLimit then return (← why "path limit")
  let key : Key := (f, x, path)
  let s ← get
  if s.done.contains key || s.visiting.contains key then
    return (s.memo.getD key (some {}))
  modify fun s => { s with visiting := s.visiting.insert key }
  let r ← compute f x path
  modify fun s =>
    let old := s.memo.getD key (some {})
    let new := ounion old r
    let ch := match old, new with | some a, some b => a.size != b.size | some _, none => true | _, _ => false
    { s with memo := s.memo.insert key new, done := s.done.insert key,
             visiting := s.visiting.erase key, changed := s.changed || ch }
  return (← get).memo.getD key none

partial def queryArgs (f : Name) (ys : Array Arg) (path : List Nat) : QM (Option Val) :=
  ys.foldlM (fun a y => match y with
    | .var v => return ounion a (← query f v.idx path)
    | _ => return a) (some {})

partial def retsOf (c : Name) (path : List Nat) : QM (Option Val) := do
  match (← read).infos.get? c with
  | some info => info.rets.foldlM (fun a r => return ounion a (← query c r path)) (some {})
  | none => why s!"no IR {c}"

/-- A boundary value's type, from the constant's Lean signature, with its type
arguments solved from the arguments' types. -/
partial def boundaryResult (f c : Name) (ys : Array Arg) (path : List Nat) : QM (Option Val) := do
  let some ci := (← getEnv).find? c | why s!"no constant {c}"
  let (body, bts) := peelUpTo ci.type ys.size
  let mut σ : Std.HashMap Nat Lean.Expr := {}
  for h : j in [0:bts.size] do
    if !hasPlaceholder bts[j] then continue
    if let some (.var y) := ys[j]? then
      if let some v ← query f y.idx [] then
        for t in v.types do
          let t' ← unfoldHead t
          match matchType (substitute bts[j] σ) t' σ <|> matchType (substitute bts[j] σ) t σ with
          | some σ' => σ := σ'; break
          | none => pure ()
  let r := monadResult (← unfoldHeadIfMonad (substitute body σ))
  if hasPlaceholder r || r.hasLooseBVars then return (← why s!"untyped result {c}")
  liftTypes (typesAt r path) s!"fields of {c}"

partial def compute (f : Name) (x : Nat) (path : List Nat) : QM (Option Val) := do
  let ctx ← read
  let some info := ctx.infos.get? f | why s!"no IR {f}"
  if info.scalars.contains x then return some {}
  let base ← match info.defs.get? x with
    | none => why "unbound var"
    | some (.param i) =>
      if ctx.roots.contains f then why s!"root param {f}" else
      if ((ctx.openParams.get? f).bind (·[i]?)).getD false then why s!"closure param {f}" else
      let cs := ctx.calls.getD f #[]
      if cs.isEmpty then why s!"uncalled {f}" else
      cs.foldlM (fun a (g, off, args) =>
        if off ≤ i && i - off < args.size then
          match args[i - off]! with
          | .var y => return ounion a (← query g y.idx path)
          | _ => return a
        else return a) (some {})
    | some (.join args) => queryArgs f args path
    | some (.expr e) => match e with
      | .pap c ys => pure (some (if path.isEmpty then { labels := #[(c, ys.size)] } else {}))
      | .ctor ci ys | .reuse _ ci _ ys => match path with
        | [] => pure (some {})
        | i :: p => do
          if ← ctorFieldClosureFree ci.name i p then return some {}
          match ys[i]? with
          | some (.var y) => query f y.idx p
          | _ => pure (some {})
      | .proj i y => query f y.idx (i :: path)
      | .reset _ y | .box _ y => query f y.idx path
      | .fap c ys => do if ← isBoundary c then boundaryResult f c ys path else retsOf c path
      | .ap y ys => do
        match ← query f y.idx [] with
        | none => pure none
        | some v =>
          let a ← v.labels.foldlM (fun a (c, k) => do
            match ← arity c with
            | none => return none
            | some n =>
              if k + ys.size < n then return ounion a (some (if path.isEmpty then { labels := #[(c, k + ys.size)] } else {}))
              else if k + ys.size == n then return ounion a (← retsOf c path)
              else return none) (some {})
          v.types.foldlM (fun a t => do
            let t ← unfoldHead t
            let (body, bts) := peelUpTo t ys.size
            if bts.size < ys.size || body.hasLooseBVars || hasPlaceholder body then return none
            return ounion a (← liftTypes (typesAt body path) "fields of an applied closure")) a
      | _ => pure (some {})
  info.sets.foldlM (fun a (z, i, y) => match path with
    | j :: p => if z == x && i == j then return ounion a (← query f y p) else return a
    | [] => return a) base
end

/-- A closure application resolved by flow: each target `(c, argStart, paramOff)`
takes the site's arguments from `argStart` at `c`'s parameters from `paramOff`. -/
abbrev Targets := Array (Name × Nat × Nat)
/-- The flow-resolved closure applications, by (declaration, result variable). -/
abbrev APM := Std.HashMap (Name × Nat) Targets

/-- The target of an application neither its types nor flow decide: every
argument is taken at a destructive position, as the worst callee would. -/
def anyCallee : Name := `«any callee»

def ssName : Name := `SeLe4n.Model.SystemState.mk

partial def callees (b : FnBody) (acc : Array Name) : Array Name :=
  match b with
  | .vdecl _ _ e k =>
    let acc := match e with | .fap c _ | .pap c _ => acc.push c | _ => acc
    callees k acc
  | .jdecl _ _ v k => callees k (callees v acc)
  | .case _ _ _ cs => cs.foldl (fun a alt => callees alt.body a) acc
  | .ret _ | .jmp _ _ | .unreachable => acc
  | k => callees k.body acc

partial def mentionsSS (b : FnBody) : Bool :=
  match b with
  | .vdecl _ _ e k =>
    (match e with | .ctor i _ | .reuse _ i _ _ => i.name == ssName | _ => false) || mentionsSS k
  | .jdecl _ _ v k => mentionsSS v || mentionsSS k
  | .case _ _ _ cs => cs.any (fun alt => mentionsSS alt.body)
  | .ret _ | .jmp _ _ | .unreachable => false
  | k => mentionsSS k.body

partial def setsVar (x : VarId) (b : FnBody) : Bool :=
  match b with
  | .set z _ _ k | .setTag z _ k | .uset z _ _ k | .sset z _ _ _ _ k => z == x || setsVar x k
  | .vdecl _ _ _ k => setsVar x k
  | .jdecl _ _ v k => setsVar x v || setsVar x k
  | .case _ _ _ cs => cs.any (fun alt => setsVar x alt.body)
  | .ret _ | .jmp _ _ | .unreachable => false
  | k => setsVar x k.body

/-- `let y := isShared x; ... case y of false => (sets x in place) | true => (builds SystemState.mk)` -/
partial def sharedArmBuildsSS (y x : VarId) (b : FnBody) : Bool :=
  match b with
  | .case _ z _ cs => (z == y && cs.any (fun alt => match alt with
        | .ctor i bd => i.name == `Bool.true && mentionsSS bd | _ => false)
      && cs.any (fun alt => match alt with
        | .ctor i bd => i.name == `Bool.false && setsVar x bd | _ => false))
      || cs.any (fun alt => sharedArmBuildsSS y x alt.body)
  | .vdecl _ _ _ k => sharedArmBuildsSS y x k
  | .jdecl _ _ v k => sharedArmBuildsSS y x v || sharedArmBuildsSS y x k
  | .ret _ | .jmp _ _ | .unreachable => false
  | k => sharedArmBuildsSS y x k.body

/-- facts: (direct marks, edges y -> x meaning y destructive => x destructive) -/
structure Facts where
  direct : Array Nat := #[]
  edges : Array (Nat × Nat) := #[]

abbrev PD := Std.HashMap Name (Array Bool)

def argVar : Arg → Option Nat | .var x => some x.idx | _ => none

/-- The callee a value-level hold names at a closure application whose types
alone decided it (no argument may carry the state, but any may be written). -/
def closureCallee : Name := `«a closure»

/-- the (callee, arg) pairs this call passes at a destructive position.  With
`anyType`, an application its types decided takes every argument destructively:
no flow resolved its callee, which may write any value it is handed. -/
def destrArgs (sig : Sig) (pd : PD) (apm : APM) (fn : Name) (r : VarId) (e : IR.Expr)
    (anyType : Bool := false) : Array (Name × VarId) :=
  match e with
  | .fap c ys | .pap c ys => match pd.get? c with
    | some ps => (ys.zip ps).foldl (fun a (y, d) => match y with
        | .var x => if d then a.push (c, x) else a | _ => a) #[]
    | none => #[]
  | .ap _ ys => match apm.get? (fn, r.idx) with
    | none => if anyType then ys.foldl (fun a y => match y with | .var x => a.push (closureCallee, x) | _ => a) #[] else #[]
    | some ts => ts.foldl (fun a (c, s, k) =>
        if c == anyCallee then ys.foldl (fun a y => match y with | .var x => a.push (c, x) | _ => a) a else
        let ps := pd.getD c #[]
        let n := (sig.get? c |>.map (·.1.size)).getD 0
        (List.range ys.size).foldl (fun a i =>
          if s ≤ i && i - s + k < n && ps.getD (i - s + k) false then
            match ys[i]! with | .var x => a.push (c, x) | _ => a
          else a) a) #[]
  | _ => #[]

/-- Does this application build a closure rather than run its callee?  A `pap`
does; a flow-resolved `ap` does where it supplies fewer arguments than a target
it may reach still takes (its arity past the captured offset), and one its
worst callee stands for may, where the declaration's mono body gives some
closure application a result that may be a function (`fnResults`: the callee's
arity is unknown, and only a function-typed result can be a closure).  The captured
arguments then meet the callee only when the closure is applied, perhaps shared:
the capture rule applies. -/
def buildsClosure (sig : Sig) (apm : APM) (fnResults : Std.HashSet Name) (fn : Name) (r : VarId)
    (e : IR.Expr) : Bool :=
  match e with
  | .pap .. => true
  | .ap _ ys => match apm.get? (fn, r.idx) with
    | some ts => ts.any fun (c, s, k) => if c == anyCallee then fnResults.contains fn else
        match sig.get? c with
        | some (ps, _) => ys.size - s + k < ps.size
        | none => true
    | none => false
  | _ => false

/-- The variables a body tests for sharing and, unshared, writes as the state in
place, and those it resets to reuse as `SystemState.mk`. -/
partial def stateTargets (b : FnBody) (resets : Std.HashMap Nat Nat) (acc : Std.HashSet Nat) : Std.HashSet Nat :=
  match b with
  | .vdecl y _ e k =>
    let acc := match e with
      | .isShared x => if sharedArmBuildsSS y x k then acc.insert x.idx else acc
      | .reuse w i _ _ => if i.name == ssName then match resets.get? w.idx with
          | some x => acc.insert x | none => acc else acc
      | _ => acc
    let resets := match e with | .reset _ x => resets.insert y.idx x.idx | _ => resets
    stateTargets k resets acc
  | .jdecl _ _ v k => stateTargets k resets (stateTargets v resets acc)
  | .case _ _ _ cs => cs.foldl (fun a alt => stateTargets alt.body resets a) acc
  | .ret _ | .jmp _ _ | .unreachable => acc
  | k => stateTargets k.body resets acc

/-- The destructive-position facts of a body.  With `anyType` (a value's own
in-place write, whatever its type) every `reset` and every uniqueness test is
a write of the value it tests; otherwise only the state's (`SystemState.mk`
reused, or built on the shared arm of a test whose unique arm writes in place). -/
partial def facts (sig : Sig) (apm : APM) (fn : Name) (hasSS : Bool) (pd : PD)
    (joins : Std.HashMap Nat (Array Param)) (resets : Std.HashMap Nat Nat) (b : FnBody) (f : Facts)
    (anyType : Bool := false) : Facts :=
  match b with
  | .vdecl y _ e k =>
    let f := match e with
      | .proj _ x => { f with edges := f.edges.push (y.idx, x.idx) }
      | .reuse w i _ _ =>
        if i.name == ssName then match resets.get? w.idx with
          | some x => { f with direct := f.direct.push x } | none => f else f
      | .reset _ x => if anyType then { f with direct := f.direct.push x.idx } else f
      | .isShared x =>
        if anyType || (hasSS && sharedArmBuildsSS y x k) then { f with direct := f.direct.push x.idx } else f
      | _ => (destrArgs sig pd apm fn y e anyType).foldl (fun f (_, x) => { f with direct := f.direct.push x.idx }) f
    let resets := match e with | .reset _ x => resets.insert y.idx x.idx | _ => resets
    facts sig apm fn hasSS pd joins resets k f anyType
  | .jdecl j xs v k =>
    let joins := joins.insert j.idx xs
    facts sig apm fn hasSS pd joins resets k (facts sig apm fn hasSS pd joins resets v f anyType) anyType
  | .case _ _ _ cs => cs.foldl (fun f alt => facts sig apm fn hasSS pd joins resets alt.body f anyType) f
  | .jmp j ys =>
    match joins.get? j.idx with
    | some xs => (ys.zip xs).foldl (fun f (a, p) => match argVar a with
        | some x => { f with edges := f.edges.push (p.x.idx, x) } | none => f) f
    | none => f
  | .ret _ | .unreachable => f
  | k => facts sig apm fn hasSS pd joins resets k.body f anyType

def destrSet (fs : Facts) : Std.HashSet Nat := Id.run do
  let mut s : Std.HashSet Nat := {}
  for x in fs.direct do s := s.insert x
  let mut changed := true
  while changed do
    changed := false
    for (y, x) in fs.edges do
      if s.contains y && !s.contains x then
        s := s.insert x; changed := true
  return s

partial def jmps (b : FnBody) (acc : Array Nat) : Array Nat :=
  match b with
  | .jmp j _ => acc.push j.idx
  | .vdecl _ _ _ k => jmps k acc
  | .jdecl _ _ v k => jmps k (jmps v acc)
  | .case _ _ _ cs => cs.foldl (fun a alt => jmps alt.body a) acc
  | .ret _ | .unreachable => acc
  | k => jmps k.body acc

structure Hit where
  f : Name
  g : Name
  kind : String
  site : Nat := 0
  /-- how the shared value is related to the one passed (reporting only) -/
  detail : String := ""
  /-- the value passed and the live value it shares a cell with (reporting only) -/
  arg : Nat := 0
  rel : Nat := 0

/-! ## Values that share a cell

A hold is not only the passed value itself kept live: a value that *contains*
it (its parent: the value it was projected from or a constructor holding it)
kept live shares it just the same, and so does a value a callee returned that
may be it (an alias).  Each relation below is `part ⊑ whole`: `part` may be
`whole`, or a value reachable inside it. -/

/-- How an edge `part ⊑ whole` arose. -/
inductive EdgeKind where
  /-- `part := proj[i] whole` -/
  | proj
  /-- `whole := ctor … part …`; `state` when the constructor is
  `SystemState.mk`, whose fields are not themselves the state -/
  | ctor (state : Bool)
  /-- `set whole[i] := part`, an in-place field write -/
  | setField
  /-- a call's result is `part` of an argument it may return (or a part of) -/
  | call
  /-- a call's result holds an argument (`part`) in a field; `outside` unless
  only inside a field of a state it builds -/
  | held (outside : Bool)
  /-- the same value under another name: a join point's parameter and its
  argument, a box and its value (both ways) -/
  | join
  deriving BEq, Inhabited

structure Edge where
  part : Nat
  whole : Nat
  kind : EdgeKind
  deriving Inhabited

/-- For each declaration and parameter, how its result may alias the parameter:
`part` (the result may be the parameter or a value inside it: it returns its
argument, or a projection of it) and `holds` (the result may hold the parameter
in a field: a constructor built over it), and `outside`: it may hold it other
than only inside a field of a state (`SystemState.mk`'s fields, or a state's
field written in place). -/
abbrev RA := Std.HashMap Name (Array (Bool × Bool × Bool))

/-- The `⊑` edges of a body.  `ra` is the alias summary of every body in the
closure; with `failClosed`, a call whose result cannot be decided (an extern, a
closure application) is taken both to be a part of every argument (and of the
closure applied) and to hold each of them. -/
partial def edgesOf (sig : Sig) (ra : RA) (apm : APM) (fnResults : Std.HashSet Name) (defs : Std.HashMap Nat Def) (fn : Name)
    (failClosed : Bool) (joins : Std.HashMap Nat (Array Param)) (b : FnBody) (acc : Array Edge) : Array Edge :=
  let both (acc : Array Edge) (v w : Nat) (k : EdgeKind) : Array Edge := (acc.push ⟨v, w, k⟩).push ⟨w, v, k⟩
  let vars (ys : Array Arg) : Array Nat := ys.filterMap argVar
  let callBoth (acc : Array Edge) (x y : Nat) : Array Edge := (acc.push ⟨x, y, .call⟩).push ⟨y, x, .held true⟩
  let byParams (acc : Array Edge) (x : Nat) (c : Name) (ys : Array Arg) (s k : Nat) : Array Edge :=
    (List.range ys.size).foldl (fun a i =>
      if s ≤ i then
        let (pt, hd, out) := (ra.getD c #[]).getD (i - s + k) (false, false, false)
        match ys[i]! with
        | .var y =>
          let a := if pt then a.push ⟨x, y.idx, .call⟩ else a
          if hd then a.push ⟨y.idx, x, .held out⟩ else a
        | _ => a
      else a) acc
  match b with
  | .vdecl x _ e k =>
    let acc := match e with
      | .proj i w =>
        let acc := acc.push ⟨x.idx, w.idx, .proj⟩
        -- a field read from a constructor built here is that constructor's argument
        match defs.get? w.idx with
        | some (.expr (.ctor _ ys)) | some (.expr (.reuse _ _ _ ys)) => match ys[i]? with
          | some (.var y) => both acc x.idx y.idx .join
          | _ => acc
        | _ => acc
      | .ctor ci ys | .reuse _ ci _ ys =>
        (vars ys).foldl (fun a y => a.push ⟨y, x.idx, .ctor (ci.name == ssName)⟩) acc
      | .box _ w | .unbox w => both acc x.idx w.idx .join
      | .fap c ys => match sig.get? c with
        | some (_, true) => byParams acc x.idx c ys 0 0
        -- an extern its signature decides
        | _ => if ra.contains c then byParams acc x.idx c ys 0 0 else if failClosed then (vars ys).foldl (fun a y => callBoth a x.idx y) acc else acc
      | .pap _ ys => (vars ys).foldl (fun a y => a.push ⟨y, x.idx, .held true⟩) acc
      | .ap y ys =>
        -- the closure's result may be a value it captured
        let acc := if failClosed then acc.push ⟨x.idx, y.idx, .call⟩ else acc
        -- an application that builds a closure holds what it captured, as a `pap` does
        let acc := if buildsClosure sig apm fnResults fn x e then (vars ys).foldl (fun a y => a.push ⟨y, x.idx, .held true⟩) acc else acc
        match apm.get? (fn, x.idx) with
        | some ts => ts.foldl (fun a (c, s, k) =>
            if c == anyCallee then (if failClosed then (vars ys).foldl (fun a y => callBoth a x.idx y) a else a)
            else byParams a x.idx c ys s k) acc
        | none => if failClosed then (vars ys).foldl (fun a y => callBoth a x.idx y) acc else acc
      | _ => acc
    edgesOf sig ra apm fnResults defs fn failClosed joins k acc
  | .set x _ (.var y) k => edgesOf sig ra apm fnResults defs fn failClosed joins k (acc.push ⟨y.idx, x.idx, .setField⟩)
  | .jdecl j xs v k =>
    let joins := joins.insert j.idx xs
    edgesOf sig ra apm fnResults defs fn failClosed joins k (edgesOf sig ra apm fnResults defs fn failClosed joins v acc)
  | .case _ _ _ cs => cs.foldl (fun a alt => edgesOf sig ra apm fnResults defs fn failClosed joins alt.body a) acc
  | .jmp j ys =>
    match joins.get? j.idx with
    | some xs => (xs.zip ys).foldl (fun a (p, y) => match y with
        | .var y => both a p.x.idx y.idx .join | _ => a) acc
    | none => acc
  | .ret _ | .unreachable => acc
  | k => edgesOf sig ra apm fnResults defs fn failClosed joins k.body acc

/-- A body's edges, without the variables whose type is a scalar (they hold no cell). -/
def bodyEdges (sig : Sig) (ra : RA) (apm : APM) (fnResults : Std.HashSet Name) (fn : Name) (failClosed : Bool)
    (info : DeclInfo) (b : FnBody) : Array Edge :=
  (edgesOf sig ra apm fnResults info.defs fn failClosed {} b #[]).filter fun e =>
    !info.scalars.contains e.part && !info.scalars.contains e.whole

/-- The variables `xs` reach by following edges from part to whole. -/
def upward (es : Array Edge) (xs : Array Nat) : Std.HashSet Nat := Id.run do
  let mut adj : Std.HashMap Nat (Array Nat) := {}
  for e in es do
    adj := adj.insert e.part ((adj.getD e.part #[]).push e.whole)
  let mut seen : Std.HashSet Nat := {}
  let mut work := xs.toList
  while !work.isEmpty do
    let x := work.head!
    work := work.tail!
    if seen.contains x then continue
    seen := seen.insert x
    work := (adj.getD x #[]).toList ++ work
  return seen

/-- The alias summary of every body, to a fixpoint: a parameter is `part`-aliased
when a returned variable reaches it upward (the result is it or inside it), and
`holds`-aliased when it reaches a returned variable upward (the result holds it). -/
def aliasSummaries (fdecls : Array Decl) (sig : Sig) (infos : Std.HashMap Name DeclInfo)
    (apm : APM) (fnResults : Std.HashSet Name) (ssTargets : Name → Std.HashSet Nat) (failClosed : Bool) (externs : RA) : RA := Id.run do
  let mut ra : RA := externs
  for d in fdecls do ra := ra.insert d.name (d.params.map fun _ => (false, false, false))
  let mut changed := true
  while changed do
    changed := false
    for d in fdecls do
      if let .fdecl n ps _ b _ := d then
        let info := infos.getD n {}
        let es := bodyEdges sig ra apm fnResults n failClosed info b
        let st := ssTargets n
        let outside := es.filter fun e => match e.kind with
          | .ctor true | .held false => false
          | .setField | .proj => !st.contains e.whole
          | _ => true
        let fromRets := upward es info.rets
        let v := ps.map fun p =>
          if info.scalars.contains p.x.idx then (false, false, false) else
          (fromRets.contains p.x.idx, info.rets.any (upward es #[p.x.idx]).contains,
           info.rets.any (upward outside #[p.x.idx]).contains)
        if v != ra.getD n #[] then ra := ra.insert n v; changed := true
  return ra

/-- The `⊑` edges of a body as one graph of what may share storage, by
variable: `up` from a part to the values that may hold it, `down` from a value
to its parts, each step marked when it is an alias step (a call's result, a
held argument, the same value under another name).  A call's result may *be*
the argument it is a part of, so a call step goes both ways.  Every edge is
kept: a container whose own type cannot be written may still hold a value
that can, and a field read out without a count-up may still be shared by a
callee or a join point that takes it.  Precision is the report's (`siteHolds`),
never the relation's. -/
structure ShareGraph where
  up : Std.HashMap Nat (Array (Nat × Bool)) := {}
  down : Std.HashMap Nat (Array (Nat × Bool)) := {}

def shareGraph (es : Array Edge) : ShareGraph := Id.run do
  let push (m : Std.HashMap Nat (Array (Nat × Bool))) (k v : Nat) (al : Bool) :=
    m.insert k ((m.getD k #[]).push (v, al))
  let mut g : ShareGraph := {}
  for e in es do
    let al := match e.kind with | .call | .held _ | .join => true | _ => false
    g := { up := push g.up e.part e.whole al, down := push g.down e.whole e.part al }
    if e.kind == .call then
      g := { up := push g.up e.whole e.part true, down := push g.down e.part e.whole true }
  return g

/-- The variables that may share storage with `a` where that storage may
contain the state: those with a part in common with it, found as its parts
(down) and then every value that may hold one of them (up), which covers its
parents, its fields and its siblings through an alias.  The storage they
share is a part of every value on the path, so it may contain the state only
where every one of them may (`free`: the values whose type shows they cannot;
a value whose type is not known may, failing closed).  Only variables bound before
the call count (a later one, the call's own result among them, relates values
only after it).  Each comes with whether every such path to it crosses an
alias step (`true`: an `alias`; `false`: a `field`). -/
def sharers (g : ShareGraph) (free bound : Std.HashSet Nat) (a : Nat) : Std.HashMap Nat Bool := Id.run do
  let mut seen : Std.HashSet (Nat × Bool × Bool × Bool) := {}
  let mut work : List (Nat × Bool × Bool × Bool) := [(a, true, false, !free.contains a)]
  let mut out : Std.HashMap Nat Bool := {}
  while !work.isEmpty do
    let item@(x, goingDown, al, st) := work.head!
    work := work.tail!
    if seen.contains item then continue
    seen := seen.insert item
    if x != a && st then out := out.insert x (al && out.getD x true)
    let step (w : Nat) : Bool := st && !free.contains w
    if goingDown then
      for (w, k) in g.down.getD x #[] do
        if bound.contains w then work := (w, true, al || k, step w) :: work
    -- every part found, `a` itself among them, may be held by another value
    for (w, k) in g.up.getD x #[] do
      if bound.contains w then work := (w, false, al || k, step w) :: work
  return out

/-- The variables live in `k`: free in it or in a join point it may jump to. -/
def liveSet (jb : Std.HashMap Nat FnBody) (k : FnBody) : Std.HashSet Nat := Id.run do
  let mut out : Std.HashSet Nat := {}
  let mut seen : Std.HashSet Nat := {}
  let mut work : List FnBody := [k]
  while !work.isEmpty do
    let c := work.head!
    work := work.tail!
    for x in c.freeIndices do out := out.insert x
    for j in jmps c #[] do
      if !seen.contains j then
        seen := seen.insert j
        if let some v := jb.get? j then work := v :: work
  return out

/-- The holds at each call.  One liveness: a variable is live after the call
when the rest of the body (or a join point it may jump to) uses it, or it is a
borrowed parameter (the caller holds it); the call's own result is not.  Each
value the call passes at a destructive position is counted once: `capture`
where the call builds a closure over the state there; `state` where it is
itself live at a destructive position of the state; otherwise `field` or
`alias` where another live variable may share storage with it (`sharers`),
at a destructive position of the state or of its own value (`pdAny`). -/
partial def siteHolds (sig : Sig) (apm : APM) (fnResults : Std.HashSet Name) (pd pdAny : PD) (fn : Name)
    (g : ShareGraph) (fixed free borrowed : Std.HashSet Nat) (bound : Std.HashSet Nat) (jb : Std.HashMap Nat FnBody)
    (b : FnBody) (acc : Array Hit) : Array Hit :=
  match b with
  | .vdecl r _ e k =>
    let ofState := destrArgs sig pd apm fn r e
    let ds := (ofState ++ destrArgs sig pdAny apm fn r e true).foldl (fun a ca =>
      if a.any (fun (c, x) => c == ca.1 && x == ca.2) then a else a.push ca) #[]
    let acc := if ds.isEmpty then acc else Id.run do
      let ls := liveSet jb k
      let live (x : Nat) : Bool := x != r.idx && (borrowed.contains x || ls.contains x)
      let closure := buildsClosure sig apm fnResults fn r e
      let mut acc := acc
      for (c, a) in ds do
        -- the one precision: a value whose own mono type cannot be written in
        -- place meets no write there, whatever shares storage with it
        if fixed.contains a.idx then continue
        let site : Hit := { f := fn, g := c, kind := "", site := r.idx, arg := a.idx }
        if ofState.any (fun (c', x) => c' == c && x == a) && (closure || live a.idx) then
          let kind := if closure then "capture" else "state"
          acc := acc.push { site with kind, detail := kind }
          continue
        let sh := (sharers g free bound a.idx).toList.filter (live ·.1)
        if let some (w, _) := sh.find? (!·.2) then
          acc := acc.push { site with kind := "field", detail := "field (shares storage)", rel := w }
        else if let some (w, _) := sh.head? then
          acc := acc.push { site with kind := "alias", detail := "alias (shares storage)", rel := w }
      return acc
    siteHolds sig apm fnResults pd pdAny fn g fixed free borrowed (bound.insert r.idx) jb k acc
  | .jdecl j xs v k =>
    let jb := jb.insert j.idx v
    let inner := xs.foldl (fun s p => s.insert p.x.idx) bound
    siteHolds sig apm fnResults pd pdAny fn g fixed free borrowed bound jb k
      (siteHolds sig apm fnResults pd pdAny fn g fixed free borrowed inner jb v acc)
  | .case _ _ _ cs => cs.foldl (fun a alt => siteHolds sig apm fnResults pd pdAny fn g fixed free borrowed bound jb alt.body a) acc
  | .ret _ | .jmp _ _ | .unreachable => acc
  | k => siteHolds sig apm fnResults pd pdAny fn g fixed free borrowed bound jb k.body acc
end SeLe4n.Testing.StateHoldAnalysis

namespace SeLe4n.Testing.StateHoldAnalysis
open Lean.Compiler

/-- The argument types of each closure application in a mono-phase body: an
application of a local (`.fvar`, which `toIR` lowers to an `ap`), and the
arguments past a constant's arity (an over-application, which `toIR` lowers to
an `fap` and an `ap` on its result).  An argument whose type the body does not
record is given a loose bound variable, which `mayHoldState` counts as holding
the state. -/
partial def monoClosureArgs (arity : Name → Option Nat) (c : LCNF.Code)
    (tys : Std.HashMap FVarId Lean.Expr) (acc : Array (Array Lean.Expr)) : Array (Array Lean.Expr) :=
  let addPs (tys : Std.HashMap FVarId Lean.Expr) (ps : Array LCNF.Param) :=
    ps.foldl (fun m p => m.insert p.fvarId p.type) tys
  let argTys (tys : Std.HashMap FVarId Lean.Expr) (as : Array LCNF.Arg) : Array Lean.Expr :=
    as.filterMap fun | .fvar a => some ((tys.get? a).getD (.bvar 0)) | _ => none
  match c with
  | .let d k =>
    let acc := match d.value with
      | .fvar _ args => acc.push (argTys tys args)
      | .const n _ args => match arity n with
        | some p => if args.size > p then acc.push (argTys tys (args.extract p args.size)) else acc
        | none => acc
      | _ => acc
    monoClosureArgs arity k (tys.insert d.fvarId d.type) acc
  | .fun d k | .jp d k =>
    let acc := monoClosureArgs arity d.value (addPs tys d.params) acc
    monoClosureArgs arity k (tys.insert d.fvarId d.type) acc
  | .cases cs => cs.alts.foldl (fun acc alt => match alt with
      | .alt _ ps k => monoClosureArgs arity k (addPs tys ps) acc
      | .default k => monoClosureArgs arity k tys acc) acc
  | _ => acc

/-- The result types of each closure application in a mono-phase body (the same
applications `monoClosureArgs` reads). -/
partial def monoClosureResults (arity : Name → Option Nat) (c : LCNF.Code) (acc : Array Lean.Expr) :
    Array Lean.Expr :=
  match c with
  | .let d k =>
    let acc := match d.value with
      | .fvar .. => acc.push d.type
      | .const n _ args => match arity n with
        | some p => if args.size > p then acc.push d.type else acc
        | none => acc
      | _ => acc
    monoClosureResults arity k acc
  | .fun d k | .jp d k => monoClosureResults arity k (monoClosureResults arity d.value acc)
  | .cases cs => cs.alts.foldl (fun acc alt => match alt with
      | .alt _ _ k | .default k => monoClosureResults arity k acc) acc
  | _ => acc

/-- May some closure application of this mono body return a function (and so,
under-applied, build a closure)?  `true` unless every result's type is headed by
a type constant: a function type, `lcAny` (a type variable) or anything else
counts; no mono body counts. -/
def monoClosureMayReturnFn (arity : Name → Option Nat) (d? : Option LCNF.Decl) : CoreM Bool := do
  let some d := d? | return true
  let .code c := d.value | return true
  for t in monoClosureResults arity c #[] do
    let t ← unfoldHead t
    match t.getAppFn with
    | .const n _ => if n == ``lcAny then return true
    | _ => return true
  return false

/-- How a declaration's closure applications (`ap`) are decided. -/
inductive ApClass where
  /-- no application passes an argument whose mono type may hold the state, so
  none can be a hold whatever its callee -/
  | byType
  /-- some may: each `ap` of the declaration must be resolved by flow -/
  | byFlow
  /-- the compiler recorded no mono body for it: each `ap` fails closed -/
  | noMono
  deriving BEq, Inhabited

/-- Classify a declaration's closure applications by its mono body's argument types. -/
def classifyAps (arity : Name → Option Nat) (d? : Option LCNF.Decl) :
    StateRefT (Std.HashMap Name Bool) CoreM ApClass := do
  let some d := d? | return .noMono
  let .code c := d.value | return .noMono
  let apps := monoClosureArgs arity c (d.params.foldl (fun m p => m.insert p.fvarId p.type) {}) #[]
  for a in apps do
    for t in a do
      if ← mayHoldState t then return .byFlow
  return .byType

/-- The mono body a declaration's IR was lowered from: a `_boxed` wrapper's is
its base declaration's. -/
def monoNameOf (c : Name) : Name :=
  match c with
  | .str p "_boxed" => p
  | _ => c

partial def countAps (b : FnBody) : Nat :=
  match b with
  | .vdecl _ _ e k => (match e with | .ap .. => 1 | _ => 0) + countAps k
  | .jdecl _ _ v k => countAps v + countAps k
  | .case _ _ _ cs => cs.foldl (fun a alt => a + countAps alt.body) 0
  | .ret _ | .jmp _ _ | .unreachable => 0
  | k => countAps k.body

/-- Every `pap c ys` of a body, as (c, ys.size). -/
partial def paps (b : FnBody) (acc : Array (Name × Nat)) : Array (Name × Nat) :=
  match b with
  | .vdecl _ _ e k =>
    let acc := match e with | .pap c ys => acc.push (c, ys.size) | _ => acc
    paps k acc
  | .jdecl _ _ v k => paps k (paps v acc)
  | .case _ _ _ cs => cs.foldl (fun a alt => paps alt.body a) acc
  | .ret _ | .jmp _ _ | .unreachable => acc
  | k => paps k.body acc

/-- A closure application the gate cannot decide: the gate fails on it. -/
structure Unresolved where
  decl : Name
  var : Nat
  reason : String

structure Report where
  decls : Nat
  apSites : Nat
  byType : Nat
  byFlow : Nat
  /-- taken at their worst callee, which would make no hold: no argument stays live -/
  byLiveness : Nat
  unresolved : Array Unresolved
  /-- the declarations whose applications type alone does not decide, and how
  many of their sites flow resolved -/
  flowDecls : Array (Name × Nat × Nat)
  holds : Array Hit
  rounds : Nat
  /-- the alias summary: (declaration, parameter) positions whose result may
  alias the parameter, in all and as the bodies alone decide them (the rest are
  there only because an extern's or a closure's result was taken to alias
  every argument) -/
  aliasPositions : Nat := 0
  /-- externs whose signature does not line up with their IR parameters: each
  call's result is taken to alias every argument -/
  externsUndecided : Nat := 0
  externsDecided : Nat := 0
  aliasDecided : Nat := 0
  /-- the parameter positions summarised -/
  aliasOf : Nat := 0
  /-- each declaration's destructive positions: the state's, any value's own,
  and its alias summary (for `--explain`) -/
  pd : PD := {}
  pdAny : PD := {}
  ra : RA := {}

def callCount (c : Calls) : Nat := c.fold (fun a _ v => a + v.size) 0

/-- The hold analysis over a closed set of IR declarations (bodies and externs).
`mono` gives each declaration's mono-phase body, which decides its closure
applications by type; the rest are resolved by flow or reported unresolved. -/
def analyseDecls (decls : Array Decl) (roots : Std.HashSet Name)
    (mono : Name → CoreM (Option LCNF.Decl)) (pathLimit : Nat := 3) : CoreM Report := do
  let mut sig : Sig := {}
  for d in decls do
    match d with
    | .fdecl n ps _ _ _ => sig := sig.insert n (ps, true)
    | .extern n ps _ _ => sig := sig.insert n (ps, false)
  let arity : Name → Option Nat := fun c => (sig.get? c).map (·.1.size)
  let mut infos : Std.HashMap Name DeclInfo := {}
  let mut calls : Calls := {}
  let mut minCap : Std.HashMap Name Nat := {}
  for d in decls do
    if let .fdecl n ps _ b _ := d then
      let info := DeclInfo.ofDecl ps b
      infos := infos.insert n info
      for (_, e) in info.defs.toList do
        match e with
        | .expr (.fap c ys) | .expr (.pap c ys) => calls := calls.insert c ((calls.getD c #[]).push (n, 0, ys))
        | _ => pure ()
      for (c, k) in paps b #[] do
        minCap := minCap.insert c (min k (minCap.getD c k))
  -- an applier outside the closure may fill a closure's open parameters
  let mut memo : Std.HashMap Name Bool := {}
  let mut openParams : Std.HashMap Name (Array Bool) := {}
  for (c, k) in minCap.toList do
    let ps := (sig.get? c).map (·.1) |>.getD #[]
    let md ← mono (monoNameOf c)
    let mut v : Array Bool := #[]
    for i in [0:ps.size] do
      if i < k then v := v.push false; continue
      match md with
      | some d =>
        if d.params.size == ps.size then
          let (b, m) ← (mayHoldWith false d.params[i]!.type).run memo
          memo := m
          v := v.push b
        else v := v.push true
      | none => v := v.push true
    openParams := openParams.insert c v
  -- classify every closure application by its declaration's mono argument types
  let mut apSites := 0
  let mut byType := 0
  let mut flowSites : Array (Name × Nat × Nat × Array Arg) := #[]
  let mut unresolved : Array Unresolved := #[]
  for (f, info) in infos.toList do
    if info.aps.isEmpty then continue
    apSites := apSites + info.aps.size
    let (cls, m) ← (classifyAps arity (← mono f)).run memo
    memo := m
    match cls with
    | .byType => byType := byType + info.aps.size
    | .noMono => for (r, _, _) in info.aps do unresolved := unresolved.push ⟨f, r, "no mono body"⟩
    | .byFlow => for (r, x, ys) in info.aps do flowSites := flowSites.push (f, r, x, ys)
  -- resolve the rest by flow, to a fixpoint over the call edges they add
  let calls0 := calls
  let mut rs : RS := {}
  let mut rounds := 0
  let mut apm : APM := {}
  let mut flowUnres : Array Unresolved := #[]
  repeat
    rounds := rounds + 1
    let ctx : Ctx := { sig, infos, calls, roots, pathLimit, openParams }
    apm := {}
    flowUnres := #[]
    let mut next := calls0
    rs := { rs with done := {}, changed := false, whys := {} }
    for (f, r, x, ys) in flowSites do
      let (res, rs') ← ((query f x []).run ctx).run rs
      rs := rs'
      -- decided by flow only when every closure that reaches it is one the
      -- compiled code builds: a closure from outside (known by its type alone)
      -- runs code the gate cannot see, so it is taken at the worst callee
      let ok := match res with
        | some v => !v.labels.isEmpty && v.types.isEmpty && v.labels.all fun (c, k) => match sig.get? c with
            | some (ps, _) => k + ys.size ≤ ps.size | none => false
        | none => false
      if ok then
        let ls := (res.getD {}).labels
        apm := apm.insert (f, r) (ls.map fun (c, k) => (c, 0, k))
        for (c, k) in ls do
          next := next.insert c ((next.getD c #[]).push (f, k, ys))
      else
        let w := match res with
          | none => (rs.whys.toList.map (·.1)).headD "unresolved"
          | some v => if v.size == 0 then "no closure reaches it"
              else if !v.types.isEmpty then "a closure from outside the compiled code reaches it"
              else "a callee takes more arguments than it is given"
        flowUnres := flowUnres.push ⟨f, r, w⟩
    let grew := callCount next != callCount calls
    calls := next
    if !rs.changed && !grew then break
  -- an application neither decides is taken at its worst callee, which consumes
  -- every argument; it is decided only when that callee would make no hold there
  for u in flowUnres do apm := apm.insert (u.decl, u.var) #[(anyCallee, 0, 0)]
  -- the declarations whose worst-callee applications may build a closure
  let mut fnResults : Std.HashSet Name := {}
  for u in flowUnres do
    if !fnResults.contains u.decl then
      if ← monoClosureMayReturnFn arity (← mono (monoNameOf u.decl)) then
        fnResults := fnResults.insert u.decl
  -- the alias summaries (and, for coverage, what the bodies alone decide)
  let fdecls := decls.filter fun | .fdecl .. => true | _ => false
  -- the variables a body writes as the state in place: their field writes
  -- (`set`) are the state's fields, not the state
  let mut ssT : Std.HashMap Name (Std.HashSet Nat) := {}
  for d in fdecls do
    if let .fdecl n _ _ b _ := d then
      if mentionsSS b then ssT := ssT.insert n (stateTargets b {} {})
  let ssTargets (n : Name) : Std.HashSet Nat := ssT.getD n {}
  -- the externs' summaries, from their signatures
  let mut externRA : RA := {}
  let mut externDW : Std.HashMap Name (Array Bool) := {}
  let mut externsUndecided := 0
  let mut writtenBuiltins : Array Name := #[]
  for d in decls do
    if let .extern n ps _ _ := d then
      let (r, m) ← (externSummary n ps).run memo
      memo := m
      match r with
      | some (a, w, ws) =>
        externRA := externRA.insert n a; externDW := externDW.insert n w
        writtenBuiltins := writtenBuiltins ++ ws
      | none => externsUndecided := externsUndecided + 1
  let ra := aliasSummaries fdecls sig infos apm fnResults ssTargets true externRA
  let raDecided := aliasSummaries fdecls sig infos apm fnResults ssTargets false externRA
  let mut edges : Std.HashMap Name (Array Edge) := {}
  for d in fdecls do
    if let .fdecl n _ _ b _ := d then edges := edges.insert n (bodyEdges sig ra apm fnResults n true (infos.getD n {}) b)
  -- a destructive use reaches what the value may alias: a call's result and the
  -- argument it may return (both ways), and a constructor's fields from the value
  -- it builds (except `SystemState.mk`'s, for the state's own positions)
  let spread (n : Name) (anyType : Bool) : Array (Nat × Nat) :=
    (edges.getD n #[]).foldl (fun a e => match e.kind with
      | .call => a.push (e.part, e.whole)
      | .held out => if anyType || out then a.push (e.whole, e.part) else a
      | .ctor st => if anyType || !st then a.push (e.whole, e.part) else a
      | .setField => if anyType || !(ssTargets n).contains e.whole then a.push (e.whole, e.part) else a
      | _ => a) #[]
  -- the destructive-position fixpoints: the state's, then any value's own
  let mut pd : PD := {}
  let mut pdAny : PD := {}
  for d in decls do
    match d with
    | .fdecl n ps _ _ _ =>
      pd := pd.insert n (ps.map fun _ => false); pdAny := pdAny.insert n (ps.map fun _ => false)
    | .extern n ps _ _ =>
      -- an extern's body is not seen: its signature decides what it may write,
      -- and where it does not line up, each owned object it takes may be written
      pdAny := pdAny.insert n ((externDW.get? n).getD (ps.map fun p => !p.borrow && !p.ty.isScalar))
  -- a parameter whose mono type cannot be written in place is no destructive
  -- position of its own value (a `Nat`, a `ThreadId`): the mono body's types,
  -- where its parameters line up with the IR's
  -- and one whose mono type cannot carry the state is no destructive position of
  -- the state (a field-insensitive spread reaches every part a value holds)
  let mut writable : Std.HashMap Name (Array Bool) := {}
  let mut carries : Std.HashMap Name (Array Bool) := {}
  for d in fdecls do
    if let .fdecl n ps _ _ _ := d then
      match ← mono (monoNameOf n) with
        | some md =>
          if md.params.size == ps.size then
            writable := writable.insert n (← md.params.mapM fun p => mayBeWritten writtenBuiltins p.type)
            let mut c : Array Bool := #[]
            for p in md.params do
              let (h, m) ← (mayHoldState p.type).run memo
              memo := m
              c := c.push h
            carries := carries.insert n c
        | none => pure ()
  for anyType in [false, true] do
    let mut changed := true
    while changed do
      changed := false
      for d in fdecls do
        if let .fdecl n ps _ b _ := d then
          let cur := if anyType then pdAny else pd
          let fs := facts sig apm n (mentionsSS b) cur {} {} b {} anyType
          let s := destrSet { fs with edges := fs.edges ++ spread n anyType }
          let w := (if anyType then writable else carries).getD n #[]
          let v := ps.zipIdx.map fun (p, i) => !p.borrow && s.contains p.x.idx && w.getD i true
          if v != cur.getD n #[] then
            changed := true
            if anyType then pdAny := pdAny.insert n v else pd := pd.insert n v
  -- the variables whose mono type cannot be written in place: a parameter of
  -- such a type, or a call's result whose callee's mono result type is one;
  -- any other variable (a projection, a constructor, a closure's result) counts
  -- as writable.  And the variables whose type cannot carry the state
  -- (`stateFree`, by `mayHoldState`): a parameter of such a mono type, a call's
  -- result whose callee's mono result type is one, a constructor of a type
  -- without parameters that is one, a projection whose parent's field types
  -- all are, and a value built only from such values; any other variable may
  -- carry it (failing closed)
  let mut resultFixed : Std.HashMap Name Bool := {}
  let mut resultTy : Std.HashMap Name (Option Lean.Expr) := {}
  let mut fixedVars : Std.HashMap Name (Std.HashSet Nat) := {}
  let mut stateFree : Std.HashMap Name (Std.HashSet Nat) := {}
  for d in fdecls do
    if let .fdecl n ps _ _ _ := d then
      let info := infos.getD n {}
      let w := writable.getD n #[]
      let mut fx : Std.HashSet Nat := {}
      -- the Lean types a variable may have, where its definition shows them
      let mut tys : Std.HashMap Nat (Array Lean.Expr) := {}
      let md? ← mono (monoNameOf n)
      for (x, df) in info.defs.toList do
        match df with
        | .param i =>
          if !(w.getD i true) then fx := fx.insert x
          if let some md := md? then
            if md.params.size == ps.size then tys := tys.insert x #[md.params[i]!.type]
        | .expr (.ctor ci _) | .expr (.reuse _ ci _ _) =>
          if let some (.ctorInfo cinfo) := (← getEnv).find? ci.name then
            if cinfo.numParams == 0 && cinfo.levelParams.isEmpty then tys := tys.insert x #[.const cinfo.induct []]
        | .expr (.fap c ys) =>
          let r ← match resultTy.get? c with
            | some r => pure r
            | none => do
              let r ← match ← mono (monoNameOf c) with
                | some md =>
                  if md.params.size == ((sig.get? c).map (·.1.size)).getD 0 && ys.size == md.params.size then
                    let (body, bts) := peelUpTo md.type md.params.size
                    if bts.size == md.params.size && !body.hasLooseBVars && !hasPlaceholder body then pure (some body)
                    else pure none
                  else pure none
                | none => pure none
              pure r
          resultTy := resultTy.insert c r
          if let some ty := r then tys := tys.insert x #[ty]
          let r ← match resultFixed.get? c with
            | some r => pure r
            | none => do
              let r ← match ← mono (monoNameOf c) with
                | some md =>
                  if md.params.size == ((sig.get? c).map (·.1.size)).getD 0 && ys.size == md.params.size then
                    let (body, bts) := peelUpTo md.type md.params.size
                    if bts.size == md.params.size && !body.hasLooseBVars then
                      pure !(← mayBeWritten writtenBuiltins body)
                    else pure false
                  else pure false
                | none => pure false
              pure r
          resultFixed := resultFixed.insert c r
          if r then fx := fx.insert x
        | _ => pure ()
      -- a projection's types are its parent's field types, to a fixpoint
      let mut grew := true
      while grew do
        grew := false
        for (x, df) in info.defs.toList do
          if tys.contains x then continue
          if let .expr (.proj i y) := df then
            if let some pt := tys.get? y.idx then
              let mut fts : Option (Array Lean.Expr) := some #[]
              for t in pt do
                match fts, ← typesAt t [i] with
                | some a, some b => fts := some (a ++ b)
                | _, _ => fts := none
              -- no constructor with that field: the types do not line up
              if let some a := fts then
                if !a.isEmpty then
                  tys := tys.insert x a
                  grew := true
      let mut sf : Std.HashSet Nat := {}
      for (x, ts) in tys.toList do
        let mut free := true
        for t in ts do
          let (h, m) ← (mayHoldState t).run memo
          memo := m
          if h then free := false
        if free then sf := sf.insert x
      -- a value built from state-free values holds none: a constructor of
      -- them, a reset or box of one, a join parameter every jump passes one
      -- (a least fixpoint, so a value only a loop defines stays closed)
      let argsFree (s : Std.HashSet Nat) (ys : Array Arg) : Bool :=
        ys.all fun | .var y => s.contains y.idx || info.scalars.contains y.idx | _ => true
      let mut more := true
      while more do
        more := false
        for (x, df) in info.defs.toList do
          if sf.contains x then continue
          let free := match df with
            | .expr (.ctor _ ys) | .expr (.reuse _ _ _ ys) => argsFree sf ys
            | .expr (.reset _ y) | .expr (.box _ y) | .expr (.unbox y) => sf.contains y.idx
            | .join args => !args.isEmpty && argsFree sf args
            | _ => false
          if free then sf := sf.insert x; more := true
      fixedVars := fixedVars.insert n fx
      stateFree := stateFree.insert n sf
  let mut all : Array Hit := #[]
  for d in fdecls do
    if let .fdecl n ps _ b _ := d then
      let borrowed : Std.HashSet Nat := ps.foldl (fun s p => if p.borrow then s.insert p.x.idx else s) {}
      all := siteHolds sig apm fnResults pd pdAny n (shareGraph (edges.getD n #[])) (fixedVars.getD n {}) (stateFree.getD n {}) borrowed
        (ps.foldl (fun s p => s.insert p.x.idx) {}) {} b all
  let worst := all.filter (·.g == anyCallee)
  let byLiveness := flowUnres.filter fun u => !worst.any fun h => h.f == u.decl && h.site == u.var
  for u in flowUnres do
    if worst.any (fun h => h.f == u.decl && h.site == u.var) then
      unresolved := unresolved.push { u with reason := s!"{u.reason}; its worst callee would hold the state" }
  return { decls := fdecls.size, apSites, byType, byFlow := flowSites.size - flowUnres.size,
           byLiveness := byLiveness.size, unresolved,
           flowDecls := (flowSites.map (·.1)).toList.eraseDups.toArray.map fun f =>
             (f, (flowSites.filter (·.1 == f)).size, (flowSites.filter fun x => x.1 == f && apm.contains (f, x.2.1) && !(flowUnres.any fun u => u.decl == f && u.var == x.2.1)).size), holds := all.filter (·.g != anyCallee), rounds,
           aliasPositions := ra.fold (fun a _ v => a + (v.filter fun (x, y, _) => x || y).size) 0,
           aliasDecided := raDecided.fold (fun a _ v => a + (v.filter fun (x, y, _) => x || y).size) 0,
           aliasOf := ra.fold (fun a _ v => a + v.size) 0, pd, pdAny, ra,
           externsUndecided, externsDecided := externRA.size }

/-- The IR declarations the committing exports reach through the compiled code's
own calls (`fap`, `pap`): the code that runs.  A `@[csimp]`-replaced
specification is in it exactly where compiled code still calls it. -/
def irClosure (env : Environment) (roots : Array Name) : Array Decl := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut work := roots.toList
  let mut out : Array Decl := #[]
  while !work.isEmpty do
    let c := work.head!
    work := work.tail!
    if seen.contains c then continue
    seen := seen.insert c
    match findEnvDecl env c with
    | some d@(.fdecl _ _ _ b _) => out := out.push d; work := (callees b #[]).toList ++ work
    | some d => out := out.push d
    | none => pure ()
  return out

/-- One pinned hold: `count` calls in `caller` that pass the state (or, for
`field`, the state while a field read from it stays live; for `capture`, a
closure built over it) at a destructive position of `callee`. -/
structure PinnedHold where
  kind : String
  /-- the IR declaration's name as the compiler prints it -/
  caller : String
  callee : String
  count : Nat
  deriving BEq, Inhabited, Repr

def PinnedHold.key (p : PinnedHold) : String × String × String := (p.kind, p.caller, p.callee)

/-- The holds found, counted per (kind, caller, callee), in a fixed order. -/
def tally (hs : Array Hit) : Array PinnedHold := Id.run do
  let mut m : Std.HashMap (String × String × String) Nat := {}
  for h in hs do
    let k := (h.kind, toString h.f, toString h.g)
    m := m.insert k (m.getD k 0 + 1)
  let out := m.toArray.map fun ((k, f, g), n) => ({ kind := k, caller := f, callee := g, count := n } : PinnedHold)
  return out.qsort fun a b => s!"{a.kind} {a.caller} {a.callee}" < s!"{b.kind} {b.caller} {b.callee}"

/-- Both ways: a hold not pinned (or more of them than pinned) and a pinned
entry with fewer holds behind it than it names (an entry with none included). -/
def reconcile (found pinned : Array PinnedHold) : Array String := Id.run do
  let mut out : Array String := #[]
  let pm : Std.HashMap (String × String × String) Nat := pinned.foldl (fun m p => m.insert p.key (m.getD p.key 0 + p.count)) {}
  let fm : Std.HashMap (String × String × String) Nat := found.foldl (fun m p => m.insert p.key p.count) {}
  for p in found do
    let n := pm.getD p.key 0
    if p.count > n then out := out.push s!"NEW HOLD {p.kind} {p.caller} -> {p.callee}: found {p.count}, pinned {n}"
  for p in pinned do
    let n := fm.getD p.key 0
    if n < p.count then out := out.push s!"STALE PIN {p.kind} {p.caller} -> {p.callee}: pinned {p.count}, found {n}"
  for (k, n) in (pinned.foldl (fun m p => m.insert p.key (m.getD p.key 0 + 1)) ({} : Std.HashMap _ Nat)).toList do
    if n > 1 then out := out.push s!"DUPLICATE PIN {k.1} {k.2.1} -> {k.2.2}"
  return out
end SeLe4n.Testing.StateHoldAnalysis
