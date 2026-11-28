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
  /-- variables whose IR type is a scalar: they hold no closure -/
  scalars : Std.HashSet Nat := {}
  rets : Array Nat := #[]
  sets : Array (Nat × Nat × Nat) := #[]
  /-- each `ap` site: (result var, closure var, args) -/
  aps : Array (Nat × Nat × Array Arg) := #[]

def DeclInfo.bind (d : DeclInfo) (x : Nat) (ty : IRType) (df : Def) : DeclInfo :=
  { d with defs := d.defs.insert x df,
           scalars := if ty.isScalar || ty == .void || ty == .erased then d.scalars.insert x else d.scalars }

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
partial def mayHoldWith (state : Bool) (t : Lean.Expr) (seen : List Name := []) : StateRefT (Std.HashMap Name Bool) CoreM Bool := do
  let t ← unfoldHead t
  if t.hasLooseBVars || hasPlaceholder t then return true
  match t with
  | .sort _ | .lit _ => return false
  | .forallE .. => return true
  | _ =>
  let .const c _ := t.getAppFn | return true
  if state && c == kernelStateType then return true
  -- a quotient's value is its carrier's at run time (`Quot.mk` is the identity)
  if c == ``Quot then
    match t.getAppArgs[0]? with
    | some a => return ← mayHoldWith state a seen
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
    if ← mayHoldWith state t.getAppArgs[j] seen then return true
  if seen.contains c then return false
  if let some b := (← get).get? c then return b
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
              if ← mayHoldWith state d (c :: seen) then r := true; break
            ty := b.instantiate1 (.sort .zero)
            k := k + 1
          | _ => break
        if r then break
      pure r
    | some (.ctorInfo _) | some (.thmInfo _) => pure false
    | _ => pure true
  modify (·.insert c r)
  return r

def mayHoldState (t : Lean.Expr) : StateRefT (Std.HashMap Name Bool) CoreM Bool := mayHoldWith true t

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

/-- the (callee, arg) pairs this call passes at a destructive position -/
def destrArgs (sig : Sig) (pd : PD) (apm : APM) (fn : Name) (r : VarId) (e : IR.Expr) : Array (Name × VarId) :=
  match e with
  | .fap c ys | .pap c ys => match pd.get? c with
    | some ps => (ys.zip ps).foldl (fun a (y, d) => match y with
        | .var x => if d then a.push (c, x) else a | _ => a) #[]
    | none => #[]
  | .ap _ ys => match apm.get? (fn, r.idx) with
    | some ts => ts.foldl (fun a (c, s, k) =>
        if c == anyCallee then ys.foldl (fun a y => match y with | .var x => a.push (c, x) | _ => a) a else
        let ps := pd.getD c #[]
        let n := (sig.get? c |>.map (·.1.size)).getD 0
        (List.range ys.size).foldl (fun a i =>
          if s ≤ i && i - s + k < n && ps.getD (i - s + k) false then
            match ys[i]! with | .var x => a.push (c, x) | _ => a
          else a) a) #[]
    | none => #[]
  | _ => #[]

partial def facts (sig : Sig) (apm : APM) (fn : Name) (hasSS : Bool) (pd : PD)
    (joins : Std.HashMap Nat (Array Param)) (resets : Std.HashMap Nat Nat) (b : FnBody) (f : Facts) : Facts :=
  match b with
  | .vdecl y _ e k =>
    let f := match e with
      | .proj _ x => { f with edges := f.edges.push (y.idx, x.idx) }
      | .reuse w i _ _ =>
        if i.name == ssName then match resets.get? w.idx with
          | some x => { f with direct := f.direct.push x } | none => f else f
      | .isShared x => if hasSS && sharedArmBuildsSS y x k then { f with direct := f.direct.push x.idx } else f
      | _ => (destrArgs sig pd apm fn y e).foldl (fun f (_, x) => { f with direct := f.direct.push x.idx }) f
    let resets := match e with | .reset _ x => resets.insert y.idx x.idx | _ => resets
    facts sig apm fn hasSS pd joins resets k f
  | .jdecl j xs v k =>
    let joins := joins.insert j.idx xs
    facts sig apm fn hasSS pd joins resets k (facts sig apm fn hasSS pd joins resets v f)
  | .case _ _ _ cs => cs.foldl (fun f alt => facts sig apm fn hasSS pd joins resets alt.body f) f
  | .jmp j ys =>
    match joins.get? j.idx with
    | some xs => (ys.zip xs).foldl (fun f (a, p) => match argVar a with
        | some x => { f with edges := f.edges.push (p.x.idx, x) } | none => f) f
    | none => f
  | .ret _ | .unreachable => f
  | k => facts sig apm fn hasSS pd joins resets k.body f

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

partial def liveIn (jb : Std.HashMap Nat FnBody) (x : VarId) (b : FnBody) : Bool := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut work : List FnBody := [b]
  while !work.isEmpty do
    let c := work.head!
    work := work.tail!
    if c.hasFreeVar x then return true
    for j in jmps c #[] do
      if !seen.contains j then
        seen := seen.insert j
        if let some v := jb.get? j then work := v :: work
  return false

structure Hit where
  f : Name
  g : Name
  kind : String
  site : Nat := 0

partial def hits (sig : Sig) (apm : APM) (pd : PD) (fn : Name) (jb : Std.HashMap Nat FnBody)
    (po : Array (Nat × Nat)) (b : FnBody) (acc : Array Hit) : Array Hit :=
  match b with
  | .vdecl r _ e k =>
    -- a `pap` that captures the state at a destructive position while the
    -- caller keeps it live is a hold too: the closure's application meets it shared
    let kind := match e with | .pap .. => "capture" | _ => "state"
    let acc := (destrArgs sig pd apm fn r e).foldl (fun acc (c, x) =>
      let acc := if liveIn jb x k || kind == "capture" then acc.push ⟨fn, c, kind, r.idx⟩ else acc
      po.foldl (fun acc (z, w) => if w == x.idx && liveIn jb ⟨z⟩ k
        then acc.push ⟨fn, c, "field", r.idx⟩ else acc) acc) acc
    let po := match e with | .proj _ x => po.push (r.idx, x.idx) | _ => po
    hits sig apm pd fn jb po k acc
  | .jdecl j _ v k => let jb := jb.insert j.idx v; hits sig apm pd fn jb po k (hits sig apm pd fn jb po v acc)
  | .case _ _ _ cs => cs.foldl (fun a alt => hits sig apm pd fn jb po alt.body a) acc
  | .ret _ | .jmp _ _ | .unreachable => acc
  | k => hits sig apm pd fn jb po k.body acc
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
      let mut ok := match res with
        | some v => v.size > 0 && v.labels.all fun (c, k) => match sig.get? c with
            | some (ps, _) => k + ys.size ≤ ps.size | none => false
        | none => false
      if ok then
        for t in (res.getD {}).types do
          let t ← unfoldHead t
          let (_, bts) := peelUpTo t ys.size
          if bts.size < ys.size then ok := false
          for bt in bts do
            let (h, m) ← (mayHoldState bt).run memo
            memo := m
            if h then ok := false
      if ok then
        let ls := (res.getD {}).labels
        apm := apm.insert (f, r) (ls.map fun (c, k) => (c, 0, k))
        for (c, k) in ls do
          next := next.insert c ((next.getD c #[]).push (f, k, ys))
      else
        let w := match res with
          | none => (rs.whys.toList.map (·.1)).headD "unresolved"
          | some v => if v.size == 0 then "no closure reaches it" else "a callee takes the state by type"
        flowUnres := flowUnres.push ⟨f, r, w⟩
    let grew := callCount next != callCount calls
    calls := next
    if !rs.changed && !grew then break
  -- an application neither decides is taken at its worst callee, which consumes
  -- every argument; it is decided only when that callee would make no hold there
  for u in flowUnres do apm := apm.insert (u.decl, u.var) #[(anyCallee, 0, 0)]
  -- the destructive-position fixpoint, then the holds
  let fdecls := decls.filter fun | .fdecl .. => true | _ => false
  let mut pd : PD := {}
  for d in fdecls do pd := pd.insert d.name (d.params.map fun _ => false)
  let mut changed := true
  while changed do
    changed := false
    for d in fdecls do
      if let .fdecl n ps _ b _ := d then
        let s := destrSet (facts sig apm n (mentionsSS b) pd {} {} b {})
        let v := ps.map fun p => !p.borrow && s.contains p.x.idx
        if v != pd.getD n #[] then pd := pd.insert n v; changed := true
  let mut all : Array Hit := #[]
  for d in fdecls do
    if let .fdecl n _ _ b _ := d then all := hits sig apm pd n {} #[] b all
  let worst := all.filter (·.g == anyCallee)
  let byLiveness := flowUnres.filter fun u => !worst.any fun h => h.f == u.decl && h.site == u.var
  for u in flowUnres do
    if worst.any (fun h => h.f == u.decl && h.site == u.var) then
      unresolved := unresolved.push { u with reason := s!"{u.reason}; its worst callee would hold the state" }
  return { decls := fdecls.size, apSites, byType, byFlow := flowSites.size - flowUnres.size,
           byLiveness := byLiveness.size, unresolved,
           flowDecls := (flowSites.map (·.1)).toList.eraseDups.toArray.map fun f =>
             (f, (flowSites.filter (·.1 == f)).size, (flowSites.filter fun x => x.1 == f && apm.contains (f, x.2.1) && !(flowUnres.any fun u => u.decl == f && u.var == x.2.1)).size), holds := all.filter (·.g != anyCallee), rounds }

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
