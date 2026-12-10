/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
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

/-- A declaration's arity, where the code read has it: the one answer every
site asks. -/
def Sig.arity (sig : Sig) (c : Name) : Option Nat := (sig.get? c).map (·.1.size)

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
  /-- the variables the body uses other than by reading them (`escapingUses`) -/
  escaping : Std.HashSet Nat := {}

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

/-- The variables a body uses other than by reading them: every use but a
projection's subject (`proj`, `uproj`, `sproj`, `unbox`), a `case`'s
scrutinee, a uniqueness test and a count change or free.  A cell no such use
names has no other name and is passed to no code, so nothing writes it: what
it was built with is what its fields hold.  Every other use (an argument, a
stored value, a store's target, a jump's or a return's value, a reset)
counts. -/
partial def escapingUses (b : FnBody) (acc : Std.HashSet Nat) : Std.HashSet Nat :=
  let addArgs (acc : Std.HashSet Nat) (ys : Array Arg) : Std.HashSet Nat :=
    ys.foldl (fun a y => match y with | .var x => a.insert x.idx | .erased => a) acc
  match b with
  | .vdecl _ _ e k =>
    let acc := match e with
      | .ctor _ ys | .fap _ ys | .pap _ ys => addArgs acc ys
      | .reuse w _ _ ys => addArgs (acc.insert w.idx) ys
      | .reset _ y | .box _ y => acc.insert y.idx
      | .ap y ys => addArgs (acc.insert y.idx) ys
      | .proj .. | .uproj .. | .sproj .. | .unbox _ | .lit _ | .isShared _ => acc
    escapingUses k acc
  | .jdecl _ _ v k => escapingUses k (escapingUses v acc)
  | .set x _ y k => escapingUses k (addArgs (acc.insert x.idx) #[y])
  | .setTag x _ k | .uset x _ _ k | .sset x _ _ _ _ k => escapingUses k (acc.insert x.idx)
  | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => escapingUses k acc
  | .case _ _ _ cs => cs.foldl (fun a alt => escapingUses alt.body a) acc
  | .jmp _ ys => addArgs acc ys
  | .ret y => addArgs acc #[y]
  | .unreachable => acc

def DeclInfo.ofDecl (ps : Array Param) (b : FnBody) : DeclInfo :=
  { collect {} b (ps.zipIdx.foldl (fun d (p, i) => d.bind p.x.idx p.ty (.param i)) {}) with
    escaping := escapingUses b {} }

/-- Every caller of a declaration: (caller, first parameter covered, arguments). -/
abbrev Calls := Std.HashMap Name (Array (Name × Nat × Array Arg))

structure Ctx where
  sig : Sig
  infos : Std.HashMap Name DeclInfo
  calls : Calls
  /-- Deeper field paths are not followed: the query answers "unresolved". -/
  pathLimit : Nat
  /-- For each declaration code the gate does not see may call (`outsideFrom`:
  a root, an export, an initializer, a closure's target): each parameter such
  a caller may fill with a value that may hold a closure.  Such a parameter is
  never resolved by its known callers alone. -/
  openParams : Std.HashMap Name (Array Bool)
  /-- Every store into an object field anywhere in the code read: (declaration,
  field, stored variable), from each `set` and each `reuse`'s arguments.  A cell
  passed to code may have any of them in its field. -/
  fieldStores : Array (Name × Nat × Nat) := #[]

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
def peelUpTo (ty : Lean.Expr) (n : Nat) (base : Nat := 0) : Lean.Expr × Array Lean.Expr := Id.run do
  let mut t := ty
  let mut bts : Array Lean.Expr := #[]
  for k in [0:n] do
    match t with
    | .forallE _ d b _ => bts := bts.push d; t := b.instantiate1 (placeholder (base + k))
    | _ => break
  return (t, bts)

/-- Peel up to `n` leading binders of `ty` with placeholders, unfolding the head
where it is a definition and no binder is left: an `ST`, `BaseIO`, `EIO` or
`EStateM` action is a function of the world or state its IR declaration takes
as a further parameter (`void` for the world token), so the action's binder
lines up with that parameter.  The body and the binder types. -/
partial def peelUnfolding (ty : Lean.Expr) (n : Nat) (base : Nat := 0) : CoreM (Lean.Expr × Array Lean.Expr) := do
  let (b, bts) := peelUpTo ty n base
  if bts.size == n then return (b, bts)
  let b' ← unfoldHead b
  match b' with
  | .forallE .. =>
    let (rb, rbts) ← peelUnfolding b' (n - bts.size) (base + bts.size)
    return (rb, bts ++ rbts)
  | _ => return (b, bts)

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
  -- a thunk or a task holds a closure at run time (`Unit → α`, until it is
  -- forced or done), which may capture anything, whatever its declared fields;
  -- `NonScalar` and `PNonScalar` are what unsafe code casts any object to
  if c == ``Thunk || c == ``Task || c == ``NonScalar || c == ``PNonScalar then return true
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
            -- a parameter stands for the type argument checked above; a field
            -- that takes a type packs an unknown one, so a later field of that
            -- type may hold anything (a placeholder: `true` wherever it occurs)
            ty := b.instantiate1 (if k ≥ ii.numParams && takesType d then placeholder 0 else .sort .zero)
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
in-place update returns what it wrote), or where it may hold a closure the
extern may run.  `none`: the signature does not line up
with the IR's parameters (the caller then fails closed). -/
def externSummary (c : Name) (ps : Array IR.Param) :
    StateRefT (Std.HashMap Name Bool) CoreM (Option (Array (Bool × Bool × Bool) × Array Bool × Array Name)) := do
  let some ci := (← getEnv).find? c | return none
  let (body, bts) ← peelUnfolding ci.type ps.size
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
      -- a closure the extern is handed (a function, a thunk, a task, or a
      -- value holding one) may run, borrowed or not, and write what it captured
      let runs ← mayHoldWith false (closeVars pt)
      dw := dw.push ((!p.borrow && holds) || runs)
      if (!p.borrow && holds) || runs then
        if let .const h _ := (← unfoldHead pt).getAppFn then written := written.push h
  return some (ra, dw, written)


/-! ## The closure query -/

def arity (c : Name) : QM (Option Nat) := return (← read).sig.arity c

def liftTypes (r : CoreM (Option (Array Lean.Expr))) (w : String) : QM (Option Val) := do
  match ← r with
  | some ts => return some { types := ts }
  | none => why w

/-- The initializer that sets constant `c`, builtin or not: the one answer
both the boundary values (`isBoundary`) and the outside entries
(`analyseDecls`'s `outsideFrom`) read. -/
def initializerOf (env : Environment) (c : Name) : Option Name :=
  (getInitFnNameFor? env c).orElse fun _ => getBuiltinInitFnNameFor? env c

/-- Is `c` a value that enters the compiled code from outside it: an extern, a
constant with no IR, or one an initializer sets? -/
def isBoundary (c : Name) : QM Bool := do
  if (initializerOf (← getEnv) c).isSome then return true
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
      if ((ctx.openParams.get? f).bind (·[i]?)).getD false then why s!"param {f} an unseen caller may supply" else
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
          let own ← match ys[i]? with
            | some (.var y) => query f y.idx p
            | some .erased => pure (some {})
            | none => why s!"a field past the constructor's arguments in {f}"
          -- a cell passed to code, or named again, may have had its field
          -- stored by any store into that field the code makes
          if !info.escaping.contains x then return own
          ctx.fieldStores.foldlM (fun a (g, j, y) =>
            if j == i then return ounion a (← query g y p) else return a) own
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
      -- a scalar read, a literal, a uniqueness test: no closure
      | .uproj .. | .sproj .. | .unbox _ | .lit _ | .isShared _ => pure (some {})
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


abbrev PD := Std.HashMap Name (Array Bool)

def argVar : Arg → Option Nat | .var x => some x.idx | _ => none

/-- The callee a value-level hold names at a closure application whose types
alone decided it (no argument may carry the state, but any may be written). -/
def closureCallee : Name := `«a closure»

/-- the (callee, arg) pairs this call passes at a destructive position.  With
`anyType`, an application its types decided takes every argument destructively:
no flow resolved its callee, which may write any value it is handed. -/
def destrArgs (pd : PD) (apm : APM) (fn : Name) (r : VarId) (e : IR.Expr)
    (anyType : Bool := false) : Array (Name × VarId) :=
  -- a callee with no positions recorded, or a position past them, is
  -- destructive: a failed derivation is not an empty one
  let destr (c : Name) (j : Nat) : Bool := ((pd.get? c).bind (·[j]?)).getD true
  match e with
  | .fap c ys | .pap c ys => (List.range ys.size).foldl (fun a i => match ys[i]! with
      | .var x => if destr c i then a.push (c, x) else a
      | .erased => a) #[]
  | .ap f ys => match apm.get? (fn, r.idx) with
    -- an unseen callee may write what the closure captured: the closure too
    | none => if anyType then ys.foldl (fun a y => match y with | .var x => a.push (closureCallee, x) | _ => a) #[(closureCallee, f)] else #[]
    | some ts => ts.foldl (fun a (c, s, k) =>
        if c == anyCallee then ys.foldl (fun a y => match y with | .var x => a.push (c, x) | _ => a) (a.push (c, f)) else
        -- a captured parameter the target writes: the closure that holds it
        let a := if (List.range k).any (destr c) then a.push (c, f) else a
        (List.range ys.size).foldl (fun a i =>
          if s ≤ i && destr c (i - s + k) then
            match ys[i]! with | .var x => a.push (c, x) | _ => a
          else a) a) #[]
  | .ctor .. | .reset .. | .reuse .. | .proj .. | .uproj .. | .sproj .. | .box .. | .unbox _
  | .lit _ | .isShared _ => #[]

/-- Does this application build or keep a closure rather than run its callee?
The one answer, asked before an application's callee is decided, so the
capture rule runs on every path.  A `pap` does; a flow-resolved `ap` does where
it supplies fewer arguments than a target it may reach still takes (its arity
past the captured offset); one whose target is unknown (decided by its types,
or taken at its worst callee) may, where the declaration's mono body gives some
closure application a result that may be a function (`fnResults`: the callee's
arity is unknown, and only a function-typed result can be a closure).  The captured
arguments, and what the applied closure itself captured, then meet the callee
only when the closure is applied, perhaps shared: the capture rule applies. -/
def buildsClosure (sig : Sig) (apm : APM) (fnResults : Std.HashSet Name) (fn : Name) (r : VarId)
    (e : IR.Expr) : Bool :=
  match e with
  | .pap .. => true
  | .ap _ ys => match apm.get? (fn, r.idx) with
    | some ts => ts.any fun (c, s, k) => if c == anyCallee then fnResults.contains fn else
        match sig.arity c with
        | some n => ys.size - s + k < n
        | none => true
    | none => fnResults.contains fn
  | _ => false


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

/-! ## What may share storage

Sound by construction: every value may share storage with any other its type
allows, and a rule removes a case only where it proves it.  A value's storage
is traced to *atoms*: each parameter's (parameters a caller may pass sharing
values at are joined into one class), each cell the body allocates (the atom
of the variable that allocates it), and `atomGlobal`, storage from outside
the declaration's own values (a constant, an extern's or an unseen closure's
result).  Two values may share storage when they reach atoms of one class; a
store of one value into another (`set`, or a callee that may store an
argument into another) joins their classes.  Each construct's transfer rule
is a row of `StateHoldWitnesses.constructRows`, with its witness. -/

/-- The atom of storage from outside the declaration's own values. -/
def atomGlobal : Nat := 1000000000

/-- A value's atoms, each with `true` when every way it reaches it crosses an
alias step (a call's result, a join point's parameter, a closure's result):
reporting only, `alias` rather than `field`. -/
abbrev Atoms := Std.HashMap Nat Bool

/-- What a body relates, as its callers see it, its parameters taken as
distinct: `result[i]`, the result may share storage with parameter `i`
(`i = params.size`: the global atom); `merges`, the pairs the body may store
into one another (`j = params.size`: the global atom). -/
structure Summary where
  result : Array Bool := #[]
  merges : Array (Nat × Nat) := #[]
  deriving BEq, Inhabited

abbrev Sums := Std.HashMap Name Summary

/-- An extern's alias summary from its signature, per parameter: the result
may be a part of it, may hold it, and (unused here) outside a state's field. -/
abbrev RA := Std.HashMap Name (Array (Bool × Bool × Bool))

structure UF where
  parent : Std.HashMap Nat Nat := {}

partial def UF.find (u : UF) (x : Nat) : Nat :=
  match u.parent.get? x with
  | some p => if p == x then x else u.find p
  | none => x

def UF.union (u : UF) (x y : Nat) : UF :=
  let a := u.find x
  let b := u.find y
  if a == b then u else { parent := u.parent.insert a b }

/-- Where a flow takes its atoms from: a variable's, or one atom. -/
inductive Src where
  | var (y : Nat)
  | atom (a : Nat)
  deriving Inhabited

/-! ### Partial derivations

A derivation that fails or is partial is never an empty one: each site where
one can takes the worst case (every position written, every value sharing,
every closure capturing) or fails the gate, and records its tag.  The gate
fails on a tag the kernel's run records that has no row, with its planted
witness, in `StateHoldWitnesses.partialRows`. -/

/-- An extern whose signature does not line up with its IR parameters: every
object it is handed is written, and its result may share each. -/
def partialExternUnaligned : String := "Partial.externUnaligned"
/-- A call of a constant with no IR and no extern: an unseen callee. -/
def partialCalleeNoIR : String := "Partial.calleeNoIR"
/-- A call of a body with no summary: an unseen callee. -/
def partialCalleeNoSummary : String := "Partial.calleeNoSummary"
/-- A call whose arguments do not line up with its callee's parameters: an
unseen callee. -/
def partialCallArity : String := "Partial.callArity"
/-- A callee with no destructive positions recorded: every argument written. -/
def partialNoWriteRow : String := "Partial.noWriteRow"
/-- An argument past its callee's recorded positions: written. -/
def partialPastWriteRow : String := "Partial.pastWriteRow"
/-- A flow-resolved closure target with no summary: an unseen callee. -/
def partialApTargetNoIR : String := "Partial.apTargetNoIR"
/-- A projection past the fields of the constructor built here: the parent's
storage. -/
def partialProjPastFields : String := "Partial.projPastFields"
/-- A declaration whose mono parameters do not line up with its IR's: its
parameters' types unknown, each may hold the state and a closure. -/
def partialMonoParams : String := "Partial.monoParams"
/-- A jump whose arguments do not line up with its join point's parameters:
the gate fails. -/
def partialJumpArity : String := "Partial.jumpArity"

/-- A body's equations, read once per round. -/
structure Eqns where
  /-- `(x, src, alias)`: `x` may reach every atom `src` reaches -/
  flows : Array (Nat × Src × Bool) := #[]
  /-- values stored into one another: their atoms become one class -/
  merges : Array (Src × Src) := #[]
  /-- values written in place, their own cell or a part of it, here or by a callee -/
  writes : Array Nat := #[]
  /-- each call of a body: (callee, arguments), for the callee's parameter classes -/
  calls : Array (Name × Array Arg) := #[]
  /-- shapes the IR should not have (a jump to an undeclared join point): the gate fails -/
  bad : Array String := #[]
  /-- the partial derivations taken at their worst case (`partial*`) -/
  partials : Array String := #[]
  deriving Inhabited

def Eqns.flow (q : Eqns) (x : Nat) (s : Src) (al : Bool) : Eqns := { q with flows := q.flows.push (x, s, al) }
def Eqns.merge (q : Eqns) (a b : Src) : Eqns := { q with merges := q.merges.push (a, b) }
def Eqns.write (q : Eqns) (x : Nat) : Eqns := { q with writes := q.writes.push x }
def Eqns.taken (q : Eqns) (tag : String) : Eqns := { q with partials := q.partials.push tag }

/-- The argument variables, in order (an erased argument is no value). -/
def argSrcs (ys : Array Arg) : Array Src :=
  ys.filterMap fun
    | .var y => some (.var y.idx)
    | .erased => none

/-- Join every source with the first: a callee the gate cannot see may store
any of them into any other. -/
def mergeAll (q : Eqns) (ss : Array Src) : Eqns :=
  match ss[0]? with
  | some s0 => ss.foldl (fun q s => q.merge s0 s) q
  | none => q

structure BodyCtx where
  sig : Sig
  sums : Sums
  externRA : RA
  apm : APM
  fnResults : Std.HashSet Name
  fn : Name
  scalars : Std.HashSet Nat
  /-- the cells built here that no use but a read names (`escapingUses`): their fields are known -/
  known : Std.HashMap Nat (Array Arg)
  /-- each declaration's destructive positions (externs' by signature) -/
  d : PD

/-- The arguments a callee may write in place: `f`'s destructive positions from
its parameter `k`, for the arguments from `s`; a callee with no positions
recorded writes every argument (failing closed). -/
def writesAt (c : BodyCtx) (f : Name) (ys : Array Arg) (s k : Nat) (q : Eqns) : Eqns :=
  match c.d.get? f with
  | none => (argSrcs ys).foldl (fun q a => match a with | .var y => q.write y | .atom _ => q) (q.taken partialNoWriteRow)
  | some row => (List.range ys.size).foldl (fun q i =>
    if s ≤ i then
      match ys[i]! with
      | .var y => match row[i - s + k]? with
        | some true => q.write y.idx
        | some false => q
        | none => (q.taken partialPastWriteRow).write y.idx
      | .erased => q
    else q) q

/-- A callee the gate cannot see: its result may be any argument's storage, a
fresh cell or the global atom; it may store any argument into any other or
into the global atom, and write each in place.  `extra` is what the callee
holds besides its arguments (an applied closure: its captures), and is
treated as an argument in every one of these. -/
def unseenEqns (x : Nat) (obj : Bool) (ys : Array Arg) (extra : Array Src) (q : Eqns) : Eqns :=
  let ss := extra ++ argSrcs ys
  let q := if obj then ss.foldl (fun q s => q.flow x s true) ((q.flow x (.atom x) false).flow x (.atom atomGlobal) true) else q
  let q := mergeAll q (ss.push (.atom atomGlobal))
  ss.foldl (fun q s => match s with | .var y => q.write y | .atom _ => q) q

/-- A call of `f` (`fap`). -/
def callEqns (c : BodyCtx) (x : Nat) (obj : Bool) (f : Name) (ys : Array Arg) (q : Eqns) : Eqns :=
  let fl (q : Eqns) (s : Src) (al : Bool) : Eqns := if obj then q.flow x s al else q
  match c.sig.get? f with
  | some (ps, true) =>
    -- a constant: its value is the global one its initializer stored
    if ps.isEmpty then fl (fl q (.atom x) false) (.atom atomGlobal) true
    else if ys.size != ps.size then unseenEqns x obj ys #[] (q.taken partialCallArity)
    else match c.sums.get? f with
      | some s =>
        let q := fl q (.atom x) false
        let q := (List.range ys.size).foldl (fun q i => match ys[i]! with
          | .var y => if s.result.getD i true then fl q (.var y.idx) true else q
          | .erased => q) q
        let q := if s.result.getD ps.size true then fl q (.atom atomGlobal) true else q
        let src (i : Nat) : Option Src :=
          if i == ps.size then some (.atom atomGlobal) else match ys[i]? with
            | some (.var y) => some (.var y.idx)
            | _ => none
        let q := s.merges.foldl (fun q (i, j) => match src i, src j with
          | some a, some b => q.merge a b
          | _, _ => q) q
        writesAt c f ys 0 0 { q with calls := q.calls.push (f, ys) }
      | none => unseenEqns x obj ys #[] (q.taken partialCalleeNoSummary)
  | sg =>
    -- an extern (or a constant with no IR): its result by its signature, also
    -- the global atom; it may store any argument into any other, or into
    -- storage outside the code (a static the extern keeps)
    let q := fl (fl q (.atom x) false) (.atom atomGlobal) true
    let q := if sg.isNone then q.taken partialCalleeNoIR else q
    let q := match c.externRA.get? f with
      | some ra => (List.range ys.size).foldl (fun q i => match ys[i]! with
          | .var y =>
            let (pt, hd, _) := ra.getD i (true, true, true)
            if pt || hd then fl q (.var y.idx) true else q
          | .erased => q) q
      | none => (argSrcs ys).foldl (fun q s => fl q s true) q
    writesAt c f ys 0 0 (mergeAll q ((argSrcs ys).push (.atom atomGlobal)))

/-- A closure application (`ap y ys`). -/
def apEqns (c : BodyCtx) (x : Nat) (obj : Bool) (y : Nat) (ys : Array Arg) (q : Eqns) : Eqns :=
  let fl (q : Eqns) (s : Src) (al : Bool) : Eqns := if obj then q.flow x s al else q
  -- its result may be what the closure captured
  let q := fl (fl q (.atom x) false) (.var y) true
  match c.apm.get? (c.fn, x) with
  | some ts =>
    if ts.any (·.1 == anyCallee) then unseenEqns x obj ys #[.var y] q
    else ts.foldl (fun q (f, s, k) =>
      match c.sums.get? f, c.sig.get? f with
      | some sm, some (ps, true) =>
        let q := (List.range ys.size).foldl (fun q i => match ys[i]! with
          | .var z => if s ≤ i && (i - s + k < ps.size) && sm.result.getD (i - s + k) true then fl q (.var z.idx) true else q
          | .erased => q) q
        -- an application that builds a closure holds its arguments
        let q := if ys.size - s + k < ps.size then (argSrcs ys).foldl (fun q a => fl q a false) q else q
        let q := if sm.result.getD ps.size true then fl q (.atom atomGlobal) true else q
        -- a captured parameter is the closure's storage
        let src (j : Nat) : Option Src :=
          if j == ps.size then some (.atom atomGlobal)
          else if j < k then some (.var y)
          else match ys[j - k + s]? with
            | some (.var z) => some (.var z.idx)
            | _ => none
        let q := sm.merges.foldl (fun q (i, j) => match src i, src j with
          | some a, some b => q.merge a b
          | _, _ => q) q
        -- a captured parameter the target writes is a write of the closure,
        -- which holds it
        let q := if (List.range k).any (fun j => ((c.d.get? f).map (·.getD j true)).getD true) then q.write y else q
        writesAt c f ys s k q
      | _, _ => unseenEqns x obj ys #[.var y] (q.taken partialApTargetNoIR)) q
  -- decided by its argument types (none may hold the state): its callee is unseen
  | none => unseenEqns x obj ys #[.var y] q

/-- The transfer rule of each expression bound to `x`. -/
def exprEqns (c : BodyCtx) (x : Nat) (e : IR.Expr) (q : Eqns) : Eqns :=
  let obj := !c.scalars.contains x
  let fl (q : Eqns) (s : Src) (al : Bool) : Eqns := if obj then q.flow x s al else q
  let args (q : Eqns) (ys : Array Arg) : Eqns := (argSrcs ys).foldl (fun q s => fl q s false) q
  match e with
  | .ctor _ ys => args (fl q (.atom x) false) ys
  -- a reset token is a scalar, or the cell of a value no other holds, its
  -- fields given up: it shares no storage with any other value
  | .reset _ y => (fl q (.atom x) false).write y.idx
  | .reuse w _ _ ys => args (fl (fl q (.atom x) false) (.var w.idx) false) ys
  | .proj i y => match c.known.get? y.idx with
    -- a field of a constructor built here is that constructor's argument
    | some ys => match ys[i]? with
      | some (.var z) => fl q (.var z.idx) false
      | some .erased => q
      | none => fl (q.taken partialProjPastFields) (.var y.idx) false
    | none => fl q (.var y.idx) false
  | .uproj _ y => fl q (.var y.idx) false
  | .sproj _ _ y => fl q (.var y.idx) false
  | .fap f ys => callEqns c x obj f ys q
  | .pap f ys => writesAt c f ys 0 0 (args (fl q (.atom x) false) ys)
  | .ap y ys => apEqns c x obj y.idx ys q
  | .box _ y => fl (fl q (.atom x) false) (.var y.idx) false
  | .unbox y => fl q (.var y.idx) false
  | .lit _ => fl q (.atom x) false
  | .isShared y => q.write y.idx

/-- The equations of a body: every construct has its rule, none a default. -/
partial def bodyEqns (c : BodyCtx) (joins : Std.HashMap Nat (Array Param)) (b : FnBody) (q : Eqns) : Eqns :=
  match b with
  | .vdecl x _ e k => bodyEqns c joins k (exprEqns c x.idx e q)
  | .jdecl j xs v k =>
    let joins := joins.insert j.idx xs
    bodyEqns c joins k (bodyEqns c joins v q)
  | .set x _ y k =>
    let q := q.write x.idx
    let q := match y with
      | .var y => q.merge (.var x.idx) (.var y.idx)
      | .erased => q
    bodyEqns c joins k q
  | .setTag x _ k => bodyEqns c joins k (q.write x.idx)
  | .uset x _ _ k => bodyEqns c joins k (q.write x.idx)
  | .sset x _ _ _ _ k => bodyEqns c joins k (q.write x.idx)
  | .inc _ _ _ _ k => bodyEqns c joins k q
  | .dec _ _ _ _ k => bodyEqns c joins k q
  | .del _ k => bodyEqns c joins k q
  | .case _ _ _ cs => cs.foldl (fun q alt => match alt with
      | .ctor _ b => bodyEqns c joins b q
      | .default b => bodyEqns c joins b q) q
  | .ret _ => q
  | .jmp j ys => match joins.get? j.idx with
    | some xs =>
      let q := if xs.size != ys.size then { q with bad := q.bad.push s!"{partialJumpArity}: a jump whose arguments do not line up with its join point's parameters" } else q
      (xs.zip ys).foldl (fun q (p, y) => match y with
        | .var y => if c.scalars.contains p.x.idx then q else q.flow p.x.idx (.var y.idx) true
        | .erased => q) q
    | none => { q with bad := q.bad.push "a jump to an undeclared join point" }
  | .unreachable => q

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


/-- Each variable's atoms, to a fixpoint of the flows (a parameter reaches its
own).  A value whose type cannot hold the state (`free`) is given none: what
it shares holds no state.  A fresh cell's own atom is added only where the
variable reaches no other: every value that reaches the cell does so by a flow
from that variable, which carries all its atoms, so one of them stands for
the cell. -/
def solveReach (ps : Array Param) (free : Std.HashSet Nat) (q : Eqns) : Std.HashMap Nat Atoms := Id.run do
  let mut r : Std.HashMap Nat Atoms := {}
  for p in ps do
    if !free.contains p.x.idx then r := r.insert p.x.idx (({} : Atoms).insert p.x.idx false)
  let flows := q.flows.filter fun (x, _, _) => !free.contains x
  let isFresh (f : Nat × Src × Bool) : Bool := match f.2.1 with
    | .atom a => a == f.1
    | .var _ => false
  let freshs := flows.filter isFresh
  let rest := flows.filter (!isFresh ·)
  let mut more := true
  while more do
    more := false
    let mut changed := true
    while changed do
      changed := false
      for (x, s, al) in rest do
        let src : Atoms := match s with
          | .var y => r.getD y {}
          | .atom a => ({} : Atoms).insert a false
        if src.isEmpty then continue
        let mut cur := r.getD x {}
        let mut ch := false
        for (a, f) in src.toList do
          let nf := f || al
          match cur.get? a with
          | none => cur := cur.insert a nf; ch := true
          | some o => if o && !nf then cur := cur.insert a false; ch := true
        if ch then r := r.insert x cur; changed := true
    for (x, _, _) in freshs do
      if (r.getD x {}).isEmpty then
        r := r.insert x (({} : Atoms).insert x false)
        more := true
  return r

/-- The atom classes the stores make, from `init`.  A value whose type cannot
hold the state (`free`) is not joined: what it shares holds no state. -/
def storeClasses (r : Std.HashMap Nat Atoms) (free : Std.HashSet Nat) (q : Eqns) (init : UF) : UF :=
  let atomsOf (s : Src) : Array Nat := match s with
    | .var y => if free.contains y then #[] else (r.getD y {}).toArray.map (·.1)
    | .atom a => #[a]
  q.merges.foldl (fun u (a, b) =>
    let as := atomsOf a ++ atomsOf b
    match as[0]? with
    | some a0 => as.foldl (fun u x => u.union a0 x) u
    | none => u) init

/-- The atom of parameter `i` (`i = ps.size`: the global atom). -/
def paramAtom (ps : Array Param) (i : Nat) : Nat := if h : i < ps.size then ps[i].x.idx else atomGlobal

def classesOf (r : Std.HashMap Nat Atoms) (u : UF) (x : Nat) : Std.HashSet Nat :=
  (r.getD x {}).fold (fun s a _ => s.insert (u.find a)) {}

/-- A body's summary, its parameters distinct. -/
def summarize (ps : Array Param) (rets : Array Nat) (r : Std.HashMap Nat Atoms) (u : UF) : Summary := Id.run do
  let n := ps.size
  let rc : Std.HashSet Nat := rets.foldl (fun s x => (classesOf r u x).fold (·.insert ·) s) {}
  let result := (List.range (n + 1)).toArray.map fun i => rc.contains (u.find (paramAtom ps i))
  let mut merges : Array (Nat × Nat) := #[]
  for i in [0:n] do
    for j in [i+1:n+1] do
      if u.find (paramAtom ps i) == u.find (paramAtom ps j) then merges := merges.push (i, j)
  return { result, merges }

/-- Every pair of parameters (and each with the global atom): for a declaration
called from outside the compiled code (a root, an export, a closure's target). -/
def allPairs (n : Nat) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for i in [0:n] do
    for j in [i+1:n+1] do out := out.push (i, j)
  return out

/-- The holds at each call, after the fixpoint.  One liveness: a variable is
live after the call when the rest of the body (or a join point it may jump
to) uses it, or it is a borrowed parameter; the call's own result is not.
Each value the call passes at a destructive position, whose type may hold the
state, is counted once: `capture` where the call builds a closure over it;
`state` where it is itself live; otherwise `field` or `alias` where another
live value whose type may hold the state reaches an atom of one class with
it (only a value that may hold the state has atoms, so every class may). -/
partial def siteHolds (c : BodyCtx) (r : Std.HashMap Nat Atoms) (u full : UF)
    (free borrowed bound : Std.HashSet Nat) (jb : Std.HashMap Nat FnBody) (b : FnBody) (acc : Array Hit) : Array Hit :=
  match b with
  | .vdecl x _ e k =>
    let ds := destrArgs c.d c.apm c.fn x e true
    let acc := if ds.isEmpty then acc else Id.run do
      let ls := liveSet jb k
      -- a value live after the call exists at it: bound before it (a later
      -- variable only holds values after the call)
      let live (y : Nat) : Bool := y != x.idx && bound.contains y && (borrowed.contains y || ls.contains y)
      let closure := buildsClosure c.sig c.apm c.fnResults c.fn x e
      let mut acc := acc
      let mut done : Array (Name × Nat) := #[]
      for (g, a) in ds do
        if done.contains (g, a.idx) then continue
        done := done.push (g, a.idx)
        if free.contains a.idx then continue
        let site : Hit := { f := c.fn, g, kind := "", site := x.idx, arg := a.idx }
        if closure then
          acc := acc.push { site with kind := "capture", detail := "capture" }
          continue
        if live a.idx then
          acc := acc.push { site with kind := "state", detail := "state" }
          continue
        -- the classes `a` reaches that may hold the state, each with whether `a`
        -- reaches that atom by part-of steps only
        let mine : Std.HashMap Nat Bool := (r.getD a.idx {}).fold (fun m am al =>
          let k := u.find am
          m.insert k ((m.getD k true) && al)) {}
        if mine.isEmpty then continue
        let mut found : Option (Nat × Bool) := none
        for w in (ls.toList ++ borrowed.toList) do
          if w == a.idx || w == x.idx || free.contains w then continue
          if !live w then continue
          for (am, al) in (r.getD w {}).toList do
            match mine.get? (u.find am) with
            | some mal =>
              let isField := !al && !mal && ((r.getD a.idx {}).get? am == some false)
              match found with
              | some (_, true) => pure ()
              | _ => if isField then found := some (w, true) else if found.isNone then found := some (w, false)
            | none => pure ()
        match found with
        | some (w, true) => acc := acc.push { site with kind := "field", detail := "field (shares storage)", rel := w }
        | some (w, false) => acc := acc.push { site with kind := "alias", detail := "alias (shares storage)", rel := w }
        | none => pure ()
      return acc
    -- the stores this call makes relate values only after it
    let u := storeClasses r free (exprEqns c x.idx e {}) u
    siteHolds c r u full free borrowed (bound.insert x.idx) jb k acc
  | .jdecl j xs v k =>
    let jb := jb.insert j.idx v
    let inner := xs.foldl (fun s p => s.insert p.x.idx) bound
    -- a join point's body runs after some jump to it: every store of the body counts there
    siteHolds c r u full free borrowed bound jb k (siteHolds c r full full free borrowed inner jb v acc)
  | .set x _ y k =>
    let u := storeClasses r free ((({} : Eqns).merge (.var x.idx) (match y with | .var y => .var y.idx | .erased => .var x.idx))) u
    siteHolds c r u full free borrowed bound jb k acc
  | .setTag _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => siteHolds c r u full free borrowed bound jb k acc
  | .case _ _ _ cs => cs.foldl (fun a alt => match alt with
      | .ctor _ b => siteHolds c r u full free borrowed bound jb b a
      | .default b => siteHolds c r u full free borrowed bound jb b a) acc
  | .ret _ | .jmp _ _ | .unreachable => acc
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
        -- a callee the IR read does not have: any of its arguments may be an
        -- over-application's, so each counts
        | none => acc.push (argTys tys args)
      | .lit _ | .erased | .proj .. => acc
    monoClosureArgs arity k (tys.insert d.fvarId d.type) acc
  | .fun d k | .jp d k =>
    let acc := monoClosureArgs arity d.value (addPs tys d.params) acc
    monoClosureArgs arity k (tys.insert d.fvarId d.type) acc
  | .cases cs => cs.alts.foldl (fun acc alt => match alt with
      | .alt _ ps k => monoClosureArgs arity k (addPs tys ps) acc
      | .default k => monoClosureArgs arity k tys acc) acc
  | .jmp .. | .return _ | .unreach _ => acc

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
        | none => acc.push d.type
      | .lit _ | .erased | .proj .. => acc
    monoClosureResults arity k acc
  | .fun d k | .jp d k => monoClosureResults arity k (monoClosureResults arity d.value acc)
  | .cases cs => cs.alts.foldl (fun acc alt => match alt with
      | .alt _ _ k | .default k => monoClosureResults arity k acc) acc
  | .jmp .. | .return _ | .unreach _ => acc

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
  /-- the rounds of the sharing fixpoint (summaries, destructive positions,
  parameter classes) -/
  shareRounds : Nat := 0
  /-- the (declaration, parameter) positions whose result may share storage
  with the parameter, of the `aliasOf` summarised -/
  aliasPositions : Nat := 0
  aliasOf : Nat := 0
  /-- externs whose signature does not line up with their IR parameters: each
  call's result may share every argument's storage -/
  externsUndecided : Nat := 0
  externsDecided : Nat := 0
  /-- each partial derivation taken at its worst case: `tag\tdeclaration` -/
  partials : Array String := #[]
  /-- each declaration's destructive positions and summary (for `--explain`) -/
  d : PD := {}
  sums : Sums := {}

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
  let arity : Name → Option Nat := sig.arity
  -- a mono body's callee's arity: the IR's, or a constructor's (never
  -- over-applied, and absent from the IR); `none` for any other, whose
  -- arguments then each count as a closure application's
  let env0 ← getEnv
  let monoArity : Name → Option Nat := fun n => (sig.arity n).orElse fun _ =>
    match env0.find? n with
    | some (.ctorInfo ci) => some (ci.numParams + ci.numFields)
    | _ => none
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
  let env ← getEnv
  -- the one answer to "may code the gate does not see call this declaration,
  -- and from which parameter on does it supply the arguments": a root, an
  -- export (`main` among them), an initializer the runtime runs, from the
  -- first; a closure's target (its address escapes in the closure), from the
  -- first parameter no `pap` of it captures.  Flow resolution, the parameter
  -- classes, and through them the destructive positions, all ask it here.
  let initFns : Std.HashSet Name := decls.foldl (fun a d =>
    match initializerOf env d.name with | some f => a.insert f | none => a) {}
  let outsideFrom (n : Name) : Option Nat :=
    if roots.contains n || isExport env n || initFns.contains n
      || isIOUnitInitFn env n || isIOUnitBuiltinInitFn env n then some 0
    else minCap.get? n
  -- a declaration's parameters' mono types, where its mono body lines up with its IR
  let monoParamTypes (n : Name) : CoreM (Option (Array Lean.Expr)) := do
    match ← mono (monoNameOf n) with
    | some md => return if md.params.size == (arity n).getD 0 then some (md.params.map (·.type)) else none
    | none => return none
  -- an unseen caller may fill an outside entry's parameters
  let mut memo : Std.HashMap Name Bool := {}
  let mut openParams : Std.HashMap Name (Array Bool) := {}
  for (c, _) in sig.toList do
    let some k := outsideFrom c | continue
    let n := (arity c).getD 0
    let tys ← monoParamTypes c
    let mut v : Array Bool := #[]
    for i in [0:n] do
      if i < k then v := v.push false; continue
      match tys with
      | some ts =>
        let (b, m) ← (mayHoldWith false ts[i]!).run memo
        memo := m
        v := v.push b
      | none => v := v.push true
    openParams := openParams.insert c v
  -- classify every closure application by its declaration's mono argument types
  let mut apSites := 0
  let mut byType := 0
  let mut flowSites : Array (Name × Nat × Nat × Array Arg) := #[]
  let mut unresolved : Array Unresolved := #[]
  -- each declaration's applications classified once: the classification here
  -- and the state-free rule below read the same answer
  let mut apClass : Std.HashMap Name ApClass := {}
  for (f, info) in infos.toList do
    if info.aps.isEmpty then continue
    apSites := apSites + info.aps.size
    let (cls, m) ← (classifyAps monoArity (← mono (monoNameOf f))).run memo
    memo := m
    apClass := apClass.insert f cls
    match cls with
    | .byType => byType := byType + info.aps.size
    | .noMono => for (r, _, _) in info.aps do unresolved := unresolved.push ⟨f, r, "no mono body"⟩
    | .byFlow => for (r, x, ys) in info.aps do flowSites := flowSites.push (f, r, x, ys)
  -- resolve the rest by flow, to a fixpoint over the call edges they add
  let calls0 := calls
  let fieldStores : Array (Name × Nat × Nat) := infos.fold (fun acc n info =>
    let acc := info.sets.foldl (fun a (_, i, y) => a.push (n, i, y)) acc
    info.defs.fold (fun a _ df => match df with
      | .expr (.reuse _ _ _ ys) => (List.range ys.size).foldl (fun a i => match ys[i]! with
          | .var y => a.push (n, i, y.idx) | .erased => a) a
      | _ => a) acc) #[]
  let mut rs : RS := {}
  let mut rounds := 0
  let mut apm : APM := {}
  let mut flowUnres : Array Unresolved := #[]
  repeat
    rounds := rounds + 1
    let ctx : Ctx := { sig, infos, calls, pathLimit, openParams, fieldStores }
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
        | some v => !v.labels.isEmpty && v.types.isEmpty && v.labels.all fun (c, k) => match sig.arity c with
            | some n => k + ys.size ≤ n | none => false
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
  -- the declarations some closure application of which may build a closure,
  -- by its mono body's closure results (asked of every declaration with one,
  -- whatever decided its applications: `buildsClosure` is the one answer)
  let mut fnResults : Std.HashSet Name := {}
  for (f, info) in infos.toList do
    if !info.aps.isEmpty then
      if ← monoClosureMayReturnFn monoArity (← mono (monoNameOf f)) then
        fnResults := fnResults.insert f
  let fdecls := decls.filter fun | .fdecl .. => true | _ => false
  -- the externs' summaries and the positions they may write, from their
  -- signatures; where a signature does not line up, every owned object
  let mut externRA : RA := {}
  let mut externsUndecided := 0
  let mut partials : Array String := #[]
  let mut d : PD := {}
  for dcl in decls do
    if let .extern n ps _ _ := dcl then
      let (r, m) ← (externSummary n ps).run memo
      memo := m
      match r with
      | some (a, w, _) => externRA := externRA.insert n a; d := d.insert n w
      | none =>
        -- a failed derivation is not an empty one: every object it is handed,
        -- borrowed or not, may be written (a borrowed closure may run), and
        -- (no `externRA` entry) its result may share every argument
        externsUndecided := externsUndecided + 1
        partials := partials.push s!"{partialExternUnaligned}\t{n}"
        d := d.insert n (ps.map fun p => p.ty.isPossibleRef)
  -- the variables whose type cannot hold the state (`stateFree`), each by a
  -- rule that proves it; every other variable may hold it.  No rule makes a
  -- value built by `SystemState.mk` (a constructor, a reuse) state-free.
  let mut resultTy : Std.HashMap Name (Option Lean.Expr) := {}
  let mut stateFree : Std.HashMap Name (Std.HashSet Nat) := {}
  let mut knownCtors : Std.HashMap Name (Std.HashMap Nat (Array Arg)) := {}
  for dcl in fdecls do
    if let .fdecl n _ _ _ _ := dcl then
      let info := infos.getD n {}
      -- a cell built here whose only uses are reads: no alias of it exists, so
      -- no store here or in a callee can change what its fields hold
      let esc := info.escaping
      let known : Std.HashMap Nat (Array Arg) := info.defs.fold (fun m x df => match df with
        | .expr (.ctor _ ys) | .expr (.reuse _ _ _ ys) =>
          if esc.contains x then m else m.insert x ys
        | _ => m) {}
      knownCtors := knownCtors.insert n known
      -- the Lean types a variable may have, where its definition shows them
      let mut tys : Std.HashMap Nat (Array Lean.Expr) := {}
      let pts? ← monoParamTypes n
      if pts?.isNone then partials := partials.push s!"{partialMonoParams}\t{n}"
      for (x, df) in info.defs.toList do
        match df with
        | .param i =>
          if let some pts := pts? then tys := tys.insert x #[pts[i]!]
        | .expr (.ctor ci _) | .expr (.reuse _ ci _ _) =>
          if let some (.ctorInfo cinfo) := (← getEnv).find? ci.name then
            if cinfo.numParams == 0 && cinfo.levelParams.isEmpty then tys := tys.insert x #[.const cinfo.induct []]
        | .expr (.fap c ys) =>
          let r ← match resultTy.get? c with
            | some r => pure r
            | none => do
              match ← mono (monoNameOf c) with
              | some md =>
                if md.params.size == (sig.arity c).getD 0 && ys.size == md.params.size then
                  let (body, bts) := peelUpTo md.type md.params.size
                  if bts.size == md.params.size && !body.hasLooseBVars && !hasPlaceholder body then pure (some body)
                  else pure none
                else pure none
              | none => pure none
          resultTy := resultTy.insert c r
          if let some ty := r then tys := tys.insert x #[ty]
        | _ => pure ()
      -- a projection's types are its parent's field types, and a join
      -- parameter's are its arguments' (its value is one of theirs), to a fixpoint
      let mut grew := true
      while grew do
        grew := false
        for (x, df) in info.defs.toList do
          if tys.contains x then continue
          if let .join args := df then
            let vs := args.filterMap argVar
            if !vs.isEmpty && vs.all tys.contains then
              tys := tys.insert x (vs.foldl (fun a y => (tys.getD y #[]).foldl (fun a t => if a.contains t then a else a.push t) a) #[])
              grew := true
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
      let mut sf : Std.HashSet Nat := info.scalars
      for (x, ts) in tys.toList do
        let mut isFree := true
        for t in ts do
          let (h, m) ← (mayHoldState t).run memo
          memo := m
          if h then isFree := false
        if isFree then sf := sf.insert x
      -- a literal is a number or a string
      for (x, df) in info.defs.toList do
        if let .expr (.lit _) := df then sf := sf.insert x
      -- an application its types decided passes no argument that may hold the state
      if apClass.get? n == some .byType then
        for (_, _, ys) in info.aps do
          for y in ys do
            if let .var y := y then sf := sf.insert y.idx
      -- a value that is exactly one state-free value: a box or unbox of one, a
      -- field of a constructor built here whose argument is one, a join
      -- parameter every jump passes one (a least fixpoint, so a value only a
      -- loop defines stays closed)
      let argsFree (s : Std.HashSet Nat) (ys : Array Arg) : Bool :=
        ys.all fun | .var y => s.contains y.idx | .erased => true
      let mut more := true
      while more do
        more := false
        for (x, df) in info.defs.toList do
          if sf.contains x then continue
          let isFree := match df with
            | .expr (.box _ y) | .expr (.unbox y) => sf.contains y.idx
            | .expr (.proj i y) => match known.get? y.idx with
              | some ys => match ys[i]? with
                | some (.var z) => sf.contains z.idx
                | _ => false
              | none => false
            | .join args => !args.isEmpty && argsFree sf args
            | _ => false
          if isFree then sf := sf.insert x; more := true
      stateFree := stateFree.insert n sf
  -- the parameter classes: a declaration called from outside the compiled code
  -- (a root, an export, a closure's target) may be passed sharing values at
  -- any of its parameters, or global ones; the others, as their callers pass
  let mut pctx : Std.HashMap Name (Std.HashSet (Nat × Nat)) := {}
  let mut sums : Sums := {}
  for dcl in fdecls do
    if let .fdecl n ps _ _ _ := dcl then
      pctx := pctx.insert n (if (outsideFrom n).isSome then (allPairs ps.size).foldl (·.insert ·) {} else {})
      d := d.insert n (ps.map fun _ => false)
      sums := sums.insert n { result := (List.range (ps.size + 1)).toArray.map fun _ => false }
  let ctxOf (sums : Sums) (d : PD) (n : Name) (info : DeclInfo) : BodyCtx :=
    { sig, sums, externRA, apm, fnResults, fn := n, scalars := info.scalars,
      known := knownCtors.getD n {}, d }
  let ctxClasses (pctx : Std.HashMap Name (Std.HashSet (Nat × Nat))) (n : Name) (ps : Array Param) (u0 : UF) : UF :=
    (pctx.getD n {}).fold (fun u (i, j) => u.union (paramAtom ps i) (paramAtom ps j)) u0
  -- the least fixpoint of the summaries, the destructive positions and the
  -- parameter classes: each only grows
  let mut shareRounds := 0
  repeat
    shareRounds := shareRounds + 1
    let mut changed := false
    for dcl in fdecls do
      if let .fdecl n ps _ b _ := dcl then
        let info := infos.getD n {}
        let q := bodyEqns (ctxOf sums d n info) {} b {}
        let r := solveReach ps (stateFree.getD n {}) q
        let free := stateFree.getD n {}
        let u0 := storeClasses r free q {}
        let s := summarize ps info.rets r u0
        if s != sums.getD n {} then sums := sums.insert n s; changed := true
        -- the parameters' classes as its callers, seen or not, may pass them:
        -- a write through one parameter writes every parameter it may share with
        let u1 := ctxClasses pctx n ps u0
        let wc : Std.HashSet Nat := q.writes.foldl (fun acc w => (classesOf r u1 w).fold (·.insert ·) acc) {}
        -- a parameter that cannot hold the state (`stateFree`, the one answer
        -- every site reads) is no destructive position: what a callee writes
        -- through it holds no state
        let row := ps.map fun p =>
          !p.borrow && !free.contains p.x.idx && wc.contains (u1.find p.x.idx)
        if row != d.getD n #[] then d := d.insert n row; changed := true
        for (g, ys) in q.calls do
          let gn := (sig.arity g).getD 0
          let cls (i : Nat) : Std.HashSet Nat :=
            if i == gn then ({} : Std.HashSet Nat).insert (u1.find atomGlobal) else
            match ys[i]? with
            | some (.var y) => if free.contains y.idx then {} else classesOf r u1 y.idx
            | _ => {}
          let mut cur := pctx.getD g {}
          let mut grew := false
          for i in [0:gn] do
            let ci := cls i
            if ci.isEmpty then continue
            for j in [i+1:gn+1] do
              if cur.contains (i, j) then continue
              if (cls j).toList.any ci.contains then cur := cur.insert (i, j); grew := true
          if grew then pctx := pctx.insert g cur; changed := true
    if !changed then break
  let mut all : Array Hit := #[]
  for dcl in fdecls do
    if let .fdecl n ps _ b _ := dcl then
      let info := infos.getD n {}
      let c := ctxOf sums d n info
      let q := bodyEqns c {} b {}
      for w in q.bad do unresolved := unresolved.push ⟨n, 0, w⟩
      for t in q.partials do partials := partials.push s!"{t}\t{n}"
      let r := solveReach ps (stateFree.getD n {}) q
      let free := stateFree.getD n {}
      let u1 := ctxClasses pctx n ps (storeClasses r free q {})
      let uEntry := ctxClasses pctx n ps {}
      let borrowed : Std.HashSet Nat := ps.foldl (fun s p => if p.borrow then s.insert p.x.idx else s) {}
      all := siteHolds c r uEntry u1 free borrowed (ps.foldl (fun s p => s.insert p.x.idx) {}) {} b all
  let worst := all.filter (·.g == anyCallee)
  let byLiveness := flowUnres.filter fun u => !worst.any fun h => h.f == u.decl && h.site == u.var
  for u in flowUnres do
    if worst.any (fun h => h.f == u.decl && h.site == u.var) then
      unresolved := unresolved.push { u with reason := s!"{u.reason}; its worst callee would hold the state" }
  return { decls := fdecls.size, apSites, byType, byFlow := flowSites.size - flowUnres.size,
           byLiveness := byLiveness.size, unresolved,
           flowDecls := (flowSites.map (·.1)).toList.eraseDups.toArray.map fun f =>
             (f, (flowSites.filter (·.1 == f)).size, (flowSites.filter fun x => x.1 == f && apm.contains (f, x.2.1) && !(flowUnres.any fun u => u.decl == f && u.var == x.2.1)).size), holds := all.filter (·.g != anyCallee), rounds,
           shareRounds,
           aliasPositions := sums.fold (fun a _ s => a + (s.result.pop.filter id).size) 0,
           aliasOf := sums.fold (fun a _ s => a + s.result.size - 1) 0, d, sums,
           externsUndecided, externsDecided := externRA.size, partials }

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
/-! ## The IR constructs the analysis reads

Every constructor of the IR the gate meets, by tag: the gate fails on a tag
with no row in `StateHoldWitnesses.constructRows` (each row names its transfer
rule and its witness).  The matches name every constructor, none by a default,
so an IR constructor the compiler adds breaks this build. -/

def exprTag : IR.Expr → String
  | .ctor .. => "Expr.ctor"
  | .reset .. => "Expr.reset"
  | .reuse .. => "Expr.reuse"
  | .proj .. => "Expr.proj"
  | .uproj .. => "Expr.uproj"
  | .sproj .. => "Expr.sproj"
  | .fap .. => "Expr.fap"
  | .pap .. => "Expr.pap"
  | .ap .. => "Expr.ap"
  | .box .. => "Expr.box"
  | .unbox .. => "Expr.unbox"
  | .lit (.num _) => "Expr.lit.num"
  | .lit (.str _) => "Expr.lit.str"
  | .isShared .. => "Expr.isShared"

def argTag : Arg → String
  | .var _ => "Arg.var"
  | .erased => "Arg.erased"

def exprArgs : IR.Expr → Array Arg
  | .ctor _ ys | .reuse _ _ _ ys | .fap _ ys | .pap _ ys | .ap _ ys => ys
  | .reset .. | .proj .. | .uproj .. | .sproj .. | .box .. | .unbox .. | .lit _ | .isShared _ => #[]

def isScalarType (ty : IRType) : Bool := ty.isScalar || ty == .void || ty == .erased || ty == .tagged

partial def bodyTags (b : FnBody) (acc : Std.HashSet String) : Std.HashSet String :=
  let args (ys : Array Arg) (acc : Std.HashSet String) := ys.foldl (fun a y => a.insert (argTag y)) acc
  let params (xs : Array Param) (acc : Std.HashSet String) := xs.foldl (fun a p =>
    let a := a.insert (if p.borrow then "Param.borrowed" else "Param.owned")
    if isScalarType p.ty then a.insert "VarType.scalar" else a) acc
  match b with
  | .vdecl _ ty e k =>
    let acc := args (exprArgs e) ((acc.insert "FnBody.vdecl").insert (exprTag e))
    bodyTags k (if isScalarType ty then acc.insert "VarType.scalar" else acc)
  | .jdecl _ xs v k => bodyTags k (bodyTags v (params xs (acc.insert "FnBody.jdecl")))
  | .set _ _ y k => bodyTags k ((acc.insert "FnBody.set").insert (argTag y))
  | .setTag _ _ k => bodyTags k (acc.insert "FnBody.setTag")
  | .uset _ _ _ k => bodyTags k (acc.insert "FnBody.uset")
  | .sset _ _ _ _ _ k => bodyTags k (acc.insert "FnBody.sset")
  | .inc _ _ _ _ k => bodyTags k (acc.insert "FnBody.inc")
  | .dec _ _ _ _ k => bodyTags k (acc.insert "FnBody.dec")
  | .del _ k => bodyTags k (acc.insert "FnBody.del")
  | .case _ _ _ cs => cs.foldl (fun a alt => match alt with
      | .ctor _ b => bodyTags b (a.insert "Alt.ctor")
      | .default b => bodyTags b (a.insert "Alt.default")) (acc.insert "FnBody.case")
  | .ret y => (acc.insert "FnBody.ret").insert (argTag y)
  | .jmp _ ys => args ys (acc.insert "FnBody.jmp")
  | .unreachable => acc.insert "FnBody.unreachable"

/-- The tags of a declaration: its kind, its parameters', its name's shape
(a `_boxed` wrapper, a specialisation) and its body's. -/
def declTags (d : Decl) (acc : Std.HashSet String) : Std.HashSet String :=
  let named (n : Name) (acc : Std.HashSet String) :=
    let acc := match n with
      | .str _ "_boxed" => acc.insert "Name.boxed"
      | _ => acc
    if n.components.any (fun c => match c with | .str _ s => s.startsWith "spec_" | _ => false)
    then acc.insert "Name.specialisation" else acc
  let params (xs : Array Param) (acc : Std.HashSet String) := xs.foldl (fun a p =>
    let a := a.insert (if p.borrow then "Param.borrowed" else "Param.owned")
    if isScalarType p.ty then a.insert "VarType.scalar" else a) acc
  match d with
  | .fdecl n xs _ b _ => bodyTags b (params xs (named n (acc.insert "Decl.fdecl")))
  | .extern n xs _ _ => params xs (named n (acc.insert "Decl.extern"))

end SeLe4n.Testing.StateHoldAnalysis
