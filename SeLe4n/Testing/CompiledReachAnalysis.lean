/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.LCNF.ToDecl
import Lean.Compiler.InitAttr
import Lean.Compiler.ModPkgExt
import Lean.Data.Json
import SeLe4n.Testing.StateHoldAnalysis
open Lean IR

/-!
# Which compiled IR declarations a root reaches

The analysis behind `tests/CompiledReachGate.lean` (WS-SX SX40, D69).  Over the
IR call graph the state-hold gate walks (`StateHoldAnalysis.callees`: every
`fap` and `pap`), it classifies each compiled IR declaration of the kernel
image's modules — the package modules the production root `SeLe4n` imports,
which are the C `libsele4n.a` holds — as

* reached from the kernel image's roots (class 1: every `@[export]` and every
  `[init]` declaration of those modules, read from the attributes);
* reached only from the other roots (class 2: `main`, `@[export]` and `[init]`
  declarations of the `lean_exe` root modules and the probe libraries' modules);
* a standalone copy of an `@[inline]` or `@[macro_inline]` definition (by the
  attribute of the Lean constant it was compiled from);
* compiler-derived: compiled from a constant whose body a reached declaration's
  code names before optimisation (`LCNF.toDecl`, which already applies
  `@[csimp]`), so the compiler inlined or specialised it into code that runs;
* or reached by nothing — the class the gate refuses.
-/

namespace SeLe4n.Testing.CompiledReachAnalysis

/-- The import closure of `roots` over the environment's module headers. -/
def moduleClosure (env : Environment) (roots : Array Name) : Std.HashSet Name := Id.run do
  let names := env.header.moduleNames
  let mut idx : Std.HashMap Name Nat := {}
  for i in [0:names.size] do idx := idx.insert names[i]! i
  let mut seen : Std.HashSet Name := {}
  let mut work := roots.toList
  while !work.isEmpty do
    let m := work.head!
    work := work.tail!
    if seen.contains m then continue
    let some i := idx.get? m | continue
    seen := seen.insert m
    work := (env.header.moduleData[i]!.imports.map (·.module)).toList ++ work
  return seen

/-- A compiled IR declaration (one with a body) and the module that holds it. -/
structure Compiled where
  decl : Decl
  module : Name
  modIdx : Nat

/-- Every compiled IR declaration of the modules `mods`. -/
def compiledIn (env : Environment) (mods : Std.HashSet Name) : Array Compiled := Id.run do
  let names := env.header.moduleNames
  let mut out := #[]
  for i in [0:names.size] do
    unless mods.contains names[i]! do continue
    for d in declMapExt.getModuleEntries env i do
      if let .fdecl .. := d then out := out.push { decl := d, module := names[i]!, modIdx := i }
  return out

/-- Every IR declaration of every module of the environment, by name.  An IR
declaration the compiler made (`_redArg`, `_lam_N`, a specialisation) is no
constant, so the environment's constant-to-module map cannot find it; each
module's own IR entries can. -/
def allIRDecls (env : Environment) : Std.HashMap Name Decl := Id.run do
  let mut m : Std.HashMap Name Decl := {}
  for i in [0:env.header.moduleNames.size] do
    for d in declMapExt.getModuleEntries env i do m := m.insert d.name d
  return m

/-- The IR declarations `roots` reach, looking a name up in `loc` first (a
module read from its `.olean`, outside the environment), then in `all`. -/
def irReach (all loc : Std.HashMap Name Decl) (roots : Array Name) :
    Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut work := roots.toList
  while !work.isEmpty do
    let c := work.head!
    work := work.tail!
    if seen.contains c then continue
    match loc.get? c <|> all.get? c with
    | some (.fdecl _ _ _ b _) =>
      seen := seen.insert c
      work := (StateHoldAnalysis.callees b #[]).toList ++ work
    | some _ => seen := seen.insert c
    | none => pure ()
  return seen

/-- The Lean constant an IR declaration was compiled from: the declaration
itself when it is one, the specialised function for an `f._at_.g.spec_N`, and
otherwise the nearest enclosing constant (`_redArg`, `_lam_N`, `_boxed`,
`_closed_N`, `_elam_N`). -/
partial def baseOf (env : Environment) (n : Name) : Name :=
  let cs := n.components
  if cs.contains (.mkSimple "_at_") then
    baseOf env ((cs.takeWhile (· != .mkSimple "_at_")).foldl Name.appendCore .anonymous)
  else if env.contains n then n else
    match n with
    | .str p _ | .num p _ => if p.isAnonymous then n else baseOf env p
    | .anonymous => n

/-- The standalone copy of an `@[inline]` or `@[macro_inline]` definition: the
compiler emits it, but every call site inlines the definition instead. -/
def isInlineCopy (env : Environment) (base : Name) : Bool :=
  match Compiler.getInlineAttribute? env base with
  | some .inline | some .macroInline | some .alwaysInline => true
  | _ => false

/-- The constants an LCNF body names. -/
partial def codeConsts (c : Compiler.LCNF.Code) (acc : Array Name) : Array Name :=
  match c with
  | .let d k =>
    let acc := match d.value with | .const n _ _ => acc.push n | _ => acc
    codeConsts k acc
  | .fun d k | .jp d k => codeConsts k (codeConsts d.value acc)
  | .cases cs => cs.alts.foldl (fun a alt => match alt with
      | .alt _ _ b => codeConsts b a | .default b => codeConsts b a) acc
  | _ => acc

/-- The constants named, before any optimisation, by the code compiled from
`bases`, transitively: what the compiler inlined or specialised into the code
the bases' IR runs.  `LCNF.toDecl` is the compiler's own first step, and it
already puts each `@[csimp]` replacement in its specification's place, so a
specification the compiler replaces is not named here. -/
def namedBeforeOptimisation (bases : Array Name) : CoreM (Std.HashSet Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut work := bases.toList
  while !work.isEmpty do
    let c := work.head!
    work := work.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let r ← tryCatchRuntimeEx (some <$> (Compiler.LCNF.toDecl c).run (phase := .base))
      (fun _ => pure none)
    if let some d := r then
      if let .code code := d.value then work := (codeConsts code #[]).toList ++ work
  return seen
/-- A module's roots from its attributes' entries: every `@[export]`, every
`[init]` / `[builtin_init]` declaration and its initializer, and `main`. -/
def rootsOfEntries (decls : Array Decl) (exports inits : Array (Name × Name)) : Array Name :=
  let fromInit := inits.foldl (fun a (d, f) => (a.push d).push f) #[]
  let mains := decls.filterMap fun d => if d.name == `main then some d.name else none
  exports.map (·.1) ++ fromInit ++ mains

/-- The roots of a module of the environment. -/
def envModuleRoots (env : Environment) (i : Nat) : Array Name :=
  rootsOfEntries (declMapExt.getModuleEntries env i)
    (exportAttr.ext.getModuleEntries env i)
    (regularInitAttr.ext.getModuleEntries env i ++ builtinInitAttr.ext.getModuleEntries env i)

/-- A module outside the environment (a `lean_exe` root, which no other module
imports), read from its `.olean`: its IR declarations, its roots and its
imports.  An `.olean` that does not carry the IR entries is refused: a module
read as empty would decide nothing. -/
unsafe def readExeModule (m : Name) : IO (Array Decl × Array Name × Array Name) := do
  let path ← findOLean m
  let (md, _) ← readModuleData path
  let get (ext : Name) : Option (Array EnvExtensionEntry) := (md.entries.find? (·.1 == ext)).map (·.2)
  let some ds := get declMapExt.name | throw (IO.userError s!"{m}: its .olean carries no IR entries")
  let decls : Array Decl := ds.map unsafeCast
  let pairs (ext : Name) : Array (Name × Name) := ((get ext).getD #[]).map unsafeCast
  let roots := rootsOfEntries decls (pairs exportAttr.ext.name)
    (pairs regularInitAttr.ext.name ++ pairs builtinInitAttr.ext.name)
  return (decls, roots, md.imports.map (·.module))

/-- How each compiled IR declaration of the kernel image's modules is reached. -/
structure Classified where
  /-- the kernel image's compiled IR declarations -/
  total : Nat := 0
  /-- the IR declarations the kernel image's roots reach (any module) -/
  imageReach : Std.HashSet Name := {}
  /-- reached by the kernel image's roots -/
  live : Nat := 0
  inlineCopies : Array Name := #[]
  derived : Array Name := #[]
  /-- reached only from class (2), with the constant each was compiled from -/
  classTwoOnly : Array (Name × Name) := #[]
  /-- reached by nothing -/
  unreached : Array (Name × Name) := #[]
  /-- the kernel image's IR declarations outside its roots' call graph -/
  outside : Array Compiled := #[]

/-- Classify `universe` (the kernel image's compiled IR declarations) against
`imageRoots` (class 1) and `others` (class 2: each a module's local IR
declarations and its roots). -/
def classify (env : Environment) (decls : Array Compiled) (imageRoots : Array Name)
    (others : Array (Std.HashMap Name Decl × Array Name)) : CoreM Classified := do
  let all := allIRDecls env
  let r1 := irReach all {} imageRoots
  let r2 := others.foldl (fun (acc : Std.HashSet Name) (loc, rs) =>
    (irReach all loc rs).fold (·.insert ·) acc) {}
  let reached := r2.fold (·.insert ·) r1
  let bases := reached.fold (fun (a : Array Name) n => a.push (baseOf env n)) #[]
  let named ← namedBeforeOptimisation bases
  let mut c : Classified := { total := decls.size, imageReach := r1 }
  for u in decls do
    let n := u.decl.name
    if r1.contains n then c := { c with live := c.live + 1 }; continue
    c := { c with outside := c.outside.push u }
    let b := baseOf env n
    if isInlineCopy env b then c := { c with inlineCopies := c.inlineCopies.push n }
    else if r2.contains n then c := { c with classTwoOnly := c.classTwoOnly.push (n, b) }
    else if named.contains b then c := { c with derived := c.derived.push n }
    else c := { c with unreached := c.unreached.push (n, b) }
  return c

/-- The C symbols an IR declaration of module `modIdx` defines: its function
(or, for a constant, its variable) and its initializer, by the code
generator's own naming (`getSymbolStem`, which adds the package prefix). -/
def symbolsOf (env : Environment) (u : Compiled) : Array String :=
  let stem := match getExportNameFor? env u.decl.name with
    | some (.str .anonymous s) => s
    | _ => u.decl.name.mangle (mkPackageSymbolPrefix (env.getModulePackageByIdx? u.modIdx))
  #[stem, "_init_" ++ stem]

/-- A set of constants against its pin, both ways, keyed by the constant's
name as `Name.toString` prints it: a constant found but not pinned, and a pin
no longer found, are each a failure, so the pin can only shrink as code
leaves the class. -/
def reconcile (what : String) (found : Array Name) (pinned : Array String) : Array String := Id.run do
  let f : Std.HashSet String := found.foldl (·.insert ·.toString) {}
  let p : Std.HashSet String := pinned.foldl (·.insert ·) {}
  let mut out := #[]
  for n in f do
    unless p.contains n do out := out.push s!"{what}, not pinned: {n}"
  for n in p do
    unless f.contains n do out := out.push s!"pinned as {what}, but no longer so: {n}"
  if p.size != pinned.size then out := out.push s!"the {what} pin names a constant twice"
  return out

/-- The pin file: the constants reached by nothing, and the constants reached
only from class (2), each with its reason.  A file that does not parse to that
shape, or a class-(2) entry without a reason, is refused. -/
def readPins (j : Json) : Except String (Array String × Array (String × String)) := do
  let un ← (← j.getObjVal? "unreached").getArr?
  let un ← un.mapM (·.getStr?)
  let two ← (← j.getObjVal? "classTwoOnly").getArr?
  let two ← two.mapM fun e => do
    let c ← (← e.getObjVal? "constant").getStr?
    let r ← (← e.getObjVal? "reason").getStr?
    if r.trimAscii.isEmpty then throw s!"class-(2) pin without a reason: {c}"
    return (c, r)
  return (un, two)

end SeLe4n.Testing.CompiledReachAnalysis
