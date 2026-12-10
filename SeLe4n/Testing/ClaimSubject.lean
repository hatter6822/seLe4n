/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/
import Lean.Elab.Command
import SeLe4n.Testing.SecurityTheoremCensus
import SeLe4n.Testing.KernelGuaranteeCensus
import SeLe4n.Kernel.Concurrency.PhaseTheoremManifest

/-!
# Reading a listed claim's subject

The machinery of the claim-subject census (`SeLe4n.Testing.ClaimSubjectCensus`,
whose module documentation states the rule): which theorems the claim
registries list, the subject each one's listing or name gives, and the check
that the subject is among the constants of the theorem's type.  The census
holds the data (its pins and its ledger) and runs the check; this module holds
no data, so a scratch check can run the same reading.
-/

namespace SeLe4n.Testing.ClaimSubject

open Lean Elab Command Meta

/-- Words of Lean's naming grammar that open a name without naming its subject:
`mem_insert` is about `insert`, `not_runnable_…` about `runnable`. -/
def connectives : List String :=
  ["mem", "not", "of", "default", "le", "lt", "eq", "ne", "self", "exists",
   "forall", "two", "no", "and", "or", "iff", "imp"]

/-- Last components Lean generates for a declaration's machinery. -/
def generatedSuffixes : List String :=
  ["rec", "recOn", "casesOn", "below", "brecOn", "binductionOn", "ibelow",
   "noConfusion", "noConfusionType", "injEq", "inj", "sizeOf_spec", "ctorIdx",
   "toCtorIdx", "eq_def", "ext_iff", "ext"]

/-- `n` and each name it extends: an instance's auxiliary declarations live
under the instance's own name. -/
def namePrefixes : Name → List Name
  | .anonymous => []
  | n@(.str p _) => n :: namePrefixes p
  | n@(.num p _) => n :: namePrefixes p

/-- Is `p` an instance under the name Lean generates for an anonymous one
(`instReprFoo`)?  A named instance is a definition of the project's own, and
a definition whose name only begins with `inst` (`installRootServer`) is no
instance.  A name of the generated form (`inst` then a capital) is refused
even where the instance table does not record it (a `local` or `scoped`
instance of another module): what cannot be classified is refused. -/
def generatedInstance (env : Environment) (p : Name) : Bool :=
  match p with
  | .str _ s =>
    s.startsWith "inst" &&
      (((s.toList.drop 4).head?.any Char.isUpper) || Meta.isInstanceCore env p)
  | _ => false

/-- Can `n` be a claim's subject: one of the project's own definitions,
inductives, constructors or opaques, not a theorem and not generated
machinery? -/
def isSubjectConstant (env : Environment) (n : Name) : Bool :=
  (`SeLe4n).isPrefixOf n && !n.isInternal &&
  !(namePrefixes n).any (generatedInstance env ·) &&
  (match n with
   | .str _ s => !(s.startsWith "eq_" || s.startsWith "match_" ||
       s.startsWith "proof_" || generatedSuffixes.contains s)
   | _ => false) &&
  (match env.find? n with
   | some ci => !TheoremLiveness.isTheoremInfo ci
   | none => false)

/-- The namespace prefixes Lean's resolution tries from `ns`, longest first. -/
def namespacePrefixes (ns : Name) : List Name :=
  let cs := ns.components
  ((List.range (cs.length + 1)).map
    (fun k => (cs.take k).foldl (· ++ ·) Name.anonymous)).reverse

/-- What `word` names from inside namespace `ns`, by Lean's own resolution. -/
def resolveFrom (env : Environment) (ns : Name) (word : Name) : Option Name :=
  (namespacePrefixes ns).findSome? fun p =>
    let n := p ++ word
    if isSubjectConstant env n then some n else none

/-- The indexes the name reading needs: every project constant by its last
component, and by its namespace. -/
structure NameIndex where
  byLast : Std.HashMap String (List Name)
  byNamespace : Std.HashMap Name (List Name)

def buildNameIndex (env : Environment) : NameIndex := Id.run do
  let mut byLast : Std.HashMap String (List Name) := {}
  let mut byNs : Std.HashMap Name (List Name) := {}
  for (n, _) in env.constants.toList do
    if !n.isInternal && (`SeLe4n).isPrefixOf n then
      if let .str p s := n then
        byLast := byLast.insert s ((byLast.getD s []).cons n)
        byNs := byNs.insert p ((byNs.getD p []).cons n)
  return { byLast, byNamespace := byNs }

/-- Capitalise a word's first letter: `labelingContextValid` names the
structure predicate `LabelingContextValid`. -/
def capitalised (w : String) : String :=
  match w.toList with
  | c :: cs => String.ofList (c.toUpper :: cs)
  | [] => w

/-- The subject candidates a theorem's name gives, with the rule that gave
them; empty when the name names nothing. -/
def nameSubjects (env : Environment) (ix : NameIndex) (thm : Name) :
    String × List Name := Id.run do
  let last := match thm with | .str _ s => s | _ => ""
  let ns := thm.getPrefix
  let words0 := (last.splitOn "_").filter (· ≠ "")
  let words := match words0.dropWhile (connectives.contains ·) with
    | [] => words0 | ws => ws
  -- The longest run of words Lean's own resolution finds.
  let runs := ((List.range words.length).map
    (fun k => "_".intercalate (words.take (k + 1)))).reverse
  if let some (k, n) := (runs.zip ((List.range words.length).map (words.length - ·))).findSome?
      (fun (r, k) => (resolveFrom env ns r.toName).map (k, ·)) then
    -- A word after the run may name a declaration local to it: the theorem
    -- `descendantsOf_go_nil` is about `descendantsOf.go`.
    match words[k]? with
    | some w =>
      if isSubjectConstant env (n ++ w.toName) then return ("resolved", [n, n ++ w.toName])
      else return ("resolved", [n])
    | none => return ("resolved", [n])
  if isSubjectConstant env ns then
    return ("namespace", [ns])
  let some w := words.head? | return ("none", [])
  let exact := ((ix.byLast.getD w []) ++ (ix.byLast.getD (capitalised w) [])).filter
    (isSubjectConstant env)
  let local_ := ((namespacePrefixes ns).filter (·.components.length ≥ 2)).flatMap fun p =>
    (ix.byNamespace.getD p []).filter fun n =>
      (match n with | .str _ s => s.startsWith w | _ => false) && isSubjectConstant env n
  match exact ++ local_ with
  | [] => return ("none", [])
  | cs => return ("word", cs)

/-- Does the type state `subject`: the constant itself, or, for a structure
field, the constructor a structure update elaborates to? -/
def subjectStated (env : Environment) (used : Array Name) (subject : Name) : Bool :=
  used.contains subject ||
    match env.getProjectionFnInfo? subject with
    | some pi => used.contains pi.ctorName
    | none => false

/-- One listed claim: the theorem, the registry that lists it, and the subject
the registry itself determines, if any. -/
structure Claim where
  theoremName : Name
  listing : String
  listedSubject : Option Name := none

open SeLe4n.Kernel.Concurrency in
/-- Every theorem the claim registries list.  The inventories are read through
the phase manifest's own census (`censusInventories`, `censusResolve`), so an
identifier resolves here to the constant the manifest counts; an entry whose
type is not a proposition is a registered definition, not a claim, and is
counted apart. -/
def listedClaims : MetaM (Array Claim × Nat) := do
  let env ← getEnv
  let mut out : Array Claim := #[]
  for (prop, n) in SecurityTheoremCensus.securityTheorems do
    out := out.push { theoremName := n, listing := s!"security census ({prop})" }
  for (sub, n) in KernelGuaranteeCensus.guaranteeTheorems do
    out := out.push { theoremName := n, listing := s!"kernel-guarantee census ({sub})" }
  let idx ← censusIndex
  let mut definitions := 0
  for (inv, ns, ids) in censusInventories do
    for i in ids do
      let (resolved, isProposition) ← censusResolve idx ns i
      unless isProposition do
        definitions := definitions + 1
        continue
      let category := if inv == "lockPrimitives" then
          (lockPrimitives.find? (·.identifier == resolved)).bind (·.category.subject?)
        else none
      out := out.push { theoremName := resolved, listing := s!"inventory {inv}",
                        listedSubject := category }
  for a in smpLatentInventory do
    if (env.find? a.sourceTheorem).any TheoremLiveness.isTheoremInfo then
      out := out.push { theoremName := a.sourceTheorem, listing := "smpLatentInventory" }
  for a in smpRetiredInventory do
    if (env.find? a.anchor).any TheoremLiveness.isTheoremInfo then
      out := out.push { theoremName := a.anchor, listing := "smpRetiredInventory" }
  return (out, definitions)

/-- `file:line` of a declaration, for the report. -/
def declLocation (n : Name) : MetaM String := do
  let env ← getEnv
  let mod := ((env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?).getD `unknown
  let line := ((← findDeclarationRanges? n).map (·.range.pos.line)).getD 0
  return s!"{mod}:{line}"

/-- The subject candidates for a claim and the rule that chose them: the
listing's own subject, else the theorem's name, else a pin. -/
def claimSubjects (env : Environment) (ix : NameIndex) (pins : List (Name × Name)) (c : Claim) :
    String × List Name :=
  match c.listedSubject with
  | some s => ("category", [s])
  | none =>
    let (rule, cs) := nameSubjects env ix c.theoremName
    let used := ((env.find? c.theoremName).map (·.type.getUsedConstants)).getD #[]
    if cs.any (subjectStated env used) then (rule, cs) else
    match pins.filter (·.1 == c.theoremName) with
    | [] => (rule, cs)
    | ps => ("pinned", ps.map (·.2))

/-- Every failure of the check, as report lines; empty when it passes. -/
def censusFailures (pins : List (Name × Name)) (ledger : List (Name × String)) : MetaM (Array String × Nat × Nat) := do
  let env ← getEnv
  let ix := buildNameIndex env
  let (claims, definitions) ← listedClaims
  if claims.isEmpty then
    return (#["claim-subject census: no claim is listed; the check would pass vacuously"], 0, 0)
  let mut failures : Array String := #[]
  let mut passed : NameSet := {}
  let mut failed : NameSet := {}
  for c in claims do
    let some ci := env.find? c.theoremName
      | failures := failures.push s!"`{c.theoremName}` ({c.listing}) is not in the environment"
    let used := ci.type.getUsedConstants
    let (rule, cs) := claimSubjects env ix pins c
    if cs.any (subjectStated env used) then
      passed := passed.insert c.theoremName
    else
      failed := failed.insert c.theoremName
      unless ledger.any (·.1 == c.theoremName) do
        let why := if cs.isEmpty then "names no subject" else
          s!"does not state its subject ({rule}: {cs.take 4})"
        failures := failures.push
          s!"{← declLocation c.theoremName} `{c.theoremName}` ({c.listing}) {why}"
  -- The ledger shrinks only: every entry is a listed claim that still fails.
  for (n, cls) in ledger do
    if passed.contains n && !failed.contains n then
      failures := failures.push s!"ledger entry `{n}` {cls} now states its subject: remove it"
    else if !failed.contains n then
      failures := failures.push s!"ledger entry `{n}` {cls} is no listed claim"
  -- A pin is for a subject the code cannot derive, and names a subject.
  for (n, s) in pins do
    unless isSubjectConstant env s do
      failures := failures.push s!"pin `{n}` ↦ `{s}`: not an operation or model function"
    if let some ci := env.find? s then
      if ← isProp ci.type <||> (do
          let ty ← forallTelescope ci.type fun _ b => pure b
          pure ty.isProp) then
        failures := failures.push s!"pin `{n}` ↦ `{s}`: a predicate is the claim's property, not its subject"
    unless claims.any (·.theoremName == n) do
      failures := failures.push s!"pin `{n}` names no listed claim"
    let (_, cs) := nameSubjects env ix n
    let used := ((env.find? n).map (·.type.getUsedConstants)).getD #[]
    if cs.any (subjectStated env used) then
      failures := failures.push s!"pin `{n}` is stale: its name already gives its subject"
  return (failures, claims.size, definitions)


end SeLe4n.Testing.ClaimSubject
