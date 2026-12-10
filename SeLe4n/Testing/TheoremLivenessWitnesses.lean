/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/
import Lean

/-!
# Planted witnesses for the theorem-liveness gate

`tests/TheoremLivenessGate.lean` classifies this module's theorems with this
module's definitions as the only constant roots, beside the real test-module
and anchor roots, and requires each verdict the name states:

* `unreferencedWitness`: named by nothing, so unrooted;
* `eq_handWrittenWitness`: named by nothing, so unrooted; its name begins
  `eq_` like a generated equation lemma's, and it is still classified, since
  generated status is read from the environment, not the name;
* `chainedWitness`: named only by `chainReferrer`, itself unrooted, so both are
  unrooted although `chainedWitness` has a referrer;
* `referencedWitness`: named by the definition `witnessUser`, so live;
* `quotedWitness`: named by a quoted name in `witnessCensus`, so live;
* `testRootedWitness`: named only by a `#check` in the gate's own test
  module, so live through that module's `.ilean`;
* `anchoredWitness`: matched only by a Tier 3 anchor, so live;
* `snippetNamedWitness`: named only by a `#check` in the Tier 3 Lean surface
  module (`tests/InvariantSurfaceChecks.lean`), so live, and live only as an
  anchor: without the anchor roots it is unrooted;
* `commentNamedWitness`: its body holds a comment naming
  `commentOnlyAnchorMarker`, which a Tier 3 anchor matches at the marker's
  definition; the anchors are re-run on the comment-free code view, so the
  comment is no evidence and the witness is unrooted and unreferenced;
* `sourceNamedWitness`: named in a `simp only` list of `sourceNamer` that never
  fires, so live through the module's `.ilean` though no proof term names it;
* `rflSimpWitness`: a `@[simp]` lemma that holds by `rfl`, named by nothing,
  live because `simp` uses such a lemma without leaving a reference;
* `exampleRootedWitness`: a `@[simp]` lemma no declaration and no source
  names, which `simp` uses in an `example` of the gate's own test module, so
  live through that `example`'s elaborated term alone;
* `libraryExampleWitness`: the same, used by an `example` of this library
  module, so live through a library `example`'s elaborated term alone.

`SeLe4n.Testing.TheoremLivenessFrozenWitness` holds the frozen-stack witness.
-/

namespace SeLe4n.Testing.TheoremLivenessWitnesses

theorem unreferencedWitness : True := trivial

theorem eq_handWrittenWitness : True := trivial

theorem chainedWitness : True := trivial

theorem chainReferrer : True ∧ True := ⟨chainedWitness, trivial⟩

theorem referencedWitness : True := trivial

/-- A definition, so a root, that names `referencedWitness`. -/
def witnessUser : Nat := (fun (_ : True) => 0) referencedWitness

theorem quotedWitness : True := trivial

/-- A census-style list naming `quotedWitness` by a quoted name. -/
def witnessCensus : List Lean.Name := [`SeLe4n.Testing.TheoremLivenessWitnesses.quotedWitness]

theorem testRootedWitness : True := trivial

theorem anchoredWitness : True := trivial

theorem snippetNamedWitness : True := trivial

/-- The code a Tier 3 anchor matches; `commentNamedWitness` repeats the name in
a comment only. -/
def commentOnlyAnchorMarker : Nat := 0

theorem commentNamedWitness : True := by
  -- commentOnlyAnchorMarker
  trivial

theorem sourceNamedWitness : (0 : Nat) + 0 = 0 := rfl

/-- A definition, so a root, whose source names `sourceNamedWitness` in a
`simp only` list that makes no progress. -/
def sourceNamer : Nat := by
  first
  | (simp only [sourceNamedWitness]; exact 0)
  | exact 0

@[simp] theorem rflSimpWitness : witnessUser = 0 := rfl

/-- What `exampleRootedWitness` rewrites; the gate's test module states the
goal its `example` closes with `simp`. -/
def exampleWitnessValue (n : Nat) : Nat := if n = n then n else 0

@[simp] theorem exampleRootedWitness (n : Nat) : exampleWitnessValue n = n := by
  simp [exampleWitnessValue]

/-- What `libraryExampleWitness` rewrites. -/
def libraryExampleValue (n : Nat) : Nat := if n = n then n else 0

@[simp] theorem libraryExampleWitness (n : Nat) : libraryExampleValue n = n := by
  simp [libraryExampleValue]

-- `simp` closes this goal with `libraryExampleWitness`, which no declaration
-- and no source names.
example (n : Nat) : libraryExampleValue n = n := by simp

/-- The duplicate check's witnesses (WS-SX SX50): `dupWitnessLeft` and
`dupWitnessRight` differ only in bound-variable and universe names, so they are
one group; `dupWitnessNear` differs by `Type` for `Sort`, so it is no copy. -/
theorem dupWitnessLeft.{u} {α : Sort u} (a : α) : a = a := rfl

theorem dupWitnessRight.{v} {β : Sort v} (b : β) : b = b := rfl

theorem dupWitnessNear.{u} {α : Type u} (a : α) : a = a := rfl

end SeLe4n.Testing.TheoremLivenessWitnesses
