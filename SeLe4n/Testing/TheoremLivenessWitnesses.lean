/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import Lean

/-!
# Planted witnesses for the theorem-liveness gate

`tests/TheoremLivenessGate.lean` classifies this module's theorems with this
module's definitions as the only constant roots, beside the real test-module
and anchor roots, and requires each verdict the name states:

* `unreferencedWitness`: named by nothing, so unrooted;
* `chainedWitness`: named only by `chainReferrer`, itself unrooted, so both are
  unrooted although `chainedWitness` has a referrer;
* `referencedWitness`: named by the definition `witnessUser`, so live;
* `quotedWitness`: named by a quoted name in `witnessCensus`, so live;
* `testRootedWitness`: named only by a `#check` in the gate's own test
  module, so live through that module's `.ilean`;
* `anchoredWitness`: matched only by a Tier 3 anchor, so live.

`SeLe4n.Testing.TheoremLivenessFrozenWitness` holds the frozen-stack witness.
-/

namespace SeLe4n.Testing.TheoremLivenessWitnesses

theorem unreferencedWitness : True := trivial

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

end SeLe4n.Testing.TheoremLivenessWitnesses
