/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

/-!
# The theorem-liveness gate's frozen-stack witness

`tests/TheoremLivenessGate.lean` classifies this module as frozen in its witness
run, so `frozenWitness`, which nothing names, must be left out of the verdict.
-/

namespace SeLe4n.Testing.TheoremLivenessFrozenWitness

theorem frozenWitness : True := trivial

end SeLe4n.Testing.TheoremLivenessFrozenWitness
