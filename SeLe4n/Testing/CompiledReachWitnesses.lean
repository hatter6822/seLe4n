/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

/-!
# Planted witnesses for the compiled-reach gate

One declaration per class the gate decides (`tests/CompiledReachGate.lean`).
The gate classifies this module's compiled IR as it classifies the kernel
image's, with `witnessRoot` (an `@[export]`, read from the attribute) as the
class-(1) root and `classTwoRoot` as the only class-(2) root, and fails unless
each declaration lands in the class its name states.  Nothing imports this
module but the gate, so none of it reaches the kernel's archive.
-/

namespace SeLe4n.Testing.CompiledReachWitnesses

/-- Reached: the class-(1) root calls it. -/
def reachedHelper (n : Nat) : Nat := n * n + 1

/-- Compiler-derived: the root's code names it before optimisation, and the
compiler specialises it away, so no IR call to it remains. -/
@[specialize] def applyTwice (f : Nat → Nat) (n : Nat) : Nat := f (f n)

/-- A witness type whose `Add` instance the root uses. -/
structure Weight where
  val : Nat

/-- Compiler-derived through inlining alone: the root's code names this
instance before optimisation, the compiler inlines it (an instance is
inlined at every use), and no IR declaration reached names it after. -/
instance weightAdd : Add Weight := ⟨fun a b => ⟨a.val * 2 + b.val⟩⟩

/-- A standalone `@[inline]` copy: exempt by the attribute. -/
@[inline] def inlined (n : Nat) : Nat := n + 7

/-- The class-(1) root. -/
@[export sele4n_compiled_reach_witness_root]
def witnessRoot (n : Nat) : Nat :=
  applyTwice reachedHelper (inlined n) + (Weight.mk n + Weight.mk 3).val

/-- Reached only from class (2). -/
def classTwoHelper (n : Nat) : Nat := n * 3 + 2

/-- The class-(2) root the gate names. -/
def classTwoRoot (n : Nat) : Nat := classTwoHelper n + 1

/-- Reached by nothing: the class the gate refuses unless pinned. -/
def unreachedDef (n : Nat) : Nat := n * 5 + 3

end SeLe4n.Testing.CompiledReachWitnesses
