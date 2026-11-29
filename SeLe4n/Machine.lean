-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude
import SeLe4n.Kernel.Concurrency.Types

namespace SeLe4n

-- WS-SM SM5.I (per-core register banks): `MachineState` carries one register
-- file *per core* (`Vector RegisterFile numCores`).  `numCores` / `CoreId` /
-- `bootCoreId` come from `Kernel.Concurrency.Types` (a leaf-ish module whose
-- import closure — `Prelude`, `BarrierComposition`, `RobinHood.*` — never
-- reaches `Machine`, so this import introduces no cycle).
open Kernel.Concurrency (numCores CoreId bootCoreId)

/-- Bounded general-purpose register index.
    ARM64: 31 GPRs (x0–x30), plus pc and sp as separate fields.
    Replaces the former `abbrev RegName := Nat` to prevent namespace confusion
    between register indices and other Nat-typed fields. -/
structure RegName where
  val : Nat
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace RegName

/-- Constructor helper for migration ergonomics. -/
@[inline] def ofNat (n : Nat) : RegName := ⟨n⟩

/-- Projection helper for migration ergonomics. -/
@[inline] def toNat (r : RegName) : Nat := r.val

instance : ToString RegName where
  toString r := toString r.toNat

/-- R7-B/L-02: ARM64 GPR count — 31 general-purpose registers (x0–x30) plus
    the zero register (xzr), totaling 32 GPR indices.
    PC and SP are separate `RegisterFile` fields, not GPR indices. -/
def arm64GPRCount : Nat := 32

/-- R7-B/L-02: A register index is valid if it falls within the ARM64 GPR range.
    This predicate is a refinement — `RegName` wraps unbounded `Nat` for proof
    ergonomics, but hardware operations should only use valid indices. -/
def isValid (r : RegName) : Prop := r.val < arm64GPRCount

/-- R7-B/L-02: Decidable validity check for runtime bounds checking. -/
@[inline] def isValidDec (r : RegName) : Bool := r.val < arm64GPRCount

/-- R7-B/L-02: `isValidDec` reflects `isValid`. -/
theorem isValidDec_iff (r : RegName) : r.isValidDec = true ↔ r.isValid := by
  simp [isValidDec, isValid]

/-- Extensionality theorem for RegName. -/
theorem ext {a b : RegName} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

end RegName

/-- Register-width machine word. Carries the raw word from which typed kernel
    references are decoded at syscall boundaries.
    Replaces the former `abbrev RegValue := Nat` to prevent namespace confusion
    between register values and other Nat-typed fields.

    WS-SX SX1.3: the word is a `UInt64`, as the register holds it.  A `Nat`
    field made every word `≥ 2^63` a heap number, so reading such a register
    allocated; a `UInt64` is a scalar of every value. -/
structure RegValue where
  /-- The register's machine word. -/
  word : UInt64
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace RegValue

/-- The word's value as a number (`< 2^64`, `val_lt`). -/
@[inline] def val (r : RegValue) : Nat := r.word.toNat

/-- The register value of a machine word. -/
@[inline] def ofWord (w : UInt64) : RegValue := ⟨w⟩

/-- Constructor helper: the number reduced to a word, as a 64-bit register
    holds it (`toNat_ofNat`: exact below `2^64`). -/
@[inline] def ofNat (n : Nat) : RegValue := ⟨UInt64.ofNat n⟩

/-- Projection helper for migration ergonomics. -/
@[inline] def toNat (r : RegValue) : Nat := r.val

@[simp] theorem val_mk (w : UInt64) : (RegValue.mk w).val = w.toNat := rfl

@[simp] theorem val_ofWord (w : UInt64) : (RegValue.ofWord w).val = w.toNat := rfl

/-- A number's register value is the number modulo `2 ^ 64`. -/
theorem val_ofNat (n : Nat) : (RegValue.ofNat n).val = n % 2 ^ 64 := by
  simp only [RegValue.ofNat, val, UInt64.toNat_ofNat']

/-- A number below `2 ^ 64` is its register value's. -/
theorem val_ofNat_of_lt {n : Nat} (h : n < 2 ^ 64) : (RegValue.ofNat n).val = n := by
  rw [val_ofNat, Nat.mod_eq_of_lt h]

/-- Every register value is below `2^64`. -/
theorem val_lt (r : RegValue) : r.val < 2 ^ 64 := UInt64.toNat_lt_size r.word

/-- R7-C/L-03: A register value is valid if it fits in one machine word. -/
@[inline] def valid (r : RegValue) : Prop := isWord64 r.val

/-- Every register value is valid: its word is below `2^64`. -/
theorem valid_word (r : RegValue) : r.valid := r.val_lt

/-- A register value read from a 64-bit word is valid. -/
theorem valid_of_uint64 (x : UInt64) : RegValue.valid ⟨x⟩ :=
  UInt64.toNat_lt_size x

/-- A register value read from a 32-bit word is valid. -/
theorem valid_of_uint32 (x : UInt32) : RegValue.valid ⟨x.toUInt64⟩ :=
  UInt64.toNat_lt_size _

instance : ToString RegValue where
  toString r := toString r.toNat

/-- Extensionality theorem for RegValue: a word is determined by its value. -/
theorem ext {a b : RegValue} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [val_mk] at h; rw [UInt64.toNat_inj.mp h]

/-- Two register values are equal exactly when their values are. -/
theorem eq_iff_val {a b : RegValue} : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, ext⟩

end RegValue

-- ============================================================================
-- LawfulHashable, EquivBEq, LawfulBEq instances for RegName and RegValue
-- ============================================================================

instance : LawfulHashable RegName where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable RegValue where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : EquivBEq RegName := ⟨⟩
instance : EquivBEq RegValue := ⟨⟩

instance : LawfulBEq RegName where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq RegValue where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _

-- ============================================================================
-- Roundtrip and injectivity proofs for RegName and RegValue
-- ============================================================================

/-- RegName roundtrip — construct then project. -/
theorem RegName.toNat_ofNat (n : Nat) : (RegName.ofNat n).toNat = n := rfl
/-- RegName roundtrip — project then reconstruct. -/
theorem RegName.ofNat_toNat (r : RegName) : RegName.ofNat r.toNat = r := rfl
/-- RegName injectivity. -/
theorem RegName.ofNat_injective {n₁ n₂ : Nat} (h : RegName.ofNat n₁ = RegName.ofNat n₂) : n₁ = n₂ := by
  cases h; rfl

/-- RegValue roundtrip — construct then project, for a number below `2^64`. -/
theorem RegValue.toNat_ofNat {n : Nat} (h : n < 2 ^ 64) : (RegValue.ofNat n).toNat = n := by
  exact RegValue.val_ofNat_of_lt h
/-- RegValue roundtrip — project then reconstruct. -/
theorem RegValue.ofNat_toNat (r : RegValue) : RegValue.ofNat r.toNat = r := by
  cases r; simp only [RegValue.ofNat, RegValue.toNat, RegValue.val, UInt64.ofNat_toNat]
/-- RegValue injectivity, below `2^64`. -/
theorem RegValue.ofNat_injective {n₁ n₂ : Nat} (h₁ : n₁ < 2 ^ 64) (h₂ : n₂ < 2 ^ 64)
    (h : RegValue.ofNat n₁ = RegValue.ofNat n₂) : n₁ = n₂ := by
  rw [← RegValue.toNat_ofNat h₁, ← RegValue.toNat_ofNat h₂, h]

/-- L-02/WS-E6: Byte-addressed memory store used by the abstract machine model.

**Zero-default semantics:** The default `Memory` function returns `0 : UInt8` for
all addresses (`fun _ => 0`). This models zero-initialized physical memory at boot
time — a common hardware convention and an explicit seL4 kernel assumption for
zeroed untyped memory regions.

**No page-fault model:** Memory access is total (every address returns a byte).
The model does not distinguish mapped from unmapped pages; access control is
enforced at the VSpace adapter layer (`vspaceLookup` returns `translationFault`
for unmapped virtual addresses). Future work may add a partial-memory model
behind the existing `RuntimeBoundaryContract.memoryAccessAllowed` predicate.

**Migration path:** When/if the model introduces partial memory or page-table
effects, the `Memory` type will change to `PAddr → Option UInt8` or an
equivalent, and adapter bridges will convert between the new and old interfaces.
The `RuntimeBoundaryContract.memoryAccessAllowed` predicate already provides
the extension point for this transition. -/
abbrev Memory := PAddr → UInt8

-- ============================================================================
-- AG3-B: MemoryKind and MemoryRegion (moved before MachineState for field use)
-- ============================================================================

/-- H3-prep: Classification of physical memory region kinds.

Used by platform bindings to declare the hardware memory map. Kernel-level
proofs remain total over `Memory = PAddr → UInt8`; the `MemoryKind` annotation
enables platform-specific access checks and MMU permission assignments. -/
inductive MemoryKind where
  | ram
  | device
  | reserved
  deriving Repr, DecidableEq

/-- H3-prep: A contiguous physical memory region with a declared kind.

Platforms declare their memory map as a list of `MemoryRegion` entries. The
abstract kernel does not enforce these bounds directly — enforcement happens
at the `RuntimeBoundaryContract.memoryAccessAllowed` predicate. This type
provides the vocabulary for platform bindings to express address constraints
that the contract can reference. -/
structure MemoryRegion where
  base : PAddr
  size : Nat
  kind : MemoryKind
  deriving Repr, DecidableEq

namespace MemoryRegion

/-- The end address (exclusive) of a memory region. -/
@[inline] def endAddr (r : MemoryRegion) : Nat := r.base.toNat + r.size

/-- Check whether a physical address falls within this region. -/
@[inline] def contains (r : MemoryRegion) (addr : PAddr) : Bool :=
  r.base.toNat ≤ addr.toNat && addr.toNat < r.endAddr

/-- Two regions overlap if their address ranges intersect. -/
def overlaps (r₁ r₂ : MemoryRegion) : Bool :=
  r₁.base.toNat < r₂.endAddr && r₂.base.toNat < r₁.endAddr

theorem contains_iff (r : MemoryRegion) (addr : PAddr) :
    r.contains addr = true ↔ r.base.toNat ≤ addr.toNat ∧ addr.toNat < r.endAddr := by
  simp [contains, endAddr]

/-- WS-H11/A-05: A memory region is well-formed when its size is positive and its end
    address does not overflow the physical address space. This is a `Prop` proof
    obligation — callers must provide evidence that the region satisfies both
    conditions. S1-B: Converted from `Bool` runtime check to `Prop` to ensure
    malformed regions cannot be constructed without explicit proof. -/
def wellFormed (r : MemoryRegion) (physAddrWidth : Nat) : Prop :=
  r.size > 0 ∧ r.endAddr ≤ 2 ^ physAddrWidth

/-- Decidable instance for `MemoryRegion.wellFormed`, enabling `decide`/`native_decide`
    and `if`-expressions over the predicate. -/
instance (r : MemoryRegion) (w : Nat) : Decidable (r.wellFormed w) :=
  inferInstanceAs (Decidable (_ ∧ _))

end MemoryRegion

/-- The number of words a thread's context occupies: `x0`–`x30`, `SP_EL0`,
`ELR_EL1`, `SPSR_EL1` and `TPIDR_EL0`, the order of the HAL's trap frame. -/
def Kernel.Architecture.trapFrameWordCount : Nat := 35

/-- The index of `SP_EL0` in the context's word layout. -/
def Kernel.Architecture.trapFrameSpWord : Nat := 31

/-- The index of `SPSR_EL1` (the processor state the thread resumes with). -/
def Kernel.Architecture.trapFramePstateWord : Nat := 33

/-- The index of `TPIDR_EL0` (the thread pointer the thread resumes with). -/
def Kernel.Architecture.trapFrameTpidrWord : Nat := 34

/-- **A thread's register context**: the thirty-five 64-bit words the HAL saves
on a trap and restores on return, in the trap frame's order — `x0`–`x30`, then
`SP_EL0`, `ELR_EL1`, `SPSR_EL1` and `TPIDR_EL0`.

The registers are machine words, so the file holds exactly what the hardware
holds: no value outside `[0, 2^64)` exists to be narrowed at the boundary, and
the file is a value with lawful decidable equality.  A structure whose fields
are all `UInt64` compiles to one constructor object with no object fields and
`8 · 35` scalar bytes, field `i` at byte offset `8 · i` — the layout the HAL's
trap frame has, so a saved context is the trap frame's words, stored by value.

`x31` names the zero register: `gpr` reads it as `0` and `writeReg` ignores a
write to it.  `default` (every field `0`) is a fresh thread's context and every
core's bank at boot. -/
structure RegisterFile where
  /-- `x0`. -/
  x0 : UInt64 := 0
  /-- `x1`. -/
  x1 : UInt64 := 0
  /-- `x2`. -/
  x2 : UInt64 := 0
  /-- `x3`. -/
  x3 : UInt64 := 0
  /-- `x4`. -/
  x4 : UInt64 := 0
  /-- `x5`. -/
  x5 : UInt64 := 0
  /-- `x6`. -/
  x6 : UInt64 := 0
  /-- `x7`. -/
  x7 : UInt64 := 0
  /-- `x8`. -/
  x8 : UInt64 := 0
  /-- `x9`. -/
  x9 : UInt64 := 0
  /-- `x10`. -/
  x10 : UInt64 := 0
  /-- `x11`. -/
  x11 : UInt64 := 0
  /-- `x12`. -/
  x12 : UInt64 := 0
  /-- `x13`. -/
  x13 : UInt64 := 0
  /-- `x14`. -/
  x14 : UInt64 := 0
  /-- `x15`. -/
  x15 : UInt64 := 0
  /-- `x16`. -/
  x16 : UInt64 := 0
  /-- `x17`. -/
  x17 : UInt64 := 0
  /-- `x18`. -/
  x18 : UInt64 := 0
  /-- `x19`. -/
  x19 : UInt64 := 0
  /-- `x20`. -/
  x20 : UInt64 := 0
  /-- `x21`. -/
  x21 : UInt64 := 0
  /-- `x22`. -/
  x22 : UInt64 := 0
  /-- `x23`. -/
  x23 : UInt64 := 0
  /-- `x24`. -/
  x24 : UInt64 := 0
  /-- `x25`. -/
  x25 : UInt64 := 0
  /-- `x26`. -/
  x26 : UInt64 := 0
  /-- `x27`. -/
  x27 : UInt64 := 0
  /-- `x28`. -/
  x28 : UInt64 := 0
  /-- `x29`. -/
  x29 : UInt64 := 0
  /-- `x30`. -/
  x30 : UInt64 := 0
  /-- `SP_EL0`, the stack pointer (word 31). -/
  sp : UInt64 := 0
  /-- `ELR_EL1`, the program counter the thread resumes at (word 32). -/
  pc : UInt64 := 0
  /-- `SPSR_EL1` at the trap (word 33): the condition flags, the exception level
  and stack selector (`M[3:0]`) and the interrupt masks the thread returns to.  A
  thread preempted between a compare and its branch resumes with the wrong
  condition unless this is saved with the rest of its context.  `0` is `EL0t`
  with every flag clear and every interrupt unmasked — a fresh thread's state. -/
  pstate : UInt64 := 0
  /-- The thread pointer `TPIDR_EL0` (word 34), which EL0 writes and reads with
  no trap.  It is thread state, not core state: a switch that does not save and
  restore it hands one thread's value to the next — a 64-bit storage channel
  between any two threads that share a core.  seL4 carries it as `TLS_BASE`. -/
  tpidr : UInt64 := 0
  deriving DecidableEq, Inhabited

/-- R6-C/R7-B: Number of general-purpose register indices (`x0`–`x30` and the
    zero register).
    ARM64: 32 (x0–x30 plus xzr/zero register). Tied to `RegName.arm64GPRCount`
    for consistency with the hardware register model. -/
def registerFileGPRCount : Nat := RegName.arm64GPRCount


namespace RegisterFile

open Kernel.Architecture (trapFrameWordCount)

/-- Word `b` of the layout, indexed by a byte — the form the compiler lowers to
a jump table (a `match` on `UInt8` literals compiles to `uint8_t` compares the C
compiler folds; one on `Nat` literals to a chain of `lean_nat_dec_eq`).  `0`
past the layout. -/
def wordOfByte (rf : RegisterFile) : UInt8 → UInt64
  | 0 => rf.x0
  | 1 => rf.x1
  | 2 => rf.x2
  | 3 => rf.x3
  | 4 => rf.x4
  | 5 => rf.x5
  | 6 => rf.x6
  | 7 => rf.x7
  | 8 => rf.x8
  | 9 => rf.x9
  | 10 => rf.x10
  | 11 => rf.x11
  | 12 => rf.x12
  | 13 => rf.x13
  | 14 => rf.x14
  | 15 => rf.x15
  | 16 => rf.x16
  | 17 => rf.x17
  | 18 => rf.x18
  | 19 => rf.x19
  | 20 => rf.x20
  | 21 => rf.x21
  | 22 => rf.x22
  | 23 => rf.x23
  | 24 => rf.x24
  | 25 => rf.x25
  | 26 => rf.x26
  | 27 => rf.x27
  | 28 => rf.x28
  | 29 => rf.x29
  | 30 => rf.x30
  | 31 => rf.sp
  | 32 => rf.pc
  | 33 => rf.pstate
  | 34 => rf.tpidr
  | _ => 0

/-- Word `i` of the layout; `0` past it.  One bound test on the `Nat`, then
`wordOfByte` on the index narrowed to a byte (exact below the bound). -/
def word (rf : RegisterFile) (i : Nat) : UInt64 :=
  if i < trapFrameWordCount then rf.wordOfByte i.toUInt8 else 0

/-- A word past the layout reads as `0`. -/
theorem word_of_ge (rf : RegisterFile) (i : Nat) (h : ¬ i < trapFrameWordCount) :
    rf.word i = 0 := by
  simp [word, h]

/-- The register file whose word `i` is `w i`.  Inlined, so a caller's `w` is
applied at each index directly rather than through a closure.

This is the Lean-side layout pin: the constructor is applied *positionally*,
so field `i` is `w i` by construction, and `word_ofWords` (which reads each
field by *name*) proves that declared position `i` is layout word `i`.  A field
reordered or inserted without the same change here and in `wordOfByte` fails
to elaborate. -/
@[inline] def ofWords (w : Nat → UInt64) : RegisterFile :=
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13, w 14, w 15, w 16, w 17, w 18, w 19, w 20, w 21, w 22, w 23, w 24, w 25, w 26, w 27, w 28, w 29, w 30, w 31, w 32, w 33, w 34⟩

/-- **Encoding a register file's words and decoding them is the identity.** -/
@[simp] theorem ofWords_word (rf : RegisterFile) : ofWords rf.word = rf := by
  cases rf; rfl

/-- Two word functions that agree on the layout's words build the same file. -/
theorem ofWords_congr (w w' : Nat → UInt64)
    (h : ∀ i, i < trapFrameWordCount → w i = w' i) : ofWords w = ofWords w' := by
  simp only [ofWords]
  congr 1 <;> exact h _ (by decide)

/-- **Decoding then encoding is the identity on the layout's words.** -/
@[simp] theorem word_ofWords (w : Nat → UInt64) :
    ∀ i, i < trapFrameWordCount → (ofWords w).word i = w i
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | 20, _ => rfl
  | 21, _ => rfl
  | 22, _ => rfl
  | 23, _ => rfl
  | 24, _ => rfl
  | 25, _ => rfl
  | 26, _ => rfl
  | 27, _ => rfl
  | 28, _ => rfl
  | 29, _ => rfl
  | 30, _ => rfl
  | 31, _ => rfl
  | 32, _ => rfl
  | 33, _ => rfl
  | 34, _ => rfl
  | n + 35, h => absurd h (by unfold trapFrameWordCount; omega)

/-- Two register files with the same words are equal — the layout reads every
field. -/
theorem ext_word {a b : RegisterFile} (h : ∀ i, i < trapFrameWordCount → a.word i = b.word i) :
    a = b := by
  rw [← ofWords_word a, ← ofWords_word b]
  exact ofWords_congr _ _ h

/-- **General-purpose register `r`** as a `RegValue`: `x0`–`x30` for `r.val < 31`;
`x31` — the zero register — and every index past it read as `0`. -/
def gpr (rf : RegisterFile) (r : RegName) : RegValue :=
  if r.val < 31 then ⟨rf.word r.val⟩ else ⟨0⟩

/-- A register file from its `pc`, `sp` and a function giving each of the
thirty-one general-purpose registers by index; `pstate` and `tpidr` are `0`. -/
@[inline] def withGprs (pc sp : UInt64) (g : Nat → UInt64) : RegisterFile :=
  { ofWords (fun i => if i < 31 then g i else 0) with pc, sp }

/-- **Two register files are equal when their `pc`, `sp`, general-purpose
registers, `pstate` and `tpidr` agree.**  `x0`–`x30` are recovered from `gpr`,
since a word is determined by its `toNat`. -/
theorem ext {a b : RegisterFile}
    (hpc : a.pc = b.pc) (hsp : a.sp = b.sp) (hgpr : ∀ r, a.gpr r = b.gpr r)
    (hps : a.pstate = b.pstate) (htp : a.tpidr = b.tpidr) :
    a = b := by
  apply ext_word
  intro i hi
  by_cases hg : i < 31
  · have h := hgpr ⟨i⟩
    simp only [gpr, hg, if_true, RegValue.mk.injEq] at h
    exact h
  · have : i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 := by
      unfold trapFrameWordCount at hi; omega
    rcases this with rfl | rfl | rfl | rfl
    · exact hsp
    · exact hpc
    · exact hps
    · exact htp

/-- `BEq` is decidable equality's, so it is lawful: `==` on register files is
propositional equality. -/
theorem beq_iff_eq' (a b : RegisterFile) : (a == b) = true ↔ a = b := beq_iff_eq

/-- `==` is reflexive.  Kept for the consumers that still cite it; a corollary of
`LawfulBEq`. -/
theorem beq_self (a : RegisterFile) : (a == a) = true := beq_self_eq_true a

/-- `==` is symmetric (a `LawfulBEq` corollary, kept for its consumers). -/
theorem beq_symm {a b : RegisterFile} (h : (a == b) = true) : (b == a) = true := by
  rw [beq_iff_eq] at h ⊢; exact h.symm

/-- `==` is transitive (a `LawfulBEq` corollary, kept for its consumers). -/
theorem beq_trans {a b c : RegisterFile} (hab : (a == b) = true) (hbc : (b == c) = true) :
    (a == c) = true := by
  rw [beq_iff_eq] at hab hbc ⊢; exact hab.trans hbc

end RegisterFile

/-- `RegisterFile`'s trace form: the program counter and stack pointer, as the
trace harness has always printed it. -/
instance : Repr RegisterFile where
  reprPrec rf _ := s!"RegisterFile(pc={rf.pc.toNat}, sp={rf.sp.toNat})"


-- ============================================================================
-- AG3-G (H3-ARCH-06): System Register Model
-- ============================================================================

/-- AG3-G: ARM64 system register file.
    Models the key system registers used during exception handling and
    MMU configuration. All values are `UInt64` matching 64-bit register width.

    **Exception registers**: Saved/restored on exception entry/return.
    **Configuration registers**: Set during boot, read during page table walks. -/
structure SystemRegisterFile where
  /-- ELR_EL1: Exception Link Register (return address on exception) -/
  elr_el1 : UInt64 := 0
  /-- ESR_EL1: Exception Syndrome Register (exception cause encoding) -/
  esr_el1 : UInt64 := 0
  /-- SPSR_EL1: Saved Program Status Register -/
  spsr_el1 : UInt64 := 0
  /-- FAR_EL1: Fault Address Register -/
  far_el1 : UInt64 := 0
  /-- SCTLR_EL1: System Control Register (MMU enable, caches, alignment) -/
  sctlr_el1 : UInt64 := 0
  /-- TCR_EL1: Translation Control Register (page table granule, address sizes) -/
  tcr_el1 : UInt64 := 0
  /-- TTBR0_EL1: Translation Table Base Register 0 (user-space page table) -/
  ttbr0_el1 : UInt64 := 0
  /-- TTBR1_EL1: Translation Table Base Register 1 (kernel-space page table) -/
  ttbr1_el1 : UInt64 := 0
  /-- MAIR_EL1: Memory Attribute Indirection Register -/
  mair_el1 : UInt64 := 0
  /-- VBAR_EL1: Vector Base Address Register (exception vector table base) -/
  vbar_el1 : UInt64 := 0
  deriving Repr, DecidableEq

instance : Inhabited SystemRegisterFile where
  default := {}

/-- **WS-BP BP7.9: a thread's FP/SIMD context** — `v0`–`v31`, `FPCR`, `FPSR`, as
the HAL hands it over.

Each 128-bit vector register is two doublewords, low first: word `2 · n` is
`v`n`'s bits [63:0] and word `2 · n + 1` its bits [127:64], the order the HAL's
save and load routines store and load them (`fp_context.S`, one `stp qN, qN+1`
per pair); then `FPCR`, then `FPSR` — `fpContextWordCount` words in all.

This is the boundary representation of the context: the HAL moves the whole of
it across the FFI in **one** call each way (`Platform.FFI.ffiFpCapture` in,
`Platform.FFI.ffiFpStageContext` out), where the seam used to issue one call per
word.  A structure whose fields are all `UInt64` compiles to a single
constructor object with no object fields and `8 · 66` scalar bytes, field `i` at
byte offset `8 · i` — the layout `rust/sele4n-hal/src/ffi.rs` reads and writes
(`FP_CONTEXT_SCALAR_BYTES`).  The layout is pinned the same way as
`RegisterFile`'s: `ofWords` applies the constructor *positionally*
while `word` reads by field *name*, so `word_ofWords` proves declared position
`i` is layout word `i`; the HAL refuses an object of any other allocated size;
and `rust/sele4n-lean-boundary` executes the compiled layout against the
HAL's offsets on the host.

A fresh thread's context is all zeroes (`default`, every word `0`:
`FpContext.default_word`), which is what the lazy switch loads the first time
the thread uses FP/SIMD: the load overwrites every register it names, so nothing
a previous occupant of the core's registers left behind is visible to it. -/
structure FpContext where
  /-- `v0` bits [63:0] (word 0). -/
  v0Lo : UInt64
  /-- `v0` bits [127:64] (word 1). -/
  v0Hi : UInt64
  /-- `v1` bits [63:0] (word 2). -/
  v1Lo : UInt64
  /-- `v1` bits [127:64] (word 3). -/
  v1Hi : UInt64
  /-- `v2` bits [63:0] (word 4). -/
  v2Lo : UInt64
  /-- `v2` bits [127:64] (word 5). -/
  v2Hi : UInt64
  /-- `v3` bits [63:0] (word 6). -/
  v3Lo : UInt64
  /-- `v3` bits [127:64] (word 7). -/
  v3Hi : UInt64
  /-- `v4` bits [63:0] (word 8). -/
  v4Lo : UInt64
  /-- `v4` bits [127:64] (word 9). -/
  v4Hi : UInt64
  /-- `v5` bits [63:0] (word 10). -/
  v5Lo : UInt64
  /-- `v5` bits [127:64] (word 11). -/
  v5Hi : UInt64
  /-- `v6` bits [63:0] (word 12). -/
  v6Lo : UInt64
  /-- `v6` bits [127:64] (word 13). -/
  v6Hi : UInt64
  /-- `v7` bits [63:0] (word 14). -/
  v7Lo : UInt64
  /-- `v7` bits [127:64] (word 15). -/
  v7Hi : UInt64
  /-- `v8` bits [63:0] (word 16). -/
  v8Lo : UInt64
  /-- `v8` bits [127:64] (word 17). -/
  v8Hi : UInt64
  /-- `v9` bits [63:0] (word 18). -/
  v9Lo : UInt64
  /-- `v9` bits [127:64] (word 19). -/
  v9Hi : UInt64
  /-- `v10` bits [63:0] (word 20). -/
  v10Lo : UInt64
  /-- `v10` bits [127:64] (word 21). -/
  v10Hi : UInt64
  /-- `v11` bits [63:0] (word 22). -/
  v11Lo : UInt64
  /-- `v11` bits [127:64] (word 23). -/
  v11Hi : UInt64
  /-- `v12` bits [63:0] (word 24). -/
  v12Lo : UInt64
  /-- `v12` bits [127:64] (word 25). -/
  v12Hi : UInt64
  /-- `v13` bits [63:0] (word 26). -/
  v13Lo : UInt64
  /-- `v13` bits [127:64] (word 27). -/
  v13Hi : UInt64
  /-- `v14` bits [63:0] (word 28). -/
  v14Lo : UInt64
  /-- `v14` bits [127:64] (word 29). -/
  v14Hi : UInt64
  /-- `v15` bits [63:0] (word 30). -/
  v15Lo : UInt64
  /-- `v15` bits [127:64] (word 31). -/
  v15Hi : UInt64
  /-- `v16` bits [63:0] (word 32). -/
  v16Lo : UInt64
  /-- `v16` bits [127:64] (word 33). -/
  v16Hi : UInt64
  /-- `v17` bits [63:0] (word 34). -/
  v17Lo : UInt64
  /-- `v17` bits [127:64] (word 35). -/
  v17Hi : UInt64
  /-- `v18` bits [63:0] (word 36). -/
  v18Lo : UInt64
  /-- `v18` bits [127:64] (word 37). -/
  v18Hi : UInt64
  /-- `v19` bits [63:0] (word 38). -/
  v19Lo : UInt64
  /-- `v19` bits [127:64] (word 39). -/
  v19Hi : UInt64
  /-- `v20` bits [63:0] (word 40). -/
  v20Lo : UInt64
  /-- `v20` bits [127:64] (word 41). -/
  v20Hi : UInt64
  /-- `v21` bits [63:0] (word 42). -/
  v21Lo : UInt64
  /-- `v21` bits [127:64] (word 43). -/
  v21Hi : UInt64
  /-- `v22` bits [63:0] (word 44). -/
  v22Lo : UInt64
  /-- `v22` bits [127:64] (word 45). -/
  v22Hi : UInt64
  /-- `v23` bits [63:0] (word 46). -/
  v23Lo : UInt64
  /-- `v23` bits [127:64] (word 47). -/
  v23Hi : UInt64
  /-- `v24` bits [63:0] (word 48). -/
  v24Lo : UInt64
  /-- `v24` bits [127:64] (word 49). -/
  v24Hi : UInt64
  /-- `v25` bits [63:0] (word 50). -/
  v25Lo : UInt64
  /-- `v25` bits [127:64] (word 51). -/
  v25Hi : UInt64
  /-- `v26` bits [63:0] (word 52). -/
  v26Lo : UInt64
  /-- `v26` bits [127:64] (word 53). -/
  v26Hi : UInt64
  /-- `v27` bits [63:0] (word 54). -/
  v27Lo : UInt64
  /-- `v27` bits [127:64] (word 55). -/
  v27Hi : UInt64
  /-- `v28` bits [63:0] (word 56). -/
  v28Lo : UInt64
  /-- `v28` bits [127:64] (word 57). -/
  v28Hi : UInt64
  /-- `v29` bits [63:0] (word 58). -/
  v29Lo : UInt64
  /-- `v29` bits [127:64] (word 59). -/
  v29Hi : UInt64
  /-- `v30` bits [63:0] (word 60). -/
  v30Lo : UInt64
  /-- `v30` bits [127:64] (word 61). -/
  v30Hi : UInt64
  /-- `v31` bits [63:0] (word 62). -/
  v31Lo : UInt64
  /-- `v31` bits [127:64] (word 63). -/
  v31Hi : UInt64
  /-- `FPCR` (word 64). -/
  fpcr : UInt64
  /-- `FPSR` (word 65). -/
  fpsr : UInt64
  deriving Repr, DecidableEq

/-- **WS-BP BP7.9**: the words an `FpContext` occupies on the wire. -/
def fpContextWordCount : Nat := 66

namespace FpContext

/-- **WS-BP BP7.9**: word `i` of a context, in the wire layout — the 64 vector
doublewords, `FPCR`, `FPSR`, and `0` past them. -/
def word (c : FpContext) : Nat → UInt64
  | 0 => c.v0Lo
  | 1 => c.v0Hi
  | 2 => c.v1Lo
  | 3 => c.v1Hi
  | 4 => c.v2Lo
  | 5 => c.v2Hi
  | 6 => c.v3Lo
  | 7 => c.v3Hi
  | 8 => c.v4Lo
  | 9 => c.v4Hi
  | 10 => c.v5Lo
  | 11 => c.v5Hi
  | 12 => c.v6Lo
  | 13 => c.v6Hi
  | 14 => c.v7Lo
  | 15 => c.v7Hi
  | 16 => c.v8Lo
  | 17 => c.v8Hi
  | 18 => c.v9Lo
  | 19 => c.v9Hi
  | 20 => c.v10Lo
  | 21 => c.v10Hi
  | 22 => c.v11Lo
  | 23 => c.v11Hi
  | 24 => c.v12Lo
  | 25 => c.v12Hi
  | 26 => c.v13Lo
  | 27 => c.v13Hi
  | 28 => c.v14Lo
  | 29 => c.v14Hi
  | 30 => c.v15Lo
  | 31 => c.v15Hi
  | 32 => c.v16Lo
  | 33 => c.v16Hi
  | 34 => c.v17Lo
  | 35 => c.v17Hi
  | 36 => c.v18Lo
  | 37 => c.v18Hi
  | 38 => c.v19Lo
  | 39 => c.v19Hi
  | 40 => c.v20Lo
  | 41 => c.v20Hi
  | 42 => c.v21Lo
  | 43 => c.v21Hi
  | 44 => c.v22Lo
  | 45 => c.v22Hi
  | 46 => c.v23Lo
  | 47 => c.v23Hi
  | 48 => c.v24Lo
  | 49 => c.v24Hi
  | 50 => c.v25Lo
  | 51 => c.v25Hi
  | 52 => c.v26Lo
  | 53 => c.v26Hi
  | 54 => c.v27Lo
  | 55 => c.v27Hi
  | 56 => c.v28Lo
  | 57 => c.v28Hi
  | 58 => c.v29Lo
  | 59 => c.v29Hi
  | 60 => c.v30Lo
  | 61 => c.v30Hi
  | 62 => c.v31Lo
  | 63 => c.v31Hi
  | 64 => c.fpcr
  | 65 => c.fpsr
  | _ => 0

/-- **WS-BP BP7.9**: the context whose word `i` is `w i`.  Inlined, so a
caller's `w` is applied at each index directly rather than through a closure.

The Lean-side layout pin: the constructor is applied *positionally*, so field
`i` of the structure is `w i` by construction, and `word_ofWords` (which reads
each field by *name*) proves that declared position `i` is layout word `i`.  A
field reordered or inserted in `FpContext` without the same change here and in
`word` fails to elaborate. -/
@[inline] def ofWords (w : Nat → UInt64) : FpContext :=
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13, w 14, w 15, w 16, w 17, w 18, w 19, w 20, w 21, w 22, w 23, w 24, w 25, w 26, w 27, w 28, w 29, w 30, w 31, w 32, w 33, w 34, w 35, w 36, w 37, w 38, w 39, w 40, w 41, w 42, w 43, w 44, w 45, w 46, w 47, w 48, w 49, w 50, w 51, w 52, w 53, w 54, w 55, w 56, w 57, w 58, w 59, w 60, w 61, w 62, w 63, w 64, w 65⟩

/-- **Encoding a context's words and decoding them is the identity**, so the
save → wire → TCB and TCB → wire → load paths lose nothing. -/
@[simp] theorem ofWords_word (c : FpContext) : ofWords c.word = c := by
  cases c; rfl

/-- Two word functions that agree on the layout's words build the same context. -/
theorem ofWords_congr (w w' : Nat → UInt64)
    (h : ∀ i, i < fpContextWordCount → w i = w' i) : ofWords w = ofWords w' := by
  simp only [ofWords]
  congr 1 <;> exact h _ (by decide)

/-- **Decoding then encoding is the identity on the layout's words** — every
word below `fpContextWordCount` crosses the boundary unchanged. -/
@[simp] theorem word_ofWords (w : Nat → UInt64) :
    ∀ i, i < fpContextWordCount → (ofWords w).word i = w i
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | 20, _ => rfl
  | 21, _ => rfl
  | 22, _ => rfl
  | 23, _ => rfl
  | 24, _ => rfl
  | 25, _ => rfl
  | 26, _ => rfl
  | 27, _ => rfl
  | 28, _ => rfl
  | 29, _ => rfl
  | 30, _ => rfl
  | 31, _ => rfl
  | 32, _ => rfl
  | 33, _ => rfl
  | 34, _ => rfl
  | 35, _ => rfl
  | 36, _ => rfl
  | 37, _ => rfl
  | 38, _ => rfl
  | 39, _ => rfl
  | 40, _ => rfl
  | 41, _ => rfl
  | 42, _ => rfl
  | 43, _ => rfl
  | 44, _ => rfl
  | 45, _ => rfl
  | 46, _ => rfl
  | 47, _ => rfl
  | 48, _ => rfl
  | 49, _ => rfl
  | 50, _ => rfl
  | 51, _ => rfl
  | 52, _ => rfl
  | 53, _ => rfl
  | 54, _ => rfl
  | 55, _ => rfl
  | 56, _ => rfl
  | 57, _ => rfl
  | 58, _ => rfl
  | 59, _ => rfl
  | 60, _ => rfl
  | 61, _ => rfl
  | 62, _ => rfl
  | 63, _ => rfl
  | 64, _ => rfl
  | 65, _ => rfl
  | n + 66, h => absurd h (by unfold fpContextWordCount; omega)

/-- A word past the layout reads `0`. -/
theorem word_of_count_le (c : FpContext) (i : Nat) (h : fpContextWordCount ≤ i) :
    c.word i = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 66 := ⟨i - 66, by unfold fpContextWordCount at h; omega⟩
  rfl

end FpContext

/-- A fresh thread's FP/SIMD context: every word `0`. -/
instance : Inhabited FpContext where
  default := FpContext.ofWords fun _ => 0

/-- Every word of the default context is `0` — the context a fresh thread's
first FP/SIMD use loads names no value a previous occupant of the registers
left behind. -/
theorem FpContext.default_word (i : Nat) : (default : FpContext).word i = 0 := by
  by_cases h : i < fpContextWordCount
  · exact FpContext.word_ofWords _ i h
  · exact FpContext.word_of_count_le _ i (Nat.le_of_not_lt h)

/-- **The kernel heap's arena, in bytes**: the 64 MiB `.lean_heap` section the
HAL serves every Lean object from (`rust/sele4n-hal/link.ld`, `LEAN_HEAP_SIZE`).
The modelled free capacity starts here (`MachineState.kernelHeapFreeBytes`), so
a state no syscall entry has refreshed — every host test's — admits every
retype the rest of the carve admits. -/
def kernelHeapArenaBytes : Nat := 64 * 1024 * 1024

/-- Top-level abstract machine state manipulated by kernel transitions.
    AG3-B (P-04): All `MachineConfig` fields are now carried in machine state
    so that kernel transitions can reference platform parameters without
    requiring a separate config parameter. -/
structure MachineState where
  /-- WS-SM SM5.I (per-core register banks): one `RegisterFile` per core,
      indexed by `CoreId`.  Replaces the former single `regs : RegisterFile`.
      The boot core's bank (`coreRegs.get bootCoreId`) is the executing-core /
      single-core view exposed by the `MachineState.regs` accessor below, so all
      existing single-core code (FFI, boot, the trace harness, `setPC`, the
      scheduler's single-core context save/restore) is
      behaviourally unchanged; the per-core scheduler's context save/restore
      (SM5.B/SM5.D) writes the *operated* core's bank via `setRegsOnCore c`,
      which is what makes `contextMatchesCurrentOnCore` a genuine `∀ c`
      invariant under per-core dispatch (each core's bank matches its own
      current thread; a dispatch on core `c₀` touches only `c₀`'s bank). -/
  coreRegs : _root_.Vector RegisterFile numCores
  memory : Memory
  timer : Nat
  /-- X2-D: Physical address width carried in machine state so that kernel
      transitions can enforce platform-specific PA bounds without requiring
      a separate `MachineConfig` parameter.  Default 52 (ARM64 LPA maximum);
      real platforms override at boot (e.g., 44 for BCM2712). -/
  physicalAddressWidth : Nat := 52
  /-- AG3-B: Register width in bits (e.g., 64 for ARM64). -/
  registerWidth : Nat := 64
  /-- AG3-B: Virtual address width in bits (e.g., 48 for ARMv8). -/
  virtualAddressWidth : Nat := 48
  /-- AG3-B: Standard page size in bytes (e.g., 4096). -/
  pageSize : Nat := 4096
  /-- AG3-B: Maximum number of address-space identifiers (e.g., 65536). -/
  maxASID : Nat := 65536
  /-- AG3-B: Platform memory map: declared physical memory regions. -/
  memoryMap : List MemoryRegion := []
  /-- AG3-B: Number of general-purpose registers (ARM64: 32). -/
  registerCount : Nat := 32
  /-- **PR #889 review round 20**: how many PEs the platform actually has,
      carried in machine state so live transitions can enforce it without a
      `MachineConfig` parameter — the same reason `physicalAddressWidth` is
      here.  Set at boot by `applyMachineConfig` from
      `MachineConfig.declaredCoreCount`; defaults to the model width, so the
      affinity refusal that reads it is inert on a full-width machine. -/
  declaredCoreCount : Nat := SeLe4n.Kernel.Concurrency.numCores
  /-- **WS-ZA ZA6.32: the interrupt lines the board's distributor serves**,
      INTIDs `[0, interruptLineCount)` (seL4's `maxIRQ + 1`), carried in
      machine state so the interrupt entry and the handler's acknowledge
      refuse a line the board does not have before any write
      (`Architecture.deviceInterruptLine`, seL4's `Arch_checkIRQ`).  Set at
      boot by `applyMachineConfig` from `MachineConfig.interruptLineCount`,
      whose owner is the board's line count; defaults to the model's 320
      lines. -/
  interruptLineCount : Nat := 320
  /-- AG3-G: ARM64 system registers (exception, MMU configuration). -/
  systemRegisters : SystemRegisterFile := default
  /-- AG5-G/AJ3-E (L-04): Interrupt state — models PSTATE.I (IRQ mask bit).
      `true` = interrupts enabled (PSTATE.I = 0, IRQ unmasked).
      `false` = interrupts disabled (PSTATE.I = 1, IRQ masked).
      On ARM64, the CPU boots with PSTATE.I = 1 (interrupts disabled).
      Default is `false` to match hardware reset state. The boot sequence
      explicitly enables interrupts after GIC initialization.
      The kernel runs with interrupts disabled throughout; this field models
      the DAIF register state manipulated by `sele4n-hal/src/interrupts.rs`. -/
  interruptsEnabled : Bool := false
  /-- AK3-L (A-M10 / MEDIUM): Audit trail for pending EOI writes.
      Each entry is an INTID that has been acknowledged but for which
      `endOfInterrupt` has not yet been invoked. The proof-layer invariant
      `kernelExit_eoiPending_empty` asserts this set is empty at every
      kernel-exit point — detecting missing EOIs at the model layer before
      they cause GIC lockup on hardware.

      Modeled as a `List Nat` of raw INTID values (to accommodate both
      in-range and out-of-range INTIDs from AK3-C's `AckError.outOfRange`).
      An empty list is the initial and kernel-exit steady state. -/
  eoiPending : List Nat := []
  /-- AN9-B (DEF-A-M06 / DEF-AK3-I): Witness that a `dsb ish; isb`
      bracket was emitted after the most recent TLB invalidation.
      `true` at init (no TLB entries to invalidate yet); set `true` by
      every `adapterFlushTlb*Hw` operation (the hardware-backed flush
      routines whose Rust counterparts in `sele4n-hal/src/tlb.rs` emit
      DSB ISH + ISB after every `tlbi` per ARM ARM D8.11).

      Pre-AN9-B this was implicit (`tlbBarrierComplete = True`), giving
      a vacuous proof that barriers existed.  AN9-B makes it substantive:
      a future refactor that bypasses the HAL wrappers would set this
      `false` and break the substantive `tlbBarrierComplete` predicate.

      The richer `lastTlbBarrierKind` field below carries the precise
      barrier-leaf set emitted; the boolean is the coarse witness that
      most callers can discharge by `rfl`. -/
  tlbBarrierEmitted : Bool := true
  /-- AN9-B (DEF-A-M06): A 4-bit bitmask of barrier-leaves emitted by
      the most recent TLB-invalidating operation.
        bit 0 (`0x01`) — `dsb ish` was emitted
        bit 1 (`0x02`) — `dsb ishst` was emitted
        bit 2 (`0x04`) — `isb` was emitted
        bit 3 (`0x08`) — `dsb osh` was emitted (cross-cluster, AN9-I)
      The post-tlbi bracket required by ARM ARM D8.11 corresponds to
      bits 0+2 (`0x05`).  `lastTlbBarrierKind ≥ 0x05` is the substantive
      witness that the bracket was emitted; the
      `BarrierKind.subsumes`-formulated theorem
      (`tlbBarrierComplete_subsumes_bridge` in `TlbModel.lean`) proves
      this is equivalent to the algebraic subsumption check.

      Stored as a `Nat` rather than a `BarrierKind` reference to avoid
      a circular import between `Machine.lean` and
      `Architecture/BarrierComposition.lean`. -/
  lastTlbBarrierKind : Nat := 0x05
  /-- **WS-BP BP7.9: whose FP/SIMD state each core's registers hold.**
      `some t` on core `c` means `c`'s `v0`–`v31`, `FPCR` and `FPSR` are
      thread `t`'s *live* values and `t`'s `TCB.fpContext` may be stale;
      `none` means the registers belong to nobody the model tracks, and a
      thread's context lives only in its TCB.  The lazy switch sets it when a
      thread first uses FP/SIMD on the core (`Architecture.fpAccessOnCore`) and
      clears it, saving the live values into the owner's TCB, at the first
      entry whose committed state no longer runs the owner there
      (`Architecture.fpReleaseOnCore`).  The trap is lifted exactly while the
      core resumes its owner (`RestoreTarget.user`'s `fpLive`).  WS-ZA
      ZA6.31: stored as codes (`ThreadId.optCode`), as `residentCode` is, so
      the switch records an owner as a scalar and builds no `some` cell;
      `MachineState.fpOwner` is the decoded view. -/
  fpOwnerCode : _root_.Vector Nat numCores :=
    _root_.Vector.replicate numCores 0
  /-- **PR #904 review (`v0.36.41`): the thread whose EL0 context each core's
      registers hold** — the thread the core's last context restore resumed, or
      `none` for a core resuming its idle loop or nothing.  Written by
      `Concurrency.settleResidencyOnCore` at the end of every state-committing
      entry, and read by the trap-frame save.

      It is **not** the scheduler's `current` slot, and the difference is the
      point.  A remote deschedule clears core `c`'s `current` slot while `c`'s
      hardware still runs the thread at EL0; until `c` takes an exception, the
      thread's live registers are on `c` and nowhere in the model.  So the save
      reads this record where the slot is empty (the frame belongs to the
      resident thread, not to nobody), and a thread resident on one core is not
      resumed on another until the first has saved it
      (`Architecture.residentElsewhere`). -/
  residentCode : _root_.Vector Nat numCores :=
    _root_.Vector.replicate numCores 0
  /-- **WS-ZA ZA5.2: the IPC-buffer words this entry read from RAM**, as
      `entryWordCount` sixteen-byte pairs — each a physical address then the
      word there, little-endian (`IpcBufferRead.pairAddr`, `pairWord`) — which
      the syscall decode reads for an overflow message register ahead of
      `memory` (`IpcBufferRead.userWordAt`).  The entry hands the step its
      core's buffer (`IpcBufferRead.syncUserWords`) and the committed state
      drops it (`IpcBufferRead.clearUserWords`), so no state outlives its
      entry holding words and nothing accumulates.  Writing the words into
      `memory` instead, as the entry did until this field, wrapped the memory
      function in one closure per word on every syscall that carried overflow
      registers: kernel heap growth without bound, reachable by any thread
      with a mapped IPC buffer. -/
  entryWordBytes : ByteArray := ByteArray.empty
  /-- **WS-ZA ZA5.2**: how many pairs of `entryWordBytes` this entry read. -/
  entryWordCount : Nat := 0
  /-- **The routed syscall entry's report word**: how an out-of-line syscall
      arm hands its caller what the arm decided, beside the state it returns.
      Each arm of the routed entry is its own function, called with machine
      words and the state passed owned, and returns the state alone, so it
      pushes its result's code onto this word
      (`SystemState.pushEntryReport`) and the entry pops it
      (`SystemState.popEntryReport`).  A push followed by its pop is the
      identity on every state (`SystemState.popEntryReport_pushEntryReport`),
      whatever the word held, so the state the entry continues with is the
      arm's own and no specification reads the word.  Every committed state
      holds what the entry was handed: `0` from boot. -/
  entryReport : Nat := 0
  /-- **The report's payload words**, beside the report word: a refusal's
      five payload words (`KernelError.payloadWord`, seL4's message-register
      order), so that a refusal carrying data hands it on as scalars rather
      than as a built error (D2b).  Each is the top of a stack pushed and
      popped with the report word (`SystemState.pushEntryReport`): the top
      word itself, unboxed, and the words beneath it in `entryReportBelow0`
      (radix `2^64`), so a push followed by its pop is the identity on these
      too.  The top is a `UInt64`, never a `Nat`: a `Nat` at or above `2^63`
      is a heap cell, and a payload word is a full machine word (a
      `rangeError`'s maximum `0xFFFF_FFFF_FFFF_FFFF`).  A committed result
      pushes `0`s.  `0` from boot. -/
  entryReportWord0 : UInt64 := 0
  /-- The report's payload word 1's top (see `entryReportWord0`). -/
  entryReportWord1 : UInt64 := 0
  /-- The report's payload word 2's top (see `entryReportWord0`). -/
  entryReportWord2 : UInt64 := 0
  /-- The report's payload word 3's top (see `entryReportWord0`). -/
  entryReportWord3 : UInt64 := 0
  /-- The report's payload word 4's top (see `entryReportWord0`). -/
  entryReportWord4 : UInt64 := 0
  /-- **The words beneath `entryReportWord0`'s top**, radix `2^64`: `0` while
      at most one report is pushed, which is every state the entry holds (an
      arm pushes one report and the entry pops it), so the push and the pop
      leave it `0` without a conversion (`reportBelowPush_eq_fast`). -/
  entryReportBelow0 : Nat := 0
  /-- The words beneath `entryReportWord1` (see `entryReportBelow0`). -/
  entryReportBelow1 : Nat := 0
  /-- The words beneath `entryReportWord2` (see `entryReportBelow0`). -/
  entryReportBelow2 : Nat := 0
  /-- The words beneath `entryReportWord3` (see `entryReportBelow0`). -/
  entryReportBelow3 : Nat := 0
  /-- The words beneath `entryReportWord4` (see `entryReportBelow0`). -/
  entryReportBelow4 : Nat := 0
  /-- **The kernel heap's free bytes**, as the HAL last reported them: its free
      pages times the page size (`lean_heap::kernel_heap_free_bytes`, read
      through `Platform.FFI.ffiKernelHeapFreeBytes`).  The syscall entry
      refreshes it before its step (`Architecture.withKernelHeapFreeBytes`),
      so a retype reads the capacity the heap has when the syscall runs and
      refuses, before any write, a carve whose objects the heap could not
      hold (`CarveRequest.heapAdmitted`, seL4's `seL4_NotEnoughMemory`).  It
      starts at the whole arena (`kernelHeapArenaBytes`), which is what a
      state the entry never refreshed reads. -/
  kernelHeapFreeBytes : Nat := kernelHeapArenaBytes
  /-- **WS-ZA ZA6.32: the interrupt lines masked at the interrupt
      controller**, seL4's `irq_masks`: bit `n % 64` of word `n / 64` is set
      while line `n` is disabled at the distributor (`irqLineMasked`).  The
      interrupt entry masks a line it delivers (seL4's `handleInterrupt`, which
      masks an `IRQSignal` line until the handler acknowledges it) and a line
      no handler is bound to (seL4's `IRQInactive` arm); the acknowledge
      (`seL4_IRQHandler_Ack`) clears it.  Five words, as scalars in the state
      itself, cover the model's 320 lines (`Architecture.InterruptId`), so a
      mask is written in place and boxes nothing.  Every change is mirrored at
      the controller by the physical write the step records
      (`Architecture.PhysicalWrite.setInterruptMask`).  The boot masks nothing:
      the HAL enables every line at initialisation. -/
  irqMaskWord0 : UInt64 := 0
  irqMaskWord1 : UInt64 := 0
  irqMaskWord2 : UInt64 := 0
  irqMaskWord3 : UInt64 := 0
  irqMaskWord4 : UInt64 := 0

instance : Inhabited MachineState where
  default := { coreRegs := _root_.Vector.replicate numCores default, memory := (fun _ => 0), timer := 0 }

-- ============================================================================
-- WS-ZA ZA6.32 — the interrupt-line masks
-- ============================================================================

/-- The bit of line `n` within its mask word. -/
@[inline] def irqMaskBit (n : Nat) : UInt64 := (1 : UInt64) <<< (n % 64).toUInt64

/-- The mask word holding line `n`'s bit (`n / 64`; lines past the fifth word
read the fifth, which no line the model names reaches). -/
@[inline] def MachineState.irqMaskWord (ms : MachineState) (n : Nat) : UInt64 :=
  match n / 64 with
  | 0 => ms.irqMaskWord0
  | 1 => ms.irqMaskWord1
  | 2 => ms.irqMaskWord2
  | 3 => ms.irqMaskWord3
  | _ => ms.irqMaskWord4

/-- **Whether line `n` is masked at the interrupt controller.** -/
@[inline] def MachineState.irqLineMasked (ms : MachineState) (n : Nat) : Bool :=
  ms.irqMaskWord n &&& irqMaskBit n != 0

/-- A mask word with line `n`'s bit set (`masked`) or cleared. -/
@[inline] def irqMaskWordWith (w : UInt64) (n : Nat) (masked : Bool) : UInt64 :=
  if masked then w ||| irqMaskBit n else w &&& ~~~(irqMaskBit n)

/-- Mask word `i`, given line `n` of word `k`: the line's bit written when
`k = i`, the word as it was otherwise.  Out of line and scalar in and out, so
the record update that calls it once per word has no branch of its own: with
the choice inside the update, the compiler split the update per word and the
split for the fifth word rebuilt the record rather than reusing it (one cell
per mask write on a line of 256 or more). -/
@[noinline] def irqMaskWordAt (w : UInt64) (i k n : Nat) (masked : Bool) : UInt64 :=
  if k = i then irqMaskWordWith w n masked else w

/-- The fifth mask word, given line `n` of word `k`: the word every line past
the fourth word writes (`irqMaskWordAt`'s counterpart for the last word). -/
@[noinline] def irqMaskWordPast (w : UInt64) (k n : Nat) (masked : Bool) : UInt64 :=
  if k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 then w else irqMaskWordWith w n masked

/-- **Line `n` masked (`masked = true`) or unmasked at the interrupt
controller**: its word rewritten, every other word and every other field kept
(each by `rfl`).  Written as one update of all five words, so the state is
rewritten in place and no field but the masks is touched. -/
@[inline] def MachineState.setIrqLineMask (ms : MachineState) (n : Nat) (masked : Bool) :
    MachineState :=
  let k := n / 64
  { ms with
    irqMaskWord0 := irqMaskWordAt ms.irqMaskWord0 0 k n masked
    irqMaskWord1 := irqMaskWordAt ms.irqMaskWord1 1 k n masked
    irqMaskWord2 := irqMaskWordAt ms.irqMaskWord2 2 k n masked
    irqMaskWord3 := irqMaskWordAt ms.irqMaskWord3 3 k n masked
    irqMaskWord4 := irqMaskWordPast ms.irqMaskWord4 k n masked }

/-- Every line's bit is a set bit. -/
theorem irqMaskBit_ne_zero_fin : ∀ k : Fin 64, (1 : UInt64) <<< k.val.toUInt64 ≠ 0 := by decide

theorem irqMaskBit_ne_zero (n : Nat) : irqMaskBit n ≠ 0 :=
  irqMaskBit_ne_zero_fin ⟨n % 64, Nat.mod_lt _ (by decide)⟩

/-- A word with line `n`'s bit set reads that bit as set, and cleared as clear. -/
theorem irqMaskWordWith_bit (w : UInt64) (n : Nat) (masked : Bool) :
    (irqMaskWordWith w n masked &&& irqMaskBit n != 0) = masked := by
  have hb := irqMaskBit_ne_zero n
  unfold irqMaskWordWith
  generalize irqMaskBit n = b at hb
  cases masked
  · have : w &&& ~~~b &&& b = 0 := by
      apply UInt64.toBitVec_inj.mp
      simp [BitVec.and_assoc]
    simp [this]
  · have : (w ||| b) &&& b = b := by
      apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
      cases b.toBitVec.getLsbD i <;> simp
    simp [this, hb]

/-- **The mask reads back what was written**: after `setIrqLineMask n masked`,
line `n` reads `masked`. -/
@[simp] theorem MachineState.irqLineMasked_setIrqLineMask_self (ms : MachineState) (n : Nat)
    (masked : Bool) : (ms.setIrqLineMask n masked).irqLineMasked n = masked := by
  have : n / 64 = 0 ∨ n / 64 = 1 ∨ n / 64 = 2 ∨ n / 64 = 3 ∨ ∃ k, n / 64 = k + 4 := by
    rcases Nat.lt_or_ge (n / 64) 4 with h | h
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n / 64 - 4, by omega⟩)))
  rcases this with h | h | h | h | ⟨k, h⟩ <;>
    simp only [MachineState.setIrqLineMask, MachineState.irqLineMasked, MachineState.irqMaskWord,
      irqMaskWordAt, irqMaskWordPast, h] <;> simp [irqMaskWordWith_bit]

/-- **A set of interrupt lines**, one bit per line in five words (the 320
lines the model names), so a line is added or removed in place. -/
structure InterruptLineSet where
  w0 : UInt64 := 0
  w1 : UInt64 := 0
  w2 : UInt64 := 0
  w3 : UInt64 := 0
  w4 : UInt64 := 0
  deriving Repr, DecidableEq, Inhabited

namespace InterruptLineSet

/-- The word holding line `n`'s bit (lines past the fifth word read the fifth). -/
@[inline] def word (s : InterruptLineSet) (n : Nat) : UInt64 :=
  match n / 64 with
  | 0 => s.w0
  | 1 => s.w1
  | 2 => s.w2
  | 3 => s.w3
  | _ => s.w4

/-- The lines the set can hold: the 320 the model names. -/
def capacity : Nat := 320

/-- **Whether line `n` is in the set** (a line past `capacity` never is). -/
@[inline] def mem (s : InterruptLineSet) (n : Nat) : Bool :=
  decide (n < capacity) && (s.word n &&& irqMaskBit n != 0)

/-- Line `n`'s word rewritten, every other word kept. -/
@[inline] def setWord (s : InterruptLineSet) (n : Nat) (b : Bool) : InterruptLineSet :=
  let k := n / 64
  { w0 := irqMaskWordAt s.w0 0 k n b
    w1 := irqMaskWordAt s.w1 1 k n b
    w2 := irqMaskWordAt s.w2 2 k n b
    w3 := irqMaskWordAt s.w3 3 k n b
    w4 := irqMaskWordPast s.w4 k n b }

/-- **Line `n` added (`b = true`) or removed**, in place; a line past
`capacity` leaves the set as it is. -/
@[inline] def set (s : InterruptLineSet) (n : Nat) (b : Bool) : InterruptLineSet :=
  if n < capacity then s.setWord n b else s

/-- The empty set holds no line. -/
@[simp] theorem mem_default (n : Nat) : (default : InterruptLineSet).mem n = false := by
  have h0 : ∀ x : UInt64, (0 : UInt64) &&& x = 0 := fun x => by
    apply UInt64.toBitVec_inj.mp; simp
  unfold mem word
  split <;> simp [h0, show (default : InterruptLineSet).w0 = 0 from rfl,
    show (default : InterruptLineSet).w1 = 0 from rfl,
    show (default : InterruptLineSet).w2 = 0 from rfl,
    show (default : InterruptLineSet).w3 = 0 from rfl,
    show (default : InterruptLineSet).w4 = 0 from rfl]

/-- A word with line `m`'s bit rewritten keeps line `n`'s bit when the two bits
differ (`n % 64 ≠ m % 64`). -/
theorem irqMaskWordWith_bit_ne (w : UInt64) (n m : Nat) (b : Bool) (h : n % 64 ≠ m % 64) :
    (irqMaskWordWith w m b &&& irqMaskBit n != 0) = (w &&& irqMaskBit n != 0) := by
  have hb : ∀ k : Nat, irqMaskBit k = (1 : UInt64) <<< (k % 64).toUInt64 := fun _ => rfl
  have key : ∀ (i j : Fin 64), i ≠ j →
      ((1 : UInt64) <<< i.val.toUInt64) &&& ((1 : UInt64) <<< j.val.toUInt64) = 0 := by decide
  have hn := Nat.mod_lt n (show 64 > 0 by decide)
  have hm := Nat.mod_lt m (show 64 > 0 by decide)
  have hK := key ⟨n % 64, hn⟩ ⟨m % 64, hm⟩ (fun e => h (congrArg Fin.val e))
  simp only at hK
  unfold irqMaskWordWith
  rw [hb n, hb m]
  generalize (1 : UInt64) <<< (n % 64).toUInt64 = bn at hK ⊢
  generalize (1 : UInt64) <<< (m % 64).toUInt64 = bm at hK ⊢
  cases b
  · have : w &&& ~~~bm &&& bn = w &&& bn := by
      have hK' : bm &&& bn = 0 := by
        rw [show bm &&& bn = bn &&& bm from UInt64.and_comm _ _]; exact hK
      apply UInt64.toBitVec_inj.mp
      have := congrArg UInt64.toBitVec hK'
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hi' := congrArg (fun v => BitVec.getLsbD v i) this
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_zero,
        BitVec.getLsbD_zero] at hi'
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getLsbD_and,
        BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      cases hw : w.toBitVec.getLsbD i <;> cases hbm : bm.toBitVec.getLsbD i <;>
        cases hbn : bn.toBitVec.getLsbD i <;> simp_all
    simp [this]
  · have : (w ||| bm) &&& bn = w &&& bn := by
      apply UInt64.toBitVec_inj.mp
      have := congrArg UInt64.toBitVec hK
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi' := congrArg (fun v => BitVec.getLsbD v i) this
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_zero,
        BitVec.getLsbD_zero] at hi'
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
      cases hw : w.toBitVec.getLsbD i <;> cases hbm : bm.toBitVec.getLsbD i <;>
        cases hbn : bn.toBitVec.getLsbD i <;> simp_all
    simp [this]

/-- **The set reads back what was written** at the line written. -/
@[simp] theorem mem_set_self (s : InterruptLineSet) {n : Nat} (b : Bool) (hn : n < capacity) :
    (s.set n b).mem n = b := by
  simp only [set, hn, if_true, mem, decide_true, Bool.true_and]
  have : n / 64 = 0 ∨ n / 64 = 1 ∨ n / 64 = 2 ∨ n / 64 = 3 ∨ ∃ k, n / 64 = k + 4 := by
    rcases Nat.lt_or_ge (n / 64) 4 with h | h
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n / 64 - 4, by omega⟩)))
  rcases this with h | h | h | h | ⟨k, h⟩ <;>
    simp only [setWord, word, irqMaskWordAt, irqMaskWordPast, h] <;> simp [irqMaskWordWith_bit]

/-- **…and every other line as it was.** -/
theorem mem_set_ne (s : InterruptLineSet) {n m : Nat} (b : Bool) (h : n ≠ m) :
    (s.set m b).mem n = s.mem n := by
  unfold set
  split
  case isFalse => rfl
  rename_i hmC
  unfold mem
  by_cases hnC : n < capacity
  case neg => simp [hnC]
  simp only [hnC, decide_true, Bool.true_and]
  unfold capacity at hmC hnC
  by_cases hw : n / 64 = m / 64
  · have hb : n % 64 ≠ m % 64 := fun e => h (by omega)
    have : m / 64 = 0 ∨ m / 64 = 1 ∨ m / 64 = 2 ∨ m / 64 = 3 ∨ ∃ k, m / 64 = k + 4 := by
      rcases Nat.lt_or_ge (m / 64) 4 with h | h
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m / 64 - 4, by omega⟩)))
    rcases this with h' | h' | h' | h' | ⟨k, h'⟩ <;>
      simp only [setWord, word, irqMaskWordAt, irqMaskWordPast, hw, h'] <;>
        simp [irqMaskWordWith_bit_ne _ _ _ _ hb]
  · have hn' : n / 64 = 0 ∨ n / 64 = 1 ∨ n / 64 = 2 ∨ n / 64 = 3 ∨ n / 64 = 4 := by omega
    have hm' : m / 64 = 0 ∨ m / 64 = 1 ∨ m / 64 = 2 ∨ m / 64 = 3 ∨ m / 64 = 4 := by omega
    rcases hn' with e | e | e | e | e <;> rcases hm' with f | f | f | f | f <;>
      first
      | omega
      | simp [setWord, word, irqMaskWordAt, irqMaskWordPast, e, f]

/-- WS-ZA ZA6.32: the set rebuilt in a cell of its own.  The boot's sets are the
shared initial constant, so the first line a `seL4_IRQControl_Get` issued after
boot copied the set (one cell); `w0 ||| 0`, which the compiled kernel computes,
makes the record built here the state's own (`fresh_eq`). -/
@[noinline] def fresh (s : InterruptLineSet) : InterruptLineSet := { s with w0 := s.w0 ||| 0 }

theorem fresh_eq (s : InterruptLineSet) : s.fresh = s := by
  cases s; simp [fresh]

end InterruptLineSet

-- ============================================================================
-- WS-SM SM5.I — per-core register-bank accessors + store/load algebra
-- ============================================================================

/-- WS-SM SM5.I: core `c`'s register file. -/
@[inline] def MachineState.regsOnCore (ms : MachineState) (c : CoreId) : RegisterFile :=
  ms.coreRegs.get c

/-- WS-SM SM5.I: write core `c`'s register file. -/
@[inline] def MachineState.setRegsOnCore (ms : MachineState) (c : CoreId)
    (v : RegisterFile) : MachineState :=
  { ms with coreRegs := ms.coreRegs.set c.val v c.isLt }

/-- WS-CV CV3.1: core `c`'s register file rewritten by `f` in its slot.  The
bank's array takes the file out of the slot before `f` runs (`Array.modify`),
so on an exclusively owned machine `f` receives the file's only reference and
an `f` that rebuilds its argument writes it in place. -/
@[inline] def MachineState.modifyRegsOnCore (ms : MachineState) (c : CoreId)
    (f : RegisterFile → RegisterFile) : MachineState :=
  { ms with coreRegs := ⟨ms.coreRegs.toArray.modify c.val f, by simp⟩ }

/-- `b`, read as `a` when the two agree.  `RegisterFile.overwriteWith` builds
every field through it so that no field of the result is a bare field of `src`
(see there). -/
@[inline] def RegisterFile.pickWord (a b : UInt64) : UInt64 := if a = b then a else b

theorem RegisterFile.pickWord_eq (a b : UInt64) : RegisterFile.pickWord a b = b := by
  unfold RegisterFile.pickWord; split <;> simp_all

/-- WS-ZA ZA4: **`src`'s words written into `rf`** — `src` itself
(`RegisterFile.overwriteWith_eq`), built in `rf`'s object when `rf` is the only
reference to it, so a holder that owns its file takes another file's words
without sharing it.  Every field is read through `pickWord` rather than as a
bare field of `src`: the compiler builds an update whose fields are bare fields
of `src` as an update of `src` itself, which returned `src` shared (or wrote
into it) and left the next write into either holder to copy it, and every
word of `src` is read before `rf` is touched, which is what has the compiler
build the result in `rf`'s object rather than in `src`'s (WS-ZA ZA4.5). -/
def RegisterFile.overwriteWith (src : @& RegisterFile) (rf : RegisterFile) : RegisterFile :=
  let s_x0 := src.x0
  let s_x1 := src.x1
  let s_x2 := src.x2
  let s_x3 := src.x3
  let s_x4 := src.x4
  let s_x5 := src.x5
  let s_x6 := src.x6
  let s_x7 := src.x7
  let s_x8 := src.x8
  let s_x9 := src.x9
  let s_x10 := src.x10
  let s_x11 := src.x11
  let s_x12 := src.x12
  let s_x13 := src.x13
  let s_x14 := src.x14
  let s_x15 := src.x15
  let s_x16 := src.x16
  let s_x17 := src.x17
  let s_x18 := src.x18
  let s_x19 := src.x19
  let s_x20 := src.x20
  let s_x21 := src.x21
  let s_x22 := src.x22
  let s_x23 := src.x23
  let s_x24 := src.x24
  let s_x25 := src.x25
  let s_x26 := src.x26
  let s_x27 := src.x27
  let s_x28 := src.x28
  let s_x29 := src.x29
  let s_x30 := src.x30
  let s_sp := src.sp
  let s_pc := src.pc
  let s_pstate := src.pstate
  let s_tpidr := src.tpidr
  { rf with x0 := pickWord rf.x0 s_x0, x1 := pickWord rf.x1 s_x1, x2 := pickWord rf.x2 s_x2, x3 := pickWord rf.x3 s_x3, x4 := pickWord rf.x4 s_x4, x5 := pickWord rf.x5 s_x5, x6 := pickWord rf.x6 s_x6, x7 := pickWord rf.x7 s_x7, x8 := pickWord rf.x8 s_x8, x9 := pickWord rf.x9 s_x9, x10 := pickWord rf.x10 s_x10, x11 := pickWord rf.x11 s_x11, x12 := pickWord rf.x12 s_x12, x13 := pickWord rf.x13 s_x13, x14 := pickWord rf.x14 s_x14, x15 := pickWord rf.x15 s_x15, x16 := pickWord rf.x16 s_x16, x17 := pickWord rf.x17 s_x17, x18 := pickWord rf.x18 s_x18, x19 := pickWord rf.x19 s_x19, x20 := pickWord rf.x20 s_x20, x21 := pickWord rf.x21 s_x21, x22 := pickWord rf.x22 s_x22, x23 := pickWord rf.x23 s_x23, x24 := pickWord rf.x24 s_x24, x25 := pickWord rf.x25 s_x25, x26 := pickWord rf.x26 s_x26, x27 := pickWord rf.x27 s_x27, x28 := pickWord rf.x28 s_x28, x29 := pickWord rf.x29 s_x29, x30 := pickWord rf.x30 s_x30, sp := pickWord rf.sp s_sp, pc := pickWord rf.pc s_pc, pstate := pickWord rf.pstate s_pstate, tpidr := pickWord rf.tpidr s_tpidr }

theorem RegisterFile.overwriteWith_eq (src rf : RegisterFile) :
    RegisterFile.overwriteWith src rf = src := by
  unfold RegisterFile.overwriteWith
  cases rf; cases src
  simp only [RegisterFile.pickWord_eq]

/-- The rewrite is the write of `f` applied to the file the core holds. -/
theorem MachineState.modifyRegsOnCore_eq (ms : MachineState) (c : CoreId)
    (f : RegisterFile → RegisterFile) :
    ms.modifyRegsOnCore c f = ms.setRegsOnCore c (f (ms.regsOnCore c)) := by
  simp only [MachineState.modifyRegsOnCore, MachineState.setRegsOnCore,
    MachineState.regsOnCore]
  congr 1
  apply Vector.ext
  intro j hj
  simp [Array.getElem_modify, Vector.getElem_set, Vector.get]
  split <;> simp_all

/-- **WS-BP BP7.9**: the thread whose FP/SIMD state core `c`'s registers hold. -/
@[inline] def MachineState.fpOwnerOnCore (ms : MachineState) (c : CoreId) : Option ThreadId :=
  ThreadId.ofOptCode (ms.fpOwnerCode.get c)

/-- Every core's FP/SIMD owner, decoded: the view the proofs read whole; the
kernel reads one core's slot (`fpOwnerOnCore`). -/
def MachineState.fpOwner (ms : MachineState) : _root_.Vector (Option ThreadId) numCores :=
  ms.fpOwnerCode.map ThreadId.ofOptCode

/-- **WS-BP BP7.9**: record `t?` as the owner of core `c`'s FP/SIMD registers. -/
@[inline] def MachineState.setFpOwnerOnCore (ms : MachineState) (c : CoreId)
    (t? : Option ThreadId) : MachineState :=
  { ms with fpOwnerCode := ms.fpOwnerCode.set c.val (ThreadId.optCode t?) c.isLt }

@[simp] theorem MachineState.fpOwnerOnCore_setFpOwnerOnCore_self (ms : MachineState)
    (c : CoreId) (t? : Option ThreadId) : (ms.setFpOwnerOnCore c t?).fpOwnerOnCore c = t? := by
  simp only [MachineState.fpOwnerOnCore, MachineState.setFpOwnerOnCore]
  rw [SeLe4n.PerCoreVector.get_set_eq ms.fpOwnerCode c _, ThreadId.ofOptCode_optCode]

@[simp] theorem MachineState.fpOwnerOnCore_setFpOwnerOnCore_ne (ms : MachineState)
    (c c' : CoreId) (t? : Option ThreadId) (h : c ≠ c') :
    (ms.setFpOwnerOnCore c t?).fpOwnerOnCore c' = ms.fpOwnerOnCore c' := by
  simp only [MachineState.fpOwnerOnCore, MachineState.setFpOwnerOnCore]
  rw [SeLe4n.PerCoreVector.get_set_ne ms.fpOwnerCode c c' _ h]

/-- **PR #904 review (`v0.36.41`)**: the thread whose EL0 context core `c`'s
registers hold. -/
@[inline] def MachineState.residentOnCore (ms : MachineState) (c : CoreId) : Option ThreadId :=
  ThreadId.ofOptCode (ms.residentCode.get c)

/-- **PR #904 review (`v0.36.41`)**: record `t?` as core `c`'s resident thread. -/
@[inline] def MachineState.setResidentOnCore (ms : MachineState) (c : CoreId)
    (t? : Option ThreadId) : MachineState :=
  { ms with residentCode := ms.residentCode.set c.val (ThreadId.optCode t?) c.isLt }

@[simp] theorem MachineState.residentOnCore_setResidentOnCore_self (ms : MachineState)
    (c : CoreId) (t? : Option ThreadId) :
    (ms.setResidentOnCore c t?).residentOnCore c = t? := by
  simp only [MachineState.residentOnCore, MachineState.setResidentOnCore]
  rw [SeLe4n.PerCoreVector.get_set_eq ms.residentCode c _, ThreadId.ofOptCode_optCode]

@[simp] theorem MachineState.residentOnCore_setResidentOnCore_ne (ms : MachineState)
    (c c' : CoreId) (t? : Option ThreadId) (h : c ≠ c') :
    (ms.setResidentOnCore c t?).residentOnCore c' = ms.residentOnCore c' := by
  simp only [MachineState.residentOnCore, MachineState.setResidentOnCore]
  rw [SeLe4n.PerCoreVector.get_set_ne ms.residentCode c c' _ h]

/-- A residency write touches nothing but the residency table. -/
@[simp] theorem MachineState.setResidentOnCore_coreRegs (ms : MachineState) (c : CoreId)
    (t? : Option ThreadId) : (ms.setResidentOnCore c t?).coreRegs = ms.coreRegs := rfl

@[simp] theorem MachineState.setResidentOnCore_memory (ms : MachineState) (c : CoreId)
    (t? : Option ThreadId) : (ms.setResidentOnCore c t?).memory = ms.memory := rfl

@[simp] theorem MachineState.setResidentOnCore_fpOwner (ms : MachineState) (c : CoreId)
    (t? : Option ThreadId) : (ms.setResidentOnCore c t?).fpOwner = ms.fpOwner := rfl

/-- **WS-BP BP7.9**: some core's registers hold `tid`'s live FP/SIMD values. -/
noncomputable def MachineState.fpOwnedOnSomeCore (ms : MachineState) (tid : ThreadId) : Bool :=
  SeLe4n.Kernel.Concurrency.allCores.any fun c => ms.fpOwnerOnCore c == some tid

/-- **WS-BP BP7.9**: the owner test is exactly "some core records `tid`". -/
theorem MachineState.fpOwnedOnSomeCore_eq_false_iff (ms : MachineState) (tid : ThreadId) :
    ms.fpOwnedOnSomeCore tid = false ↔ ∀ c, ms.fpOwnerOnCore c ≠ some tid := by
  unfold MachineState.fpOwnedOnSomeCore
  constructor
  · intro h c hc
    have := List.any_eq_false.mp h c (SeLe4n.Kernel.Concurrency.mem_allCores c)
    simp [hc] at this
  · intro h
    exact List.any_eq_false.mpr fun c _ => by simp [h c]

/-- Whether one of the cores `cs` owns `tid`'s FP/SIMD state, by structural
recursion: the compiled owner test, which builds no closure over `ms` and no
`some tid` to compare against. -/
def MachineState.fpOwnedOnCores (ms : MachineState) (tid : ThreadId) : List CoreId → Bool
  | [] => false
  | c :: cs =>
    (match ms.fpOwnerOnCore c with
     | some t => t.val == tid.val
     | none => false) || ms.fpOwnedOnCores tid cs

theorem MachineState.fpOwnedOnCores_eq_any (ms : MachineState) (tid : ThreadId)
    (cs : List CoreId) : ms.fpOwnedOnCores tid cs = cs.any fun c => ms.fpOwnerOnCore c == some tid := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [MachineState.fpOwnedOnCores, List.any_cons, ih]
    congr 1
    cases ms.fpOwnerOnCore c with
    | none => rfl
    | some t =>
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Option.some.injEq]
      exact ⟨fun h => by cases t; cases tid; simp_all, fun h => h ▸ rfl⟩

/-- The compiled owner test (`fpOwnedOnCores`). -/
@[inline] def MachineState.fpOwnedOnSomeCoreImpl (ms : MachineState) (tid : ThreadId) : Bool :=
  ms.fpOwnedOnCores tid SeLe4n.Kernel.Concurrency.allCores

@[csimp] theorem MachineState.fpOwnedOnSomeCore_eq_impl :
    @MachineState.fpOwnedOnSomeCore = @MachineState.fpOwnedOnSomeCoreImpl := by
  funext ms tid
  exact (MachineState.fpOwnedOnCores_eq_any ms tid _).symm

/-- **PR #904 review (`v0.36.41`)**: some core's registers still hold `tid`'s EL0
context — the core resumed it and has not yet saved it back.  The residency
sibling of `fpOwnedOnSomeCore`, released by a final delete's finalisation
(`releaseThread`) and refused by the retire after it for the same reason: that
core's next entry saves those registers into the TCB stored under `tid`, so a
thread retyped under the id would receive them. -/
noncomputable def MachineState.residentOnSomeCore (ms : MachineState) (tid : ThreadId) : Bool :=
  SeLe4n.Kernel.Concurrency.allCores.any fun c => ms.residentOnCore c == some tid

/-- **PR #904 review (`v0.36.41`)**: the residency test is exactly "some core
records `tid` as resident". -/
theorem MachineState.residentOnSomeCore_eq_false_iff (ms : MachineState) (tid : ThreadId) :
    ms.residentOnSomeCore tid = false ↔ ∀ c, ms.residentOnCore c ≠ some tid := by
  unfold MachineState.residentOnSomeCore
  constructor
  · intro h c hc
    have := List.any_eq_false.mp h c (SeLe4n.Kernel.Concurrency.mem_allCores c)
    simp [hc] at this
  · intro h
    exact List.any_eq_false.mpr fun c _ => by simp [h c]

/-- Whether one of the cores `cs` holds `tid` as its resident, by structural
recursion over the residency codes: the compiled residency test, which builds no
closure and no `some tid`. -/
def MachineState.residentOnCores (ms : MachineState) (tid : ThreadId) : List CoreId → Bool
  | [] => false
  | c :: cs => ms.residentCode.get c == tid.val + 1 || ms.residentOnCores tid cs

theorem MachineState.residentOnCores_eq_any (ms : MachineState) (tid : ThreadId)
    (cs : List CoreId) : ms.residentOnCores tid cs = cs.any fun c => ms.residentOnCore c == some tid := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [MachineState.residentOnCores, List.any_cons, ih, MachineState.residentOnCore]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ThreadId.ofOptCode_eq_some_iff]

/-- The compiled residency test (`residentOnCores`). -/
@[inline] def MachineState.residentOnSomeCoreImpl (ms : MachineState) (tid : ThreadId) : Bool :=
  ms.residentOnCores tid SeLe4n.Kernel.Concurrency.allCores

@[csimp] theorem MachineState.residentOnSomeCore_eq_impl :
    @MachineState.residentOnSomeCore = @MachineState.residentOnSomeCoreImpl := by
  funext ms tid
  exact (MachineState.residentOnCores_eq_any ms tid _).symm

/-- **A destroyed thread's hold on core `c`, released**: an FP/SIMD owner that
is `tid` becomes nobody (seL4's `fpuThreadDelete`, which
`Arch_prepareThreadDelete` runs on a thread's final delete), and a resident that
is `tid` becomes nobody.  The owner's live registers are not saved — the thread
they belong to is being destroyed — and the next thread to use FP/SIMD on the
core traps and loads its own context.  A core that still runs the thread at EL0
saves nothing when it next enters the kernel (`saveVacatedFrameOnCore` finds no
resident), so no state of the destroyed thread reaches a thread later stored
under its id.  Each word is tested in place, so the release builds no `some tid`. -/
noncomputable def MachineState.releaseThreadOnCore (ms : MachineState) (tid : ThreadId) (c : CoreId) :
    MachineState :=
  let ms1 := match ms.fpOwnerOnCore c with
    | some t => if t.val == tid.val then ms.setFpOwnerOnCore c none else ms
    | none => ms
  if ms1.residentCode.get c == tid.val + 1 then ms1.setResidentOnCore c none else ms1

/-- The owner half of `releaseThreadOnCore`, out of line, so the record arrives
owned and the owner table is rewritten in place. -/
@[noinline] def MachineState.releaseFpOwnerOnCore (ms : MachineState) (tid : ThreadId)
    (c : CoreId) : MachineState :=
  match ms.fpOwnerOnCore c with
  | some t => if t.val == tid.val then ms.setFpOwnerOnCore c none else ms
  | none => ms

/-- The residency half of `releaseThreadOnCore`, out of line for the same
reason. -/
@[noinline] def MachineState.releaseResidentOnCore (ms : MachineState) (tid : ThreadId)
    (c : CoreId) : MachineState :=
  if ms.residentCode.get c == tid.val + 1 then ms.setResidentOnCore c none else ms

/-- The compiled `releaseThreadOnCore`: the two halves as calls.  Inlined, the
owner test's join point carried every field of the record and rebuilt it when
the residency matched (a 224-byte record on each running thread's delete).
Proven equal (`releaseThreadOnCore_eq_impl`). -/
def MachineState.releaseThreadOnCoreImpl (ms : MachineState) (tid : ThreadId) (c : CoreId) :
    MachineState :=
  (ms.releaseFpOwnerOnCore tid c).releaseResidentOnCore tid c

@[csimp] theorem MachineState.releaseThreadOnCore_eq_impl :
    @MachineState.releaseThreadOnCore = @MachineState.releaseThreadOnCoreImpl := by
  funext ms tid c
  rfl

/-- The release on each of the cores `cs`, by structural recursion, so it builds
no closure. -/
def MachineState.releaseThreadOnCores (ms : MachineState) (tid : ThreadId) :
    List CoreId → MachineState
  | [] => ms
  | c :: cs => (ms.releaseThreadOnCore tid c).releaseThreadOnCores tid cs

/-- The release on every core. -/
@[inline] def MachineState.releaseThread (ms : MachineState) (tid : ThreadId) : MachineState :=
  ms.releaseThreadOnCores tid SeLe4n.Kernel.Concurrency.allCores

/-- One core's release writes the owner table and the residency table alone. -/
theorem MachineState.releaseThreadOnCore_fields (ms : MachineState) (tid : ThreadId)
    (c : CoreId) :
    ms.releaseThreadOnCore tid c =
      { ms with fpOwnerCode := (ms.releaseThreadOnCore tid c).fpOwnerCode,
                residentCode := (ms.releaseThreadOnCore tid c).residentCode } := by
  unfold MachineState.releaseThreadOnCore
  dsimp only
  split
  · split
    · split <;> rfl
    · split <;> rfl
  · split <;> rfl

/-- The release writes the owner table and the residency table alone. -/
theorem MachineState.releaseThreadOnCores_fields (ms : MachineState) (tid : ThreadId)
    (cs : List CoreId) :
    ms.releaseThreadOnCores tid cs =
      { ms with fpOwnerCode := (ms.releaseThreadOnCores tid cs).fpOwnerCode,
                residentCode := (ms.releaseThreadOnCores tid cs).residentCode } := by
  induction cs generalizing ms with
  | nil => rfl
  | cons c cs ih =>
    simp only [MachineState.releaseThreadOnCores]
    rw [ih, MachineState.releaseThreadOnCore_fields ms tid c]

/-- One core's release, read at core `d`'s FP/SIMD owner. -/
theorem MachineState.releaseThreadOnCore_fpOwnerOnCore (ms : MachineState) (tid : ThreadId)
    (c d : CoreId) :
    (ms.releaseThreadOnCore tid c).fpOwnerOnCore d =
      if d = c ∧ ms.fpOwnerOnCore d = some tid then none else ms.fpOwnerOnCore d := by
  have hR : ∀ m : MachineState, (if m.residentCode.get c == tid.val + 1 then
      m.setResidentOnCore c none else m).fpOwnerOnCore d = m.fpOwnerOnCore d := by
    intro m; split <;> rfl
  unfold MachineState.releaseThreadOnCore
  simp only []
  rw [hR]
  by_cases hd : d = c
  · subst hd
    cases hO : ms.fpOwnerOnCore d with
    | none => simp [hO]
    | some t =>
      by_cases ht : t.val = tid.val
      · have : t = tid := by cases t; cases tid; simp_all
        subst this; simp
      · have : t ≠ tid := fun e => ht (e ▸ rfl)
        simp [ht, this, hO]
  · have hne : c ≠ d := fun e => hd e.symm
    simp only [hd, false_and, if_false]
    split
    · split
      · exact MachineState.fpOwnerOnCore_setFpOwnerOnCore_ne _ _ _ _ hne
      · rfl
    · rfl

/-- One core's release, read at core `d`'s resident. -/
theorem MachineState.releaseThreadOnCore_residentOnCore (ms : MachineState) (tid : ThreadId)
    (c d : CoreId) :
    (ms.releaseThreadOnCore tid c).residentOnCore d =
      if d = c ∧ ms.residentOnCore d = some tid then none else ms.residentOnCore d := by
  have hF : ∀ m : MachineState, (match m.fpOwnerOnCore c with
      | some t => if t.val == tid.val then m.setFpOwnerOnCore c none else m
      | none => m).residentOnCore d = m.residentOnCore d ∧
      (match m.fpOwnerOnCore c with
      | some t => if t.val == tid.val then m.setFpOwnerOnCore c none else m
      | none => m).residentCode = m.residentCode := by
    intro m; split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  unfold MachineState.releaseThreadOnCore
  simp only []
  generalize hM : (match ms.fpOwnerOnCore c with
      | some t => if t.val == tid.val then ms.setFpOwnerOnCore c none else ms
      | none => ms) = ms1
  obtain ⟨hR1, hC1⟩ := hF ms
  rw [hM] at hR1 hC1
  rw [← hR1]
  have hRes : ms1.residentOnCore c = some tid ↔ ms1.residentCode.get c = tid.val + 1 := by
    simp [MachineState.residentOnCore]
  by_cases hd : d = c
  · subst hd
    by_cases hc : ms1.residentCode.get d = tid.val + 1
    · simp [hc, hRes.mpr hc]
    · have : ¬ ms1.residentOnCore d = some tid := fun h => hc (hRes.mp h)
      simp [hc, this]
  · have hne : c ≠ d := fun e => hd e.symm
    simp only [hd, false_and, if_false]
    split
    · exact MachineState.residentOnCore_setResidentOnCore_ne _ _ _ _ hne
    · rfl

/-- **What the release leaves as a core's FP/SIMD owner**: nobody on a core
among `cs` that `tid` owned, the owner it had everywhere else. -/
theorem MachineState.releaseThreadOnCores_fpOwnerOnCore (ms : MachineState) (tid : ThreadId)
    (cs : List CoreId) (d : CoreId) :
    (ms.releaseThreadOnCores tid cs).fpOwnerOnCore d =
      if d ∈ cs ∧ ms.fpOwnerOnCore d = some tid then none else ms.fpOwnerOnCore d := by
  induction cs generalizing ms with
  | nil => simp [MachineState.releaseThreadOnCores]
  | cons c cs ih =>
    simp only [MachineState.releaseThreadOnCores]
    rw [ih, MachineState.releaseThreadOnCore_fpOwnerOnCore]
    by_cases hd : d = c
    · subst hd; by_cases hO : ms.fpOwnerOnCore d = some tid <;> simp [hO]
    · by_cases hO : ms.fpOwnerOnCore d = some tid <;> simp [hd, hO]

/-- **What the release leaves as a core's resident**: nobody on a core among
`cs` where `tid` was resident, the resident it had everywhere else. -/
theorem MachineState.releaseThreadOnCores_residentOnCore (ms : MachineState) (tid : ThreadId)
    (cs : List CoreId) (d : CoreId) :
    (ms.releaseThreadOnCores tid cs).residentOnCore d =
      if d ∈ cs ∧ ms.residentOnCore d = some tid then none else ms.residentOnCore d := by
  induction cs generalizing ms with
  | nil => simp [MachineState.releaseThreadOnCores]
  | cons c cs ih =>
    simp only [MachineState.releaseThreadOnCores]
    rw [ih, MachineState.releaseThreadOnCore_residentOnCore]
    by_cases hd : d = c
    · subst hd; by_cases hO : ms.residentOnCore d = some tid <;> simp [hO]
    · by_cases hO : ms.residentOnCore d = some tid <;> simp [hd, hO]

/-- **After the release no core holds `tid`**: no core's FP/SIMD registers are
its, and no core records it as resident. -/
theorem MachineState.releaseThread_releases (ms : MachineState) (tid : ThreadId) :
    (ms.releaseThread tid).fpOwnedOnSomeCore tid = false ∧
      (ms.releaseThread tid).residentOnSomeCore tid = false := by
  refine ⟨(MachineState.fpOwnedOnSomeCore_eq_false_iff _ _).mpr fun d => ?_,
    (MachineState.residentOnSomeCore_eq_false_iff _ _).mpr fun d => ?_⟩
  · unfold MachineState.releaseThread
    rw [MachineState.releaseThreadOnCores_fpOwnerOnCore]
    by_cases hO : ms.fpOwnerOnCore d = some tid <;>
      simp [hO, SeLe4n.Kernel.Concurrency.mem_allCores]
  · unfold MachineState.releaseThread
    rw [MachineState.releaseThreadOnCores_residentOnCore]
    by_cases hO : ms.residentOnCore d = some tid <;>
      simp [hO, SeLe4n.Kernel.Concurrency.mem_allCores]

/-- **The release keeps every other thread's hold**: a core's owner or resident
that is not `tid` is kept. -/
theorem MachineState.releaseThread_fpOwnerOnCore_of_ne (ms : MachineState) (tid : ThreadId)
    (d : CoreId) (h : ms.fpOwnerOnCore d ≠ some tid) :
    (ms.releaseThread tid).fpOwnerOnCore d = ms.fpOwnerOnCore d := by
  unfold MachineState.releaseThread
  rw [MachineState.releaseThreadOnCores_fpOwnerOnCore]; simp [h]

theorem MachineState.releaseThread_residentOnCore_of_ne (ms : MachineState) (tid : ThreadId)
    (d : CoreId) (h : ms.residentOnCore d ≠ some tid) :
    (ms.releaseThread tid).residentOnCore d = ms.residentOnCore d := by
  unfold MachineState.releaseThread
  rw [MachineState.releaseThreadOnCores_residentOnCore]; simp [h]

/-- **WS-BP BP7.9**: an owner write touches nothing but the owner table. -/
@[simp] theorem MachineState.setFpOwnerOnCore_coreRegs (ms : MachineState) (c : CoreId)
    (t? : Option ThreadId) : (ms.setFpOwnerOnCore c t?).coreRegs = ms.coreRegs := rfl

@[simp] theorem MachineState.setFpOwnerOnCore_memory (ms : MachineState) (c : CoreId)
    (t? : Option ThreadId) : (ms.setFpOwnerOnCore c t?).memory = ms.memory := rfl

/-- WS-SM SM5.I: the executing-core / single-core register view — the **boot
core's** bank.  This is the back-compatible accessor every pre-SM5 single-core
code path reads as `ms.regs`; flipping the field to a per-core `Vector` keeps
this view byte-identical (the boot core's bank replaces the former single
field).  Per-core code uses `regsOnCore c` instead. -/
@[inline] def MachineState.regs (ms : MachineState) : RegisterFile :=
  ms.regsOnCore bootCoreId

/-- WS-SM SM5.I: `regs` is the boot core's bank by definition. -/
theorem MachineState.regs_eq_regsOnCore_bootCore (ms : MachineState) :
    ms.regs = ms.regsOnCore bootCoreId := rfl

/-- WS-SM SM5.I (store/load algebra): read-after-write at the same core. -/
@[simp] theorem MachineState.regsOnCore_setRegsOnCore_self (ms : MachineState)
    (c : CoreId) (v : RegisterFile) : (ms.setRegsOnCore c v).regsOnCore c = v := by
  simp only [MachineState.regsOnCore, MachineState.setRegsOnCore]
  exact SeLe4n.PerCoreVector.get_set_eq ms.coreRegs c v

/-- WS-SM SM5.I (store/load algebra): a per-core write frames every other core's
register bank. -/
@[simp] theorem MachineState.regsOnCore_setRegsOnCore_ne (ms : MachineState)
    (c c' : CoreId) (v : RegisterFile) (h : c ≠ c') :
    (ms.setRegsOnCore c v).regsOnCore c' = ms.regsOnCore c' := by
  simp only [MachineState.regsOnCore, MachineState.setRegsOnCore]
  exact SeLe4n.PerCoreVector.get_set_ne ms.coreRegs c c' v h

/-- WS-SM SM5.I: writing the boot-core bank via `setRegsOnCore bootCoreId`
updates the single-core `regs` view. -/
@[simp] theorem MachineState.regs_setRegsOnCore_bootCore (ms : MachineState)
    (v : RegisterFile) : (ms.setRegsOnCore bootCoreId v).regs = v := by
  simp only [MachineState.regs]
  exact MachineState.regsOnCore_setRegsOnCore_self ms bootCoreId v

/-- WS-SM SM5.I: `setRegsOnCore` frames all per-core fields except `coreRegs`
(it touches only the register banks). -/
@[simp] theorem MachineState.setRegsOnCore_memory (ms : MachineState) (c : CoreId)
    (v : RegisterFile) : (ms.setRegsOnCore c v).memory = ms.memory := rfl

@[simp] theorem MachineState.setRegsOnCore_timer (ms : MachineState) (c : CoreId)
    (v : RegisterFile) : (ms.setRegsOnCore c v).timer = ms.timer := rfl

@[simp] theorem MachineState.setRegsOnCore_interruptsEnabled (ms : MachineState) (c : CoreId)
    (v : RegisterFile) : (ms.setRegsOnCore c v).interruptsEnabled = ms.interruptsEnabled := rfl

@[simp] theorem MachineState.setRegsOnCore_systemRegisters (ms : MachineState) (c : CoreId)
    (v : RegisterFile) : (ms.setRegsOnCore c v).systemRegisters = ms.systemRegisters := rfl

def readReg (rf : RegisterFile) (r : RegName) : RegValue :=
  rf.gpr r

/-- WS-ZA ZA4.2: register `r`'s word, as `readReg` reads it, without the
`RegValue` number — a word `≥ 2^63` as a number is a heap object. -/
@[inline] def readRegWord (rf : RegisterFile) (r : RegName) : UInt64 :=
  if r.val < 31 then rf.word r.val else 0

theorem readReg_val_eq_word (rf : RegisterFile) (r : RegName) :
    (readReg rf r).val = (readRegWord rf r).toNat := by
  unfold readReg readRegWord RegisterFile.gpr
  split <;> rfl

theorem readReg_eq_word (rf : RegisterFile) (r : RegName) :
    readReg rf r = ⟨readRegWord rf r⟩ := by
  unfold readReg readRegWord RegisterFile.gpr
  split <;> rfl

/-- `x`n` := v` for `n < 31`, indexed by a byte: a jump to one field update
(in place when the file is unshared).  The identity past `x30`. -/
def RegisterFile.setGprOfByte (rf : RegisterFile) : UInt8 → UInt64 → RegisterFile
  | 0, v => { rf with x0 := v }
  | 1, v => { rf with x1 := v }
  | 2, v => { rf with x2 := v }
  | 3, v => { rf with x3 := v }
  | 4, v => { rf with x4 := v }
  | 5, v => { rf with x5 := v }
  | 6, v => { rf with x6 := v }
  | 7, v => { rf with x7 := v }
  | 8, v => { rf with x8 := v }
  | 9, v => { rf with x9 := v }
  | 10, v => { rf with x10 := v }
  | 11, v => { rf with x11 := v }
  | 12, v => { rf with x12 := v }
  | 13, v => { rf with x13 := v }
  | 14, v => { rf with x14 := v }
  | 15, v => { rf with x15 := v }
  | 16, v => { rf with x16 := v }
  | 17, v => { rf with x17 := v }
  | 18, v => { rf with x18 := v }
  | 19, v => { rf with x19 := v }
  | 20, v => { rf with x20 := v }
  | 21, v => { rf with x21 := v }
  | 22, v => { rf with x22 := v }
  | 23, v => { rf with x23 := v }
  | 24, v => { rf with x24 := v }
  | 25, v => { rf with x25 := v }
  | 26, v => { rf with x26 := v }
  | 27, v => { rf with x27 := v }
  | 28, v => { rf with x28 := v }
  | 29, v => { rf with x29 := v }
  | 30, v => { rf with x30 := v }
  | _, _ => rf

/-- **Write general-purpose register `r`.**  `x0`–`x30` take `v`; a write to
`x31` — the zero register — or past it changes nothing. -/
def writeReg (rf : RegisterFile) (r : RegName) (v : UInt64) : RegisterFile :=
  if r.val < 31 then rf.setGprOfByte r.val.toUInt8 v else rf

/-- **`writeReg` word by word**: the written register's word is `v`, every other
word is unchanged. -/
theorem writeReg_eq_ofWords (rf : RegisterFile) (r : RegName) (v : UInt64) :
    writeReg rf r v =
      RegisterFile.ofWords (fun i => if i = r.val ∧ r.val < 31 then v else rf.word i) := by
  obtain ⟨n⟩ := r
  unfold writeReg
  dsimp only
  by_cases h : n < 31
  · simp only [h, if_true]
    match n, h with
    | 0, _ => cases rf; rfl
    | 1, _ => cases rf; rfl
    | 2, _ => cases rf; rfl
    | 3, _ => cases rf; rfl
    | 4, _ => cases rf; rfl
    | 5, _ => cases rf; rfl
    | 6, _ => cases rf; rfl
    | 7, _ => cases rf; rfl
    | 8, _ => cases rf; rfl
    | 9, _ => cases rf; rfl
    | 10, _ => cases rf; rfl
    | 11, _ => cases rf; rfl
    | 12, _ => cases rf; rfl
    | 13, _ => cases rf; rfl
    | 14, _ => cases rf; rfl
    | 15, _ => cases rf; rfl
    | 16, _ => cases rf; rfl
    | 17, _ => cases rf; rfl
    | 18, _ => cases rf; rfl
    | 19, _ => cases rf; rfl
    | 20, _ => cases rf; rfl
    | 21, _ => cases rf; rfl
    | 22, _ => cases rf; rfl
    | 23, _ => cases rf; rfl
    | 24, _ => cases rf; rfl
    | 25, _ => cases rf; rfl
    | 26, _ => cases rf; rfl
    | 27, _ => cases rf; rfl
    | 28, _ => cases rf; rfl
    | 29, _ => cases rf; rfl
    | 30, _ => cases rf; rfl
    | n + 31, h => exact absurd h (by omega)
  · simp only [h, if_false, and_false]
    exact (RegisterFile.ofWords_word rf).symm

/-- Word `i` after a register write. -/
theorem word_writeReg (rf : RegisterFile) (r : RegName) (v : UInt64) (i : Nat) :
    (writeReg rf r v).word i = if i = r.val ∧ r.val < 31 then v else rf.word i := by
  rw [writeReg_eq_ofWords]
  by_cases hi : i < Kernel.Architecture.trapFrameWordCount
  · exact RegisterFile.word_ofWords _ i hi
  · have hr : ¬ (i = r.val ∧ r.val < 31) := by
      unfold Kernel.Architecture.trapFrameWordCount at hi; omega
    rw [RegisterFile.word_of_ge _ i hi, if_neg hr, RegisterFile.word_of_ge _ i hi]

/-- Writing a register the value it already holds is the identity (WS-ZA). -/
theorem writeReg_of_word_eq (rf : RegisterFile) (r : RegName) (v : UInt64)
    (h : rf.word r.val = v) : writeReg rf r v = rf := by
  rw [writeReg_eq_ofWords]
  conv => rhs; rw [← RegisterFile.ofWords_word rf]
  apply RegisterFile.ofWords_congr
  intro i _
  split
  · next hc => rw [hc.1, h]
  · rfl

/-- A write to the zero register, or past it, changes nothing. -/
theorem writeReg_of_ge (rf : RegisterFile) (r : RegName) (v : UInt64) (h : ¬ r.val < 31) :
    writeReg rf r v = rf := by
  simp [writeReg, h]

def readMem (ms : MachineState) (addr : PAddr) : UInt8 :=
  ms.memory addr

def writeMem (ms : MachineState) (addr : PAddr) (value : UInt8) : MachineState :=
  { ms with memory := fun a => if a = addr then value else ms.memory a }

-- ============================================================================
-- AK7-C (F-M01 / MEDIUM): Bounds-checked memory access helpers
-- ============================================================================

/-- AK7-C (F-M01): An address is in range of the declared memory map when it
    falls within at least one RAM region and its PA fits in the configured
    physical-address width.

    Rationale: `readMem`/`writeMem` are total on `PAddr → UInt8` — they do
    not consult `memoryMap` or `physicalAddressWidth` and therefore cannot
    detect out-of-range accesses. Callers that enforce MMU contracts (kernel
    deployed with a real hardware map) should route through
    `readMemChecked`/`writeMemChecked`, which fail closed with `none` when
    the address is outside the declared RAM window or exceeds the PA width.
    This is a machine-level companion to
    `RuntimeBoundaryContract.memoryAccessAllowed`; the contract adapter
    continues to enforce the full state-level predicate, while these
    helpers capture the sublety at the `MachineState` layer. -/
@[inline] def MachineState.addrInRange (ms : MachineState) (addr : PAddr) : Bool :=
  addr.toNat < 2 ^ ms.physicalAddressWidth &&
  ms.memoryMap.any (fun r => r.kind == .ram && r.contains addr)

/-- WS-ZA ZA5.2: whether a RAM region of `rs` holds `addr`, walked by
recursion — `List.any` over the capturing predicate builds a closure on every
call. -/
def ramRegionsContain : List MemoryRegion → PAddr → Bool
  | [], _ => false
  | r :: rs, addr => (r.kind == .ram && r.contains addr) || ramRegionsContain rs addr

theorem ramRegionsContain_eq (rs : List MemoryRegion) (addr : PAddr) :
    ramRegionsContain rs addr = rs.any (fun r => r.kind == .ram && r.contains addr) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [ramRegionsContain, List.any_cons, ih]

/-- The compiled `addrInRange`: the region walk without a closure. -/
@[inline] def MachineState.addrInRangeImpl (ms : MachineState) (addr : PAddr) : Bool :=
  addr.toNat < 2 ^ ms.physicalAddressWidth && ramRegionsContain ms.memoryMap addr

@[csimp] theorem MachineState.addrInRange_eq_impl :
    @MachineState.addrInRange = @MachineState.addrInRangeImpl := by
  funext ms addr
  simp only [MachineState.addrInRange, MachineState.addrInRangeImpl, ramRegionsContain_eq]

/-- AK7-C (F-M01): Bounds-checked memory read. Returns `some byte` when the
    address satisfies `addrInRange`, `none` otherwise. Designed for consumers
    that want fail-closed semantics at the Lean model layer without altering
    the total `readMem` API that drives the existing proof surface. -/
def readMemChecked (ms : MachineState) (addr : PAddr) : Option UInt8 :=
  if ms.addrInRange addr then some (ms.memory addr) else none

/-- AK7-C (F-M01): Bounds-checked memory write. Returns `some ms'` when the
    write is permitted by `addrInRange`, `none` otherwise. -/
def writeMemChecked (ms : MachineState) (addr : PAddr) (value : UInt8) :
    Option MachineState :=
  if ms.addrInRange addr then some (writeMem ms addr value) else none

/-- AK7-C: `readMemChecked` agrees with `readMem` on in-range addresses. -/
theorem readMemChecked_eq_readMem_of_inRange
    (ms : MachineState) (addr : PAddr) (h : ms.addrInRange addr = true) :
    readMemChecked ms addr = some (readMem ms addr) := by
  simp [readMemChecked, readMem, h]

/-- AK7-C: `readMemChecked` returns `none` for out-of-range addresses. -/
theorem readMemChecked_none_of_outRange
    (ms : MachineState) (addr : PAddr) (h : ms.addrInRange addr = false) :
    readMemChecked ms addr = none := by
  simp [readMemChecked, h]

/-- AK7-C: `writeMemChecked` delegates to `writeMem` on in-range addresses. -/
theorem writeMemChecked_eq_writeMem_of_inRange
    (ms : MachineState) (addr : PAddr) (value : UInt8)
    (h : ms.addrInRange addr = true) :
    writeMemChecked ms addr value = some (writeMem ms addr value) := by
  simp [writeMemChecked, h]

/-- AK7-C: `writeMemChecked` returns `none` for out-of-range addresses. -/
theorem writeMemChecked_none_of_outRange
    (ms : MachineState) (addr : PAddr) (value : UInt8)
    (h : ms.addrInRange addr = false) :
    writeMemChecked ms addr value = none := by
  simp [writeMemChecked, h]

/-- AK7-C: A successful `writeMemChecked` preserves all non-memory fields. -/
theorem writeMemChecked_preserves_regs
    (ms ms' : MachineState) (addr : PAddr) (value : UInt8)
    (h : writeMemChecked ms addr value = some ms') :
    ms'.regs = ms.regs := by
  unfold writeMemChecked at h
  split at h
  · cases h; rfl
  · cases h

/-- AK7-C: A successful `writeMemChecked` preserves the timer. -/
theorem writeMemChecked_preserves_timer
    (ms ms' : MachineState) (addr : PAddr) (value : UInt8)
    (h : writeMemChecked ms addr value = some ms') :
    ms'.timer = ms.timer := by
  unfold writeMemChecked at h
  split at h
  · cases h; rfl
  · cases h

def setPC (ms : MachineState) (pc : UInt64) : MachineState :=
  ms.setRegsOnCore bootCoreId { ms.regs with pc }

def tick (ms : MachineState) : MachineState :=
  { ms with timer := ms.timer + 1 }

-- ============================================================================
-- AG5-G: Interrupt state operations
-- ============================================================================

/-- AG5-G: Disable interrupts (set PSTATE.I = 1).
    Models the Rust `disable_interrupts()` from `interrupts.rs`. -/
def disableInterrupts (ms : MachineState) : MachineState :=
  { ms with interruptsEnabled := false }

/-- AG5-G: Enable interrupts (clear PSTATE.I = 0).
    Models the Rust `enable_irq()` from `interrupts.rs`. -/
def enableInterrupts (ms : MachineState) : MachineState :=
  { ms with interruptsEnabled := true }

/-- AG5-G: Execute a function with interrupts disabled, then restore.
    Models the Rust `with_interrupts_disabled()` critical section.
    Saves the original interrupt state, disables interrupts, runs `f`,
    then restores the saved state — matching the DAIF save/restore
    semantics in `interrupts.rs`. -/
def withInterruptsDisabled (f : MachineState → MachineState) (ms : MachineState) :
    MachineState :=
  let saved := ms.interruptsEnabled
  let result := f (disableInterrupts ms)
  { result with interruptsEnabled := saved }

/-- AG5-G: `disableInterrupts` sets interruptsEnabled to false. -/
theorem disableInterrupts_sets_false (ms : MachineState) :
    (disableInterrupts ms).interruptsEnabled = false := rfl

/-- AG5-G: `enableInterrupts` sets interruptsEnabled to true. -/
theorem enableInterrupts_sets_true (ms : MachineState) :
    (enableInterrupts ms).interruptsEnabled = true := rfl

/-- AG5-G: `disableInterrupts` preserves all non-interrupt fields. -/
theorem disableInterrupts_preserves_timer (ms : MachineState) :
    (disableInterrupts ms).timer = ms.timer := rfl

/-- AG5-G: `disableInterrupts` preserves registers. -/
theorem disableInterrupts_preserves_regs (ms : MachineState) :
    (disableInterrupts ms).regs = ms.regs := rfl

/-- AG5-G: `disableInterrupts` preserves memory. -/
theorem disableInterrupts_preserves_memory (ms : MachineState) :
    (disableInterrupts ms).memory = ms.memory := rfl

/-- AG5-G: `enableInterrupts` preserves timer. -/
theorem enableInterrupts_preserves_timer (ms : MachineState) :
    (enableInterrupts ms).timer = ms.timer := rfl

/-- AG5-G: `enableInterrupts` preserves registers. -/
theorem enableInterrupts_preserves_regs (ms : MachineState) :
    (enableInterrupts ms).regs = ms.regs := rfl

/-- AG5-G: `enableInterrupts` preserves memory. -/
theorem enableInterrupts_preserves_memory (ms : MachineState) :
    (enableInterrupts ms).memory = ms.memory := rfl

/-- AG5-G: `withInterruptsDisabled` restores the original interrupt state.
    This matches the Rust `with_interrupts_disabled()` DAIF save/restore. -/
theorem withInterruptsDisabled_restores (f : MachineState → MachineState)
    (ms : MachineState) :
    (withInterruptsDisabled f ms).interruptsEnabled = ms.interruptsEnabled := rfl

/-- AG5-G: `tick` preserves interrupt state. -/
theorem tick_preserves_interruptsEnabled (ms : MachineState) :
    (tick ms).interruptsEnabled = ms.interruptsEnabled := rfl

-- ============================================================================
-- Register read-after-write and frame lemmas (WS-E4 preparation)
-- ============================================================================

theorem readReg_writeReg_eq (rf : RegisterFile) (r : RegName) (v : UInt64) (h : r.val < 31) :
    readReg (writeReg rf r v) r = ⟨v⟩ := by
  simp [readReg, RegisterFile.gpr, h, word_writeReg]

theorem readReg_writeReg_ne (rf : RegisterFile) (r r' : RegName) (v : UInt64)
    (hNe : r' ≠ r) :
    readReg (writeReg rf r v) r' = readReg rf r' := by
  have hv : r'.val ≠ r.val := fun h => hNe (RegName.ext h)
  simp [readReg, RegisterFile.gpr, word_writeReg, hv]

theorem readMem_writeMem_eq (ms : MachineState) (addr : PAddr) (value : UInt8) :
    readMem (writeMem ms addr value) addr = value := by
  simp [readMem, writeMem]

theorem readMem_writeMem_ne (ms : MachineState) (addr addr' : PAddr) (value : UInt8)
    (hNe : addr' ≠ addr) :
    readMem (writeMem ms addr value) addr' = readMem ms addr' := by
  simp [readMem, writeMem, hNe]

theorem writeReg_preserves_pc (rf : RegisterFile) (r : RegName) (v : UInt64) :
    (writeReg rf r v).pc = rf.pc := by
  have h := word_writeReg rf r v 32
  rw [if_neg (by omega)] at h
  exact h

theorem writeReg_preserves_sp (rf : RegisterFile) (r : RegName) (v : UInt64) :
    (writeReg rf r v).sp = rf.sp := by
  have h := word_writeReg rf r v 31
  rw [if_neg (by omega)] at h
  exact h

theorem writeReg_preserves_pstate (rf : RegisterFile) (r : RegName) (v : UInt64) :
    (writeReg rf r v).pstate = rf.pstate := by
  have h := word_writeReg rf r v 33
  rw [if_neg (by omega)] at h
  exact h

theorem writeReg_preserves_tpidr (rf : RegisterFile) (r : RegName) (v : UInt64) :
    (writeReg rf r v).tpidr = rf.tpidr := by
  have h := word_writeReg rf r v 34
  rw [if_neg (by omega)] at h
  exact h

theorem writeMem_preserves_regs (ms : MachineState) (addr : PAddr) (value : UInt8) :
    (writeMem ms addr value).regs = ms.regs := rfl

theorem writeMem_preserves_timer (ms : MachineState) (addr : PAddr) (value : UInt8) :
    (writeMem ms addr value).timer = ms.timer := rfl

theorem setPC_preserves_memory (ms : MachineState) (pc : UInt64) :
    (setPC ms pc).memory = ms.memory := rfl

theorem setPC_preserves_timer (ms : MachineState) (pc : UInt64) :
    (setPC ms pc).timer = ms.timer := rfl

theorem tick_preserves_regs (ms : MachineState) :
    (tick ms).regs = ms.regs := rfl

theorem tick_preserves_memory (ms : MachineState) :
    (tick ms).memory = ms.memory := rfl

theorem tick_timer_succ (ms : MachineState) :
    (tick ms).timer = ms.timer + 1 := rfl

-- ============================================================================
-- L-02/WS-E6: Default memory zero-initialization proofs
-- ============================================================================

/-- L-02/WS-E6: Default memory returns zero for all addresses.
This formalizes the zero-initialization assumption documented on `Memory`. -/
theorem default_memory_returns_zero (addr : PAddr) :
    (default : MachineState).memory addr = 0 := rfl

/-- L-02/WS-E6: Default register file has PC = 0.
Combined with zero memory, this ensures the boot entry point is deterministic. -/
theorem default_registerFile_pc_zero :
    (default : RegisterFile).pc = 0 := rfl

/-- L-02/WS-E6: Default register file has SP = 0. -/
theorem default_registerFile_sp_zero :
    (default : RegisterFile).sp = 0 := rfl

/-- L-02/WS-E6: Default timer starts at zero. -/
theorem default_timer_zero :
    (default : MachineState).timer = 0 := rfl

-- ============================================================================
-- S6-C: Memory scrubbing primitives (hardware-binding readiness)
-- ============================================================================

/-- S6-C: Zero a contiguous range of physical memory.

    Replaces `memory(addr)` with `0` for all addresses in
    `[base, base + size)`. Addresses outside the range are unchanged.

    This models the hardware operation of zeroing backing memory after
    object deletion. On ARM64, this corresponds to a `DC ZVA` loop or
    `memset(addr, 0, size)` in the kernel's C runtime.

    **Security rationale:** When a kernel object is deleted and its
    backing memory returned to the untyped pool, the memory must be
    zeroed to prevent information leakage between security domains.
    Without scrubbing, a newly allocated object could read data from
    the previous object's memory, violating non-interference. -/
def zeroMemoryRange (ms : MachineState) (base : PAddr) (size : Nat) : MachineState :=
  { ms with memory := fun addr =>
      if base.toNat ≤ addr.toNat ∧ addr.toNat < base.toNat + size
      then 0
      else ms.memory addr }

/-- S6-C: Postcondition predicate — all bytes in `[base, base + size)` are zero. -/
def memoryZeroed (ms : MachineState) (base : PAddr) (size : Nat) : Prop :=
  ∀ (addr : PAddr), base.toNat ≤ addr.toNat → addr.toNat < base.toNat + size →
    ms.memory addr = 0

/-- S6-C: `zeroMemoryRange` establishes the `memoryZeroed` postcondition. -/
theorem zeroMemoryRange_establishes_memoryZeroed
    (ms : MachineState) (base : PAddr) (size : Nat) :
    memoryZeroed (zeroMemoryRange ms base size) base size := by
  intro addr hGe hLt
  simp only [zeroMemoryRange]
  split
  · rfl
  · rename_i h; exact absurd ⟨hGe, hLt⟩ h

/-- S6-C: `zeroMemoryRange` does not modify memory outside the zeroed range. -/
theorem zeroMemoryRange_frame
    (ms : MachineState) (base : PAddr) (size : Nat) (addr : PAddr)
    (hOut : ¬(base.toNat ≤ addr.toNat ∧ addr.toNat < base.toNat + size)) :
    (zeroMemoryRange ms base size).memory addr = ms.memory addr := by
  simp only [zeroMemoryRange]
  split
  · rename_i h; exact absurd h hOut
  · rfl

/-- S6-C: `zeroMemoryRange` preserves register state. -/
theorem zeroMemoryRange_preserves_regs
    (ms : MachineState) (base : PAddr) (size : Nat) :
    (zeroMemoryRange ms base size).regs = ms.regs := rfl

/-- S6-C: `zeroMemoryRange` preserves timer state. -/
theorem zeroMemoryRange_preserves_timer
    (ms : MachineState) (base : PAddr) (size : Nat) :
    (zeroMemoryRange ms base size).timer = ms.timer := rfl

/-- S6-C: Zero-size scrub is a no-op (memory function unchanged). -/
theorem zeroMemoryRange_zero_size_memory
    (ms : MachineState) (base : PAddr) (addr : PAddr) :
    (zeroMemoryRange ms base 0).memory addr = ms.memory addr := by
  simp only [zeroMemoryRange]
  split
  · rename_i h; omega
  · rfl

/-- Whether the `n` bytes at `base, base + 1, …` all read zero.  A loop over the
range's bytes that builds nothing. -/
def rangeReadsZero (mem : Memory) (base : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => if mem (PAddr.ofNat (base + n)) = 0 then rangeReadsZero mem base n else false

theorem rangeReadsZero_spec {mem : Memory} {base : Nat} :
    ∀ {n : Nat}, rangeReadsZero mem base n = true → ∀ k, k < n → mem (PAddr.ofNat (base + k)) = 0
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
      unfold rangeReadsZero at h
      split at h
      · rename_i hz
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · exact rangeReadsZero_spec h k hlt
        · subst heq; exact hz
      · exact absurd h (by simp)

/-- **WS-ZA: zeroing a range that already reads zero changes nothing.**  The
model's memory is a function, so `zeroMemoryRange` adds a closure to it on every
call and the closure never collapses: a thread holding an untyped capability
could grow the kernel heap without bound by carving and resetting the same page.
A range whose every byte already reads zero is left as it is, so a zeroing adds
a closure only over a byte some earlier write made non-zero. -/
def zeroMemoryRangeImpl (ms : MachineState) (base : PAddr) (size : Nat) : MachineState :=
  if rangeReadsZero ms.memory base.toNat size then ms else zeroMemoryRange ms base size

/-- Zeroing a range that reads zero is the identity. -/
theorem zeroMemoryRange_of_rangeReadsZero (ms : MachineState) (base : PAddr) (size : Nat)
    (h : rangeReadsZero ms.memory base.toNat size = true) :
    zeroMemoryRange ms base size = ms := by
  have hMem : (fun addr : PAddr =>
      if base.toNat ≤ addr.toNat ∧ addr.toNat < base.toNat + size then (0 : UInt8)
      else ms.memory addr) = ms.memory := by
    funext addr
    split
    · rename_i hIn
      have hk := rangeReadsZero_spec h (addr.toNat - base.toNat) (by omega)
      have hAddr : PAddr.ofNat (base.toNat + (addr.toNat - base.toNat)) = addr := by
        cases addr; simp only [PAddr.ofNat, PAddr.toNat] at hIn ⊢; congr 1; omega
      rw [hAddr] at hk; exact hk.symm
    · rfl
  simp only [zeroMemoryRange, hMem]

@[csimp] theorem zeroMemoryRange_eq_impl : @zeroMemoryRange = @zeroMemoryRangeImpl := by
  funext ms base size
  unfold zeroMemoryRangeImpl
  split
  · rename_i h; exact zeroMemoryRange_of_rangeReadsZero ms base size h
  · rfl

-- ============================================================================
-- AG3-G: System register read/write operations and frame lemmas
-- ============================================================================

/-- AG3-G: System register index for type-safe read/write operations. -/
inductive SystemRegisterIndex where
  | elr_el1 | esr_el1 | spsr_el1 | far_el1
  | sctlr_el1 | tcr_el1 | ttbr0_el1 | ttbr1_el1 | mair_el1 | vbar_el1
  deriving Repr, DecidableEq

/-- AG3-G: Read a system register by index. -/
def readSystemRegister (ms : MachineState) (idx : SystemRegisterIndex) : UInt64 :=
  match idx with
  | .elr_el1   => ms.systemRegisters.elr_el1
  | .esr_el1   => ms.systemRegisters.esr_el1
  | .spsr_el1  => ms.systemRegisters.spsr_el1
  | .far_el1   => ms.systemRegisters.far_el1
  | .sctlr_el1 => ms.systemRegisters.sctlr_el1
  | .tcr_el1   => ms.systemRegisters.tcr_el1
  | .ttbr0_el1 => ms.systemRegisters.ttbr0_el1
  | .ttbr1_el1 => ms.systemRegisters.ttbr1_el1
  | .mair_el1  => ms.systemRegisters.mair_el1
  | .vbar_el1  => ms.systemRegisters.vbar_el1

/-- AG3-G: Write a system register by index. -/
def writeSystemRegister (ms : MachineState) (idx : SystemRegisterIndex)
    (val : UInt64) : MachineState :=
  let sr := ms.systemRegisters
  let sr' := match idx with
    | .elr_el1   => { sr with elr_el1 := val }
    | .esr_el1   => { sr with esr_el1 := val }
    | .spsr_el1  => { sr with spsr_el1 := val }
    | .far_el1   => { sr with far_el1 := val }
    | .sctlr_el1 => { sr with sctlr_el1 := val }
    | .tcr_el1   => { sr with tcr_el1 := val }
    | .ttbr0_el1 => { sr with ttbr0_el1 := val }
    | .ttbr1_el1 => { sr with ttbr1_el1 := val }
    | .mair_el1  => { sr with mair_el1 := val }
    | .vbar_el1  => { sr with vbar_el1 := val }
  { ms with systemRegisters := sr' }

/-- AG3-G: System register writes don't modify the object store or scheduler.
    Frame lemma (a): preserves objects. Since MachineState doesn't contain
    objects, this is expressed as preserving all non-systemRegisters fields. -/
theorem writeSystemRegister_preserves_regs (ms : MachineState)
    (idx : SystemRegisterIndex) (val : UInt64) :
    (writeSystemRegister ms idx val).regs = ms.regs := by
  cases idx <;> rfl

/-- AG3-G: System register writes don't modify memory. -/
theorem writeSystemRegister_preserves_memory (ms : MachineState)
    (idx : SystemRegisterIndex) (val : UInt64) :
    (writeSystemRegister ms idx val).memory = ms.memory := by
  cases idx <;> rfl

/-- AG3-G: System register writes don't modify the timer. -/
theorem writeSystemRegister_preserves_timer (ms : MachineState)
    (idx : SystemRegisterIndex) (val : UInt64) :
    (writeSystemRegister ms idx val).timer = ms.timer := by
  cases idx <;> rfl

/-- AG3-G: Read-after-write returns the written value. -/
theorem readSystemRegister_writeSystemRegister_eq (ms : MachineState)
    (idx : SystemRegisterIndex) (val : UInt64) :
    readSystemRegister (writeSystemRegister ms idx val) idx = val := by
  cases idx <;> rfl

/-- H3-prep: Platform-declared machine configuration parameters.

Each platform binding provides a `MachineConfig` that declares the hardware's
architectural constants. These are used by platform-specific contracts and
adapters, not by the abstract kernel transitions (which remain `Nat`-based
for proof convenience).

**Register/address widths:** Expressed in bits. The abstract model uses
unbounded `Nat` for all values; widths are advisory constraints that platform
contracts can check against.

**Page size:** Standard memory management unit page size in bytes.

**Max ASID:** Upper bound on the number of address-space identifiers. The
abstract model places no bound; this enables platform contracts to validate
ASID allocation stays within hardware limits. -/
structure MachineConfig where
  /-- Register width in bits (e.g., 64 for ARM64). -/
  registerWidth : Nat
  /-- Virtual address width in bits (e.g., 48 for ARMv8). -/
  virtualAddressWidth : Nat
  /-- Physical address width in bits (e.g., 52 for ARMv8). -/
  physicalAddressWidth : Nat
  /-- Standard page size in bytes (e.g., 4096). -/
  pageSize : Nat
  /-- Maximum number of address-space identifiers (e.g., 65536 for 16-bit ASID). -/
  maxASID : Nat
  /-- Platform memory map: declared physical memory regions. -/
  memoryMap : List MemoryRegion
  /-- WS-J1-C: Number of general-purpose registers in the architecture.
      ARM64: 32 (x0–x30 plus xzr). Used by the register decode layer to
      validate register indices at syscall boundaries. -/
  registerCount : Nat := 32
  /-- **PR #889 review round 20**: how many PEs the platform actually has.

      The model is `numCores` wide, and a binding may declare fewer
      (`PlatformBinding.coreCount`; `SimSingleCorePlatform` declares one).
      WS-RR RR5's `bootAffinitiesDeclared` refuses a *configured* TCB pinned to
      an undeclared core, but `.tcbSetAffinity` accepted any `CoreId` the model
      admits, so a thread could be migrated onto a PE that does not exist —
      queued where nothing runs it — immediately after a successful boot.  The
      count travels with the machine because that is what it describes, and it
      reaches the live state through `applyMachineConfig` like every other
      field here.

      The default is `numCores`, so every existing configuration and fixture
      keeps the full-width model and the affinity refusal below is inert on
      them; only a binding that declares fewer narrows it. -/
  declaredCoreCount : Nat := SeLe4n.Kernel.Concurrency.numCores
  /-- **WS-ZA ZA6.32**: the interrupt lines the board's distributor serves,
      INTIDs `[0, interruptLineCount)` — the board's line count (on the RPi5
      `gicSpiCount + 32`, on QEMU `virt` `qemuVirtGicSpiCount + 32`, the
      numbers the HAL's `BoardMap.gic_intid_count` states).  It reaches the
      live state through `applyMachineConfig`, where the interrupt entry and
      the acknowledge read it.  The default is the model's 320 lines. -/
  interruptLineCount : Nat := 320
  /-- **WS-BP BP3.2**: the physical ranges the kernel keeps for itself — the
      firmware's stub below the image, the image, its stacks, the Lean heap
      arena, and the window the boot places the device tree in.

      The memory map says what the *hardware* has; this says which of that
      RAM the kernel will never hand out.  The boot refuses an untyped that
      overlaps any of it (`Platform.Boot.untypedPlacementRespected`), since an
      untyped over kernel memory lets its holder retype the kernel's own
      pages.  A platform binding supplies it with its bound configuration
      (`PlatformBinding.bindMachineConfig`), because the image's extent is a
      fact about the binding's image — on the RPi5 it is `link.ld`'s
      `KERNEL_RESERVED_END`, held to the Lean constant by
      `scripts/check_link_script.py`.  The default is empty: a configuration
      with no image (the simulation bindings, the trace harness) reserves
      nothing. -/
  kernelReserved : List MemoryRegion := []
  /-- The device register windows the kernel itself maps and drives — on the
      RPi5 its console UART and the GIC's distributor and CPU interface
      (`RPi5.mmioRegions`).  seL4 hands the root task device untypeds only for
      devices the kernel does not use; here the boot refuses an untyped, of
      either kind, that overlaps any of these windows
      (`Platform.Boot.untypedClearOfKernelDevices`), since a frame carved over
      one would give its holder the kernel's own interrupt controller or
      console.  A platform binding supplies the windows it programs, the same
      list its board check requires the device tree to declare.  The default
      is empty: a configuration with no devices (the simulation bindings, the
      trace harness) reserves none. -/
  kernelDevices : List MemoryRegion := []
  /-- **WS-BP BP7.1**: the pages the boot takes each configured address space's
      top-level translation table from.  A thread's root needs a page of RAM for
      a table walk to start at (`VSpaceRoot.tableBase`); a root carved from an
      untyped is carved *on* one, and a root the boot configures has no untyped
      to be carved from, so the binding reserves a pool inside the kernel's
      reserved extent and the boot requires every configured root to take a
      distinct page of it (`Platform.Boot.bootRootTablesPlaced`).  On the RPi5
      it is `link.ld`'s `.boot_table_pool`, which the HAL zeroes before the
      Lean kernel is entered.  The default is empty: a configuration that
      configures no address space needs none. -/
  bootTablePool : List SeLe4n.PAddr := []
  deriving Repr

/-- AH2-E: Default machine configuration for use as a `PlatformConfig` default.
    These values represent the abstract model's defaults (not any specific
    hardware platform). Platform-specific deployments should always provide
    explicit values via their `PlatformConfig.machineConfig` field.

    Matches existing `MachineState` defaults:
    - `physicalAddressWidth := 52` (ARMv8 max PA width)
    - `registerWidth := 64` (ARM64 default)
    - `virtualAddressWidth := 48` (ARMv8 VA width)
    - `pageSize := 4096` (standard 4K pages)
    - `maxASID := 65536` (16-bit ASID, ARM64)
    - `memoryMap := []` (no regions by default)
    - `registerCount := 32` (ARM64 GPR count) -/
def defaultMachineConfig : MachineConfig where
  registerWidth        := 64
  virtualAddressWidth  := 48
  physicalAddressWidth := 52
  pageSize             := 4096
  maxASID              := 65536
  memoryMap            := []
  registerCount        := 32

/-- R6-C: `registerFileGPRCount` equals `MachineConfig.registerCount`'s default
    value. Ensures the BEq comparison range stays in sync with the architecture. -/
theorem registerFileGPRCount_eq_registerCount_default :
    registerFileGPRCount = 32 := rfl

namespace MachineConfig


/-- A pairwise non-overlap check over the memory map regions.
    S5-J: Complexity is O(n²) where n = memoryMap.length. Acceptable because
    typical platform memory maps have fewer than 20 regions (RPi5 has 5). -/
private def noOverlapAux : List MemoryRegion → Bool
  | [] => true
  | r :: rs => rs.all (fun r' => !r.overlaps r') && noOverlapAux rs

/-- Check whether a natural number is a positive power of two (1, 2, 4, 8, ...).
    Uses bitwise characterization: `n > 0 ∧ n &&& (n - 1) == 0`. -/
@[inline] private def isPowerOfTwo (n : Nat) : Bool :=
  n > 0 && (n &&& (n - 1)) == 0


/-- A machine configuration is well-formed when:
    1. All regions have nonzero size.
    2. No two regions overlap.
    3. Page size is a positive power of two.
    4. Register, virtual address, and physical address widths are positive.
    5. WS-H11/A-05: Every region's `endAddr` fits within the physical address space. -/
def wellFormed (cfg : MachineConfig) : Bool :=
  cfg.memoryMap.all (·.size > 0)
  && noOverlapAux cfg.memoryMap
  && isPowerOfTwo cfg.pageSize
  && cfg.registerWidth > 0
  && cfg.virtualAddressWidth > 0
  && cfg.physicalAddressWidth > 0
  && cfg.memoryMap.all (·.endAddr ≤ 2 ^ cfg.physicalAddressWidth)

/-- **WS-BP BP7.10**: `r'` is a non-empty sub-range of `r`. -/
def regionNonEmptyWithin (r' r : MemoryRegion) : Prop :=
  0 < r'.size ∧ r.base.toNat ≤ r'.base.toNat ∧ r'.endAddr ≤ r.endAddr

/-- **WS-BP BP7.10**: `rs'` is `rs` with each region replaced, position by
position, by a non-empty sub-range of itself. -/
def regionsNonEmptyWithin : List MemoryRegion → List MemoryRegion → Prop
  | [], [] => True
  | r' :: rs', r :: rs => regionNonEmptyWithin r' r ∧ regionsNonEmptyWithin rs' rs
  | _, _ => False

/-- Shrinking two regions cannot make them overlap. -/
private theorem not_overlaps_of_within {r r' x x' : MemoryRegion}
    (hr : regionNonEmptyWithin r' r) (hx : regionNonEmptyWithin x' x)
    (h : (!r.overlaps x) = true) : (!r'.overlaps x') = true := by
  unfold regionNonEmptyWithin MemoryRegion.endAddr at hr hx
  simp only [MemoryRegion.overlaps, MemoryRegion.endAddr, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at h ⊢
  omega

private theorem all_not_overlaps_of_within {r r' : MemoryRegion} (hr : regionNonEmptyWithin r' r) :
    ∀ (rs' rs : List MemoryRegion), regionsNonEmptyWithin rs' rs →
      rs.all (fun x => !r.overlaps x) = true → rs'.all (fun x => !r'.overlaps x) = true
  | [], [], _, _ => rfl
  | x' :: rs', x :: rs, hw, h => by
    simp only [regionsNonEmptyWithin] at hw
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨not_overlaps_of_within hr hw.1 h.1, all_not_overlaps_of_within hr rs' rs hw.2 h.2⟩
  | [], _ :: _, hw, _ => hw.elim
  | _ :: _, [], hw, _ => hw.elim

private theorem noOverlapAux_of_within :
    ∀ (rs' rs : List MemoryRegion), regionsNonEmptyWithin rs' rs →
      noOverlapAux rs = true → noOverlapAux rs' = true
  | [], [], _, _ => rfl
  | x' :: rs', x :: rs, hw, h => by
    simp only [regionsNonEmptyWithin] at hw
    simp only [noOverlapAux, Bool.and_eq_true] at h ⊢
    exact ⟨all_not_overlaps_of_within hw.1 rs' rs hw.2 h.1, noOverlapAux_of_within rs' rs hw.2 h.2⟩
  | [], _ :: _, hw, _ => hw.elim
  | _ :: _, [], hw, _ => hw.elim

/-- Every region of `rs'` lies inside its partner in `rs`. -/
private theorem exists_within_of_mem :
    ∀ (rs' rs : List MemoryRegion), regionsNonEmptyWithin rs' rs →
      ∀ r' ∈ rs', ∃ r ∈ rs, regionNonEmptyWithin r' r
  | [], [], _, _, h => nomatch h
  | x' :: rs', x :: rs, hw, r', hr' => by
    simp only [regionsNonEmptyWithin] at hw
    rcases List.mem_cons.mp hr' with rfl | hIn
    · exact ⟨x, List.mem_cons_self .., hw.1⟩
    · obtain ⟨r, hr, h⟩ := exists_within_of_mem rs' rs hw.2 r' hIn
      exact ⟨r, List.mem_cons_of_mem _ hr, h⟩
  | [], _ :: _, hw, _, _ => hw.elim
  | _ :: _, [], hw, _, _ => hw.elim

/-- **WS-BP BP7.10**: a well-formed configuration stays well-formed when each
of its regions is replaced by a non-empty sub-range of itself — positive sizes,
no overlap and the address-width bound are all inherited from the wider
regions.  What lets a platform whose declared RAM is cut short by a board's
own account (the RPi5's first gigabyte, `rpi5MachineConfigForVariant`) reuse
the well-formedness it decides once on the uncut map. -/
theorem wellFormed_of_within (cfg : MachineConfig) (map' : List MemoryRegion)
    (hWithin : regionsNonEmptyWithin map' cfg.memoryMap)
    (hWf : cfg.wellFormed = true) : ({ cfg with memoryMap := map' }).wellFormed = true := by
  unfold wellFormed at hWf ⊢
  simp only [Bool.and_eq_true] at hWf ⊢
  obtain ⟨⟨⟨⟨⟨⟨_, hNo⟩, hPow⟩, hReg⟩, hVa⟩, hPa⟩, hEnd⟩ := hWf
  refine ⟨⟨⟨⟨⟨⟨?_, noOverlapAux_of_within _ _ hWithin hNo⟩, hPow⟩, hReg⟩, hVa⟩, hPa⟩, ?_⟩
  · rw [List.all_eq_true]
    intro r' hr'
    obtain ⟨r, _, hw⟩ := exists_within_of_mem _ _ hWithin r' hr'
    exact decide_eq_true hw.1
  · rw [List.all_eq_true] at hEnd ⊢
    intro r' hr'
    obtain ⟨r, hr, hw⟩ := exists_within_of_mem _ _ hWithin r' hr'
    have := of_decide_eq_true (hEnd r hr)
    exact decide_eq_true (Nat.le_trans hw.2.2 this)

end MachineConfig

-- ============================================================================
-- Syscall register layout — mapping from hardware registers to syscall arguments
-- ============================================================================

/-- Mapping from architecture-specific registers to typed syscall arguments.
    Encodes the real hardware convention for syscall argument passing:
    - capPtrReg: destination capability pointer register (x0 on ARM64)
    - msgInfoReg: message info word register (x1 on ARM64)
    - msgRegs: inline message registers (x2–x5 on ARM64)
    - replyReg: the reply capability's address (x6 on ARM64, seL4-MCS's
      `replyRegister`, read by Recv, NBRecv, ReplyRecv and NBSendRecv, and the
      destination of NBSendWait)
    - syscallNumReg: syscall number register (x7 on ARM64) -/
structure SyscallRegisterLayout where
  capPtrReg     : RegName
  msgInfoReg    : RegName
  msgRegs       : Array RegName
  replyReg      : RegName
  syscallNumReg : RegName
  deriving Repr, DecidableEq

/-- Default ARM64 syscall register layout following the seL4 convention:
    - x0: capability pointer (destination cap address)
    - x1: message info word (length, extra caps, label)
    - x2–x5: inline message registers
    - x6: the reply capability's address (seL4-MCS `replyRegister`)
    - x7: syscall number -/
def arm64DefaultLayout : SyscallRegisterLayout :=
  { capPtrReg     := ⟨0⟩    -- x0
    msgInfoReg    := ⟨1⟩    -- x1
    msgRegs       := #[⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩]  -- x2–x5
    replyReg      := ⟨6⟩    -- x6
    syscallNumReg := ⟨7⟩ }  -- x7

end SeLe4n
