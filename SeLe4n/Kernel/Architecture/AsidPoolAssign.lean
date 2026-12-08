-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.PageTeardownClears

/-!
# The ASID pool's assign

WS-SX SX53.2 part 3: seL4's `ARM_ASIDPool_Assign` (`decodeARMMMUInvocation`,
`arch/arm/64/kernel/vspace.c`).  An invocation of a pool capability, naming a
VSpace root capability as extra capability 0, gives the root the pool's first
free ASID.  seL4's checks, in its order: the root capability is a VSpace root's
and its root has no ASID (`seL4_InvalidCapability 1`); the pool's slot of the
pool table is taken (`seL4_FailedLookup`, the lookup fault `invalidRoot`); the
pool has a free entry, skipping ASID `0` (`seL4_DeleteFirst`, seLe4n's
`targetSlotOccupied`).  WS-SX SX53.2 part 9: the pool capability names the
pool object, as seL4's names the pool (`capASIDPool`), and the pool's slot,
seL4's `capASIDBase`, is the one the object records (`asidPoolBaseOf`); the
slot is taken only when the table's word names a pool object made for that
slot (`asidPoolTaken`, `SystemState.asidPoolView`), and seL4's refusal of a
pool capability whose pool is not the table's (`seL4_InvalidCapability 0`) is
the check that the table names the capability's object (`asidPoolNamedAt`),
between the taken check and the free-entry scan, as seL4 orders them.

The assign writes the pool object's entry with the root (`withAsidBound`), as
seL4's `performASIDPoolInvocation` writes `poolPtr->array[asid & mask]`, and
stores the root under the ASID; a root of `ASID.invalid` held no entry to
clear.
The root keeps its translations: a root no ASID names records no mapping epoch
and installs no table (`asidBindingsConsistent`), so its mappings are none a
capability made, and none of its tables leaves the address space unrecorded.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- The root an assign names as extra capability 0: its argument capability
`0` (seL4's `decodeARMMMUInvocation` answers a root capability that is no
VSpace root's, or whose root already has an ASID, `invalidCapNumber = 1`). -/
def asidPoolAssignRootCapNumber : UInt64 := 1

/-- The pool capability itself, the invoked capability `0`: seL4's
`decodeARMMMUInvocation` answers a pool capability whose pool is not the one
the table names at its base `invalidCapNumber = 0`. -/
def asidPoolAssignPoolCapNumber : UInt64 := 0

/-- WS-SX SX53.2 part 9: **the base slot of pool object `pool`**, seL4's
`capASIDBase` read from the object: the table slot the pool was made for
(`AsidPool.slot`), or `asidPoolCount`, a slot past the table's end that holds no
pool, when `pool` holds no pool object.  Read in place. -/
@[inline] def asidPoolBaseOf (st : SystemState) (pool : SeLe4n.ObjId) : Nat :=
  match st.asidPoolAt? pool with
  | some p => p.slot
  | none => asidPoolCount

/-- WS-SX SX53.2 part 9: **whether the table names pool object `pool` at slot
`slot`**, seL4's `pool == capASIDPool` check, as a comparison of the table's
word with the object's (`asidPoolNamedAt_iff`), so it builds no `Option`. -/
@[inline] def asidPoolNamedAt (st : SystemState) (slot : Nat) (pool : SeLe4n.ObjId) : Bool :=
  st.asidPools.poolWord slot == asidEntryWord pool

theorem asidPoolNamedAt_iff (st : SystemState) (slot : Nat) (pool : SeLe4n.ObjId) :
    asidPoolNamedAt st slot pool = true ↔ st.asidPools.poolAt? slot = some pool := by
  unfold asidPoolNamedAt AsidPoolTable.poolAt? asidEntryRoot? asidEntryWord
  generalize st.asidPools.poolWord slot = w
  obtain ⟨n⟩ := pool
  simp only [beq_iff_eq, SeLe4n.ObjId.toNat, SeLe4n.ObjId.ofNat]
  constructor
  · intro h; subst h; simp
  · intro h
    by_cases h0 : w = 0
    · simp [h0] at h
    · simp only [h0, if_false, Option.some.injEq, SeLe4n.ObjId.mk.injEq] at h
      omega

/-- **Whether slot `slot` of the pool table is taken**: its word names a pool
object made for the slot (WS-SX SX53.2 part 8), read in place, so the check
builds no `Option` (`asidPoolTaken_eq`).  A slot past the table's end is no
pool's. -/
def asidPoolTaken (st : SystemState) (slot : Nat) : Bool :=
  match st.asidPools.poolAt? slot with
  | some oid =>
    match st.asidPoolAt? oid with
    | some p => decide (p.slot = slot)
    | none => false
  | none => false

/-- **A slot is taken when it holds a pool.** -/
theorem asidPoolTaken_eq (st : SystemState) (slot : Nat) :
    asidPoolTaken st slot = (st.asidPoolView slot).isSome := by
  unfold asidPoolTaken SystemState.asidPoolView SystemState.asidPoolAt?
  cases st.asidPools.poolAt? slot with
  | none => rfl
  | some oid =>
    dsimp only
    cases st.objects[oid]? with
    | none => rfl
    | some o =>
      cases o <;> try rfl
      rename_i p
      by_cases h : p.slot = slot <;> simp [h]

/-- **The `i`th entry of pool `slot`**: the ASID `slot * asidPoolSize + i`. -/
def asidPoolEntry (slot i : Nat) : SeLe4n.ASID :=
  SeLe4n.ASID.ofNat (slot * asidPoolSize + i)

/-- **Whether an ASID is free to assign**: not `ASID.invalid` (seL4 skips the
first entry of the pool at `0`) and bound to no root: its entry's word is the
empty word, read in place, so the scan builds no `Option`. -/
def asidFreeToAssign (st : SystemState) (a : SeLe4n.ASID) : Bool :=
  decide (a ≠ SeLe4n.ASID.invalid) && st.asidEntryWordAt a == 0

/-- **The first free entry of pool `slot`**, in index order as seL4's scan
takes it; `none` when every entry is bound or is `ASID.invalid`. -/
def asidPoolFreeAsid? (st : SystemState) (slot : Nat) : Option SeLe4n.ASID :=
  (List.range asidPoolSize).findSome? fun i =>
    if asidFreeToAssign st (asidPoolEntry slot i) then some (asidPoolEntry slot i) else none

/-- **The scan as compiled**: entries `i`, `i + 1`, … of pool `slot`, `n` of
them, as a loop on two counters — no list of indices and no closure is built,
so a trip allocates nothing.  `asidPoolFreeAsid?` is compiled as this
(`asidPoolFreeAsid?_eq_loop`). -/
def asidPoolFreeAsidLoop (st : SystemState) (slot : Nat) : Nat → Nat → Option SeLe4n.ASID
  | _, 0 => none
  | i, n + 1 =>
    if asidFreeToAssign st (asidPoolEntry slot i) then some (asidPoolEntry slot i)
    else asidPoolFreeAsidLoop st slot (i + 1) n

/-- The loop from entry `i` is the spec's search over the `n` indices from `i`. -/
theorem asidPoolFreeAsidLoop_eq (st : SystemState) (slot : Nat) :
    ∀ (n i : Nat), asidPoolFreeAsidLoop st slot i n =
      (List.range' i n).findSome? fun j =>
        if asidFreeToAssign st (asidPoolEntry slot j) then some (asidPoolEntry slot j) else none
  | 0, _ => rfl
  | n + 1, i => by
    rw [List.range'_succ, List.findSome?_cons, ← asidPoolFreeAsidLoop_eq st slot n (i + 1)]
    simp only [asidPoolFreeAsidLoop]
    split <;> rfl

/-- The loop over the whole pool, from entry `0`. -/
def asidPoolFreeAsidImpl (st : SystemState) (slot : Nat) : Option SeLe4n.ASID :=
  asidPoolFreeAsidLoop st slot 0 asidPoolSize

/-- **The free-entry scan is the loop**, for every state and slot, so the
compiler runs the loop in its place. -/
@[csimp] theorem asidPoolFreeAsid?_eq_loop : @asidPoolFreeAsid? = @asidPoolFreeAsidImpl := by
  funext st slot
  unfold asidPoolFreeAsidImpl
  unfold asidPoolFreeAsid?
  rw [asidPoolFreeAsidLoop_eq, List.range_eq_range']

/-- **What the first free entry is**: an ASID of the pool's own slot, not
`ASID.invalid`, bound to no root. -/
theorem asidPoolFreeAsid?_spec {st : SystemState} {slot : Nat} {a : SeLe4n.ASID}
    (h : asidPoolFreeAsid? st slot = some a) :
    a ≠ SeLe4n.ASID.invalid ∧ st.asidLookup a = none ∧ a.poolSlot = slot := by
  obtain ⟨i, hi, hf⟩ := List.exists_of_findSome?_eq_some h
  have hLt : i < asidPoolSize := List.mem_range.mp hi
  by_cases hF : asidFreeToAssign st (asidPoolEntry slot i) = true
  · rw [if_pos hF] at hf
    cases hf
    unfold asidFreeToAssign at hF
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hF
    refine ⟨hF.1, ?_, ?_⟩
    · rw [SystemState.asidLookup_eq_entryWord, hF.2]; rfl
    unfold SeLe4n.ASID.poolSlot asidPoolEntry SeLe4n.ASID.ofNat
    have hPos : 0 < asidPoolSize := by decide
    simp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt hLt, Nat.zero_add]
  · rw [if_neg hF] at hf
    cases hf

/-- **seL4's checks of an assign, in its order**, answering the root and the
ASID it is given: the root capability names a VSpace root with no ASID
(`invalidCapability 1` otherwise), the slot at the pool's base is taken
(`failedLookup`, `invalidRoot`, otherwise), the table names the capability's
pool object there (`invalidCapability 0` otherwise), and the pool has a free
entry (`targetSlotOccupied`, seL4's `DeleteFirst`, otherwise).  It reads the
state and writes nothing. -/
@[inline] def asidPoolAssignChecks (pool : SeLe4n.ObjId) (rootId : SeLe4n.ObjId)
    (st : SystemState) : Except KernelError (VSpaceRoot × SeLe4n.ASID) :=
  match st.getVSpaceRoot? rootId with
  | some root =>
    if root.asid ≠ SeLe4n.ASID.invalid then .error (.invalidCapability asidPoolAssignRootCapNumber)
    else if !asidPoolTaken st (asidPoolBaseOf st pool) then .error (.failedLookup false .invalidRoot)
    else if !asidPoolNamedAt st (asidPoolBaseOf st pool) pool then
      .error (.invalidCapability asidPoolAssignPoolCapNumber)
    else match asidPoolFreeAsid? st (asidPoolBaseOf st pool) with
      | none => .error .targetSlotOccupied
      | some a => .ok (root, a)
  | none => .error (.invalidCapability asidPoolAssignRootCapNumber)

/-- **What the checks answer**: the root is the object at the id, it has no
ASID, the slot at the pool's base is taken and names the pool, and the ASID is
the pool's first free entry. -/
theorem asidPoolAssignChecks_ok {pool : SeLe4n.ObjId} {rootId : SeLe4n.ObjId} {st : SystemState}
    {root : VSpaceRoot} {a : SeLe4n.ASID}
    (h : asidPoolAssignChecks pool rootId st = .ok (root, a)) :
    st.objects[rootId]? = some (.vspaceRoot root) ∧ root.asid = SeLe4n.ASID.invalid ∧
      asidPoolTaken st (asidPoolBaseOf st pool) = true ∧
      asidPoolFreeAsid? st (asidPoolBaseOf st pool) = some a ∧
      asidPoolNamedAt st (asidPoolBaseOf st pool) pool = true := by
  unfold asidPoolAssignChecks at h
  split at h
  · rename_i r hR
    by_cases hV : r.asid ≠ SeLe4n.ASID.invalid
    · rw [if_pos hV] at h; cases h
    · rw [if_neg hV] at h
      cases hT : asidPoolTaken st (asidPoolBaseOf st pool)
      · simp only [hT, Bool.not_false, ↓reduceIte] at h; cases h
      · simp only [hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hN : asidPoolNamedAt st (asidPoolBaseOf st pool) pool
        · simp only [hN, Bool.not_false, ↓reduceIte] at h; cases h
        · simp only [hN, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hF : asidPoolFreeAsid? st (asidPoolBaseOf st pool) with
          | none => rw [hF] at h; cases h
          | some a' =>
            rw [hF] at h
            cases h
            exact ⟨(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR, Classical.not_not.mp hV,
              rfl, rfl, rfl⟩
  · cases h

/-- **The assign's binding**: ASID `a`'s entry in its pool object written with
the root at `rootId`, out of line, so the state is handed over and the pool's
array written in place (`SystemState.withAsidEntry`, seL4's
`performASIDPoolInvocation` write of the pool's entry). -/
@[noinline] def withAsidBound (st : SystemState) (a : SeLe4n.ASID) (rootId : SeLe4n.ObjId) :
    SystemState :=
  st.withAsidEntry a (asidEntryWord rootId)

/-- **The ASIDs bound after the binding**: `a` to the root, when its pool is
there and it is not `ASID.invalid`, and every other ASID as before. -/
theorem withAsidBound_asidLookup_self {st : SystemState} {a : SeLe4n.ASID}
    {rootId : SeLe4n.ObjId} (hV : a ≠ SeLe4n.ASID.invalid)
    (hT : asidPoolTaken st a.poolSlot = true) :
    (withAsidBound st a rootId).asidLookup a = some rootId := by
  unfold withAsidBound
  rw [SystemState.withAsidEntry_asidLookup_self _ hV (by rw [← asidPoolTaken_eq]; exact hT),
    asidEntryRoot?_word]

theorem withAsidBound_asidLookup_ne {st : SystemState} {a b : SeLe4n.ASID}
    {rootId : SeLe4n.ObjId} (hNe : b ≠ a) :
    (withAsidBound st a rootId).asidLookup b = st.asidLookup b :=
  SystemState.withAsidEntry_asidLookup_ne _ hNe

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **`ARM_ASIDPool_Assign`**: seL4's checks (`asidPoolAssignChecks`), then the
pool's first free entry bound to the root and the root stored under that ASID.
WS-SX SX53.2 part 4: the binding is the pool entry's write (`withAsidBound`), as
seL4's `performASIDPoolInvocation` writes `poolPtr->array[asid & mask]`, and the
store binds nothing; the compiled form writes both in place
(`asidPoolAssign_eq_impl`). -/
def asidPoolAssign (pool : SeLe4n.ObjId) (rootId : SeLe4n.ObjId) : Kernel Unit := fun st =>
  match asidPoolAssignChecks pool rootId st with
  | .error e => .error e
  | .ok (root, a) =>
    storeObject rootId (.vspaceRoot { root with asid := a }) (withAsidBound st a rootId)

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **The assign as compiled**: the entry bound out of line over the state it is
handed (`withAsidBound`), then the root's ASID written in its slot
(`storeVSpaceRootWith`, a `modifyObject`), so neither the pool table, the pool's
array, the object table nor the root is copied. -/
def asidPoolAssignImpl (pool : SeLe4n.ObjId) (rootId : SeLe4n.ObjId) : Kernel Unit := fun st =>
  match asidPoolAssignChecks pool rootId st with
  | .error e => .error e
  | .ok (_, a) =>
    .ok ((), (withAsidBound st a rootId).storeVSpaceRootWith rootId (fun r => { r with asid := a }))

/-- **What the checks' success says of the root**, restated for the bound state:
the binding writes a pool object alone, so every other object reads as it did. -/
theorem withAsidBound_objects_of_kind {st : SystemState} (a : SeLe4n.ASID) (rootId : SeLe4n.ObjId)
    {k : SeLe4n.ObjId} {o : KernelObject} (h : st.objects[k]? = some o)
    (hK : o.objectType ≠ .asidPool := by simp [KernelObject.objectType]) :
    (withAsidBound st a rootId).objects[k]? = some o :=
  SystemState.withAsidEntry_objects_of_kind a _ h hK

@[csimp] theorem asidPoolAssign_eq_impl : @asidPoolAssign = @asidPoolAssignImpl := by
  funext pool rootId st
  unfold asidPoolAssign asidPoolAssignImpl
  cases hC : asidPoolAssignChecks pool rootId st with
  | error e => rfl
  | ok p =>
    obtain ⟨root, a⟩ := p
    obtain ⟨hObj, -⟩ := asidPoolAssignChecks_ok hC
    exact SystemState.storeObject_vspaceRoot_eq_storeVSpaceRootWith
      (st := withAsidBound st a rootId) (withAsidBound_objects_of_kind a rootId hObj)
      (fun r => { r with asid := a })

/-- **The first free entry's index, as a word**: entries `i`, `i + 1`, … of
pool `slot`, `n` of them; `asidPoolSize` when none is free.  A word, not an
`Option`, so the assign's admission and its write read the ASID without
building a cell (`asidPoolFreeAsid?_eq_index`). -/
def asidPoolFreeIndexLoop (st : SystemState) (slot : Nat) : Nat → Nat → Nat
  | _, 0 => asidPoolSize
  | i, n + 1 =>
    if asidFreeToAssign st (asidPoolEntry slot i) then i
    else asidPoolFreeIndexLoop st slot (i + 1) n

/-- The scan's answer is the entry at the index loop's word, when it is in the
pool. -/
theorem asidPoolFreeAsidLoop_eq_index (st : SystemState) (slot : Nat) :
    ∀ (n i : Nat), i + n ≤ asidPoolSize →
      asidPoolFreeAsidLoop st slot i n =
        if asidPoolFreeIndexLoop st slot i n < asidPoolSize then
          some (asidPoolEntry slot (asidPoolFreeIndexLoop st slot i n))
        else none
  | 0, _, _ => by simp [asidPoolFreeAsidLoop, asidPoolFreeIndexLoop]
  | n + 1, i, h => by
    simp only [asidPoolFreeAsidLoop, asidPoolFreeIndexLoop]
    by_cases hF : asidFreeToAssign st (asidPoolEntry slot i) = true
    · simp only [hF, ↓reduceIte]
      rw [if_pos (by omega)]
    · simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact asidPoolFreeAsidLoop_eq_index st slot n (i + 1) (by omega)

/-- **The first free entry's index of pool `slot`** over the whole pool. -/
def asidPoolFreeIndex (st : SystemState) (slot : Nat) : Nat :=
  asidPoolFreeIndexLoop st slot 0 asidPoolSize

/-- **The first free entry is the entry at the index**, when the index is in
the pool, and there is none otherwise. -/
theorem asidPoolFreeAsid?_eq_index (st : SystemState) (slot : Nat) :
    asidPoolFreeAsid? st slot =
      if asidPoolFreeIndex st slot < asidPoolSize then
        some (asidPoolEntry slot (asidPoolFreeIndex st slot))
      else none := by
  rw [asidPoolFreeAsid?_eq_loop]
  exact asidPoolFreeAsidLoop_eq_index st slot _ 0 (by omega)

/-- **The assign's checks, as a word**: they pass (`asidPoolAssignChecks_of_admitted`),
read in place before any write, so a refusal hands back the state it was given
and a success writes a state the arm no longer holds. -/
@[inline] def asidPoolAssignAdmitted (pool : SeLe4n.ObjId) (rootId : SeLe4n.ObjId)
    (st : SystemState) : Bool :=
  (match st.getVSpaceRoot? rootId with
   | some root => decide (root.asid = SeLe4n.ASID.invalid)
   | none => false) &&
  asidPoolTaken st (asidPoolBaseOf st pool) && asidPoolNamedAt st (asidPoolBaseOf st pool) pool &&
  decide (asidPoolFreeIndex st (asidPoolBaseOf st pool) < asidPoolSize)

/-- **The admitted assign's writes**: the pool's first free entry bound to the
root and the root's ASID written, each in place (`asidPoolAssign_of_admitted`). -/
def asidPoolAssignPerform (pool : SeLe4n.ObjId) (rootId : SeLe4n.ObjId) (st : SystemState) :
    SystemState :=
  let a := asidPoolEntry (asidPoolBaseOf st pool) (asidPoolFreeIndex st (asidPoolBaseOf st pool))
  (withAsidBound st a rootId).storeVSpaceRootWith rootId (fun r => { r with asid := a })

/-- **Admitted checks pass**, answering the pool's first free entry. -/
theorem asidPoolAssignChecks_of_admitted {pool : SeLe4n.ObjId} {rootId : SeLe4n.ObjId}
    {st : SystemState} (h : asidPoolAssignAdmitted pool rootId st = true) :
    ∃ root, asidPoolAssignChecks pool rootId st =
      .ok (root, asidPoolEntry (asidPoolBaseOf st pool)
        (asidPoolFreeIndex st (asidPoolBaseOf st pool))) := by
  unfold asidPoolAssignAdmitted at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hR, hT⟩, hN⟩, hI⟩ := h
  unfold asidPoolAssignChecks
  split at hR
  · next root hRoot =>
    have hRa : root.asid = SeLe4n.ASID.invalid := of_decide_eq_true hR
    refine ⟨root, ?_⟩
    simp only [hRa, ne_eq, not_true_eq_false, ↓reduceIte, hT, hN, Bool.not_true, Bool.false_eq_true,
      asidPoolFreeAsid?_eq_index, hI]
  · cases hR

/-- **Checks that pass are admitted**: the converse of
`asidPoolAssignChecks_of_admitted`, so a refusal the admission reads is one the
checks answer. -/
theorem asidPoolAssignAdmitted_of_checks {pool : SeLe4n.ObjId} {rootId : SeLe4n.ObjId}
    {st : SystemState} {p : VSpaceRoot × SeLe4n.ASID}
    (h : asidPoolAssignChecks pool rootId st = .ok p) :
    asidPoolAssignAdmitted pool rootId st = true := by
  obtain ⟨root, a⟩ := p
  obtain ⟨hObj, hV, hT, hF, hN⟩ := asidPoolAssignChecks_ok h
  unfold asidPoolAssignAdmitted
  rw [(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).2 hObj, hT, hN]
  rw [asidPoolFreeAsid?_eq_index] at hF
  by_cases hI : asidPoolFreeIndex st (asidPoolBaseOf st pool) < asidPoolSize
  · simp [hV, hI]
  · rw [if_neg hI] at hF; cases hF

/-- **An admitted assign is its writes.** -/
theorem asidPoolAssign_of_admitted {pool : SeLe4n.ObjId} {rootId : SeLe4n.ObjId} {st : SystemState}
    (h : asidPoolAssignAdmitted pool rootId st = true) :
    asidPoolAssign pool rootId st = .ok ((), asidPoolAssignPerform pool rootId st) := by
  obtain ⟨root, hC⟩ := asidPoolAssignChecks_of_admitted h
  rw [asidPoolAssign_eq_impl]
  unfold asidPoolAssignImpl asidPoolAssignPerform
  rw [hC]

/-- **What a successful assign consists of**: the checks' root and ASID, and
the root's store under the ASID over the state with the ASID bound. -/
theorem asidPoolAssign_ok {pool : SeLe4n.ObjId} {rootId : SeLe4n.ObjId} {st st' : SystemState}
    (h : asidPoolAssign pool rootId st = .ok ((), st')) :
    ∃ (root : VSpaceRoot) (a : SeLe4n.ASID),
      asidPoolAssignChecks pool rootId st = .ok (root, a) ∧
      storeObject rootId (.vspaceRoot { root with asid := a }) (withAsidBound st a rootId) =
        .ok ((), st') := by
  unfold asidPoolAssign at h
  cases hC : asidPoolAssignChecks pool rootId st with
  | error e => rw [hC] at h; cases h
  | ok p =>
    obtain ⟨root, a⟩ := p
    rw [hC] at h
    exact ⟨root, a, rfl, h⟩

/-- **The assign's bindings**: the ASID bound to the root, every other ASID as
before. -/
theorem asidPoolAssign_asidLookup {pool : SeLe4n.ObjId} {rootId : SeLe4n.ObjId} {st st' : SystemState}
    {root : VSpaceRoot} {a : SeLe4n.ASID} (hInv : st.objects.invExt)
    (hC : asidPoolAssignChecks pool rootId st = .ok (root, a))
    (hS : storeObject rootId (.vspaceRoot { root with asid := a }) (withAsidBound st a rootId) =
      .ok ((), st')) :
    st'.asidLookup a = some rootId ∧ ∀ b, b ≠ a → st'.asidLookup b = st.asidLookup b := by
  obtain ⟨hObj, -, hTaken, hFree, -⟩ := asidPoolAssignChecks_ok hC
  obtain ⟨hValid, -, hSlot⟩ := asidPoolFreeAsid?_spec hFree
  rw [storeObject_asidLookup hS (SystemState.withAsidEntry_objects_invExt _ _ hInv)
    (SystemState.asidPoolAt?_of_kind (withAsidBound_objects_of_kind a rootId hObj))]
  exact ⟨withAsidBound_asidLookup_self hValid (hSlot ▸ hTaken),
    fun b hb => withAsidBound_asidLookup_ne hb⟩

/-- **The assign rewrites one pool over a pool and one address space over an
address space**; every other object is as it was. -/
theorem asidPoolAssign_addressSpaceOnlyWrite {pool : SeLe4n.ObjId} {rootId : SeLe4n.ObjId}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : asidPoolAssign pool rootId st = .ok ((), st')) :
    addressSpaceOnlyWrite st st' ∧ st'.objects.invExt := by
  obtain ⟨root, a, hC, hS⟩ := asidPoolAssign_ok h
  obtain ⟨hObj, -, -, -, -⟩ := asidPoolAssignChecks_ok hC
  have hI : (withAsidBound st a rootId).objects.invExt :=
    SystemState.withAsidEntry_objects_invExt _ _ hInv
  refine ⟨fun oid => ?_, storeObject_preserves_objects_invExt _ _ _ _ hI hS⟩
  by_cases hk : oid = rootId
  · subst hk
    exact Or.inr (Or.inl ⟨⟨root, hObj⟩,
      ⟨_, storeObject_objects_eq (withAsidBound st a oid) st' _ _ hI hS⟩⟩)
  · rw [storeObject_objects_ne (withAsidBound st a rootId) st' rootId oid _ hk hI hS]
    rcases SystemState.withAsidEntry_objects st a (asidEntryWord rootId) oid with e | hp
    · exact Or.inl e
    · exact Or.inr (Or.inr hp)
