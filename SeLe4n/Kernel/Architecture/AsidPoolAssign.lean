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
`targetSlotOccupied`).  seL4 also refuses a pool capability whose pool is not
the table's (`seL4_InvalidCapability 0`); a pool is named by its slot here, so
the table's pool for the slot is the capability's and that check has nothing
to refuse.

The assign is the store of the root under the ASID: `storeObject` binds the
ASID to the root in the ASID table, as seL4's `performASIDPoolInvocation`
writes the pool's entry, and a root of `ASID.invalid` held no entry to unbind.
The root keeps its translations: a root no ASID names records no mapping epoch
and installs no table (`asidTableConsistent`), so its mappings are none a
capability made, and none of its tables leaves the address space unrecorded.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- The root an assign names as extra capability 0: its argument capability
`0` (seL4's `decodeARMMMUInvocation` answers a root capability that is no
VSpace root's, or whose root already has an ASID, `invalidCapNumber = 1`). -/
def asidPoolAssignRootCapNumber : UInt64 := 1

/-- **Whether slot `slot` of the pool table is taken**: a slot past the table's
end is no pool's. -/
def asidPoolTaken (st : SystemState) (slot : Nat) : Bool :=
  if h : slot < asidPoolCount then st.asidPools.get ⟨slot, h⟩ else false

/-- A slot is taken or not by the pool table alone. -/
theorem asidPoolTaken_of_pools_eq {st st' : SystemState} (h : st'.asidPools = st.asidPools)
    (slot : Nat) : asidPoolTaken st' slot = asidPoolTaken st slot := by
  unfold asidPoolTaken; rw [h]

/-- WS-SX SX53.2 part 4: **the ASID pools are well formed** — every ASID the
table binds lies in the pool of a taken slot of the pool table, and ASID 0
(`ASID.invalid`) is bound to no root.  The kernel's own boot root
(`SystemState.globalVSpaceRoot`) holds ASID 0 and stands in no table entry,
and a carved root holds ASID 0 until an `ASIDPool_Assign` binds it an entry of
a taken pool, so every ASID the table binds is one a pool gave.  The started
boot establishes it and every kernel entry carries it (a conjunct of
`kernelRecordsSound`). -/
def asidPoolsWellFormed (st : SystemState) : Prop :=
  (∀ (a : SeLe4n.ASID) (oid : SeLe4n.ObjId), st.asidTable[a]? = some oid →
    asidPoolTaken st a.poolSlot = true) ∧
  st.asidTable[SeLe4n.ASID.invalid]? = none

namespace asidPoolsWellFormed

/-- **A step whose table binds only what the table bound, over the same pool
table, keeps the pools well formed** — a frame, or an unbind. -/
theorem of_bindings_sub {st st' : SystemState} (h : asidPoolsWellFormed st)
    (hSub : ∀ (a : SeLe4n.ASID) (oid : SeLe4n.ObjId), st'.asidTable[a]? = some oid →
      st.asidTable[a]? = some oid)
    (hP : st'.asidPools = st.asidPools) : asidPoolsWellFormed st' := by
  refine ⟨fun a oid hB => ?_, ?_⟩
  · rw [asidPoolTaken_of_pools_eq hP]; exact h.1 a oid (hSub a oid hB)
  · cases hZ : st'.asidTable[SeLe4n.ASID.invalid]? with
    | none => rfl
    | some o => have := hSub _ _ hZ; rw [h.2] at this; cases this

/-- **A step that keeps the ASID table and the pool table keeps the pools well
formed.** -/
theorem of_eq {st st' : SystemState} (h : asidPoolsWellFormed st)
    (hT : st'.asidTable = st.asidTable) (hP : st'.asidPools = st.asidPools) :
    asidPoolsWellFormed st' :=
  h.of_bindings_sub (fun a o hB => by rw [← hT]; exact hB) hP

/-- **A step whose every root was a root before, with its ASID, keeps the pools
well formed** when the ASID table is consistent on both sides: every binding
after names a root holding that ASID, which held it before, so the ASID was
bound before — a teardown, a retire, or a frame over the roots. -/
theorem of_roots {st st' : SystemState} (h : asidPoolsWellFormed st)
    (hC : asidTableConsistent st) (hC' : asidTableConsistent st')
    (hR : ∀ (oid : SeLe4n.ObjId) (r' : VSpaceRoot),
      st'.objects[oid]? = some (KernelObject.vspaceRoot r') →
      ∃ r, st.objects[oid]? = some (KernelObject.vspaceRoot r) ∧ r'.asid = r.asid)
    (hP : st'.asidPools = st.asidPools) : asidPoolsWellFormed st' := by
  refine ⟨fun a oid hB => ?_, hC'.2.2.1⟩
  rw [asidPoolTaken_of_pools_eq hP]
  obtain ⟨r', hO', hA'⟩ := hC'.1 a oid hB
  obtain ⟨r, hO, hA⟩ := hR oid r' hO'
  have hV : r.asid ≠ SeLe4n.ASID.invalid := fun hI => by
    have hAI : a = SeLe4n.ASID.invalid := by rw [← hA', hA, hI]
    rw [hAI, hC'.2.2.1] at hB; cases hB
  have := hC.2.1 oid r hO hV
  rw [← hA, hA'] at this
  exact h.1 a oid this

/-- **A step between well-formed states that only shrinks the roots, over the
same pool table, keeps the pools well formed** — a teardown or a retire. -/
theorem of_shrink {st st' : SystemState} (h : asidPoolsWellFormed st)
    (hW : teardownWellFormed st) (hW' : teardownWellFormed st')
    (hS : vspaceRootsShrink st st') (hP : st'.asidPools = st.asidPools) :
    asidPoolsWellFormed st' :=
  h.of_roots hW.2.2.2.2.1 hW'.2.2.2.2.1
    (fun oid r' hO => let ⟨r, hr, hA, _⟩ := hS oid r' hO; ⟨r, hr, hA⟩) hP

end asidPoolsWellFormed

/-- **The `i`th entry of pool `slot`**: the ASID `slot * asidPoolSize + i`. -/
def asidPoolEntry (slot i : Nat) : SeLe4n.ASID :=
  SeLe4n.ASID.ofNat (slot * asidPoolSize + i)

/-- **Whether an ASID is free to assign**: not `ASID.invalid` (seL4 skips the
first entry of the pool at `0`) and bound to no root. -/
def asidFreeToAssign (st : SystemState) (a : SeLe4n.ASID) : Bool :=
  decide (a ≠ SeLe4n.ASID.invalid) && (st.asidTable[a]?).isNone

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
    a ≠ SeLe4n.ASID.invalid ∧ st.asidTable[a]? = none ∧ a.poolSlot = slot := by
  obtain ⟨i, hi, hf⟩ := List.exists_of_findSome?_eq_some h
  have hLt : i < asidPoolSize := List.mem_range.mp hi
  by_cases hF : asidFreeToAssign st (asidPoolEntry slot i) = true
  · rw [if_pos hF] at hf
    cases hf
    unfold asidFreeToAssign at hF
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hF
    refine ⟨hF.1, hF.2, ?_⟩
    unfold SeLe4n.ASID.poolSlot asidPoolEntry SeLe4n.ASID.ofNat
    have hPos : 0 < asidPoolSize := by decide
    simp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hPos, Nat.div_eq_of_lt hLt, Nat.zero_add]
  · rw [if_neg hF] at hf
    cases hf

/-- **seL4's checks of an assign, in its order**, answering the root and the
ASID it is given: the root capability names a VSpace root with no ASID
(`invalidCapability 1` otherwise), the pool's slot is taken (`failedLookup`,
`invalidRoot`, otherwise), and the pool has a free entry (`targetSlotOccupied`,
seL4's `DeleteFirst`, otherwise).  It reads the state and writes nothing. -/
@[inline] def asidPoolAssignChecks (slot : Nat) (rootId : SeLe4n.ObjId) (st : SystemState) :
    Except KernelError (VSpaceRoot × SeLe4n.ASID) :=
  match st.getVSpaceRoot? rootId with
  | some root =>
    if root.asid ≠ SeLe4n.ASID.invalid then .error (.invalidCapability asidPoolAssignRootCapNumber)
    else if !asidPoolTaken st slot then .error (.failedLookup false .invalidRoot)
    else match asidPoolFreeAsid? st slot with
      | none => .error .targetSlotOccupied
      | some a => .ok (root, a)
  | none => .error (.invalidCapability asidPoolAssignRootCapNumber)

/-- **What the checks answer**: the root is the object at the id, it has no
ASID, the pool's slot is taken, and the ASID is the pool's first free entry. -/
theorem asidPoolAssignChecks_ok {slot : Nat} {rootId : SeLe4n.ObjId} {st : SystemState}
    {root : VSpaceRoot} {a : SeLe4n.ASID}
    (h : asidPoolAssignChecks slot rootId st = .ok (root, a)) :
    st.objects[rootId]? = some (.vspaceRoot root) ∧ root.asid = SeLe4n.ASID.invalid ∧
      asidPoolTaken st slot = true ∧ asidPoolFreeAsid? st slot = some a := by
  unfold asidPoolAssignChecks at h
  split at h
  · rename_i r hR
    by_cases hV : r.asid ≠ SeLe4n.ASID.invalid
    · rw [if_pos hV] at h; cases h
    · rw [if_neg hV] at h
      cases hT : asidPoolTaken st slot
      · simp only [hT, Bool.not_false, ↓reduceIte] at h; cases h
      · simp only [hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hF : asidPoolFreeAsid? st slot with
        | none => rw [hF] at h; cases h
        | some a' =>
          rw [hF] at h
          cases h
          exact ⟨(SystemState.getVSpaceRoot?_eq_some_iff _ _ _).1 hR, Classical.not_not.mp hV, rfl, rfl⟩
  · cases h

/-- **`ARM_ASIDPool_Assign`**: seL4's checks (`asidPoolAssignChecks`), then the
root stored under the pool's first free ASID, which binds it there. -/
def asidPoolAssign (slot : Nat) (rootId : SeLe4n.ObjId) : Kernel Unit := fun st =>
  match asidPoolAssignChecks slot rootId st with
  | .error e => .error e
  | .ok (root, a) => storeObject rootId (.vspaceRoot { root with asid := a }) st

/-- **What a successful assign consists of**: the checks' root and ASID, and
the root's store under the ASID. -/
theorem asidPoolAssign_ok {slot : Nat} {rootId : SeLe4n.ObjId} {st st' : SystemState}
    (h : asidPoolAssign slot rootId st = .ok ((), st')) :
    ∃ (root : VSpaceRoot) (a : SeLe4n.ASID),
      asidPoolAssignChecks slot rootId st = .ok (root, a) ∧
      storeObject rootId (.vspaceRoot { root with asid := a }) st = .ok ((), st') := by
  unfold asidPoolAssign at h
  cases hC : asidPoolAssignChecks slot rootId st with
  | error e => rw [hC] at h; cases h
  | ok p =>
    obtain ⟨root, a⟩ := p
    rw [hC] at h
    exact ⟨root, a, rfl, h⟩

/-- **The assign's ASID table**: the table with the ASID bound to the root. -/
theorem asidPoolAssign_store_asidTable {st st' : SystemState} {rootId : SeLe4n.ObjId}
    {root : VSpaceRoot} {a : SeLe4n.ASID}
    (hObj : st.objects[rootId]? = some (.vspaceRoot root))
    (hInv : root.asid = SeLe4n.ASID.invalid) (hValid : a ≠ SeLe4n.ASID.invalid)
    (hS : storeObject rootId (.vspaceRoot { root with asid := a }) st = .ok ((), st')) :
    st'.asidTable = st.asidTable.insert a rootId := by
  unfold storeObject at hS; cases hS
  have hk : storeKeepsAsid st rootId (.vspaceRoot { root with asid := a }) = false := by
    simp only [storeKeepsAsid, hObj, hInv, Bool.and_eq_false_iff]
    left
    simp only [beq_eq_false_iff_ne]
    exact fun h => hValid h.symm
  simp only [hk, hObj, hInv, Bool.false_eq_true, ↓reduceIte, asidTableUnbind_invalid]
  exact asidTableBind_of_ne rootId hValid

/-- WS-SX SX53.2 part 4: **an assign keeps the pools well formed**: the one
ASID it binds is an entry of the pool it names, whose slot its checks found
taken, and is not `ASID.invalid`; every other entry of the table, and the pool
table, are as they were. -/
theorem asidPoolAssign_preserves_asidPoolsWellFormed {slot : Nat} {rootId : SeLe4n.ObjId}
    {st st' : SystemState} (hW : asidPoolsWellFormed st) (hAK : st.asidTable.invExtK)
    (h : asidPoolAssign slot rootId st = .ok ((), st')) : asidPoolsWellFormed st' := by
  obtain ⟨root, a, hC, hS⟩ := asidPoolAssign_ok h
  obtain ⟨hObj, hUn, hTaken, hFree⟩ := asidPoolAssignChecks_ok hC
  obtain ⟨hValid, -, hSlot⟩ := asidPoolFreeAsid?_spec hFree
  have hA := asidPoolAssign_store_asidTable hObj hUn hValid hS
  have hP := storeObject_asidPools hS
  have hNe : ∀ b : SeLe4n.ASID, b ≠ a → st'.asidTable[b]? = st.asidTable[b]? := fun b hb => by
    rw [hA]; simp only [RHTable_getElem?_eq_get?]
    exact RobinHood.RHTable.get_after_insert_ne _ _ _ _ (fun e => hb (eq_of_beq e).symm) hAK.1
  refine ⟨fun b o hB => ?_, ?_⟩
  · rw [asidPoolTaken_of_pools_eq hP]
    by_cases hb : b = a
    · subst hb; rw [hSlot]; exact hTaken
    · rw [hNe b hb] at hB; exact hW.1 b o hB
  · rw [hNe _ (fun e => hValid e.symm)]; exact hW.2
