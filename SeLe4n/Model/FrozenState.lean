-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.IntermediateState
import SeLe4n.Kernel.RadixTree.Bridge
import SeLe4n.Kernel.Scheduler.RunQueueThreadLinks
import SeLe4n.Kernel.SchedContext.ReleaseLinks

/-!
# Q5: FrozenSystemState + Freeze

Defines the frozen execution-phase state representation and the `freeze`
function that converts a builder-phase `IntermediateState` into a
`FrozenSystemState` with dense arrays and pre-computed indices.

## Design

The two-phase boot model separates state construction (builder phase) from
runtime execution (frozen phase):

1. **Builder phase** (Q3): `IntermediateState` wraps `SystemState` with
   invariant witnesses. Builder operations (`Builder.*`) preserve proofs.

2. **Freeze phase** (Q5, this file): `freeze` converts `IntermediateState`
   to `FrozenSystemState`. Each `RHTable` becomes a `FrozenMap` (dense
   array + pre-computed index). CNode slots become `CNodeRadix` (flat
   radix array from Q4). The freeze is a one-time, pure transformation.

3. **Execution phase** (Q7, future): Kernel transitions operate on
   `FrozenSystemState` using O(1) array lookups.

## Architecture

- `FrozenMap κ ν`: dense value array + RHTable index mapping keys to
  array positions. Runtime lookup = one hash (in indexMap) + one array
  access. The index is built once at freeze time.

- `FrozenSet κ`: unit-valued `FrozenMap` for membership-only checks.

- `FrozenKernelObject`: per-object frozen representation. CNode uses
  `CNodeRadix` (zero-hash O(1) via bit extraction). VSpaceRoot uses
  `FrozenMap`. Other objects (TCB, Endpoint, etc.) are unchanged.

- `FrozenSystemState`: mirrors `SystemState` field-by-field with
  `FrozenMap` replacing `RHTable` for all map fields.

## Q5 Sub-phases

- **Q5-A**: `FrozenMap`, `FrozenSet` types and operations
- **Q5-B**: `FrozenKernelObject`, `FrozenSchedulerState`, `FrozenSystemState`
- **Q5-C**: `freezeMap`, `freezeObject`, `freeze` functions
-/

namespace SeLe4n.Model

open SeLe4n.Kernel.RobinHood
open SeLe4n.Kernel.Concurrency (bootCoreId numCores)
open SeLe4n.Kernel.RadixTree

-- ============================================================================
-- Q5-A: FrozenMap and FrozenSet Types
-- ============================================================================

/-- Q5-A: A frozen key-value store: dense value array + pre-computed key-to-index
mapping. Built once at freeze time from an `RHTable`.

- `data`: contiguous array of values, indexed by position
- `indexMap`: maps each key to its position in `data`

Safety: `get?` performs a bounds check on the retrieved index, ensuring
memory safety without carrying proof fields in the structure. Structural
properties (all indices in-bounds, injection) are proven as separate
theorems about the `freezeMap` constructor. -/
structure FrozenMap (κ : Type) (ν : Type) [BEq κ] [Hashable κ] [LawfulBEq κ] where
  data     : Array ν
  indexMap  : RHTable κ Nat

/-- Q5-A: Runtime lookup in a frozen map: index lookup + bounds-checked array
access. One hash computation (in `indexMap.get?`) + one O(1) array access.
Returns `none` if the key is not in the map or if the index is out of
bounds (the latter cannot happen for well-constructed frozen maps). -/
@[inline] def FrozenMap.get? [BEq κ] [Hashable κ] [LawfulBEq κ] (fm : FrozenMap κ ν) (k : κ) : Option ν :=
  match fm.indexMap.get? k with
  | none => none
  | some idx =>
    if h : idx < fm.data.size then some fm.data[idx]
    else none

/-- Q5-A: Runtime mutation: in-place array update at an existing index.
Returns `none` if the key has no index (key not in frozen map).
Does NOT add new keys — use `FrozenMap.insert` when the caller must be able to
create one, as a run-queue enqueue must. -/
def FrozenMap.set [BEq κ] [Hashable κ] [LawfulBEq κ] (fm : FrozenMap κ ν) (k : κ) (v : ν)
    : Option (FrozenMap κ ν) :=
  match fm.indexMap.get? k with
  | none => none
  | some idx =>
    if h : idx < fm.data.size then
      some { data := fm.data.set (⟨idx, h⟩ : Fin fm.data.size) v, indexMap := fm.indexMap }
    else none

/-- **Runtime insertion** (PR #873 round 17): set the key, appending it when it
is absent.

`set` refuses an absent key, and a frozen operation that needed a new key had no
choice but to fail: `frozenEnsureRunnable` answered `.illegalState` when the
snapshot held no bucket at the woken thread's priority, while the live
`ensureRunnable` creates one through `RunQueue.insert`.  A model that refuses a
transition the kernel performs is not a conservative model, it is a wrong one.

The fixed key set was a property of `set`, not of the representation: `data` is
an `Array` and `indexMap` an `RHTable`, both of which grow.  Appending preserves
well-formedness because every index already stored stays below the old size,
which is below the new one — see `insert_preserves_wellFormed`.

The append branch also covers a key whose stored index is out of range (which
`wellFormed` excludes, and which `get?` would answer `none` for): re-pointing it
at a fresh valid slot repairs the map rather than propagating the stale index. -/
def FrozenMap.insert [BEq κ] [Hashable κ] [LawfulBEq κ] (fm : FrozenMap κ ν) (k : κ) (v : ν)
    : FrozenMap κ ν :=
  match fm.set k v with
  | some fm' => fm'
  | none => { data := fm.data.push v, indexMap := fm.indexMap.insert k fm.data.size }

/-- Q5-A: Number of entries in a frozen map. -/
@[inline] def FrozenMap.size [BEq κ] [Hashable κ] [LawfulBEq κ] (fm : FrozenMap κ ν) : Nat :=
  fm.data.size

/-- Q5-A: Check if a key exists in a frozen map. -/
@[inline] def FrozenMap.contains [BEq κ] [Hashable κ] [LawfulBEq κ] (fm : FrozenMap κ ν) (k : κ) : Bool :=
  (fm.indexMap.get? k).isSome

/-- Q5-A: Fold over all key-value pairs in a frozen map. Uses the index map
to iterate keys and resolves each to its data array slot. -/
def FrozenMap.fold [BEq κ] [Hashable κ] [LawfulBEq κ] (fm : FrozenMap κ ν) (init : γ)
    (f : γ → κ → ν → γ) : γ :=
  fm.indexMap.fold init (fun acc k idx =>
    if h : idx < fm.data.size then f acc k fm.data[idx]
    else acc)

/-- Q5-A: A frozen set: membership-only via FrozenMap's index.
Defined as a unit-valued FrozenMap. -/
def FrozenSet (κ : Type) [BEq κ] [Hashable κ] [LawfulBEq κ] := FrozenMap κ Unit

-- ============================================================================
-- Q5-A Proofs
-- ============================================================================

/-- Q5-A: `get?` returns `none` for keys not in the index map. -/
theorem FrozenMap.get?_none [BEq κ] [Hashable κ] [LawfulBEq κ]
    (fm : FrozenMap κ ν) (k : κ) (h : fm.indexMap.get? k = none) :
    fm.get? k = none := by
  unfold FrozenMap.get?
  split
  · rfl
  · rename_i idx hGet; rw [h] at hGet; cases hGet

/-- AK7-H (F-M06 / MEDIUM): A `FrozenMap` is well-formed when every index
stored in `indexMap` is within the bounds of `data`.

`FrozenMap.get?` already performs a dynamic bounds check, so
well-formedness is a liveness/observational property rather than a memory
safety property — its purpose is to certify that `get?` never silently
returns `none` for a key that the caller believes is present. -/
def FrozenMap.wellFormed [BEq κ] [Hashable κ] [LawfulBEq κ] (fm : FrozenMap κ ν) : Prop :=
  ∀ k idx, fm.indexMap.get? k = some idx → idx < fm.data.size

/-- AK7-H: Well-formedness implies that a resolved index witnesses an
in-range array slot, so `get?` necessarily succeeds. -/
theorem FrozenMap.get?_some_of_wellFormed [BEq κ] [Hashable κ] [LawfulBEq κ]
    (fm : FrozenMap κ ν) (hWF : fm.wellFormed)
    (k : κ) (idx : Nat) (hIdx : fm.indexMap.get? k = some idx) :
    ∃ v, fm.get? k = some v := by
  have hBound : idx < fm.data.size := hWF k idx hIdx
  refine ⟨fm.data[idx], ?_⟩
  unfold FrozenMap.get?
  rw [hIdx]; simp [hBound]

/-- Q5-A: `set` returns `none` for keys not in the frozen map. -/
theorem FrozenMap.set_none [BEq κ] [Hashable κ] [LawfulBEq κ]
    (fm : FrozenMap κ ν) (k : κ) (v : ν) (h : fm.indexMap.get? k = none) :
    fm.set k v = none := by
  unfold FrozenMap.set; simp [h]

/-- **`insert` reads back what it wrote** (PR #873 round 17).

The point of the operation: a caller that inserts a key can then find it.  This
is what makes `frozenEnsureRunnable` mean something -- a thread enqueued into a
bucket that did not exist is selectable by `frozenChooseThread`, rather than
`.ready` and permanently invisible. -/
theorem FrozenMap.insert_get?_self [BEq κ] [Hashable κ] [LawfulBEq κ]
    (fm : FrozenMap κ ν) (k : κ) (v : ν) (hExt : fm.indexMap.invExt) :
    (fm.insert k v).get? k = some v := by
  unfold FrozenMap.insert
  cases hSet : fm.set k v with
  | some fm' =>
    simp only []
    unfold FrozenMap.set at hSet
    split at hSet
    · cases hSet
    · rename_i idx hIdx
      split at hSet
      · rename_i hLt
        cases hSet
        unfold FrozenMap.get?
        simp [hIdx, Array.size_set, hLt]
      · cases hSet
  | none =>
    simp only []
    unfold FrozenMap.get?
    rw [fm.indexMap.get_after_insert_eq k fm.data.size hExt]
    simp [Array.size_push]

/-- **`insert` keeps every stored index in range** (PR #873 round 17).

Appending cannot invalidate an index: every one already stored is below the old
size, which is below the new one, and the single new index *is* the old size.
This is what licenses growing a frozen map at all -- the property the
representation was assumed to need a fixed key set to hold. -/
theorem FrozenMap.insert_preserves_wellFormed [BEq κ] [Hashable κ] [LawfulBEq κ]
    (fm : FrozenMap κ ν) (k : κ) (v : ν)
    (hExt : fm.indexMap.invExt) (hWF : fm.wellFormed) :
    (fm.insert k v).wellFormed := by
  unfold FrozenMap.insert
  cases hSet : fm.set k v with
  | some fm' =>
    simp only []
    unfold FrozenMap.set at hSet
    split at hSet
    · cases hSet
    · rename_i idx hIdx
      split at hSet
      · cases hSet
        intro k' idx' hGet
        simpa [Array.size_set] using hWF k' idx' hGet
      · cases hSet
  | none =>
    simp only []
    intro k' idx' hGet
    simp only [Array.size_push]
    by_cases hEq : (k == k') = true
    · have hSelf := fm.indexMap.get_after_insert_eq k fm.data.size hExt
      have hK : k = k' := eq_of_beq hEq
      subst hK
      rw [hSelf] at hGet
      cases hGet
      omega
    · rw [fm.indexMap.get_after_insert_ne k k' fm.data.size hEq hExt] at hGet
      have := hWF k' idx' hGet
      omega

-- ============================================================================
-- Q5-B: FrozenKernelObject — Per-Object Frozen Representations
-- ============================================================================

/-- Q5-B: Frozen CNode — slots backed by `CNodeRadix` (flat radix array)
instead of `RHTable`. Zero-hash O(1) lookup via bit extraction. -/
structure FrozenCNode where
  radixWidth : Nat
  slots      : CNodeRadix
  /-- WS-ZA ZA5.3 part 4 (PR #956 review): the slots' derivation links, the
      live CNode's `links` words forwarded verbatim by `freezeCNode`, so the
      frozen state keeps the tree's executable reading beside `cdt`. -/
  links      : Array Nat := #[]
  deriving Repr

/-- Q5-B: Frozen VSpaceRoot — mappings backed by `FrozenMap` instead of
`RHTable`. One hash at freeze time; runtime uses index + array access.

**Note (audit-pass-4)**: `FrozenVSpaceRoot` deliberately does NOT
`deriving Repr`.  Unlike `FrozenCNode` (whose `slots : CNodeRadix`
carries a `Repr` instance via `Q4-D`), `FrozenVSpaceRoot.mappings :
FrozenMap VAddr (PAddr × PagePermissions)` has no `Repr` instance.
Adding `deriving Repr` here causes `failed to synthesize instance of
type class Repr (FrozenMap ...)`.  If trace output of frozen VSpaces
becomes necessary, a manual `Repr FrozenVSpaceRoot` instance that
elides the `mappings` field (e.g., reporting only `asid` + mapping
count) can be added; that path is post-1.0 ergonomics work
outside SM3.A scope. -/
structure FrozenVSpaceRoot where
  asid     : SeLe4n.ASID
  mappings : FrozenMap SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions)
  /-- WS-BP BP7.1 slice 4b: the runtime root's table page, forwarded verbatim
      by `freezeVSpaceRoot`. -/
  tableBase : Option SeLe4n.PAddr := none
  /-- WS-BP BP7.1 (`v0.36.12`): the runtime root's intermediate tables,
      forwarded verbatim by `freezeVSpaceRoot`. -/
  tables : List PageTableSlot := []
  /-- PR #904 review (`v0.36.41`): the runtime root's per-address mapping
      epochs (`VSpaceRoot.mappingEpochs`), frozen by `freezeVSpaceRoot`. -/
  mappingEpochs : FrozenMap SeLe4n.VAddr Nat := ⟨#[], {}⟩

/-- WS-SM SM3.A audit-pass-5: manual `Repr FrozenVSpaceRoot` instance
that elides the `mappings` field (which has no `Repr` instance via
`FrozenMap`).

Closes the audit-pass-4 deferred Repr work without requiring a
`Repr (FrozenMap ...)` instance.  The output reports the `asid`
field verbatim and shows the `mappings` field as
`«mappings:opaque»` with a count placeholder.  This is sufficient
for trace fixtures that need to identify which VSpaceRoot is being
discussed without dumping its full mapping table.

Pattern follows the standard Lean 4 manual `Repr` style: a
single-line `Std.Format.text` constant. -/
instance : Repr FrozenVSpaceRoot where
  reprPrec v _ :=
    s!"⟨asid := {reprStr v.asid}, mappings := «opaque/FrozenMap»⟩"

/-- Q5-B: Frozen kernel object — mirrors `KernelObject` but with frozen
representations for CNode and VSpaceRoot. TCB, Endpoint, Notification,
UntypedObject, SchedContext, Reply and Frame are unchanged (they contain no
embedded hash tables). -/
inductive FrozenKernelObject where
  | tcb (t : TCB)
  | endpoint (e : Endpoint)
  | notification (n : Notification)
  | cnode (c : FrozenCNode)
  | vspaceRoot (v : FrozenVSpaceRoot)
  | untyped (u : UntypedObject)
  | schedContext (sc : SeLe4n.Kernel.SchedContext)
  | reply (r : SeLe4n.Kernel.Reply)
  | frame (f : FrameObject)
  /-- WS-BP BP7.1 (`v0.36.12`): an intermediate translation table, passed
      through verbatim. -/
  | pageTable (p : PageTableObject)
  /-- WS-SX SX53.2 part 8: an ASID pool, its slot and binding array, passed
      through verbatim. -/
  | asidPool (p : AsidPool)

/-- Q5-B: Extract the object type from a frozen kernel object. -/
def FrozenKernelObject.objectType : FrozenKernelObject → KernelObjectType
  | .tcb _ => .tcb
  | .endpoint _ => .endpoint
  | .notification _ => .notification
  | .cnode _ => .cnode
  | .vspaceRoot _ => .vspaceRoot
  | .untyped _ => .untyped
  | .schedContext _ => .schedContext
  | .reply _ => .reply
  | .frame _ => .frame
  | .pageTable _ => .pageTable
  | .asidPool _ => .asidPool

/-- Q5-B: Frozen kernel object preserves the type tag of the source object. -/
theorem FrozenKernelObject.objectType_tcb (t : TCB) :
    (FrozenKernelObject.tcb t).objectType = .tcb := rfl
theorem FrozenKernelObject.objectType_endpoint (e : Endpoint) :
    (FrozenKernelObject.endpoint e).objectType = .endpoint := rfl
theorem FrozenKernelObject.objectType_notification (n : Notification) :
    (FrozenKernelObject.notification n).objectType = .notification := rfl
theorem FrozenKernelObject.objectType_cnode (c : FrozenCNode) :
    (FrozenKernelObject.cnode c).objectType = .cnode := rfl
theorem FrozenKernelObject.objectType_vspaceRoot (v : FrozenVSpaceRoot) :
    (FrozenKernelObject.vspaceRoot v).objectType = .vspaceRoot := rfl
theorem FrozenKernelObject.objectType_untyped (u : UntypedObject) :
    (FrozenKernelObject.untyped u).objectType = .untyped := rfl
theorem FrozenKernelObject.objectType_schedContext (sc : SeLe4n.Kernel.SchedContext) :
    (FrozenKernelObject.schedContext sc).objectType = .schedContext := rfl
theorem FrozenKernelObject.objectType_reply (r : SeLe4n.Kernel.Reply) :
    (FrozenKernelObject.reply r).objectType = .reply := rfl
theorem FrozenKernelObject.objectType_frame (f : FrameObject) :
    (FrozenKernelObject.frame f).objectType = .frame := rfl

-- ============================================================================
-- Q5-B: FrozenSchedulerState
-- ============================================================================

/-- AG1-E: Frozen replenish queue — immutable sorted list of
(SchedContextId × eligibleAt) pairs mirroring the runtime `ReplenishQueue`.
Entries are ordered by eligibility time (ascending). -/
structure FrozenReplenishQueue where
  entries : List (SeLe4n.SchedContextId × Nat)
  size    : Nat

/-- Q5-B: Frozen scheduler state — mirrors `SchedulerState` with frozen
backing stores. `byPriority`, `threadPriority`, and `membership` are
converted from `RHTable`/`RHSet` to `FrozenMap`/`FrozenSet`. -/
structure FrozenSchedulerState where
  byPriority          : FrozenMap SeLe4n.Priority (List SeLe4n.ThreadId)
  threadPriority      : FrozenMap SeLe4n.ThreadId SeLe4n.Priority
  membership          : FrozenSet SeLe4n.ThreadId
  current             : Option SeLe4n.ThreadId
  activeDomain        : SeLe4n.DomainId
  domainTimeRemaining : Nat
  domainSchedule      : List DomainScheduleEntry
  domainScheduleIndex : Nat
  configDefaultTimeSlice : Nat
  -- AG1-E: CBS replenishment queue (previously omitted)
  replenishQueue      : FrozenReplenishQueue
  /-- WS-ZA ZA6.37: each core's release-queue head as a context code (`0` for an
      empty queue), copied from the live scheduler; the queue's links are the
      contexts' own (`SchedContext.releaseNextCode`, `releaseCoreCode`,
      `releaseAt`), which the frozen store holds verbatim.  The frozen release
      edits (`SeLe4n/Kernel/FrozenOps/ReleaseQueue.lean`) write it. -/
  releaseHeadCode     : Vector Nat numCores := Vector.replicate numCores 0
  /-- WS-ZA ZA6.37: how many contexts each core's release queue holds: the bound
      of every walk along its links. -/
  releaseCount        : Vector Nat numCores := Vector.replicate numCores 0

-- ============================================================================
-- Q5-B: FrozenSystemState
-- ============================================================================

/-- Q5-B: Frozen system state — the execution-phase state representation.

Mirrors `SystemState` field-by-field with all `RHTable`/`RHSet` maps replaced
by `FrozenMap`/`FrozenSet`. Per-object embedded maps (CNode slots, VSpaceRoot
mappings) are individually frozen in `FrozenKernelObject`.

This is the target of the `freeze` function and the substrate for all
runtime kernel transitions (Q7). -/
structure FrozenSystemState where
  -- Core maps (FrozenMap)
  objects           : FrozenMap SeLe4n.ObjId FrozenKernelObject
  /-- WS-SX SX53.2 part 4: the ASID pool table, copied as it is: its slots and
  their pools' binding arrays are fixed-size vectors already, read through the
  one two-level lookup (`FrozenSystemState.asidLookup`). -/
  asidPools         : AsidPoolTable
  /-- The interface registry, copied as it is: a sorted array of at most
  `maxInterfaces` entries, read by binary search (`InterfaceRegistry`). -/
  interfaceRegistry : InterfaceRegistry

  -- CDT: the tree, its edges a ghost (the slots' derivation links read it)
  cdt               : CapDerivationTree

  -- Scheduler
  scheduler         : FrozenSchedulerState

  -- Lifecycle metadata (FrozenMap).  WS-UC UC2: a ghost, like the live table
  -- it mirrors (`objectTypes` reads it).
  objectTypesGhost  : SeLe4n.Erased (FrozenMap SeLe4n.ObjId KernelObjectType)

  -- Non-map fields (retained as-is)
  machine           : SeLe4n.MachineState
  /-- WS-UC UC2: the object index, a ghost like the live one it mirrors
  (`objectIndex` reads it). -/
  objectIndexGhost  : SeLe4n.Erased (List SeLe4n.ObjId)
  /-- WS-G2/F-P10: Frozen shadow set of the object index.  Mirrors
  `SystemState.objectIndexSet` (RHSet → FrozenSet).  WS-UC UC2: a ghost
  (`objectIndexSet` reads it). -/
  objectIndexSetGhost : SeLe4n.Erased (FrozenSet SeLe4n.ObjId)
  /-- T2-D (M-NEW-1): Abstract TLB state, transferred from `SystemState.tlb`
  during freeze. The TLB is immutable in the frozen phase (no frozen TLB
  operations), so this is a direct field copy for completeness. -/
  tlb               : TlbState
  /-- WS-SM SM7.C.1: per-core TLB views, transferred from
      `SystemState.perCoreTlb` during freeze.  The SMP generalisation of
      the frozen `tlb` field above: under SMP each core caches
      translations independently, so the frozen snapshot carries every
      core's view (not just the boot core's), for the same M-NEW-1
      completeness reason the scalar `tlb` is carried — TLB state is no
      longer dropped during freeze.  **Required** (no default), exactly
      like the scalar `tlb` it generalises: `freeze` is forced to forward
      it (`perCoreTlb := st.perCoreTlb`), so a silent per-core drop is a
      compile error at the freeze site — the maximally-robust drop
      protection, complemented by the `freeze_preserves_perCoreTlb := rfl`
      *value*-level guard. -/
  perCoreTlb        : _root_.Vector TlbState numCores
  /-- WS-SM SM7.D.1: per-core instruction-cache views, transferred from
      `SystemState.perCoreICache` during freeze.  The instruction-side twin of
      `perCoreTlb` above, carried for the same completeness reason: an
      instruction cache is per-PE cached state a mapping change can render
      stale, so dropping it at the freeze boundary would silently lose the
      SM7.D.4 coherency witness.  **Required** (no default), exactly like
      `perCoreTlb`: `freeze` is forced to forward it
      (`perCoreICache := st.perCoreICache`), so a silent per-core drop is a
      compile error at the freeze site, complemented by the
      `freeze_preserves_perCoreICache := rfl` *value*-level guard. -/
  perCoreICache     : _root_.Vector ICacheState numCores
  /-- WS-SM SM7.D.1: the instruction-cache emission ledger, transferred from
      `SystemState.pendingIcacheMaintenance` during freeze.  **Required** (no
      default), like the two per-core cache/TLB vectors, so a silent drop is a
      compile error.  In practice it is always `none` here: the runtime seam
      clears the ledger in the same atomic step that commits a transition, so
      every state observed at a syscall boundary (and therefore every frozen
      snapshot) owes no maintenance. -/
  pendingIcacheMaintenance :
      List SeLe4n.Kernel.Architecture.ICacheInvalidation
  /-- WS-BP BP7.2: the physical-write ledger, transferred from
      `SystemState.drainedPhysicalWrites` during freeze (WS-ZA ZA5.4: the
      writes still owed, the empty ledger once drained).  **Required** (no
      default), so a silent drop is a compile error; always empty in practice,
      for the reason `pendingIcacheMaintenance` is. -/
  physicalWrites :
      SeLe4n.Kernel.Architecture.PhysicalWriteLedger
  /-- WS-SM SM8.C.8: the declassification audit trail, transferred from
      `SystemState.declassificationAuditLog` during freeze.  **Required** (no
      default), for the same reason as the three fields above and with more at
      stake: a frozen snapshot that silently dropped the trail would report a
      system with no recorded downgrades, which is exactly what a system with
      *unrecorded* downgrades looks like.  Complemented by the
      `freeze_preserves_declassificationAuditLog := rfl` value-level guard. -/
  declassificationAuditLog : SeLe4n.Kernel.DeclassificationAuditLog
  /-- WS-SM SM9.A.1a: the declassification audit epoch, transferred from
      `SystemState.declassificationAuditEpoch` during freeze.  **Required** (no
      default), like the trail it indexes, and for a reason the trail's own
      requirement does not cover: a snapshot that dropped the epoch to `0`
      would re-anchor every surviving timestamp at the trail's indices, so two
      snapshots taken either side of a drain would report *the same
      identities* for different events.  The trail would still be intact and
      the identities would silently be lies.  Complemented by the
      `freeze_preserves_declassificationAuditEpoch := rfl` value-level guard. -/
  declassificationAuditEpoch : Nat
  /-- WS-SM SM9.B.4: the declassification refusal ledger, transferred from
      `SystemState.declassificationRefusals` during freeze.  **Required** (no
      default), like the trail and its epoch, and for a reason of its own: a
      snapshot that dropped the ledger would report a system in which no
      declassification was ever *attempted* — which is exactly what a system
      whose attempts were all refused looks like, and telling those two apart
      is the entire purpose of the ledger.  Complemented by the
      `freeze_preserves_declassificationRefusals := rfl` value-level guard. -/
  declassificationRefusals : SeLe4n.Kernel.RefusalLedger

/-- WS-UC UC2: the frozen lifecycle metadata (a ghost). -/
@[reducible] noncomputable def FrozenSystemState.objectTypes (st : FrozenSystemState) :
    FrozenMap SeLe4n.ObjId KernelObjectType :=
  st.objectTypesGhost.out

/-- WS-UC UC2: the frozen object index (a ghost). -/
@[reducible] noncomputable def FrozenSystemState.objectIndex (st : FrozenSystemState) :
    List SeLe4n.ObjId :=
  st.objectIndexGhost.out

/-- WS-UC UC2: the frozen object-index set (a ghost). -/
@[reducible] noncomputable def FrozenSystemState.objectIndexSet (st : FrozenSystemState) :
    FrozenSet SeLe4n.ObjId :=
  st.objectIndexSetGhost.out

/-- WS-ZA ZA6.32: each interrupt line's state (IRQSignal or IRQInactive), read
from the frozen derivation tree, where `SystemState.irqSignalLines` reads it; the
bindings are the interrupt nodes' slots, frozen with the objects. -/
abbrev FrozenSystemState.irqSignalLines (st : FrozenSystemState) : InterruptLineSet :=
  st.cdt.issuedIrqLines

/-- WS-BP BP7.2: the frozen state's physical-write ledger as its list. -/
noncomputable def FrozenSystemState.pendingPhysicalWrites (fst : FrozenSystemState) :
    List SeLe4n.Kernel.Architecture.PhysicalWrite :=
  fst.physicalWrites.toList

-- ============================================================================
-- Q5-C: Freeze Functions
-- ============================================================================

/-- Q5-C: Build a `FrozenMap` from an `RHTable` by extracting entries via
`toList`, creating a dense value array, and building a key-to-index mapping.

**Construction**:
1. `RHTable.toList` extracts all `(key, value)` pairs
2. Values are collected into a dense `Array ν` (`data`)
3. Each key is mapped to its sequential position in a fresh `RHTable κ Nat`

**Safety**: `FrozenMap.get?` performs a runtime bounds check on the index
value, so the frozen map is memory-safe by construction. The structural
property `freezeMap_data_size` proves the data array size equals the
number of source entries, and `freezeMap_foldl_counter` establishes the
index counter invariant. -/
def freezeMap [BEq κ] [Hashable κ] [LawfulBEq κ] (rt : RHTable κ ν) : FrozenMap κ ν :=
  let entries := rt.toList
  let data := (entries.map (·.2)).toArray
  let indexMap := (entries.foldl (fun (acc, i) (k, _) =>
    (acc.insert k i, i + 1)) (RHTable.empty 16, 0)).1
  { data := data, indexMap := indexMap }

/-- Q5-C: Freeze a CNode's RHTable-backed slots into a `CNodeRadix` flat
radix array. Delegates to Q4-D's `freezeCNodeSlots`. -/
def freezeCNode (cn : CNode) : FrozenCNode :=
  { radixWidth := cn.radixWidth
    slots := freezeCNodeSlots cn
    links := cn.links }

/-- Q5-C: Freeze a VSpaceRoot's RHTable-backed mappings into a `FrozenMap`. -/
def freezeVSpaceRoot (vs : VSpaceRoot) : FrozenVSpaceRoot :=
  { asid := vs.asid
    mappings := freezeMap vs.mappings
    -- WS-BP BP7.1 slice 4b: forward the table page.
    tableBase := vs.tableBase
    -- WS-BP BP7.1 (`v0.36.12`): forward the intermediate tables.
    tables := vs.tables
    -- PR #904 review (`v0.36.41`): freeze the mapping epochs.
    mappingEpochs := freezeMap vs.mappingEpochs }

/-- Q5-C: Freeze an individual kernel object. CNode and VSpaceRoot get their
embedded maps frozen; other object types pass through unchanged. -/
def freezeObject (obj : KernelObject) : FrozenKernelObject :=
  match obj with
  | .tcb t => .tcb t
  | .endpoint e => .endpoint e
  | .notification n => .notification n
  | .cnode cn => .cnode (freezeCNode cn)
  | .vspaceRoot vs => .vspaceRoot (freezeVSpaceRoot vs)
  | .untyped u => .untyped u
  | .schedContext sc => .schedContext sc
  | .reply r => .reply r
  | .frame f => .frame f
  | .pageTable p => .pageTable p
  | .asidPool p => .asidPool p

/-- Q5-C: `freezeObject` preserves the object type tag. -/
theorem freezeObject_preserves_type (obj : KernelObject) :
    (freezeObject obj).objectType = obj.objectType := by
  cases obj <;> rfl

/-- The boot core's run queue in order, read from the threads' run-queue links
(WS-ZA ZA4.5: the abstract queue is ghost state the compiled freeze cannot read). -/
def bootRunQueueOrder (st : SystemState) : List SeLe4n.ThreadId :=
  st.runQueueWalk bootCoreId

/-- A thread's priority as its boot-core run-queue links record it. -/
def bootRunQueuePrio (st : SystemState) (t : SeLe4n.ThreadId) : SeLe4n.Priority :=
  (st.runLinkOn bootCoreId t).prio

/-- Q5-C: Freeze the scheduler state.
AG1-E: Now includes `replenishQueue` for CBS scheduling support.
WS-ZA ZA4.5: the run-queue tables are built from the threads' run-queue links
(`bootRunQueueOrder`, `bootRunQueuePrio`); under the link agreement they are the
abstract queue's tables (`freezeScheduler_byPriority_eq` and its siblings). -/
def freezeScheduler (st : SystemState) : FrozenSchedulerState :=
  -- WS-SM SM4.B phase-2: the frozen execution-phase snapshot is single-core;
  -- it captures `bootCoreId`'s per-core slots.
  let sched := st.scheduler
  { byPriority := freezeMap
      (SeLe4n.Kernel.RunQueue.byPriorityTableOf (bootRunQueueOrder st) (bootRunQueuePrio st))
    threadPriority := freezeMap
      (SeLe4n.Kernel.RunQueue.threadPriorityTableOf (bootRunQueueOrder st) (bootRunQueuePrio st))
    membership := freezeMap (SeLe4n.Kernel.RunQueue.membershipTableOf (bootRunQueueOrder st))
    current := sched.currentOnCore bootCoreId
    activeDomain := sched.activeDomainOnCore bootCoreId
    domainTimeRemaining := sched.domainTimeRemainingOnCore bootCoreId
    domainSchedule := sched.domainSchedule
    domainScheduleIndex := sched.domainScheduleIndexOnCore bootCoreId
    configDefaultTimeSlice := sched.configDefaultTimeSlice
    -- WS-ZA ZA6.3: read along the release links; under the agreement, the
    -- abstract queue's entries (`freezeScheduler_replenishQueue_entries`).
    replenishQueue := { entries := st.releaseEntriesOn bootCoreId
                        size := (st.releaseEntriesOn bootCoreId).length }
    -- WS-ZA ZA6.37: every core's release-queue ends, verbatim.
    releaseHeadCode := sched.releaseHeadCode
    releaseCount := sched.releaseCount }

/-- Under the link agreement the walk is the abstract queue's list and each
member's recorded priority is the queue's. -/
theorem bootRunQueueOrder_eq {st : SystemState}
    (h : st.runQueueRefinedOnCore bootCoreId) :
    bootRunQueueOrder st = (st.scheduler.runQueueOnCore bootCoreId).toList :=
  SystemState.runQueueRefinedOnCore.runQueueWalk_eq h

theorem bootRunQueuePrio_eq {st : SystemState}
    (h : st.runQueueRefinedOnCore bootCoreId) :
    ∀ t ∈ (st.scheduler.runQueueOnCore bootCoreId).toList, bootRunQueuePrio st t =
      (SeLe4n.Kernel.RunQueue.linkOf (st.scheduler.runQueueOnCore bootCoreId).links t).prio :=
  fun _ ht => by unfold bootRunQueuePrio; rw [h.link_of_mem ht]

theorem freezeScheduler_byPriority_eq {st : SystemState}
    (h : st.runQueueRefinedOnCore bootCoreId) :
    (freezeScheduler st).byPriority =
      freezeMap (st.scheduler.runQueueOnCore bootCoreId).byPriorityTable := by
  show freezeMap _ = freezeMap _
  rw [bootRunQueueOrder_eq h,
    SeLe4n.Kernel.RunQueue.byPriorityTableOf_congr (bootRunQueuePrio_eq h)]; rfl

theorem freezeScheduler_threadPriority_eq {st : SystemState}
    (h : st.runQueueRefinedOnCore bootCoreId) :
    (freezeScheduler st).threadPriority =
      freezeMap (st.scheduler.runQueueOnCore bootCoreId).threadPriorityTable := by
  show freezeMap _ = freezeMap _
  rw [bootRunQueueOrder_eq h,
    SeLe4n.Kernel.RunQueue.threadPriorityTableOf_congr (bootRunQueuePrio_eq h)]; rfl

theorem freezeScheduler_membership_eq {st : SystemState}
    (h : st.runQueueRefinedOnCore bootCoreId) :
    (freezeScheduler st).membership =
      freezeMap (st.scheduler.runQueueOnCore bootCoreId).membershipTable := by
  show freezeMap _ = freezeMap _
  rw [bootRunQueueOrder_eq h]; rfl

/-- Q5-C: Master freeze function — converts an `IntermediateState` (builder
phase with invariant witnesses) into a `FrozenSystemState` (execution phase
with dense arrays).

Each RHTable field in `SystemState` is converted to a `FrozenMap` via
`freezeMap`. Per-object embedded maps are frozen via `freezeObject`:
- CNode slots → `CNodeRadix` (Q4-D, zero-hash radix array)
- VSpaceRoot mappings → `FrozenMap` (dense array + index)
- TCB, Endpoint, Notification, Untyped → unchanged (no embedded maps)

**Deterministic**: `freeze` is a pure function — same input yields same
output. This is critical for reproducible kernel boot sequences. -/
def freeze (ist : IntermediateState) : FrozenSystemState :=
  let st := ist.state
  -- Freeze the object store: each KernelObject is individually frozen
  -- via freezeObject, then the whole object map is frozen.
  let frozenObjectEntries := st.objects.toList.map (fun (id, obj) =>
    (id, freezeObject obj))
  let frozenObjects : FrozenMap SeLe4n.ObjId FrozenKernelObject :=
    let data := (frozenObjectEntries.map (·.2)).toArray
    let indexMap := (frozenObjectEntries.foldl (fun (acc, i) (k, _) =>
      (acc.insert k i, i + 1)) (RHTable.empty 16, 0)).1
    { data := data, indexMap := indexMap }
  { objects := frozenObjects
    asidPools := st.asidPools
    interfaceRegistry := st.interfaceRegistry
    cdt := st.cdt
    scheduler := freezeScheduler st
    objectTypesGhost := st.lifecycle.objectTypesGhost.map freezeMap
    machine := st.machine
    objectIndexGhost := st.objectIndexGhost
    objectIndexSetGhost := st.objectIndexSetGhost.map (freezeMap ·.table)
    tlb := st.tlb
    -- WS-SM SM7.C.1: forward every core's TLB view unchanged (the SMP
    -- generalisation of `tlb := st.tlb`; no silent per-core drop).
    perCoreTlb := st.perCoreTlb
    -- WS-SM SM7.D.1: forward every core's instruction-cache view unchanged
    -- (the instruction-side twin; no silent per-core drop).
    perCoreICache := st.perCoreICache
    -- WS-SM SM7.D.1: forward the instruction-cache emission ledger unchanged.
    pendingIcacheMaintenance := st.pendingIcacheMaintenance
    -- WS-BP BP7.2: forward the writes the ledger still owes.
    physicalWrites := st.drainedPhysicalWrites
    -- WS-SM SM8.C.8: forward the declassification audit trail unchanged — a
    -- frozen snapshot records every downgrade the running system recorded.
    declassificationAuditLog := st.declassificationAuditLog
    -- WS-SM SM9.A.1a: forward the audit epoch unchanged, so the frozen trail's
    -- timestamps keep the identities the running system gave them.
    declassificationAuditEpoch := st.declassificationAuditEpoch
    -- WS-SM SM9.B.4: forward the refusal ledger unchanged, so a frozen
    -- snapshot distinguishes "no attempts" from "attempts, all refused"
    -- exactly as the running system does.
    declassificationRefusals := st.declassificationRefusals }

-- ============================================================================
-- Q5-C Proofs
-- ============================================================================

/-- Q5-C: `freeze` preserves the object index. -/
theorem freeze_preserves_objectIndex (ist : IntermediateState) :
    (freeze ist).objectIndex = ist.state.objectIndex := rfl

/-- Q5-C: `freeze` preserves the derivation tree (proof anchor). -/
theorem freeze_preserves_cdt (ist : IntermediateState) :
    (freeze ist).cdt = ist.state.cdt := rfl

/-- Q5-C: `freeze` preserves the machine state. -/
theorem freeze_preserves_machine (ist : IntermediateState) :
    (freeze ist).machine = ist.state.machine := rfl

/-- T2-F (M-NEW-1): `freeze` preserves the TLB state — the frozen TLB is
    identical to the pre-freeze `SystemState.tlb`. This closes M-NEW-1:
    TLB state is no longer dropped during freeze. -/
theorem freeze_preserves_tlb (ist : IntermediateState) :
    (freeze ist).tlb = ist.state.tlb := rfl

/-- WS-SM SM7.C.1: `freeze` preserves the per-core TLB views — the frozen
`perCoreTlb` is identical to the pre-freeze `SystemState.perCoreTlb`, the
SMP generalisation of `freeze_preserves_tlb`.  No per-core view is dropped
during freeze. -/
theorem freeze_preserves_perCoreTlb (ist : IntermediateState) :
    (freeze ist).perCoreTlb = ist.state.perCoreTlb := rfl

/-- WS-SM SM7.D.1: `freeze` preserves the per-core instruction-cache views —
the frozen `perCoreICache` is identical to the pre-freeze
`SystemState.perCoreICache`, the instruction-side twin of
`freeze_preserves_perCoreTlb`.  No per-core view is dropped during freeze. -/
theorem freeze_preserves_perCoreICache (ist : IntermediateState) :
    (freeze ist).perCoreICache = ist.state.perCoreICache := rfl

/-- WS-SM SM7.D.1: `freeze` preserves the instruction-cache emission ledger. -/
theorem freeze_preserves_pendingIcacheMaintenance (ist : IntermediateState) :
    (freeze ist).pendingIcacheMaintenance = ist.state.pendingIcacheMaintenance := rfl

/-- WS-BP BP7.2: `freeze` preserves the physical-write ledger. -/
theorem freeze_preserves_pendingPhysicalWrites (ist : IntermediateState) :
    (freeze ist).pendingPhysicalWrites = ist.state.pendingPhysicalWrites :=
  SystemState.toList_drainedPhysicalWrites _

/-- WS-SM SM8.C.8: freeze carries the declassification audit trail intact — the
frozen `declassificationAuditLog` is identical to the pre-freeze
`SystemState.declassificationAuditLog`.  The value-level guard complementing the
required field: an audit trail that a snapshot silently truncated would be
indistinguishable from one the kernel never wrote. -/
theorem freeze_preserves_declassificationAuditLog (ist : IntermediateState) :
    (freeze ist).declassificationAuditLog = ist.state.declassificationAuditLog := rfl

/-- WS-SM SM9.A.1a: freeze carries the declassification audit epoch intact.

The value-level guard complementing the required field.  Load-bearing together
with the trail's own guard rather than in addition to it: the pair is what
makes a frozen snapshot's timestamps mean the same thing they meant in the
running system, which is the whole content of "a timestamp identifies an
event". -/
theorem freeze_preserves_declassificationAuditEpoch (ist : IntermediateState) :
    (freeze ist).declassificationAuditEpoch = ist.state.declassificationAuditEpoch := rfl

/-- WS-SM SM9.B.4: `freeze` preserves the declassification refusal ledger — the
frozen `declassificationRefusals` is identical to the pre-freeze
`SystemState.declassificationRefusals`.  The value-level guard complementing
the required frozen field. -/
theorem freeze_preserves_declassificationRefusals (ist : IntermediateState) :
    (freeze ist).declassificationRefusals = ist.state.declassificationRefusals := rfl

/-- Q5-C: `freeze` preserves the scheduler current thread. -/
theorem freeze_preserves_current (ist : IntermediateState) :
    (freeze ist).scheduler.current = (ist.state.scheduler.currentOnCore bootCoreId) := rfl

/-- Q5-C: `freeze` preserves the active domain. -/
theorem freeze_preserves_activeDomain (ist : IntermediateState) :
    (freeze ist).scheduler.activeDomain = (ist.state.scheduler.activeDomainOnCore bootCoreId) := rfl

/-- Q5-C: `freeze` preserves the domain schedule. -/
theorem freeze_preserves_domainSchedule (ist : IntermediateState) :
    (freeze ist).scheduler.domainSchedule = ist.state.scheduler.domainSchedule := rfl

/-- Y1-B: `freeze` preserves the configured default time-slice value.
Ensures platform-tuned time-slice configuration survives the builder→frozen
transition (MED-01 fix). -/
theorem freeze_preserves_configDefaultTimeSlice (ist : IntermediateState) :
    (freeze ist).scheduler.configDefaultTimeSlice =
    ist.state.scheduler.configDefaultTimeSlice := rfl

/-- Q5-C: `freezeMap` data size equals the number of entries in the source. -/
theorem freezeMap_data_size [BEq κ] [Hashable κ] [LawfulBEq κ] (rt : RHTable κ ν) :
    (freezeMap rt).data.size = rt.toList.length := by
  simp [freezeMap, List.size_toArray, List.length_map]

-- ============================================================================
-- Q5-C: freezeMap index validity (structural property)
-- ============================================================================

/-- Q5-C helper: the foldl counter in freezeMap equals the list length. -/
private theorem freezeMap_foldl_counter [BEq κ] [Hashable κ] [LawfulBEq κ]
    (entries : List (κ × ν)) :
    ∀ (init : RHTable κ Nat) (n : Nat),
      (entries.foldl (fun (acc, i) (k, _) => (acc.insert k i, i + 1))
        (init, n)).2 = n + entries.length := by
  intro init n
  induction entries generalizing init n with
  | nil => simp [List.foldl]
  | cons hd tl ih =>
    simp only [List.foldl, List.length_cons]
    rw [ih]; omega

-- ============================================================================
-- Q5-C: Additional Structural Theorems
-- ============================================================================

/-- Q5-C: Freezing an empty RHTable produces a FrozenMap with empty data. -/
theorem freezeMap_empty [BEq κ] [Hashable κ] [LawfulBEq κ] (cap : Nat) (hCapGe4 : 4 ≤ cap := by omega) :
    (freezeMap (RHTable.empty cap hCapGe4 : RHTable κ ν)).data.size = 0 := by
  rw [freezeMap_data_size, RHTable.toList_empty]; simp

-- ============================================================================
-- AK7-A (F-H01 / HIGH): freezeMap capacity-sufficiency witness
-- ============================================================================

/-- AK7-A (F-H01 / HIGH): The built `indexMap` preserves the seeded RHTable
size/capacity invariant `invExtK` through the freezeMap fold.

`invExtK` bundles three facts: the external hash invariant (`invExt`),
the size bound (`size < capacity`), and the minimum capacity
(`4 ≤ capacity`). Because `freezeMap` seeds `indexMap` with
`RHTable.empty 16` (which satisfies `invExtK` trivially) and only calls
`RHTable.insert` — which preserves `invExtK` by
`RHTable.insert_preserves_invExtK` — the fold terminates with a
well-formed index map.

This witness closes F-H01 by establishing that the frozen map inherits a
concrete, machine-checked invariant rather than relying on an
undocumented "auto-grow invariant transfer" from the source table. The
source RHTable is never inspected for invariants — only its `toList` is
iterated — so the output invariant is independent of the input's. -/
theorem freezeMap_indexMap_invExtK [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) :
    (freezeMap rt).indexMap.invExtK := by
  classical
  -- Unfold freezeMap and exhibit invExtK on the fold result.
  simp only [freezeMap]
  -- Start from the invExtK of RHTable.empty 16 and preserve through the fold.
  have hInit : (RHTable.empty 16 (by omega) : RHTable κ Nat).invExtK :=
    RHTable.empty_invExtK 16 (by omega)
  -- Fold over the entry list, applying insert_preserves_invExtK at each step.
  generalize hEntries : rt.toList = entries
  clear hEntries
  suffices hFold :
      ∀ (l : List (κ × ν)) (acc : RHTable κ Nat) (n : Nat),
        acc.invExtK →
        (l.foldl (fun (acc, i) (k, _) => (acc.insert k i, i + 1)) (acc, n)).1.invExtK by
    exact hFold entries (RHTable.empty 16 (by omega)) 0 hInit
  intro l
  induction l with
  | nil => intro acc n h; simpa [List.foldl]
  | cons hd tl ih =>
    intro acc n h
    simp only [List.foldl]
    exact ih (acc.insert hd.1 n) (n + 1)
      (RHTable.insert_preserves_invExtK acc hd.1 n h)

/-- AK7-A (F-H01): A capacity-sufficiency witness for `freezeMap`. The
frozen map's runtime `data` size equals the source `toList.length` (see
`freezeMap_data_size`) and the `indexMap` satisfies `invExtK`. Together
these establish that `freezeMap` produces a structurally well-formed
frozen map without silently inheriting invariants from the source
table. -/
theorem freezeMap_capacity_sufficient [BEq κ] [Hashable κ] [LawfulBEq κ]
    (rt : RHTable κ ν) :
    (freezeMap rt).data.size = rt.toList.length ∧
    (freezeMap rt).indexMap.invExtK :=
  ⟨freezeMap_data_size rt, freezeMap_indexMap_invExtK rt⟩

/-- Q5-C: `freezeObject` passes through TCB unchanged. -/
theorem freezeObject_tcb_passthrough (t : TCB) :
    freezeObject (.tcb t) = .tcb t := rfl

/-- Q5-C: `freezeObject` passes through Endpoint unchanged. -/
theorem freezeObject_endpoint_passthrough (e : Endpoint) :
    freezeObject (.endpoint e) = .endpoint e := rfl

/-- Q5-C: `freezeObject` passes through Notification unchanged. -/
theorem freezeObject_notification_passthrough (n : Notification) :
    freezeObject (.notification n) = .notification n := rfl

/-- Q5-C: `freezeObject` passes through UntypedObject unchanged. -/
theorem freezeObject_untyped_passthrough (u : UntypedObject) :
    freezeObject (.untyped u) = .untyped u := rfl

/-- Z1-O: `freezeObject` passes through SchedContext unchanged (no internal RHTables). -/
theorem freezeObject_schedContext_passthrough (sc : SeLe4n.Kernel.SchedContext) :
    freezeObject (.schedContext sc) = .schedContext sc := rfl

/-- WS-BP BP7.1: `freezeObject` passes a frame through unchanged (it carries no
internal table). -/
theorem freezeObject_frame_passthrough (f : FrameObject) :
    freezeObject (.frame f) = .frame f := rfl

/-- Q5-C: `FrozenMap.set` preserves `data.size`. -/
theorem frozenMap_set_preserves_size [BEq κ] [Hashable κ] [LawfulBEq κ]
    (fm : FrozenMap κ ν) (k : κ) (v : ν) (fm' : FrozenMap κ ν)
    (h : fm.set k v = some fm') :
    fm'.data.size = fm.data.size := by
  unfold FrozenMap.set at h
  split at h
  · cases h
  · rename_i idx hGet
    split at h
    · rename_i hBound
      cases h
      simp [Array.size_set]
    · cases h

/-- Q5-C: `freeze` preserves the objectIndexSet (frozen version). -/
theorem freeze_preserves_objectIndexSet (ist : IntermediateState) :
    (freeze ist).objectIndexSet = freezeMap ist.state.objectIndexSet.table :=
  SeLe4n.Erased.out_map _ _

/-! ## The frozen object-store accessors

`SystemState` has a typed accessor per object kind (`Model/State.lean`), and the
reason is not style: a raw store read answers `Option FrozenKernelObject`, so the
**caller** discriminates the variant, and a caller that discriminates it wrongly
— asks for `.endpoint` at a key holding a `.tcb` and falls through to a
catch-all — is indistinguishable at the call site from one that asks correctly.
An accessor does that discrimination once.

The frozen store had no such family, so twenty-nine transitions on this surface
matched the variant themselves.  These are the exact counterparts of the live
ones, definitionally, so a frozen transition now reads the way its live twin
does and `FrozenOps.frozenLookup*` are thin guards *over* them rather than a
second reading of the same table.

Their bodies are the raw read, which is what makes them the accessors;
`scripts/lean_store_read_census.py` registers each one by name for that reason,
and reconciles the registry in both directions, so an entry that stops reading
raw is reported as a stale exemption. -/

/-- WS-SX SX53.2 part 8: **the ASID pool stored at `oid`** in the frozen store,
the counterpart of `SystemState.asidPoolAt?`. -/
def FrozenSystemState.asidPoolAt? (st : FrozenSystemState) (oid : SeLe4n.ObjId) :
    Option AsidPool :=
  match st.objects.get? oid with
  | some (.asidPool p) => some p
  | _ => none

/-- WS-SX SX53.2 part 4: **the root ASID `a` is bound to** in the frozen state,
read in the same two levels as the live state's (`SystemState.asidLookup`):
the table's slot, then (part 8) the pool object it names. -/
def FrozenSystemState.asidLookup (st : FrozenSystemState) (a : SeLe4n.ASID) :
    Option SeLe4n.ObjId :=
  if a = SeLe4n.ASID.invalid then none else
  match st.asidPools.poolAt? a.poolSlot with
  | some oid =>
    match st.asidPoolAt? oid with
    | some p => if p.slot = a.poolSlot then p.entries.root? a else none
    | none => none
  | none => none

/-- The frozen store read, kind-agnostic — the counterpart of
`SystemState.getObject?`. -/
def FrozenSystemState.getObject? (st : FrozenSystemState) (id : SeLe4n.ObjId) :
    Option FrozenKernelObject :=
  st.objects.get? id

/-- WS-ZA ZA5.12: **the taint words stored at an id in the frozen store** — the
frozen thread's or notification's, the carved words on every other kind and
where nothing is stored; the counterpart of `SystemState.taintWordsAt`. -/
def FrozenSystemState.taintWordsAt (st : FrozenSystemState) (k : SeLe4n.ObjId) :
    SeLe4n.Kernel.TaintWords :=
  match st.getObject? k with
  | some (.tcb t) => t.taintWords
  | some (.notification n) => n.taintWords
  | _ => {}

/-- WS-ZA ZA5.12: **the frozen declassification taint, read off the frozen
objects** as the live reader reads the live ones
(`SystemState.declassificationTaint`).  The taint lives in the thread or
notification it describes, so a snapshot carries the provenance its objects
carry and the frozen operations move it by writing their words; `freeze`
preserves it (`freeze_preserves_declassificationTaint`). -/
def FrozenSystemState.declassificationTaint (st : FrozenSystemState) :
    SeLe4n.Kernel.TaintMap :=
  fun k => (st.taintWordsAt k).decode

/-- Read a TCB from the frozen object store.

Plain, like the live `SystemState.getTcb?`: it answers `none` for an absent key
and for a wrong-kinded one alike, and applies **no** sentinel check.  The
reserved-identifier refusal is `FrozenOps.frozenLookupTcb`'s, which is stated
over this one — the same split the live surface draws between `getTcb?` and
`lookupTcb`. -/
def FrozenSystemState.getTcb? (st : FrozenSystemState) (tid : SeLe4n.ThreadId) :
    Option TCB :=
  match st.objects.get? tid.toObjId with
  | some (.tcb t) => some t
  | _             => none

/-- Read an Endpoint from the frozen object store. -/
def FrozenSystemState.getEndpoint? (st : FrozenSystemState) (id : SeLe4n.ObjId) :
    Option Endpoint :=
  match st.objects.get? id with
  | some (.endpoint e) => some e
  | _                  => none

/-- Read a Notification from the frozen object store. -/
def FrozenSystemState.getNotification? (st : FrozenSystemState) (id : SeLe4n.ObjId) :
    Option Notification :=
  match st.objects.get? id with
  | some (.notification n) => some n
  | _                      => none

/-- Read a frozen CNode from the frozen object store. -/
def FrozenSystemState.getCNode? (st : FrozenSystemState) (id : SeLe4n.ObjId) :
    Option FrozenCNode :=
  match st.objects.get? id with
  | some (.cnode c) => some c
  | _               => none

/-- Read a frozen VSpace root from the frozen object store. -/
def FrozenSystemState.getVSpaceRoot? (st : FrozenSystemState) (id : SeLe4n.ObjId) :
    Option FrozenVSpaceRoot :=
  match st.objects.get? id with
  | some (.vspaceRoot v) => some v
  | _                    => none

/-- Read a SchedContext from the frozen object store. -/
def FrozenSystemState.getSchedContext? (st : FrozenSystemState)
    (scId : SeLe4n.SchedContextId) : Option SeLe4n.Kernel.SchedContext :=
  match st.objects.get? scId.toObjId with
  | some (.schedContext sc) => some sc
  | _                       => none

/-- Read a Reply from the frozen object store.

The frozen surface stores the **live** `Reply` (`FrozenKernelObject.reply`
carries `SeLe4n.Kernel.Reply`), stack links and all, so a frozen state produced
by `freeze` from a live state mid-call-chain carries that chain verbatim. -/
def FrozenSystemState.getReply? (st : FrozenSystemState) (rid : SeLe4n.ReplyId) :
    Option SeLe4n.Kernel.Reply :=
  match st.objects.get? rid.toObjId with
  | some (.reply r) => some r
  | _               => none


/-- **The frozen mirror of `SystemState.threadBasePriority`** — `TCB.priority`,
at every binding (`v0.35.133`).

The live resolver collapsed when the base priority stopped having two homes, and
this mirror collapses with it *in the same cut*, because a mirror that classifies
where its subject no longer does is a divergence the differential cannot see
until a scenario puts a `.bound` thread on both surfaces — which is exactly the
defect PR #897 found here one operation over, at `v0.35.99`.

Kept as a named definition rather than inlined, so `frozenSetMCPriority`'s
capping rule and the frozen run queue read the question by name and neither
surface can grow a second reading of it. -/
def FrozenSystemState.threadBasePriority (_st : FrozenSystemState) (tcb : TCB) :
    SeLe4n.Priority :=
  tcb.priority

/-- The one home, stated — the frozen twin of `threadBasePriority_eq`.  It
subsumes the arm-specific readings (`_unbound`, `_donated`) this mirror used to
need, which is why they are deleted rather than restated. -/
@[simp] theorem FrozenSystemState.threadBasePriority_eq (st : FrozenSystemState)
    (tcb : TCB) : st.threadBasePriority tcb = tcb.priority := rfl

/-- The frozen reading and the live one are the same function of the same TCB,
whatever either store holds.  Under two homes this could only have been stated
per binding and under a consistency hypothesis; with one home it is `rfl`, which
is the strongest form a live/frozen agreement can take. -/
theorem FrozenSystemState.threadBasePriority_eq_live (fst : FrozenSystemState)
    (st : SystemState) (tcb : TCB) :
    fst.threadBasePriority tcb = st.threadBasePriority tcb := rfl

end SeLe4n.Model
