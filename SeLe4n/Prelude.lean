-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import Std.Data.HashMap
import Std.Data.HashSet
import SeLe4n.Kernel.RobinHood.Bridge

namespace SeLe4n

/-! ## H-06/WS-E3: Identifier sentinel convention

All identifier types (`ObjId`, `ThreadId`, `CPtr`, `Slot`, `DomainId`, `Badge`,
`ServiceId`, `ASID`, `VAddr`, `PAddr`) derive `Inhabited`, which generates a
default instance of `⟨0⟩`. To prevent silent use of this magic value from
causing aliasing with real kernel objects:

**Convention:** ID value 0 is **reserved as a sentinel** meaning "unallocated"
or "invalid". Kernel operations must never store a real object, thread, or
service at ID 0. This mirrors seL4's convention where capability pointer 0
(`seL4_CapNull`) is the null capability. The `isReserved` predicate on
`ObjId`, `ThreadId`, and `ServiceId` identifies the sentinel value. -/

/-! ## AC4-C/F-01: Typed Identifier Safety Model

All identifier types (`ObjId`, `ThreadId`, `CPtr`, `Slot`, `DomainId`, `Priority`,
`Deadline`, `Irq`, `ServiceId`, `InterfaceId`, `SchedContextId`, `Badge`, `ASID`,
`VAddr`, `PAddr`) wrap unbounded Lean `Nat` by design. This is intentional for
proof ergonomics: unbounded naturals allow `simp`, `omega`, and `decide` to work
without bit-width overflow reasoning, making theorem statements cleaner and proofs
shorter.

**ABI boundary validation**: The Rust ABI crate + `RegisterDecode.lean` +
`SyscallArgDecode.lean` validate all incoming values before constructing
identifiers. Specifically:
- `RegisterDecode.decodeSyscallId` rejects values ≥ 25 (invalid syscall numbers).
- `RegisterDecode.decodeMsgInfo` enforces length ≤ 120, extraCaps ≤ 3.
- `RegisterDecode.validateRegBound` checks register indices against a
  configurable bound (default 32 on ARM64 via `regCount`).
- All per-syscall decoders in `SyscallArgDecode.lean` produce typed identifiers
  only from validated register contents.

**Internal kernel trust**: Operations that derive new identifiers from existing
(validated) ones are trusted. For example, `storeObject` with an `ObjId` from
`retypeFromUntyped` inherits the source's validity.

**Hardware deployment contract**: For ARM64 targets, the `isWord64` / `isWord64Dec`
predicates (defined below at `machineWordMax := 2^64`) must be enforced at every
ABI entry point. The `CPtr.isWord64Bounded` and `Slot.isWord64Bounded` methods
provide this check for capability pointers and slot indices. -/

/-- WS-ZA ZA6.33: **`some a`, as the cell `c` when `c` already holds `a`.**  A
record field built once with its object (a `some` of the object's own id) is
shared this way by a write that stores the same value, so the write builds no
cell; any other `c` builds it (`reuseSome_eq`). -/
@[inline] def reuseSome {α : Type _} [DecidableEq α] (c : Option α) (a : α) : Option α :=
  match c with
  | some x => if x = a then c else some a
  | none => some a

@[simp] theorem reuseSome_eq {α : Type _} [DecidableEq α] (c : Option α) (a : α) :
    reuseSome c a = some a := by
  unfold reuseSome
  cases c with
  | none => rfl
  | some x =>
    by_cases h : x = a
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]

/-- Identifier for objects in the global kernel object store.
    Value 0 is reserved as sentinel (H-06/WS-E3). -/
structure ObjId where
  val : Nat
deriving DecidableEq, Repr, Inhabited

/-- WS-G1: Hash instance for HashMap/HashSet keying. Delegates to Nat hash.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable ObjId where
  hash a := hash a.val

namespace ObjId

/-- Constructor helper kept explicit for migration ergonomics. -/
@[inline] def ofNat (n : Nat) : ObjId := ⟨n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (id : ObjId) : Nat := id.val

instance : ToString ObjId where
  toString id := toString id.toNat

/-- H-06/WS-E3: ID 0 is the reserved sentinel value. -/
@[inline] def isReserved (id : ObjId) : Bool := id.val = 0

/-- H-06/WS-E3: The sentinel ObjId (value 0). -/
@[inline] def sentinel : ObjId := ⟨0⟩

/-- H-06/WS-E3: An identifier is valid (non-sentinel) when its raw value is nonzero. -/
def valid (id : ObjId) : Prop := id.val ≠ 0

/-- An optional object as one scalar: `0` for `none`, `o + 1` for `some o`
(`ThreadId.optCode`'s twin), so a field stored as a code holds no `some`
cell. -/
@[inline] def optCode : Option ObjId → Nat
  | none => 0
  | some o => o.val + 1

/-- The optional object a code stands for; inverse of `optCode`. -/
@[inline] def ofOptCode : Nat → Option ObjId
  | 0 => none
  | k + 1 => some ⟨k⟩

@[simp] theorem ofOptCode_optCode (o : Option ObjId) : ofOptCode (optCode o) = o := by
  cases o <;> rfl

@[simp] theorem optCode_ofOptCode (n : Nat) : optCode (ofOptCode n) = n := by
  cases n <;> rfl

@[simp] theorem ofOptCode_zero : ofOptCode 0 = none := rfl

@[simp] theorem optCode_none : optCode none = 0 := rfl

theorem optCode_some (o : ObjId) : optCode (some o) = o.val + 1 := rfl

end ObjId

/-- Identifier for threads (TCBs). -/
structure ThreadId where
  val : Nat
deriving DecidableEq, Repr, Inhabited

/-- WS-G1: Hash instance for HashMap/HashSet keying. Delegates to Nat hash.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable ThreadId where
  hash a := hash a.val

namespace ThreadId

/-- WS-H12b: Extensionality theorem for ThreadId. -/
theorem ext {a b : ThreadId} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

/-- Constructor helper kept explicit for migration ergonomics. -/
@[inline] def ofNat (n : Nat) : ThreadId := ⟨n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (id : ThreadId) : Nat := id.val

/-- An optional thread as one scalar: `0` for `none`, `t + 1` for `some t`.

A field of type `Option ThreadId` is a heap cell whenever it holds `some`, so
every write of a present link allocates.  A `Nat` code is a scalar for every
thread id the kernel issues, and `optCode`/`ofOptCode` are a bijection, so a
field stored as a code and read through `ofOptCode` has exactly the values the
`Option` field had. -/
@[inline] def optCode : Option ThreadId → Nat
  | none => 0
  | some t => t.val + 1

/-- The optional thread a code stands for; inverse of `optCode`. -/
@[inline] def ofOptCode : Nat → Option ThreadId
  | 0 => none
  | k + 1 => some ⟨k⟩

@[simp] theorem ofOptCode_optCode (o : Option ThreadId) : ofOptCode (optCode o) = o := by
  cases o <;> rfl

@[simp] theorem optCode_ofOptCode (n : Nat) : optCode (ofOptCode n) = n := by
  cases n <;> rfl

@[simp] theorem ofOptCode_zero : ofOptCode 0 = none := rfl

@[simp] theorem optCode_none : optCode none = 0 := rfl

theorem optCode_some (t : ThreadId) : optCode (some t) = t.val + 1 := rfl

@[simp] theorem ofOptCode_eq_none_iff (n : Nat) : ofOptCode n = none ↔ n = 0 := by
  cases n <;> simp [ofOptCode]

@[simp] theorem ofOptCode_eq_some_iff (n : Nat) (t : ThreadId) :
    ofOptCode n = some t ↔ n = t.val + 1 := by
  cases n with
  | zero => simp [ofOptCode]
  | succ k => cases t; simp [ofOptCode]

theorem optCode_injective {a b : Option ThreadId} (h : optCode a = optCode b) : a = b := by
  rw [← ofOptCode_optCode a, h, ofOptCode_optCode]

/-- L-04/WS-E6: Explicit conversion used at object-store boundaries.

**Design note (deferred validation):** This conversion is unchecked — it does
not verify that the resulting `ObjId` actually maps to a TCB in the object store.
Validation is intentionally deferred to the store-access boundary: callers that
retrieve a `KernelObject` via `st.objects tid.toObjId` immediately pattern-match
on `.tcb tcb`, so invalid IDs are caught deterministically at use site. This
avoids carrying an extra proof obligation through every intermediate function.
See `ThreadId.toObjId_injective` for the injectivity proof that ensures two
distinct thread IDs cannot alias the same object.

**S1-C: Trust boundary documentation.** `ThreadId.toObjId` is an identity
mapping (`ObjId.ofNat id.toNat`) — it performs no validation, bounds checking,
or type verification. Callers **must** verify the returned `ObjId` references a
TCB by pattern-matching on `.tcb tcb` after the object store lookup. Failure to
check the object kind after `toObjId` would allow a thread ID to alias a non-TCB
object, violating type safety. The checked variant `toObjIdChecked` additionally
rejects the sentinel value (ID 0).

**AJ2-D (M-09): Namespace disjointness.** This identity mapping shares the
`ObjId` namespace with `SchedContextId.toObjId` — both map their `.val` to the
same `ObjId` space. A `ThreadId(5)` and `SchedContextId(5)` produce the same
`ObjId(5)`. The object store (a functional map) prevents aliasing: each ObjId
maps to exactly one `KernelObject` variant. `retypeFromUntyped_childId_fresh`
(Lifecycle/Operations.lean) ensures all new allocations target fresh ObjIds.
See `typedIdDisjointness` (CrossSubsystem.lean) for the formal statement. -/
@[inline] def toObjId (id : ThreadId) : ObjId := ObjId.ofNat id.toNat

/-! ### AN2-F.8 / FND-M08 — `toObjId` family decision table

| Variant             | Checks sentinel | Checks store type | Use when                                   |
|---------------------|:---------------:|:-----------------:|--------------------------------------------|
| `toObjId`           |       no        |        no         | Proof-side identity mapping / trusted path |
| `toObjIdChecked`    |      yes        |        no         | Kernel entry rejecting sentinel IDs        |
| `toObjIdVerified`   |      yes        |       yes         | API boundary with guaranteed-TCB result    |

The sentinel-checked/store-checked dichotomy mirrors the `ObjId` / `ValidThreadId`
discipline introduced in AL7 (WS-AL) — see the per-variant docstrings below for
migration guidance. -/

instance : ToString ThreadId where
  toString tid := toString tid.toNat

/-- H-06/WS-E3: ID 0 is the reserved sentinel value. -/
@[inline] def isReserved (id : ThreadId) : Bool := id.val = 0

/-- H-06/WS-E3: The sentinel ThreadId (value 0). -/
@[inline] def sentinel : ThreadId := ⟨0⟩

/-- `v0.35.187`: convert `ObjId` to `ThreadId` — the third member of a family
`SchedContextId` and `ReplyId` have always had, and whose absence is why the one
place that must stamp a stored object's identity from its key had nothing to
call.  Unchecked, like both siblings: the sentinel round-trips to the sentinel,
which is what `toObjIdChecked` is for. -/
@[inline] def ofObjId (oid : ObjId) : ThreadId := ⟨oid.toNat⟩

/-- `v0.35.187`: `ofObjId` is a section of `toObjId`, so a stamped identity is
the key it was stamped from. -/
@[simp] theorem toObjId_ofObjId (oid : ObjId) : (ThreadId.ofObjId oid).toObjId = oid := rfl

/-- L-04/WS-E6: Checked variant of `toObjId` that rejects sentinel thread IDs.
Returns `none` for the reserved sentinel (value 0). -/
@[inline] def toObjIdChecked (id : ThreadId) : Option ObjId :=
  if id.isReserved then .none else .some (id.toObjId)

/-- L-04/WS-E6: `toObjIdChecked` agrees with `toObjId` on non-sentinel inputs. -/
theorem toObjIdChecked_eq_some_of_not_reserved (id : ThreadId)
    (hNotRes : id.isReserved = false) :
    id.toObjIdChecked = some id.toObjId := by
  simp [toObjIdChecked, hNotRes]

/-- V5-J (L-FND-1): Store-aware checked variant of `toObjId`.

Validates that:
1. The thread ID is not the reserved sentinel (value 0).
2. The resulting ObjId maps to an object for which `isTcb` returns `true`.

The `isTcb` predicate is caller-supplied because `Prelude.lean` does not
import the object model. Callers should instantiate it as:
```
fun oid => match st.objects[oid]? with | some (.tcb _) => true | _ => false
```

Returns `some oid` on success, `none` on any validation failure.

**When to use which variant:**
- `toObjId` (unchecked): Internal fast path inside scheduler/IPC operations
  where the caller immediately pattern-matches on `.tcb tcb` after lookup.
  Suitable when the thread ID comes from a trusted source (e.g., run queue,
  IPC queue head) and the caller handles the non-TCB case explicitly.
- `toObjIdChecked` (sentinel-only): When the thread ID comes from an
  untrusted source but the caller will do its own object-store lookup.
  Rejects only the sentinel value.
- `toObjIdVerified` (full verification): When the thread ID comes from an
  untrusted source AND the caller needs a guaranteed-valid TCB reference
  without further pattern matching. Suitable for API boundary validation. -/
@[inline] def toObjIdVerified (id : ThreadId)
    (isTcb : ObjId → Bool) : Option ObjId :=
  if id.isReserved then .none
  else
    let oid := id.toObjId
    if isTcb oid then some oid else none

/-- V5-J: `toObjIdVerified` agrees with `toObjIdChecked` when `isTcb` returns
    true for the target ObjId. -/
theorem toObjIdVerified_eq_checked_when_isTcb (id : ThreadId)
    (isTcb : ObjId → Bool)
    (hNotRes : id.isReserved = false)
    (hIsTcb : isTcb id.toObjId = true) :
    id.toObjIdVerified isTcb = id.toObjIdChecked := by
  simp [toObjIdVerified, toObjIdChecked, hNotRes, hIsTcb]

end ThreadId

/-- H-09/WS-E3: ThreadId → ObjId is injective. Two thread identifiers that
map to the same object identifier must be equal. This is used in IPC-scheduler
contract proofs to ensure that storeTcbIpcState at one thread ID does not
corrupt the TCB observed at a different thread ID. -/
theorem ThreadId.toObjId_injective (t1 t2 : ThreadId)
    (h : t1.toObjId = t2.toObjId) : t1 = t2 := by
  cases t1 with | mk v1 => cases t2 with | mk v2 =>
  simp [ThreadId.toObjId, ThreadId.toNat, ObjId.ofNat] at h
  subst h; rfl

/-- Scheduling domain identifier. -/
structure DomainId where
  val : Nat
deriving DecidableEq, Repr, Inhabited

/-- WS-G1: Hash instance for HashMap/HashSet keying. Delegates to Nat hash.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable DomainId where
  hash a := hash a.val

namespace DomainId

/-- Constructor helper kept explicit for migration ergonomics. -/
@[inline] def ofNat (n : Nat) : DomainId := ⟨n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (id : DomainId) : Nat := id.val

instance : ToString DomainId where
  toString id := toString id.toNat

end DomainId

/-- Scheduling priority level. -/
structure Priority where
  val : Nat
deriving DecidableEq, Repr, Inhabited

/-- WS-G1: Hash instance for HashMap/HashSet keying. Delegates to Nat hash.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable Priority where
  hash a := hash a.val

namespace Priority

/-- Constructor helper kept explicit for migration ergonomics. -/
@[inline] def ofNat (n : Nat) : Priority := ⟨n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (prio : Priority) : Nat := prio.val

instance : ToString Priority where
  toString prio := toString prio.toNat

/-- **A base priority raised by an inherited boost** — the one answer to the
question priority inheritance asks of every scheduling decision.

Priority inheritance records a raise as an `Option Priority`; a thread runs at
the larger of its base and that raise, and an absent boost leaves the base
alone.  The expression `⟨Nat.max base.val boost.val⟩` under a two-arm `match` was
written out at **eight** sites — four in `effectiveSchedParams`, one each in
`resolveEffectivePrioDeadline`'s callers, the endpoint wake, the scheduler
invariant's bucket reading, and the frozen mirror of the run queue — which is
this project's one-question-two-answers hazard at the size of an expression, and
is how the frozen surface came to answer it a ninth time (`v0.35.28`).

The **base is a parameter** rather than fixed at the thread's own priority,
because it is not always the thread's: a `.bound` thread's base is its
reservation's (`SchedContext.priority`), and a thread-owned base is its TCB's.
Fixing it at the TCB would have covered seven of the eight sites and left the
eighth spelling its own `match` — an abstraction that does not fit its subject
is how a duplicate survives a de-duplication. -/
@[inline] def raisedBy (base : Priority) : Option Priority → Priority
  | none => base
  | some boost => ⟨Nat.max base.val boost.val⟩

/-- `raisedBy` is transparent to `simp`, so a proof that knows the boost reduces
it exactly as it reduced the inline `match` it replaces. -/
@[simp] theorem raisedBy_none (base : Priority) : base.raisedBy none = base := rfl

@[simp] theorem raisedBy_some (base boost : Priority) :
    base.raisedBy (some boost) = ⟨Nat.max base.val boost.val⟩ := rfl

/-- WS-ZA ZA4.7: an optional priority as a scalar code, `0` for none and
`p + 1` for `p`, so a field holding a priority boost stores no `some` cell
(the same encoding as `ThreadId.optCode`). -/
@[inline] def optCode : Option Priority → Nat
  | none => 0
  | some p => p.val + 1

/-- The optional priority a code stands for; inverse of `optCode`. -/
@[inline] def ofOptCode : Nat → Option Priority
  | 0 => none
  | k + 1 => some ⟨k⟩

@[simp] theorem ofOptCode_optCode (o : Option Priority) : ofOptCode (optCode o) = o := by
  cases o <;> rfl

@[simp] theorem optCode_ofOptCode (n : Nat) : optCode (ofOptCode n) = n := by
  cases n <;> rfl

@[simp] theorem ofOptCode_zero : ofOptCode 0 = none := rfl

@[simp] theorem optCode_none : optCode none = 0 := rfl


end Priority

/-- M-03/WS-E6: Scheduling deadline for EDF (Earliest Deadline First) tie-breaking.
A deadline of 0 means "no deadline set" (infinite deadline, lowest urgency among
threads with deadlines). Nonzero values represent relative urgency: lower values
are more urgent. This convention makes the type total without requiring `Option Nat`
and preserves backward compatibility (all existing TCBs default to deadline 0). -/
structure Deadline where
  val : Nat
deriving DecidableEq, Repr, Inhabited

/-- WS-G1: Hash instance for HashMap/HashSet keying. Delegates to Nat hash.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable Deadline where
  hash a := hash a.val

namespace Deadline

@[inline] def ofNat (n : Nat) : Deadline := ⟨n⟩
@[inline] def toNat (d : Deadline) : Nat := d.val

instance : ToString Deadline where
  toString d := toString d.toNat

end Deadline

/-- Interrupt request line identifier. -/
structure Irq where
  val : Nat
deriving DecidableEq, Repr, Inhabited

/-- WS-G1: Hash instance for HashMap/HashSet keying. Delegates to Nat hash.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable Irq where
  hash a := hash a.val

namespace Irq

/-- Constructor helper kept explicit for migration ergonomics. -/
@[inline] def ofNat (n : Nat) : Irq := ⟨n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (irq : Irq) : Nat := irq.val

instance : ToString Irq where
  toString irq := toString irq.toNat

end Irq

/-- Identifier for a service in the kernel's service registry. -/
structure ServiceId where
  val : Nat
deriving DecidableEq, Repr, Inhabited

/-- WS-G1: Hash instance for HashMap/HashSet keying. Delegates to Nat hash.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable ServiceId where
  hash a := hash a.val

namespace ServiceId

/-- Constructor helper kept explicit for migration ergonomics. -/
@[inline] def ofNat (n : Nat) : ServiceId := ⟨n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (id : ServiceId) : Nat := id.val

instance : ToString ServiceId where
  toString id := toString id.toNat

/-- H-06/WS-E3: ID 0 is the reserved sentinel value. -/
@[inline] def isReserved (id : ServiceId) : Bool := id.val = 0

/-- H-06/WS-E3: The sentinel ServiceId (value 0). -/
@[inline] def sentinel : ServiceId := ⟨0⟩

end ServiceId

/-- Identifier for interface specifications in the service registry. -/
structure InterfaceId where
  val : Nat
deriving DecidableEq, Repr, Inhabited

@[inline] instance : Hashable InterfaceId where
  hash a := hash a.val

namespace InterfaceId

@[inline] def ofNat (n : Nat) : InterfaceId := ⟨n⟩
@[inline] def toNat (id : InterfaceId) : Nat := id.val

instance : ToString InterfaceId where
  toString id := toString id.toNat

@[inline] def isReserved (id : InterfaceId) : Bool := id.val = 0
@[inline] def sentinel : InterfaceId := ⟨0⟩

/-- Round-trip: ofNat then toNat is identity. -/
theorem toNat_ofNat (n : Nat) : (InterfaceId.ofNat n).toNat = n := rfl

/-- Round-trip: toNat then ofNat is identity. -/
theorem ofNat_toNat (id : InterfaceId) : InterfaceId.ofNat id.toNat = id := by
  cases id; rfl

end InterfaceId

/-- Scheduling context identifier. SchedContexts are first-class kernel objects
containing CPU budget, period, and replenishment parameters for CBS (Constant
Bandwidth Server) scheduling. Threads are bound to SchedContexts via capabilities. -/
structure SchedContextId where
  val : Nat
deriving DecidableEq, Repr, Inhabited

@[inline] instance : Hashable SchedContextId where
  hash a := hash a.val

namespace SchedContextId

@[inline] def ofNat (n : Nat) : SchedContextId := ⟨n⟩
@[inline] def toNat (id : SchedContextId) : Nat := id.val

/-- Convert SchedContextId to ObjId for object store lookups.

    AJ2-D (M-09): Shares the `ObjId` namespace with `ThreadId.toObjId` —
    both use identity mappings. The object store's functional-map property
    guarantees that each ObjId maps to at most one `KernelObject` variant,
    preventing type confusion. See `typedIdDisjointness` (CrossSubsystem.lean)
    and `retypeFromUntyped_childId_fresh` (Lifecycle/Operations.lean). -/
@[inline] def toObjId (id : SchedContextId) : ObjId := ObjId.ofNat id.toNat

/-- Convert ObjId to SchedContextId. -/
@[inline] def ofObjId (oid : ObjId) : SchedContextId := ⟨oid.toNat⟩

/-- `v0.35.187`: `ofObjId` is a section of `toObjId` — the sibling of
`ThreadId.toObjId_ofObjId`, stated so a stamped identity is provably the key it
was stamped from. -/
@[simp] theorem toObjId_ofObjId (oid : ObjId) : (SchedContextId.ofObjId oid).toObjId = oid := rfl

/-- AF2-B: Checked conversion that rejects the reserved sentinel (value 0).
    Mirrors `ThreadId.toObjIdChecked` for consistency across typed identifier
    conversions. Prefer this at ABI boundaries where ObjId 0 could indicate
    an uninitialized or invalid reference. The unchecked `ofObjId` remains
    available for internal paths where validity is established by context. -/
@[inline] def ofObjIdChecked (oid : ObjId) : Option SchedContextId :=
  if oid.toNat = 0 then .none else .some ⟨oid.toNat⟩

/-- AF2-B: `ofObjIdChecked` agrees with `ofObjId` on non-sentinel inputs. -/
theorem ofObjIdChecked_eq_some_of_nonzero (oid : ObjId)
    (hNonZero : oid.toNat ≠ 0) :
    ofObjIdChecked oid = some (ofObjId oid) := by
  simp [ofObjIdChecked, ofObjId, hNonZero]

/-- AF2-B: `ofObjIdChecked` rejects the sentinel (ObjId with value 0). -/
theorem ofObjIdChecked_sentinel :
    ofObjIdChecked (ObjId.ofNat 0) = none := by
  simp [ofObjIdChecked, ObjId.toNat, ObjId.ofNat]

instance : ToString SchedContextId where
  toString id := toString id.toNat

@[inline] def sentinel : SchedContextId := ⟨0⟩

/-- Round-trip: ofNat then toNat is identity. -/
theorem toNat_ofNat (n : Nat) : (SchedContextId.ofNat n).toNat = n := rfl

/-- Round-trip: toNat then ofNat is identity. -/
theorem ofNat_toNat (id : SchedContextId) : SchedContextId.ofNat id.toNat = id := by
  cases id; rfl

/-- toObjId is injective. -/
theorem toObjId_injective (a b : SchedContextId) (h : a.toObjId = b.toObjId) : a = b := by
  cases a with | mk va => cases b with | mk vb =>
  simp [toObjId, toNat, ObjId.ofNat] at h
  subst h; rfl


/-- WS-ZA ZA6.3: an optional scheduling context as one scalar: `0` for
`none`, `s + 1` for `some s`, as `ThreadId.optCode` (the release queue's links
are stored this way, so writing a present link allocates nothing). -/
@[inline] def optCode : Option SchedContextId → Nat
  | none => 0
  | some s => s.val + 1

/-- The optional scheduling context a code stands for; inverse of `optCode`. -/
@[inline] def ofOptCode : Nat → Option SchedContextId
  | 0 => none
  | k + 1 => some ⟨k⟩

@[simp] theorem ofOptCode_optCode (o : Option SchedContextId) : ofOptCode (optCode o) = o := by
  cases o <;> rfl

@[simp] theorem optCode_ofOptCode (n : Nat) : optCode (ofOptCode n) = n := by
  cases n <;> rfl

@[simp] theorem ofOptCode_zero : ofOptCode 0 = none := rfl

end SchedContextId

/-- Reply object identifier. WS-SM SM6.D: Reply objects are first-class kernel
objects carrying the `Call`/`Reply` IPC linkage — the back-link to the blocked
caller TCB, the donated SchedContext (MCS), and the reply-stack link for nested
calls. A single-use reply capability (`CapTarget.replyCap`) names a `ReplyId`;
replying consumes the linkage (`Reply.caller := none`). Mirrors `SchedContextId`:
shares the `ObjId` namespace via an identity mapping, with the object store's
functional-map property preventing type confusion. -/
structure ReplyId where
  val : Nat
deriving DecidableEq, Repr, Inhabited

@[inline] instance : Hashable ReplyId where
  hash a := hash a.val

namespace ReplyId

@[inline] def ofNat (n : Nat) : ReplyId := ⟨n⟩
@[inline] def toNat (id : ReplyId) : Nat := id.val

/-- Convert ReplyId to ObjId for object store lookups.  Shares the `ObjId`
    namespace with the other typed identifiers via the identity mapping; the
    object store's functional-map property guarantees that each ObjId maps to at
    most one `KernelObject` variant, preventing type confusion.  See
    `typedIdDisjointness` (CrossSubsystem.lean). -/
@[inline] def toObjId (id : ReplyId) : ObjId := ObjId.ofNat id.toNat

/-- Convert ObjId to ReplyId. -/
@[inline] def ofObjId (oid : ObjId) : ReplyId := ⟨oid.toNat⟩

/-- An optional reply object as one scalar: `0` for `none`, `r + 1` for
`some r`, as `ThreadId.optCode` (WS-ZA ZA4.7).  A bijection with
`Option ReplyId`, so a field stored as a code and read through `ofOptCode` has
exactly the values the `Option` field had, and writing a present reply builds
no cell. -/
@[inline] def optCode : Option ReplyId → Nat
  | none => 0
  | some r => r.val + 1

/-- The optional reply object a code stands for; inverse of `optCode`. -/
@[inline] def ofOptCode : Nat → Option ReplyId
  | 0 => none
  | k + 1 => some ⟨k⟩

@[simp] theorem ofOptCode_optCode (o : Option ReplyId) : ofOptCode (optCode o) = o := by
  cases o <;> rfl

@[simp] theorem optCode_ofOptCode (n : Nat) : optCode (ofOptCode n) = n := by
  cases n <;> rfl

@[simp] theorem ofOptCode_zero : ofOptCode 0 = none := rfl

@[simp] theorem optCode_none : optCode none = 0 := rfl

@[simp] theorem ofOptCode_eq_none_iff (n : Nat) : ofOptCode n = none ↔ n = 0 := by
  cases n <;> simp [ofOptCode]

@[simp] theorem ofOptCode_eq_some_iff (n : Nat) (r : ReplyId) :
    ofOptCode n = some r ↔ n = r.val + 1 := by
  cases n with
  | zero => simp [ofOptCode]
  | succ k => cases r; simp [ofOptCode]

theorem optCode_injective {a b : Option ReplyId} (h : optCode a = optCode b) : a = b := by
  rw [← ofOptCode_optCode a, h, ofOptCode_optCode]

/-- `v0.35.187`: `ofObjId` is a section of `toObjId` — the sibling of
`ThreadId.toObjId_ofObjId`, stated so a stamped identity is provably the key it
was stamped from. -/
@[simp] theorem toObjId_ofObjId (oid : ObjId) : (ReplyId.ofObjId oid).toObjId = oid := rfl

/-- Checked conversion that rejects the reserved sentinel (value 0).  Mirrors
    `SchedContextId.ofObjIdChecked`.  Prefer this at ABI boundaries where ObjId 0
    could indicate an uninitialized or invalid reference.  The unchecked
    `ofObjId` remains available for internal paths where validity is established
    by context. -/
@[inline] def ofObjIdChecked (oid : ObjId) : Option ReplyId :=
  if oid.toNat = 0 then .none else .some ⟨oid.toNat⟩

/-- `ofObjIdChecked` agrees with `ofObjId` on non-sentinel inputs. -/
theorem ofObjIdChecked_eq_some_of_nonzero (oid : ObjId)
    (hNonZero : oid.toNat ≠ 0) :
    ofObjIdChecked oid = some (ofObjId oid) := by
  simp [ofObjIdChecked, ofObjId, hNonZero]

/-- `ofObjIdChecked` rejects the sentinel (ObjId with value 0). -/
theorem ofObjIdChecked_sentinel :
    ofObjIdChecked (ObjId.ofNat 0) = none := by
  simp [ofObjIdChecked, ObjId.toNat, ObjId.ofNat]

instance : ToString ReplyId where
  toString id := toString id.toNat

@[inline] def sentinel : ReplyId := ⟨0⟩

/-- Round-trip: ofNat then toNat is identity. -/
theorem toNat_ofNat (n : Nat) : (ReplyId.ofNat n).toNat = n := rfl

/-- Round-trip: toNat then ofNat is identity. -/
theorem ofNat_toNat (id : ReplyId) : ReplyId.ofNat id.toNat = id := by
  cases id; rfl

/-- toObjId is injective. -/
theorem toObjId_injective (a b : ReplyId) (h : a.toObjId = b.toObjId) : a = b := by
  cases a with | mk va => cases b with | mk vb =>
  simp [toObjId, toNat, ObjId.ofNat] at h
  subst h; rfl

end ReplyId

/-! ### Machine-word bounds (hoisted before `CPtr`/`Slot` so both can
    delegate their hardware-width predicate to `isWord64Dec` — AN2-F.1 /
    FND-M01). These constants are used throughout the kernel to assert
    that identifiers, badges, and addresses fit in one hardware word
    on the target platform. -/

/-- WS-F5/D1a: Machine word width in bits. ARM64 target = 64.
    Badge values and notification bitmasks are bounded to this width. -/
def machineWordBits : Nat := 64

/-- WS-F5/D1a: Maximum value representable in one machine word. -/
def machineWordMax : Nat := 2 ^ machineWordBits

/-- R7-C/L-03: Predicate asserting a natural number fits in one machine word.
    Hardware registers, virtual addresses, and physical addresses are 64-bit
    values. This predicate is used as a refinement in invariants — the underlying
    types keep `Nat` for proof ergonomics, but hardware-bound operations should
    ensure `isWord64` holds. -/
@[inline] def isWord64 (n : Nat) : Prop := n < machineWordMax

/-- R7-C/L-03: Decidable `isWord64` check for runtime use. -/
@[inline] def isWord64Dec (n : Nat) : Bool := n < machineWordMax

/-- R7-C/L-03: `isWord64Dec` reflects `isWord64`. -/
theorem isWord64Dec_iff (n : Nat) : isWord64Dec n = true ↔ isWord64 n := by
  simp [isWord64Dec, isWord64]

/-! ### A machine word against a number (WS-SX SX1.3)

A register word compared with a `Nat` bound, decided on the word: the bound is
reduced to a word only when it is below `2 ^ 64`, so no `Nat` of the word is
built.  A word `≥ 2 ^ 63` as a `Nat` is a heap number, so a check of a full-width
user word that converted it first allocated. -/

/-- `w.toNat < n`, decided on the word (`wordLtNat_iff`). -/
@[inline] def wordLtNat (w : UInt64) (n : Nat) : Bool :=
  if n < UInt64.size then decide (w < UInt64.ofNat n) else true

theorem wordLtNat_iff (w : UInt64) (n : Nat) : wordLtNat w n = true ↔ w.toNat < n := by
  unfold wordLtNat
  by_cases h : n < UInt64.size
  · have hn : (UInt64.ofNat n).toNat = n := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h
    simp only [h, ↓reduceIte, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hn]
  · simp only [h, ↓reduceIte, true_iff]
    exact Nat.lt_of_lt_of_le (UInt64.toNat_lt_size w) (Nat.le_of_not_lt h)

theorem wordLtNat_eq_decide (w : UInt64) (n : Nat) : wordLtNat w n = decide (w.toNat < n) := by
  by_cases h : w.toNat < n
  · rw [(wordLtNat_iff w n).mpr h, decide_eq_true h]
  · rw [decide_eq_false h]
    cases hw : wordLtNat w n
    · rfl
    · exact absurd ((wordLtNat_iff w n).mp hw) h

/-- `n ≤ w.toNat`, decided on the word. -/
@[inline] def natLeWord (n : Nat) (w : UInt64) : Bool := !wordLtNat w n

theorem natLeWord_eq_decide (n : Nat) (w : UInt64) : natLeWord n w = decide (n ≤ w.toNat) := by
  unfold natLeWord
  rw [wordLtNat_eq_decide]
  by_cases h : w.toNat < n
  · rw [decide_eq_true h, decide_eq_false (Nat.not_le.mpr h)]; rfl
  · rw [decide_eq_false h, decide_eq_true (Nat.le_of_not_lt h)]; rfl

/-- Capability-space pointer value.

    AN2-B.1 / H-13 (Theme 4.3): The `mk` constructor is `private`. External
    callers must use `CPtr.ofNat` (unbounded) or `CPtr.ofNat?` (word-bounded
    smart constructor). This forecloses accidental `CPtr.mk (2^64)` that
    would exceed hardware width. -/
structure CPtr where
  private mk ::
  /-- The address's machine word.  WS-ZA ZA4.8: a `UInt64`, as a register
  carries it, so an address of any value is a scalar — a `Nat` field made a
  heap number of every address `≥ 2^63`, and a syscall naming one allocated. -/
  word : UInt64
deriving DecidableEq, Repr

/-- AN2-B.1: Manual `Inhabited` (deriving requires public constructor). -/
instance : Inhabited CPtr := ⟨⟨0⟩⟩

/-- WS-G1: Hash instance for HashMap/HashSet keying: the word itself, which is
    `hash` of the address's value (`Nat`'s hash is the value as a word).
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable CPtr where
  hash a := hash a.word

namespace CPtr

/-- The address's value as a number. -/
@[inline] def val (ptr : CPtr) : Nat := ptr.word.toNat

/-- WS-ZA ZA4.8: the address a register's word names. -/
@[inline] def ofWord (w : UInt64) : CPtr := ⟨w⟩

/-- Smart constructor: the number reduced to a word, as a 64-bit register
    holds it (`toNat_ofNat`: exact below `2^64`). -/
@[inline] def ofNat (n : Nat) : CPtr := ⟨UInt64.ofNat n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (ptr : CPtr) : Nat := ptr.val

instance : ToString CPtr where
  toString ptr := toString ptr.toNat

/-- WS-E4 preparation: CPtr 0 corresponds to seL4_CapNull (null capability pointer).
    Sentinel infrastructure parallels ObjId/ThreadId/ServiceId. -/
@[inline] def isReserved (ptr : CPtr) : Bool := ptr.word = 0

/-- The null capability pointer (CPtr 0), analogous to seL4_CapNull. -/
@[inline] def sentinel : CPtr := ⟨0⟩

theorem default_eq_sentinel : (default : CPtr) = CPtr.sentinel := rfl

theorem sentinel_isReserved : CPtr.sentinel.isReserved = true := rfl

/-- V4-L/L-FND-4: A CPtr is hardware-representable if its value fits in 64 bits.
    Hardware decode paths should validate this before passing to kernel operations.

    AN2-F.1 / FND-M01: Delegates to `isWord64Dec` (hoisted above `CPtr` in this
    file). The delegation ensures future drift between the two predicates is
    impossible — any adjustment to `machineWordMax` propagates automatically. -/
@[inline] def isWord64Bounded (ptr : CPtr) : Bool := isWord64Dec ptr.val

end CPtr

/-- Slot index within a CNode.

    AN2-B.2 / H-13 (Theme 4.3): The `mk` constructor is `private`. External
    callers must use `Slot.ofNat`. -/
structure Slot where
  private mk ::
  val : Nat
deriving DecidableEq, Repr

/-- AN2-B.2: Manual `Inhabited`. -/
instance : Inhabited Slot := ⟨⟨0⟩⟩

/-- WS-G1: Hash instance for HashMap/HashSet keying. Delegates to Nat hash.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable Slot where
  hash a := hash a.val

namespace Slot

/-- Smart constructor — accepts any `Nat`. Pre-existing migration helper;
    remains the default construction API for external callers. -/
@[inline] def ofNat (n : Nat) : Slot := ⟨n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (slot : Slot) : Nat := slot.val

instance : ToString Slot where
  toString slot := toString slot.toNat

/-- V4-L/L-FND-4: A Slot is hardware-representable if its value fits in 64 bits.
    Hardware decode paths should validate this before passing to kernel operations.

    AN2-F.1 / FND-M01: Delegates to `isWord64Dec` — see `CPtr.isWord64Bounded`
    for rationale. -/
@[inline] def isWord64Bounded (slot : Slot) : Bool := isWord64Dec slot.val

end Slot

/-! ### Two words in one (WS-UC UC4)

A CNode slot names two words, its CNode and its slot.  A capability target that
names one is held as a single word, so every target constructor is one word
and a copy writes any target over any other in place (`CapTarget.copyOver`).
The pairing is Cantor's: a bijection of `Nat × Nat` onto `Nat` whose value is
small whenever both words are, so a pair of small words is a boxed scalar,
never a heap number. -/

/-- The `w`th triangular number, `0 + 1 + ⋯ + w`, stated by its steps; the
compiled form is the closed one (`triNum_eq_impl`). -/
noncomputable def triNum : Nat → Nat
  | 0 => 0
  | w + 1 => triNum w + (w + 1)

theorem triNum_succ (w : Nat) : triNum (w + 1) = triNum w + (w + 1) := rfl

theorem le_triNum_succ (w : Nat) : w + 1 ≤ triNum (w + 1) := by
  rw [triNum_succ]; omega

theorem triNum_mono {w w' : Nat} (h : w ≤ w') : triNum w ≤ triNum w' := by
  induction w' with
  | zero => have : w = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge k w with hk | hk
    · have : w = k + 1 := by omega
      subst this; exact Nat.le_refl _
    · have := ih hk; rw [triNum_succ]; omega

theorem two_mul_triNum (w : Nat) : 2 * triNum w = w * (w + 1) := by
  induction w with
  | zero => rfl
  | succ k ih =>
    rw [triNum_succ, Nat.mul_add, ih, Nat.mul_succ (k + 1) (k + 1), Nat.mul_succ (k + 1) k,
      Nat.mul_succ k k, Nat.succ_mul k k]
    generalize k * k = m
    omega

/-- `triNum`'s closed form, `w·(w+1)/2`. -/
def triNumImpl (w : Nat) : Nat := w * (w + 1) / 2

@[csimp] theorem triNum_eq_impl : @triNum = @triNumImpl := by
  funext w; unfold triNumImpl; rw [← two_mul_triNum]; omega

/-- The word of the pair `(a, b)`: `triNum (a + b) + b`. -/
def pairWords (a b : Nat) : Nat := triNum (a + b) + b

/-- The greatest `w` with `triNum w ≤ n`, searched upward from `w` with `fuel` steps. -/
def triRootFrom (n : Nat) : Nat → Nat → Nat
  | 0, w => w
  | fuel + 1, w => if triNum (w + 1) ≤ n then triRootFrom n fuel (w + 1) else w

/-- The greatest `w` with `triNum w ≤ n`. -/
def triRoot (n : Nat) : Nat := triRootFrom n (n + 1) 0

/-- The pair a word stands for (`pairWords`'s inverse, `unpairWord_pairWords`). -/
def unpairWord (n : Nat) : Nat × Nat :=
  let w := triRoot n
  (w - (n - triNum w), n - triNum w)

theorem triRootFrom_spec (n : Nat) : ∀ fuel w, triNum w ≤ n → n + 1 ≤ fuel + w →
    triNum (triRootFrom n fuel w) ≤ n ∧ n < triNum (triRootFrom n fuel w + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro w hw hf
    have := le_triNum_succ w
    exact ⟨hw, by simp only [triRootFrom]; omega⟩
  | succ k ih =>
    intro w hw hf
    simp only [triRootFrom]
    split
    · exact ih (w + 1) (by assumption) (by omega)
    · exact ⟨hw, by omega⟩

theorem triRoot_spec (n : Nat) : triNum (triRoot n) ≤ n ∧ n < triNum (triRoot n + 1) :=
  triRootFrom_spec n (n + 1) 0 (by simp [triNum]) (by omega)

theorem triRoot_unique {n w : Nat} (h1 : triNum w ≤ n) (h2 : n < triNum (w + 1)) :
    triRoot n = w := by
  obtain ⟨r1, r2⟩ := triRoot_spec n
  rcases Nat.lt_trichotomy (triRoot n) w with h | h | h
  · have := triNum_mono (show triRoot n + 1 ≤ w by omega); omega
  · exact h
  · have := triNum_mono (show w + 1 ≤ triRoot n by omega); omega

theorem unpairWord_pairWords (a b : Nat) : unpairWord (pairWords a b) = (a, b) := by
  have hr : triRoot (pairWords a b) = a + b :=
    triRoot_unique (by unfold pairWords; omega) (by unfold pairWords; rw [triNum_succ]; omega)
  unfold unpairWord
  simp only [hr]
  unfold pairWords
  ext <;> simp <;> omega

theorem pairWords_unpairWord (n : Nat) :
    pairWords (unpairWord n).1 (unpairWord n).2 = n := by
  obtain ⟨r1, r2⟩ := triRoot_spec n
  rw [triNum_succ] at r2
  simp only [unpairWord, pairWords]
  have : triRoot n - (n - triNum (triRoot n)) + (n - triNum (triRoot n)) = triRoot n := by omega
  rw [this]; omega

theorem pairWords_inj {a b a' b' : Nat} (h : pairWords a b = pairWords a' b') : a = a' ∧ b = b' := by
  have := congrArg unpairWord h
  rw [unpairWord_pairWords, unpairWord_pairWords] at this
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩


/-- AN2-F.1 / FND-M01: `CPtr.isWord64Bounded` reduces definitionally to
    `isWord64Dec ptr.val` — `isWord64Bounded` is implemented as the
    delegation itself (see `CPtr.isWord64Bounded` above). This theorem
    records the equivalence for call sites that still want the explicit
    rewrite form. -/
theorem CPtr.isWord64Bounded_eq_isWord64Dec (ptr : CPtr) :
    CPtr.isWord64Bounded ptr = isWord64Dec ptr.val := rfl

/-- AN2-F.1 / FND-M01: `Slot.isWord64Bounded` reduces definitionally to
    `isWord64Dec slot.val`. -/
theorem Slot.isWord64Bounded_eq_isWord64Dec (slot : Slot) :
    Slot.isWord64Bounded slot = isWord64Dec slot.val := rfl

-- AN2-A / H-13: Badge constructor is `private` to force every external
-- consumer through a smart constructor (`ofWord`, `ofNatMasked`, `ofNat`,
-- `zero`, or `ofUInt64Pair`). Direct `Badge.mk` calls outside the `Badge`
-- namespace are rejected by the elaborator.
-- Pattern matches `AccessRightSet` (AJ2-A) and `CapDerivationTree`.
--
-- WS-ZA ZA4.2: the badge is a `UInt64` word, exactly seL4's 64-bit badge
-- (`seL4_Word`), so the hardware bound holds by type (`valid_of_word`) and the
-- Rust side's `u64` crosses the FFI boundary unchanged.  `Badge.val` reads the
-- word as a `Nat` for proofs; `Badge.ofNatMasked` reduces a `Nat` modulo
-- `2^64`.  BadgeOverflowSuite.lean (AG9-E) validates the Nat/UInt64 round trip.

/-- Endpoint or notification badge value.
    WS-F5/D1a: Values are logically bounded to `machineWordBits` (64) bits.
    The `valid` predicate asserts word-boundedness; `ofNatMasked` enforces it
    at construction.

    AN2-A / H-13: The `mk` constructor is `private`. External callers must use
    one of the public smart constructors (`ofNatMasked`, `ofNat`, `zero`,
    `ofUInt64Pair`). -/
structure Badge where
  private mk ::
  /-- The badge's machine word.  WS-ZA ZA4.2: a `UInt64`, so a badge of any
  value is a scalar — a `Nat` field made a heap number of every badge
  `≥ 2^63`, and a signal carrying one allocated. -/
  word : UInt64
deriving DecidableEq, Repr

/-- AN2-A / H-13: Manual `Inhabited` instance — `deriving Inhabited` requires
    a public constructor. The default value is the zero badge. -/
instance : Inhabited Badge := ⟨⟨0⟩⟩

/-- WS-G1: Hash instance for HashMap/HashSet keying: the word itself, which is
    `hash` of the badge's value (`Nat`'s hash is the value as a word).
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable Badge where
  hash a := hash a.word

namespace Badge

/-- WS-ZA ZA5.3 part 6: the badge a word and a flag stand for, `none` when the
flag is clear: how a capability (`Capability.badgeWord`, `badged`) and a blocked
sender (`TCB.ipcBadge`, `ipcBadged`) hold one, so a path that hands the two on
builds no `Option`. -/
@[inline] def opt (w : Badge) (b : Bool) : Option Badge := if b then some w else none

/-- The badge's value as a number. -/
@[inline] def val (badge : Badge) : Nat := badge.word.toNat

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (badge : Badge) : Nat := badge.val

/-- WS-F5/D1a: A badge is valid if its value fits in one machine word. -/
@[inline] def valid (badge : Badge) : Prop := badge.val < machineWordMax

/-- WS-F5/D1a: Decidable validity check for runtime use. -/
@[inline] def isValid (badge : Badge) : Bool := badge.val < machineWordMax

/-- WS-ZA ZA4.2: every badge is valid — its value is a machine word's. -/
theorem valid_of_word (badge : Badge) : badge.valid := by
  unfold valid val machineWordMax machineWordBits
  exact badge.word.toNat_lt

/-- AN2-A / H-13: Canonical zero badge (valid by construction). -/
@[inline] def zero : Badge := ⟨0⟩

/-- WS-ZA ZA5.3 part 6: the word of an optional badge (`zero` for none), as a
capability's `badgeWord` holds it beside its `badged` flag. -/
@[inline] def ofOption : Option Badge → Badge
  | some b => b
  | none => zero

/-- The badge of value 0 is the zero badge. -/
theorem eq_zero_of_val_eq_zero {b : Badge} (h : b.val = 0) : b = zero := by
  obtain ⟨w⟩ := b
  unfold val at h; unfold zero; congr
  exact UInt64.toNat_inj.mp (by simpa using h)

/-- AN2-A / H-13: `Badge.zero` is always valid. The zero badge is
    the canonical "no-badge" sentinel used by the kernel ABI when
    a capability is minted without a caller-supplied badge. -/
theorem zero_valid : Badge.zero.valid := valid_of_word _

/-- AN2-A / H-13: `Badge.zero.toNat = 0` (projection of the canonical
    zero badge). -/
@[simp] theorem zero_toNat : Badge.zero.toNat = 0 := rfl

/-- WS-ZA ZA4.2: the badge holding a machine word, as a register carries it. -/
@[inline] def ofWord (w : UInt64) : Badge := ⟨w⟩

@[simp] theorem ofWord_val (w : UInt64) : (ofWord w).val = w.toNat := rfl

/-- AN2-A / H-13: Construct a badge from a `Nat` that is already
    word-bounded, carrying the bound as a proof. Prefer this over
    `ofNatMasked` when the caller has a pre-validated input (e.g. decoded
    from a `UInt64`). -/
@[inline] def ofNat (n : Nat) (_h : n < machineWordMax := by decide) : Badge :=
  ⟨UInt64.ofNat n⟩

/-- AN2-A / H-13: `Badge.ofNat n h` produces a badge whose underlying
    value is exactly `n` (no masking). -/
@[simp] theorem ofNat_toNat (n : Nat) (h : n < machineWordMax) :
    (Badge.ofNat n h).toNat = n := by
  unfold Badge.ofNat toNat val
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by simpa [machineWordMax, machineWordBits] using h)

/-- AN2-A / H-13: `Badge.ofNat n h` is valid — the bound `h` is the
    witness. -/
theorem ofNat_valid (n : Nat) (h : n < machineWordMax) :
    (Badge.ofNat n h).valid := valid_of_word _

/-- WS-F5/D1a: Construct a badge with word-size truncation, matching seL4's
    silent word-truncation semantics on 64-bit platforms. -/
@[inline] def ofNatMasked (n : Nat) : Badge := ⟨UInt64.ofNat n⟩

/-- `ofNatMasked`'s value: the number reduced to a word. -/
theorem ofNatMasked_val (n : Nat) : (ofNatMasked n).val = n % machineWordMax := by
  unfold ofNatMasked val machineWordMax machineWordBits
  exact UInt64.toNat_ofNat'

/-- WS-ZA ZA4.2: a word's badge is the masked badge of its value. -/
theorem ofWord_eq_ofNatMasked (w : UInt64) : ofWord w = ofNatMasked w.toNat := by
  unfold ofWord ofNatMasked
  rw [UInt64.ofNat_toNat]

/-- WS-F5/D1b: Bitwise OR combiner for badge accumulation, on the words, as
    seL4's notification word ORs a signal's badge in.  The OR of two words is a
    word, so nothing is truncated (`bor_eq_ofNatMasked`: the masked OR of the
    values, the specification's form). -/
@[inline] def bor (a b : Badge) : Badge := ⟨a.word ||| b.word⟩

/-- WS-ZA ZA4.2: `bor` is the masked OR of the badges' values. -/
theorem bor_eq_ofNatMasked (a b : Badge) : bor a b = ofNatMasked (a.val ||| b.val) := by
  unfold bor ofNatMasked val
  rw [← UInt64.toNat_or, UInt64.ofNat_toNat]

/-- WS-F5/D1a: `ofNatMasked` always produces a valid badge. -/
theorem ofNatMasked_valid (n : Nat) : (ofNatMasked n).valid := valid_of_word _

/-- WS-F5/D1b: `bor` preserves validity — OR of two word-bounded values
    is word-bounded. -/
theorem bor_valid (a b : Badge) : (bor a b).valid := valid_of_word _

/-- WS-F5/D1b: Badge OR is commutative. -/
theorem bor_comm (a b : Badge) : bor a b = bor b a := by
  unfold bor
  rw [UInt64.or_comm]

/-- WS-F5/D1b: Badge OR is idempotent. -/
theorem bor_idempotent (a : Badge) : bor a a = ofNatMasked a.val := by
  unfold bor ofNatMasked val
  rw [UInt64.or_self, UInt64.ofNat_toNat]

/-- R6-B: `ofNatMasked` with a small literal that fits in one word is
    identity — the modulus is a no-op. -/
theorem ofNatMasked_lt_eq {n : Nat} (h : n < machineWordMax) :
    (ofNatMasked n).val = n := by
  rw [ofNatMasked_val]
  exact Nat.mod_eq_of_lt h

/-- AN2-E / H-12: OR two `UInt64` values into a `Badge`: the OR is on the
    words, so the value never exceeds `2^64` (audit H-12). -/
@[inline] def ofUInt64Pair (a b : UInt64) : Badge :=
  ⟨a ||| b⟩

/-- AN2-E / H-12: `ofUInt64Pair` is valid by construction — no truncation
    occurs. -/
theorem ofUInt64Pair_valid (a b : UInt64) : (ofUInt64Pair a b).valid := valid_of_word _

/-- AN2-E / H-12: `ofUInt64Pair` is commutative. -/
theorem ofUInt64Pair_comm (a b : UInt64) :
    ofUInt64Pair a b = ofUInt64Pair b a := by
  unfold ofUInt64Pair
  rw [UInt64.or_comm]

/-- AN2-E / H-12: `ofUInt64Pair` with a zero argument projects the other
    argument's `toNat` directly. -/
theorem ofUInt64Pair_zero_right (a : UInt64) :
    (ofUInt64Pair a 0).toNat = a.toNat := by
  unfold ofUInt64Pair toNat val
  simp

instance : ToString Badge where
  toString badge := toString badge.toNat

end Badge

/-- Address-space identifier. -/
structure ASID where
  val : Nat
deriving DecidableEq, Repr, Inhabited

/-- WS-G1: Hash instance for HashMap/HashSet keying. Delegates to Nat hash.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable ASID where
  hash a := hash a.val

namespace ASID

/-- Constructor helper kept explicit for migration ergonomics. -/
@[inline] def ofNat (n : Nat) : ASID := ⟨n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (asid : ASID) : Nat := asid.val

/-- U2-G/U-H08: An ASID is valid for a given config if it lies within [0, maxASID).
    ARM64 uses 16-bit ASIDs (maxASID = 65536). -/
@[inline] def isValidForConfig (asid : ASID) (maxASID : Nat) : Bool := asid.val < maxASID

instance : ToString ASID where
  toString asid := toString asid.toNat

end ASID

/-- Virtual-memory address in the abstract model.

    AN2-B.3 / H-13 (Theme 4.3): The `mk` constructor is `private`. External
    callers must use `VAddr.ofNat`. Combined with `isCanonical` (ARM64
    48-bit canonical-form check), this gates the abstract-address entry
    points to the kernel. -/
structure VAddr where
  private mk ::
  val : Nat
deriving DecidableEq, Repr

/-- AN2-B.3: Manual `Inhabited`. -/
instance : Inhabited VAddr := ⟨⟨0⟩⟩

/-- WS-G1: Hash instance for HashMap/HashSet keying. Delegates to Nat hash.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable VAddr where
  hash a := hash a.val

namespace VAddr

/-- Smart constructor — accepts any `Nat`. Pre-existing migration helper;
    remains the default construction API for external callers. -/
@[inline] def ofNat (n : Nat) : VAddr := ⟨n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (addr : VAddr) : Nat := addr.val

/-- U2-A/U-H06: ARM64 canonical address bound — 48-bit virtual address space.
    ARMv8-A with 4-level page tables supports [0, 2^48) for user-space addresses. -/
def canonicalBound : Nat := 2^48

/-- U2-A/U-H06: A virtual address is canonical if it lies within [0, 2^48).
    Non-canonical addresses would fault on ARM64 hardware. -/
@[inline] def isCanonical (addr : VAddr) : Bool := addr.val < canonicalBound

/-- **WS-BP BP7.2**: the lowest virtual address a thread's address space may
    map.  A thread's translation root is installed in `TTBR0_EL1` beside the
    kernel's own window: level-0 entry 0 of every user root is the kernel's
    boot-map subtree (EL1-only), so a user mapping lives at level-0 index 1 or
    above — at or beyond `2^39`, the reach of one level-0 entry. -/
def userWindowBase : Nat := 2^39

/-- **WS-BP BP7.2**: a virtual address a thread's address space may translate
    — at or beyond `userWindowBase` and canonical, so its walk never enters the
    level-0 slot the kernel window holds. -/
@[inline] def inUserWindow (addr : VAddr) : Bool :=
  userWindowBase ≤ addr.val && addr.val < canonicalBound

instance : ToString VAddr where
  toString addr := toString addr.toNat

end VAddr

/-- D3-C: IPC buffer alignment requirement in bytes, which is also the
    buffer's size.  Matches seL4's 64-bit `seL4_IPCBufferSizeBits = 10`
    (2^10 = 1024 bytes; the 9 is the 32-bit value).  The buffer (116 overflow
    words, the user-data word and three capability words, 960 bytes) is
    aligned to its size, which divides the 4 KiB page, so it lies in one frame
    and the kernel reads and writes its message registers without crossing a
    page boundary (`IpcBufferValidation.ipcBuffer_within_page`). -/
def ipcBufferAlignment : Nat := 1024

/-- ARMv8-A 4 KiB translation granule, in bytes — the unit every page mapping
    is expressed in.

    Lives here, below both `Model` and `Kernel.Architecture`, so the two layers
    that must agree on it share one definition rather than a copy each:
    `VSpaceRoot.mapPage` (which refuses to install a mapping whose physical
    address is not a multiple of this) and `Kernel.Architecture.pageBytes`
    (which the SM7.D cache-maintenance operands are expressed in) both read it.

    **Why alignment is enforced structurally** (PR #845 review, P2): ARMv8
    block/page descriptors carry only the aligned base, and both HAL cache
    loops (`ic_invalidate_page_inner_shareable`,
    `unify_instruction_page_inner_shareable`) round their operand *down* to the
    containing page.  A mapping carrying an unaligned physical address would
    therefore make the model record maintenance against an address the machine
    never acts on.  An unaligned page mapping is meaningless on ARMv8, so the
    constructors reject it rather than normalising it. -/
def pageBytes : Nat := 4096

/-- The base address of the page containing `va`.

    Translation on ARMv8 is *page-granular*: the walk resolves the containing
    page, and the low bits select a byte within it.  Anything that resolves a
    byte address through a page table must therefore split it here rather than
    handing the raw address to a page-keyed structure — `VSpaceRoot.mappings`
    is keyed by the page base (`VSpaceRoot.mapPage` refuses to install any
    other key), so a lookup at an unsplit byte address misses for every offset
    except zero.

    Lives beside `pageBytes` so that the read side and the TLB-fill side share
    one definition: a fill must cache the page the read actually walked, and
    two copies of this arithmetic could drift apart. -/
def VAddr.pageBase (va : VAddr) : VAddr :=
  VAddr.ofNat (va.toNat / pageBytes * pageBytes)

/-- The byte offset of `va` within its containing page — the low bits that
    translation carries through unchanged from virtual to physical. -/
def VAddr.pageOffset (va : VAddr) : Nat :=
  va.toNat % pageBytes

/-- The page base is page-aligned — the property that makes it a legal
    `VSpaceRoot.mappings` key, and (since `tlbEntryMatches` compares virtual
    addresses for *equality*, not containment) the property that makes a TLB
    entry keyed at it reachable by a page invalidation for the same page. -/
theorem VAddr.pageBase_aligned (va : VAddr) :
    (VAddr.pageBase va).toNat % pageBytes = 0 := by
  simp [VAddr.pageBase, VAddr.ofNat, VAddr.toNat, pageBytes, Nat.mul_mod_left]

/-- Splitting an address and recombining the halves is the identity: the page
    base plus the intra-page offset is the original address. -/
theorem VAddr.pageBase_add_pageOffset (va : VAddr) :
    (VAddr.pageBase va).toNat + VAddr.pageOffset va = va.toNat := by
  unfold VAddr.pageBase VAddr.pageOffset
  simp only [VAddr.ofNat, VAddr.toNat]
  exact Nat.div_add_mod' va.val pageBytes

/-- An already-aligned address is its own page base — so a page-aligned IPC
    buffer's slot 0 resolves exactly as it did before the split was
    introduced (the compatibility direction for existing callers). -/
theorem VAddr.pageBase_of_aligned {va : VAddr}
    (h : va.toNat % pageBytes = 0) : VAddr.pageBase va = va := by
  have harith : va.val / pageBytes * pageBytes = va.val :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  unfold VAddr.pageBase VAddr.ofNat VAddr.toNat
  rw [harith]

/-- Physical-memory address in the abstract model.

    AN2-B.4 / H-13 (Theme 4.3): The `mk` constructor is `private`. External
    callers must use `PAddr.ofNat`. Validation against the platform's
    `physicalAddressWidth` (e.g. `vspaceMapPageCheckedWithFlushFromState`)
    remains the caller's obligation —
    production decode paths must gate against `2^physicalAddressWidth`
    before accepting a raw ABI word. -/
structure PAddr where
  private mk ::
  val : Nat
deriving DecidableEq, Repr

/-- AN2-B.4: Manual `Inhabited`. -/
instance : Inhabited PAddr := ⟨⟨0⟩⟩

/-- WS-G1: Hash instance for HashMap/HashSet keying. Delegates to Nat hash.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable PAddr where
  hash a := hash a.val

namespace PAddr

/-- Smart constructor — accepts any `Nat`. Pre-existing migration helper;
    remains the default construction API for external callers. -/
@[inline] def ofNat (n : Nat) : PAddr := ⟨n⟩

/-- Projection helper kept explicit for migration ergonomics. -/
@[inline] def toNat (addr : PAddr) : Nat := addr.val

instance : ToString PAddr where
  toString addr := toString addr.toNat

end PAddr

/-- A tiny state/error monad used for executable kernel skeletons. -/
abbrev KernelM (σ ε α : Type) := σ → Except ε (α × σ)

namespace KernelM

def pure {σ ε α : Type} (a : α) : KernelM σ ε α :=
  fun s => Except.ok (a, s)

def bind {σ ε α β : Type} (m : KernelM σ ε α) (f : α → KernelM σ ε β) : KernelM σ ε β :=
  fun s =>
    match m s with
    | .error e => .error e
    | .ok (a, s') => f a s'

instance {σ ε : Type} : Monad (KernelM σ ε) where
  pure := pure
  bind := bind

end KernelM

-- ============================================================================
-- L-03/WS-E6: Standard monad helpers for KernelM
-- ============================================================================

namespace KernelM

-- WS-H14b: LawfulMonad instance for KernelM

/-- WS-H14b: Right identity — `m >>= pure = m`. -/
theorem bind_pure_law {σ ε α : Type} (m : KernelM σ ε α) :
    bind m pure = m := by
  funext s
  simp only [bind, pure]
  cases m s with
  | error e => rfl
  | ok p => rfl

/-- WS-H14b: Associativity — `(m >>= f) >>= g = m >>= (fun x => f x >>= g)`. -/
theorem bind_assoc_law {σ ε α β γ : Type}
    (m : KernelM σ ε α) (f : α → KernelM σ ε β) (g : β → KernelM σ ε γ) :
    bind (bind m f) g = bind m (fun x => bind (f x) g) := by
  funext s
  simp only [bind]
  cases m s with
  | error e => rfl
  | ok p => rfl

instance instLawfulMonad {σ ε : Type} : LawfulMonad (KernelM σ ε) where
  map_const := by intros; rfl
  id_map f := by
    show bind f (pure ∘ id) = f
    exact bind_pure_law f
  seqLeft_eq f g := by
    funext s
    simp only [bind, pure, SeqLeft.seqLeft, Seq.seq, Functor.map, Function.comp]
    cases f s with
    | error e => rfl
    | ok p => cases g p.2 <;> rfl
  seqRight_eq f g := by
    funext s
    simp only [bind, pure, SeqRight.seqRight, Seq.seq, Functor.map, Function.comp]
    cases f s with
    | error e => rfl
    | ok p => simp only [Function.const, id]; cases g p.2 <;> rfl
  pure_seq f x := by show bind (pure f) (fun g => bind x (fun a => pure (g a))) = bind x (fun a => pure (f a)); rfl
  bind_pure_comp f x := by show bind x (fun a => pure (f a)) = bind x (pure ∘ f); rfl
  bind_map f g := by
    show bind f (fun h => bind g (fun b => pure (h b))) =
         bind f (fun h => bind g (fun b => pure (h b))); rfl
  pure_bind a f := rfl
  bind_assoc m f g := bind_assoc_law m f g

end KernelM

-- ============================================================================
-- S1-K: MonadStateOf and MonadExceptOf instances for KernelM
-- ============================================================================

/-- S1-K: `MonadStateOf` instance for `KernelM`, enabling generic monadic
    state operations (`MonadStateOf.get`, `MonadStateOf.set`, `MonadStateOf.modifyGet`).
    This allows `KernelM` to compose with generic monadic combinators that
    require state access through the typeclass interface. -/
instance {ε : Type} : MonadStateOf σ (KernelM σ ε) where
  get := fun s => .ok (s, s)
  set s := fun _ => .ok ((), s)
  modifyGet f := fun s => let (a, s') := f s; .ok (a, s')

/-- S1-K: `MonadExceptOf` instance for `KernelM`, enabling generic monadic
    error handling (`MonadExceptOf.throw`, `MonadExceptOf.tryCatch`).
    This allows `KernelM` to compose with generic error-handling combinators. -/
instance {σ : Type} : MonadExceptOf ε (KernelM σ ε) where
  throw err := fun _ => .error err
  tryCatch m handler := fun s =>
    match m s with
    | .ok res => .ok res
    | .error err => handler err s

-- ============================================================================
-- WS-G2: LawfulHashable instances for HashMap/HashSet proof support
-- ============================================================================

instance : LawfulHashable ObjId where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable ThreadId where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable DomainId where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable Priority where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable Deadline where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable Irq where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable ServiceId where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable CPtr where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable Slot where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable Badge where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable ASID where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable VAddr where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable PAddr where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable SchedContextId where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

instance : LawfulHashable ReplyId where
  hash_eq _ _ h := by cases eq_of_beq h; rfl

-- ============================================================================
-- WS-H14a: EquivBEq and LawfulBEq instances for typed identifiers
-- ============================================================================

instance : EquivBEq ObjId := ⟨⟩
instance : EquivBEq ThreadId := ⟨⟩
instance : EquivBEq DomainId := ⟨⟩
instance : EquivBEq Priority := ⟨⟩
instance : EquivBEq Deadline := ⟨⟩
instance : EquivBEq Irq := ⟨⟩
instance : EquivBEq ServiceId := ⟨⟩
instance : EquivBEq CPtr := ⟨⟩
instance : EquivBEq Slot := ⟨⟩
instance : EquivBEq Badge := ⟨⟩
instance : EquivBEq ASID := ⟨⟩
instance : EquivBEq VAddr := ⟨⟩
instance : EquivBEq PAddr := ⟨⟩
instance : EquivBEq SchedContextId := ⟨⟩
instance : EquivBEq ReplyId := ⟨⟩

instance : LawfulBEq ObjId where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq ThreadId where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq DomainId where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq Priority where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq Deadline where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq Irq where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq ServiceId where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq CPtr where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq Slot where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq Badge where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq ASID where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq VAddr where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq PAddr where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq SchedContextId where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _
instance : LawfulBEq ReplyId where
  eq_of_beq h := eq_of_beq h
  rfl := beq_self_eq_true _

-- ============================================================================
-- WS-G2: HashSet bridge lemmas for algorithm-local proof ergonomics
-- (HashMap lemmas removed in Q2 — all state maps now use RHTable)
-- ============================================================================

/-- WS-G2: Bridge lemma for `HashSet.contains` on empty. -/
theorem HashSet_contains_empty {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {a : α} : (∅ : Std.HashSet α).contains a = false :=
  Std.DHashMap.contains_empty

/-- WS-G8: Bridge lemma — `HashSet.contains` after `insert` characterization.
`Std.HashSet.contains_insert` gives `(s.insert a).contains b = (a == b || s.contains b)`. -/
theorem HashSet_contains_insert_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (s : Std.HashSet α) (a b : α) :
    (s.insert a).contains b = true ↔ b = a ∨ s.contains b = true := by
  rw [Std.HashSet.contains_insert]
  simp only [Bool.or_eq_true]
  constructor
  · rintro (h | h)
    · left; exact (eq_of_beq h).symm
    · right; exact h
  · rintro (rfl | h)
    · left; simp
    · right; exact h

/-- WS-G8: Bridge lemma — negative `HashSet.contains` after `insert`. -/
theorem HashSet_not_contains_insert {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (s : Std.HashSet α) (a b : α) :
    (s.insert a).contains b = false ↔ b ≠ a ∧ s.contains b = false := by
  rw [Std.HashSet.contains_insert]
  simp only [Bool.or_eq_false_iff]
  constructor
  · rintro ⟨hab, hc⟩
    exact ⟨fun heq => by subst heq; simp at hab, hc⟩
  · rintro ⟨hne, hc⟩
    refine ⟨?_, hc⟩
    cases h : (a == b)
    · rfl
    · exact absurd ((eq_of_beq h).symm) hne

/-- WS-G8: `HashSet.insert` self-membership. -/
theorem HashSet_contains_insert_self {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (s : Std.HashSet α) (a : α) :
    (s.insert a).contains a = true := by
  rw [Std.HashSet.contains_insert]; simp

-- ============================================================================
-- Q2-A: RHTable bridge lemmas for universal migration
-- Re-export Bridge.lean theorems under naming conventions used by downstream
-- proofs. These provide drop-in replacements for the HashMap lemmas above.
-- ============================================================================

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: Lookup in empty RHTable returns none. -/
theorem RHTable_get?_empty {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (cap : Nat) (hCapGe4 : 4 ≤ cap) {a : α} :
    (RHTable.empty cap hCapGe4 : RHTable α β).get? a = none :=
  RHTable.getElem?_empty cap hCapGe4 a

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: After inserting key `k` with value `v`, lookup returns `some v`. -/
theorem RHTable_get?_insert_self {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (v : β) (hExt : t.invExt) :
    (t.insert k v).get? k = some v :=
  RHTable.getElem?_insert_self t k v hExt

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: Inserting key `k` does not affect lookups of other keys. -/
theorem RHTable_get?_insert_ne {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k k' : α) (v : β) (hNe : ¬(k == k') = true)
    (hExt : t.invExt) :
    (t.insert k v).get? k' = t.get? k' :=
  RHTable.getElem?_insert_ne t k k' v hNe hExt

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: After erasing key `k`, lookup returns `none`. -/
theorem RHTable_get?_erase_self {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (hExt : t.invExt) :
    (t.erase k).get? k = none :=
  RHTable.getElem?_erase_self t k hExt

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: Combined insert lookup characterization.
    Provides `if k == a then some v else t.get? a` for insert lookups. -/
theorem RHTable_getElem?_insert {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (v : β) (hExt : t.invExt) (a : α) :
    (t.insert k v).get? a = if k == a then some v else t.get? a := by
  by_cases h : (k == a) = true
  · simp only [h, ite_true]
    have hka : a = k := (eq_of_beq h).symm; subst hka
    exact RHTable.getElem?_insert_self t a v hExt
  · simp only [show (k == a) = false from Bool.eq_false_iff.mpr h]
    exact RHTable.getElem?_insert_ne t k a v h hExt

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: Membership is equivalent to `get?` returning `some`. -/
theorem RHTable_contains_iff_get_some {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) :
    t.contains k = true ↔ (t.get? k).isSome = true := by
  simp [RHTable.contains]

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: Not contained iff get? returns none. -/
theorem RHTable_not_contains_iff_get_none {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) :
    t.contains k = false ↔ t.get? k = none := by
  simp [RHTable.contains]

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: Bracket notation `t[k]?` is definitionally `t.get? k` for RHTable.
    This simp lemma allows rewrite lemmas stated in terms of `.get?` to fire
    on goals containing bracket notation. -/
theorem RHTable_getElem?_eq_get? {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) : t[k]? = t.get? k := rfl

/- W6-J (LOW-01): RHTable specification surface theorems (14 theorems).
   The following 14 theorems (through `RHTable_fold_preserves`) characterize
   RHTable behavior for external reasoning. They are not currently composed
   into the kernel proof chain but serve as machine-checked documentation of
   hash table properties:
   - `RHTable_contains_insert_self` / `_erase_self`: containment after mutation
   - `RHTable_insert_preserves_invExt`: insert preserves base invariant
   - `RHTable_empty_invExt`: empty table satisfies base invariant
   - `RHTable_erase_preserves_invExtK`: erase preserves kernel invariant
   - `RHTable_get?_erase_ne_K` / `RHTable_getElem?_erase_K`: lookup after erase
   - `RHTable_insert_preserves_invExtK`: insert preserves kernel invariant
   - `RHTable_filter_preserves_invExtK` / `_key` / `_filter_getElem?`: filter properties
   - `RHTable_size_insert_bound` / `_erase_bound`: size bounds
   - `RHTable_fold_preserves`: fold induction principle
   See `SeLe4n/Kernel/RobinHood/Invariant/` for the actively-used proof
   infrastructure that these theorems document. -/

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: Contains after insert self. -/
theorem RHTable_contains_insert_self {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (v : β) (hExt : t.invExt) :
    (t.insert k v).contains k = true := by
  simp [RHTable.contains, RHTable_get?_insert_self t k v hExt]

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: Contains after erase self. -/
theorem RHTable_contains_erase_self {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (hExt : t.invExt) :
    (t.erase k).contains k = false := by
  simp [RHTable.contains, RHTable_get?_erase_self t k hExt]

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: Insert preserves invExt. -/
theorem RHTable_insert_preserves_invExt {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (v : β) (hExt : t.invExt) :
    (t.insert k v).invExt :=
  t.insert_preserves_invExt k v hExt

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: Empty table satisfies invExt. -/
theorem RHTable_empty_invExt {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (cap : Nat) (hCapGe4 : 4 ≤ cap) :
    (RHTable.empty cap hCapGe4 : RHTable α β).invExt :=
  RHTable.empty_invExt cap hCapGe4

-- ============================================================================
-- V3-B Phase 2: invExtK re-exports for kernel code
-- ============================================================================

open SeLe4n.Kernel.RobinHood in
/-- V3-B: Erase preserves invExtK. -/
theorem RHTable_erase_preserves_invExtK {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (hK : t.invExtK) :
    (t.erase k).invExtK :=
  t.erase_preserves_invExtK k hK

open SeLe4n.Kernel.RobinHood in
/-- V3-B: Erasing key `k` does not affect lookups of other keys (invExtK API). -/
theorem RHTable_get?_erase_ne_K {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k k' : α) (hNe : ¬(k == k') = true) (hK : t.invExtK) :
    (t.erase k).get? k' = t.get? k' :=
  t.getElem?_erase_ne_K k k' hNe hK

open SeLe4n.Kernel.RobinHood in
/-- V3-B: Combined erase lookup characterization (invExtK API). -/
theorem RHTable_getElem?_erase_K {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (hK : t.invExtK) (a : α) :
    (t.erase k).get? a = if k == a then none else t.get? a := by
  by_cases h : (k == a) = true
  · simp only [h, ite_true]
    have hka : a = k := (eq_of_beq h).symm; subst hka
    exact RHTable.getElem?_erase_self t a hK.1
  · simp only [show (k == a) = false from Bool.eq_false_iff.mpr h]
    exact RHTable.getElem?_erase_ne_K t k a h hK

open SeLe4n.Kernel.RobinHood in
/-- V3-B: Insert preserves invExtK. -/
theorem RHTable_insert_preserves_invExtK {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (v : β) (hK : t.invExtK) :
    (t.insert k v).invExtK :=
  t.insert_preserves_invExtK k v hK

open SeLe4n.Kernel.RobinHood in
/-- V3-B: Filter preserves invExtK. -/
theorem RHTable_filter_preserves_invExtK {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (f : α → β → Bool) (hK : t.invExtK) :
    (t.filter f).invExtK :=
  RHTable.filter_preserves_invExtK t f hK

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: Filter preserves key when predicate is true for that key. -/
theorem RHTable_filter_preserves_key {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (f : α → β → Bool) (k : α)
    (hTrue : ∀ (k' : α) (v : β), (k' == k) = true → f k' v = true)
    (hExt : t.invExt) :
    (t.filter f).get? k = t.get? k :=
  RHTable.filter_preserves_key t f k hTrue hExt

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: Filter idempotence at a key. -/
theorem RHTable_filter_filter_getElem? {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (f : α → β → Bool) (k : α)
    (hExt : t.invExt) :
    ((t.filter f).filter f).get? k = (t.filter f).get? k :=
  RHTable.filter_filter_getElem? t f k hExt

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: Inserting a key increases table size by at most 1. -/
theorem RHTable_size_insert_bound {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) (v : β) (hwf : t.WF) :
    (t.insert k v).size ≤ t.size + 1 :=
  RHTable.size_insert_le t k v hwf

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: Erasing a key does not increase table size. -/
theorem RHTable_size_erase_bound {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (k : α) :
    (t.erase k).size ≤ t.size :=
  RHTable.size_erase_le t k

open SeLe4n.Kernel.RobinHood in
/-- Q2-A: Fold preserves a property through all entries. -/
theorem RHTable_fold_preserves {α β γ : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (t : RHTable α β) (init : γ) (f : γ → α → β → γ)
    (P : γ → Prop) (hInit : P init)
    (hStep : ∀ acc k v, P acc → P (f acc k v)) :
    P (t.fold init f) :=
  RHTable.fold_preserves t init f P hInit hStep

-- ============================================================================
-- H-06/WS-E3: Sentinel identity theorems
-- ============================================================================

/-- The default `ObjId` is the reserved sentinel (value 0). -/
theorem ObjId.default_eq_sentinel : (default : ObjId) = ObjId.sentinel := rfl

/-- The default `ThreadId` is the reserved sentinel (value 0). -/
theorem ThreadId.default_eq_sentinel : (default : ThreadId) = ThreadId.sentinel := rfl

/-- The sentinel ObjId is reserved. -/
theorem ObjId.sentinel_isReserved : ObjId.sentinel.isReserved = true := rfl

/-- The sentinel ThreadId is reserved. -/
theorem ThreadId.sentinel_isReserved : ThreadId.sentinel.isReserved = true := rfl

/-- H-06/WS-E3: An ObjId is valid iff it is not reserved. -/
theorem ObjId.valid_iff_not_reserved (id : ObjId) :
    id.valid ↔ id.isReserved = false := by
  simp [ObjId.valid, ObjId.isReserved]

/-- The default `ServiceId` is the reserved sentinel (value 0). -/
theorem ServiceId.default_eq_sentinel : (default : ServiceId) = ServiceId.sentinel := rfl

/-- The sentinel ServiceId is reserved. -/
theorem ServiceId.sentinel_isReserved : ServiceId.sentinel.isReserved = true := rfl

-- ============================================================================
-- WS-H14d: Identifier roundtrip and injectivity proofs
-- ============================================================================

/-- WS-H14d: ObjId roundtrip — construct then project. -/
theorem ObjId.toNat_ofNat (n : Nat) : (ObjId.ofNat n).toNat = n := rfl
/-- WS-H14d: ObjId roundtrip — project then reconstruct. -/
theorem ObjId.ofNat_toNat (id : ObjId) : ObjId.ofNat id.toNat = id := rfl
/-- WS-H14d: ObjId injectivity. -/
theorem ObjId.ofNat_injective {n₁ n₂ : Nat} (h : ObjId.ofNat n₁ = ObjId.ofNat n₂) : n₁ = n₂ := by
  cases h; rfl
/-- WS-H14d: ObjId extensionality. -/
theorem ObjId.ext {a b : ObjId} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

/-- WS-H14d: ThreadId roundtrip — construct then project. -/
theorem ThreadId.toNat_ofNat (n : Nat) : (ThreadId.ofNat n).toNat = n := rfl
/-- WS-H14d: ThreadId roundtrip — project then reconstruct. -/
theorem ThreadId.ofNat_toNat (id : ThreadId) : ThreadId.ofNat id.toNat = id := rfl
/-- WS-H14d: ThreadId injectivity. -/
theorem ThreadId.ofNat_injective {n₁ n₂ : Nat} (h : ThreadId.ofNat n₁ = ThreadId.ofNat n₂) : n₁ = n₂ := by
  cases h; rfl

/-- WS-H14d: DomainId roundtrip — construct then project. -/
theorem DomainId.toNat_ofNat (n : Nat) : (DomainId.ofNat n).toNat = n := rfl
/-- WS-H14d: DomainId roundtrip — project then reconstruct. -/
theorem DomainId.ofNat_toNat (id : DomainId) : DomainId.ofNat id.toNat = id := rfl
/-- WS-H14d: DomainId injectivity. -/
theorem DomainId.ofNat_injective {n₁ n₂ : Nat} (h : DomainId.ofNat n₁ = DomainId.ofNat n₂) : n₁ = n₂ := by
  cases h; rfl
/-- WS-H14d: DomainId extensionality. -/
theorem DomainId.ext {a b : DomainId} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

/-- WS-H14d: Priority roundtrip — construct then project. -/
theorem Priority.toNat_ofNat (n : Nat) : (Priority.ofNat n).toNat = n := rfl
/-- WS-H14d: Priority roundtrip — project then reconstruct. -/
theorem Priority.ofNat_toNat (p : Priority) : Priority.ofNat p.toNat = p := rfl
/-- WS-H14d: Priority injectivity. -/
theorem Priority.ofNat_injective {n₁ n₂ : Nat} (h : Priority.ofNat n₁ = Priority.ofNat n₂) : n₁ = n₂ := by
  cases h; rfl
/-- WS-H14d: Priority extensionality. -/
theorem Priority.ext {a b : Priority} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

/-- WS-H14d: Deadline roundtrip — construct then project. -/
theorem Deadline.toNat_ofNat (n : Nat) : (Deadline.ofNat n).toNat = n := rfl
/-- WS-H14d: Deadline roundtrip — project then reconstruct. -/
theorem Deadline.ofNat_toNat (d : Deadline) : Deadline.ofNat d.toNat = d := rfl
/-- WS-H14d: Deadline injectivity. -/
theorem Deadline.ofNat_injective {n₁ n₂ : Nat} (h : Deadline.ofNat n₁ = Deadline.ofNat n₂) : n₁ = n₂ := by
  cases h; rfl
/-- WS-H14d: Deadline extensionality. -/
theorem Deadline.ext {a b : Deadline} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

/-- WS-H14d: Irq roundtrip — construct then project. -/
theorem Irq.toNat_ofNat (n : Nat) : (Irq.ofNat n).toNat = n := rfl
/-- WS-H14d: Irq roundtrip — project then reconstruct. -/
theorem Irq.ofNat_toNat (irq : Irq) : Irq.ofNat irq.toNat = irq := rfl
/-- WS-H14d: Irq injectivity. -/
theorem Irq.ofNat_injective {n₁ n₂ : Nat} (h : Irq.ofNat n₁ = Irq.ofNat n₂) : n₁ = n₂ := by
  cases h; rfl
/-- WS-H14d: Irq extensionality. -/
theorem Irq.ext {a b : Irq} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

/-- WS-H14d: ServiceId roundtrip — construct then project. -/
theorem ServiceId.toNat_ofNat (n : Nat) : (ServiceId.ofNat n).toNat = n := rfl
/-- WS-H14d: ServiceId roundtrip — project then reconstruct. -/
theorem ServiceId.ofNat_toNat (id : ServiceId) : ServiceId.ofNat id.toNat = id := rfl
/-- WS-H14d: ServiceId injectivity. -/
theorem ServiceId.ofNat_injective {n₁ n₂ : Nat} (h : ServiceId.ofNat n₁ = ServiceId.ofNat n₂) : n₁ = n₂ := by
  cases h; rfl
/-- WS-H14d: ServiceId extensionality. -/
theorem ServiceId.ext {a b : ServiceId} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

/-- WS-H14d: CPtr roundtrip — construct then project, exact for a number
    that fits a word (WS-ZA ZA4.8). -/
theorem CPtr.toNat_ofNat {n : Nat} (h : n < machineWordMax) : (CPtr.ofNat n).toNat = n := by
  unfold CPtr.ofNat CPtr.toNat CPtr.val
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by simpa [machineWordMax, machineWordBits] using h)
/-- WS-ZA ZA4.8: an address's value fits a word. -/
theorem CPtr.toNat_lt (ptr : CPtr) : ptr.toNat < machineWordMax := by
  unfold CPtr.toNat CPtr.val machineWordMax machineWordBits
  exact ptr.word.toNat_lt
/-- WS-ZA ZA4.8: the value of a constructed address is the number reduced to
    a word. -/
theorem CPtr.toNat_ofNat_mod (n : Nat) : (CPtr.ofNat n).toNat = n % machineWordMax := by
  unfold CPtr.ofNat CPtr.toNat CPtr.val machineWordMax machineWordBits
  exact UInt64.toNat_ofNat'
/-- WS-H14d: CPtr roundtrip — project then reconstruct. -/
@[simp] theorem CPtr.ofNat_toNat (ptr : CPtr) : CPtr.ofNat ptr.toNat = ptr := by
  unfold CPtr.ofNat CPtr.toNat CPtr.val
  rw [UInt64.ofNat_toNat]
/-- WS-SX SX1.3: a capability address is the address of its word's value. -/
@[simp] theorem CPtr.ofNat_word_toNat (ptr : CPtr) : CPtr.ofNat ptr.word.toNat = ptr :=
  CPtr.ofNat_toNat ptr
/-- WS-ZA ZA4.8: `ofWord` is `ofNat` of the word's value. -/
theorem CPtr.ofWord_eq_ofNat (w : UInt64) : CPtr.ofWord w = CPtr.ofNat w.toNat := by
  unfold CPtr.ofWord CPtr.ofNat
  rw [UInt64.ofNat_toNat]
@[simp] theorem CPtr.ofWord_toNat (w : UInt64) : (CPtr.ofWord w).toNat = w.toNat := rfl
/-- WS-H14d: CPtr injectivity, on numbers that fit a word. -/
theorem CPtr.ofNat_injective {n₁ n₂ : Nat} (h₁ : n₁ < machineWordMax) (h₂ : n₂ < machineWordMax)
    (h : CPtr.ofNat n₁ = CPtr.ofNat n₂) : n₁ = n₂ := by
  rw [← CPtr.toNat_ofNat h₁, ← CPtr.toNat_ofNat h₂, h]
/-- WS-H14d: CPtr extensionality. -/
theorem CPtr.ext {a b : CPtr} (h : a.val = b.val) : a = b := by
  cases a; cases b
  simp only [CPtr.val] at h
  rw [UInt64.toNat_inj.mp h]

/-! ### Address bits on the word (WS-ZA ZA4.8)

A capability lookup takes each level's slot index and guard from bit fields of
the address.  `CPtr.slotBits` and `CPtr.guardBits` state them on the address's
value; as compiled (`slotBits_eq_impl`, `guardBits_eq_impl`) they shift and
mask the word, so an address `≥ 2^63` builds no heap number. -/

/-- The word shifted right by `s`, zero once `s` reaches the width. -/
@[inline] def shiftWord (w : UInt64) (s : Nat) : UInt64 := if s < 64 then w >>> s.toUInt64 else 0

/-- The word's low `k` bits, the whole word once `k` reaches the width. -/
@[inline] def lowWord (w : UInt64) (k : Nat) : UInt64 :=
  if k < 64 then w &&& ((1 <<< k.toUInt64) - 1) else w

theorem toNat_shiftWord (w : UInt64) (s : Nat) : (shiftWord w s).toNat = w.toNat >>> s := by
  unfold shiftWord
  split
  · rename_i h
    rw [UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    congr 1
    omega
  · rename_i h
    rw [Nat.shiftRight_eq_div_pow, UInt64.toNat_zero]
    symm
    apply Nat.div_eq_of_lt
    exact Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))

theorem toNat_lowWord (w : UInt64) (k : Nat) : (lowWord w k).toNat = w.toNat % 2 ^ k := by
  unfold lowWord
  split
  · rename_i h
    have hPow : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
    have hOne : ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := by
      rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', UInt64.toNat_one,
        Nat.one_shiftLeft]
      rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]
      exact Nat.mod_eq_of_lt hPow
    have hMask : (((1 : UInt64) <<< k.toUInt64) - 1).toNat = 2 ^ k - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, hOne, UInt64.toNat_one]; exact Nat.one_le_two_pow), hOne,
        UInt64.toNat_one]
    rw [UInt64.toNat_and, hMask, Nat.and_two_pow_sub_one_eq_mod]
  · rename_i h
    symm
    apply Nat.mod_eq_of_lt
    exact Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))

/-- The address's value reduced to a word is its word's value. -/
theorem CPtr.toNat_mod_machineWordMax (addr : CPtr) :
    addr.toNat % machineWordMax = addr.word.toNat :=
  Nat.mod_eq_of_lt addr.toNat_lt

/-- The `radix` bits of the address above its low `s`: a CNode level's slot
index. -/
noncomputable def CPtr.slotBits (addr : CPtr) (s radix : Nat) : Nat :=
  ((addr.toNat % machineWordMax) >>> s) % 2 ^ radix

/-- The `guard` bits of the address above its low `s + radix`: a CNode
level's guard. -/
noncomputable def CPtr.guardBits (addr : CPtr) (s radix guard : Nat) : Nat :=
  (((addr.toNat % machineWordMax) >>> s) / 2 ^ radix) % 2 ^ guard

theorem CPtr.slotBits_lt (addr : CPtr) (s radix : Nat) : addr.slotBits s radix < 2 ^ radix :=
  Nat.mod_lt _ (Nat.two_pow_pos radix)

theorem CPtr.guardBits_lt (addr : CPtr) (s radix guard : Nat) :
    addr.guardBits s radix guard < 2 ^ guard :=
  Nat.mod_lt _ (Nat.two_pow_pos guard)

/-- `CPtr.slotBits` on the word. -/
def CPtr.slotBitsImpl (addr : CPtr) (s radix : Nat) : Nat :=
  (lowWord (shiftWord addr.word s) radix).toNat

/-- `CPtr.guardBits` on the word. -/
def CPtr.guardBitsImpl (addr : CPtr) (s radix guard : Nat) : Nat :=
  (lowWord (shiftWord addr.word (s + radix)) guard).toNat

@[csimp] theorem CPtr.slotBits_eq_impl : @CPtr.slotBits = @CPtr.slotBitsImpl := by
  funext addr s radix
  unfold CPtr.slotBits CPtr.slotBitsImpl
  rw [toNat_lowWord, toNat_shiftWord, CPtr.toNat_mod_machineWordMax]

@[csimp] theorem CPtr.guardBits_eq_impl : @CPtr.guardBits = @CPtr.guardBitsImpl := by
  funext addr s radix guard
  unfold CPtr.guardBits CPtr.guardBitsImpl
  rw [toNat_lowWord, toNat_shiftWord, CPtr.toNat_mod_machineWordMax, Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow (addr.word.toNat >>> s)]

/-- The `guard` bits of the address above its low `s`, as a word: a CNode
level's guard, compared with a capability's `UInt64` guard where it stands, so
a 64-bit guard builds no heap number. -/
@[inline] def CPtr.guardWord (addr : CPtr) (s guard : Nat) : UInt64 :=
  lowWord (shiftWord addr.word s) guard

/-- The guard word's value is `guardBits`'s. -/
theorem CPtr.toNat_guardWord (addr : CPtr) (s guard : Nat) :
    (addr.guardWord s guard).toNat = addr.guardBits s 0 guard := by
  rw [CPtr.guardBits_eq_impl]
  unfold CPtr.guardWord CPtr.guardBitsImpl
  rfl

/-- WS-H14d: Slot roundtrip — construct then project. -/
theorem Slot.toNat_ofNat (n : Nat) : (Slot.ofNat n).toNat = n := rfl
/-- WS-H14d: Slot roundtrip — project then reconstruct. -/
theorem Slot.ofNat_toNat (slot : Slot) : Slot.ofNat slot.toNat = slot := rfl
/-- WS-H14d: Slot injectivity. -/
theorem Slot.ofNat_injective {n₁ n₂ : Nat} (h : Slot.ofNat n₁ = Slot.ofNat n₂) : n₁ = n₂ := by
  cases h; rfl
/-- WS-H14d: Slot extensionality. -/
theorem Slot.ext {a b : Slot} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

/-- R6-B: Badge.ofNatMasked roundtrip — construct then project (mod). -/
theorem Badge.toNat_ofNatMasked (n : Nat) :
    (Badge.ofNatMasked n).toNat = n % machineWordMax := Badge.ofNatMasked_val n
/-- R6-B: Badge.ofNatMasked of a valid badge is identity. -/
theorem Badge.ofNatMasked_toNat (b : Badge) (_h : b.valid) :
    Badge.ofNatMasked b.toNat = b := by
  rw [Badge.toNat, Badge.val, ← Badge.ofWord_eq_ofNatMasked]; rfl
/-- WS-H14d: Badge injectivity (val-level). -/
theorem Badge.val_injective {a b : Badge} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [Badge.val] at h; rw [UInt64.toNat_inj.mp h]
/-- WS-H14d: Badge extensionality. -/
theorem Badge.ext {a b : Badge} (h : a.val = b.val) : a = b := Badge.val_injective h

/-- WS-H14d: ASID roundtrip — construct then project. -/
theorem ASID.toNat_ofNat (n : Nat) : (ASID.ofNat n).toNat = n := rfl
/-- WS-H14d: ASID roundtrip — project then reconstruct. -/
theorem ASID.ofNat_toNat (asid : ASID) : ASID.ofNat asid.toNat = asid := rfl
/-- WS-H14d: ASID injectivity. -/
theorem ASID.ofNat_injective {n₁ n₂ : Nat} (h : ASID.ofNat n₁ = ASID.ofNat n₂) : n₁ = n₂ := by
  cases h; rfl
/-- WS-H14d: ASID extensionality. -/
theorem ASID.ext {a b : ASID} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

/-- WS-H14d: VAddr roundtrip — construct then project. -/
theorem VAddr.toNat_ofNat (n : Nat) : (VAddr.ofNat n).toNat = n := rfl
/-- WS-H14d: VAddr roundtrip — project then reconstruct. -/
theorem VAddr.ofNat_toNat (addr : VAddr) : VAddr.ofNat addr.toNat = addr := rfl
/-- WS-H14d: VAddr injectivity. -/
theorem VAddr.ofNat_injective {n₁ n₂ : Nat} (h : VAddr.ofNat n₁ = VAddr.ofNat n₂) : n₁ = n₂ := by
  cases h; rfl
/-- WS-H14d: VAddr extensionality. -/
theorem VAddr.ext {a b : VAddr} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

/-- WS-H14d: PAddr roundtrip — construct then project. -/
theorem PAddr.toNat_ofNat (n : Nat) : (PAddr.ofNat n).toNat = n := rfl
/-- WS-H14d: PAddr roundtrip — project then reconstruct. -/
theorem PAddr.ofNat_toNat (addr : PAddr) : PAddr.ofNat addr.toNat = addr := rfl
/-- WS-H14d: PAddr injectivity. -/
theorem PAddr.ofNat_injective {n₁ n₂ : Nat} (h : PAddr.ofNat n₁ = PAddr.ofNat n₂) : n₁ = n₂ := by
  cases h; rfl
/-- WS-H14d: PAddr extensionality. -/
theorem PAddr.ext {a b : PAddr} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

-- ============================================================================
-- WS-H14f: Sentinel predicate completion
-- ============================================================================

/-- WS-H14f: ThreadId validity — nonzero value. -/
def ThreadId.valid (id : ThreadId) : Prop := id.val ≠ 0

/-- WS-H14f: ThreadId valid iff not reserved. -/
theorem ThreadId.valid_iff_not_reserved (id : ThreadId) :
    id.valid ↔ id.isReserved = false := by
  simp [ThreadId.valid, ThreadId.isReserved]

/-- WS-H14f: The sentinel ThreadId is not valid. -/
theorem ThreadId.sentinel_not_valid : ¬ ThreadId.sentinel.valid := by
  simp [ThreadId.valid, ThreadId.sentinel]

/-- WS-H14f: ServiceId validity — nonzero value. -/
def ServiceId.valid (id : ServiceId) : Prop := id.val ≠ 0

/-- WS-H14f: ServiceId valid iff not reserved. -/
theorem ServiceId.valid_iff_not_reserved (id : ServiceId) :
    id.valid ↔ id.isReserved = false := by
  simp [ServiceId.valid, ServiceId.isReserved]

/-- WS-H14f: The sentinel ServiceId is not valid. -/
theorem ServiceId.sentinel_not_valid : ¬ ServiceId.sentinel.valid := by
  simp [ServiceId.valid, ServiceId.sentinel]

/-- WS-H14f: CPtr validity — nonzero value. -/
def CPtr.valid (ptr : CPtr) : Prop := ptr.val ≠ 0

/-- WS-ZA ZA4.8: an address's value is zero exactly when its word is. -/
theorem CPtr.val_eq_zero_iff (ptr : CPtr) : ptr.val = 0 ↔ ptr.word = 0 := by
  unfold CPtr.val
  rw [← UInt64.toNat_inj, UInt64.toNat_zero]

/-- WS-H14f: CPtr valid iff not reserved. -/
theorem CPtr.valid_iff_not_reserved (ptr : CPtr) :
    ptr.valid ↔ ptr.isReserved = false := by
  simp [CPtr.valid, CPtr.isReserved, CPtr.val_eq_zero_iff]

/-- WS-H14f: The sentinel CPtr is not valid. -/
theorem CPtr.sentinel_not_valid : ¬ CPtr.sentinel.valid := by
  simp [CPtr.valid, CPtr.sentinel, CPtr.val_eq_zero_iff]

/-- WS-H14f: The sentinel ObjId is not valid. -/
theorem ObjId.sentinel_not_valid : ¬ ObjId.sentinel.valid := by
  simp [ObjId.valid, ObjId.sentinel]

-- ============================================================================
-- AK7-E (F-M03 / MEDIUM): Valid*Id subtypes carrying non-sentinel witnesses
-- ============================================================================

/-! ## AK7-E: Sentinel-rejecting subtypes for typed identifiers

`ValidObjId`, `ValidThreadId`, `ValidSchedContextId`, and `ValidCPtr`
refine their base types by the non-sentinel predicate. Handlers that
require a valid (non-null) identifier should accept the subtype at
boundaries; the proof obligation `id ≠ .sentinel` is then discharged once
at the decode/lookup site and propagated through the handler chain.

`AK7-E.1` introduces the subtypes; `AK7-E.2` provides the
invariant-backed extraction lemmas. Cascade migration to individual
syscall handlers (`AK7-E.3`) is performed incrementally; the baseline
definitions here are sufficient for future opt-in adoption without
breaking existing call sites. Full migration of ~300 internal call sites
is tracked as `AK7-E.cascade` in the v0.29.0 DEFERRED document.

**Design note:** The subtype stores `val : Nat` plus a proof of
`val ≠ 0`, matching the `ObjId.sentinel = ⟨0⟩` convention. On
`ValidObjId`, the proof obligation uses `ObjId.sentinel` via
`val.val ≠ 0` through `ObjId.valid = (val.val ≠ 0)`. Conversion to the
base type is a pure projection; conversion from the base type is a
partial function (`?`) or takes an explicit proof. -/

/-- AK7-E.1 (F-M03): Refinement of `ObjId` excluding the sentinel value. -/
abbrev ValidObjId := { o : ObjId // o ≠ ObjId.sentinel }

/-- AK7-E.1 (F-M03): Refinement of `ThreadId` excluding the sentinel. -/
abbrev ValidThreadId := { t : ThreadId // t ≠ ThreadId.sentinel }

/-- AK7-E.1 (F-M03): Refinement of `SchedContextId` excluding the sentinel. -/
abbrev ValidSchedContextId := { s : SchedContextId // s ≠ SchedContextId.sentinel }

/-- AK7-E.1 (F-M03): Refinement of `CPtr` excluding the null pointer. -/
abbrev ValidCPtr := { c : CPtr // c ≠ CPtr.sentinel }

namespace ObjId

/-- AK7-E.1 (F-M03): Try to promote an `ObjId` to a `ValidObjId` by
performing a runtime sentinel check. Returns `none` for the sentinel. -/
@[inline] def toValid? (o : ObjId) : Option ValidObjId :=
  if h : o = sentinel then none else some ⟨o, h⟩

/-- AK7-E.2 (F-M03): Invariant-backed validity extraction. If an object
exists at `o` in the object store, then `o` must not be the sentinel
(the default store is empty so any `get? = some _` establishes
non-sentinel-ness via object-presence witness). The callable form here
is abstract over the lookup — specific store shapes provide concrete
witnesses. -/
theorem valid_of_ne_sentinel {o : ObjId} (h : o ≠ sentinel) : o.valid := by
  simp only [valid]
  intro hZero
  exact h (by cases o; simp [sentinel]; exact hZero)

end ObjId

namespace ThreadId

/-- AK7-E.1 (F-M03): Promote a `ThreadId` with a non-sentinel proof. -/
@[inline] def toValid (t : ThreadId) (h : t ≠ sentinel) : ValidThreadId := ⟨t, h⟩

/-- AK7-E.1 (F-M03): Forget the non-sentinel proof. -/
@[inline] def ofValid (v : ValidThreadId) : ThreadId := v.val

/-- AK7-E.1 (F-M03): Runtime-checked promotion. -/
@[inline] def toValid? (t : ThreadId) : Option ValidThreadId :=
  if h : t = sentinel then none else some ⟨t, h⟩

/-- AN10-residual-1: when `toValid?` produces `some vt`, the underlying
`ThreadId` round-trips. Used by callers that bridge `ValidThreadId`-typed
wrappers back to their raw form for proof composition. -/
theorem toValid?_some_val_eq (t : ThreadId) (vt : ValidThreadId)
    (h : t.toValid? = some vt) : vt.val = t := by
  unfold toValid? at h
  split at h
  · exact absurd h (by simp)
  · injection h with hEq
    rw [← hEq]

/-- AK7-E.2 (F-M03): `toValid?` succeeds iff `t` is not reserved. -/
theorem toValid?_isSome_iff (t : ThreadId) :
    t.toValid?.isSome = true ↔ t.isReserved = false := by
  simp [toValid?, isReserved]
  constructor
  · intro h hRes
    exact h (ext hRes)
  · intro h hEq
    apply h
    rw [hEq]; rfl

end ThreadId

namespace SchedContextId

/-- AK7-E.1 (F-M03): Runtime-checked promotion. -/
@[inline] def toValid? (s : SchedContextId) : Option ValidSchedContextId :=
  if h : s = sentinel then none else some ⟨s, h⟩

end SchedContextId

namespace CPtr

/-- AK7-E.1 (F-M03): Runtime-checked promotion. -/
@[inline] def toValid? (c : CPtr) : Option ValidCPtr :=
  if h : c = sentinel then none else some ⟨c, h⟩

end CPtr

-- ============================================================================
-- AK7-F (F-M04 / MEDIUM): ObjectKind discriminator
-- ============================================================================

/-! ## AK7-F: Phantom-tag object identifiers across typed-id wrappers

`ThreadId ⟨5⟩.toObjId = SchedContextId ⟨5⟩.toObjId = ObjId ⟨5⟩` — the
base `ObjId` has no notion of the *kind* of object it points to.
Disjointness across wrapper types currently relies on pattern-match
discipline in the object store (each `ObjId` maps to exactly one
`KernelObject` variant via `functional-map`).

**Baseline (this phase):** `ObjectKind` enumerates the 8 object variants
plus a legacy-compatible `.unknown` default. Kinded wrappers
(`KindedObjId`) carry the discriminator explicitly; `ThreadId.toKinded`
tags the result as `.thread`, and analogous tagged constructors exist
for each wrapper. Disjointness theorems hold structurally across any two
distinct kinds.

**Cascade deferred (tracked as AK7-F.cascade for v1.1):** Migrating the
~300 call sites that use raw `ObjId.toNat`-based lookup to kinded
lookup. The current baseline does *not* change `ObjId` or `toObjId`; it
introduces an opt-in layer that can be adopted incrementally without
breaking existing proofs.

**Design decision per plan §Risk mitigation:** Rather than adding a
`kind` field to `ObjId` (which would cascade through 300+ proofs), we
introduce `KindedObjId` as a parallel structure. The 21 disjointness
theorems are provided on `KindedObjId`. Existing code that uses raw
`ObjId` continues to work unchanged; code that needs disjointness
promotes via `ThreadId.toKinded` etc. -/

/-- AK7-F.1 (F-M04): Enumeration of kernel object kinds. Used by
`KindedObjId` to discriminate a typed object reference structurally. -/
inductive ObjectKind where
  | unknown      -- legacy compatibility default for decoded raw ObjIds
  | thread
  | schedContext
  | endpoint
  | notification
  | cnode
  | vspaceRoot
  | untyped
  | service
  deriving Repr, DecidableEq, Inhabited

/-- AK7-F.1 (F-M04): An object identifier tagged with its declared kind.
The `val` field is the same unbounded `Nat` used by the base `ObjId`;
the `kind` field carries the compile-time discriminator that
distinguishes, e.g., a `ThreadId`-sourced lookup from a
`SchedContextId`-sourced lookup. -/
structure KindedObjId where
  val  : Nat
  kind : ObjectKind
  deriving Repr, DecidableEq, Inhabited

namespace KindedObjId

/-- AK7-F.4 (F-M04): Legacy-compatible constructor — forget the kind. -/
@[inline] def ofNatUnknown (n : Nat) : KindedObjId :=
  { val := n, kind := .unknown }

end KindedObjId

namespace ThreadId

/-- AK7-F.2 (F-M04): Kinded variant of `toObjId` — tags the result
`.thread` so subsequent lookups/comparisons can discriminate against
`.schedContext`-tagged ids with the same numeric value. -/
@[inline] def toKinded (t : ThreadId) : KindedObjId :=
  { val := t.val, kind := .thread }

end ThreadId

namespace SchedContextId

/-- AK7-F.2 (F-M04): Kinded variant of `toObjId` — tags the result
`.schedContext`. -/
@[inline] def toKinded (s : SchedContextId) : KindedObjId :=
  { val := s.val, kind := .schedContext }

end SchedContextId

-- ============================================================================
-- AK7-F.3 (F-M04): Disjointness theorems
-- ============================================================================

/-! ## AK7-F.3: Structural disjointness across kinds

For any two *distinct* `ObjectKind`s, the kinded projection maps are
disjoint on the structural `KindedObjId` level, regardless of the
numeric value. This closes `typedIdDisjointness_trivial` (DS-L10): if
a caller uses `ThreadId.toKinded` and `SchedContextId.toKinded`, the
resulting `KindedObjId` values can never alias even when the underlying
`.val` is the same.

For brevity, we state the canonical pair `ThreadId`/`SchedContextId`
(the pair cited in F-M04) explicitly and provide a general form keyed on
the `kind` field. Users of the cascade can prove per-pair instances by
unfolding and applying `ObjectKind.noConfusion`. -/

/-- AK7-F.3 (F-M04): Two `KindedObjId`s with distinct kinds cannot be
equal regardless of their numeric values. -/
theorem KindedObjId.ne_of_kind_ne {a b : KindedObjId} (h : a.kind ≠ b.kind) :
    a ≠ b := by
  intro hEq
  exact h (by rw [hEq])

/-- AK7-F.3 (F-M04): Canonical `ThreadId`/`SchedContextId` disjointness —
`t.toKinded` can never alias `s.toKinded` regardless of numeric values. -/
theorem ThreadId.toKinded_ne_schedContext_toKinded
    (t : ThreadId) (s : SchedContextId) :
    t.toKinded ≠ s.toKinded :=
  KindedObjId.ne_of_kind_ne (by
    simp [ThreadId.toKinded, SchedContextId.toKinded])

end SeLe4n

/-! ## WS-SM SM4.A.1 + SM4.A.2 + SM4.A.3 — Per-core `Vector` bootstrap

SM4 replaces every singular `SchedulerState` field with a `Vector α
coreCount` indexed by `CoreId` (`= Fin coreCount`), so a per-core field
is read with `field.get c` and written with `field.set c.val x c.isLt`.
This block bootstraps the small, name-stable `Vector` helper surface the
SM4.B path-a replacement and SM4.C/SM4.D theorem migrations consume.

**Design (plan §4.2): use Lean core's `Vector α n`, not `List.Vector`.**
Lean 4.28 ships two length-indexed vector types: the `Array`-backed
`Vector α n` (`structure Vector where toArray : Array α; size_toArray :
toArray.size = n`) and the `List`-backed `List.Vector`. SM4 picks the
`Array`-backed one because it is the only choice that satisfies all three
requirements simultaneously — compile-time length safety (`n` is in the
type, so `CoreId = Fin n` indexing never goes out of bounds), O(1) random
access (per-core reads sit on hot kernel paths), and decidable equality
(needed for the `SchedulerState` `BEq`/`DecidableEq` instances). Crucially
it **compiles to `Array`** at runtime (SM4.A.3), unlike `List.Vector`
whose O(n) access would regress the single-core trace harness.

**Why a thin adapter rather than raw Std lemmas.** Lean core's vector
lemmas are stated in `getElem` (`xs[i]`, `Nat`-indexed with a side proof)
form: `Vector.getElem_set_self`, `Vector.getElem_set_ne`,
`Vector.getElem_replicate`, `Vector.ext`. The SM4 accessors index with a
`Fin n` value (`CoreId`) via `Vector.get`, so this block re-expresses the
exact lemmas SM4 needs in `Vector.get` form on top of `get_eq_getElem`
(the definitional bridge between the two indexings). `get_eq_toArray_getElem`
(SM4.A.3) is the type-level witness that `.get` is an `Array` index — its
codegen counterpart is the emitted C, where `get` lowers to
`lean_array_fget`. The block also supplies `nodup_of_finRange`, which Lean
4.28's core does **not** export, so that per-core iteration over
`List.finRange coreCount` is provably duplicate-free for an *arbitrary*
`coreCount`; `Concurrency.allCores_nodup` is itself rewired to route
through this general lemma (replacing its former literal-`4` `decide`), so
the generalisation is load-bearing in production rather than test-only.

These live under `namespace SeLe4n.PerCoreVector` — deliberately **not**
`SeLe4n.Vector`. A `SeLe4n.Vector` sub-namespace would, under the `open
SeLe4n` that every consuming kernel file uses, expose every member as
`Vector.<name>`, shadowing or aliasing core's `_root_.Vector` namespace:
a project lemma named like a core member then becomes a silent trap
(`v.length` resolving to a `Prop`, or `Vector.ext` ambiguous). Choosing a
namespace whose final component is **not** `Vector` removes that entire
class of collision *structurally*, rather than relying on per-name
vigilance against the (large, growing) core `Vector` namespace. The
helpers are still deliberately **not** tagged `@[simp]`/`@[ext]`: leaving
them untagged keeps the core `@[ext]`-tagged `_root_.Vector.ext` as the
one the `ext` tactic fires, and lets each consuming proof opt into these
`.get`-form rewrites locally rather than perturbing the global simp set
for all vector reasoning. -/

namespace SeLe4n.PerCoreVector

universe u
variable {α : Type u} {n : Nat}

/-- WS-SM SM4.A.2: the definitional bridge between the two `Vector`
indexings. `Vector.get` (the `Fin n`-indexed accessor the SM4 per-core
fields use) equals the `getElem` (`Nat`-indexed with a side proof) form
that Lean core's vector lemmas are stated in. Holds by `rfl`: the
`GetElem` instance defines `xs[i]'h := get xs ⟨i, h⟩`, and `⟨i.val,
i.isLt⟩ = i` by structure eta. This is the lever every `.get`-form helper
below rewrites through. -/
theorem get_eq_getElem (v : _root_.Vector α n) (i : Fin n) :
    v.get i = v[i.val]'i.isLt := rfl

/-- WS-SM SM4.A.3: formal witness that a per-core read is an `Array`
element access — `Vector.get` routes directly through the backing
`toArray`, with no list traversal. This is the type-level half of the
"compiles to `Array`, O(1)" guarantee; the codegen half is confirmed by
emitting the C for a `Vector.get`/`set`/`replicate` call site, where
`get` lowers to `lean_array_fget` and `set` to `lean_array_fset` (no
`lean_list_*` ops). Kept as a persistent, version-stable anchor: a future
refactor that made `Vector.get` do anything other than index `toArray`
would fail this `rfl`-after-bridge proof. -/
theorem get_eq_toArray_getElem (v : _root_.Vector α n) (i : Fin n) :
    v.get i = v.toArray[i.val]'(v.size_toArray.symm ▸ i.isLt) := by
  rw [get_eq_getElem]
  exact (_root_.Vector.getElem_toArray _).symm

/-- WS-SM SM4.A.2 (lemma 1 of 6): reading a per-core slot at the core it
was just written to returns the written value. The `Fin n`-indexed form
of `Vector.getElem_set_self`; the SM5 per-core update operations
(`field.set c.val x c.isLt`) rely on it to compute the post-write value
at the updated core. -/
@[simp] theorem get_set_eq (v : _root_.Vector α n) (i : Fin n) (x : α) :
    (v.set i.val x i.isLt).get i = x := by
  rw [get_eq_getElem]
  exact _root_.Vector.getElem_set_self i.isLt

/-- WS-SM SM4.A.2 (lemma 2 of 6): writing a per-core slot leaves every
*other* core's slot unchanged — the frame property that makes per-core
operations independent (cf. the SM4.C.30 per-core-pairwise theorem). The
`Fin n`-indexed form of `Vector.getElem_set_ne`; the `i ≠ j` hypothesis
on `CoreId`s lowers to `i.val ≠ j.val` via `Fin.val_ne_of_ne`. -/
theorem get_set_ne (v : _root_.Vector α n) (i j : Fin n) (x : α) (h : i ≠ j) :
    (v.set i.val x i.isLt).get j = v.get j := by
  rw [get_eq_getElem, get_eq_getElem]
  exact _root_.Vector.getElem_set_ne i.isLt j.isLt (Fin.val_ne_of_ne h)

/-- WS-SM SM4.A.2 (lemma 3 of 6): a `Vector α n` has exactly `n` elements
when viewed as a list. Re-exports `Vector.length_toList` under the
project namespace so list-folding per-core code (e.g. iterating a field's
`toList` alongside `allCores`) has a stable length witness.

Named `toList_length`, **not** bare `length`, for semantic precision: it
is a `Prop`-valued *lemma* about `toList.length`, not a `Nat` count
accessor (the count is `v.size` / the type's `n`). Naming a proof
`length` would mislead a reader (and `v.toList.length`'s own lemma in
core is `length_toList`, mirrored here in `toList_`-first order to stay
distinct from it). -/
theorem toList_length (v : _root_.Vector α n) : v.toList.length = n :=
  _root_.Vector.length_toList

/-- WS-SM SM4.A.2 (lemma 4 of 6): every slot of a replicated vector holds
the replicated value. The `Fin n`-indexed form of
`Vector.getElem_replicate`; this is the workhorse for SM4.B.9's
`default_state_perCoreInitialized` — each per-core `SchedulerState` field
defaults to `Vector.replicate coreCount <neutral>`, so `field.get c`
reduces to the neutral value at every `c`. -/
@[simp] theorem replicate_get (m : Nat) (x : α) (i : Fin m) :
    (_root_.Vector.replicate m x).get i = x := by
  rw [get_eq_getElem]
  exact _root_.Vector.getElem_replicate i.isLt

/-- WS-SM SM4.A.2 (lemma 5 of 6): per-core extensionality. Two vectors are
equal once they agree at every `Fin n` index. The `Vector.get`-form of
`Vector.ext`, supplied so SM4.B.10's `SchedulerState.ext` can discharge
each per-core field by `fun c => ...` over `CoreId`s without dropping to
`getElem`. Intentionally **not** `@[ext]`-tagged — the `ext` tactic keeps
firing the core `_root_.Vector.ext`. -/
theorem ext {v w : _root_.Vector α n} (h : ∀ i : Fin n, v.get i = w.get i) :
    v = w := by
  apply _root_.Vector.ext
  intro i hi
  have := h ⟨i, hi⟩
  rwa [get_eq_getElem, get_eq_getElem] at this

/-- WS-SM SM4.A.2 (lemma 6 of 6): the canonical core enumeration
`List.finRange n` is duplicate-free for *any* `n`. Lean 4.28's core does
not export this (it has `List.nodup_range` but no `nodup_finRange`), so
SM4 proves it directly by induction: `finRange (k+1) = 0 :: (finRange
k).map Fin.succ`, the head `0` is absent from the tail (`Fin.succ` is
never `0`), and the mapped tail stays `Nodup` because `Fin.succ` is
injective. Generalises `Concurrency.allCores_nodup` (which `decide`s only
the literal `numCores = 4`) to a platform-parameterised `coreCount`, so a
per-core fold over every core visits each exactly once. -/
theorem nodup_of_finRange (m : Nat) : (List.finRange m).Nodup := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨a, _, ha⟩ := hmem
      exact Fin.succ_ne_zero a ha
    · rw [List.Nodup, List.pairwise_map]
      exact ih.imp (fun {_ _} hne hsucc => hne (Fin.succ_inj.mp hsucc))

end SeLe4n.PerCoreVector
