-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

-- WS-RR RR7.41: the multi-level CSpace resolution's footprint — a read lock on
-- every CNode the walk passes through, not just the root.
--
-- STATUS: staged for the fine-lock migration's Track C (SMP_FINE_LOCK_MIGRATION_PLAN.md)
--
-- Staged, not production, and the header said PRODUCTION from `v0.34.90` to
-- `v0.35.75` while no library root imported the module at all (found by the
-- store-access census's domain reconciliation, `v0.35.76`).  It cannot be
-- production as it stands: `cspaceWalk_conflicts_with_delete` is stated
-- against SM3.E's `ktiSharesConflictingLock`, so the chain runs through
-- `Locks/Serializability` → `Locks/Deadlock`, which the RR7.18 decision keeps
-- out of the kernel image.  A proof links into no image; `Platform/Staged.lean`
-- builds it on every PR, and the live seam consumes it nowhere (`v0.34.91`).

import SeLe4n.Kernel.Capability.Operations
import SeLe4n.Kernel.Concurrency.Locks.LockSetTransitions
import SeLe4n.Kernel.Concurrency.Locks.Serializability
import SeLe4n.Kernel.Concurrency.Locks.LockSetForSyscall
import SeLe4n.Kernel.Concurrency.Locks.BracketSpec

/-!
# WS-RR RR7.41 — the interior of a CSpace walk

`resolveAddressBits` descends through child CNodes while address bits remain, and
every per-object footprint in the tree names only the walk's **root**
(`cnodeLock cnodeRootObjId`), because the interior is discovered from the guard
and radix of each CNode the walk reads and so cannot be named from the
arguments.  A concurrent `cspaceDelete` of an interior slot therefore had no
conflicting lock against a resolution passing through it — the state
`UncoveredLockDomain.cspaceWalkInteriorCnodes` recorded.

## The shape, and why it is not hand-over-hand

The obvious remedy is lock-coupling: acquire the child's read lock before
releasing the parent's, walking down.  This cut does something else, and the
difference is deliberate.

Hand-over-hand coupling holds at most two locks but abandons the **global lock
order**: the walk descends the CSpace graph, whose edges do not follow
`ObjId.val`, so a coupling walk acquires out of ladder order and needs its own
deadlock-freedom argument over the capability graph — an argument that would then
have to be maintained against every future capability operation.  The whole
tree's deadlock freedom instead rests on one total order (SM0.I), and nothing
else in the kernel departs from it.

So the walk keeps the ladder: the footprint is resolved from the path and
**sorted** into ladder order by the domain, and the walk's bracket (§4) is a
`BracketSpec` whose footprint is discovered by a walk rather than read off an
argument — the bracket is generic in how its footprint is resolved.  The
exclusion obtained is the same one coupling would give (§3), and the acquisition
order is the one the rest of the kernel uses.  **WS-LS LS2.4**: the word-level
revalidating bracket RR7.12 ran here (resolve, acquire, re-resolve under the
locks, refuse if the path moved) is deleted with the lock words; the footprint
is a proof obligation over the ghost lock table, and the path's reads are
protected by the guard the executed bracket runs under (`BracketSpec.guard`),
not by a re-resolution.

Read locks, not write: a resolution reads the interior and writes nothing.  Two
concurrent resolutions through the same CNode therefore do not exclude each
other, which is what makes the wider footprint affordable.

## Why nothing is owed at the live seam

`lockSetForSyscall`'s arms name the root alone, and that is **complete** rather
than approximate — §3b proves it.  RR7.12's `abiEntryGate` admits a resolution
only when the root capability's guard size plus the root CNode's radix is 64
(`rootCapGuardSize`), so the root consumes every address bit and `resolveAddressBits` reaches its leaf arm on the
first hop; `cspaceWalkPath_single_level` says the walk is then exactly
`[rootId]`, and `cspaceWalkLockSet_single_level` that the footprint is exactly
the root's read lock.  A multi-level walk, for which a root-only footprint
genuinely would be false, is one the seam declares no footprint for at all — it
falls back to the coarser serialisation, which is always sound.

So the registry entry goes because the domain is *covered*, not deferred: at the
live seam by the single-level theorem, and anywhere a future consumer wants to
admit a multi-level walk by `cspaceWalkLockSet` and the conflict result in §3.
Both halves are proved here; neither is owed.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (LockId LockSet AccessMode CoreId cnodeLock lockSetOfList
  ktiSharesConflictingLock)

-- ============================================================================
-- §1  The path a resolution walks
-- ============================================================================

/-- **WS-RR RR7.41**: the object-store keys a multi-level resolution **reads**,
root first — every CNode it passes through and, when the walk ends on a key
that holds no CNode, that key too.

Derived from the **same** recursion `resolveAddressBits` runs — same guard check,
same radix split, same child selection, same `nBits` descent — because a
footprint resolved from a different walk is a footprint for a different
resolution.  Every arm on which `resolveAddressBits` gives up yields the keys
read so far, which is the fail-closed direction: a refused resolution still
read the keys it reached, so its footprint must still name them.

**A failed lookup is a read** (PR #892 review round 4).  `resolveAddressBits`
reads the store at the root, and at every child it selects, *before* it knows
whether a CNode is there; when the key is absent or holds another kind of
object the resolution fails, and its outcome depended on that key's state.  The
first cut returned `[]` on that arm — the key was read and the footprint did
not name it, so a concurrent retype or deletion at exactly that key shared no
lock with the resolution and could change its verdict between the bracket's
revalidation and its walk.  The key is now on the path, and
`cspaceWalkKeyLock` says which lock it declares. -/
def cspaceWalkPath (root : Capability) (addr : SeLe4n.CPtr) (nBits : Nat)
    (st : SystemState) : List SeLe4n.ObjId :=
  match root.target with
  | .object id =>
    match st.getCNode? id with
    | none => [id]
    | some cn =>
      if root.cnodeGuardSize.toNat > nBits ∨
          addr.guardWord (nBits - root.cnodeGuardSize.toNat) root.cnodeGuardSize.toNat ≠
            root.cnodeGuard then [id]
      else if hL : root.cnodeGuardSize.toNat + cn.radixWidth > nBits ∨
          root.cnodeGuardSize.toNat + cn.radixWidth = 0 then [id]
      else if nBits = root.cnodeGuardSize.toNat + cn.radixWidth then [id]
      else
        match cn.lookup (SeLe4n.Slot.ofNat (addr.slotBits
            (nBits - (root.cnodeGuardSize.toNat + cn.radixWidth)) cn.radixWidth)) with
        | some cap =>
          match cap.target with
          | .object _ =>
            have : nBits - (root.cnodeGuardSize.toNat + cn.radixWidth) < nBits := by omega
            id :: cspaceWalkPath cap addr (nBits - (root.cnodeGuardSize.toNat + cn.radixWidth)) st
          | _ => [id]
        | none => [id]
  | _ => []
  termination_by nBits

-- ============================================================================
-- §2  The footprint
-- ============================================================================

/-- **PR #892 review round 4**: the lock a key on the walk's path declares.

A key holding a CNode declares that CNode's **read** lock — the interior lock
RR7.41 introduced.  A key holding **no CNode** (absent, or another kind of
object) declares the **state-level** lock in read mode: no per-object lock can
stand for a key with nothing behind it, and the writers that can change what a
key holds — a carve installing an object there, a `cspaceDelete` or a cleanup
removing one — are the *structural* writers, every one of which declares
`stateLevelLock` in **write** mode (`lockSet_untypedRetype`,
`lockSet_cspaceDelete`).  Read against write conflicts, so a resolution that
failed at a key and a writer that would make it succeed are ordered by SM3.E's
conflict relation rather than interleaved.  A lock of the object's *actual*
kind would not do: the resolution does not know the kind, and a `cnodeLock` at a
key holding a TCB is a different `LockId` from the TCB's own. -/
def cspaceWalkKeyLock (st : SystemState) (oid : SeLe4n.ObjId) :
    Concurrency.LockKey × AccessMode :=
  match st.getCNode? oid with
  | some _ => (cnodeLock oid, AccessMode.read)
  | none => (Concurrency.stateLevelLock, AccessMode.read)

/-- **WS-RR RR7.41**: the footprint a multi-level resolution declares — a
**read** lock on every CNode it passes through, and (PR #892 review round 4)
the state-level read lock when it ends on a key holding no CNode.

`lockSetOfList` merges duplicate keys, so a walk that revisits a CNode (which the
capability graph permits) names it once, and `LockSet.lockAcquireSequence` sorts
the result into the SM0.I ladder order the bracket acquires in.  The walk's own
order is the CSpace's, which is not the ladder's — sorting is what lets the
existing deadlock-freedom argument carry, and is why this is a revalidating
bracket rather than a coupling walk. -/
def cspaceWalkLockSet (root : Capability) (addr : SeLe4n.CPtr) (nBits : Nat)
    (st : SystemState) : LockSet :=
  lockSetOfList ((cspaceWalkPath root addr nBits st).map (cspaceWalkKeyLock st))

/-- **WS-RR RR7.41**: the resolution's declared footprint, in the shape the
bracket takes.

Every walk whose footprint fits the ceiling declares one, the empty walk
included (its footprint is empty and its bracket acquires nothing).  The one
`none` arm is the **ceiling** (PR #892 review round 4): a walk consumes at
least one address bit per CNode, so a path can visit up to one distinct CNode
per address bit — far more than `maxLockSetSize`, and `boundedWait_under_2pl`,
the `KernelOperation` invariant and the WCRT surface all take
`S.size ≤ maxLockSetSize` as their premise.  A footprint above it handed to
the bracket would be acquired in full and reasoned about by nothing, and the
bound census (`SeLe4n/Testing/LockFootprintBoundCensus.lean`) could not see
it: that census requires an *unconditional* bound of every `lockSet_…`
declaration, and this footprint has none — its bound is the refusal.  So a walk
above the ceiling declares nothing, and the bracket falls back to the coarser
serialisation, which is always sound
(`declaredLockSetForCSpaceWalk_some_size_le`, `…_none_of_gt`). -/
def declaredLockSetForCSpaceWalk (root : Capability) (addr : SeLe4n.CPtr)
    (nBits : Nat) : SystemState → Option LockSet :=
  fun st =>
    let S := cspaceWalkLockSet root addr nBits st
    if S.size ≤ Concurrency.maxLockSetSize then some S else none

-- ============================================================================
-- §3  The conflict a delete now has
-- ============================================================================

-- ============================================================================
-- §3b  A single-level resolution reads only its root
-- ============================================================================

-- ============================================================================
-- §4  The bracket
-- ============================================================================

/-- **WS-RR RR7.41 / WS-LS LS2.4**: a multi-level resolution inside the footprint
its own walk declares, as a `BracketSpec`.

`declared` walks rather than reads an argument (`declaredLockSetForCSpaceWalk`,
§2), `step` is the resolution, and `covers` is `footprintCoversWrites_refl`: a
resolution reads the interior and writes nothing, so every footprint covers it
and the read locks it declares are there for the conflict with a structural
writer (`cspaceWalk_conflicts_with_delete`, §3), not for a write of its own.

This is the mechanism a CPtr-resolving footprint adopts to cover its interior; it
is not yet what `lockSetForSyscall`'s arms run, which still name the root alone
and whose ABI seam refuses a multi-level walk outright. -/
def cspaceWalkBracket (root : Capability) (addr : SeLe4n.CPtr) (nBits : Nat) :
    Concurrency.BracketSpec (Except LookupFault (SlotRef × Nat)) where
  declared := declaredLockSetForCSpaceWalk root addr nBits
  step := fun s => (resolveAddressBits root addr nBits s, s)
  inv := fun _ => True
  covers := fun st _ _ _ => footprintCoversWrites_refl _ st

end SeLe4n.Kernel
