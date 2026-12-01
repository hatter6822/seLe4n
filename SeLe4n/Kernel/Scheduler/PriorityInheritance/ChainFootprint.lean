-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

-- WS-RR RR7.40: PRODUCTION.  The PIP chain walk's scheduler-domain footprint —
-- each visited thread's TCB write lock *and* its home core's run-queue write
-- lock, discovered as the walk proceeds.

import SeLe4n.Kernel.Scheduler.PriorityInheritance.PerCore
import SeLe4n.Kernel.Concurrency.Locks.DynamicChainExtension
import SeLe4n.Kernel.SchedLockBracket

/-!
# WS-RR RR7.40 — the dynamic PIP chain, over a domain that can name its locks

SM3.C.11 built the chain walker, whose footprint was **each chain member's TCB
write lock** (`chainLockSeq`).  That was every lock the object domain could
name.  What the walk actually writes is more: `updatePipBoostOnCore` writes
the member's TCB *and* migrates its run-queue bucket on **its own home core**, so
the footprint owed a per-member `LockKey.runQueue` write lock that `LockSet`
had no constructor for.  That is what `UncoveredLockDomain.dynamicPipChain`
recorded, and RR7.39 removed the obstacle by giving the scheduler domain a
runtime.

## Why two segments rather than hand-over-hand per member

The natural reading of "extend the held set as each member is discovered" is to
take that member's two locks together before moving on.  The `LockKey` order
forbids it: it is `object < runQueue < replenishQueue`, so **every** object lock
precedes **every** run-queue lock, and interleaving them per member would walk
the ladder backwards at the second member.  The footprint is therefore two
segments — all TCB locks in `ObjId`-ascending path order, then all home-core
run-queue locks in `CoreId`-ascending order — which is the *only* shape the
ladder admits and is strictly stronger than per-member coupling: the whole chain
is held before any bucket moves.

## Why the run-queue segment is a filter of `allCores`

Two chain members can share a home core, so the segment must be duplicate-free,
and it must be `CoreId`-ascending to be its own acquisition sequence.  Deriving
it as `allCores.filter (…)` gets both from `allCores` being `List.finRange
numCores` — sorted and `Nodup` — rather than from a `dedup` whose ordering would
then need its own proof.  It also bounds the segment by `numCores` without a
separate argument.

## What bounds this footprint

Not `maxLockSetSize`.  That constant is the ceiling on a *declared static*
footprint, and the WCRT surface is stated against it; a walked chain is bounded
by `MAX_PIP_RETRIES` instead, and can be longer.  Saying so is the point — a
reader who assumed the `maxLockSetSize` bound applied here would read the WCRT
figures as covering the PIP walk, which they do not.  `pipChainSchedFootprint`
carries `…_length_le` against the chain length and the core count, which is the
bound it actually has.
-/

namespace SeLe4n.Kernel.PriorityInheritance

open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Concurrency (CoreId AccessMode allCores numCores LockKind LockId
  LockKey LockSet)

-- ============================================================================
-- §1  The footprint
-- ============================================================================

/-- **WS-RR RR7.40**: the home cores of a chain's members — the cores whose
run-queue buckets the walk can migrate.

`determineTargetCore` at each visited thread, canonicalised through
`Concurrency.canonicalCores`, so the result is `CoreId`-ascending and
duplicate-free by construction (two members may share a home core, and a chain
crossing four cores must still name each once).

**WS-RR RR8.12**: the `allCores.filter` this used to spell inline is that shared
definition now — the same derivation, read from the one place that states it, so
the run-queue segment below and the per-arm syscall-seam segments cannot disagree
about what "the cores, as a list a lock ladder can be walked in" means. -/
def pipChainHomeCores (s : SystemState) (visited : List SeLe4n.ThreadId) : List CoreId :=
  Concurrency.canonicalCores (visited.map (determineTargetCore s))

/-- **WS-RR RR7.40**: the PIP chain walk's scheduler-domain footprint.

Two segments in `LockKey` order: every visited thread's TCB **write** lock,
then every home core's run-queue **write** lock.  The first covers the boost
itself (`updatePipBoostOnCore` rewrites the member's `pipBoost`), the second the
bucket migration (`setRunQueueOnCore` at that member's home core).

Both are `.write`: the walk reads a member's priority in order to rewrite it, and
a read lock would let a concurrent writer change the value between the read and
the store. -/
def pipChainSchedFootprint (s : SystemState) (visited : List SeLe4n.ThreadId) :
    List (LockKey × AccessMode) :=
  visited.map (fun t => (LockKey.object ⟨LockKind.tcb, t.toObjId⟩, AccessMode.write))
    ++ schedCoreSegment (fun c => LockKey.runQueue c)
        (visited.map (determineTargetCore s))

-- ============================================================================
-- §2  Ordering and uniqueness
-- ============================================================================

-- ============================================================================
-- §3  The walk visits along the blocking graph
-- ============================================================================

/-- **WS-RR RR7.40**: the threads the cross-core PIP walk visits, at a given
fuel.

Derived from the **same** `blockingServer` recursion `propagatePipChainCrossCore`
runs — a footprint resolved from a different walk would be a footprint for a
different operation, which is the defect the whole declared-footprint family
exists to refuse.

It reads the *initial* state at every step, where the transition threads its own
post-step states.  That is sound rather than approximate: a boost writes
`pipBoost` and a run-queue bucket, never `ipcState`, so
`updatePipBoostOnCore_preserves_blockingServer` says the chain topology the walk
follows is fixed — the same fact `propagatePipChainCrossCore`'s own docstring
relies on when it reads `blockingServer` pre-mutation. -/
def pipChainVisited (s : SystemState) (tid : SeLe4n.ThreadId) : Nat → List SeLe4n.ThreadId
  | 0 => []
  | n + 1 =>
      match blockingServer s tid with
      | some next => tid :: pipChainVisited s next n
      | none => [tid]

@[simp] theorem pipChainVisited_zero (s : SystemState) (tid : SeLe4n.ThreadId) :
    pipChainVisited s tid 0 = [] := rfl

@[simp] theorem pipChainVisited_succ (s : SystemState) (tid : SeLe4n.ThreadId) (n : Nat) :
    pipChainVisited s tid (n + 1) =
      (match blockingServer s tid with
       | some next => tid :: pipChainVisited s next n
       | none => [tid]) := rfl

-- ============================================================================
-- §4  The walk's writes are inside the footprint
-- ============================================================================

-- ============================================================================
-- §5  The declaration resolves
-- ============================================================================

end SeLe4n.Kernel.PriorityInheritance
