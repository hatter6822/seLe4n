-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Machine
import SeLe4n.Model.Erased
import SeLe4n.Model.ObjIdPool
import SeLe4n.Model.AsidPoolTable
import SeLe4n.Model.TableToList
import SeLe4n.Model.Object
import SeLe4n.Model.Object.Unshare
import SeLe4n.Kernel.Scheduler.RunQueue
import SeLe4n.Kernel.SchedContext.ReplenishQueue
import SeLe4n.Kernel.Service.Interface
import SeLe4n.Kernel.RobinHood.Set
import SeLe4n.Kernel.Architecture.TlbShootdown
-- WS-SM SM7.D.1: the pure instruction-cache maintenance operand — the payload
-- of the `pendingIcacheMaintenance` emission ledger mounted below.  Extracted
-- for exactly the reason `TlbInvalidation` was (SM7.A): a state-layer field
-- must not pull the architecture layer's import closure.
import SeLe4n.Kernel.Architecture.CacheInvalidation
import SeLe4n.Kernel.Architecture.PhysicalWrite
-- WS-SM SM8.C.8: the pure declassification audit record — the payload of the
-- `declassificationAuditLog` trail mounted below.  Extracted for exactly the
-- reason `TlbInvalidation` and `CacheInvalidation` were: a state-layer field
-- must not pull the information-flow policy layer's import closure (which
-- imports this module).
import SeLe4n.Kernel.InformationFlow.AuditRecord
-- WS-SM SM9.B.3: the pure declassification refusal record and its bounded
-- ledger — the payload of the `declassificationRefusals` field mounted below.
-- `RefusalRecord.lean` names `KernelError`, which is why that inductive now
-- lives in the import-free leaf imported on the next line rather than here.
import SeLe4n.Kernel.InformationFlow.RefusalRecord
-- WS-SM SM9.D.1: the bounded declassification taint — what the objects' taint
-- words decode to (`SystemState.declassificationTaint`), and (via `AuditRecord`) of
-- the per-event `predecessorTags` snapshot.  A leaf importing only `Prelude`,
-- so mounting it costs the state layer no closure at all.
import SeLe4n.Kernel.InformationFlow.Taint

namespace SeLe4n.Model

open SeLe4n.Kernel.RobinHood
open SeLe4n.Kernel.Concurrency (numCores CoreId bootCoreId)

/- WS-SM SM9.B.1: `KernelError` moved to the import-free leaf
`SeLe4n/Model/KernelError.lean` so the refusal ledger's payload
(`InformationFlow/RefusalRecord.lean`) can name it *below* this module.  The
namespace and every constructor are unchanged and this module imports it, so
every existing reference resolves exactly as before — the extraction SM7.A,
SM7.D and SM8.C.8 each performed for a mounted field's payload type. -/

/-- S2-A: Low-priority blanket `ToString` from `Repr`. Enables standard
string interpolation (`s!"{x}"`) for all types with `Repr` instances.
Explicit `ToString` instances take precedence due to priority 10. -/
instance (priority := 10) instToStringOfReprFallback [Repr α] : ToString α where
  toString := reprStr

/-- M-05/WS-E6: One entry in the round-robin domain schedule table.
Mirrors seL4's `dschedule[]` — each entry specifies a domain and how
many ticks that domain runs before the scheduler advances to the next entry. -/
structure DomainScheduleEntry where
  domain : SeLe4n.DomainId
  length : Nat
  deriving Repr, DecidableEq

/-- One flag per core packed into a word: bit `c` is core `c`'s flag.  A flag
set is a scalar, so copying it (an entry's snapshot of the flags before its
transition) shares no array with the state, and setting core `c`'s flag
rewrites a word in the scheduler record rather than a slot of an array the
snapshot may still hold (WS-ZA ZA4.5). -/
structure PerCoreFlags where
  bits : BitVec numCores
  deriving DecidableEq, Repr

namespace PerCoreFlags

/-- Every flag clear. -/
def none : PerCoreFlags := ⟨0⟩

instance : Inhabited PerCoreFlags := ⟨none⟩

/-- Core `c`'s flag. -/
def get (m : PerCoreFlags) (c : CoreId) : Bool := m.bits.getLsbD c.val

/-- Write core `c`'s flag, leaving every other core's. -/
def set (m : PerCoreFlags) (c : CoreId) (v : Bool) : PerCoreFlags :=
  ⟨if v then m.bits ||| BitVec.twoPow numCores c.val
   else m.bits &&& ~~~(BitVec.twoPow numCores c.val)⟩

@[simp] theorem get_set_eq (m : PerCoreFlags) (c : CoreId) (v : Bool) :
    (m.set c v).get c = v := by
  unfold get set; cases v <;> simp [c.isLt]

theorem get_set_ne (m : PerCoreFlags) (c c' : CoreId) (v : Bool) (h : c ≠ c') :
    (m.set c v).get c' = m.get c' := by
  have h' : c.val ≠ c'.val := fun e => h (Fin.ext e)
  unfold get set; cases v <;> simp [c'.isLt, Ne.symm h']

@[simp] theorem get_none (c : CoreId) : none.get c = false := by
  simp [get, none]

theorem ext {m₁ m₂ : PerCoreFlags} (h : ∀ c : CoreId, m₁.get c = m₂.get c) : m₁ = m₂ := by
  cases m₁; cases m₂; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi; exact h ⟨i, hi⟩

/-- WS-ZA ZA4.7: the flags that went up between `pre` and `post` — set in
`post`, clear in `pre` — as one word. -/
def raised (pre post : PerCoreFlags) : PerCoreFlags := ⟨post.bits &&& ~~~pre.bits⟩

@[simp] theorem get_raised (pre post : PerCoreFlags) (c : CoreId) :
    (raised pre post).get c = (!pre.get c && post.get c) := by
  simp only [get, raised, BitVec.getLsbD_and, BitVec.getLsbD_not, c.isLt, decide_true,
    Bool.true_and]
  exact Bool.and_comm _ _

end PerCoreFlags

structure SchedulerState where
  /-- WS-G4/F-P02: Priority-bucketed run queue replacing the flat list.
      Provides O(1) amortized membership, insert, remove; O(1) best-candidate
      via cached maxPriority. The `toList` projection maintains proof/projection
      compatibility with information-flow subsystem. -/
  runQueue : SeLe4n.Erased (Vector SeLe4n.Kernel.RunQueue numCores) :=
    SeLe4n.Erased.mk (Vector.replicate numCores SeLe4n.Kernel.RunQueue.empty)
  /-- WS-ZA ZA4.5: each core's run queue as the core holds it — the ends of
      the queue and of each priority's bucket, the count and the highest
      queued priority — while each queued thread's links live in its TCB
      (`TCB.runPrevCode`, …, `TCB.runCoreCode`).  The two agree with
      `runQueue` (`SystemState.runQueueRefined`). -/
  runQueueEnds : Vector SeLe4n.Kernel.RunQueueEnds numCores :=
    Vector.replicate numCores SeLe4n.Kernel.RunQueueEnds.empty
  /-- WS-ZA ZA4.7: each core's current thread as its code
      (`SeLe4n.ThreadId.optCode`: `0` for none, `t + 1` for `t`), so a switch
      writes a scalar into the core's slot rather than a fresh `some` cell.
      `current` and `currentOnCore` are the derived views. -/
  currentCode : Vector Nat numCores :=
    Vector.replicate numCores 0
  /-- M-05/WS-E6: Currently active scheduling domain. Only threads in this
      domain are eligible for selection. Default domain 0. -/
  activeDomain : Vector SeLe4n.DomainId numCores := Vector.replicate numCores ⟨0⟩
  /-- M-05/WS-E6: Remaining ticks in the current domain schedule entry.
      When this reaches 0, the scheduler advances to the next domain. -/
  domainTimeRemaining : Vector Nat numCores := Vector.replicate numCores 5
  /-- M-05/WS-E6: Round-robin domain schedule table. Empty = single-domain mode. -/
  domainSchedule : List DomainScheduleEntry := []
  /-- M-05/WS-E6: Current index into `domainSchedule`. -/
  domainScheduleIndex : Vector Nat numCores := Vector.replicate numCores 0
  /-- V5-L (L-SCH-1): Configurable default time-slice quantum (ticks per
      scheduling round). Defaults to 5, matching seL4's default. Used by
      `timerTick` to reset time-slices on preemption. Thread-level time
      slices are deferred to a future MCS scheduling extension. -/
  configDefaultTimeSlice : Nat := 5
  /-- Z4-A: each core's CBS release queue, as a sorted list of the contexts
      whose refill is pending and when each is released.  WS-ZA ZA6.3: ghost
      state, read by proofs only; the kernel reads the contexts' release links
      (`SchedContext.releaseNextCode`, `releaseCoreCode`, `releaseAt`) from the
      core's head (`releaseHeadCode`), and the two agree
      (`SystemState.releaseQueueRefined`). -/
  replenishQueue : SeLe4n.Erased (Vector SeLe4n.Kernel.ReplenishQueue numCores) :=
    SeLe4n.Erased.mk (Vector.replicate numCores SeLe4n.Kernel.ReplenishQueue.empty)
  /-- WS-ZA ZA6.3: each core's release-queue head as a context code
      (`0` for an empty queue, `s.val + 1` for `s`). -/
  releaseHeadCode : Vector Nat numCores := Vector.replicate numCores 0
  /-- WS-ZA ZA6.3: how many contexts each core's release queue holds: the
      bound of every walk along its links. -/
  releaseCount : Vector Nat numCores := Vector.replicate numCores 0
  /-- AK2-D (S-M02): Diagnostic-only record of per-thread timeout errors
      collected during the most recent `timeoutBlockedThreads` run. A non-empty
      list indicates an invariant violation was observed (e.g., a TCB in the
      per-SchedContext index that could not be looked up in the object store).
      Under `crossSubsystemInvariant` the list is always empty. The field is
      cleared at the start of each timer tick so stale diagnostics never
      survive across rounds. -/
  lastTimeoutErrors : Vector (List (SeLe4n.ThreadId × KernelError)) numCores :=
    Vector.replicate numCores []
  /-- The reschedule-SGI accumulator (the KSC-1 / HAL-3 row of
      `docs/REGISTERED_DEBT.md`; WS-CB's per-core `reschedulePendingOnCore`
      flag is this field and WS-CB adds no second one).  `true` from the
      moment a transition makes core `c`'s scheduling decision stale — a
      run-queue insert on `c`, a change of `c`'s `current` slot, or a write to
      the effective priority/deadline of a thread queued or current on `c` —
      until a scheduling point runs on `c` (`handleRescheduleSgiOnCore`,
      `scheduleEffectiveOnCore`) and clears it as its last write.  Read through
      `reschedulePendingOnCore`, set by the writers through
      `markReschedulePendingOnCore` / `markKeyChangeFor`, never cleared by a
      writer: it means "a scheduling point is owed on `c`" for as long as one is.

      **Landed inert.**  The live syscall commit still derives its `.reschedule`
      SGIs from the whole-object-index diff (`computeCrossCoreSgis`); the
      Tier 2 `reschedule_pending_suite` pins the flag's `false → true` set
      against that diff on every SMP scenario, and the seam switch to
      `rescheduleSgisFromFlags` is the row's PR C.  Like the two ledgers
      (`pendingPhysicalWrites`, `pendingIcacheMaintenance`) it is written under
      the kernel-entry lock that serialises every committing entry, so it is
      outside the per-core lock-footprint obligations and outside the
      information-flow projection (`reschedulePending_write_preserves_projection`). -/
  reschedulePending : PerCoreFlags := PerCoreFlags.none
  deriving Repr

/-! ### WS-SM SM4.B.8: per-core scheduler-state accessors (path-a)

Per WS-SM SM4 §3.1, every per-core
`SchedulerState` field is read through an explicit `…OnCore (c : CoreId)`
accessor rather than the bare field projection.  This is the decision-#4
"path-a" discipline: there is no scalar-field shim in the final state, so
every callsite names the core it is reasoning about.

Each accessor is `s.field.get c` — a genuine `Vector.get` projection of
core `c`'s slot (the fields are `Vector α numCores` since SM4.B phase-2).
The accessors are intentionally **not** `@[simp]`: the per-core
store/load algebra below reduces post-write reads, and leaving the
accessors opaque keeps that algebra in control of proof normalisation
(unfolding to raw `Vector.get`/`Vector.set` would defeat it). -/
namespace SchedulerState

/-- Per-core current-thread of `s` on core `c`. -/
@[inline] def currentOnCore (s : SchedulerState) (c : CoreId) : Option SeLe4n.ThreadId :=
  SeLe4n.ThreadId.ofOptCode (s.currentCode.get c)
/-- Every core's current thread, decoded: the view the proofs read whole
(WS-ZA ZA4.7); the kernel reads one core's slot (`currentOnCore`). -/
def current (s : SchedulerState) : Vector (Option SeLe4n.ThreadId) numCores :=
  s.currentCode.map SeLe4n.ThreadId.ofOptCode

theorem current_get (s : SchedulerState) (c : CoreId) :
    s.current.get c = s.currentOnCore c := by
  simp only [current, currentOnCore, Vector.get, Vector.toArray_map, Array.getElem_map]
  rfl
/-- Per-core run queue of `s` on core `c`: ghost state (WS-ZA ZA4.5), read by
proofs only; the kernel reads the threads' run-queue links and the core's ends. -/
noncomputable def runQueueOnCore (s : SchedulerState) (c : CoreId) : SeLe4n.Kernel.RunQueue :=
  s.runQueue.out.get c
/-- WS-ZA ZA4.5: core `c`'s run-queue ends. -/
def runQueueEndsOnCore (s : SchedulerState) (c : CoreId) : SeLe4n.Kernel.RunQueueEnds :=
  s.runQueueEnds.get c
/-- Per-core CBS release queue of `s` on core `c`: ghost state (WS-ZA ZA6.3),
read by proofs only; the kernel reads the contexts' release links from the
core's head. -/
noncomputable def replenishQueueOnCore (s : SchedulerState) (c : CoreId) :
    SeLe4n.Kernel.ReplenishQueue :=
  s.replenishQueue.out.get c
/-- A scheduler built with the default queues holds every core's queue empty. -/
@[simp] theorem default_replenishQueueOnCore (c : CoreId) :
    ({} : SchedulerState).replenishQueueOnCore c = SeLe4n.Kernel.ReplenishQueue.empty := by
  simp [replenishQueueOnCore, Vector.get]
/-- WS-ZA ZA6.3: core `c`'s release-queue head code. -/
def releaseHeadOnCore (s : SchedulerState) (c : CoreId) : Nat :=
  s.releaseHeadCode.get c
/-- WS-ZA ZA6.3: how many contexts core `c`'s release queue holds. -/
def releaseCountOnCore (s : SchedulerState) (c : CoreId) : Nat :=
  s.releaseCount.get c
/-- Per-core active scheduling domain of `s` on core `c`. -/
def activeDomainOnCore (s : SchedulerState) (c : CoreId) : SeLe4n.DomainId :=
  s.activeDomain.get c
/-- Per-core remaining domain ticks of `s` on core `c`. -/
def domainTimeRemainingOnCore (s : SchedulerState) (c : CoreId) : Nat :=
  s.domainTimeRemaining.get c
/-- Per-core domain-schedule index of `s` on core `c`. -/
def domainScheduleIndexOnCore (s : SchedulerState) (c : CoreId) : Nat :=
  s.domainScheduleIndex.get c
/-- Per-core diagnostic timeout-error log of `s` on core `c`. -/
def lastTimeoutErrorsOnCore (s : SchedulerState) (c : CoreId) :
    List (SeLe4n.ThreadId × KernelError) :=
  s.lastTimeoutErrors.get c
/-- Is a scheduling point owed on core `c` (the reschedule-SGI accumulator)? -/
def reschedulePendingOnCore (s : SchedulerState) (c : CoreId) : Bool :=
  s.reschedulePending.get c

/-! ### WS-SM SM4.B.phase-2: per-core scheduler-state setters (path-a)

Each per-core field has a matching `set…OnCore (c : CoreId)` setter that
writes only core `c`'s slot (`Vector.set c.val … c.isLt`), leaving every
other core's slot and the system-wide fields untouched.  Operation bodies
write per-core fields through these setters rather than the raw `Vector.set`
so the get-after-set reductions (`set…OnCore_…OnCore_*` below) match
syntactically.  Single-core operations write `bootCoreId`'s slot; SM5
cross-core operations write the target core's slot. -/

/-- Write core `c`'s current-thread slot, as its code; inlined so a known
`some tid` is stored as `tid + 1` with no cell built. -/
@[inline] def setCurrentOnCore (s : SchedulerState) (c : CoreId) (v : Option SeLe4n.ThreadId) :
    SchedulerState :=
  { s with currentCode := s.currentCode.set c.val (SeLe4n.ThreadId.optCode v) c.isLt }
/-- Write core `c`'s run-queue slot. -/
def setRunQueueOnCore (s : SchedulerState) (c : CoreId) (v : SeLe4n.Kernel.RunQueue) :
    SchedulerState := { s with runQueue := s.runQueue.map (·.set c.val v c.isLt) }
/-- WS-ZA ZA4.5: write core `c`'s run-queue ends. -/
def setRunQueueEndsOnCore (s : SchedulerState) (c : CoreId) (v : SeLe4n.Kernel.RunQueueEnds) :
    SchedulerState := { s with runQueueEnds := s.runQueueEnds.set c.val v c.isLt }
/-- WS-ZA ZA4.5: core `c`'s run-queue ends rewritten by `f` in their slot.  The
ends are taken out of the slot (which holds the shared `RunQueueEnds.empty`
meanwhile) before `f` runs, so on an exclusively owned scheduler `f` receives
their only reference and rewrites their bucket table in place; reading the slot
and writing it back (`setRunQueueEndsOnCore`) would leave the slot holding the
ends while `f` runs, and the table would be copied.  Proven equal
(`modifyRunQueueEndsOnCore_eq`). -/
@[inline] def modifyRunQueueEndsOnCore (s : SchedulerState) (c : CoreId)
    (f : SeLe4n.Kernel.RunQueueEnds → SeLe4n.Kernel.RunQueueEnds) : SchedulerState :=
  let e := s.runQueueEnds.get c
  let es := s.runQueueEnds.set c.val SeLe4n.Kernel.RunQueueEnds.empty c.isLt
  { s with runQueueEnds := es.set c.val (f e) c.isLt }

theorem modifyRunQueueEndsOnCore_eq (s : SchedulerState) (c : CoreId)
    (f : SeLe4n.Kernel.RunQueueEnds → SeLe4n.Kernel.RunQueueEnds) :
    s.modifyRunQueueEndsOnCore c f = s.setRunQueueEndsOnCore c (f (s.runQueueEndsOnCore c)) := by
  unfold modifyRunQueueEndsOnCore setRunQueueEndsOnCore runQueueEndsOnCore
  simp only [Vector.set_set]
/-- Write core `c`'s CBS replenishment-queue slot. -/
def setReplenishQueueOnCore (s : SchedulerState) (c : CoreId) (v : SeLe4n.Kernel.ReplenishQueue) :
    SchedulerState := { s with replenishQueue := s.replenishQueue.map (·.set c.val v c.isLt) }
/-- WS-ZA ZA6.3: write core `c`'s release-queue head code. -/
def setReleaseHeadOnCore (s : SchedulerState) (c : CoreId) (v : Nat) : SchedulerState :=
  { s with releaseHeadCode := s.releaseHeadCode.set c.val v c.isLt }
/-- WS-ZA ZA6.3: write core `c`'s release-queue count. -/
def setReleaseCountOnCore (s : SchedulerState) (c : CoreId) (v : Nat) : SchedulerState :=
  { s with releaseCount := s.releaseCount.set c.val v c.isLt }
/-- Write core `c`'s active-domain slot. -/
def setActiveDomainOnCore (s : SchedulerState) (c : CoreId) (v : SeLe4n.DomainId) :
    SchedulerState := { s with activeDomain := s.activeDomain.set c.val v c.isLt }
/-- Write core `c`'s remaining-domain-ticks slot. -/
def setDomainTimeRemainingOnCore (s : SchedulerState) (c : CoreId) (v : Nat) :
    SchedulerState := { s with domainTimeRemaining := s.domainTimeRemaining.set c.val v c.isLt }
/-- Write core `c`'s domain-schedule-index slot. -/
def setDomainScheduleIndexOnCore (s : SchedulerState) (c : CoreId) (v : Nat) :
    SchedulerState := { s with domainScheduleIndex := s.domainScheduleIndex.set c.val v c.isLt }
/-- Write core `c`'s diagnostic timeout-error-log slot. -/
def setLastTimeoutErrorsOnCore (s : SchedulerState) (c : CoreId)
    (v : List (SeLe4n.ThreadId × KernelError)) : SchedulerState :=
  { s with lastTimeoutErrors := s.lastTimeoutErrors.set c.val v c.isLt }
/-- Write core `c`'s reschedule-pending flag. -/
def setReschedulePendingOnCore (s : SchedulerState) (c : CoreId) (v : Bool) : SchedulerState :=
  { s with reschedulePending := s.reschedulePending.set c v }
/-- A writer's half of the accumulator: record that core `c`'s scheduling
decision is stale.  Every run-queue insert on `c`, every change of `c`'s
`current` slot and every effective-key write on a thread placed on `c` ends in
this (directly, or through `markKeyChangeFor`). -/
def markReschedulePendingOnCore (s : SchedulerState) (c : CoreId) : SchedulerState :=
  s.setReschedulePendingOnCore c true
/-- A scheduling point's half: core `c` has re-run its scheduler, so nothing
is owed — the **last** write of `handleRescheduleSgiOnCore` and
`scheduleEffectiveOnCore`, after the selector's own slot writes. -/
def clearReschedulePendingOnCore (s : SchedulerState) (c : CoreId) : SchedulerState :=
  s.setReschedulePendingOnCore c false
/-- `markReschedulePendingOnCore` under a condition the writer has already
decided — `removeRunnableOnCore` and the destroy sweep flag core `c` exactly
when they change its `current` slot (a pure queue removal stales no decision:
the selector never picks a thread that is not there).  An unconditional
setter rather than an `if` around the mark, so every other-field read after
it reduces without a case split; the stored value is the old flag **or** the
condition, so a writer never lowers a flag. -/
def markReschedulePendingOnCoreIf (s : SchedulerState) (c : CoreId) (b : Bool) : SchedulerState :=
  s.setReschedulePendingOnCore c (s.reschedulePendingOnCore c || b)

/-- WS-SM SM4.B.10: per-core extensionality (plan §3.3).  Two scheduler
states are equal once their per-core fields agree at *every* `CoreId` and
their system-wide fields agree.  Named `ext_perCore` to avoid clashing with
the structure's auto-generated `SchedulerState.ext`.

Each per-core hypothesis (`∀ c, s₁.…OnCore c = s₂.…OnCore c`) lifts to
`Vector` equality via `SeLe4n.PerCoreVector.ext`; the structure is then
destructured and closed by `simp_all`. -/
theorem ext_perCore {s₁ s₂ : SchedulerState}
    (hCur  : ∀ c : CoreId, s₁.currentOnCore c = s₂.currentOnCore c)
    (hRQ   : ∀ c : CoreId, s₁.runQueueOnCore c = s₂.runQueueOnCore c)
    (hRepl : ∀ c : CoreId, s₁.replenishQueueOnCore c = s₂.replenishQueueOnCore c)
    (hAD   : ∀ c : CoreId, s₁.activeDomainOnCore c = s₂.activeDomainOnCore c)
    (hDTR  : ∀ c : CoreId, s₁.domainTimeRemainingOnCore c = s₂.domainTimeRemainingOnCore c)
    (hDSI  : ∀ c : CoreId, s₁.domainScheduleIndexOnCore c = s₂.domainScheduleIndexOnCore c)
    (hLTE  : ∀ c : CoreId, s₁.lastTimeoutErrorsOnCore c = s₂.lastTimeoutErrorsOnCore c)
    (hRP   : ∀ c : CoreId, s₁.reschedulePendingOnCore c = s₂.reschedulePendingOnCore c)
    (hSched : s₁.domainSchedule = s₂.domainSchedule)
    (hSlice : s₁.configDefaultTimeSlice = s₂.configDefaultTimeSlice)
    (hRQE  : ∀ c : CoreId, s₁.runQueueEndsOnCore c = s₂.runQueueEndsOnCore c)
    (hRH   : ∀ c : CoreId, s₁.releaseHeadOnCore c = s₂.releaseHeadOnCore c)
    (hRC   : ∀ c : CoreId, s₁.releaseCountOnCore c = s₂.releaseCountOnCore c) :
    s₁ = s₂ := by
  have h1 : s₁.currentCode = s₂.currentCode := PerCoreVector.ext fun c => by
    have h := congrArg SeLe4n.ThreadId.optCode (hCur c)
    simpa only [currentOnCore, SeLe4n.ThreadId.optCode_ofOptCode] using h
  have h2 : s₁.runQueue = s₂.runQueue := SeLe4n.Erased.ext (PerCoreVector.ext fun c => hRQ c)
  have h3 : s₁.replenishQueue = s₂.replenishQueue :=
    SeLe4n.Erased.ext (PerCoreVector.ext fun c => hRepl c)
  have hHeads : s₁.releaseHeadCode = s₂.releaseHeadCode := PerCoreVector.ext fun c => hRH c
  have hCounts : s₁.releaseCount = s₂.releaseCount := PerCoreVector.ext fun c => hRC c
  have h4 : s₁.activeDomain = s₂.activeDomain := PerCoreVector.ext fun c => hAD c
  have h5 : s₁.domainTimeRemaining = s₂.domainTimeRemaining := PerCoreVector.ext fun c => hDTR c
  have h6 : s₁.domainScheduleIndex = s₂.domainScheduleIndex := PerCoreVector.ext fun c => hDSI c
  have h7 : s₁.lastTimeoutErrors = s₂.lastTimeoutErrors := PerCoreVector.ext fun c => hLTE c
  have h8 : s₁.reschedulePending = s₂.reschedulePending := PerCoreFlags.ext fun c => hRP c
  have h9 : s₁.runQueueEnds = s₂.runQueueEnds := PerCoreVector.ext fun c => hRQE c
  obtain ⟨rq1, rqe1, cu1, ad1, dtr1, dsch1, dsi1, cdts1, rpl1, rh1, cnt1, lte1, rp1⟩ := s₁
  obtain ⟨rq2, rqe2, cu2, ad2, dtr2, dsch2, dsi2, cdts2, rpl2, rh2, cnt2, lte2, rp2⟩ := s₂
  simp_all


/-! ### WS-SM SM4.B phase-2: per-core setter/accessor reduction algebra

The store-load algebra for the per-core setters: reading core `c`'s slot
after writing core `c` returns the written value (`_self`); reading any
other field, or another core's slot, is unaffected.  All `@[simp]` so
post-write reads reduce automatically; the cross-field lemmas hold for
every pair of cores (the fields are independent `Vector`s). -/

@[simp] theorem setCurrentOnCore_currentOnCore_self (s : SchedulerState) (c : CoreId) (v : Option SeLe4n.ThreadId) :
    (s.setCurrentOnCore c v).currentOnCore c = v := by
  simp [SchedulerState.setCurrentOnCore, SchedulerState.currentOnCore]
@[simp] theorem setRunQueueOnCore_runQueueOnCore_self (s : SchedulerState) (c : CoreId) (v : SeLe4n.Kernel.RunQueue) :
    (s.setRunQueueOnCore c v).runQueueOnCore c = v := by
  simp [SchedulerState.setRunQueueOnCore, SchedulerState.runQueueOnCore, SeLe4n.Erased.out_map]
@[simp] theorem setReplenishQueueOnCore_replenishQueueOnCore_self (s : SchedulerState) (c : CoreId) (v : SeLe4n.Kernel.ReplenishQueue) :
    (s.setReplenishQueueOnCore c v).replenishQueueOnCore c = v := by
  simp [SchedulerState.setReplenishQueueOnCore, SchedulerState.replenishQueueOnCore,
    SeLe4n.Erased.out_map]
@[simp] theorem setActiveDomainOnCore_activeDomainOnCore_self (s : SchedulerState) (c : CoreId) (v : SeLe4n.DomainId) :
    (s.setActiveDomainOnCore c v).activeDomainOnCore c = v := by
  simp [SchedulerState.setActiveDomainOnCore, SchedulerState.activeDomainOnCore]
@[simp] theorem setDomainTimeRemainingOnCore_domainTimeRemainingOnCore_self (s : SchedulerState) (c : CoreId) (v : Nat) :
    (s.setDomainTimeRemainingOnCore c v).domainTimeRemainingOnCore c = v := by
  simp [SchedulerState.setDomainTimeRemainingOnCore, SchedulerState.domainTimeRemainingOnCore]
@[simp] theorem setDomainScheduleIndexOnCore_domainScheduleIndexOnCore_self (s : SchedulerState) (c : CoreId) (v : Nat) :
    (s.setDomainScheduleIndexOnCore c v).domainScheduleIndexOnCore c = v := by
  simp [SchedulerState.setDomainScheduleIndexOnCore, SchedulerState.domainScheduleIndexOnCore]
@[simp] theorem setLastTimeoutErrorsOnCore_lastTimeoutErrorsOnCore_self (s : SchedulerState) (c : CoreId) (v : List (SeLe4n.ThreadId × KernelError)) :
    (s.setLastTimeoutErrorsOnCore c v).lastTimeoutErrorsOnCore c = v := by
  simp [SchedulerState.setLastTimeoutErrorsOnCore, SchedulerState.lastTimeoutErrorsOnCore]
/-! Per-core independence: writing core `c`'s slot leaves a *different* core
`c'`'s slot of the *same* field unchanged.  These are the same-field
cross-core frames (conditional on `c ≠ c'`), lifted from
`SeLe4n.PerCoreVector.get_set_ne`.  Together with the `_self` and cross-field
lemmas they make every per-core read after a per-core write reduce.  Unused
at single-core (every SM4.B operation writes `bootCoreId`); they are the
theorem-level statement of the path-a per-core-independence property that the
runtime suite exercises and that SM5's genuine cross-core writes consume. -/
@[simp] theorem setCurrentOnCore_currentOnCore_ne (s : SchedulerState) (c c' : CoreId) (v : Option SeLe4n.ThreadId) (h : c ≠ c') :
    (s.setCurrentOnCore c v).currentOnCore c' = s.currentOnCore c' := by
  simp only [SchedulerState.setCurrentOnCore, SchedulerState.currentOnCore]
  rw [SeLe4n.PerCoreVector.get_set_ne s.currentCode c c' _ h]
@[simp] theorem setRunQueueOnCore_runQueueOnCore_ne (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueue) (h : c ≠ c') :
    (s.setRunQueueOnCore c v).runQueueOnCore c' = s.runQueueOnCore c' := by
  simp only [SchedulerState.setRunQueueOnCore, SchedulerState.runQueueOnCore, SeLe4n.Erased.out_map]
  exact SeLe4n.PerCoreVector.get_set_ne s.runQueue.out c c' v h
@[simp] theorem setReplenishQueueOnCore_replenishQueueOnCore_ne (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.ReplenishQueue) (h : c ≠ c') :
    (s.setReplenishQueueOnCore c v).replenishQueueOnCore c' = s.replenishQueueOnCore c' := by
  simp only [SchedulerState.setReplenishQueueOnCore, SchedulerState.replenishQueueOnCore,
    SeLe4n.Erased.out_map]
  exact SeLe4n.PerCoreVector.get_set_ne s.replenishQueue.out c c' v h
@[simp] theorem setActiveDomainOnCore_activeDomainOnCore_ne (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.DomainId) (h : c ≠ c') :
    (s.setActiveDomainOnCore c v).activeDomainOnCore c' = s.activeDomainOnCore c' := by
  simp only [SchedulerState.setActiveDomainOnCore, SchedulerState.activeDomainOnCore]
  exact SeLe4n.PerCoreVector.get_set_ne s.activeDomain c c' v h
@[simp] theorem setDomainTimeRemainingOnCore_domainTimeRemainingOnCore_ne (s : SchedulerState) (c c' : CoreId) (v : Nat) (h : c ≠ c') :
    (s.setDomainTimeRemainingOnCore c v).domainTimeRemainingOnCore c' = s.domainTimeRemainingOnCore c' := by
  simp only [SchedulerState.setDomainTimeRemainingOnCore, SchedulerState.domainTimeRemainingOnCore]
  exact SeLe4n.PerCoreVector.get_set_ne s.domainTimeRemaining c c' v h
@[simp] theorem setDomainScheduleIndexOnCore_domainScheduleIndexOnCore_ne (s : SchedulerState) (c c' : CoreId) (v : Nat) (h : c ≠ c') :
    (s.setDomainScheduleIndexOnCore c v).domainScheduleIndexOnCore c' = s.domainScheduleIndexOnCore c' := by
  simp only [SchedulerState.setDomainScheduleIndexOnCore, SchedulerState.domainScheduleIndexOnCore]
  exact SeLe4n.PerCoreVector.get_set_ne s.domainScheduleIndex c c' v h
@[simp] theorem setLastTimeoutErrorsOnCore_lastTimeoutErrorsOnCore_ne (s : SchedulerState) (c c' : CoreId) (v : List (SeLe4n.ThreadId × KernelError)) (h : c ≠ c') :
    (s.setLastTimeoutErrorsOnCore c v).lastTimeoutErrorsOnCore c' = s.lastTimeoutErrorsOnCore c' := by
  simp only [SchedulerState.setLastTimeoutErrorsOnCore, SchedulerState.lastTimeoutErrorsOnCore]
  exact SeLe4n.PerCoreVector.get_set_ne s.lastTimeoutErrors c c' v h
@[simp] theorem setCurrentOnCore_runQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : Option SeLe4n.ThreadId) :
    (s.setCurrentOnCore c v).runQueueOnCore c' = s.runQueueOnCore c' := by
  simp [SchedulerState.setCurrentOnCore, SchedulerState.runQueueOnCore]
@[simp] theorem setCurrentOnCore_replenishQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : Option SeLe4n.ThreadId) :
    (s.setCurrentOnCore c v).replenishQueueOnCore c' = s.replenishQueueOnCore c' := by
  simp [SchedulerState.setCurrentOnCore, SchedulerState.replenishQueueOnCore]
@[simp] theorem setCurrentOnCore_activeDomainOnCore (s : SchedulerState) (c c' : CoreId) (v : Option SeLe4n.ThreadId) :
    (s.setCurrentOnCore c v).activeDomainOnCore c' = s.activeDomainOnCore c' := by
  simp [SchedulerState.setCurrentOnCore, SchedulerState.activeDomainOnCore]
@[simp] theorem setCurrentOnCore_domainTimeRemainingOnCore (s : SchedulerState) (c c' : CoreId) (v : Option SeLe4n.ThreadId) :
    (s.setCurrentOnCore c v).domainTimeRemainingOnCore c' = s.domainTimeRemainingOnCore c' := by
  simp [SchedulerState.setCurrentOnCore, SchedulerState.domainTimeRemainingOnCore]
@[simp] theorem setCurrentOnCore_domainScheduleIndexOnCore (s : SchedulerState) (c c' : CoreId) (v : Option SeLe4n.ThreadId) :
    (s.setCurrentOnCore c v).domainScheduleIndexOnCore c' = s.domainScheduleIndexOnCore c' := by
  simp [SchedulerState.setCurrentOnCore, SchedulerState.domainScheduleIndexOnCore]

@[simp] theorem setCurrentOnCore_lastTimeoutErrorsOnCore (s : SchedulerState) (c c' : CoreId) (v : Option SeLe4n.ThreadId) :
    (s.setCurrentOnCore c v).lastTimeoutErrorsOnCore c' = s.lastTimeoutErrorsOnCore c' := by
  simp [SchedulerState.setCurrentOnCore, SchedulerState.lastTimeoutErrorsOnCore]
@[simp] theorem setRunQueueOnCore_currentOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueue) :
    (s.setRunQueueOnCore c v).currentOnCore c' = s.currentOnCore c' := by
  simp [SchedulerState.setRunQueueOnCore, SchedulerState.currentOnCore]
@[simp] theorem setRunQueueOnCore_replenishQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueue) :
    (s.setRunQueueOnCore c v).replenishQueueOnCore c' = s.replenishQueueOnCore c' := by
  simp [SchedulerState.setRunQueueOnCore, SchedulerState.replenishQueueOnCore]
@[simp] theorem setRunQueueOnCore_activeDomainOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueue) :
    (s.setRunQueueOnCore c v).activeDomainOnCore c' = s.activeDomainOnCore c' := by
  simp [SchedulerState.setRunQueueOnCore, SchedulerState.activeDomainOnCore]
@[simp] theorem setRunQueueOnCore_domainTimeRemainingOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueue) :
    (s.setRunQueueOnCore c v).domainTimeRemainingOnCore c' = s.domainTimeRemainingOnCore c' := by
  simp [SchedulerState.setRunQueueOnCore, SchedulerState.domainTimeRemainingOnCore]
@[simp] theorem setRunQueueOnCore_domainScheduleIndexOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueue) :
    (s.setRunQueueOnCore c v).domainScheduleIndexOnCore c' = s.domainScheduleIndexOnCore c' := by
  simp [SchedulerState.setRunQueueOnCore, SchedulerState.domainScheduleIndexOnCore]
@[simp] theorem setRunQueueOnCore_lastTimeoutErrorsOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueue) :
    (s.setRunQueueOnCore c v).lastTimeoutErrorsOnCore c' = s.lastTimeoutErrorsOnCore c' := by
  simp [SchedulerState.setRunQueueOnCore, SchedulerState.lastTimeoutErrorsOnCore]
@[simp] theorem setReplenishQueueOnCore_currentOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.ReplenishQueue) :
    (s.setReplenishQueueOnCore c v).currentOnCore c' = s.currentOnCore c' := by
  simp [SchedulerState.setReplenishQueueOnCore, SchedulerState.currentOnCore]
@[simp] theorem setReplenishQueueOnCore_runQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.ReplenishQueue) :
    (s.setReplenishQueueOnCore c v).runQueueOnCore c' = s.runQueueOnCore c' := by
  simp [SchedulerState.setReplenishQueueOnCore, SchedulerState.runQueueOnCore]
@[simp] theorem setReplenishQueueOnCore_activeDomainOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.ReplenishQueue) :
    (s.setReplenishQueueOnCore c v).activeDomainOnCore c' = s.activeDomainOnCore c' := by
  simp [SchedulerState.setReplenishQueueOnCore, SchedulerState.activeDomainOnCore]
@[simp] theorem setReplenishQueueOnCore_domainTimeRemainingOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.ReplenishQueue) :
    (s.setReplenishQueueOnCore c v).domainTimeRemainingOnCore c' = s.domainTimeRemainingOnCore c' := by
  simp [SchedulerState.setReplenishQueueOnCore, SchedulerState.domainTimeRemainingOnCore]
@[simp] theorem setReplenishQueueOnCore_domainScheduleIndexOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.ReplenishQueue) :
    (s.setReplenishQueueOnCore c v).domainScheduleIndexOnCore c' = s.domainScheduleIndexOnCore c' := by
  simp [SchedulerState.setReplenishQueueOnCore, SchedulerState.domainScheduleIndexOnCore]

@[simp] theorem setReplenishQueueOnCore_lastTimeoutErrorsOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.ReplenishQueue) :
    (s.setReplenishQueueOnCore c v).lastTimeoutErrorsOnCore c' = s.lastTimeoutErrorsOnCore c' := by
  simp [SchedulerState.setReplenishQueueOnCore, SchedulerState.lastTimeoutErrorsOnCore]
@[simp] theorem setActiveDomainOnCore_currentOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.DomainId) :
    (s.setActiveDomainOnCore c v).currentOnCore c' = s.currentOnCore c' := by
  simp [SchedulerState.setActiveDomainOnCore, SchedulerState.currentOnCore]
@[simp] theorem setActiveDomainOnCore_runQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.DomainId) :
    (s.setActiveDomainOnCore c v).runQueueOnCore c' = s.runQueueOnCore c' := by
  simp [SchedulerState.setActiveDomainOnCore, SchedulerState.runQueueOnCore]
@[simp] theorem setActiveDomainOnCore_replenishQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.DomainId) :
    (s.setActiveDomainOnCore c v).replenishQueueOnCore c' = s.replenishQueueOnCore c' := by
  simp [SchedulerState.setActiveDomainOnCore, SchedulerState.replenishQueueOnCore]
@[simp] theorem setActiveDomainOnCore_domainTimeRemainingOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.DomainId) :
    (s.setActiveDomainOnCore c v).domainTimeRemainingOnCore c' = s.domainTimeRemainingOnCore c' := by
  simp [SchedulerState.setActiveDomainOnCore, SchedulerState.domainTimeRemainingOnCore]
@[simp] theorem setActiveDomainOnCore_domainScheduleIndexOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.DomainId) :
    (s.setActiveDomainOnCore c v).domainScheduleIndexOnCore c' = s.domainScheduleIndexOnCore c' := by
  simp [SchedulerState.setActiveDomainOnCore, SchedulerState.domainScheduleIndexOnCore]

@[simp] theorem setActiveDomainOnCore_lastTimeoutErrorsOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.DomainId) :
    (s.setActiveDomainOnCore c v).lastTimeoutErrorsOnCore c' = s.lastTimeoutErrorsOnCore c' := by
  simp [SchedulerState.setActiveDomainOnCore, SchedulerState.lastTimeoutErrorsOnCore]
@[simp] theorem setDomainTimeRemainingOnCore_currentOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainTimeRemainingOnCore c v).currentOnCore c' = s.currentOnCore c' := by
  simp [SchedulerState.setDomainTimeRemainingOnCore, SchedulerState.currentOnCore]
@[simp] theorem setDomainTimeRemainingOnCore_runQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainTimeRemainingOnCore c v).runQueueOnCore c' = s.runQueueOnCore c' := by
  simp [SchedulerState.setDomainTimeRemainingOnCore, SchedulerState.runQueueOnCore]
@[simp] theorem setDomainTimeRemainingOnCore_replenishQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainTimeRemainingOnCore c v).replenishQueueOnCore c' = s.replenishQueueOnCore c' := by
  simp [SchedulerState.setDomainTimeRemainingOnCore, SchedulerState.replenishQueueOnCore]
@[simp] theorem setDomainTimeRemainingOnCore_activeDomainOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainTimeRemainingOnCore c v).activeDomainOnCore c' = s.activeDomainOnCore c' := by
  simp [SchedulerState.setDomainTimeRemainingOnCore, SchedulerState.activeDomainOnCore]
@[simp] theorem setDomainTimeRemainingOnCore_domainScheduleIndexOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainTimeRemainingOnCore c v).domainScheduleIndexOnCore c' = s.domainScheduleIndexOnCore c' := by
  simp [SchedulerState.setDomainTimeRemainingOnCore, SchedulerState.domainScheduleIndexOnCore]
@[simp] theorem setDomainTimeRemainingOnCore_lastTimeoutErrorsOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainTimeRemainingOnCore c v).lastTimeoutErrorsOnCore c' = s.lastTimeoutErrorsOnCore c' := by
  simp [SchedulerState.setDomainTimeRemainingOnCore, SchedulerState.lastTimeoutErrorsOnCore]
@[simp] theorem setDomainScheduleIndexOnCore_currentOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainScheduleIndexOnCore c v).currentOnCore c' = s.currentOnCore c' := by
  simp [SchedulerState.setDomainScheduleIndexOnCore, SchedulerState.currentOnCore]
@[simp] theorem setDomainScheduleIndexOnCore_runQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainScheduleIndexOnCore c v).runQueueOnCore c' = s.runQueueOnCore c' := by
  simp [SchedulerState.setDomainScheduleIndexOnCore, SchedulerState.runQueueOnCore]
@[simp] theorem setDomainScheduleIndexOnCore_replenishQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainScheduleIndexOnCore c v).replenishQueueOnCore c' = s.replenishQueueOnCore c' := by
  simp [SchedulerState.setDomainScheduleIndexOnCore, SchedulerState.replenishQueueOnCore]
@[simp] theorem setDomainScheduleIndexOnCore_activeDomainOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainScheduleIndexOnCore c v).activeDomainOnCore c' = s.activeDomainOnCore c' := by
  simp [SchedulerState.setDomainScheduleIndexOnCore, SchedulerState.activeDomainOnCore]
@[simp] theorem setDomainScheduleIndexOnCore_domainTimeRemainingOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainScheduleIndexOnCore c v).domainTimeRemainingOnCore c' = s.domainTimeRemainingOnCore c' := by
  simp [SchedulerState.setDomainScheduleIndexOnCore, SchedulerState.domainTimeRemainingOnCore]

@[simp] theorem setDomainScheduleIndexOnCore_lastTimeoutErrorsOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainScheduleIndexOnCore c v).lastTimeoutErrorsOnCore c' = s.lastTimeoutErrorsOnCore c' := by
  simp [SchedulerState.setDomainScheduleIndexOnCore, SchedulerState.lastTimeoutErrorsOnCore]
@[simp] theorem setLastTimeoutErrorsOnCore_currentOnCore (s : SchedulerState) (c c' : CoreId) (v : List (SeLe4n.ThreadId × KernelError)) :
    (s.setLastTimeoutErrorsOnCore c v).currentOnCore c' = s.currentOnCore c' := by
  simp [SchedulerState.setLastTimeoutErrorsOnCore, SchedulerState.currentOnCore]
@[simp] theorem setLastTimeoutErrorsOnCore_runQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : List (SeLe4n.ThreadId × KernelError)) :
    (s.setLastTimeoutErrorsOnCore c v).runQueueOnCore c' = s.runQueueOnCore c' := by
  simp [SchedulerState.setLastTimeoutErrorsOnCore, SchedulerState.runQueueOnCore]
@[simp] theorem setLastTimeoutErrorsOnCore_replenishQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : List (SeLe4n.ThreadId × KernelError)) :
    (s.setLastTimeoutErrorsOnCore c v).replenishQueueOnCore c' = s.replenishQueueOnCore c' := by
  simp [SchedulerState.setLastTimeoutErrorsOnCore, SchedulerState.replenishQueueOnCore]
@[simp] theorem setLastTimeoutErrorsOnCore_activeDomainOnCore (s : SchedulerState) (c c' : CoreId) (v : List (SeLe4n.ThreadId × KernelError)) :
    (s.setLastTimeoutErrorsOnCore c v).activeDomainOnCore c' = s.activeDomainOnCore c' := by
  simp [SchedulerState.setLastTimeoutErrorsOnCore, SchedulerState.activeDomainOnCore]
@[simp] theorem setLastTimeoutErrorsOnCore_domainTimeRemainingOnCore (s : SchedulerState) (c c' : CoreId) (v : List (SeLe4n.ThreadId × KernelError)) :
    (s.setLastTimeoutErrorsOnCore c v).domainTimeRemainingOnCore c' = s.domainTimeRemainingOnCore c' := by
  simp [SchedulerState.setLastTimeoutErrorsOnCore, SchedulerState.domainTimeRemainingOnCore]
@[simp] theorem setLastTimeoutErrorsOnCore_domainScheduleIndexOnCore (s : SchedulerState) (c c' : CoreId) (v : List (SeLe4n.ThreadId × KernelError)) :
    (s.setLastTimeoutErrorsOnCore c v).domainScheduleIndexOnCore c' = s.domainScheduleIndexOnCore c' := by
  simp [SchedulerState.setLastTimeoutErrorsOnCore, SchedulerState.domainScheduleIndexOnCore]
@[simp] theorem setCurrentOnCore_domainSchedule (s : SchedulerState) (c : CoreId) (v : Option SeLe4n.ThreadId) :
    (s.setCurrentOnCore c v).domainSchedule = s.domainSchedule := by
  simp [SchedulerState.setCurrentOnCore]

@[simp] theorem setCurrentOnCore_configDefaultTimeSlice (s : SchedulerState) (c : CoreId) (v : Option SeLe4n.ThreadId) :
    (s.setCurrentOnCore c v).configDefaultTimeSlice = s.configDefaultTimeSlice := by
  simp [SchedulerState.setCurrentOnCore]
@[simp] theorem setRunQueueOnCore_domainSchedule (s : SchedulerState) (c : CoreId) (v : SeLe4n.Kernel.RunQueue) :
    (s.setRunQueueOnCore c v).domainSchedule = s.domainSchedule := by
  simp [SchedulerState.setRunQueueOnCore]

@[simp] theorem setRunQueueOnCore_configDefaultTimeSlice (s : SchedulerState) (c : CoreId) (v : SeLe4n.Kernel.RunQueue) :
    (s.setRunQueueOnCore c v).configDefaultTimeSlice = s.configDefaultTimeSlice := by
  simp [SchedulerState.setRunQueueOnCore]

@[simp] theorem setReplenishQueueOnCore_domainSchedule (s : SchedulerState) (c : CoreId) (v : SeLe4n.Kernel.ReplenishQueue) :
    (s.setReplenishQueueOnCore c v).domainSchedule = s.domainSchedule := by
  simp [SchedulerState.setReplenishQueueOnCore]

@[simp] theorem setReplenishQueueOnCore_configDefaultTimeSlice (s : SchedulerState) (c : CoreId) (v : SeLe4n.Kernel.ReplenishQueue) :
    (s.setReplenishQueueOnCore c v).configDefaultTimeSlice = s.configDefaultTimeSlice := by
  simp [SchedulerState.setReplenishQueueOnCore]
@[simp] theorem setActiveDomainOnCore_domainSchedule (s : SchedulerState) (c : CoreId) (v : SeLe4n.DomainId) :
    (s.setActiveDomainOnCore c v).domainSchedule = s.domainSchedule := by
  simp [SchedulerState.setActiveDomainOnCore]

@[simp] theorem setActiveDomainOnCore_configDefaultTimeSlice (s : SchedulerState) (c : CoreId) (v : SeLe4n.DomainId) :
    (s.setActiveDomainOnCore c v).configDefaultTimeSlice = s.configDefaultTimeSlice := by
  simp [SchedulerState.setActiveDomainOnCore]
@[simp] theorem setDomainTimeRemainingOnCore_domainSchedule (s : SchedulerState) (c : CoreId) (v : Nat) :
    (s.setDomainTimeRemainingOnCore c v).domainSchedule = s.domainSchedule := by
  simp [SchedulerState.setDomainTimeRemainingOnCore]

@[simp] theorem setDomainTimeRemainingOnCore_configDefaultTimeSlice (s : SchedulerState) (c : CoreId) (v : Nat) :
    (s.setDomainTimeRemainingOnCore c v).configDefaultTimeSlice = s.configDefaultTimeSlice := by
  simp [SchedulerState.setDomainTimeRemainingOnCore]

@[simp] theorem setDomainScheduleIndexOnCore_domainSchedule (s : SchedulerState) (c : CoreId) (v : Nat) :
    (s.setDomainScheduleIndexOnCore c v).domainSchedule = s.domainSchedule := by
  simp [SchedulerState.setDomainScheduleIndexOnCore]

@[simp] theorem setDomainScheduleIndexOnCore_configDefaultTimeSlice (s : SchedulerState) (c : CoreId) (v : Nat) :
    (s.setDomainScheduleIndexOnCore c v).configDefaultTimeSlice = s.configDefaultTimeSlice := by
  simp [SchedulerState.setDomainScheduleIndexOnCore]

@[simp] theorem setLastTimeoutErrorsOnCore_domainSchedule (s : SchedulerState) (c : CoreId) (v : List (SeLe4n.ThreadId × KernelError)) :
    (s.setLastTimeoutErrorsOnCore c v).domainSchedule = s.domainSchedule := by
  simp [SchedulerState.setLastTimeoutErrorsOnCore]

@[simp] theorem setLastTimeoutErrorsOnCore_configDefaultTimeSlice (s : SchedulerState) (c : CoreId) (v : List (SeLe4n.ThreadId × KernelError)) :
    (s.setLastTimeoutErrorsOnCore c v).configDefaultTimeSlice = s.configDefaultTimeSlice := by
  simp [SchedulerState.setLastTimeoutErrorsOnCore]
/-! ### The reschedule-SGI accumulator's store/load algebra

The same shape as the seven fields above: `_self`, the same-field cross-core
`_ne`, the cross-field frames in both directions, and the two system-wide
fields.  `markReschedulePendingOnCore` / `clearReschedulePendingOnCore` are
the two values the writers and the scheduling points store, so each has its
own reductions rather than asking `simp` to see through the definition. -/
@[simp] theorem setReschedulePendingOnCore_reschedulePendingOnCore_self (s : SchedulerState) (c : CoreId) (v : Bool) :
    (s.setReschedulePendingOnCore c v).reschedulePendingOnCore c = v := by
  simp [SchedulerState.setReschedulePendingOnCore, SchedulerState.reschedulePendingOnCore]
@[simp] theorem setReschedulePendingOnCore_reschedulePendingOnCore_ne (s : SchedulerState) (c c' : CoreId) (v : Bool) (h : c ≠ c') :
    (s.setReschedulePendingOnCore c v).reschedulePendingOnCore c' = s.reschedulePendingOnCore c' := by
  simp only [SchedulerState.setReschedulePendingOnCore, SchedulerState.reschedulePendingOnCore]
  exact PerCoreFlags.get_set_ne s.reschedulePending c c' v h
@[simp] theorem setReschedulePendingOnCore_currentOnCore (s : SchedulerState) (c c' : CoreId) (v : Bool) :
    (s.setReschedulePendingOnCore c v).currentOnCore c' = s.currentOnCore c' := by
  simp [SchedulerState.setReschedulePendingOnCore, SchedulerState.currentOnCore]
@[simp] theorem setReschedulePendingOnCore_runQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : Bool) :
    (s.setReschedulePendingOnCore c v).runQueueOnCore c' = s.runQueueOnCore c' := by
  simp [SchedulerState.setReschedulePendingOnCore, SchedulerState.runQueueOnCore]
@[simp] theorem setReschedulePendingOnCore_replenishQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : Bool) :
    (s.setReschedulePendingOnCore c v).replenishQueueOnCore c' = s.replenishQueueOnCore c' := by
  simp [SchedulerState.setReschedulePendingOnCore, SchedulerState.replenishQueueOnCore]
@[simp] theorem setReschedulePendingOnCore_activeDomainOnCore (s : SchedulerState) (c c' : CoreId) (v : Bool) :
    (s.setReschedulePendingOnCore c v).activeDomainOnCore c' = s.activeDomainOnCore c' := by
  simp [SchedulerState.setReschedulePendingOnCore, SchedulerState.activeDomainOnCore]
@[simp] theorem setReschedulePendingOnCore_domainTimeRemainingOnCore (s : SchedulerState) (c c' : CoreId) (v : Bool) :
    (s.setReschedulePendingOnCore c v).domainTimeRemainingOnCore c' = s.domainTimeRemainingOnCore c' := by
  simp [SchedulerState.setReschedulePendingOnCore, SchedulerState.domainTimeRemainingOnCore]
@[simp] theorem setReschedulePendingOnCore_domainScheduleIndexOnCore (s : SchedulerState) (c c' : CoreId) (v : Bool) :
    (s.setReschedulePendingOnCore c v).domainScheduleIndexOnCore c' = s.domainScheduleIndexOnCore c' := by
  simp [SchedulerState.setReschedulePendingOnCore, SchedulerState.domainScheduleIndexOnCore]
@[simp] theorem setReschedulePendingOnCore_lastTimeoutErrorsOnCore (s : SchedulerState) (c c' : CoreId) (v : Bool) :
    (s.setReschedulePendingOnCore c v).lastTimeoutErrorsOnCore c' = s.lastTimeoutErrorsOnCore c' := by
  simp [SchedulerState.setReschedulePendingOnCore, SchedulerState.lastTimeoutErrorsOnCore]
@[simp] theorem setReschedulePendingOnCore_domainSchedule (s : SchedulerState) (c : CoreId) (v : Bool) :
    (s.setReschedulePendingOnCore c v).domainSchedule = s.domainSchedule := by
  simp [SchedulerState.setReschedulePendingOnCore]

@[simp] theorem setReschedulePendingOnCore_configDefaultTimeSlice (s : SchedulerState) (c : CoreId) (v : Bool) :
    (s.setReschedulePendingOnCore c v).configDefaultTimeSlice = s.configDefaultTimeSlice := by
  simp [SchedulerState.setReschedulePendingOnCore]
/-- A flag-set replacement (the form the binding writers' scheduler frames
state) leaves every other per-core slot alone. -/
@[simp] theorem withReschedulePending_currentOnCore (s : SchedulerState) (v : PerCoreFlags) (c : CoreId) :
    ({ s with reschedulePending := v } : SchedulerState).currentOnCore c = s.currentOnCore c := rfl
@[simp] theorem withReschedulePending_runQueueOnCore (s : SchedulerState) (v : PerCoreFlags) (c : CoreId) :
    ({ s with reschedulePending := v } : SchedulerState).runQueueOnCore c = s.runQueueOnCore c := rfl
@[simp] theorem withReschedulePending_replenishQueueOnCore (s : SchedulerState) (v : PerCoreFlags) (c : CoreId) :
    ({ s with reschedulePending := v } : SchedulerState).replenishQueueOnCore c = s.replenishQueueOnCore c := rfl
@[simp] theorem withReschedulePending_activeDomainOnCore (s : SchedulerState) (v : PerCoreFlags) (c : CoreId) :
    ({ s with reschedulePending := v } : SchedulerState).activeDomainOnCore c = s.activeDomainOnCore c := rfl
@[simp] theorem withReschedulePending_domainTimeRemainingOnCore (s : SchedulerState) (v : PerCoreFlags) (c : CoreId) :
    ({ s with reschedulePending := v } : SchedulerState).domainTimeRemainingOnCore c = s.domainTimeRemainingOnCore c := rfl
@[simp] theorem withReschedulePending_domainScheduleIndexOnCore (s : SchedulerState) (v : PerCoreFlags) (c : CoreId) :
    ({ s with reschedulePending := v } : SchedulerState).domainScheduleIndexOnCore c = s.domainScheduleIndexOnCore c := rfl
@[simp] theorem withReschedulePending_lastTimeoutErrorsOnCore (s : SchedulerState) (v : PerCoreFlags) (c : CoreId) :
    ({ s with reschedulePending := v } : SchedulerState).lastTimeoutErrorsOnCore c = s.lastTimeoutErrorsOnCore c := rfl
@[simp] theorem setCurrentOnCore_reschedulePendingOnCore (s : SchedulerState) (c c' : CoreId) (v : Option SeLe4n.ThreadId) :
    (s.setCurrentOnCore c v).reschedulePendingOnCore c' = s.reschedulePendingOnCore c' := by
  simp [SchedulerState.setCurrentOnCore, SchedulerState.reschedulePendingOnCore]
@[simp] theorem setRunQueueOnCore_reschedulePendingOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueue) :
    (s.setRunQueueOnCore c v).reschedulePendingOnCore c' = s.reschedulePendingOnCore c' := by
  simp [SchedulerState.setRunQueueOnCore, SchedulerState.reschedulePendingOnCore]

@[simp] theorem setReplenishQueueOnCore_reschedulePendingOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.ReplenishQueue) :
    (s.setReplenishQueueOnCore c v).reschedulePendingOnCore c' = s.reschedulePendingOnCore c' := by
  simp [SchedulerState.setReplenishQueueOnCore, SchedulerState.reschedulePendingOnCore]
@[simp] theorem setActiveDomainOnCore_reschedulePendingOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.DomainId) :
    (s.setActiveDomainOnCore c v).reschedulePendingOnCore c' = s.reschedulePendingOnCore c' := by
  simp [SchedulerState.setActiveDomainOnCore, SchedulerState.reschedulePendingOnCore]
@[simp] theorem setDomainTimeRemainingOnCore_reschedulePendingOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainTimeRemainingOnCore c v).reschedulePendingOnCore c' = s.reschedulePendingOnCore c' := by
  simp [SchedulerState.setDomainTimeRemainingOnCore, SchedulerState.reschedulePendingOnCore]
@[simp] theorem setDomainScheduleIndexOnCore_reschedulePendingOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainScheduleIndexOnCore c v).reschedulePendingOnCore c' = s.reschedulePendingOnCore c' := by
  simp [SchedulerState.setDomainScheduleIndexOnCore, SchedulerState.reschedulePendingOnCore]
@[simp] theorem setLastTimeoutErrorsOnCore_reschedulePendingOnCore (s : SchedulerState) (c c' : CoreId) (v : List (SeLe4n.ThreadId × KernelError)) :
    (s.setLastTimeoutErrorsOnCore c v).reschedulePendingOnCore c' = s.reschedulePendingOnCore c' := by
  simp [SchedulerState.setLastTimeoutErrorsOnCore, SchedulerState.reschedulePendingOnCore]
@[simp] theorem markReschedulePendingOnCore_reschedulePendingOnCore_self (s : SchedulerState) (c : CoreId) :
    (s.markReschedulePendingOnCore c).reschedulePendingOnCore c = true := by
  simp [SchedulerState.markReschedulePendingOnCore]
@[simp] theorem markReschedulePendingOnCore_reschedulePendingOnCore_ne (s : SchedulerState) (c c' : CoreId) (h : c ≠ c') :
    (s.markReschedulePendingOnCore c).reschedulePendingOnCore c' = s.reschedulePendingOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCore, h]
@[simp] theorem markReschedulePendingOnCore_currentOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.markReschedulePendingOnCore c).currentOnCore c' = s.currentOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCore]
@[simp] theorem markReschedulePendingOnCore_runQueueOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.markReschedulePendingOnCore c).runQueueOnCore c' = s.runQueueOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCore]
@[simp] theorem markReschedulePendingOnCore_replenishQueueOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.markReschedulePendingOnCore c).replenishQueueOnCore c' = s.replenishQueueOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCore]
@[simp] theorem markReschedulePendingOnCore_activeDomainOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.markReschedulePendingOnCore c).activeDomainOnCore c' = s.activeDomainOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCore]
@[simp] theorem markReschedulePendingOnCore_domainTimeRemainingOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.markReschedulePendingOnCore c).domainTimeRemainingOnCore c' = s.domainTimeRemainingOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCore]
@[simp] theorem markReschedulePendingOnCore_domainScheduleIndexOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.markReschedulePendingOnCore c).domainScheduleIndexOnCore c' = s.domainScheduleIndexOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCore]
@[simp] theorem markReschedulePendingOnCore_lastTimeoutErrorsOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.markReschedulePendingOnCore c).lastTimeoutErrorsOnCore c' = s.lastTimeoutErrorsOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCore]
@[simp] theorem markReschedulePendingOnCore_domainSchedule (s : SchedulerState) (c : CoreId) :
    (s.markReschedulePendingOnCore c).domainSchedule = s.domainSchedule := by
  simp [SchedulerState.markReschedulePendingOnCore]

@[simp] theorem markReschedulePendingOnCore_configDefaultTimeSlice (s : SchedulerState) (c : CoreId) :
    (s.markReschedulePendingOnCore c).configDefaultTimeSlice = s.configDefaultTimeSlice := by
  simp [SchedulerState.markReschedulePendingOnCore]
@[simp] theorem clearReschedulePendingOnCore_reschedulePendingOnCore_self (s : SchedulerState) (c : CoreId) :
    (s.clearReschedulePendingOnCore c).reschedulePendingOnCore c = false := by
  simp [SchedulerState.clearReschedulePendingOnCore]
@[simp] theorem clearReschedulePendingOnCore_reschedulePendingOnCore_ne (s : SchedulerState) (c c' : CoreId) (h : c ≠ c') :
    (s.clearReschedulePendingOnCore c).reschedulePendingOnCore c' = s.reschedulePendingOnCore c' := by
  simp [SchedulerState.clearReschedulePendingOnCore, h]
@[simp] theorem clearReschedulePendingOnCore_currentOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.clearReschedulePendingOnCore c).currentOnCore c' = s.currentOnCore c' := by
  simp [SchedulerState.clearReschedulePendingOnCore]
@[simp] theorem clearReschedulePendingOnCore_runQueueOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.clearReschedulePendingOnCore c).runQueueOnCore c' = s.runQueueOnCore c' := by
  simp [SchedulerState.clearReschedulePendingOnCore]
@[simp] theorem clearReschedulePendingOnCore_replenishQueueOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.clearReschedulePendingOnCore c).replenishQueueOnCore c' = s.replenishQueueOnCore c' := by
  simp [SchedulerState.clearReschedulePendingOnCore]
@[simp] theorem clearReschedulePendingOnCore_activeDomainOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.clearReschedulePendingOnCore c).activeDomainOnCore c' = s.activeDomainOnCore c' := by
  simp [SchedulerState.clearReschedulePendingOnCore]
@[simp] theorem clearReschedulePendingOnCore_domainTimeRemainingOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.clearReschedulePendingOnCore c).domainTimeRemainingOnCore c' = s.domainTimeRemainingOnCore c' := by
  simp [SchedulerState.clearReschedulePendingOnCore]
@[simp] theorem clearReschedulePendingOnCore_domainScheduleIndexOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.clearReschedulePendingOnCore c).domainScheduleIndexOnCore c' = s.domainScheduleIndexOnCore c' := by
  simp [SchedulerState.clearReschedulePendingOnCore]

@[simp] theorem clearReschedulePendingOnCore_lastTimeoutErrorsOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.clearReschedulePendingOnCore c).lastTimeoutErrorsOnCore c' = s.lastTimeoutErrorsOnCore c' := by
  simp [SchedulerState.clearReschedulePendingOnCore]
@[simp] theorem clearReschedulePendingOnCore_domainSchedule (s : SchedulerState) (c : CoreId) :
    (s.clearReschedulePendingOnCore c).domainSchedule = s.domainSchedule := by
  simp [SchedulerState.clearReschedulePendingOnCore]

@[simp] theorem clearReschedulePendingOnCore_configDefaultTimeSlice (s : SchedulerState) (c : CoreId) :
    (s.clearReschedulePendingOnCore c).configDefaultTimeSlice = s.configDefaultTimeSlice := by
  simp [SchedulerState.clearReschedulePendingOnCore]
@[simp] theorem markReschedulePendingOnCoreIf_reschedulePendingOnCore_self (s : SchedulerState) (c : CoreId) (b : Bool) :
    (s.markReschedulePendingOnCoreIf c b).reschedulePendingOnCore c = (s.reschedulePendingOnCore c || b) := by
  simp [SchedulerState.markReschedulePendingOnCoreIf]
@[simp] theorem markReschedulePendingOnCoreIf_reschedulePendingOnCore_ne (s : SchedulerState) (c c' : CoreId) (b : Bool) (h : c ≠ c') :
    (s.markReschedulePendingOnCoreIf c b).reschedulePendingOnCore c' = s.reschedulePendingOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCoreIf, h]
@[simp] theorem markReschedulePendingOnCoreIf_currentOnCore (s : SchedulerState) (c c' : CoreId) (b : Bool) :
    (s.markReschedulePendingOnCoreIf c b).currentOnCore c' = s.currentOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCoreIf]
@[simp] theorem markReschedulePendingOnCoreIf_runQueueOnCore (s : SchedulerState) (c c' : CoreId) (b : Bool) :
    (s.markReschedulePendingOnCoreIf c b).runQueueOnCore c' = s.runQueueOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCoreIf]
@[simp] theorem markReschedulePendingOnCoreIf_replenishQueueOnCore (s : SchedulerState) (c c' : CoreId) (b : Bool) :
    (s.markReschedulePendingOnCoreIf c b).replenishQueueOnCore c' = s.replenishQueueOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCoreIf]
@[simp] theorem markReschedulePendingOnCoreIf_activeDomainOnCore (s : SchedulerState) (c c' : CoreId) (b : Bool) :
    (s.markReschedulePendingOnCoreIf c b).activeDomainOnCore c' = s.activeDomainOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCoreIf]
@[simp] theorem markReschedulePendingOnCoreIf_domainTimeRemainingOnCore (s : SchedulerState) (c c' : CoreId) (b : Bool) :
    (s.markReschedulePendingOnCoreIf c b).domainTimeRemainingOnCore c' = s.domainTimeRemainingOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCoreIf]
@[simp] theorem markReschedulePendingOnCoreIf_domainScheduleIndexOnCore (s : SchedulerState) (c c' : CoreId) (b : Bool) :
    (s.markReschedulePendingOnCoreIf c b).domainScheduleIndexOnCore c' = s.domainScheduleIndexOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCoreIf]
@[simp] theorem markReschedulePendingOnCoreIf_lastTimeoutErrorsOnCore (s : SchedulerState) (c c' : CoreId) (b : Bool) :
    (s.markReschedulePendingOnCoreIf c b).lastTimeoutErrorsOnCore c' = s.lastTimeoutErrorsOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCoreIf]
@[simp] theorem markReschedulePendingOnCoreIf_domainSchedule (s : SchedulerState) (c : CoreId) (b : Bool) :
    (s.markReschedulePendingOnCoreIf c b).domainSchedule = s.domainSchedule := by
  simp [SchedulerState.markReschedulePendingOnCoreIf]

@[simp] theorem markReschedulePendingOnCoreIf_configDefaultTimeSlice (s : SchedulerState) (c : CoreId) (b : Bool) :
    (s.markReschedulePendingOnCoreIf c b).configDefaultTimeSlice = s.configDefaultTimeSlice := by
  simp [SchedulerState.markReschedulePendingOnCoreIf]

/-- The mark and a run-queue write touch different fields, so they commute —
the rewrite that pushes an accumulator mark outward through a scheduler stage. -/
theorem setRunQueueOnCore_markReschedulePendingOnCore (s : SchedulerState) (c c' : CoreId)
    (q : SeLe4n.Kernel.RunQueue) :
    (s.markReschedulePendingOnCore c).setRunQueueOnCore c' q
      = (s.setRunQueueOnCore c' q).markReschedulePendingOnCore c := rfl

/-- The mark and a current-slot write commute, for the same reason. -/
theorem setCurrentOnCore_markReschedulePendingOnCore (s : SchedulerState) (c c' : CoreId)
    (v : Option SeLe4n.ThreadId) :
    (s.markReschedulePendingOnCore c).setCurrentOnCore c' v
      = (s.setCurrentOnCore c' v).markReschedulePendingOnCore c := rfl

/-! ### WS-ZA ZA4.5: the run-queue ends' store/load algebra

The same shape as the fields above: `_self`, the cross-core `_ne`, and the
cross-field frames in both directions. -/
@[simp] theorem setRunQueueEndsOnCore_runQueueEndsOnCore_self (s : SchedulerState) (c : CoreId) (v : SeLe4n.Kernel.RunQueueEnds) :
    (s.setRunQueueEndsOnCore c v).runQueueEndsOnCore c = v := by
  simp [SchedulerState.setRunQueueEndsOnCore, SchedulerState.runQueueEndsOnCore]
@[simp] theorem setRunQueueEndsOnCore_runQueueEndsOnCore_ne (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueueEnds) (h : c ≠ c') :
    (s.setRunQueueEndsOnCore c v).runQueueEndsOnCore c' = s.runQueueEndsOnCore c' := by
  simp only [SchedulerState.setRunQueueEndsOnCore, SchedulerState.runQueueEndsOnCore]
  exact Vector.getElem_set_ne _ _ (fun e => h (Fin.ext e))
@[simp] theorem setRunQueueEndsOnCore_currentOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueueEnds) :
    (s.setRunQueueEndsOnCore c v).currentOnCore c' = s.currentOnCore c' := by
  simp [SchedulerState.setRunQueueEndsOnCore, SchedulerState.currentOnCore]
@[simp] theorem setRunQueueEndsOnCore_runQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueueEnds) :
    (s.setRunQueueEndsOnCore c v).runQueueOnCore c' = s.runQueueOnCore c' := by
  simp [SchedulerState.setRunQueueEndsOnCore, SchedulerState.runQueueOnCore]
@[simp] theorem setRunQueueEndsOnCore_replenishQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueueEnds) :
    (s.setRunQueueEndsOnCore c v).replenishQueueOnCore c' = s.replenishQueueOnCore c' := by
  simp [SchedulerState.setRunQueueEndsOnCore, SchedulerState.replenishQueueOnCore]
@[simp] theorem setRunQueueEndsOnCore_activeDomainOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueueEnds) :
    (s.setRunQueueEndsOnCore c v).activeDomainOnCore c' = s.activeDomainOnCore c' := by
  simp [SchedulerState.setRunQueueEndsOnCore, SchedulerState.activeDomainOnCore]
@[simp] theorem setRunQueueEndsOnCore_domainTimeRemainingOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueueEnds) :
    (s.setRunQueueEndsOnCore c v).domainTimeRemainingOnCore c' = s.domainTimeRemainingOnCore c' := by
  simp [SchedulerState.setRunQueueEndsOnCore, SchedulerState.domainTimeRemainingOnCore]
@[simp] theorem setRunQueueEndsOnCore_domainScheduleIndexOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueueEnds) :
    (s.setRunQueueEndsOnCore c v).domainScheduleIndexOnCore c' = s.domainScheduleIndexOnCore c' := by
  simp [SchedulerState.setRunQueueEndsOnCore, SchedulerState.domainScheduleIndexOnCore]
@[simp] theorem setRunQueueEndsOnCore_lastTimeoutErrorsOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueueEnds) :
    (s.setRunQueueEndsOnCore c v).lastTimeoutErrorsOnCore c' = s.lastTimeoutErrorsOnCore c' := by
  simp [SchedulerState.setRunQueueEndsOnCore, SchedulerState.lastTimeoutErrorsOnCore]
@[simp] theorem setRunQueueEndsOnCore_reschedulePendingOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueueEnds) :
    (s.setRunQueueEndsOnCore c v).reschedulePendingOnCore c' = s.reschedulePendingOnCore c' := by
  simp [SchedulerState.setRunQueueEndsOnCore, SchedulerState.reschedulePendingOnCore]
@[simp] theorem setRunQueueEndsOnCore_domainSchedule (s : SchedulerState) (c : CoreId) (v : SeLe4n.Kernel.RunQueueEnds) :
    (s.setRunQueueEndsOnCore c v).domainSchedule = s.domainSchedule := by
  simp [SchedulerState.setRunQueueEndsOnCore]
@[simp] theorem setRunQueueEndsOnCore_configDefaultTimeSlice (s : SchedulerState) (c : CoreId) (v : SeLe4n.Kernel.RunQueueEnds) :
    (s.setRunQueueEndsOnCore c v).configDefaultTimeSlice = s.configDefaultTimeSlice := by
  simp [SchedulerState.setRunQueueEndsOnCore]

@[simp] theorem setCurrentOnCore_runQueueEndsOnCore (s : SchedulerState) (c c' : CoreId) (v : Option SeLe4n.ThreadId) :
    (s.setCurrentOnCore c v).runQueueEndsOnCore c' = s.runQueueEndsOnCore c' := by
  simp [SchedulerState.setCurrentOnCore, SchedulerState.runQueueEndsOnCore]
@[simp] theorem setRunQueueOnCore_runQueueEndsOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueue) :
    (s.setRunQueueOnCore c v).runQueueEndsOnCore c' = s.runQueueEndsOnCore c' := by
  simp [SchedulerState.setRunQueueOnCore, SchedulerState.runQueueEndsOnCore]
/-- Writing a core's ends back unchanged is the identity. -/
@[simp] theorem setRunQueueEndsOnCore_runQueueEndsOnCore_get (s : SchedulerState) (c : CoreId) :
    s.setRunQueueEndsOnCore c (s.runQueueEndsOnCore c) = s := by
  unfold SchedulerState.setRunQueueEndsOnCore SchedulerState.runQueueEndsOnCore
  cases s; simp [Vector.get]
/-- The later of two writes to one core's ends wins. -/
@[simp] theorem setRunQueueEndsOnCore_setRunQueueEndsOnCore (s : SchedulerState) (c : CoreId)
    (v w : SeLe4n.Kernel.RunQueueEnds) :
    (s.setRunQueueEndsOnCore c v).setRunQueueEndsOnCore c w = s.setRunQueueEndsOnCore c w := by
  simp [SchedulerState.setRunQueueEndsOnCore]
/-- The later of two writes to one core's queue wins. -/
@[simp] theorem setRunQueueOnCore_setRunQueueOnCore (s : SchedulerState) (c : CoreId)
    (v w : SeLe4n.Kernel.RunQueue) :
    (s.setRunQueueOnCore c v).setRunQueueOnCore c w = s.setRunQueueOnCore c w := by
  simp only [SchedulerState.setRunQueueOnCore, SchedulerState.mk.injEq, and_true]
  exact SeLe4n.Erased.ext (by simp [SeLe4n.Erased.out_map])
/-- Queue and ends writes commute (ends written first, the normal form). -/
theorem setRunQueueOnCore_setRunQueueEndsOnCore (s : SchedulerState) (c c' : CoreId)
    (v : SeLe4n.Kernel.RunQueue) (e : SeLe4n.Kernel.RunQueueEnds) :
    (s.setRunQueueOnCore c v).setRunQueueEndsOnCore c' e =
      (s.setRunQueueEndsOnCore c' e).setRunQueueOnCore c v := rfl

@[simp] theorem setReplenishQueueOnCore_runQueueEndsOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.ReplenishQueue) :
    (s.setReplenishQueueOnCore c v).runQueueEndsOnCore c' = s.runQueueEndsOnCore c' := by
  simp [SchedulerState.setReplenishQueueOnCore, SchedulerState.runQueueEndsOnCore]

@[simp] theorem setActiveDomainOnCore_runQueueEndsOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.DomainId) :
    (s.setActiveDomainOnCore c v).runQueueEndsOnCore c' = s.runQueueEndsOnCore c' := by
  simp [SchedulerState.setActiveDomainOnCore, SchedulerState.runQueueEndsOnCore]

@[simp] theorem setDomainTimeRemainingOnCore_runQueueEndsOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainTimeRemainingOnCore c v).runQueueEndsOnCore c' = s.runQueueEndsOnCore c' := by
  simp [SchedulerState.setDomainTimeRemainingOnCore, SchedulerState.runQueueEndsOnCore]

@[simp] theorem setDomainScheduleIndexOnCore_runQueueEndsOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainScheduleIndexOnCore c v).runQueueEndsOnCore c' = s.runQueueEndsOnCore c' := by
  simp [SchedulerState.setDomainScheduleIndexOnCore, SchedulerState.runQueueEndsOnCore]

@[simp] theorem setLastTimeoutErrorsOnCore_runQueueEndsOnCore (s : SchedulerState) (c c' : CoreId) (v : List (SeLe4n.ThreadId × KernelError)) :
    (s.setLastTimeoutErrorsOnCore c v).runQueueEndsOnCore c' = s.runQueueEndsOnCore c' := by
  simp [SchedulerState.setLastTimeoutErrorsOnCore, SchedulerState.runQueueEndsOnCore]

@[simp] theorem setReschedulePendingOnCore_runQueueEndsOnCore (s : SchedulerState) (c c' : CoreId) (v : Bool) :
    (s.setReschedulePendingOnCore c v).runQueueEndsOnCore c' = s.runQueueEndsOnCore c' := by
  simp [SchedulerState.setReschedulePendingOnCore, SchedulerState.runQueueEndsOnCore]

@[simp] theorem markReschedulePendingOnCore_runQueueEndsOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.markReschedulePendingOnCore c).runQueueEndsOnCore c' = s.runQueueEndsOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCore, SchedulerState.setReschedulePendingOnCore, SchedulerState.runQueueEndsOnCore]

@[simp] theorem clearReschedulePendingOnCore_runQueueEndsOnCore (s : SchedulerState) (c c' : CoreId) :
    (s.clearReschedulePendingOnCore c).runQueueEndsOnCore c' = s.runQueueEndsOnCore c' := by
  simp [SchedulerState.clearReschedulePendingOnCore, SchedulerState.setReschedulePendingOnCore, SchedulerState.runQueueEndsOnCore]

@[simp] theorem markReschedulePendingOnCoreIf_runQueueEndsOnCore (s : SchedulerState) (c c' : CoreId) (b : Bool) :
    (s.markReschedulePendingOnCoreIf c b).runQueueEndsOnCore c' = s.runQueueEndsOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCoreIf, SchedulerState.setReschedulePendingOnCore, SchedulerState.runQueueEndsOnCore]
@[simp] theorem withReschedulePending_runQueueEndsOnCore (s : SchedulerState) (v : PerCoreFlags) (c : CoreId) :
    ({ s with reschedulePending := v } : SchedulerState).runQueueEndsOnCore c = s.runQueueEndsOnCore c := rfl

/-! WS-ZA ZA6.3: the release-queue head and count slots against every other
per-core slot, and their own store-load algebra. -/
@[simp] theorem setReleaseHeadOnCore_currentOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseHeadOnCore c v).currentOnCore c' = s.currentOnCore c' := rfl
@[simp] theorem setReleaseHeadOnCore_runQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseHeadOnCore c v).runQueueOnCore c' = s.runQueueOnCore c' := rfl
@[simp] theorem setReleaseHeadOnCore_replenishQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseHeadOnCore c v).replenishQueueOnCore c' = s.replenishQueueOnCore c' := rfl
@[simp] theorem setReleaseHeadOnCore_activeDomainOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseHeadOnCore c v).activeDomainOnCore c' = s.activeDomainOnCore c' := rfl
@[simp] theorem setReleaseHeadOnCore_domainTimeRemainingOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseHeadOnCore c v).domainTimeRemainingOnCore c' = s.domainTimeRemainingOnCore c' := rfl
@[simp] theorem setReleaseHeadOnCore_domainScheduleIndexOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseHeadOnCore c v).domainScheduleIndexOnCore c' = s.domainScheduleIndexOnCore c' := rfl
@[simp] theorem setReleaseHeadOnCore_lastTimeoutErrorsOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseHeadOnCore c v).lastTimeoutErrorsOnCore c' = s.lastTimeoutErrorsOnCore c' := rfl
@[simp] theorem setReleaseHeadOnCore_reschedulePendingOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseHeadOnCore c v).reschedulePendingOnCore c' = s.reschedulePendingOnCore c' := rfl
@[simp] theorem setReleaseHeadOnCore_runQueueEndsOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseHeadOnCore c v).runQueueEndsOnCore c' = s.runQueueEndsOnCore c' := rfl
@[simp] theorem setReleaseHeadOnCore_domainSchedule (s : SchedulerState) (c : CoreId) (v : Nat) :
    (s.setReleaseHeadOnCore c v).domainSchedule = s.domainSchedule := rfl
@[simp] theorem setReleaseHeadOnCore_configDefaultTimeSlice (s : SchedulerState) (c : CoreId) (v : Nat) :
    (s.setReleaseHeadOnCore c v).configDefaultTimeSlice = s.configDefaultTimeSlice := rfl
@[simp] theorem setReleaseCountOnCore_currentOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseCountOnCore c v).currentOnCore c' = s.currentOnCore c' := rfl
@[simp] theorem setReleaseCountOnCore_runQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseCountOnCore c v).runQueueOnCore c' = s.runQueueOnCore c' := rfl
@[simp] theorem setReleaseCountOnCore_replenishQueueOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseCountOnCore c v).replenishQueueOnCore c' = s.replenishQueueOnCore c' := rfl
@[simp] theorem setReleaseCountOnCore_activeDomainOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseCountOnCore c v).activeDomainOnCore c' = s.activeDomainOnCore c' := rfl
@[simp] theorem setReleaseCountOnCore_domainTimeRemainingOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseCountOnCore c v).domainTimeRemainingOnCore c' = s.domainTimeRemainingOnCore c' := rfl
@[simp] theorem setReleaseCountOnCore_domainScheduleIndexOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseCountOnCore c v).domainScheduleIndexOnCore c' = s.domainScheduleIndexOnCore c' := rfl
@[simp] theorem setReleaseCountOnCore_lastTimeoutErrorsOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseCountOnCore c v).lastTimeoutErrorsOnCore c' = s.lastTimeoutErrorsOnCore c' := rfl
@[simp] theorem setReleaseCountOnCore_reschedulePendingOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseCountOnCore c v).reschedulePendingOnCore c' = s.reschedulePendingOnCore c' := rfl
@[simp] theorem setReleaseCountOnCore_runQueueEndsOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseCountOnCore c v).runQueueEndsOnCore c' = s.runQueueEndsOnCore c' := rfl
@[simp] theorem setReleaseCountOnCore_domainSchedule (s : SchedulerState) (c : CoreId) (v : Nat) :
    (s.setReleaseCountOnCore c v).domainSchedule = s.domainSchedule := rfl
@[simp] theorem setReleaseCountOnCore_configDefaultTimeSlice (s : SchedulerState) (c : CoreId) (v : Nat) :
    (s.setReleaseCountOnCore c v).configDefaultTimeSlice = s.configDefaultTimeSlice := rfl

@[simp] theorem setCurrentOnCore_releaseHeadOnCore (s : SchedulerState) (c c' : CoreId) (v : Option SeLe4n.ThreadId) :
    (s.setCurrentOnCore c v).releaseHeadOnCore c' = s.releaseHeadOnCore c' := by
  simp [SchedulerState.setCurrentOnCore, SchedulerState.releaseHeadOnCore]

@[simp] theorem setRunQueueOnCore_releaseHeadOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueue) :
    (s.setRunQueueOnCore c v).releaseHeadOnCore c' = s.releaseHeadOnCore c' := by
  simp [SchedulerState.setRunQueueOnCore, SchedulerState.releaseHeadOnCore]

@[simp] theorem setRunQueueEndsOnCore_releaseHeadOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueueEnds) :
    (s.setRunQueueEndsOnCore c v).releaseHeadOnCore c' = s.releaseHeadOnCore c' := by
  simp [SchedulerState.setRunQueueEndsOnCore, SchedulerState.releaseHeadOnCore]
@[simp] theorem setReplenishQueueOnCore_releaseHeadOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.ReplenishQueue) :
    (s.setReplenishQueueOnCore c v).releaseHeadOnCore c' = s.releaseHeadOnCore c' := by
  simp [SchedulerState.setReplenishQueueOnCore, SchedulerState.releaseHeadOnCore]

@[simp] theorem setActiveDomainOnCore_releaseHeadOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.DomainId) :
    (s.setActiveDomainOnCore c v).releaseHeadOnCore c' = s.releaseHeadOnCore c' := by
  simp [SchedulerState.setActiveDomainOnCore, SchedulerState.releaseHeadOnCore]

@[simp] theorem setDomainTimeRemainingOnCore_releaseHeadOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainTimeRemainingOnCore c v).releaseHeadOnCore c' = s.releaseHeadOnCore c' := by
  simp [SchedulerState.setDomainTimeRemainingOnCore, SchedulerState.releaseHeadOnCore]

@[simp] theorem setDomainScheduleIndexOnCore_releaseHeadOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainScheduleIndexOnCore c v).releaseHeadOnCore c' = s.releaseHeadOnCore c' := by
  simp [SchedulerState.setDomainScheduleIndexOnCore, SchedulerState.releaseHeadOnCore]

@[simp] theorem setLastTimeoutErrorsOnCore_releaseHeadOnCore (s : SchedulerState) (c c' : CoreId) (v : List (SeLe4n.ThreadId × KernelError)) :
    (s.setLastTimeoutErrorsOnCore c v).releaseHeadOnCore c' = s.releaseHeadOnCore c' := by
  simp [SchedulerState.setLastTimeoutErrorsOnCore, SchedulerState.releaseHeadOnCore]

@[simp] theorem setReschedulePendingOnCore_releaseHeadOnCore (s : SchedulerState) (c c' : CoreId) (v : Bool) :
    (s.setReschedulePendingOnCore c v).releaseHeadOnCore c' = s.releaseHeadOnCore c' := by
  simp [SchedulerState.setReschedulePendingOnCore, SchedulerState.releaseHeadOnCore, SchedulerState.setReschedulePendingOnCore]

@[simp] theorem markReschedulePendingOnCore_releaseHeadOnCore (s : SchedulerState) (c c' : CoreId)  :
    (s.markReschedulePendingOnCore c).releaseHeadOnCore c' = s.releaseHeadOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCore, SchedulerState.releaseHeadOnCore, SchedulerState.setReschedulePendingOnCore]

@[simp] theorem clearReschedulePendingOnCore_releaseHeadOnCore (s : SchedulerState) (c c' : CoreId)  :
    (s.clearReschedulePendingOnCore c).releaseHeadOnCore c' = s.releaseHeadOnCore c' := by
  simp [SchedulerState.clearReschedulePendingOnCore, SchedulerState.releaseHeadOnCore, SchedulerState.setReschedulePendingOnCore]

@[simp] theorem markReschedulePendingOnCoreIf_releaseHeadOnCore (s : SchedulerState) (c c' : CoreId) (b : Bool) :
    (s.markReschedulePendingOnCoreIf c b).releaseHeadOnCore c' = s.releaseHeadOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCoreIf, SchedulerState.releaseHeadOnCore, SchedulerState.setReschedulePendingOnCore]
@[simp] theorem modifyRunQueueEndsOnCore_releaseHeadOnCore (s : SchedulerState) (c c' : CoreId)
    (f : SeLe4n.Kernel.RunQueueEnds → SeLe4n.Kernel.RunQueueEnds) :
    (s.modifyRunQueueEndsOnCore c f).releaseHeadOnCore c' = s.releaseHeadOnCore c' := rfl
@[simp] theorem withReschedulePending_releaseHeadOnCore (s : SchedulerState) (v : PerCoreFlags) (c : CoreId) :
    ({ s with reschedulePending := v } : SchedulerState).releaseHeadOnCore c = s.releaseHeadOnCore c := rfl

@[simp] theorem setCurrentOnCore_releaseCountOnCore (s : SchedulerState) (c c' : CoreId) (v : Option SeLe4n.ThreadId) :
    (s.setCurrentOnCore c v).releaseCountOnCore c' = s.releaseCountOnCore c' := by
  simp [SchedulerState.setCurrentOnCore, SchedulerState.releaseCountOnCore]

@[simp] theorem setRunQueueOnCore_releaseCountOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueue) :
    (s.setRunQueueOnCore c v).releaseCountOnCore c' = s.releaseCountOnCore c' := by
  simp [SchedulerState.setRunQueueOnCore, SchedulerState.releaseCountOnCore]

@[simp] theorem setRunQueueEndsOnCore_releaseCountOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.RunQueueEnds) :
    (s.setRunQueueEndsOnCore c v).releaseCountOnCore c' = s.releaseCountOnCore c' := by
  simp [SchedulerState.setRunQueueEndsOnCore, SchedulerState.releaseCountOnCore]
@[simp] theorem setReplenishQueueOnCore_releaseCountOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.Kernel.ReplenishQueue) :
    (s.setReplenishQueueOnCore c v).releaseCountOnCore c' = s.releaseCountOnCore c' := by
  simp [SchedulerState.setReplenishQueueOnCore, SchedulerState.releaseCountOnCore]

@[simp] theorem setActiveDomainOnCore_releaseCountOnCore (s : SchedulerState) (c c' : CoreId) (v : SeLe4n.DomainId) :
    (s.setActiveDomainOnCore c v).releaseCountOnCore c' = s.releaseCountOnCore c' := by
  simp [SchedulerState.setActiveDomainOnCore, SchedulerState.releaseCountOnCore]

@[simp] theorem setDomainTimeRemainingOnCore_releaseCountOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainTimeRemainingOnCore c v).releaseCountOnCore c' = s.releaseCountOnCore c' := by
  simp [SchedulerState.setDomainTimeRemainingOnCore, SchedulerState.releaseCountOnCore]

@[simp] theorem setDomainScheduleIndexOnCore_releaseCountOnCore (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setDomainScheduleIndexOnCore c v).releaseCountOnCore c' = s.releaseCountOnCore c' := by
  simp [SchedulerState.setDomainScheduleIndexOnCore, SchedulerState.releaseCountOnCore]

@[simp] theorem setLastTimeoutErrorsOnCore_releaseCountOnCore (s : SchedulerState) (c c' : CoreId) (v : List (SeLe4n.ThreadId × KernelError)) :
    (s.setLastTimeoutErrorsOnCore c v).releaseCountOnCore c' = s.releaseCountOnCore c' := by
  simp [SchedulerState.setLastTimeoutErrorsOnCore, SchedulerState.releaseCountOnCore]

@[simp] theorem setReschedulePendingOnCore_releaseCountOnCore (s : SchedulerState) (c c' : CoreId) (v : Bool) :
    (s.setReschedulePendingOnCore c v).releaseCountOnCore c' = s.releaseCountOnCore c' := by
  simp [SchedulerState.setReschedulePendingOnCore, SchedulerState.releaseCountOnCore, SchedulerState.setReschedulePendingOnCore]

@[simp] theorem markReschedulePendingOnCore_releaseCountOnCore (s : SchedulerState) (c c' : CoreId)  :
    (s.markReschedulePendingOnCore c).releaseCountOnCore c' = s.releaseCountOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCore, SchedulerState.releaseCountOnCore, SchedulerState.setReschedulePendingOnCore]

@[simp] theorem clearReschedulePendingOnCore_releaseCountOnCore (s : SchedulerState) (c c' : CoreId)  :
    (s.clearReschedulePendingOnCore c).releaseCountOnCore c' = s.releaseCountOnCore c' := by
  simp [SchedulerState.clearReschedulePendingOnCore, SchedulerState.releaseCountOnCore, SchedulerState.setReschedulePendingOnCore]

@[simp] theorem markReschedulePendingOnCoreIf_releaseCountOnCore (s : SchedulerState) (c c' : CoreId) (b : Bool) :
    (s.markReschedulePendingOnCoreIf c b).releaseCountOnCore c' = s.releaseCountOnCore c' := by
  simp [SchedulerState.markReschedulePendingOnCoreIf, SchedulerState.releaseCountOnCore, SchedulerState.setReschedulePendingOnCore]
@[simp] theorem modifyRunQueueEndsOnCore_releaseCountOnCore (s : SchedulerState) (c c' : CoreId)
    (f : SeLe4n.Kernel.RunQueueEnds → SeLe4n.Kernel.RunQueueEnds) :
    (s.modifyRunQueueEndsOnCore c f).releaseCountOnCore c' = s.releaseCountOnCore c' := rfl
@[simp] theorem withReschedulePending_releaseCountOnCore (s : SchedulerState) (v : PerCoreFlags) (c : CoreId) :
    ({ s with reschedulePending := v } : SchedulerState).releaseCountOnCore c = s.releaseCountOnCore c := rfl
@[simp] theorem setReleaseHeadOnCore_releaseHeadOnCore_self (s : SchedulerState) (c : CoreId) (v : Nat) :
    (s.setReleaseHeadOnCore c v).releaseHeadOnCore c = v := by
  simp [SchedulerState.setReleaseHeadOnCore, SchedulerState.releaseHeadOnCore]
@[simp] theorem setReleaseHeadOnCore_releaseHeadOnCore_ne (s : SchedulerState) (c c' : CoreId) (v : Nat) (h : c ≠ c') :
    (s.setReleaseHeadOnCore c v).releaseHeadOnCore c' = s.releaseHeadOnCore c' := by
  simp only [SchedulerState.setReleaseHeadOnCore, SchedulerState.releaseHeadOnCore]
  exact SeLe4n.PerCoreVector.get_set_ne _ c c' v h

/-- Writing a core's slot back unchanged is the identity. -/
@[simp] theorem setReleaseHeadOnCore_releaseHeadOnCore_get (s : SchedulerState) (c : CoreId) :
    s.setReleaseHeadOnCore c (s.releaseHeadOnCore c) = s := by
  unfold SchedulerState.setReleaseHeadOnCore SchedulerState.releaseHeadOnCore
  cases s; simp [Vector.get]
@[simp] theorem setReleaseCountOnCore_releaseCountOnCore_self (s : SchedulerState) (c : CoreId) (v : Nat) :
    (s.setReleaseCountOnCore c v).releaseCountOnCore c = v := by
  simp [SchedulerState.setReleaseCountOnCore, SchedulerState.releaseCountOnCore]
@[simp] theorem setReleaseCountOnCore_releaseCountOnCore_ne (s : SchedulerState) (c c' : CoreId) (v : Nat) (h : c ≠ c') :
    (s.setReleaseCountOnCore c v).releaseCountOnCore c' = s.releaseCountOnCore c' := by
  simp only [SchedulerState.setReleaseCountOnCore, SchedulerState.releaseCountOnCore]
  exact SeLe4n.PerCoreVector.get_set_ne _ c c' v h

/-- Writing a core's slot back unchanged is the identity. -/
@[simp] theorem setReleaseCountOnCore_releaseCountOnCore_get (s : SchedulerState) (c : CoreId) :
    s.setReleaseCountOnCore c (s.releaseCountOnCore c) = s := by
  unfold SchedulerState.setReleaseCountOnCore SchedulerState.releaseCountOnCore
  cases s; simp [Vector.get]
@[simp] theorem setReleaseHeadOnCore_releaseCountOnCore' (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseHeadOnCore c v).releaseCountOnCore c' = s.releaseCountOnCore c' := rfl
@[simp] theorem setReleaseCountOnCore_releaseHeadOnCore' (s : SchedulerState) (c c' : CoreId) (v : Nat) :
    (s.setReleaseCountOnCore c v).releaseHeadOnCore c' = s.releaseHeadOnCore c' := rfl

end SchedulerState

/-- WS-G4: Compatibility alias — `runnable` projects to the flat list maintained
    inside `RunQueue` for proof/projection compatibility. -/
noncomputable abbrev SchedulerState.runnable (s : SchedulerState) : List SeLe4n.ThreadId :=
  (s.runQueueOnCore bootCoreId).toList

/-- X2-B/H-2: Check that all domain schedule entries have positive length.
This is a runtime-checkable predicate for validating domain schedule
configurations before they are installed. -/
def SchedulerState.domainScheduleAllPositive (schedule : List DomainScheduleEntry) : Bool :=
  schedule.all (fun e => e.length > 0)

-- `SlotRef` and its `Hashable` instance live in `Model/Object/Types.lean`,
-- beside `CapTarget` and `Capability`.  An address into a CNode is part of the
-- object model rather than of whole-system state, and `IpcMessage` — which sits
-- below this module — has to name one, since a transferred capability now
-- carries the slot it came from so the derivation tree records the real source.
-- The namespace is the same (`SeLe4n.Model`), so the qualified name is
-- unchanged and every reference here still resolves through the import.

/-- Lifecycle metadata required by the first M4-A transition story.

`objectTypes` keeps object-store identity explicit: every store records the
stored object's type beside it, and `objectTypeMetadataConsistent` is the
relation it is held to.  Its runtime reader was the in-place retype's type
check, retired in WS-ZA ZA5.4 part 14.

`v0.35.78`: the capability-reference table — `capabilityRefs : RHTable SlotRef
CapTarget`, "the target named by each populated capability slot reference" —
is **retired**, together with its two slot-level writers (`storeCapabilityRef`,
`revokeAndClearRefsState`), its reader (`lookupCapabilityRefMeta`) and the
conjunct named for it (`capabilityRefMetadataConsistent`).  Measured before
deciding: no executable code read the table; every consumer of a slot's
target reads the slot itself through `SystemState.lookupSlotCap`, which
resolves in `O(1)` and yields the whole capability, and a target-to-slots
query has no answer in a forward table at all; the reader was defined over
the object store, so the invariant was definitionally true and every
lifecycle-layer predicate built on it was a tautology; the boot builder never
populated the table while installing populated CNodes; and every CNode store
paid a fold over the CNode's slots to maintain it, twice.  A cache of a
projection that is already `O(1)`-addressable at its source buys no reader
anything.  `docs/REGISTERED_DEBT.md` records the measurement and the
decision.

WS-G2/WS-H7: metadata maps are HashMap-backed for O(1) amortized lookup,
eliminating closure-chain growth from repeated updates. -/
structure LifecycleMetadata where
  /-- The type table, as ghost state (`LifecycleMetadata.objectTypes`): proofs
  read it, and the compiled kernel stores none of it (WS-UC UC2).  It agrees
  with the object table on every reachable state
  (`SystemState.bookkeepingAgrees`), so a compiled type read asks the object
  table (`SystemState.getObjectType?`). -/
  objectTypesGhost : SeLe4n.Erased (RHTable SeLe4n.ObjId KernelObjectType)

/-- **The type table** (WS-UC UC2: a ghost).  Only proofs read it. -/
@[reducible] noncomputable def LifecycleMetadata.objectTypes (m : LifecycleMetadata) :
    RHTable SeLe4n.ObjId KernelObjectType :=
  m.objectTypesGhost.out

@[simp] theorem LifecycleMetadata.objectTypes_mk (g : SeLe4n.Erased (RHTable SeLe4n.ObjId KernelObjectType)) :
    (LifecycleMetadata.mk g).objectTypes = g.out := rfl

@[simp] theorem LifecycleMetadata.objectTypesGhost_out (m : LifecycleMetadata) :
    m.objectTypesGhost.out = m.objectTypes := rfl

/-- R7-A.1/M-17: A single TLB entry caching an address translation.

    On ARM64, the TLB caches `(ASID, VAddr, PAddr, PagePermissions)` tuples.
    Stale entries after page table modification are a security concern — the
    `tlbConsistent` invariant (in `TlbModel.lean`) enforces that all cached
    entries match the current page tables.

    AK7-J (F-M11 / MEDIUM): `asidGeneration` is a per-entry tag.  A walked
    entry carries generation `0`; a core's spare cells carry their own index,
    so no two cells are one constant (`TlbEntry.spareCell`).  A released
    ASID's entries are retired by invalidation (`adapterFlushTlbByAsid` and
    the `.aside1` round), not by comparing generations. -/
structure TlbEntry where
  asid : SeLe4n.ASID
  vaddr : SeLe4n.VAddr
  paddr : SeLe4n.PAddr
  perms : PagePermissions
  /-- AK7-J (F-M11): the entry's generation tag: `0` for an entry a walk
      caches, a spare cell's index for a spare cell. -/
  asidGeneration : Nat := 0
  deriving Repr, DecidableEq, BEq

/-- R7-A.1/M-17: Abstract TLB state: a collection of cached translation entries.

    The list representation is intentionally simple — hardware TLBs are
    associative caches, but for invariant reasoning we only need membership
    queries, not performance-optimal lookup. -/
structure TlbState where
  entries : List TlbEntry
  deriving Repr

instance : Inhabited TlbState where
  default := { entries := [] }

/-- An empty TLB with no cached entries. -/
def TlbState.empty : TlbState := { entries := [] }

/-- **WS-SM SM7.D.1**: a cached instruction-cache line, identified by the
    **executable translation the instruction fetch resolved through**.

    ARMv8-A instruction caches are physically tagged from software's point of
    view (ARM ARM D7.2 — a VIPT I-cache must behave as PIPT to software), so a
    line's *identity* is its physical address `paddr`.  The `(asid, vaddr,
    perms)` triple records the mapping that produced the fetch: that is what
    makes a line **stale**, because the kernel controls mappings, not the
    content a running thread writes.  Keeping the same field shape as
    `TlbEntry` is deliberate — an I-cache line's provenance *is* a translation
    plus the requirement that it was executable, so the whole page-table frame
    algebra proven for `TlbEntry` (`tlbEntryConsistent` and its
    `…_of_frame` / `…_entry_consistent_frame` family) carries over unchanged
    (`ICacheLine.toTranslation` in
    `SeLe4n/Kernel/Architecture/PerCoreCacheModel.lean`).

    Unlike the TLB, the I-cache is **not** hardware-coherent with the data side
    or with other PEs' instruction caches, so cross-core maintenance is a
    software obligation — the SM7.D subject. -/
structure ICacheLine where
  /-- The address space the fetch ran in. -/
  asid : SeLe4n.ASID
  /-- The virtual address fetched. -/
  vaddr : SeLe4n.VAddr
  /-- The physical address the line was filled from — the hardware tag. -/
  paddr : SeLe4n.PAddr
  /-- The permissions the resolving translation carried.  A fetch only happens
      through an *executable* mapping, so `perms.execute = true` for every
      admissible line (`icacheLineConsistent`). -/
  perms : PagePermissions
  deriving Repr, DecidableEq, BEq

/-- **WS-SM SM7.D.1**: abstract per-core instruction-cache state — the lines a
    single PE currently holds.  List-represented for exactly the reason
    `TlbState` is: invariant reasoning needs membership, not associative
    lookup. -/
structure ICacheState where
  lines : List ICacheLine
  deriving Repr, DecidableEq

/-- **WS-SM SM7.D.4**: the translation an instruction-cache line was filled
    through, as a `TlbEntry`.

    The bridge that lets the whole page-table frame algebra proven for
    `tlbEntryConsistent` (SM7.C.5 / SM7.F) carry over to the instruction side
    unchanged: an I-cache line's provenance *is* a translation, plus the
    requirement that it was executable.  Defined here (rather than in the
    SM7.D model module) because both types live in `SeLe4n.Model`, so
    dot-notation `l.toTranslation` resolves in every consumer. -/
def ICacheLine.toTranslation (l : ICacheLine) : TlbEntry :=
  { asid := l.asid, vaddr := l.vaddr, paddr := l.paddr, perms := l.perms }

/-- **WS-SM SM7.D.1**: a cold instruction cache — no lines held. -/
def ICacheState.empty : ICacheState := { lines := [] }

instance : Inhabited ICacheState where
  default := ICacheState.empty

/-- R7-A.3: Full TLB flush — invalidates all cached entries.
    On ARM64 this corresponds to `TLBI ALLE1` or `TLBI VMALLE1IS`.

    S5-J: Complexity is O(1) — returns a fresh empty TLB state. -/
def adapterFlushTlb (_tlb : TlbState) : TlbState :=
  TlbState.empty

/-- R7-A.3: Per-ASID TLB flush — invalidates all entries for a specific ASID.
    On ARM64 this corresponds to `TLBI ASIDE1, <asid>`.

    S5-J: Complexity is O(n) where n = `entries.length`. Acceptable because
    TLB sizes are bounded by hardware (ARM Cortex-A76 TLB has ≤1280 entries
    across all levels, and the model tracks only actively cached entries). -/
def adapterFlushTlbByAsid (tlb : TlbState) (asid : SeLe4n.ASID) : TlbState :=
  { entries := tlb.entries.filter (·.asid != asid) }

/-! ### The interrupt nodes' reserved ids

WS-ZA ZA6.32: seL4's `interrupt_irq_node line`, a CNode of one slot per
interrupt line that the kernel owns (`SeLe4n.Kernel.Architecture`'s interrupt
node section reads and writes it); the reserved ids (`irqNodeId`) are with
the object types, where the reserved-object refusal reads them. -/

/-- The node's one slot. -/
@[inline] def irqNodeSlot : SeLe4n.Slot := SeLe4n.Slot.ofNat 0

/-- The address of line `line`'s node slot. -/
@[inline] def irqNodeAddr (line : Nat) : SlotRef := ⟨irqNodeId line, irqNodeSlot⟩


/-- R7-A.3: Per-VAddr TLB flush — invalidates entries for a specific (ASID, VAddr).
    On ARM64 this corresponds to `TLBI VAE1, <asid, vaddr>`.

    S5-J: Complexity is O(n) where n = `entries.length`. Same bound as
    `adapterFlushTlbByAsid` — hardware TLB sizes are fixed and small. -/
def adapterFlushTlbByVAddr (tlb : TlbState) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr) : TlbState :=
  { entries := tlb.entries.filter (fun e => !(e.asid == asid && e.vaddr == vaddr)) }

structure SystemState where
  machine : SeLe4n.MachineState
  /-- Q2-C: Object store backed by `RHTable` (verified Robin Hood hash table)
      for O(1) amortized lookup with machine-checked invariants.

      S4-J: All `objects` uses in production kernel code are lookup-only
      (`objects[oid]?`, `objects.get?`). No operation iterates over the
      object store in an order-dependent manner. This is critical because
      `RHTable` iteration order (via `fold`/`toList`) depends on internal
      slot layout and is not deterministic across resize operations.

      **Audit (S4-J):** Two lifecycle cleanup functions use `objects.fold`:
      `removeFromAllEndpointQueues` and `removeFromNotificationWaitQueue`
      (Lifecycle/Operations.lean). Both are order-independent — they apply
      the same idempotent per-object transformation regardless of iteration
      order. The `freeze` function in FrozenState.lean uses `objects.toList`
      to snapshot the object store, but the resulting `FrozenMap` is keyed
      by `ObjId` with O(1) lookup, so insertion order does not affect
      semantics. No order-dependent iteration patterns exist. -/
  objects : RHTable SeLe4n.ObjId KernelObject
  /-- L-05/WS-E6: Index of the object IDs in the store, as ghost state
      (`SystemState.objectIndex`).  `storeObject` prepends a new ID and never
      removes one (`storeObject_objectIndex_monotone`), and the retire of an
      object removes its ID with its object-table entry (`retireCarvedObject`).

      WS-UC UC2: a ghost.  The compiled kernel stores none of it; it agrees
      with the object table on every reachable state
      (`SystemState.bookkeepingAgrees`: its members are exactly the stored
      IDs, each once), so its length is `objects.size` and every walk the
      kernel makes walks the object table. -/
  objectIndexGhost : SeLe4n.Erased (List SeLe4n.ObjId)
  /-- WS-G2/F-P10: the index as a hash set, as ghost state
      (`SystemState.objectIndexSet`, WS-UC UC2).  It agrees with the object
      table on every reachable state (`SystemState.bookkeepingAgrees`), so a
      compiled membership read asks the object table. -/
  objectIndexSetGhost : SeLe4n.Erased (RHSet SeLe4n.ObjId) := SeLe4n.Erased.mk default
  scheduler : SchedulerState
  lifecycle : LifecycleMetadata
  /-- WS-Q1-B: Registry of concrete interface specifications keyed by InterfaceId. -/
  interfaceRegistry : RHTable SeLe4n.InterfaceId InterfaceSpec := {}
  /-- WS-SX SX53.1 (D87): **the labels' object-id ranges and their free ids**,
      one pool per range, set at boot.  A retype draws its new objects' ids
      from the pool whose range holds its untyped's id (`drawnObjId?`), never
      from the caller.  Empty by default: a state with no range has no id to
      give, and its retypes are refused with `objectStoreCapacityExceeded`. -/
  idPools : Array ObjIdPool := #[]
  /-- WS-SX SX53.2 (D84): **the kernel's ASID pool table**, seL4's
      `armKSASIDTable`: slot `k` holds the pool of the ASIDs
      `k * asidPoolSize` to `(k + 1) * asidPoolSize - 1`, as its binding
      array, once a pool is made there (`AsidPoolTable`).  An ASID resolves
      through it in two levels, its high bits to the slot and its low bits to
      the pool's entry (`SystemState.asidLookup`, seL4's `findMapForASID`).
      Its size is `asidPoolCount`, by its type.  Set at boot; no slot holds a
      pool by default. -/
  asidPools : AsidPoolTable := AsidPoolTable.empty
  /-- WS-SX SX53.2 part 3: **the kernel's own address space**, seL4's
      `armKSGlobalUserVSpace`: the root the boot installs for the kernel, at
      ASID `0` (`ASID.invalid`), which no pool entry names
      (`SystemState.asidLookup_invalid`).  Set at boot; none by default. -/
  globalVSpaceRoot : Option SeLe4n.ObjId := none
  /-- WS-E4/C-03: the Capability Derivation Tree.  Its nodes are slots: since
      WS-ZA ZA5.3 part 2 a slot is its own derivation node, as seL4's `cte_t`
      is its own mapping-database node. -/
  cdt : CapDerivationTree := .empty
  /-- R7-A.1/M-17: Abstract TLB state, tracking cached address translations.
      Empty by default (no stale entries at boot). Operations that modify page
      tables must flush the TLB to maintain `tlbConsistent`.

      Under SMP this is the boot core's view; the cross-core invalidation
      coordination lives in the `tlbShootdown` field below (WS-SM SM7.A),
      and SM7.C generalises this field to a per-core `Vector`. -/
  tlb : TlbState := TlbState.empty
  /-- WS-SM SM7.A: per-core TLB-shootdown coordination state — the
      pending-invalidation queues and acknowledgment flags of
      `SeLe4n/Kernel/Architecture/TlbShootdown.lean`.

      This field realises the SM7 plan's §4.1
      "`pendingShootdowns : Vector (List TlbShootdownDescriptor)
      coreCount` in `ConcurrencyState`" placement in the codebase's
      actual state architecture: `SystemState` is the kernel's runtime
      state (there is no separate `ConcurrencyState` structure).

      Defaults to `TlbShootdownState.initial` — the quiescent boot
      state (all queues empty, every core's acknowledged generation
      zero, and `roundGeneration` zero, so `ackOnCore` holds
      vacuously because no round has been opened), matching the Rust
      `SHOOTDOWN_ACK` slots' `acked_gen` boot value; pinned by
      `default_tlbShootdown_initial` / the SM7.A default-state
      theorems below.

      **Mutators**: exclusively the SM7.B shootdown protocol
      transitions (`tlbShootdownBroadcast{,Coalescing}` + the
      `.tlbShootdownReq` SGI handler `handleTlbShootdownReqOnCore`,
      `TlbShootdownProtocol.lean`), going exclusively through the
      SM7.A operations (`enqueueShootdown{,OrCoalesce}` /
      `drainShootdowns` / `acknowledgeShootdown` /
      `beginShootdownRound{,For}`), never the raw setters, so the
      `pendingBounded` capacity invariant — the 12th
      `proofLayerInvariantBundle` conjunct since SM7.B — is carried
      by construction (`…_preserves_pendingBounded` family).  Every
      other transition frames this field (`{ st with … }` updates
      never mention it; pinned per-operation by the
      `…_tlbShootdown_eq` frame families).

      **Information flow**: the field is not yet part of the IF
      projection surface — no transition reads it, so it cannot yet
      influence any observable.  SM7.B's protocol NI obligations and
      the SM8 per-core observable-state migration take it into the
      projection together with the transitions that consume it. -/
  tlbShootdown : SeLe4n.Kernel.Architecture.TlbShootdownState :=
    SeLe4n.Kernel.Architecture.TlbShootdownState.initial
  /-- WS-ZA ZA5.4: **the descriptor cells the last shootdown drain retired** —
      the drained queue, its list cell, its descriptor and the descriptor's
      operand, held so that the next round a page unmap posts writes its
      descriptor over them in place (a hardware mailbox reused round after
      round).  Logically one value (`Squash`), so no theorem reads it
      (`SystemState.with_shootdownDescriptorSpare`): only the compiled kernel
      sees the cells. -/
  shootdownDescriptorSpare : Squash (List SeLe4n.Kernel.Architecture.TlbShootdownDescriptor) :=
    Squash.mk []
  /-- WS-ZA ZA5.4: **the list cell the last shootdown round's operands were
      handed to the round in** — kept by the round's catch-up so that the next
      commit's seam hands its operand over in that cell.  Logically one value
      (`SystemState.with_shootdownOpsSpare`), read by no theorem. -/
  shootdownOpsSpare : Squash (List SeLe4n.Kernel.Architecture.TlbInvalidation) :=
    Squash.mk []
  /-- WS-UC UC1: **the descriptor cells the last ASID round's drain retired** —
      `shootdownDescriptorSpare`'s counterpart for an ASID round (`.aside1`,
      the round a VSpace root's final delete posts), held apart because a page
      descriptor's operand cell cannot hold an ASID operand nor the reverse.
      Logically one value (`SystemState.with_shootdownAsidDescriptorSpare`). -/
  shootdownAsidDescriptorSpare : Squash (List SeLe4n.Kernel.Architecture.TlbShootdownDescriptor) :=
    Squash.mk []
  /-- WS-UC UC1: `shootdownOpsSpare`'s counterpart for an ASID round's operand
      list.  Logically one value (`SystemState.with_shootdownAsidOpsSpare`). -/
  shootdownAsidOpsSpare : Squash (List SeLe4n.Kernel.Architecture.TlbInvalidation) :=
    Squash.mk []
  /-- **The collapse descriptors**: one cell and descriptor per core, provisioned
      at boot with the full invalidate as its operand, that a full queue's
      collapse writes its initiator and generation into, so a collapse builds
      nothing and loses no page descriptor's operand.  Logically one value
      (`SystemState.with_shootdownCollapseSpare`). -/
  shootdownCollapseSpare : Squash (List SeLe4n.Kernel.Architecture.TlbShootdownDescriptor) :=
    Squash.mk []
  /-- **The collapse operand cell**: the list cell, provisioned at boot, that a
      commit's posted full invalidate is handed over in.  Logically one value
      (`SystemState.with_shootdownCollapseOpsSpare`). -/
  shootdownCollapseOpsSpare : Squash (List SeLe4n.Kernel.Architecture.TlbInvalidation) :=
    Squash.mk []
  /-- WS-SM SM7.C.1: per-core TLB model — every core's independently
      cached address-translation view.

      The scalar `tlb` field above is the pre-SMP single-core (boot-core)
      abstract TLB (WS-H11/M-17): its flush operations (`adapterFlushTlb*`,
      the `.WithFlush` VSpace ops) manage one view.  Under SMP each PE
      caches translations in its own TLB, so an invalidation issued on one
      core does not reach another core's TLB without the SM7.B shootdown
      protocol.  This field is that generalisation: a
      `Vector TlbState numCores` under the SM4.B path-a discipline
      (`tlbOnCore` / `setTlbOnCore` accessors, store/load algebra, and
      `ext_perCore` in `SeLe4n/Kernel/Architecture/PerCoreTlbModel.lean`),
      with the boot-core slot cohering with the legacy `tlb` view (both
      empty at boot; `default_perCoreTlb`).

      **Semantics**: the SM7.C model operations drive it —
      `tlbInsertOnCore` (the hardware page-table walker filling one core's
      TLB), `tlbInvalidateOnCore` (a local, this-core invalidation), and
      `tlbInvalidateOnAllCores` (the cross-core broadcast).  It is
      **operative on the live shootdown path**, not a parallel spec: the
      live `SyscallDispatchEntry.completeShootdownRounds` catch-up commit
      folds `handleTlbShootdownReqOnCorePerCore` over the round's targets,
      draining each target's posted queue onto *its own* view — the real
      per-descriptor drain, proven equal to Theorem 3.3.1's abstract
      `shootdownRoundViews` vector
      (`shootdownRoundPerCore_perCoreTlb` / `_invalidates_perCore`).  The
      swap is trace-safe: the per-core handler's `tlb` / `tlbShootdown`
      effects are definitionally the SM7.B single-view handler's, so only
      this projection-invisible field additionally evolves.  The scalar
      `tlb` above stays the pre-SMP single-view (all-targets-conflated)
      model; `perCoreTlb` is the per-core **refinement** (the two agree on
      the boot-visible view via `shootdownRoundPerCore_tlb_eq`, and coincide
      empty at boot — they are deliberately *not* forced pointwise-equal,
      since the single view conflates all cores whereas `perCoreTlb` keeps
      them distinct).  The per-core consistency invariant
      `tlbInvalidationConsistent_perCore` (every core's view matches the
      page tables) is the 13th `proofLayerInvariantBundle` conjunct,
      generalising the 9th (`tlbConsistent st st.tlb`).

      Defaults to every core's empty view (`Vector.replicate numCores
      TlbState.empty`) — no stale entries at boot; pinned by
      `default_perCoreTlb`.

      **Information flow**: like `tlb` and `machine.timer`, this field is
      deliberately **not** part of the IF projection surface — projecting a
      TLB view would open a covert timing channel.  Its exclusion from
      `projectState` is the correct behaviour. -/
  perCoreTlb : Vector TlbState numCores :=
    Vector.replicate numCores TlbState.empty
  /-- WS-ZA ZA5.4: **the entry cells each core's TLB view keeps while unused**
      — the entries an invalidation removed from core `c`'s view, held so that
      the next fill on that core writes its translation over one of them in
      place instead of allocating an entry and its list cell (a hardware TLB's
      fixed set of entries, which an invalidation marks free rather than
      returns).  Logically a single value per core (`Squash`), so no theorem
      reads it and a state with any spares is the state with any other
      (`SystemState.with_perCoreTlbSpare`): only the compiled kernel sees the
      cells. -/
  perCoreTlbSpare : Vector (Squash (List TlbEntry)) numCores :=
    Vector.replicate numCores (Squash.mk [])
  /-- WS-SM SM7.D.1: per-core instruction-cache model — every core's
      independently cached instruction lines.

      The SMP companion of `perCoreTlb` above, for the *other* per-PE cached
      structure a mapping change can invalidate.  The two differ in exactly one
      architecturally decisive way, and that difference is what SM7.D is about:

      * The **data** caches of the PEs in a shareability domain are
        hardware-coherent, and `DC` maintenance *by VA to the Point of
        Coherency* is architecturally visible to every agent in that domain
        (ARM ARM B2.7 / D7.4) — so there is nothing per-core for the kernel to
        track, and no software broadcast to perform.  The D-cache is modelled
        as the single shared view `CacheState.dcache`
        (`Architecture/CacheModel.lean`), and the per-core *reach* of DC
        maintenance is proven, not assumed
        (`dcMaintenanceByVA_reaches_all_cores`).
      * The **instruction** caches are *not* coherent — neither with the data
        side nor across PEs.  `IC IALLU` invalidates only the executing PE;
        reaching the others requires the inner-shareable broadcast variant
        `IC IALLUIS` (or `IC IVAU`, which is broadcast to the Point of
        Unification within the domain).  A stale line on a remote core is the
        instruction-side twin of the SMP-C4 stale-TLB hazard, so it needs a
        per-core model and a kernel-issued broadcast.

      **Semantics**: driven by the SM7.D model operations in
      `SeLe4n/Kernel/Architecture/PerCoreCacheModel.lean` — `icFetchOnCore`
      (the hardware instruction fetch filling one PE's cache),
      `icInvalidateOnCore` (`IC IALLU` / a PE-local `IC IVAU`, which leaves
      every other core stale — the precise SMP hazard), and
      `icInvalidateBroadcast` (`IC IALLUIS` / `IC IVAU`, which reaches every
      core in the sharing domain).  It is **operative on the live path**: the
      `.vspaceUnmap` arm broadcasts an `IC IVAU` for a retired *executable*
      translation, and the carve's frame scrub carries its own
      `cleanRangeIallu` (`PhysicalWrite.icacheMaintenance`), so no line cached
      from a page's previous contents survives the page being handed out.

      The per-core coherency invariant `icacheCoherent_perCore` (every cached
      line still has a live *executable* mapping) is the 14th
      `proofLayerInvariantBundle` conjunct.

      Defaults to every core's cold cache (`Vector.replicate numCores
      ICacheState.empty`) — no lines held at boot; pinned by
      `default_perCoreICache`.

      **Information flow**: like `perCoreTlb`, `tlb`, and `machine.timer`, this
      field is deliberately **not** part of the IF projection surface —
      projecting a cache view would open a covert timing channel.  Its
      exclusion from `projectState` is the correct behaviour
      (`perCoreICache_write_preserves_projection`). -/
  perCoreICache : Vector ICacheState numCores :=
    Vector.replicate numCores ICacheState.empty
  /-- WS-SM SM7.D.1: the instruction-cache maintenance the in-flight transition
      owes the hardware but has not yet emitted — the **emission ledger**.

      **Why it exists.**  Kernel transitions are pure state functions; every
      hardware effect is emitted at the runtime seam
      (`SyscallDispatchEntry.syscallDispatchCrossCoreEntry`), which recovers its
      work from the `(pre, post)` state diff.  The TLB round is recoverable that
      way because it *posts descriptors* into `tlbShootdown`; the
      instruction-cache maintenance had no such record, so the seam previously
      had to key on the shootdown diff and emit the strongest operand
      (`IC IALLUIS`) for **every** unmap — including the common non-executable
      one, which owes nothing.  Reconstructing the precise operand from the
      round's encoded `.vae1` instead would need an `ASID`/`VAddr` round-trip
      whose failure mode is **under**-invalidation, the one direction that is
      unsafe.  This field records exactly what the model broadcast, so the
      runtime emits exactly that.

      **Algebra**: a **list**, appended in record order and drained wholesale.
      It is deliberately *not* a single operand under a join: a join needs a
      top, and `iallu` (`IC IALLUIS`) is not one — it invalidates instruction
      caches but issues no `DC CVAU`, so collapsing a `unifyPage` into it would
      drop that operand's clean to the Point of Unification and leave a
      freshly written instruction fetchable in its *old* form.  Nor is there a
      single operand covering two distinct `unifyPage`s.  The only reduction
      applied is dropping an operand already **covered** by an entry the ledger
      holds (`ICacheInvalidation.covers`, a conservative preorder), so nothing
      is ever lost (`recordIcacheMaintenanceList_covered`).

      **Lifecycle**: written only by `Architecture.withIcacheBroadcast` (the
      combinator both live maintenance seams are built from) and by
      `Architecture.vspaceUnifyInstructionPage`, and cleared by the runtime
      entry in the *same* atomic `modifyGetKernelState` step that commits the
      transition — so every state observed at a syscall boundary carries `[]`
      (`syscallDispatchCrossCoreEntry` drains it, and
      `default_pendingIcacheMaintenance` is the boot witness).  Each record
      appends at most one entry (`recordIcacheMaintenanceList_length_le`) and a
      syscall runs at most one maintenance-bearing transition, so the list is
      bounded at one on the live path: it needs no capacity invariant and no
      `proofLayerInvariantBundle` conjunct — it is a transient emission record,
      not a durable kernel-state component.

      **Information flow**: like `perCoreICache` and `perCoreTlb`, deliberately
      **not** part of the IF projection surface — it names a cache operation, so
      projecting it would leak the same timing information the cache view does
      (`pendingIcacheMaintenance_write_preserves_projection`). -/
  pendingIcacheMaintenance :
      List SeLe4n.Kernel.Architecture.ICacheInvalidation := []
  /-- WS-ZA ZA6.35: **the cells the last drained maintenance ledger held** —
      its list cells and operands, kept by the drain
      (`Architecture.clearIcacheMaintenanceCells`) so that the next record
      writes its operand over them in place instead of building a list cell
      and an operand (`Architecture.recordIcacheUnifyCells`), as the TLB's
      spares are kept.  Logically a single value (`Squash`), so no theorem
      reads it (`SystemState.with_icacheLedgerSpare`). -/
  icacheLedgerSpare : Squash (List SeLe4n.Kernel.Architecture.ICacheInvalidation) :=
    Squash.mk []

  /-- **WS-BP BP7.2: the physical writes a committed transition owes** — the
      stores that make physical memory agree with the address spaces the model
      describes: a descriptor in a table page when a mapping or an installed
      table changes, a page zeroed when it is carved for a thread, and an ASID
      invalidation when a table descriptor is cleared or an ASID is retired.

      The hardware walker reads memory, not `SystemState`, so a transition that
      changes a translation records the store here and the syscall seam
      performs it, **before** the shootdown round, so a translation the
      transition retired is gone from memory before any core drops it from its
      TLB.  **Lifecycle**: written only by `Architecture.recordPhysicalWrites`
      and cleared by the syscall seam in the same atomic step that commits the
      transition (`Architecture.clearPhysicalWrites`), so every state observed
      at a syscall boundary carries `[]`.  **Information flow**: not part of
      the projection surface — it names memory the kernel owns, and
      `pendingPhysicalWrites_write_preserves_projection` is the frame.

      **WS-ZA ZA5.4**: held as a word buffer (`PhysicalWriteLedger`), each write
      three words stored in place; `pendingPhysicalWrites` is its list. -/
  physicalWrites :
      SeLe4n.Kernel.Architecture.PhysicalWriteLedger := .empty

  /-- **WS-ZA ZA5.4: the ledger was drained** — its entries were handed to the
      HAL by the seam that committed them (`Architecture.clearPhysicalWrites`),
      so it owes nothing and the next recorded write starts it over
      (`SystemState.recordPhysicalWrite`).  Draining sets this flag rather than
      emptying the ledger, because the seam hands the ledger itself to the HAL:
      an emptied copy of it would be a fresh record on every transition that
      recorded a write. -/
  physicalWritesDrained : Bool := false

  /-- WS-SM SM8.C.8 / SM9.A.1a / WS-ZA ZA5.10: the **declassification audit
      trail** — the record of every authorized cross-domain downgrade the
      kernel performed, and the **epoch**: how many entries have been drained
      from it so far.

      **Representation** (WS-ZA ZA5.10): a fixed ring (`AuditRing`) of
      `maxDeclassificationAuditEntries` slots made at boot and written in
      place, with the live window's length and the epoch.  A record writes the
      slot after the window; a drain advances the epoch and frees the drained
      slots for the records after it.  The trail in order and the epoch are
      read through `SystemState.declassificationAuditLog` and
      `SystemState.declassificationAuditEpoch`, which every theorem cites.

      Mounted because the trail has to outlive the syscall that writes it.  Up
      to SM8.C the log was a value threaded through `declassifyStoreOnCore`, so
      a chain of downgrades could only be reasoned about *within* one call; the
      live `.declassify` syscall (SM8.C.9) makes each hop a separate kernel
      entry, and a trail that resets between them records nothing.

      **Ordering**: entries are recorded in occurrence order and the
      `timestamp` of an entry is the epoch plus its index, so the trail is
      totally ordered across cores and a cross-core chain can be reconstructed
      (`declassificationAuditLog_timestamp_identifies_event`).  A per-core
      buffer cannot do this — see `crossCoreChain_not_within_one_view`, which
      is why the trail is global and the per-core views
      (`auditLogOnCore`) are *derived* from it rather than the other way round.

      **The epoch** is the offset that turns a *position in the current trail*
      into a *global identity* (`declassificationEventOnCore_timestamp`).  It
      is zero at boot, unchanged by every record and advanced by exactly the
      number of entries a drain removes (`auditDrainVisiblePrefix`, SM9.A.3).
      Without it the producer's `timestamp := log.length` **reuses** a
      timestamp after any prefix removal
      (`preEpochTimestamp_reused_after_drain`, the load-bearing negative).  It
      is unbounded; the reader exports it through the bounded chunk protocol,
      failing closed above `maxAuditFieldChunks`.

      **Capacity**: the ring's type bounds the window (`AuditRing.bounded`),
      and the bound is **fail-closed** — at capacity the declassification
      itself is refused (`recordDeclassificationChecked` returns `none`)
      rather than an entry dropped, because a downgrade the kernel authorized
      and did not record is the exact failure SM8.C exists to prevent.  The
      16th `proofLayerInvariantBundle` conjunct (`auditLogBounded`) is kept,
      discharged by that theorem.

      **Information flow**: like `perCoreTlb`, `perCoreICache` and
      `tlbShootdown`, deliberately **not** part of the IF projection surface.
      The trail records `(srcDomain, dstDomain, targetObject)` triples, so
      projecting it would tell a low observer that a high→low downgrade
      happened and which object it targeted
      (`declassificationAudit_write_preserves_projection`).  The epoch
      **counts** entries, including entries a partially-cleared reader may not
      see, so it reaches only a caller holding the configured audit-monitor
      clearance (`auditReadStatus_partial_hides_generation`).  `storeObject`
      frames the field (`storeObject_declassificationAuditLog_eq`,
      `storeObject_declassificationAuditEpoch_eq`). -/
  declassificationAudit : SeLe4n.Kernel.AuditRing := SeLe4n.Kernel.AuditRing.empty

  /-- WS-SM SM9.B.3: the **declassification refusal ledger** — a saturating
      count of refused declassification attempts and a bounded ring of the most
      recent ones, attributed.

      **Algebra**: a `RefusalLedger` (`InformationFlow/RefusalRecord.lean`) —
      two `Fin`-bounded cumulative counters, a `Vector` ring of
      `refusalRingSize` slots, the slot the next record occupies, and a
      `version` advanced by every write.

      **Lifecycle**: empty at boot; written **only** at the FFI seam
      (`Platform.FFI.syscallDispatchFromAbi`'s error arm) and only for syscalls
      the total `refusalSeamClass` classifies as `.records`; never written by a
      kernel transition, and `storeObject` frames it
      (`storeObject_declassificationRefusals_eq`).  The seam is the right
      writer because `Kernel α`'s `.error` arm carries no post-state, while one
      layer up the boundary already commits a state for every refusal and holds
      every field a record needs.

      **Capacity**: bounded **structurally**, not by an invariant conjunct — a
      `Vector` cannot exceed its size and a `Fin` cannot exceed its ceiling
      (`refusalLedger_bounded_structurally`).  So, unlike the trail, this field
      carries no `proofLayerInvariantBundle` conjunct: there is nothing for a
      transition to preserve that the type does not already guarantee.  At the
      bound the ring **evicts and counts the eviction** (`droppedCount`) rather
      than refusing, which is the opposite of the trail's fail-closed
      behaviour and deliberately so: an authorized downgrade the kernel did not
      record is a soundness failure, an evicted refusal is a monitoring loss —
      and refusing to record would have to be reported to the caller, handing
      an unprivileged subject the ledger's occupancy.

      **Information flow**: outside the IF projection surface, like the trail
      and for a sharper reason — a record names `(subject, subjectDomain,
      syscall, reason, requestedTarget)`, so projecting it would tell a low
      observer that a downgrade was attempted, by whom and against what
      (`declassificationRefusals_write_preserves_projection`).  It is readable
      only by the deployment's configured audit monitor
      (`refusalLedger_requires_full_dominance`), which is a full-dominance gate
      computed from configuration rather than from the ring's surviving rows —
      the ring evicts while its counters are cumulative, so a records-derived
      gate would shrink while the data it guards does not
      (`refusalLedger_records_gate_unsound`). -/
  declassificationRefusals : SeLe4n.Kernel.RefusalLedger := SeLe4n.Kernel.RefusalLedger.initial

/-- **The object index** (WS-UC UC2: a ghost): the stored IDs, newest first.
Only proofs read it; the kernel reads the object table, which it agrees with on
every reachable state (`SystemState.bookkeepingAgrees`). -/
@[reducible] noncomputable def SystemState.objectIndex (st : SystemState) : List SeLe4n.ObjId :=
  st.objectIndexGhost.out

/-- **The object index as a hash set** (WS-UC UC2: a ghost).  Only proofs read
it; the kernel asks the object table. -/
@[reducible] noncomputable def SystemState.objectIndexSet (st : SystemState) : RHSet SeLe4n.ObjId :=
  st.objectIndexSetGhost.out

/-! The ghost readers reduce on a built record and fold back on a state's own
ghost, so `simp` reads a store's ghost write as the value written. -/

@[simp] theorem SystemState.objectIndex_mk {f_machine f_objects f_objectIndexGhost f_objectIndexSetGhost f_scheduler f_lifecycle f_interfaceRegistry f_idPools f_asidPools f_globalVSpaceRoot f_cdt f_tlb f_tlbShootdown f_shootdownDescriptorSpare f_shootdownOpsSpare f_shootdownAsidDescriptorSpare f_shootdownAsidOpsSpare f_shootdownCollapseSpare f_shootdownCollapseOpsSpare f_perCoreTlb f_perCoreTlbSpare f_perCoreICache f_pendingIcacheMaintenance f_icacheLedgerSpare f_physicalWrites f_physicalWritesDrained f_declassificationAudit f_declassificationRefusals} :
    (SystemState.mk f_machine f_objects f_objectIndexGhost f_objectIndexSetGhost f_scheduler f_lifecycle f_interfaceRegistry f_idPools f_asidPools f_globalVSpaceRoot f_cdt f_tlb f_tlbShootdown f_shootdownDescriptorSpare f_shootdownOpsSpare f_shootdownAsidDescriptorSpare f_shootdownAsidOpsSpare f_shootdownCollapseSpare f_shootdownCollapseOpsSpare f_perCoreTlb f_perCoreTlbSpare f_perCoreICache f_pendingIcacheMaintenance f_icacheLedgerSpare f_physicalWrites f_physicalWritesDrained f_declassificationAudit f_declassificationRefusals).objectIndex = f_objectIndexGhost.out := rfl

@[simp] theorem SystemState.objectIndexSet_mk {f_machine f_objects f_objectIndexGhost f_objectIndexSetGhost f_scheduler f_lifecycle f_interfaceRegistry f_idPools f_asidPools f_globalVSpaceRoot f_cdt f_tlb f_tlbShootdown f_shootdownDescriptorSpare f_shootdownOpsSpare f_shootdownAsidDescriptorSpare f_shootdownAsidOpsSpare f_shootdownCollapseSpare f_shootdownCollapseOpsSpare f_perCoreTlb f_perCoreTlbSpare f_perCoreICache f_pendingIcacheMaintenance f_icacheLedgerSpare f_physicalWrites f_physicalWritesDrained f_declassificationAudit f_declassificationRefusals} :
    (SystemState.mk f_machine f_objects f_objectIndexGhost f_objectIndexSetGhost f_scheduler f_lifecycle f_interfaceRegistry f_idPools f_asidPools f_globalVSpaceRoot f_cdt f_tlb f_tlbShootdown f_shootdownDescriptorSpare f_shootdownOpsSpare f_shootdownAsidDescriptorSpare f_shootdownAsidOpsSpare f_shootdownCollapseSpare f_shootdownCollapseOpsSpare f_perCoreTlb f_perCoreTlbSpare f_perCoreICache f_pendingIcacheMaintenance f_icacheLedgerSpare f_physicalWrites f_physicalWritesDrained f_declassificationAudit f_declassificationRefusals).objectIndexSet = f_objectIndexSetGhost.out := rfl

@[simp] theorem SystemState.objectIndexGhost_out (st : SystemState) :
    st.objectIndexGhost.out = st.objectIndex := rfl

@[simp] theorem SystemState.objectIndexSetGhost_out (st : SystemState) :
    st.objectIndexSetGhost.out = st.objectIndexSet := rfl

/-- WS-ZA ZA6.32: **the lines an interrupt-handler capability has been issued
for**, seL4's `intStateIRQTable` entries at `IRQSignal`: a line is added by
`seL4_IRQControl_Get` and removed when its last handler capability is finalised
(`IRQInactive`).  Kept with the derivation tree (`CapDerivationTree.issuedIrqLines`):
a handler's issue is a derivation from the interrupt-control capability, and a
step that leaves the tree leaves it.  The notification a line signals is the
capability in its interrupt node's slot (`irqNodeAddr`), not a part of this set. -/
abbrev SystemState.irqSignalLines (st : SystemState) : InterruptLineSet :=
  st.cdt.issuedIrqLines

/-- WS-ZA ZA5.10: **the declassification audit trail in order** — the live
window of the ring (`AuditRing.toList`).  The specification every theorem about
the trail cites; the writers write the ring. -/
abbrev SystemState.declassificationAuditLog (st : SystemState) :
    SeLe4n.Kernel.DeclassificationAuditLog :=
  st.declassificationAudit.toList

/-- WS-ZA ZA5.10: **the declassification audit epoch** — how many entries have
been drained from the trail since boot (`AuditRing.epoch`). -/
abbrev SystemState.declassificationAuditEpoch (st : SystemState) : Nat :=
  st.declassificationAudit.epoch

/-- WS-ZA ZA5.13: an audit slot's event rebuilt into cells of its own — the
event record, its actor and its snapshot words, each through `opaqueId` — so a
record that writes the slot over in place (`DeclassificationEvent.overwrite`)
finds all three exclusive.  The identity (`freshEvent_eq`). -/
@[inline] def _root_.SeLe4n.Kernel.AuditRing.freshEvent (e : SeLe4n.Kernel.DeclassificationEvent) :
    SeLe4n.Kernel.DeclassificationEvent :=
  { e with
    targetObject := opaqueId e.targetObject
    actor := { e.actor with subject := opaqueId e.actor.subject }
    predecessorWords := { e.predecessorWords with count := opaqueId e.predecessorWords.count } }

theorem _root_.SeLe4n.Kernel.AuditRing.freshEvent_eq (e : SeLe4n.Kernel.DeclassificationEvent) :
    SeLe4n.Kernel.AuditRing.freshEvent e = e := rfl

/-- WS-ZA ZA5.10: the audit ring rebuilt with its own slot array.  The boot's
ring is the shared initial constant, so the first record would copy all of its
slots; each slot passes through `opaqueId`, so the compiler builds a fresh array
rather than handing back the constant's.  WS-ZA ZA5.13: every slot's event is
rebuilt too (`AuditRing.freshEvent`): the initial ring's slots all hold the one
vacant event, so a record writing its slot over in place would otherwise find
that event shared and copy it. -/
@[noinline] def _root_.SeLe4n.Kernel.AuditRing.fresh (r : SeLe4n.Kernel.AuditRing) :
    SeLe4n.Kernel.AuditRing :=
  { r with slots := r.slots.map SeLe4n.Kernel.AuditRing.freshEvent }

theorem _root_.SeLe4n.Kernel.AuditRing.fresh_eq (r : SeLe4n.Kernel.AuditRing) : r.fresh = r := by
  have h : SeLe4n.Kernel.AuditRing.freshEvent = id :=
    funext SeLe4n.Kernel.AuditRing.freshEvent_eq
  simp only [SeLe4n.Kernel.AuditRing.fresh, h, Vector.map_id]

/-- WS-ZA ZA5.10: **the audit ring prepared at boot** — the installed state's
ring gets its own slots (`AuditRing.fresh`), so the first record after boot
writes its slot in place.  The state itself (`withFreshAuditRing_eq`). -/
def SystemState.withFreshAuditRing (st : SystemState) : SystemState :=
  { st with declassificationAudit := st.declassificationAudit.fresh }

theorem SystemState.withFreshAuditRing_eq (st : SystemState) : st.withFreshAuditRing = st := by
  simp only [SystemState.withFreshAuditRing, SeLe4n.Kernel.AuditRing.fresh_eq]

/-- A refusal-ledger slot rebuilt into a cell of its own, through `opaqueId`, so
a record that writes the slot over in place (`RefusalSlot.overwrite`) finds it
exclusive.  The identity (`freshSlot_eq`). -/
@[inline] def _root_.SeLe4n.Kernel.RefusalLedger.freshSlot (s : SeLe4n.Kernel.RefusalSlot) :
    SeLe4n.Kernel.RefusalSlot :=
  { s with subject := opaqueId s.subject }

theorem _root_.SeLe4n.Kernel.RefusalLedger.freshSlot_eq (s : SeLe4n.Kernel.RefusalSlot) :
    SeLe4n.Kernel.RefusalLedger.freshSlot s = s := rfl

/-- The refusal ledger rebuilt with its own slot array and a cell per slot.
The boot's ledger is the shared initial constant, whose slots are one vacant
slot, so the first refusal recorded would copy the array and the slot; each
slot passes through `opaqueId`, so the compiler builds a fresh array of fresh
slots rather than handing back the constant's. -/
@[noinline] def _root_.SeLe4n.Kernel.RefusalLedger.fresh (L : SeLe4n.Kernel.RefusalLedger) :
    SeLe4n.Kernel.RefusalLedger :=
  { L with slots := L.slots.map SeLe4n.Kernel.RefusalLedger.freshSlot }

theorem _root_.SeLe4n.Kernel.RefusalLedger.fresh_eq (L : SeLe4n.Kernel.RefusalLedger) :
    L.fresh = L := by
  have h : SeLe4n.Kernel.RefusalLedger.freshSlot = id :=
    funext SeLe4n.Kernel.RefusalLedger.freshSlot_eq
  simp only [SeLe4n.Kernel.RefusalLedger.fresh, h, Vector.map_id]

/-- **The refusal ledger prepared at boot** — the installed state's ledger gets
its own slots (`RefusalLedger.fresh`), so the first refusal recorded after boot
writes its slot in place.  The state itself (`withFreshRefusalLedger_eq`). -/
def SystemState.withFreshRefusalLedger (st : SystemState) : SystemState :=
  { st with declassificationRefusals := st.declassificationRefusals.fresh }

theorem SystemState.withFreshRefusalLedger_eq (st : SystemState) :
    st.withFreshRefusalLedger = st := by
  simp only [SystemState.withFreshRefusalLedger, SeLe4n.Kernel.RefusalLedger.fresh_eq]

/-- A register file rebuilt through `opaqueWord`: its own cell. -/
@[inline] def RegisterFile.fresh (rf : RegisterFile) : RegisterFile :=
  { rf with x0 := opaqueWord rf.x0 }

/-- A priority bucket's ends rebuilt: a cell of its own. -/
@[inline] def _root_.SeLe4n.Kernel.BucketEnds.fresh (b : SeLe4n.Kernel.BucketEnds) :
    SeLe4n.Kernel.BucketEnds :=
  { b with head := opaqueId b.head }

/-- A run queue's ends rebuilt, its bucket table and each priority's entry its
own (WS-ZA ZA6.35): the boot's tables are the shared empty table, one entry
replicated for every priority, so the first enqueue at a priority would have
copied the table and built the entry. -/
@[inline] def _root_.SeLe4n.Kernel.RunQueueEnds.fresh (e : SeLe4n.Kernel.RunQueueEnds) :
    SeLe4n.Kernel.RunQueueEnds :=
  { e with buckets := e.buckets.map SeLe4n.Kernel.BucketEnds.fresh, head := opaqueId e.head }

theorem _root_.SeLe4n.Kernel.RunQueueEnds.fresh_eq :
    SeLe4n.Kernel.RunQueueEnds.fresh = id := by
  have hB : SeLe4n.Kernel.BucketEnds.fresh = id := rfl
  funext e
  simp only [SeLe4n.Kernel.RunQueueEnds.fresh, hB, Array.map_id]
  rfl

/-- WS-ZA ZA6.1: **the per-core slots prepared at boot.**  The boot state's
per-core vectors (each core's register bank and its scheduler slots) are built
from the defaults' constants, `Vector.replicate` of one value, which the
compiled kernel holds as shared values: the first entry on a core then copied
the vector it wrote, and its bank's register file and resident slot (the
secondary entry's first call read 4 on the boot core and 1 on the first
secondary).  Each vector and each element is rebuilt here through an identity
the compiler cannot see through (`opaqueId`, `opaqueWord`), so every core's
slots are the state's own.  The state itself (`withFreshPerCoreSlots_eq`). -/
def SystemState.withFreshPerCoreSlots (st : SystemState) : SystemState :=
  { st with
    machine := { st.machine with
      coreRegs := st.machine.coreRegs.map RegisterFile.fresh
      fpOwnerCode := st.machine.fpOwnerCode.map opaqueId
      residentCode := st.machine.residentCode.map opaqueId }
    scheduler := { st.scheduler with
      runQueueEnds := st.scheduler.runQueueEnds.map SeLe4n.Kernel.RunQueueEnds.fresh
      currentCode := st.scheduler.currentCode.map opaqueId
      activeDomain := st.scheduler.activeDomain.map opaqueId
      domainTimeRemaining := st.scheduler.domainTimeRemaining.map opaqueId
      domainScheduleIndex := st.scheduler.domainScheduleIndex.map opaqueId
      releaseHeadCode := st.scheduler.releaseHeadCode.map opaqueId
      releaseCount := st.scheduler.releaseCount.map opaqueId
      lastTimeoutErrors := st.scheduler.lastTimeoutErrors.map opaqueId } }

theorem SystemState.withFreshPerCoreSlots_eq (st : SystemState) :
    st.withFreshPerCoreSlots = st := by
  have hR : RegisterFile.fresh = id := rfl
  have hE := SeLe4n.Kernel.RunQueueEnds.fresh_eq
  have hN : (opaqueId : Nat → Nat) = id := rfl
  have hD : (opaqueId : SeLe4n.DomainId → SeLe4n.DomainId) = id := rfl
  have hO : (opaqueId : Option SeLe4n.ThreadId → Option SeLe4n.ThreadId) = id := rfl
  have hL : (opaqueId : List (SeLe4n.ThreadId × KernelError) → List (SeLe4n.ThreadId × KernelError))
      = id := rfl
  simp only [SystemState.withFreshPerCoreSlots, hR, hE, hN, hD, hL, Vector.map_id]

/-- WS-ZA ZA6.32: the physical-write ledger rebuilt with its own buffer.  The
boot's ledger is the shared initial constant (`PhysicalWriteLedger.empty`), so
the first write recorded after boot copied its buffer and rebuilt its record
(the first entry to record a write read 2 for it).  The buffer is copied here
into a fresh one (`ByteArray.empty ++ b`, which the compiled kernel builds as a
new array of `b`'s size), so the record and its buffer are the state's own.
The ledger itself (`PhysicalWriteLedger.fresh_eq`). -/
@[noinline] def _root_.SeLe4n.Kernel.Architecture.PhysicalWriteLedger.fresh
    (l : SeLe4n.Kernel.Architecture.PhysicalWriteLedger) :
    SeLe4n.Kernel.Architecture.PhysicalWriteLedger :=
  { l with
    bytes := ByteArray.empty ++ l.bytes
    encodes := by rw [ByteArray.empty_append]; exact l.encodes
    room := by rw [ByteArray.empty_append]; exact l.room }

theorem _root_.SeLe4n.Kernel.Architecture.PhysicalWriteLedger.fresh_eq
    (l : SeLe4n.Kernel.Architecture.PhysicalWriteLedger) : l.fresh = l := by
  cases l
  simp only [SeLe4n.Kernel.Architecture.PhysicalWriteLedger.fresh, ByteArray.empty_append]

/-- WS-SX SX53.3 part 3.7.1: **the boot's copy keeps the provisioned size**:
the installed state's buffer is `ledgerCapacity` entries, allocated here once. -/
theorem _root_.SeLe4n.Kernel.Architecture.PhysicalWriteLedger.size_fresh
    (l : SeLe4n.Kernel.Architecture.PhysicalWriteLedger) : l.fresh.bytes.size = l.bytes.size := by
  rw [SeLe4n.Kernel.Architecture.PhysicalWriteLedger.fresh_eq]

/-- WS-ZA ZA6.32: **the physical-write ledger prepared at boot** — the installed
state's ledger gets its own record and buffer
(`PhysicalWriteLedger.fresh`), so the first write recorded after boot is stored
in place.  The state itself (`withFreshPhysicalWrites_eq`). -/
def SystemState.withFreshPhysicalWrites (st : SystemState) : SystemState :=
  { st with physicalWrites := st.physicalWrites.fresh }

theorem SystemState.withFreshPhysicalWrites_eq (st : SystemState) :
    st.withFreshPhysicalWrites = st := by
  simp only [SystemState.withFreshPhysicalWrites,
    SeLe4n.Kernel.Architecture.PhysicalWriteLedger.fresh_eq]

/-- WS-ZA ZA6.32: **the issued-line set prepared at boot** — the installed
state's derivation tree gets an issued-line set of its own
(`CapDerivationTree.withFreshIrqLines`), so the first `seL4_IRQControl_Get`
after boot writes it in place.  The state itself (`withFreshIrqLines_eq`). -/
def SystemState.withFreshIrqLines (st : SystemState) : SystemState :=
  { st with cdt := st.cdt.withFreshIrqLines }

theorem SystemState.withFreshIrqLines_eq (st : SystemState) :
    st.withFreshIrqLines = st := by
  simp only [SystemState.withFreshIrqLines, CapDerivationTree.withFreshIrqLines_eq]

/-- WS-ZA ZA6.35: one spare TLB entry cell, its own: built out of line, its
generation the cell's index, so no two cells are one constant. -/
@[noinline] def TlbEntry.spareCell (g : Nat) : TlbEntry :=
  { asid := ⟨0⟩, vaddr := default, paddr := default, perms := {}, asidGeneration := g }

/-- WS-ZA ZA6.35: one spare maintenance-ledger operand, its own: built out of
line, its page the cell's index, so it is not a constant. -/
@[noinline] def _root_.SeLe4n.Kernel.Architecture.ICacheInvalidation.spareCell (g : Nat) :
    SeLe4n.Kernel.Architecture.ICacheInvalidation :=
  .unifyPage (SeLe4n.PAddr.ofNat g)

/-- WS-ZA ZA6.35: `k` spare TLB entry cells, numbered from `g`. -/
def TlbEntry.spareCells (g : Nat) : Nat → List TlbEntry
  | 0 => []
  | k + 1 => TlbEntry.spareCell g :: TlbEntry.spareCells (g + 1) k

/-- WS-ZA ZA6.35: the entries a core's TLB holds: the cells the boot gives each
core's view to write its fills over (`SystemState.withFreshCoreCaches`), as a
hardware TLB's entries are its own memory.  Cortex-A76's level-one data TLB
holds 48. -/
def tlbEntryCells : Nat := 48

/-- WS-ZA ZA6.35: **each core's caches prepared at boot.**  The boot state's
per-core TLB views, their spare cells and the instruction-cache views are
`Vector.replicate` constants, so the first fill or maintenance after boot copied
the vector it wrote; each vector is rebuilt here through `opaqueId`.  Each core
is also given its TLB's entry cells (`tlbEntryCells`), numbered past the cells
it already holds so the list is built at boot and not as a constant, which its
fills write over (`tlbPushWalked`) and its invalidations hand back
(`tlbDrainLoop`), and the maintenance ledger is given one operand and its list
cell, which a page unify writes over (`recordIcacheUnifyCells`).  The spares
are logically one value, so this is the state itself
(`withFreshCoreCaches_eq`). -/
def SystemState.withFreshCoreCaches (st : SystemState) : SystemState :=
  { st with
    perCoreTlb := st.perCoreTlb.map opaqueId
    perCoreTlbSpare := st.perCoreTlbSpare.map fun s =>
      Quot.lift (fun l => Squash.mk (TlbEntry.spareCells l.length tlbEntryCells ++ l))
        (fun _ _ _ => Subsingleton.elim _ _) s
    perCoreICache := st.perCoreICache.map opaqueId
    icacheLedgerSpare :=
      Quot.lift (β := Squash (List SeLe4n.Kernel.Architecture.ICacheInvalidation))
        (fun l => Squash.mk (SeLe4n.Kernel.Architecture.ICacheInvalidation.spareCell l.length :: l))
        (fun _ _ _ => Subsingleton.elim _ _) st.icacheLedgerSpare }

theorem SystemState.withFreshCoreCaches_eq (st : SystemState) :
    st.withFreshCoreCaches = st := by
  have hT : (opaqueId : TlbState → TlbState) = id := rfl
  have hI : (opaqueId : ICacheState → ICacheState) = id := rfl
  unfold SystemState.withFreshCoreCaches
  rw [hT, hI, Vector.map_id, Vector.map_id]
  cases st
  simp only [SystemState.mk.injEq, and_true, true_and]
  exact ⟨Vector.ext fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- **WS-BP BP7.2: the physical writes a committed transition owes**, in record
order — the list the ledger's buffer encodes (`SystemState.physicalWrites`). -/
noncomputable def SystemState.pendingPhysicalWrites (st : SystemState) :
    List SeLe4n.Kernel.Architecture.PhysicalWrite :=
  if st.physicalWritesDrained then [] else st.physicalWrites.toList

/-- **WS-ZA ZA5.4: record one physical write** — stored after the writes still
owed, or as the first of a drained ledger. -/
noncomputable def SystemState.recordPhysicalWrite (st : SystemState)
    (w : SeLe4n.Kernel.Architecture.PhysicalWrite) : SystemState :=
  { st with
    physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained w
    physicalWritesDrained := false }

/-- `recordPhysicalWrite` given the write's words, the write itself ghost.  Out
of line, so a caller computes the words — reading the state — before the state
is handed over, and the state is then written in its cell: inlined, the reads
came after the ledger was taken from it and the state was copied. -/
@[noinline] def SystemState.recordPhysicalWriteWords (st : SystemState)
    (w : SeLe4n.Erased SeLe4n.Kernel.Architecture.PhysicalWrite) (t a v : UInt64)
    (h : w.out.words = (t, a, v)) : SystemState :=
  { st with
    physicalWrites := st.physicalWrites.pushWords st.physicalWritesDrained w t a v h
    physicalWritesDrained := false }

/-- `recordPhysicalWrite` as compiled: the words read here, the write never built. -/
@[inline] def SystemState.recordPhysicalWriteInline (st : SystemState)
    (w : SeLe4n.Kernel.Architecture.PhysicalWrite) : SystemState :=
  st.recordPhysicalWriteWords (SeLe4n.Erased.mk w) w.tag w.addr w.value
    (by rw [SeLe4n.Erased.out_mk]; rfl)

@[csimp] theorem SystemState.recordPhysicalWrite_eq_inline :
    @SystemState.recordPhysicalWrite = @SystemState.recordPhysicalWriteInline := rfl

@[simp] theorem SystemState.pendingPhysicalWrites_recordPhysicalWrite (st : SystemState)
    (w : SeLe4n.Kernel.Architecture.PhysicalWrite) :
    (st.recordPhysicalWrite w).pendingPhysicalWrites = st.pendingPhysicalWrites ++ [w] := by
  simp only [SystemState.pendingPhysicalWrites, SystemState.recordPhysicalWrite,
    SeLe4n.Kernel.Architecture.PhysicalWriteLedger.toList_pushAfter]
  cases st.physicalWritesDrained <;> rfl

/-- **WS-ZA ZA5.4: the ledger a seam hands the HAL** — the state's own when it
owes writes, else the empty one (a shared constant, so no record is built). -/
@[inline] def SystemState.drainedPhysicalWrites (st : SystemState) :
    SeLe4n.Kernel.Architecture.PhysicalWriteLedger :=
  if st.physicalWritesDrained then .empty else st.physicalWrites

@[simp] theorem SystemState.toList_drainedPhysicalWrites (st : SystemState) :
    st.drainedPhysicalWrites.toList = st.pendingPhysicalWrites := by
  unfold SystemState.drainedPhysicalWrites SystemState.pendingPhysicalWrites
  cases st.physicalWritesDrained
  · rfl
  · exact SeLe4n.Kernel.Architecture.PhysicalWriteLedger.toList_empty

/-- Abstract owner identity for a slot in this model: the containing CNode object id. -/
abbrev CSpaceOwner := SeLe4n.ObjId

instance : Inhabited SchedulerState where
  default := {}

/-- WS-SM SM4.B.9: the default scheduler state is per-core initialised to the
neutral value on *every* core (plan §3.6).  Each field defaults to
`Vector.replicate numCores <neutral>`, so each conjunct discharges via
`SeLe4n.PerCoreVector.replicate_get` (every slot of a replicate holds the
replicated value). -/
theorem default_state_perCoreInitialized (c : CoreId) :
    (default : SchedulerState).currentOnCore c = none ∧
    (default : SchedulerState).runQueueOnCore c = SeLe4n.Kernel.RunQueue.empty ∧
    (default : SchedulerState).replenishQueueOnCore c = SeLe4n.Kernel.ReplenishQueue.empty ∧
    (default : SchedulerState).activeDomainOnCore c = ⟨0⟩ ∧
    (default : SchedulerState).domainTimeRemainingOnCore c = 5 ∧
    (default : SchedulerState).domainScheduleIndexOnCore c = 0 ∧
    (default : SchedulerState).lastTimeoutErrorsOnCore c = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact PerCoreVector.replicate_get _ _ c
    | (show SeLe4n.ThreadId.ofOptCode ((Vector.replicate numCores 0).get c) = none
       rw [PerCoreVector.replicate_get]; rfl)
    | (simp only [SchedulerState.runQueueOnCore]
       show (SeLe4n.Erased.mk (Vector.replicate numCores SeLe4n.Kernel.RunQueue.empty)).out.get c = _
       rw [SeLe4n.Erased.out_mk]; exact PerCoreVector.replicate_get _ _ c)
    | (simp only [SchedulerState.replenishQueueOnCore]
       show (SeLe4n.Erased.mk (Vector.replicate numCores SeLe4n.Kernel.ReplenishQueue.empty)).out.get c = _
       rw [SeLe4n.Erased.out_mk]; exact PerCoreVector.replicate_get _ _ c)

/-- The default scheduler state's run queue is empty on every core. -/
@[simp] theorem SchedulerState.runQueueOnCore_default (c : CoreId) :
    (default : SchedulerState).runQueueOnCore c = SeLe4n.Kernel.RunQueue.empty :=
  (default_state_perCoreInitialized c).2.1

/-- WS-UC UC3: **the capacity the boot builds the object and ASID tables at**,
`2 ^ 17` slots.  It holds `maxObjects` objects, and as many ASIDs, below the
75% load at which `RHTable.insert` resizes (`4 · 65536 < 3 · 131072`), so on a
state whose tables are this large (`SystemState.tablesPresized`) and whose
object count is in bound an insert never rebuilds a slot array
(`SystemState.objects_insert_eq_insertNoResize`). -/
def bootTableCapacity : Nat := 131072

theorem bootTableCapacity_eq_pow : bootTableCapacity = 2 ^ 17 := rfl

/-- WS-UC UC3: the boot-sized capacity is at least 4, the floor every table keeps. -/
theorem four_le_bootTableCapacity : 4 ≤ bootTableCapacity := by decide

instance : Inhabited SystemState where
  default := {
    machine := default
    objects := {}
    objectIndexGhost := SeLe4n.Erased.mk []
    objectIndexSetGhost := SeLe4n.Erased.mk default
    scheduler := default
    lifecycle := {
      objectTypesGhost := SeLe4n.Erased.mk {}
    }
    interfaceRegistry := {}
    cdt := .empty
    tlb := TlbState.empty
    -- WS-SM SM7.A: TLB-shootdown coordination state starts quiescent
    -- at boot (all pending queues empty; every acknowledged
    -- generation and `roundGeneration` zero, so no round is
    -- outstanding), matching the Rust SHOOTDOWN_ACK slots' `acked_gen`
    -- boot value.
    -- Explicit listing pins the default-state invariant so the
    -- `default_tlbShootdown_initial` / `default_tlbShootdown_quiescent`
    -- theorems (SM7.A) can discharge by `rfl` / the initial-state
    -- theorems.
    tlbShootdown := SeLe4n.Kernel.Architecture.TlbShootdownState.initial
    shootdownDescriptorSpare := Squash.mk []
    shootdownOpsSpare := Squash.mk []
    shootdownAsidDescriptorSpare := Squash.mk []
    shootdownAsidOpsSpare := Squash.mk []
    shootdownCollapseSpare := Squash.mk []
    shootdownCollapseOpsSpare := Squash.mk []
    -- WS-SM SM7.C.1: every core's TLB view starts empty (no stale
    -- translations at boot).  Explicit listing pins the default-state
    -- invariant so `default_perCoreTlb` discharges via
    -- `PerCoreVector.replicate_get`.
    perCoreTlb := Vector.replicate numCores TlbState.empty
    perCoreTlbSpare := Vector.replicate numCores (Squash.mk [])
    -- WS-SM SM7.D.1: every core's instruction cache starts cold (no lines
    -- held at boot).  Explicit listing pins the default-state invariant so
    -- `default_perCoreICache` discharges via `PerCoreVector.replicate_get`.
    perCoreICache := Vector.replicate numCores ICacheState.empty
    -- WS-SM SM7.D.1: nothing is owed to the instruction caches at boot.
    -- Explicit listing pins `default_pendingIcacheMaintenance`.
    pendingIcacheMaintenance := []
    icacheLedgerSpare := Squash.mk []
    -- WS-BP BP7.2: no physical write is owed at boot.
    physicalWrites := .empty
    physicalWritesDrained := false
    -- WS-SM SM8.C.8 / SM9.A.1a: no declassification has occurred and nothing
    -- has been drained at boot, so the audit trail is the empty ring at epoch
    -- zero.  Explicit listing pins `default_declassificationAuditLog` and
    -- `default_declassificationAuditEpoch`, which make
    -- `declassificationAuditLogWellFormed` the boot instance of the
    -- epoch-parameterised predicate.
    declassificationAudit := SeLe4n.Kernel.AuditRing.empty
    -- WS-SM SM9.B.3: no declassification has been refused at boot, so the
    -- refusal ledger is the empty ring with zero counters.  Explicit listing
    -- pins `default_declassificationRefusals`.
    declassificationRefusals := SeLe4n.Kernel.RefusalLedger.initial
  }

/-- WS-UC UC2: the default state's ghost bookkeeping is empty. -/
@[simp] theorem default_objectIndex : (default : SystemState).objectIndex = [] :=
  SeLe4n.Erased.out_mk _

@[simp] theorem default_objectIndexSet : (default : SystemState).objectIndexSet = default :=
  SeLe4n.Erased.out_mk _

@[simp] theorem default_objectTypes :
    (default : SystemState).lifecycle.objectTypes = ({} : RHTable SeLe4n.ObjId KernelObjectType) :=
  SeLe4n.Erased.out_mk _

/-- X2-B/H-2: Checked domain schedule setter — validates that all entries have
positive length before installing the schedule. Returns `.error` on invalid
input to prevent `switchDomain` from setting `domainTimeRemaining` to 0.
Use this instead of directly setting `scheduler.domainSchedule`. -/
def setDomainScheduleChecked (st : SystemState) (schedule : List DomainScheduleEntry) :
    Except String SystemState :=
  if SchedulerState.domainScheduleAllPositive schedule then
    .ok { st with scheduler := { st.scheduler with domainSchedule := schedule } }
  else
    .error "setDomainScheduleChecked: domain schedule contains zero-length entry"

/-- Q2-J: Predicate asserting that every RHTable and RHSet in the system state
satisfies the Robin Hood invariant extension (WF ∧ distCorrect ∧ noDupKeys ∧
probeChainDominant). This is the global well-formedness condition for the
builder-phase state representation.

AI6-D (L-02): This predicate uses a 4-conjunct chain (∧-chain) over the
RHTable/RHSet instances in the state.  The run queue's two tables are not in
it: `RunQueue` carries their invariants as its own fields (WS-ZA ZA4.5). Tuple projection (e.g., `h.2.2.1`) is
structurally fragile — adding a new table field shifts all subsequent
projection indices. Named extractors (Builder.lean:30-116) provide
maintainable access to individual conjuncts without positional dependence.
See AF-26 for design rationale on the projection vs. named-extractor
tradeoff. The conjunction depth is stable under the current invariant
bundle and only changes when new RHTable/RHSet fields are added to
SystemState or its sub-structures. -/
def SystemState.allTablesInvExtK (st : SystemState) : Prop :=
  -- SystemState direct fields
  st.objects.invExtK ∧
  -- LifecycleMetadata
  st.lifecycle.objectTypes.invExtK ∧
  -- Interface registry (the service registry is the endpoints' records,
  -- `SystemState.serviceRegistry`, and holds no table)
  st.interfaceRegistry.invExtK ∧
  -- RHSet invExtK (via table field)
  st.objectIndexSet.table.invExtK

/-- The default SystemState satisfies `allTablesInvExtK` because all tables are
empty, and empty RHTables with capacity 16 trivially satisfy `invExtK`. -/
theorem default_allTablesInvExtK : (default : SystemState).allTablesInvExtK := by
  constructor; exact SeLe4n.Kernel.RobinHood.RHTable.empty_invExtK 16 (by omega)
  constructor
  · show (SeLe4n.Erased.mk ({} : RHTable SeLe4n.ObjId KernelObjectType)).out.invExtK
    rw [SeLe4n.Erased.out_mk]; exact SeLe4n.Kernel.RobinHood.RHTable.empty_invExtK 16 (by omega)
  constructor; exact SeLe4n.Kernel.RobinHood.RHTable.empty_invExtK 16 (by omega)
  show (SeLe4n.Erased.mk (default : RHSet SeLe4n.ObjId)).out.table.invExtK
  rw [SeLe4n.Erased.out_mk]; exact SeLe4n.Kernel.RobinHood.RHSet.empty_invExtK

/-- WS-UC UC3: **the boot's empty state**: the default state with its object and
ASID tables built at `bootTableCapacity`, the state the boot builder starts from
(`mkEmptyIntermediateState`).  The tables are built when it is called
(`RHTable.emptyFresh`), and it is never a module constant (`never_extract`), so
the boot that calls it owns both tables and fills them in place, and no module
initializer builds a boot-sized table.  The default state keeps 16-slot tables:
it seeds every model and test state that is not a boot, and Lean builds each
closed state at module initialization, so boot-sized tables there would be
built once per closed state and kept for the kernel's life. -/
@[noinline, never_extract]
def SystemState.bootEmpty (_ : Unit) : SystemState :=
  { (default : SystemState) with
    objects := RHTable.emptyFresh bootTableCapacity four_le_bootTableCapacity }

/-- WS-UC UC3: the boot's empty state has the default state's every field but the
two tables. -/
theorem SystemState.bootEmpty_eq :
    SystemState.bootEmpty () =
      { (default : SystemState) with
        objects := RHTable.empty bootTableCapacity four_le_bootTableCapacity } := rfl

@[simp] theorem SystemState.bootEmpty_objects :
    (SystemState.bootEmpty ()).objects = RHTable.empty bootTableCapacity four_le_bootTableCapacity :=
  rfl


/-- WS-UC UC3: the boot's empty state satisfies `allTablesInvExtK`: its tables
are empty, the two boot-sized ones as much as the default's. -/
theorem SystemState.bootEmpty_allTablesInvExtK :
    (SystemState.bootEmpty ()).allTablesInvExtK := by
  have h := default_allTablesInvExtK
  exact ⟨SeLe4n.Kernel.RobinHood.RHTable.empty_invExtK _ four_le_bootTableCapacity, h.2⟩

/-- The default state's object store has an empty `toList`. -/
theorem default_objects_toList_empty :
    (default : SystemState).objects.toList = [] :=
  RHTable.toList_empty _ _

-- ============================================================================
-- WS-SM SM7.A — TLB-shootdown state invariants on the default SystemState
-- ============================================================================

/-- WS-SM SM7.A: the default SystemState carries the quiescent
TLB-shootdown boot state.  Pinned by the explicit listing in the
`Inhabited SystemState` instance. -/
theorem default_tlbShootdown_initial :
    (default : SystemState).tlbShootdown =
      SeLe4n.Kernel.Architecture.TlbShootdownState.initial := rfl

/-- WS-SM SM7.A: at boot no shootdown round is in flight — every core's
pending queue is empty and every acknowledgment flag is `true` ("nobody
waited on"), matching the Rust `SHOOTDOWN_ACK` boot value.  Direct
consequence of `default_tlbShootdown_initial` +
`initial_shootdownQuiescent`. -/
theorem default_tlbShootdown_quiescent :
    SeLe4n.Kernel.Architecture.shootdownQuiescent
      (default : SystemState).tlbShootdown := by
  rw [default_tlbShootdown_initial]
  exact SeLe4n.Kernel.Architecture.initial_shootdownQuiescent

/-- WS-SM SM7.A.6: the default SystemState satisfies the shootdown
capacity invariant (empty queues are trivially within
`maxPendingPerCore`). -/
theorem default_tlbShootdown_pendingBounded :
    SeLe4n.Kernel.Architecture.pendingBounded
      (default : SystemState).tlbShootdown :=
  SeLe4n.Kernel.Architecture.pendingBounded_of_shootdownQuiescent
    default_tlbShootdown_quiescent

/-- **WS-SM SM7.F.3 (PR #854 review)**: the default SystemState is
ack-bounded — no core has acknowledged a round that has not been opened
(every slot and the round counter are `0` at boot).  The base case of the
15th `proofLayerInvariantBundle` conjunct. -/
theorem default_tlbShootdown_ackBounded :
    SeLe4n.Kernel.Architecture.ackBounded
      (default : SystemState).tlbShootdown :=
  SeLe4n.Kernel.Architecture.initial_ackBounded

/-- WS-SM SM7.C.1: at boot every core's TLB view is empty — the per-core
generalisation of `tlb := TlbState.empty`.  Discharged by
`PerCoreVector.replicate_get` (every slot of a `Vector.replicate` holds
the replicated value), so `default_perCoreTlb` is available to the SM7.C
per-core-consistency boot witness and to the Boot general bridge
`bootFromPlatform_perCoreTlb_eq`. -/
theorem default_perCoreTlb (c : CoreId) :
    (default : SystemState).perCoreTlb.get c = TlbState.empty :=
  PerCoreVector.replicate_get _ _ c

/-- WS-ZA ZA5.4: a state's shootdown descriptor spare is logically one value —
replacing it leaves the state as it is. -/
theorem SystemState.with_shootdownDescriptorSpare (st : SystemState)
    (v : Squash (List SeLe4n.Kernel.Architecture.TlbShootdownDescriptor)) :
    { st with shootdownDescriptorSpare := v } = st := by
  cases st
  simp only [SystemState.mk.injEq, and_true, true_and]
  exact Subsingleton.elim _ _

/-- WS-ZA ZA5.4: a state's shootdown operand spare is logically one value —
replacing it leaves the state as it is. -/
theorem SystemState.with_shootdownOpsSpare (st : SystemState)
    (v : Squash (List SeLe4n.Kernel.Architecture.TlbInvalidation)) :
    { st with shootdownOpsSpare := v } = st := by
  cases st
  simp only [SystemState.mk.injEq, and_true, true_and]
  exact Subsingleton.elim _ _

/-- WS-UC UC1: a state's ASID-round descriptor spare is logically one value —
replacing it leaves the state as it is. -/
theorem SystemState.with_shootdownAsidDescriptorSpare (st : SystemState)
    (v : Squash (List SeLe4n.Kernel.Architecture.TlbShootdownDescriptor)) :
    { st with shootdownAsidDescriptorSpare := v } = st := by
  cases st
  simp only [SystemState.mk.injEq, and_true, true_and]
  exact Subsingleton.elim _ _

/-- WS-UC UC1: a state's ASID-round operand spare is logically one value —
replacing it leaves the state as it is. -/
theorem SystemState.with_shootdownAsidOpsSpare (st : SystemState)
    (v : Squash (List SeLe4n.Kernel.Architecture.TlbInvalidation)) :
    { st with shootdownAsidOpsSpare := v } = st := by
  cases st
  simp only [SystemState.mk.injEq, and_true, true_and]
  exact Subsingleton.elim _ _

/-- A state's collapse descriptors are logically one value — replacing them
leaves the state as it is. -/
theorem SystemState.with_shootdownCollapseSpare (st : SystemState)
    (v : Squash (List SeLe4n.Kernel.Architecture.TlbShootdownDescriptor)) :
    { st with shootdownCollapseSpare := v } = st := by
  cases st
  simp only [SystemState.mk.injEq, and_true, true_and]
  exact Subsingleton.elim _ _

/-- A state's collapse operand cell is logically one value — replacing it
leaves the state as it is. -/
theorem SystemState.with_shootdownCollapseOpsSpare (st : SystemState)
    (v : Squash (List SeLe4n.Kernel.Architecture.TlbInvalidation)) :
    { st with shootdownCollapseOpsSpare := v } = st := by
  cases st
  simp only [SystemState.mk.injEq, and_true, true_and]
  exact Subsingleton.elim _ _

/-- WS-ZA ZA6.35: a state's maintenance-ledger spares are logically one value —
replacing them leaves the state as it is. -/
theorem SystemState.with_icacheLedgerSpare (st : SystemState)
    (v : Squash (List SeLe4n.Kernel.Architecture.ICacheInvalidation)) :
    { st with icacheLedgerSpare := v } = st := by
  cases st
  simp only [SystemState.mk.injEq, and_true, true_and]
  exact Subsingleton.elim _ _

/-- WS-ZA ZA5.4: a state's TLB spares are logically one value — replacing them
leaves the state as it is. -/
theorem SystemState.with_perCoreTlbSpare (st : SystemState)
    (v : Vector (Squash (List TlbEntry)) numCores) :
    { st with perCoreTlbSpare := v } = st := by
  cases st
  simp only [SystemState.mk.injEq, and_true, true_and]
  exact Vector.ext fun _ _ => Subsingleton.elim _ _

/-- WS-SM SM7.D.1: at boot every core's instruction cache is cold — the
instruction-side twin of `default_perCoreTlb`.  Discharged the same way
(`PerCoreVector.replicate_get`), and consumed by the SM7.D.4 per-core
coherency boot witness `default_icacheCoherent_perCore` and by the Boot
general bridge `bootFromPlatform_perCoreICache_eq`. -/
theorem default_perCoreICache (c : CoreId) :
    (default : SystemState).perCoreICache.get c = ICacheState.empty :=
  PerCoreVector.replicate_get _ _ c

/-- WS-SM SM7.D.1: at boot the instruction-cache emission ledger is empty — no
maintenance is owed before the first transition runs.  The `none`-at-every-
syscall-boundary property the runtime seam maintains starts here. -/
@[simp] theorem default_pendingIcacheMaintenance :
    (default : SystemState).pendingIcacheMaintenance = [] := rfl

/-- WS-BP BP7.2: the boot state owes no physical write. -/
@[simp] theorem default_pendingPhysicalWrites :
    (default : SystemState).pendingPhysicalWrites = [] :=
  SeLe4n.Kernel.Architecture.PhysicalWriteLedger.toList_empty

/-- The reschedule-SGI accumulator (KSC-1): at boot no scheduling point is
owed on any core — every flag starts `false`, so the first remote write a
step makes is the first SGI the commit surfaces. -/
@[simp] theorem default_reschedulePendingOnCore (c : CoreId) :
    (default : SystemState).scheduler.reschedulePendingOnCore c = false :=
  PerCoreFlags.get_none c

/-- WS-SM SM8.C.8: at boot no declassification has occurred, so the audit trail
is empty.  The `.declassify` syscall is the only writer, so this is the trail's
whole content until userspace runs. -/
@[simp] theorem default_declassificationAuditLog :
    (default : SystemState).declassificationAuditLog = [] := rfl

/-- WS-SM SM9.A.1a: at boot nothing has been drained, so the audit epoch is
zero and the trail's timestamps are exactly its indices.  This is what makes
`declassificationAuditLogWellFormed` (the 0-anchored predicate SM8.C shipped)
the boot instance of the epoch-parameterised `auditTimestampsFrom`. -/
@[simp] theorem default_declassificationAuditEpoch :
    (default : SystemState).declassificationAuditEpoch = 0 := rfl

/-- WS-SM SM9.B.3: nothing has been refused at boot, so the refusal ledger is
the empty ring — the base case every refusal-audit statement starts from, and
the reason a boot-state monitor read reports "no attempts" rather than an
unexamined ring. -/
@[simp] theorem default_declassificationRefusals :
    (default : SystemState).declassificationRefusals =
      SeLe4n.Kernel.RefusalLedger.initial := rfl

/-- WS-SM SM9.B.3: and the boot ledger's own components are zero — the form
the suite's "no attempts" assertions read, without unfolding `initial`. -/
@[simp] theorem default_declassificationRefusals_counters :
    (default : SystemState).declassificationRefusals.attemptCount.val = 0 ∧
      (default : SystemState).declassificationRefusals.droppedCount.val = 0 ∧
      (default : SystemState).declassificationRefusals.version = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- WS-SM SM8.C.8: boot witness for the 16th `proofLayerInvariantBundle`
conjunct — the empty trail is within capacity. -/
theorem default_auditLogBounded :
    SeLe4n.Kernel.auditLogBounded (default : SystemState).declassificationAuditLog :=
  SeLe4n.Kernel.auditLogBounded_nil

/-- U2-M: Compile-time completeness witness for `allTablesInvExtK`.
    This theorem destructures `allTablesInvExtK` into exactly 4 named conjuncts.
    If a new RHTable field is added to `SystemState` and included in
    `allTablesInvExtK` without updating this witness, the proof fails. -/
theorem allTablesInvExtK_witness (st : SystemState) (h : st.allTablesInvExtK) :
    st.objects.invExtK ∧
    st.lifecycle.objectTypes.invExtK ∧
    st.interfaceRegistry.invExtK ∧
    st.objectIndexSet.table.invExtK := h

namespace SystemState.allTablesInvExtK

/-! Named projections of `allTablesInvExtK`, so no consumer counts conjuncts:
a table added or removed shifts no reader. -/

theorem objects {st : SystemState} (h : st.allTablesInvExtK) : st.objects.invExtK := h.1
theorem objectTypes {st : SystemState} (h : st.allTablesInvExtK) :
    st.lifecycle.objectTypes.invExtK := h.2.1
theorem interfaceRegistry {st : SystemState} (h : st.allTablesInvExtK) :
    st.interfaceRegistry.invExtK := h.2.2.1
theorem objectIndexSet {st : SystemState} (h : st.allTablesInvExtK) :
    st.objectIndexSet.table.invExtK := h.2.2.2

end SystemState.allTablesInvExtK

/-- The object store's entry for `id`, as stored.  Every typed read below is
compiled through this one lookup (each by a `@[csimp]` equation beside it):
it is `@[noinline]` so the store's probe loop is specialised once rather than
in every module a read is inlined into, and it returns the table's own entry,
so the read allocates nothing; the inlined read's `some` meets its caller's
`match` and is never built.  Proofs reason about `st.objects[id]?`. -/
@[noinline] def SystemState.objectEntry? (st : SystemState) (id : SeLe4n.ObjId) :
    Option (SeLe4n.Kernel.RobinHood.RHEntry SeLe4n.ObjId KernelObject) :=
  st.objects.getEntry? id

theorem SystemState.objects_get?_eq_objectEntry? (st : SystemState) (id : SeLe4n.ObjId) :
    st.objects[id]? = (st.objectEntry? id).map SeLe4n.Kernel.RobinHood.RHEntry.value :=
  SeLe4n.Kernel.RobinHood.RHTable.get?_eq_getEntry?_map st.objects id

abbrev Kernel := SeLe4n.KernelM SystemState KernelError

/-- WS-ZA ZA1.3: a kernel computation whose refusal carries the state it was
refused in.  `Kernel` drops the state on `.error`, so a caller that answers a
refusal from the state it started with must keep that state alive across the
computation, and every table the computation writes is then shared and copied
whole.  A computation proven equal to `RefusalCarrying.ofKernel k` refuses in
exactly the state it was handed, so its caller can read that state off the
refusal instead of keeping its own (WS-ZA D1). -/
abbrev RefusalCarrying (α : Type) :=
  SystemState → Except (KernelError × SystemState) (α × SystemState)

/-- WS-ZA ZA1.3: the specification of a refusal-carrying computation — `k`,
with the state it was handed attached to each refusal.  Compiled, it keeps
that state alive across `k`; a faster form proven equal to it does not. -/
def RefusalCarrying.ofKernel (k : Kernel α) : RefusalCarrying α :=
  fun st =>
    match k st with
    | .error e => .error (e, st)
    | .ok r => .ok r

/-- WS-ZA ZA5.2: `k` split as seL4 splits an invocation into its decode and its
perform.  `admitted` is the checks, read from the state before anything is
written; when they pass, `perform` is the write, total, and the state is handed
to it alone, so every table it writes is written in place
(`ofChecked_eq` is the obligation: an admitted `k` succeeds as `perform`).
Otherwise `ofKernel k`, whose refusal precedes any write. -/
@[inline] def RefusalCarrying.ofChecked (admitted : Bool) (perform : SystemState → SystemState)
    (k : Kernel Unit) : RefusalCarrying Unit :=
  fun st =>
    if admitted then .ok ((), perform st)
    else
      -- `ofKernel k st` written out, so a partial application `k` is applied
      -- here rather than built as a closure for a call.
      match k st with
      | .error e => .error (e, st)
      | .ok r => .ok r

/-- `ofChecked` is `ofKernel` when an admitted `k` is `perform`. -/
theorem RefusalCarrying.ofChecked_eq (admitted : Bool) (perform : SystemState → SystemState)
    (k : Kernel Unit) (st : SystemState)
    (h : admitted = true → k st = .ok ((), perform st)) :
    RefusalCarrying.ofChecked admitted perform k st = RefusalCarrying.ofKernel k st := by
  unfold RefusalCarrying.ofChecked
  cases admitted with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, RefusalCarrying.ofKernel]
    cases k st <;> rfl
  | true => simp only [↓reduceIte, RefusalCarrying.ofKernel, h rfl]

/-- `ofChecked` whose refused path runs the operation `k` the kernel computation
`K` wraps, and `next` on its result, rather than `K` itself
(`ofCheckedThen_eq`).  `K` hands `k`'s refusal on as a refusal of another type,
which builds a cell whenever `k`'s refusal is a shared constant; here `k`'s
refusal meets the caller's own match and is never rebuilt. -/
@[inline] def RefusalCarrying.ofCheckedThen (admitted : Bool)
    (perform : SystemState → SystemState) (k : SystemState → Except KernelError β)
    (next : β → Except KernelError (Unit × SystemState)) : RefusalCarrying Unit :=
  fun st =>
    if admitted then .ok ((), perform st)
    else
      match k st with
      | .error e => .error (e, st)
      | .ok b =>
        match next b with
        | .error e => .error (e, st)
        | .ok r => .ok r

/-- `ofCheckedThen` is `ofKernel K` when `K` is `k` then `next`, and an
admitted `K` is `perform`. -/
theorem RefusalCarrying.ofCheckedThen_eq (admitted : Bool)
    (perform : SystemState → SystemState) (k : SystemState → Except KernelError β)
    (next : β → Except KernelError (Unit × SystemState)) (K : Kernel Unit) (st : SystemState)
    (hK : K st = match k st with
      | .error e => .error e
      | .ok b => next b)
    (h : admitted = true → K st = .ok ((), perform st)) :
    RefusalCarrying.ofCheckedThen admitted perform k next st = RefusalCarrying.ofKernel K st := by
  unfold RefusalCarrying.ofCheckedThen
  cases admitted with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, RefusalCarrying.ofKernel, hK]
    cases k st with
    | error e => rfl
    | ok b => dsimp only; cases next b <;> rfl
  | true => simp only [↓reduceIte, RefusalCarrying.ofKernel, h rfl]

/-- **`ofChecked` whose refusal is read from the state**: the checks read
before any write; admitted, `perform` on the state handed to it alone; refused,
the refusal `refusal?` reads from the state (`some`), answered on the state the
call was made in, so no operation runs and nothing is written.  Only a state
neither admitted nor refused runs `k`: an admitted operation whose in-place
conditions do not hold (a table due a resize, which no reachable state is), `k`
being then the operation itself; where the checks are exact no state reaches it
and `k` is a constant.  The obligation is `ofCheckedRefusing_eq`. -/
@[inline] def RefusalCarrying.ofCheckedRefusing (admitted : Bool)
    (perform : SystemState → SystemState) (refusal? : SystemState → Option KernelError)
    (k : Kernel Unit) : RefusalCarrying Unit :=
  fun st =>
    if admitted then .ok ((), perform st)
    else
      match refusal? st with
      | some e => .error (e, st)
      | none =>
        match k st with
        | .error e => .error (e, st)
        | .ok r => .ok r

/-- `ofCheckedRefusing` is `ofKernel K` when an admitted `K` is `perform`, a
refused `K` refuses with the refusal read, and on a state neither admitted nor
refused `K` is `k`. -/
theorem RefusalCarrying.ofCheckedRefusing_eq (admitted : Bool)
    (perform : SystemState → SystemState) (refusal? : SystemState → Option KernelError)
    (k K : Kernel Unit) (st : SystemState)
    (h : admitted = true → K st = .ok ((), perform st))
    (hR : admitted = false → ∀ e, refusal? st = some e → K st = .error e)
    (hN : admitted = false → refusal? st = none → K st = k st) :
    RefusalCarrying.ofCheckedRefusing admitted perform refusal? k st =
      RefusalCarrying.ofKernel K st := by
  unfold RefusalCarrying.ofCheckedRefusing RefusalCarrying.ofKernel
  cases admitted with
  | true => simp only [↓reduceIte, h rfl]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hE : refusal? st with
    | some e => simp only [hR rfl e hE]
    | none => rw [hN rfl hE]; cases k st <;> rfl

/-- **A checked arm whose refusals are all read in place**: on `admitted` the
writes `perform` make the step; otherwise the refusal `refusal st` is read from
the state, which is handed back whole.  For an operation whose admitted
predicate is exact (a refused check is the only way it fails), so no
specification runs on the compiled path.  The obligation is
`ofCheckedExact_eq`. -/
@[inline] def RefusalCarrying.ofCheckedExact (admitted : Bool)
    (perform : SystemState → SystemState) (refusal : SystemState → KernelError) :
    RefusalCarrying Unit :=
  fun st => if admitted then .ok ((), perform st) else .error (refusal st, st)

/-- `ofCheckedExact` is `ofKernel K` when an admitted `K` is `perform` and a
refused `K` fails with the refusal read in place. -/
theorem RefusalCarrying.ofCheckedExact_eq (admitted : Bool)
    (perform : SystemState → SystemState) (refusal : SystemState → KernelError)
    (K : Kernel Unit) (st : SystemState)
    (h : admitted = true → K st = .ok ((), perform st))
    (hR : admitted = false → K st = .error (refusal st)) :
    RefusalCarrying.ofCheckedExact admitted perform refusal st =
      RefusalCarrying.ofKernel K st := by
  unfold RefusalCarrying.ofCheckedExact RefusalCarrying.ofKernel
  cases admitted with
  | true => simp only [↓reduceIte, h rfl]
  | false => simp only [Bool.false_eq_true, ↓reduceIte, hR rfl]

-- ============================================================================
-- S4-A/S4-B: Object capacity bounds
-- ============================================================================

/-- S4-A: the object table's capacity (65536 objects).  WS-SX SX53.1 part 3
    (D87): no global check enforces it; the objects and the free ids of the
    labels' ranges together fit it (`SystemState.idPoolsCounted`), which the
    boot establishes from the placed ranges and every window keeps, since a
    window refuses a range short of free ids and stores an object for each
    id it draws. -/
def maxObjects : Nat := 65536

/-- S4-A: the object count is bounded by `maxObjects`.  It holds for any
    reachable state.  WS-UC UC2: stated over the object table; the ghost index
    has the same length on every reachable state
    (`SystemState.bookkeepingAgreesUnbounded.objectIndex_length`), and the
    invariant bundle bounds that length by the counting argument
    (`SystemState.bookkeepingAgrees.countBounded`), so every live state is
    bounded (`proofLayerInvariantBundle.objectCountBounded`). -/
def objectCountBounded (st : SystemState) : Prop :=
  st.objects.size ≤ maxObjects

/-- S4-B: Invariant alias — the object count does not exceed `maxObjects`.
    This is definitionally equal to `objectCountBounded` but named per the
    workstream plan (U-M12) for traceability. It follows from the id pools'
    count (`SystemState.idPoolsCounted`), not from a check in `storeObject`. -/
abbrev objectCount_le_maxObjects := objectCountBounded

/-- WS-UC UC3: **the object table is at least boot-sized.**  The boot
builds it at `bootTableCapacity` (its empty state, `SystemState.bootEmpty_tablesPresized`), and no write
shrinks a table, so it holds on every reachable state: `bookkeepingAgrees`
carries it (`SystemState.bookkeepingAgreesUnbounded.presized`), so the boot's
`IntermediateState` and the 22nd conjunct of `proofLayerInvariantBundle` do, and
every kernel entry keeps it with the agreement. -/
structure SystemState.tablesPresized (st : SystemState) : Prop where
  objectsBootSized : bootTableCapacity ≤ st.objects.capacity

/-- WS-UC UC3: the boot's empty state is boot-sized. -/
theorem SystemState.bootEmpty_tablesPresized : (SystemState.bootEmpty ()).tablesPresized :=
  ⟨Nat.le_refl _⟩

/-- WS-UC UC3: **an object-table insert on a boot-sized table holding at most
`maxObjects` objects does not resize**: it is the in-place probe and write
`insertNoResize`.  At the carve's boundary — 65535 objects, the most a
store whose objects and free ids fit the table (`SystemState.idPoolsCounted`)
holds when a carve inserts into it — the load check reads
`4 · 65535 < 3 · 131072`. -/
theorem SystemState.objects_insert_eq_insertNoResize {st : SystemState}
    (hP : st.tablesPresized) (hS : st.objects.size ≤ maxObjects) (k : SeLe4n.ObjId)
    (v : KernelObject) : st.objects.insert k v = st.objects.insertNoResize k v :=
  st.objects.insert_eq_insertNoResize_of_load k v (by
    have := hP.objectsBootSized; unfold bootTableCapacity at this; unfold maxObjects at hS; omega)

/-- S4-B: The default (empty) system state satisfies the object capacity bound. -/
theorem default_objectCount_le_maxObjects :
    objectCount_le_maxObjects (default : SystemState) := by
  unfold objectCount_le_maxObjects objectCountBounded maxObjects
  show (RHTable.empty 16 (by omega) : RHTable SeLe4n.ObjId KernelObject).size ≤ 65536
  simp [RHTable.empty]

/-- WS-SX SX53.2 part 8: **the ASID pool object at `oid`**, `none` when `oid`
holds no pool. -/
@[inline] def SystemState.asidPoolAt? (st : SystemState) (oid : SeLe4n.ObjId) : Option AsidPool :=
  match st.objects[oid]? with
  | some (.asidPool p) => some p
  | _ => none

/-- WS-SX SX53.2 part 8: **pool `p'` binds within pool `p`**: it was made for
the same slot, and each entry of `p'` that names a root names it in `p`.  An
entry cleared (seL4's `deleteASID`) keeps a pool within itself. -/
def AsidPool.bindsWithin (p' p : AsidPool) : Prop :=
  p'.slot = p.slot ∧ ∀ (a : SeLe4n.ASID) (r : SeLe4n.ObjId), p'.entries.root? a = some r →
    p.entries.root? a = some r

theorem AsidPool.bindsWithin.refl (p : AsidPool) : p.bindsWithin p := ⟨rfl, fun _ _ h => h⟩

/-- WS-SX SX53.2 part 8: **every pool object after a step binds within the
pool object at its id before it**: no pool is made and no entry bound. -/
def SystemState.poolsBindWithin (st st' : SystemState) : Prop :=
  ∀ (oid : SeLe4n.ObjId) (p' : AsidPool), st'.asidPoolAt? oid = some p' →
    ∃ p, st.asidPoolAt? oid = some p ∧ p'.bindsWithin p

/-- WS-SX SX53.2 part 8: **slot `k`'s pool**, its binding array: the pool
object the table's slot names, when that object is a pool made for slot `k`
(seL4's `armKSASIDTable[k]`, and the pool's `capASIDBase`).  The one reader of
the pool storage: the lookup, the free-slot scan and the projection read it. -/
@[inline] def SystemState.asidPoolView (st : SystemState) (k : Nat) : Option AsidPoolEntries :=
  match st.asidPools.poolAt? k with
  | some oid =>
    match st.asidPoolAt? oid with
    | some p => if p.slot = k then some p.entries else none
    | none => none
  | none => none

/-- WS-SX SX53.2 part 4: **the root ASID `a` is bound to**, read in two levels
(seL4's `findMapForASID`): `a`'s high bits select the table's slot, whose pool
object (part 8) holds the entry `a`'s low bits select.  `ASID.invalid` is bound
to nothing. -/
@[inline] def SystemState.asidLookup (st : SystemState) (a : SeLe4n.ASID) : Option SeLe4n.ObjId :=
  if a = SeLe4n.ASID.invalid then none else
  match st.asidPoolView a.poolSlot with
  | some e => e.root? a
  | none => none

@[simp] theorem SystemState.asidLookup_invalid (st : SystemState) :
    st.asidLookup SeLe4n.ASID.invalid = none := by
  simp [SystemState.asidLookup]

/-- WS-SX SX53.2 part 8: **ASID `a`'s entry word**, read in place: the table's
word, the object it names and the entry, matched where they are read, so a
compiled check builds no `Option` (`asidLookup_eq_entryWord`).  `0` for
`ASID.invalid`, a free slot, an object that is no pool made for the slot, and
an empty entry. -/
@[inline] def SystemState.asidEntryWordAt (st : SystemState) (a : SeLe4n.ASID) : Nat :=
  if a = SeLe4n.ASID.invalid then 0 else
  match st.asidPools.poolAt? a.poolSlot with
  | some oid =>
    match st.asidPoolAt? oid with
    | some p => if p.slot = a.poolSlot then p.entries[a.entryIndex]'a.entryIndex_lt else 0
    | none => 0
  | none => 0

/-- **The lookup is the root its entry's word names.** -/
theorem SystemState.asidLookup_eq_entryWord (st : SystemState) (a : SeLe4n.ASID) :
    st.asidLookup a = asidEntryRoot? (st.asidEntryWordAt a) := by
  unfold SystemState.asidLookup SystemState.asidEntryWordAt SystemState.asidPoolView
    SystemState.asidPoolAt?
  by_cases hI : a = SeLe4n.ASID.invalid
  · simp [hI, asidEntryRoot?]
  rw [if_neg hI, if_neg hI]
  cases st.asidPools.poolAt? a.poolSlot with
  | none => rfl
  | some oid =>
    dsimp only
    cases st.objects[oid]? with
    | none => rfl
    | some o =>
      cases o <;> try rfl
      rename_i p
      by_cases hS : p.slot = a.poolSlot <;> simp [hS, AsidPoolEntries.root?, asidEntryRoot?]

/-- **The compiled lookup**: the entry's word, read in place and inlined into
the reader, so a reader that matches on the lookup branches on the word, builds
no `Option` and passes no state to a call (`asidLookup_eq_impl`). -/
@[inline] def SystemState.asidLookupImpl (st : SystemState) (a : SeLe4n.ASID) :
    Option SeLe4n.ObjId :=
  asidEntryRoot? (st.asidEntryWordAt a)

@[csimp] theorem SystemState.asidLookup_eq_impl :
    @SystemState.asidLookup = @SystemState.asidLookupImpl := by
  funext st a; exact SystemState.asidLookup_eq_entryWord st a

/-- WS-SX SX53.2 part 4: **ASID `a` is bound to the root at `oid`**, as a
check a compiled path reads: the entry's word compared with `oid`'s, so the
check builds no `Option` (`asidLookup_of_asidHolds`). -/
@[inline] def SystemState.asidHolds (st : SystemState) (a : SeLe4n.ASID) (oid : SeLe4n.ObjId) :
    Bool :=
  st.asidEntryWordAt a == asidEntryWord oid

theorem SystemState.asidLookup_of_asidHolds {st : SystemState} {a : SeLe4n.ASID}
    {oid : SeLe4n.ObjId} (h : st.asidHolds a oid = true) : st.asidLookup a = some oid := by
  unfold SystemState.asidHolds at h
  rw [SystemState.asidLookup_eq_entryWord, eq_of_beq h, asidEntryRoot?_word]

/-- **A bound ASID holds its root**: the lookup's answer read back as the
entry's word. -/
theorem SystemState.asidHolds_of_asidLookup {st : SystemState} {a : SeLe4n.ASID} {oid : SeLe4n.ObjId}
    (h : st.asidLookup a = some oid) : st.asidHolds a oid = true := by
  unfold SystemState.asidHolds
  rw [SystemState.asidLookup_eq_entryWord] at h
  unfold asidEntryRoot? at h
  split at h
  · cases h
  · next hW =>
    cases h
    unfold asidEntryWord
    simp only [SeLe4n.ObjId.toNat_ofNat, beq_iff_eq]
    omega

/-- **Two states with one pool view bind alike.** -/
theorem SystemState.asidLookup_congr {st st' : SystemState}
    (h : st'.asidPoolView = st.asidPoolView) : st'.asidLookup = st.asidLookup := by
  funext a; unfold SystemState.asidLookup; rw [h]

/-- WS-SX SX53.2 part 8: **two states with one table and the same pool objects
have one pool view.** -/
theorem SystemState.asidPoolView_congr {st st' : SystemState}
    (hT : st'.asidPools = st.asidPools) (hP : ∀ oid, st'.asidPoolAt? oid = st.asidPoolAt? oid) :
    st'.asidPoolView = st.asidPoolView := by
  funext k; unfold SystemState.asidPoolView; rw [hT]
  cases st.asidPools.poolAt? k with
  | none => rfl
  | some oid => dsimp only; rw [hP oid]

/-- Two states with one object table hold the same pool objects. -/
theorem SystemState.asidPoolAt?_of_objects_eq {st st' : SystemState}
    (hO : st'.objects = st.objects) (oid : SeLe4n.ObjId) :
    st'.asidPoolAt? oid = st.asidPoolAt? oid := by
  unfold SystemState.asidPoolAt?; rw [hO]

/-- **Two states with one table and one object table have one pool view.** -/
theorem SystemState.asidPoolView_of_objects_eq {st st' : SystemState}
    (hT : st'.asidPools = st.asidPools) (hO : st'.objects = st.objects) :
    st'.asidPoolView = st.asidPoolView :=
  SystemState.asidPoolView_congr hT (SystemState.asidPoolAt?_of_objects_eq hO)

/-- **Two states with one table and one object table bind alike.** -/
theorem SystemState.asidLookup_of_objects_eq {st st' : SystemState}
    (hT : st'.asidPools = st.asidPools) (hO : st'.objects = st.objects) :
    st'.asidLookup = st.asidLookup :=
  SystemState.asidLookup_congr (SystemState.asidPoolView_of_objects_eq hT hO)

/-- WS-SX SX53.2 part 8: **naming a fresh pool in a free slot binds nothing**:
slot `k` named no pool, so bound no ASID, and the pool object it now names, made
for it with every entry empty, binds none either (seL4's MakePool: a new pool
binds no ASID until an assign). -/
theorem SystemState.asidLookup_of_freshPoolMade {st st' : SystemState} {k : Nat}
    {oid : SeLe4n.ObjId} (hFree : st.asidPools.poolAt? k = none)
    (hT : st'.asidPools = st.asidPools.makePool k oid) (hO : st'.objects = st.objects)
    (hMade : st.asidPoolAt? oid =
      some { slot := k, entries := AsidPoolTable.freshPool asidPoolSize }) :
    st'.asidLookup = st.asidLookup := by
  funext a
  unfold SystemState.asidLookup
  split
  · rfl
  have hP : st'.asidPoolAt? oid = st.asidPoolAt? oid := SystemState.asidPoolAt?_of_objects_eq hO oid
  unfold SystemState.asidPoolView
  rw [hT, AsidPoolTable.poolAt?_makePool]
  by_cases hk : k = a.poolSlot ∧ a.poolSlot < asidPoolCount
  · rw [if_pos hk, ← hk.1, hFree]
    dsimp only
    rw [hP, hMade]
    dsimp only
    rw [if_pos rfl]
    exact AsidPoolEntries.root?_fresh a
  · rw [if_neg hk]
    cases st.asidPools.poolAt? a.poolSlot with
    | none => rfl
    | some o => dsimp only; rw [SystemState.asidPoolAt?_of_objects_eq hO o]

/-- WS-SX SX53.2 part 8: **a step that keeps the table and binds within each
pool binds no ASID it did not bind.** -/
theorem SystemState.asidLookup_of_poolsBindWithin {st st' : SystemState}
    (hT : st'.asidPools = st.asidPools) (hP : SystemState.poolsBindWithin st st')
    {a : SeLe4n.ASID} {r : SeLe4n.ObjId} (h : st'.asidLookup a = some r) :
    st.asidLookup a = some r := by
  unfold SystemState.asidLookup SystemState.asidPoolView at h ⊢
  split at h
  · cases h
  rename_i hV
  rw [if_neg hV]
  rw [hT] at h
  cases hK : st.asidPools.poolAt? a.poolSlot with
  | none => rw [hK] at h; cases h
  | some oid =>
    rw [hK] at h
    dsimp only at h ⊢
    cases hO : st'.asidPoolAt? oid with
    | none => rw [hO] at h; cases h
    | some p' =>
      rw [hO] at h
      dsimp only at h
      obtain ⟨p, hp, hS, hE⟩ := hP oid p' hO
      rw [hp]
      dsimp only
      by_cases hs : p'.slot = a.poolSlot
      · rw [if_pos hs] at h
        rw [if_pos (hS ▸ hs)]
        exact hE a r h
      · rw [if_neg hs] at h; cases h

/-- **A bound ASID's slot holds a pool, and it is not `ASID.invalid`.** -/
theorem SystemState.asidPoolView_of_lookup {st : SystemState} {a : SeLe4n.ASID}
    {oid : SeLe4n.ObjId} (h : st.asidLookup a = some oid) :
    (st.asidPoolView a.poolSlot).isSome = true ∧ a ≠ SeLe4n.ASID.invalid := by
  unfold SystemState.asidLookup at h
  split at h
  · cases h
  next hV =>
  refine ⟨?_, hV⟩
  split at h
  · next e he => rw [he]; rfl
  · cases h

/-- WS-UC UC2: **the store keeps the kind at `id`**: the object table already
holds an object of type `ty` there.  It reads the object table alone, so the
ghost bookkeeping a store maintains (`storeObject`) is decided by the table the
kernel holds: a store over an object of the same kind leaves the type ghost as
it is, and a store at a stored ID leaves the index ghosts as they are. -/
@[inline] def storeKeepsKind (st : SystemState) (id : SeLe4n.ObjId) (ty : KernelObjectType) : Bool :=
  match st.objects[id]? with
  | some o => o.objectType == ty
  | none => false

/-- Replace the object stored at `id` with `obj`.

WS-G2/F-P01: Uses `HashMap.insert` instead of closure wrapping, eliminating
the O(k) closure-chain accumulation on every lookup.
WS-UC UC2: the object index, the index set and the type table are ghosts,
erased from the compiled kernel; the store keeps them in agreement with the
object table (`SystemState.bookkeepingAgrees`), deciding each write by the
object table alone, so a store at a stored ID leaves the index ghosts and a
store over an object of the same kind leaves the type ghost (`storeKeepsKind`).
WS-SX SX53.2 part 4: the store binds no ASID.  As in seL4, an address space's
ASID entry is written by its own operations — the pool's assign and the root's
delete (`AsidPoolTable.bind`, `AsidPoolTable.unbind`) — never by the store of
the root object, so a store leaves the pool table as it is
(`storeObject_asidPools`).

`v0.35.78`: the store maintains **one** lifecycle table, `objectTypes`.  Up to
`v0.35.77` it also maintained the capability-reference table — a whole-table
filter on every store until D2, then an erase over the displaced CNode's slots
plus an insert over the stored CNode's — and that table is retired (see
`LifecycleMetadata`): a CNode store is `O(1)` in the CNode's slot count now,
which is what a capability insert, delete, mutate, or revoke should cost.

S4-B/U2-L: no capacity check is made here.  The
`objectCount_le_maxObjects` invariant (alias for `objectCountBounded`,
defined above) follows from the id pools' count
(`SystemState.idPoolsCounted`, WS-SX SX53.1 part 3): an object is added only
at an id a retype window draws from its label's range, and `storeObject`
remains infallible for internal use by IPC, scheduler, and capability
operations.

V5-K (L-FND-1): **Design rationale for infallibility.** `storeObject` always
returns `.ok` — it never fails. This is intentional: the object store is an
in-memory map (`RHTable`) with unbounded capacity at the model level. New
objects take ids a retype window draws from its label's range, which it
refuses when the range is short of free ids. Internal mutations (IPC,
scheduler, capability operations) overwrite existing keys and do not grow the
index. This split keeps the common-path kernel operations (`endpointSend`,
`schedule`, etc.) free of error-handling overhead while concentrating capacity
policy at the allocation boundary.

**U2-L callsite audit** (v0.21.1):
- **Allocation-guarded** (ids drawn from the label's range):
  `untypedRetypeWindow` — the window checks retype authority, the untyped's
  region and the range's free ids before any carve reaches `storeObject`.
- **In-place mutation** (no new ObjId, just updating an existing object):
  `vspaceMapPage`/`vspaceUnmapPage` (VSpaceRoot update), `cspaceInsertSlot`/
  `cspaceDeleteSlot`/`cspaceRevokeSlot` (CNode update), `endpointSend`/
  `endpointReceive`/`notificationSignal`/`notificationWait` (Endpoint/Notification
  update), `schedulerSetPriority`/`schedulerSetDomain` (TCB update).
  These all overwrite an existing ObjId — `objectIndex` growth is zero.
- **Builder/boot** (`IntermediateState.addThread`, `IntermediateState.addObject`):
  Boot-time population — capacity bounded by `maxObjects` in `PlatformConfig`. -/
noncomputable def storeObject (id : SeLe4n.ObjId) (obj : KernelObject) : Kernel Unit :=
  fun st =>
    .ok ((), {
      st with
        objects := st.objects.insert id obj
        objectIndexGhost :=
          if (st.objects[id]?).isSome then st.objectIndexGhost
          else SeLe4n.Erased.mk (id :: st.objectIndex)
        objectIndexSetGhost :=
          if (st.objects[id]?).isSome then st.objectIndexSetGhost
          else SeLe4n.Erased.mk (st.objectIndexSet.insert id)
        lifecycle :=
          if storeKeepsKind st id obj.objectType then st.lifecycle
          else { objectTypesGhost :=
            SeLe4n.Erased.mk (st.lifecycle.objectTypes.insert id obj.objectType) }
    })

/-- WS-UC UC3: **a store does not shrink the object table**: it is written by
an insert. -/
theorem storeObject_capacity_le {st st' : SystemState} {id : SeLe4n.ObjId} {obj : KernelObject}
    (h : storeObject id obj st = .ok ((), st')) :
    st.objects.capacity ≤ st'.objects.capacity := by
  unfold storeObject at h; cases h
  simp

/-- WS-ZA ZA1.4: **the store changes only `objects`.**  The key already holds an
object of the new object's type, and neither the old nor the new object is a
VSpace root — the case of every store to an existing object of the same kind,
which is every store a syscall makes to an object it did not create.  It reads
the new object's type only, so a caller asks it before building the object.
WS-UC UC2: it reads the object table alone (`storeKeepsKind`); the index and
type ghosts the store maintains are left as they are in this case by the
store's own definition. -/
@[inline] def storeLeavesIndexAndTypes (st : SystemState) (id : SeLe4n.ObjId)
    (ty : KernelObjectType) : Bool :=
  ty != .vspaceRoot && storeKeepsKind st id ty

/-- WS-UC UC2: a store check that passes names the kind already stored. -/
theorem storeLeavesIndexAndTypes_kind {st : SystemState} {id : SeLe4n.ObjId}
    {ty : KernelObjectType} {o : KernelObject} (h : storeLeavesIndexAndTypes st id ty = true)
    (ho : st.objects[id]? = some o) : o.objectType = ty := by
  unfold storeLeavesIndexAndTypes storeKeepsKind at h
  rw [ho] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- WS-ZA ZA5.4: **the store names a new object**: `id` is not in the object
table — the store a retype makes for the object it carves.  WS-UC UC2: it reads
the object table alone. -/
@[inline] def storeIsFresh (st : SystemState) (id : SeLe4n.ObjId) : Bool :=
  (st.objects[id]?).isNone

/-- WS-ZA ZA5.4: the object table with `obj` at `id`, out of line, so the state
is handed over and its table written in place. -/
@[noinline] def withObjectInserted (st : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject) :
    SystemState :=
  { st with objects := st.objects.insert id obj }

/-- WS-UC UC2: **the ghost bookkeeping of a new object's store** — its ID consed
onto the index, added to the index set, and its type recorded.  Every field it
writes is erased, so it computes nothing. -/
@[inline] def withFreshBookkeeping (st : SystemState) (id : SeLe4n.ObjId) (ty : KernelObjectType) :
    SystemState :=
  { st with
      objectIndexGhost := SeLe4n.Erased.mk (id :: st.objectIndex)
      objectIndexSetGhost := SeLe4n.Erased.mk (st.objectIndexSet.insert id)
      lifecycle := { objectTypesGhost := SeLe4n.Erased.mk (st.lifecycle.objectTypes.insert id ty) } }

/-- WS-ZA ZA5.4: **the store of a new object** (`storeIsFresh`) as one write per
table, each out of line over the state it is handed, so every table is written in
place and the state record is reused (`storeObject_eq_impl`).  WS-UC UC2: it
writes the object table; the index, index set and type table are ghosts
(`withFreshBookkeeping`), so a carve builds no cell for them. -/
@[inline] def storeFresh (st : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject) :
    SystemState :=
  withFreshBookkeeping (withObjectInserted st id obj) id obj.objectType

/-- WS-ZA ZA1.4: the compiled `storeObject`.  When the store changes only
`objects` (`storeLeavesIndexAndTypes`), only `objects` is written: one record
update over an exclusively owned state, so the object table is written in place.
A store of a new object
writes one table at a time (`storeFresh`).  Otherwise it runs the
specification's body, spelled out because this definition replaces
`storeObject` in compiled code. -/
def storeObjectImpl (id : SeLe4n.ObjId) (obj : KernelObject) : Kernel Unit :=
  fun st =>
    if storeLeavesIndexAndTypes st id obj.objectType then
      .ok ((), { st with objects := st.objects.insert id obj })
    else if storeIsFresh st id then .ok ((), storeFresh st id obj)
    else
    .ok ((), {
      st with
        objects := st.objects.insert id obj
        objectIndexGhost :=
          if (st.objects[id]?).isSome then st.objectIndexGhost
          else SeLe4n.Erased.mk (id :: st.objectIndex)
        objectIndexSetGhost :=
          if (st.objects[id]?).isSome then st.objectIndexSetGhost
          else SeLe4n.Erased.mk (st.objectIndexSet.insert id)
        lifecycle :=
          if storeKeepsKind st id obj.objectType then st.lifecycle
          else { objectTypesGhost :=
            SeLe4n.Erased.mk (st.lifecycle.objectTypes.insert id obj.objectType) }
    })

@[csimp] theorem storeObject_eq_impl : @storeObject = @storeObjectImpl := by
  funext id obj st
  unfold storeObject storeObjectImpl
  by_cases h : storeLeavesIndexAndTypes st id obj.objectType = true
  · rw [if_pos h]
    simp only [storeLeavesIndexAndTypes, Bool.and_eq_true] at h
    obtain ⟨hNew, hKind⟩ := h
    have hKind' := hKind
    unfold storeKeepsKind at hKind'
    cases hO : st.objects[id]? with
    | none => rw [hO] at hKind'; cases hKind'
    | some old =>
      rw [hO] at hKind'
      simp only [hKind, Option.isSome_some, ↓reduceIte]
  · rw [if_neg h]
    by_cases hF : storeIsFresh st id = true
    · rw [if_pos hF]
      simp only [storeIsFresh, Option.isNone_iff_eq_none] at hF
      have hKK : storeKeepsKind st id obj.objectType = false := by
        unfold storeKeepsKind; rw [hF]
      simp only [hF, hKK, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rfl
    · rw [if_neg hF]

/-- WS-ZA ZA1.4: a store that changes only `objects` is that one write. -/
theorem storeObject_eq_of_leaves {st : SystemState} {id : SeLe4n.ObjId} {obj : KernelObject}
    (h : storeLeavesIndexAndTypes st id obj.objectType = true) :
    storeObject id obj st = .ok ((), { st with objects := st.objects.insert id obj }) := by
  rw [storeObject_eq_impl]; unfold storeObjectImpl; rw [if_pos h]

/-- Lookup at the just-inserted ObjId returns the inserted object.  Mirrors
`storeObject_objects_eq` but is phrased in terms of `result.objects.get?` so
the IPC structural invariants can chain through `Except.ok`-destructuring. -/
theorem storeObject_inserted_object_lookup (st : SystemState)
    (id : SeLe4n.ObjId) (obj : KernelObject)
    (hObjInv : st.objects.invExt) :
    ∀ result, storeObject id obj st = .ok ((), result) →
      result.objects.get? id = some obj := by
  intro result hRun
  unfold storeObject at hRun
  cases hRun
  exact SeLe4n.Kernel.RobinHood.RHTable.get_after_insert_eq st.objects id obj
    hObjInv

/-- WS-SX SX53.1 (D87): **a store leaves the id pools as they were.** -/
theorem storeObject_idPools {st st' : SystemState} {id : SeLe4n.ObjId} {obj : KernelObject}
    (hStore : storeObject id obj st = .ok ((), st')) : st'.idPools = st.idPools := by
  unfold storeObject at hStore; cases hStore; rfl

/-- WS-SX SX53.2 part 2: **a store keeps the ASID pool table** — it writes only
the object store and its index. -/
theorem storeObject_asidPools {st st' : SystemState} {id : SeLe4n.ObjId} {obj : KernelObject}
    (hStore : storeObject id obj st = .ok ((), st')) : st'.asidPools = st.asidPools := by
  unfold storeObject at hStore; cases hStore; rfl

/-- **A step's ASID pool table is its pre-state's**: definitionally, by a
hypothesis, by a simp lemma, or through a step's own frame lemma, registered where
the lemma lands (as for `free_ids_pools`).  No step writes the table until the make-pool lands. -/
syntax "asid_pools_kept" : tactic
macro_rules | `(tactic| asid_pools_kept) => `(tactic| (simp; done))
macro_rules | `(tactic| asid_pools_kept) => `(tactic| exact SeLe4n.Model.storeObject_asidPools (by assumption))
macro_rules | `(tactic| asid_pools_kept) => `(tactic| assumption)
macro_rules | `(tactic| asid_pools_kept) => `(tactic| rfl)

/-- WS-SX SX53.2 part 8: **a step's ASID pool view is its pre-state's**:
definitionally, by a hypothesis, from a kept table over a kept object table,
or through a step's own frame lemma, registered where the lemma lands. -/
syntax "asid_view_kept" : tactic
macro_rules
  | `(tactic| asid_view_kept) =>
    `(tactic| exact SeLe4n.Model.SystemState.asidPoolView_of_objects_eq (by asid_pools_kept)
      (by first | rfl | assumption | (simp; done)))
macro_rules | `(tactic| asid_view_kept) => `(tactic| assumption)
macro_rules | `(tactic| asid_view_kept) => `(tactic| rfl)

/-- WS-UC UC2: **the index ghost after a store**: a stored ID leaves it, a new ID
is consed onto it. -/
theorem storeObject_objectIndex {st st' : SystemState} {id : SeLe4n.ObjId} {obj : KernelObject}
    (hStore : storeObject id obj st = .ok ((), st')) :
    st'.objectIndex = if (st.objects[id]?).isSome then st.objectIndex else id :: st.objectIndex := by
  unfold storeObject at hStore; cases hStore
  cases (st.objects[id]?).isSome <;> simp

/-- A store over a stored key does not grow the object table. -/
theorem storeObject_size_le_of_some {st st' : SystemState} {id : SeLe4n.ObjId}
    {obj old : KernelObject} (hStore : storeObject id obj st = .ok ((), st'))
    (hInv : st.objects.invExt) (hOld : st.objects[id]? = some old) :
    st'.objects.size ≤ st.objects.size := by
  unfold storeObject at hStore; cases hStore
  show (st.objects.insert id obj).size ≤ _
  exact RHTable.size_insert_le_of_get? st.objects id obj old hInv
    (by rw [← RHTable_getElem?_eq_get?]; exact hOld)

/-- WS-UC UC2: **the index-set ghost after a store**: a stored ID leaves it, a
new ID is inserted. -/
theorem storeObject_objectIndexSet {st st' : SystemState} {id : SeLe4n.ObjId} {obj : KernelObject}
    (hStore : storeObject id obj st = .ok ((), st')) :
    st'.objectIndexSet =
      if (st.objects[id]?).isSome then st.objectIndexSet else st.objectIndexSet.insert id := by
  unfold storeObject at hStore; cases hStore
  cases (st.objects[id]?).isSome <;> simp

/-- WS-UC UC2: **the type ghost after a store**: a store over an object of the
same kind leaves it, any other store records the new type. -/
theorem storeObject_objectTypes {st st' : SystemState} {id : SeLe4n.ObjId} {obj : KernelObject}
    (hStore : storeObject id obj st = .ok ((), st')) :
    st'.lifecycle.objectTypes =
      if storeKeepsKind st id obj.objectType then st.lifecycle.objectTypes
      else st.lifecycle.objectTypes.insert id obj.objectType := by
  unfold storeObject at hStore; cases hStore
  cases storeKeepsKind st id obj.objectType <;> simp

/-- The store adds at most one index entry: a key already stored leaves the
    index alone, a new key is consed onto it.  Hypothesis-free — the bound is a
    fact about the write, not about the pre-state's capacity — so a pure
    transition built on `withObjectStored` (the boot's idle store, through
    `withObjectStored_objectIndex_length_le`) can read it without carrying
    `objectCountBounded`, which it neither has nor needs. -/
theorem storeObject_objectIndex_length_le
    (st st' : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hStore : storeObject id obj st = .ok ((), st')) :
    st'.objectIndex.length ≤ st.objectIndex.length + 1 := by
  rw [storeObject_objectIndex hStore]
  split <;> simp

/-- S4-B / WS-UC UC2: the store adds at most one object-table entry, the count
    `objectCountBounded` bounds and the capacity check reads. -/
theorem storeObject_objects_size_le
    (st st' : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok ((), st')) :
    st'.objects.size ≤ st.objects.size + 1 := by
  unfold storeObject at hStore; cases hStore
  exact RHTable.size_insert_le _ _ _ hObjInv.1

-- ============================================================================
-- WS-AL AL6 (cascades AK7-F): storeObject kind-guard wrapper.
--
-- A bare `storeObject` does not prevent a caller from overwriting a TCB
-- stored at ObjId X with a SchedContext (or any other variant). AL6 adds
-- a `storeObjectKindChecked` wrapper that rejects any write
-- whose `KernelObject` variant disagrees with the variant already
-- stored at the target id. Fresh allocations (`objects[id]? = none`)
-- are accepted — the caller is assumed to hold a freshly-allocated
-- ObjId, as enforced by `untypedStage_childId_fresh`.
--
-- Security impact: closes the silent cross-variant overwrite hole
-- where `storeObject tid (.tcb t)` followed by
-- `storeObject tid (.schedContext sc)` would change the stored kind
-- without any invariant registering the change.
-- ============================================================================

/-- WS-AL AL6-A (cascades AK7-F): kind-checked variant of `storeObject`.
Succeeds on a fresh id (pre-state has no object) OR when the pre-state
object has the same `objectType` as the incoming one. Otherwise returns
`.error .invalidObjectType`. Used by consumers that update an existing
object in place and must not accidentally change its variant. Fresh
allocations (boot, retype) continue to use `storeObject` directly.

**AN6-F (CX-M02) cross-reference**: The proof-layer semantic witness
for the property this wrapper enforces is `lifecycleObjectTypeLockstep`
in `SeLe4n/Kernel/CrossSubsystem.lean` (the 11th conjunct of
`crossSubsystemInvariant`). Together the two form a defense-in-depth
pair:

- This wrapper (`storeObjectKindChecked`) is a *dynamic* guard at the
  write boundary: if a caller attempts a cross-variant overwrite, the
  Kernel computation returns `.error .invalidObjectType` and the
  pre-state is preserved.
- `lifecycleObjectTypeLockstep` is a *static* invariant on reachable
  states: every populated `ObjId` has a matching `lifecycle.objectTypes`
  entry. `storeObject` (the underlying primitive this wrapper delegates
  to on the happy path) updates BOTH fields in lockstep, so reachable
  states always satisfy the invariant.

A reader entering from either side discovers the pair. Tamper-detection
is structural: if a bug or malicious write bypasses the wrapper and
performs a cross-variant overwrite, the next proof obligation that
unfolds through `lifecycleObjectTypeLockstep` fails to close, rather
than the cross-variant write silently escaping detection. -/
def storeObjectKindChecked (id : SeLe4n.ObjId) (obj : KernelObject) : Kernel Unit :=
  fun st =>
    match st.objects[id]? with
    | none => storeObject id obj st
    | some existing =>
        if existing.objectType = obj.objectType then
          storeObject id obj st
        else
          .error .invalidObjectType

/-- AL6-A: On a fresh id (no pre-state object), `storeObjectKindChecked`
reduces to `storeObject`. -/
theorem storeObjectKindChecked_fresh_eq_storeObject
    (id : SeLe4n.ObjId) (obj : KernelObject) (st : SystemState)
    (h : st.objects[id]? = none) :
    storeObjectKindChecked id obj st = storeObject id obj st := by
  unfold storeObjectKindChecked
  simp [h]

/-- AL6-A: When the pre-state object has the same `objectType` as the
incoming one, `storeObjectKindChecked` reduces to `storeObject`. -/
theorem storeObjectKindChecked_sameKind_eq_storeObject
    (id : SeLe4n.ObjId) (obj existing : KernelObject) (st : SystemState)
    (hExists : st.objects[id]? = some existing)
    (hKind : existing.objectType = obj.objectType) :
    storeObjectKindChecked id obj st = storeObject id obj st := by
  unfold storeObjectKindChecked
  rw [hExists]; simp [hKind]

/-- AL6-A: Cross-variant writes are rejected. If the store already
holds an object of a different variant, `storeObjectKindChecked`
returns `.error .invalidObjectType` without mutating state. -/
theorem storeObjectKindChecked_crossKind_rejected
    (id : SeLe4n.ObjId) (obj existing : KernelObject) (st : SystemState)
    (hExists : st.objects[id]? = some existing)
    (hKindNe : existing.objectType ≠ obj.objectType) :
    storeObjectKindChecked id obj st = .error .invalidObjectType := by
  unfold storeObjectKindChecked
  rw [hExists]; simp [hKindNe]

-- ============================================================================
-- AF2-A: Machine-checked storeObject capacity safety (AF-03)
-- ============================================================================

/-- AF2-A1: `storeObject` on an existing ObjId preserves `objectIndex.length`
    exactly: the key is already stored, so the index ghost is left as it is.
    This single lemma covers all 25+ in-place mutation callsites generically
    (IPC, scheduler, capability, VSpace ops). -/
theorem storeObject_existing_preserves_objectIndex_length
    (st st' : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hExists : (st.objects[id]?).isSome = true)
    (hStore : storeObject id obj st = .ok ((), st')) :
    st'.objectIndex.length = st.objectIndex.length := by
  rw [storeObject_objectIndex hStore, if_pos hExists]

/-- AF2-A3: Capacity safety for in-place mutations. Every `storeObject` call
    on an existing ObjId preserves `objectCountBounded`. This covers all 25+
    in-place mutation callsites (IPC, scheduler, capability, VSpace ops).

    An object is added only by a retype window, at an id it draws from its
    label's range (WS-SX SX53.1 part 3): the objects and the free ids together
    fit the table (`SystemState.idPoolsCounted`), so the count stays bounded
    (`SystemState.bookkeepingAgrees.countBounded`) with no global check. -/
theorem storeObject_capacity_safe_of_existing
    (st st' : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject) (w : KernelObject)
    (hObjInv : st.objects.invExt)
    (hBound : objectCountBounded st)
    (hExists : st.objects[id]? = some w)
    (hStore : storeObject id obj st = .ok ((), st')) :
    objectCountBounded st' := by
  unfold objectCountBounded at hBound ⊢
  unfold storeObject at hStore; cases hStore
  exact Nat.le_trans (RHTable.size_insert_le_of_get? st.objects id obj w hObjInv
    (by rw [← RHTable_getElem?_eq_get?]; exact hExists)) hBound

def setCurrentThread (tid : Option SeLe4n.ThreadId) : Kernel Unit :=
  fun st =>
    let sched := st.scheduler.setCurrentOnCore bootCoreId tid
    .ok ((), { st with scheduler := sched })

theorem storeObject_objects_eq'
    (st : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (pair : Unit × SystemState)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok pair) :
    pair.2.objects[id]? = some obj := by
  unfold storeObject at hStore; cases hStore
  exact RHTable.get_after_insert_eq _ _ _ hObjInv

/-- WS-SM SM7.B: `storeObject` only touches the object store and lifecycle
metadata — the TLB-shootdown state is framed.  Leaf lemma of the
`pendingBounded` bundle-carriage chain: every object-mutating kernel
transition that bottoms out in `storeObject` transports the shootdown
capacity invariant through this equation. -/
theorem storeObject_tlbShootdown_eq
    (st : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (pair : Unit × SystemState)
    (hStore : storeObject id obj st = .ok pair) :
    pair.2.tlbShootdown = st.tlbShootdown := by
  unfold storeObject at hStore; cases hStore; rfl

/-- WS-SM SM7.F: `storeObject` only touches the object store and lifecycle
metadata — the per-core TLB views are framed.  Leaf lemma of the
`vspaceUnmapPageWithShootdownPerCore` initiator-atomic preservation chain:
an object-mutating page-table transition never touches `perCoreTlb`, so the
only per-core view change in a shootdown-aware operation is the explicit
initiator invalidation the wrapper applies. -/
theorem storeObject_perCoreTlb_eq
    (st : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (pair : Unit × SystemState)
    (hStore : storeObject id obj st = .ok pair) :
    pair.2.perCoreTlb = st.perCoreTlb := by
  unfold storeObject at hStore; cases hStore; rfl

/-- WS-SM SM7.D.1: `storeObject` frames the per-core instruction caches — the
instruction-side twin of `storeObject_perCoreTlb_eq`.  An object-mutating
page-table transition changes what a cached line's *witness* resolves to, but
never the cache contents themselves; the SM7.D live wrappers add the explicit
`IC` broadcast on top.  Leaf lemma of the SM7.D.4 preservation chain. -/
theorem storeObject_perCoreICache_eq
    (st : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (pair : Unit × SystemState)
    (hStore : storeObject id obj st = .ok pair) :
    pair.2.perCoreICache = st.perCoreICache := by
  unfold storeObject at hStore; cases hStore; rfl

/-- WS-SM SM7.D.1: `storeObject` frames the instruction-cache emission ledger —
only `Architecture.withIcacheBroadcast` writes it, so a page-table or object
store never silently owes (or silently discharges) maintenance. -/
theorem storeObject_pendingIcacheMaintenance_eq
    (st : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (pair : Unit × SystemState)
    (hStore : storeObject id obj st = .ok pair) :
    pair.2.pendingIcacheMaintenance = st.pendingIcacheMaintenance := by
  unfold storeObject at hStore; cases hStore; rfl

/-- WS-BP BP7.2: `storeObject` frames the physical-write ledger — only
`Architecture.recordPhysicalWrites` writes it. -/
theorem storeObject_pendingPhysicalWrites_eq
    (st : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (pair : Unit × SystemState)
    (hStore : storeObject id obj st = .ok pair) :
    pair.2.pendingPhysicalWrites = st.pendingPhysicalWrites := by
  unfold storeObject at hStore; cases hStore; rfl

/-- The reschedule-SGI accumulator (KSC-1): `storeObject` frames every core's
flag — only the scheduler writers set it and only a scheduling point clears
it, so an object store never silently owes (or silently discharges) one. -/
theorem storeObject_reschedulePendingOnCore_eq
    (st : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (pair : Unit × SystemState)
    (hStore : storeObject id obj st = .ok pair) (c : CoreId) :
    pair.2.scheduler.reschedulePendingOnCore c = st.scheduler.reschedulePendingOnCore c := by
  unfold storeObject at hStore; cases hStore; rfl

/-- WS-SM SM8.C.8: `storeObject` frames the declassification audit trail.

Load-bearing rather than routine: `declassifyStore` *is* a `storeObject` under
two authorization checks, so without this frame the audited form could not
establish that the trail it appends to is the one the pre-state carried — the
store would be free to have rewritten it.  The gate and the record are then
composed by `declassifyStoreOnCore`, never by the store itself. -/
theorem storeObject_declassificationAuditLog_eq
    (st : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (pair : Unit × SystemState)
    (hStore : storeObject id obj st = .ok pair) :
    pair.2.declassificationAuditLog = st.declassificationAuditLog := by
  unfold storeObject at hStore; cases hStore; rfl

/-- WS-SM SM9.A.1a: `storeObject` frames the declassification audit epoch.

The trail's frame above says a store cannot rewrite *which* events are
recorded; this one says it cannot rewrite their *identities* either.  Both are
needed by the audited declassification, whose event carries `epoch + length`
as its timestamp: without this frame the store composed into
`declassifyStoreOnCore` would be free to have moved the offset the event was
stamped from. -/
theorem storeObject_declassificationAuditEpoch_eq
    (st : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (pair : Unit × SystemState)
    (hStore : storeObject id obj st = .ok pair) :
    pair.2.declassificationAuditEpoch = st.declassificationAuditEpoch := by
  unfold storeObject at hStore; cases hStore; rfl

/-- WS-SM SM9.B.3: **an object write does not touch the refusal ledger.**

The frame that makes the seam the ledger's only writer a checkable fact rather
than a reading of the call graph: every kernel transition commits through
`storeObject`, and none of them can move a counter, a ring slot or the version
a monitor brackets its reads with. -/
theorem storeObject_declassificationRefusals_eq
    (st : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (pair : Unit × SystemState)
    (hStore : storeObject id obj st = .ok pair) :
    pair.2.declassificationRefusals = st.declassificationRefusals := by
  unfold storeObject at hStore; cases hStore; rfl

theorem storeObject_objects_eq
    (st st' : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok ((), st')) :
    st'.objects[id]? = some obj :=
  storeObject_objects_eq' st id obj ((), st') hObjInv hStore

theorem storeObject_objects_ne'
    (st : SystemState)
    (id oid : SeLe4n.ObjId)
    (obj : KernelObject)
    (pair : Unit × SystemState)
    (hNe : oid ≠ id)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok pair) :
    pair.2.objects[oid]? = st.objects[oid]? := by
  unfold storeObject at hStore; cases hStore
  have hNeBeq : ¬((id == oid) = true) := by intro heq; exact hNe (eq_of_beq heq).symm
  exact RHTable.get_after_insert_ne _ _ _ _ hNeBeq hObjInv

theorem storeObject_objects_ne
    (st st' : SystemState)
    (id oid : SeLe4n.ObjId)
    (obj : KernelObject)
    (hNe : oid ≠ id)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok ((), st')) :
    st'.objects[oid]? = st.objects[oid]? :=
  storeObject_objects_ne' st id oid obj ((), st') hNe hObjInv hStore

/-- WS-SX SX53.2 part 8: **a store over no pool, of no pool, keeps every pool
object.** -/
theorem storeObject_asidPoolAt? {st st' : SystemState} {id : SeLe4n.ObjId} {obj : KernelObject}
    (hStore : storeObject id obj st = .ok ((), st')) (hObjInv : st.objects.invExt)
    (hOld : st.asidPoolAt? id = none)
    (hNew : obj.objectType ≠ .asidPool := by simp [KernelObject.objectType]) (oid : SeLe4n.ObjId) :
    st'.asidPoolAt? oid = st.asidPoolAt? oid := by
  by_cases h : oid = id
  · subst h
    unfold SystemState.asidPoolAt? at hOld ⊢
    rw [storeObject_objects_eq st st' oid obj hObjInv hStore]
    rw [hOld]
    cases obj <;> first | rfl | exact absurd rfl hNew
  · unfold SystemState.asidPoolAt?
    rw [storeObject_objects_ne st st' id oid obj h hObjInv hStore]

/-- WS-SX SX53.2 part 4: **a store over no pool, of no pool, binds no ASID**:
it keeps the table (`storeObject_asidPools`) and, part 8, every pool object. -/
theorem storeObject_asidPoolView {st st' : SystemState} {id : SeLe4n.ObjId} {obj : KernelObject}
    (hStore : storeObject id obj st = .ok ((), st')) (hObjInv : st.objects.invExt)
    (hOld : st.asidPoolAt? id = none)
    (hNew : obj.objectType ≠ .asidPool := by simp [KernelObject.objectType]) :
    st'.asidPoolView = st.asidPoolView :=
  SystemState.asidPoolView_congr (storeObject_asidPools hStore)
    (storeObject_asidPoolAt? hStore hObjInv hOld hNew)

theorem storeObject_asidLookup {st st' : SystemState} {id : SeLe4n.ObjId} {obj : KernelObject}
    (hStore : storeObject id obj st = .ok ((), st')) (hObjInv : st.objects.invExt)
    (hOld : st.asidPoolAt? id = none)
    (hNew : obj.objectType ≠ .asidPool := by simp [KernelObject.objectType]) :
    st'.asidLookup = st.asidLookup :=
  SystemState.asidLookup_congr (storeObject_asidPoolView hStore hObjInv hOld hNew)

/-- An object of a kind other than a pool is no pool. -/
theorem SystemState.asidPoolAt?_of_kind {st : SystemState} {id : SeLe4n.ObjId} {o : KernelObject}
    (h : st.objects[id]? = some o)
    (hK : o.objectType ≠ .asidPool := by simp [KernelObject.objectType]) :
    st.asidPoolAt? id = none := by
  unfold SystemState.asidPoolAt?; rw [h]; cases o <;> first | rfl | exact absurd rfl hK

/-- An absent object is no pool. -/
theorem SystemState.asidPoolAt?_of_none {st : SystemState} {id : SeLe4n.ObjId}
    (h : st.objects[id]? = none) : st.asidPoolAt? id = none := by
  unfold SystemState.asidPoolAt?; rw [h]

/-- WS-SX SX53.2 part 8: a store of an object that is no pool, over an object
that is no pool, keeps the pool view. -/
macro_rules
  | `(tactic| asid_view_kept) =>
    `(tactic| exact SeLe4n.Model.storeObject_asidPoolView (by assumption) (by assumption)
      (SeLe4n.Model.SystemState.asidPoolAt?_of_kind (by assumption)))

/-- WS-SX SX53.2 part 8: **a rewrite of one object, over no pool and to no
pool, keeps every pool object** — read pointwise, off the store's invariant. -/
theorem SystemState.asidPoolAt?_of_pointwise {st st' : SystemState} {id : SeLe4n.ObjId}
    {o o' : KernelObject} (hO : st.objects[id]? = some o) (hO' : st'.objects[id]? = some o')
    (hNe : ∀ oid, oid ≠ id → st'.objects[oid]? = st.objects[oid]?)
    (hK : o.objectType ≠ .asidPool := by simp [KernelObject.objectType])
    (hK' : o'.objectType ≠ .asidPool := by simp [KernelObject.objectType]) (oid : SeLe4n.ObjId) :
    st'.asidPoolAt? oid = st.asidPoolAt? oid := by
  by_cases h : oid = id
  · subst h
    rw [SystemState.asidPoolAt?_of_kind hO hK, SystemState.asidPoolAt?_of_kind hO' hK']
  · unfold SystemState.asidPoolAt?; rw [hNe oid h]

theorem storeObject_preserves_objects_invExt'
    (st : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (pair : Unit × SystemState)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok pair) :
    pair.2.objects.invExt := by
  unfold storeObject at hStore; cases hStore
  exact RHTable.insert_preserves_invExt st.objects id obj hObjInv

theorem storeObject_scheduler_eq
    (st st' : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (hStore : storeObject id obj st = .ok ((), st')) :
    st'.scheduler = st.scheduler := by
  unfold storeObject at hStore; cases hStore
  rfl

theorem storeObject_irqSignalLines_eq
    (st st' : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (hStore : storeObject id obj st = .ok ((), st')) :
    st'.irqSignalLines = st.irqSignalLines := by
  unfold storeObject at hStore; cases hStore
  rfl

theorem storeObject_machine_eq
    (st st' : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (hStore : storeObject id obj st = .ok ((), st')) :
    st'.machine = st.machine := by
  unfold storeObject at hStore; cases hStore
  rfl

theorem storeObject_preserves_objects_invExt
    (st st' : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok ((), st')) :
    st'.objects.invExt :=
  storeObject_preserves_objects_invExt' st id obj ((), st') hObjInv hStore

-- WS-E4/C-03: storeObject preserves the CDT (it only touches objects/lifecycle/index)
theorem storeObject_cdt_eq
    (st st' : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (hStore : storeObject id obj st = .ok ((), st')) :
    st'.cdt = st.cdt := by
  unfold storeObject at hStore; cases hStore
  rfl

/-- WS-SX SX53.2 part 8: **a step that keeps every ASID pool object**, read off
the object table's invariant: when the table before is well formed, so is the
table after, and every pool object reads as it did.  Stated under the invariant
because a store into the hashed table keeps its other keys only there; a step
that keeps the table, or writes it in place, keeps both outright. -/
def SystemState.poolsKeptFrom (st' st : SystemState) : Prop :=
  st.objects.invExt → st'.objects.invExt ∧ ∀ oid, st'.asidPoolAt? oid = st.asidPoolAt? oid

theorem SystemState.poolsKeptFrom.refl (st : SystemState) : SystemState.poolsKeptFrom st st :=
  fun h => ⟨h, fun _ => rfl⟩

theorem SystemState.poolsKeptFrom.trans {st st' st'' : SystemState}
    (h2 : SystemState.poolsKeptFrom st'' st') (h1 : SystemState.poolsKeptFrom st' st) :
    SystemState.poolsKeptFrom st'' st := fun hI =>
  let ⟨hI', hP1⟩ := h1 hI
  let ⟨hI'', hP2⟩ := h2 hI'
  ⟨hI'', fun o => (hP2 o).trans (hP1 o)⟩

theorem SystemState.poolsKeptFrom.of_objects_eq {st st' : SystemState}
    (hO : st'.objects = st.objects) : SystemState.poolsKeptFrom st' st := fun h =>
  ⟨hO ▸ h, SystemState.asidPoolAt?_of_objects_eq hO⟩

/-- A store over no pool, of no pool, keeps every pool object. -/
theorem SystemState.poolsKeptFrom.storeObject {st st' : SystemState} {id : SeLe4n.ObjId}
    {obj : KernelObject} (hStore : storeObject id obj st = .ok ((), st'))
    (hOld : st.asidPoolAt? id = none)
    (hNew : obj.objectType ≠ .asidPool := by simp [KernelObject.objectType]) :
    SystemState.poolsKeptFrom st' st := fun h =>
  ⟨storeObject_preserves_objects_invExt st st' id obj h hStore,
    storeObject_asidPoolAt? hStore h hOld hNew⟩

/-- A store over an object of a kind other than a pool, of the same kind, keeps
every pool object. -/
theorem SystemState.poolsKeptFrom.storeObject_of_kind {st st' : SystemState} {id : SeLe4n.ObjId}
    {obj old : KernelObject} (hStore : SeLe4n.Model.storeObject id obj st = .ok ((), st'))
    (hOld : st.objects[id]? = some old) (hK : old.objectType = obj.objectType)
    (hNP : obj.objectType ≠ .asidPool := by simp [KernelObject.objectType]) :
    SystemState.poolsKeptFrom st' st :=
  SystemState.poolsKeptFrom.storeObject hStore (SystemState.asidPoolAt?_of_kind hOld (hK ▸ hNP)) hNP

/-- **A step that keeps the table and the pools keeps the pool view.** -/
theorem SystemState.poolsKeptFrom.asidPoolView {st st' : SystemState}
    (h : SystemState.poolsKeptFrom st' st) (hT : st'.asidPools = st.asidPools)
    (hI : st.objects.invExt) : st'.asidPoolView = st.asidPoolView :=
  SystemState.asidPoolView_congr hT (h hI).2

-- ============================================================================
-- WS-RR RR8.16 (`v0.35.199`) — the shape every IPC store chain has
-- ============================================================================
--
-- Register row 85 needs `capabilityInvariantBundle` and
-- `schedulerInvariantBase_smp` carried across the cross-core Call and reply
-- chains, and every step of both writes objects the same way: a TCB for a TCB,
-- a Reply for a Reply, a SchedContext for a SchedContext.  `v0.35.197` gave
-- both bundles frames keyed on exactly that, stated inline at each consumer;
-- stating it once here is what makes a chain a `.trans` rather than a fresh
-- pointwise argument per step.
--
-- It lives in the model, upstream of both invariants, because it is a relation
-- between two object stores and mentions neither.

/-- WS-UC UC2: **a step that moves none of the bookkeeping ghosts** — the
object index, its set and the type table read as they did.  WS-UC UC3: and it
does not shrink the object table, so a boot-sized table stays boot-sized (`SystemState.bookkeepingAgrees.of_kept`). -/
structure SystemState.ghostsKept (st' st : SystemState) : Prop where
  index : st'.objectIndex = st.objectIndex
  indexSet : st'.objectIndexSet = st.objectIndexSet
  types : st'.lifecycle.objectTypes = st.lifecycle.objectTypes
  objectsCapacity : st.objects.capacity ≤ st'.objects.capacity
  /-- WS-SX SX53.1 (D87): and the id pools read as they did — only a retype
  window's draw and an erase's return write them. -/
  pools : st'.idPools = st.idPools := by first | rfl | assumption
  /-- WS-SX SX53.2 part 7: and the ASID table reads as it did — only an ASID
  assign, a pool make, a pool delete and a retired root's release write it. -/
  asidPools : st'.asidPools = st.asidPools := by first | rfl | assumption
  /-- WS-SX SX53.2 part 8: and every ASID pool object reads as it did — only an
  ASID assign, a pool make and a retired root's release write one. -/
  asidPoolObjects : SystemState.poolsKeptFrom st' st := by
    first
      | (intro h; exact ⟨h, fun _ => rfl⟩)
      | assumption
      | exact SeLe4n.Model.SystemState.poolsKeptFrom.of_objects_eq (by assumption)

theorem SystemState.ghostsKept.refl (st : SystemState) : SystemState.ghostsKept st st :=
  ⟨rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, .refl st⟩

theorem SystemState.ghostsKept.trans {st st' st'' : SystemState}
    (h2 : SystemState.ghostsKept st'' st') (h1 : SystemState.ghostsKept st' st) :
    SystemState.ghostsKept st'' st :=
  ⟨h2.index.trans h1.index, h2.indexSet.trans h1.indexSet, h2.types.trans h1.types,
    Nat.le_trans h1.objectsCapacity h2.objectsCapacity, h2.pools.trans h1.pools,
    h2.asidPools.trans h1.asidPools, h2.asidPoolObjects.trans h1.asidPoolObjects⟩

/-- WS-SX SX53.2 part 8: **a step that keeps the ghosts keeps the pool view.** -/
theorem SystemState.ghostsKept.asidPoolView {st st' : SystemState}
    (h : SystemState.ghostsKept st' st) (hI : st.objects.invExt) :
    st'.asidPoolView = st.asidPoolView :=
  h.asidPoolObjects.asidPoolView h.asidPools hI

/-- WS-SX SX53.2 part 8: **a step that keeps the ghosts binds alike.** -/
theorem SystemState.ghostsKept.asidLookup {st st' : SystemState}
    (h : SystemState.ghostsKept st' st) (hI : st.objects.invExt) :
    st'.asidLookup = st.asidLookup :=
  SystemState.asidLookup_congr (h.asidPoolView hI)

/-- Two states equal off the objects and the scheduler — or off any fields but
the three ghosts — keep them. -/
theorem SystemState.ghostsKept.of_eq {st st' : SystemState} (h : st' = st) :
    SystemState.ghostsKept st' st := h ▸ .refl st

/-- A step that rewrites the objects alone keeps the ghosts. -/
theorem SystemState.ghostsKept.of_objectsOnly {st st' : SystemState}
    (h : st' = { st with objects := st'.objects })
    (hC : st.objects.capacity ≤ st'.objects.capacity)
    (hP : SystemState.poolsKeptFrom st' st) : SystemState.ghostsKept st' st :=
  ⟨by rw [h], by rw [h], by rw [h], hC, by rw [h], by rw [h], hP⟩

/-- WS-UC UC3: closes a goal that a step does not shrink a table: the table is
kept, or written by the `RHTable` writes, each of which never shrinks it
(`RHTable.le_capacity_insert` and its siblings, `simp` lemmas). -/
macro "capacity_kept" : tactic => `(tactic| first
  | exact Nat.le_refl _
  | (simp <;> done))

/-- One field of a `ghostsKept` goal: definitionally kept, a `simp` fact, a
table that does not shrink, or (WS-SX SX53.2 part 8) the pool objects of an
object table kept by a hypothesis. -/
macro "ghost_field_kept" : tactic => `(tactic| first
  | rfl
  | (intro h; exact ⟨h, fun _ => rfl⟩)
  | (simp <;> done)
  | capacity_kept
  | exact SeLe4n.Model.SystemState.poolsKeptFrom.of_objects_eq (by assumption))

/-- Closes a `ghostsKept` goal for a step written as a record update that keeps
the ghost fields and writes its tables with the `RHTable` writes
(`capacity_kept`), or from a hypothesis in context. -/
macro "ghosts_kept" : tactic => `(tactic| first
  | exact SeLe4n.Model.SystemState.ghostsKept.refl _
  | assumption
  | exact SeLe4n.Model.SystemState.ghostsKept.of_eq (by assumption)
  | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ghost_field_kept)
  | (subst_vars; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ghost_field_kept))

/-- WS-SX SX53.2 part 8: closes a goal that a stored object is no ASID pool:
its kind is a constructor's, or read off a hypothesis. -/
macro "not_asid_pool" : tactic => `(tactic| first
  | (simp only [SeLe4n.Model.KernelObject.objectType, ne_eq, reduceCtorEq, not_false_eq_true]; done)
  | assumption
  | (simp [SeLe4n.Model.KernelObject.objectType]; done))

/-- **A store over an object of the same kind moves no ghost**: the key is
already indexed, and its type does not change. -/
theorem SystemState.ghostsKept.storeObject_sameKind {st st' : SystemState} {id : SeLe4n.ObjId}
    {obj old : KernelObject} (hStore : storeObject id obj st = .ok ((), st'))
    (hOld : st.objects[id]? = some old) (hK : old.objectType = obj.objectType)
    (hNP : obj.objectType ≠ .asidPool := by not_asid_pool) :
    SystemState.ghostsKept st' st := by
  have hP := SystemState.poolsKeptFrom.storeObject_of_kind hStore hOld hK hNP
  have hIdx := storeObject_objectIndex hStore
  have hSet := storeObject_objectIndexSet hStore
  have hTy := storeObject_objectTypes hStore
  have hKeep : storeKeepsKind st id obj.objectType = true := by
    unfold storeKeepsKind; rw [hOld]; simp [hK]
  rw [hOld] at hIdx hSet
  rw [hKeep] at hTy
  exact ⟨by simpa using hIdx, by simpa using hSet, by simpa using hTy,
    storeObject_capacity_le hStore, storeObject_idPools hStore, storeObject_asidPools hStore, hP⟩

/-- **`kindPreservingWrite` without its binding-code clause**: at every key the
store is unchanged or holds an object of the same non-`cnode` kind with the same
space slots and untyped record.  What the capability bundle reads, and what a
finalisation step is: the finalisation's notification unbind writes the binding
codes on both ends, which no chain step of `kindPreservingWrite` does. -/
def kindPreservingWriteUpToBindings (st st' : SystemState) : Prop :=
  ∀ oid : SeLe4n.ObjId, st'.objects[oid]? = st.objects[oid]? ∨
    ∃ pre post : KernelObject,
      st.objects[oid]? = some pre ∧ st'.objects[oid]? = some post ∧
      post.objectType = pre.objectType ∧ post.objectType ≠ KernelObjectType.cnode ∧
      post.tcbSlots = pre.tcbSlots ∧ post.untyped? = pre.untyped?

namespace kindPreservingWriteUpToBindings

theorem tcbSlots {st st' : SystemState} (h : kindPreservingWriteUpToBindings st st')
    (oid : SeLe4n.ObjId) :
    (st'.objects[oid]?).bind KernelObject.tcbSlots = (st.objects[oid]?).bind KernelObject.tcbSlots := by
  rcases h oid with e | ⟨_, _, hp, hq, _, _, hs, -⟩
  · rw [e]
  · rw [hp, hq]; exact hs

theorem untyped {st st' : SystemState} (h : kindPreservingWriteUpToBindings st st')
    (oid : SeLe4n.ObjId) :
    (st'.objects[oid]?).bind KernelObject.untyped? = (st.objects[oid]?).bind KernelObject.untyped? := by
  rcases h oid with e | ⟨_, _, hp, hq, _, _, _, hu⟩
  · rw [e]
  · rw [hp, hq]; exact hu

theorem slotCap_back {st st' : SystemState} (h : kindPreservingWriteUpToBindings st st')
    {oid : SeLe4n.ObjId} {o' : KernelObject} (hO : st'.objects[oid]? = some o') :
    ∃ o, st.objects[oid]? = some o ∧ o'.slotCap = o.slotCap := by
  rcases h oid with e | ⟨pre, post, hp, hq, ht, hn, hs, -⟩
  · exact ⟨o', e ▸ hO, rfl⟩
  · rw [hq] at hO; cases hO
    exact ⟨pre, hp, (KernelObject.slots_eq_of_tcbSlots ht hn hs).1⟩

theorem slotCap_fwd {st st' : SystemState} (h : kindPreservingWriteUpToBindings st st')
    {oid : SeLe4n.ObjId} {o : KernelObject} (hO : st.objects[oid]? = some o) :
    ∃ o', st'.objects[oid]? = some o' ∧ o'.slotCap = o.slotCap := by
  rcases h oid with e | ⟨pre, post, hp, hq, ht, hn, hs, -⟩
  · exact ⟨o, e.trans hO, rfl⟩
  · rw [hp] at hO; cases hO
    exact ⟨post, hq, (KernelObject.slots_eq_of_tcbSlots ht hn hs).1⟩

end kindPreservingWriteUpToBindings

/-- WS-ZA ZA5.11 (**the one frame for a taint-word write**): `st'` holds
`st`'s objects **up to their taint words**, at every key — the same objects,
read through `KernelObject.eraseTaint`.  The taint step writes nothing else into
the store (`InformationFlow.applySyscallTaint_objectsAgreeOffTaint`), so every
consumer that reads no taint word carries across it through this one
relation. -/
def SystemState.objectsAgreeOffTaint (st st' : SystemState) : Prop :=
  ∀ k : SeLe4n.ObjId,
    (st'.objects[k]?).map KernelObject.eraseTaint = (st.objects[k]?).map KernelObject.eraseTaint

namespace SystemState.objectsAgreeOffTaint

theorem refl (st : SystemState) : objectsAgreeOffTaint st st := fun _ => rfl

theorem trans {a b c : SystemState} (h1 : objectsAgreeOffTaint a b)
    (h2 : objectsAgreeOffTaint b c) : objectsAgreeOffTaint a c := fun k => (h2 k).trans (h1 k)

theorem symm {a b : SystemState} (h : objectsAgreeOffTaint a b) : objectsAgreeOffTaint b a :=
  fun k => (h k).symm

/-- The objects at a key: present on one side exactly when on the other, of the
same kind, equal off their taint words. -/
theorem some_iff {st st' : SystemState} (h : objectsAgreeOffTaint st st') (k : SeLe4n.ObjId)
    (o' : KernelObject) (h' : st'.objects[k]? = some o') :
    ∃ o, st.objects[k]? = some o ∧ o'.eraseTaint = o.eraseTaint := by
  have hk := h k
  rw [h'] at hk
  cases ho : st.objects[k]? with
  | none => rw [ho] at hk; cases hk
  | some o => rw [ho] at hk; exact ⟨o, rfl, Option.some.inj hk⟩

/-- The same from the first state to the second. -/
theorem some_fwd {st st' : SystemState} (h : objectsAgreeOffTaint st st') (k : SeLe4n.ObjId)
    (o : KernelObject) (h1 : st.objects[k]? = some o) :
    ∃ o', st'.objects[k]? = some o' ∧ o'.eraseTaint = o.eraseTaint :=
  (some_iff h.symm k o h1).elim fun o' ⟨h2, e⟩ => ⟨o', h2, e.symm⟩

/-- WS-SX SX53.2 part 8: **a taint-word write keeps every ASID pool**: a pool
holds no words, so a key holds the same pool on both sides. -/
theorem asidPoolAt? {st st' : SystemState} (h : objectsAgreeOffTaint st st') (k : SeLe4n.ObjId) :
    st'.asidPoolAt? k = st.asidPoolAt? k := by
  have hk := h k
  unfold SystemState.asidPoolAt?
  cases h1 : st'.objects[k]? with
  | none =>
    cases h2 : st.objects[k]? with
    | none => rfl
    | some o => rw [h1, h2] at hk; cases hk
  | some o' =>
    cases h2 : st.objects[k]? with
    | none => rw [h1, h2] at hk; cases hk
    | some o =>
      rw [h1, h2] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      cases o' <;> cases o <;>
        simp_all [KernelObject.eraseTaint, KernelObject.withTaintWords]

/-- **A kind holding no words is read alike on both sides.** -/
theorem inert_iff {st st' : SystemState} (h : objectsAgreeOffTaint st st') (k : SeLe4n.ObjId)
    {o : KernelObject} (hN : o.holdsTaint = false) :
    st'.objects[k]? = some o ↔ st.objects[k]? = some o :=
  ⟨fun h2 => (some_iff h k o h2).elim fun _ ⟨h1, e⟩ =>
      (KernelObject.eq_of_eraseTaint_eq hN e) ▸ h1,
   fun h1 => (some_fwd h k o h1).elim fun _ ⟨h2, e⟩ =>
      (KernelObject.eq_of_eraseTaint_eq hN e.symm) ▸ h2⟩

/-- A thread of the second state is one of the first, equal off its words. -/
theorem tcb_back {st st' : SystemState} (h : objectsAgreeOffTaint st st') {k : SeLe4n.ObjId}
    {t' : TCB} (h2 : st'.objects[k]? = some (.tcb t')) :
    ∃ t, st.objects[k]? = some (.tcb t) ∧ t'.withTaintWords {} = t.withTaintWords {} :=
  (some_iff h k _ h2).elim fun _ ⟨h1, e⟩ =>
    (KernelObject.eraseTaint_eq_tcb e).elim fun t ⟨ho, et⟩ => ⟨t, ho ▸ h1, et⟩

/-- A thread of the first state is one of the second, equal off its words. -/
theorem tcb_fwd {st st' : SystemState} (h : objectsAgreeOffTaint st st') {k : SeLe4n.ObjId}
    {t : TCB} (h1 : st.objects[k]? = some (.tcb t)) :
    ∃ t', st'.objects[k]? = some (.tcb t') ∧ t'.withTaintWords {} = t.withTaintWords {} :=
  (tcb_back h.symm h1).elim fun t' ⟨h2, e⟩ => ⟨t', h2, e.symm⟩

/-- A notification of the second state is one of the first, equal off its words. -/
theorem notification_back {st st' : SystemState} (h : objectsAgreeOffTaint st st')
    {k : SeLe4n.ObjId} {n' : Notification} (h2 : st'.objects[k]? = some (.notification n')) :
    ∃ n, st.objects[k]? = some (.notification n) ∧ n'.withTaintWords {} = n.withTaintWords {} :=
  (some_iff h k _ h2).elim fun _ ⟨h1, e⟩ =>
    (KernelObject.eraseTaint_eq_notification e).elim fun n ⟨ho, en⟩ => ⟨n, ho ▸ h1, en⟩

/-- A notification of the first state is one of the second, equal off its words. -/
theorem notification_fwd {st st' : SystemState} (h : objectsAgreeOffTaint st st')
    {k : SeLe4n.ObjId} {n : Notification} (h1 : st.objects[k]? = some (.notification n)) :
    ∃ n', st'.objects[k]? = some (.notification n') ∧ n'.withTaintWords {} = n.withTaintWords {} :=
  (notification_back h.symm h1).elim fun n' ⟨h2, e⟩ => ⟨n', h2, e.symm⟩

end SystemState.objectsAgreeOffTaint

/-- WS-RR RR8.16 (`v0.35.199`): **at every key, the store is unchanged or holds
an object of the same kind, and that kind is not `cnode`.**

The `cnode` exclusion is what the capability bundle needs and the scheduler
bundle does not: three of that bundle's conjuncts read a CNode's *value*, so a
CNode rewrite keeps the key and the kind while changing what they read.  It is
carried here rather than at the consumer so a chain does not have to re-establish
it per step.

WS-ZA ZA5.4 part 19: a rewrite also keeps the object's untyped record
(`KernelObject.untyped?`), which the capability bundle's untyped facts read — an
untyped's region bounds its capabilities' free indices, and its child list is
what was carved from it.  No IPC or scheduler step writes an untyped.

A rewrite also keeps the object's notification-binding codes
(`KernelObject.bindingCodes`), which the notification binding reciprocity reads:
only a bind, an unbind and a final delete write them, and none of those is a
kind-preserving chain step.

And it keeps the object's table back-links (`KernelObject.tableBackLinks`),
which the table references read: only a service registration, a revocation and
the boot's interrupt binding write them, and none of those is a kind-preserving
chain step either.

And it keeps the object's mapping facts (`KernelObject.mappingView`: a root's
ASID, translations and mapping epochs, a frame's base), which the mapping
records read (`SystemState.liveMappingsRecorded`): only the address-space
operations, the carve and the final delete write them, and none of those is a
kind-preserving chain step.

WS-UC UC2: and it moves none of the bookkeeping ghosts
(`SystemState.ghostsKept`): the object index, its set and the type table are
written only by a store to a fresh key or of a new kind and by an erase, and
none of those is a kind-preserving chain step.  A kind-preserving write
therefore keeps the bookkeeping in agreement with the objects
(`SystemState.bookkeepingAgrees.of_kindPreservingWrite`). -/
def kindPreservingWriteAt (st st' : SystemState) (oid : SeLe4n.ObjId) : Prop :=
  st'.objects[oid]? = st.objects[oid]? ∨
    ∃ pre post : KernelObject,
      st.objects[oid]? = some pre ∧ st'.objects[oid]? = some post ∧
      post.objectType = pre.objectType ∧ post.objectType ≠ KernelObjectType.cnode ∧
      post.tcbSlots = pre.tcbSlots ∧ post.untyped? = pre.untyped? ∧
      post.bindingCodes = pre.bindingCodes ∧ post.tableBackLinks = pre.tableBackLinks ∧
      post.mappingView = pre.mappingView

/-- Two key-wise kind-preserving writes in sequence are one. -/
theorem kindPreservingWriteAt.trans {st st' st'' : SystemState} {oid : SeLe4n.ObjId}
    (h₁ : kindPreservingWriteAt st st' oid) (h₂ : kindPreservingWriteAt st' st'' oid) :
    kindPreservingWriteAt st st'' oid := by
  rcases h₁ with e₁ | ⟨p₁, q₁, hp₁, hq₁, ht₁, hn₁, hs₁, hu₁, hb₁, hl₁, hm₁⟩
  · rcases h₂ with e₂ | ⟨p₂, q₂, hp₂, hq₂, ht₂, hn₂, hs₂, hu₂, hb₂, hl₂, hm₂⟩
    · exact Or.inl (e₂.trans e₁)
    · exact Or.inr ⟨p₂, q₂, e₁ ▸ hp₂, hq₂, ht₂, hn₂, hs₂, hu₂, hb₂, hl₂, hm₂⟩
  · rcases h₂ with e₂ | ⟨p₂, q₂, hp₂, hq₂, ht₂, hn₂, hs₂, hu₂, hb₂, hl₂, hm₂⟩
    · exact Or.inr ⟨p₁, q₁, hp₁, e₂.trans hq₁, ht₁, hn₁, hs₁, hu₁, hb₁, hl₁, hm₁⟩
    · rw [hq₁] at hp₂
      cases hp₂
      exact Or.inr ⟨p₁, q₂, hp₁, hq₂, ht₂.trans ht₁, hn₂, hs₂.trans hs₁, hu₂.trans hu₁,
        hb₂.trans hb₁, hl₂.trans hl₁, hm₂.trans hm₁⟩

/-- **A kind-preserving write** (see `kindPreservingWriteAt`): at every key the
store is unchanged or holds an object of the same non-`cnode` kind with the same
slots, untyped record, binding codes, table back-links and mapping facts, and
the bookkeeping ghosts are unchanged.  It applies as a function of the key. -/
structure kindPreservingWrite (st st' : SystemState) : Prop where
  objectsAt : ∀ oid : SeLe4n.ObjId, kindPreservingWriteAt st st' oid
  ghosts : SystemState.ghostsKept st' st

instance {st st' : SystemState} :
    CoeFun (kindPreservingWrite st st') (fun _ => ∀ oid : SeLe4n.ObjId, kindPreservingWriteAt st st' oid) :=
  ⟨kindPreservingWrite.objectsAt⟩

namespace kindPreservingWrite

theorem refl (st : SystemState) : kindPreservingWrite st st := ⟨fun _ => Or.inl rfl, .refl st⟩

theorem trans {st st' st'' : SystemState}
    (h₁ : kindPreservingWrite st st') (h₂ : kindPreservingWrite st' st'') :
    kindPreservingWrite st st'' :=
  ⟨fun oid => (h₁ oid).trans (h₂ oid), h₂.ghosts.trans h₁.ghosts⟩

/-- Forgetting the binding codes. -/
theorem upToBindings {st st' : SystemState} (h : kindPreservingWrite st st') :
    kindPreservingWriteUpToBindings st st' := fun oid =>
  (h oid).imp id fun ⟨pre, post, hp, hq, ht, hn, hs, hu, _, _, _⟩ =>
    ⟨pre, post, hp, hq, ht, hn, hs, hu⟩

/-- A kind-preserving write keeps every thread's slots, key by key. -/
theorem tcbSlots {st st' : SystemState} (h : kindPreservingWrite st st') (oid : SeLe4n.ObjId) :
    (st'.objects[oid]?).bind KernelObject.tcbSlots = (st.objects[oid]?).bind KernelObject.tcbSlots :=
  h.upToBindings.tcbSlots oid

/-- A kind-preserving write keeps every untyped record, key by key. -/
theorem untyped {st st' : SystemState} (h : kindPreservingWrite st st') (oid : SeLe4n.ObjId) :
    (st'.objects[oid]?).bind KernelObject.untyped? = (st.objects[oid]?).bind KernelObject.untyped? :=
  h.upToBindings.untyped oid

/-- A kind-preserving write keeps every slot's binding codes, key by key. -/
theorem bindingCodes {st st' : SystemState} (h : kindPreservingWrite st st') (oid : SeLe4n.ObjId) :
    (st'.objects[oid]?).map KernelObject.bindingCodes =
      (st.objects[oid]?).map KernelObject.bindingCodes := by
  rcases h oid with e | ⟨_, _, hp, hq, _, _, _, _, hb, _, _⟩
  · rw [e]
  · rw [hp, hq]; simp only [Option.map_some, hb]

/-- A kind-preserving write keeps every slot's table back-links, key by key. -/
theorem tableBackLinks {st st' : SystemState} (h : kindPreservingWrite st st')
    (oid : SeLe4n.ObjId) :
    (st'.objects[oid]?).map KernelObject.tableBackLinks =
      (st.objects[oid]?).map KernelObject.tableBackLinks := by
  rcases h oid with e | ⟨_, _, hp, hq, _, _, _, _, _, hl, _⟩
  · rw [e]
  · rw [hp, hq]; simp only [Option.map_some, hl]

/-- A kind-preserving write keeps every slot's mapping facts, key by key. -/
theorem mappingView {st st' : SystemState} (h : kindPreservingWrite st st')
    (oid : SeLe4n.ObjId) :
    (st'.objects[oid]?).map KernelObject.mappingView =
      (st.objects[oid]?).map KernelObject.mappingView := by
  rcases h oid with e | ⟨_, _, hp, hq, _, _, _, _, _, _, hm⟩
  · rw [e]
  · rw [hp, hq]; simp only [Option.map_some, hm]

/-- A kind-preserving write keeps every slot, key by key: a post-state object
holds the slots of the pre-state object at its key. -/
theorem slotCap_back {st st' : SystemState} (h : kindPreservingWrite st st') {oid : SeLe4n.ObjId}
    {o' : KernelObject} (hO : st'.objects[oid]? = some o') :
    ∃ o, st.objects[oid]? = some o ∧ o'.slotCap = o.slotCap :=
  h.upToBindings.slotCap_back hO

/-- ...and forward. -/
theorem slotCap_fwd {st st' : SystemState} (h : kindPreservingWrite st st') {oid : SeLe4n.ObjId}
    {o : KernelObject} (hO : st.objects[oid]? = some o) :
    ∃ o', st'.objects[oid]? = some o' ∧ o'.slotCap = o.slotCap :=
  h.upToBindings.slotCap_fwd hO

/-- WS-RR RR8.16 (`v0.35.199`): the degenerate instance — a step that writes no
object at all, and none of the ghosts. -/
theorem of_objects_eq {st st' : SystemState} (h : st'.objects = st.objects)
    (hG : SystemState.ghostsKept st' st := by ghosts_kept) :
    kindPreservingWrite st st' := ⟨fun _ => Or.inl (by rw [h]), hG⟩

end kindPreservingWrite

/-- WS-RR RR8.16 (`v0.35.199`): a `storeObject` that replaces an object with one
of the same non-`cnode` kind is a `kindPreservingWrite` — the step every IPC
chain is built from. -/
theorem storeObject_kindPreservingWrite
    {st st' : SystemState} {oid : SeLe4n.ObjId} {obj pre : KernelObject}
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid obj st = .ok ((), st'))
    (hPre : st.objects[oid]? = some pre)
    (hKind : obj.objectType = pre.objectType)
    (hNotCnode : obj.objectType ≠ KernelObjectType.cnode)
    (hSlots : obj.tcbSlots = pre.tcbSlots := by rfl)
    (hUntyped : obj.untyped? = pre.untyped? := by rfl)
    (hBindings : obj.bindingCodes = pre.bindingCodes := by rfl)
    (hBackLinks : obj.tableBackLinks = pre.tableBackLinks := by
      first
        | rfl
        | (dsimp only; split <;> rfl)
        | (simp only [KernelObject.tableBackLinks, Endpoint.withSendQ, Endpoint.withReceiveQ]
            <;> split <;> rfl))
    (hMapping : obj.mappingView = pre.mappingView := by
      first
        | rfl
        | (dsimp only; split <;> rfl))
    (hNP : obj.objectType ≠ KernelObjectType.asidPool := by not_asid_pool) :
    kindPreservingWrite st st' := by
  refine ⟨fun k => ?_, ?_⟩
  rotate_left
  · exact .storeObject_sameKind hStore hPre hKind.symm hNP
  by_cases hEq : k = oid
  · subst hEq
    exact Or.inr ⟨pre, obj, hPre,
      storeObject_objects_eq st st' k obj hObjInv hStore, hKind, hNotCnode, hSlots, hUntyped,
      hBindings, hBackLinks, hMapping⟩
  · exact Or.inl (storeObject_objects_ne st st' oid k obj hEq hObjInv hStore)

/-- A kind-preserving `storeObject` that may move the binding codes: the
capability-side frame of the bind and unbind stores. -/
theorem storeObject_kindPreservingWriteUpToBindings
    {st st' : SystemState} {oid : SeLe4n.ObjId} {obj pre : KernelObject}
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid obj st = .ok ((), st'))
    (hPre : st.objects[oid]? = some pre)
    (hKind : obj.objectType = pre.objectType)
    (hNotCnode : obj.objectType ≠ KernelObjectType.cnode)
    (hSlots : obj.tcbSlots = pre.tcbSlots := by rfl)
    (hUntyped : obj.untyped? = pre.untyped? := by rfl) :
    kindPreservingWriteUpToBindings st st' := by
  intro k
  by_cases hEq : k = oid
  · subst hEq
    exact Or.inr ⟨pre, obj, hPre,
      storeObject_objects_eq st st' k obj hObjInv hStore, hKind, hNotCnode, hSlots, hUntyped⟩
  · exact Or.inl (storeObject_objects_ne st st' oid k obj hEq hObjInv hStore)

/-- WS-G2: objectIndex and objectIndexSet contain the same ids. -/
def objectIndexSetSync (st : SystemState) : Prop :=
  ∀ (id : SeLe4n.ObjId), st.objectIndexSet.contains id = true ↔ id ∈ st.objectIndex

/-- WS-G2: objectIndexSetSync implies contains from objectIndex membership. -/
theorem objectIndexSetSync_contains_of_mem
    (st : SystemState) (id : SeLe4n.ObjId)
    (hSync : objectIndexSetSync st) (hMem : id ∈ st.objectIndex) :
    st.objectIndexSet.contains id = true :=
  (hSync id).mpr hMem

/-- TPI-D1: objectIndexSet tracks all object IDs that exist in the objects HashMap. -/
def objectIndexSetComplete (st : SystemState) : Prop :=
  ∀ (oid : SeLe4n.ObjId), st.objects[oid]? ≠ none → st.objectIndexSet.contains oid = true

/-- TPI-D1: storeObject preserves objectIndexSetComplete. -/
theorem storeObject_preserves_objectIndexSetComplete
    (st st' : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hObjInv : st.objects.invExt)
    (hObjSetInv : st.objectIndexSet.table.invExt)
    (hComplete : objectIndexSetComplete st)
    (hStore : storeObject id obj st = .ok ((), st')) :
    objectIndexSetComplete st' := by
  have hSet := storeObject_objectIndexSet hStore
  unfold storeObject at hStore; cases hStore
  intro oid hNe
  rw [hSet]
  simp only at hNe
  by_cases hEq : (id == oid) = true
  · have hIdEq : id = oid := eq_of_beq hEq
    subst hIdEq
    split
    · next hS => exact hComplete id (by simpa [Option.isSome_iff_ne_none] using hS)
    · exact RHSet.contains_insert_self st.objectIndexSet id hObjSetInv
  · have hO : st.objects[oid]? ≠ none := by
      rwa [show (st.objects.insert id obj)[oid]? = st.objects[oid]? from
        RHTable.get_after_insert_ne st.objects id oid obj hEq hObjInv] at hNe
    split
    · exact hComplete oid hO
    · rw [RHSet.contains_insert_ne st.objectIndexSet id oid hEq hObjSetInv]
      exact hComplete oid hO

/-- TPI-D1: storeObject preserves objectIndexSet.table.invExt. -/
theorem storeObject_preserves_objectIndexSet_invExt
    (st st' : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hObjSetInv : st.objectIndexSet.table.invExt)
    (hStore : storeObject id obj st = .ok ((), st')) :
    st'.objectIndexSet.table.invExt := by
  rw [storeObject_objectIndexSet hStore]
  split
  · exact hObjSetInv
  · exact RHSet.insert_preserves_invExt st.objectIndexSet id hObjSetInv

/-- The type ghost records the stored object's type at its ID.  WS-UC UC2: a
store over an object of the same kind leaves the ghost, so the claim reads the
ghost's agreement at `oid` before the store (`hKind`). -/
theorem storeObject_updates_objectTypeMeta
    (st st' : SystemState)
    (oid : SeLe4n.ObjId)
    (obj : KernelObject)
    (hObjTypesInv : st.lifecycle.objectTypes.invExt)
    (hKind : ∀ o, st.objects[oid]? = some o → st.lifecycle.objectTypes[oid]? = some o.objectType)
    (hStep : storeObject oid obj st = .ok ((), st')) :
    st'.lifecycle.objectTypes[oid]? = some obj.objectType := by
  rw [storeObject_objectTypes hStep]
  split
  · next hK =>
    unfold storeKeepsKind at hK
    cases hO : st.objects[oid]? with
    | none => rw [hO] at hK; cases hK
    | some o =>
      rw [hO] at hK
      rw [hKind o hO]; simpa using hK
  · simp only [RHTable_getElem?_eq_get?]; rw [RHTable.get_after_insert_eq _ _ _ hObjTypesInv]

namespace SystemState

/-- Read a CNode object from the global object store. -/
noncomputable def lookupCNode (st : SystemState) (id : SeLe4n.ObjId) : Option CNode :=
  match st.objects[id]? with
  | some (.cnode cn) => some cn
  | _ => none

/-- `lookupCNode` as compiled: through `objectEntry?` (see there). -/
@[inline] def lookupCNodeByEntry (st : SystemState) (id : SeLe4n.ObjId) : Option CNode :=
  match st.objectEntry? id with
  | some e => match e.value with
    | .cnode x => some x
    | _ => none
  | none => none

@[csimp] theorem lookupCNode_eq_byEntry : @lookupCNode = @lookupCNodeByEntry := by
  funext st id
  simp only [lookupCNode, lookupCNodeByEntry, SystemState.objects_get?_eq_objectEntry?]
  rcases st.objectEntry? id with _ | ⟨_, o, _⟩ <;> try cases o
  all_goals rfl

-- ============================================================================
-- WS-AL AL2-A (cascades AK7-F): kind-verified lookup helpers
--
-- The AK7-F exploration showed 304 production call sites repeating the
-- pattern `match st.objects[id]? with | some (.variant x) => ... | _ =>
-- ...`. Only two variants had typed helpers (a VSpace-root lookup since
-- deleted, and `lookupCNode`). The five helpers below close the gap so downstream
-- phases (AL3-AL5) can migrate consumers uniformly.
--
-- Each helper unwraps the `KernelObject` tag on the same ObjId input
-- and returns `Option <variant>`. If the stored object has a
-- different variant, `none` is returned — this is the property that
-- AL6 leverages to gate `storeObject` against cross-variant writes.
-- ============================================================================

/-- AL2-A: Read a TCB from the global object store. -/
noncomputable def getTcb? (st : SystemState) (tid : SeLe4n.ThreadId) : Option TCB :=
  match st.objects[tid.toObjId]? with
  | some (.tcb t) => some t
  | _             => none

/-- `getTcb?` as compiled: through `objectEntry?` (see there). -/
@[inline] def getTcbByEntry? (st : SystemState) (tid : SeLe4n.ThreadId) : Option TCB :=
  match st.objectEntry? tid.toObjId with
  | some e => match e.value with
    | .tcb x => some x
    | _ => none
  | none => none

@[csimp] theorem getTcb_eq_byEntry : @getTcb? = @getTcbByEntry? := by
  funext st tid
  simp only [getTcb?, getTcbByEntry?, SystemState.objects_get?_eq_objectEntry?]
  rcases st.objectEntry? tid.toObjId with _ | ⟨_, o, _⟩ <;> try cases o
  all_goals rfl

/-- AL2-A: Read a SchedContext from the global object store. -/
noncomputable def getSchedContext? (st : SystemState) (scId : SeLe4n.SchedContextId)
    : Option SeLe4n.Kernel.SchedContext :=
  match st.objects[scId.toObjId]? with
  | some (.schedContext sc) => some sc
  | _                       => none

/-- `getSchedContext?` as compiled: through `objectEntry?` (see there). -/
@[inline] def getSchedContextByEntry? (st : SystemState) (scId : SeLe4n.SchedContextId) :
    Option SeLe4n.Kernel.SchedContext :=
  match st.objectEntry? scId.toObjId with
  | some e => match e.value with
    | .schedContext x => some x
    | _ => none
  | none => none

@[csimp] theorem getSchedContext_eq_byEntry :
    @getSchedContext? = @getSchedContextByEntry? := by
  funext st scId
  simp only [getSchedContext?, getSchedContextByEntry?, SystemState.objects_get?_eq_objectEntry?]
  rcases st.objectEntry? scId.toObjId with _ | ⟨_, o, _⟩ <;> try cases o
  all_goals rfl

/-! ### The reschedule-SGI accumulator at state level

`SchedulerState.markReschedulePendingOnCore` / `clearReschedulePendingOnCore`
lifted to `SystemState`, for the writers and scheduling points that hold a
whole state rather than a scheduler record.  Scheduler-only updates: every
object read and every other scheduler slot reduce through them. -/

/-- Record that core `c`'s scheduling decision is stale (the writer hook). -/
def markReschedulePendingOnCore (st : SystemState) (c : CoreId) : SystemState :=
  { st with scheduler := st.scheduler.markReschedulePendingOnCore c }

/-- Record that core `c` has run a scheduling point (the clearing hook). -/
def clearReschedulePendingOnCore (st : SystemState) (c : CoreId) : SystemState :=
  { st with scheduler := st.scheduler.clearReschedulePendingOnCore c }

@[simp] theorem markReschedulePendingOnCore_objects (st : SystemState) (c : CoreId) :
    (st.markReschedulePendingOnCore c).objects = st.objects := rfl
@[simp] theorem markReschedulePendingOnCore_objectIndex (st : SystemState) (c : CoreId) :
    (st.markReschedulePendingOnCore c).objectIndex = st.objectIndex := rfl
@[simp] theorem markReschedulePendingOnCore_idPools (st : SystemState) (c : CoreId) :
    (st.markReschedulePendingOnCore c).idPools = st.idPools := rfl
@[simp] theorem markReschedulePendingOnCore_asidPools (st : SystemState) (c : CoreId) :
    (st.markReschedulePendingOnCore c).asidPools = st.asidPools := rfl
@[simp] theorem markReschedulePendingOnCore_machine (st : SystemState) (c : CoreId) :
    (st.markReschedulePendingOnCore c).machine = st.machine := rfl
@[simp] theorem markReschedulePendingOnCore_scheduler (st : SystemState) (c : CoreId) :
    (st.markReschedulePendingOnCore c).scheduler = st.scheduler.markReschedulePendingOnCore c := rfl
@[simp] theorem markReschedulePendingOnCore_getTcb? (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : (st.markReschedulePendingOnCore c).getTcb? tid = st.getTcb? tid := rfl
@[simp] theorem markReschedulePendingOnCore_getSchedContext? (st : SystemState) (c : CoreId)
    (scId : SeLe4n.SchedContextId) :
    (st.markReschedulePendingOnCore c).getSchedContext? scId = st.getSchedContext? scId := rfl
@[simp] theorem clearReschedulePendingOnCore_objects (st : SystemState) (c : CoreId) :
    (st.clearReschedulePendingOnCore c).objects = st.objects := rfl
@[simp] theorem clearReschedulePendingOnCore_objectIndex (st : SystemState) (c : CoreId) :
    (st.clearReschedulePendingOnCore c).objectIndex = st.objectIndex := rfl
@[simp] theorem clearReschedulePendingOnCore_idPools (st : SystemState) (c : CoreId) :
    (st.clearReschedulePendingOnCore c).idPools = st.idPools := rfl
@[simp] theorem clearReschedulePendingOnCore_asidPools (st : SystemState) (c : CoreId) :
    (st.clearReschedulePendingOnCore c).asidPools = st.asidPools := rfl
@[simp] theorem clearReschedulePendingOnCore_machine (st : SystemState) (c : CoreId) :
    (st.clearReschedulePendingOnCore c).machine = st.machine := rfl
@[simp] theorem clearReschedulePendingOnCore_scheduler (st : SystemState) (c : CoreId) :
    (st.clearReschedulePendingOnCore c).scheduler = st.scheduler.clearReschedulePendingOnCore c := rfl
@[simp] theorem clearReschedulePendingOnCore_getTcb? (st : SystemState) (c : CoreId)
    (tid : SeLe4n.ThreadId) : (st.clearReschedulePendingOnCore c).getTcb? tid = st.getTcb? tid := rfl
@[simp] theorem clearReschedulePendingOnCore_getSchedContext? (st : SystemState) (c : CoreId)
    (scId : SeLe4n.SchedContextId) :
    (st.clearReschedulePendingOnCore c).getSchedContext? scId = st.getSchedContext? scId := rfl

/-- WS-RR (`v0.35.133`): the **base priority a thread runs at** — `TCB.priority`,
at every binding, because that is the only place it is stored.

**This was a resolver, and it is one no longer.**  Until `v0.35.133` a `.bound`
thread's base priority had TWO homes — the TCB field and, mirrored onto it by the
AK2-B propagation convention, its reservation's `SchedContext.priority` — and this
function chose between them by `SchedContextBinding.ownScId?`.  Keeping the pair in
step was `boundThreadPriorityConsistent`, an invariant every writer of either field
had to maintain and which `v0.35.98` found `.tcbSetPriority` **not** maintaining:
a demotion re-bucketed the thread at its new band and every later wake re-inserted
it at the old one, permanently, because the run queue is keyed by
`TCB.boostedPriority` (the thread's field) while `threadBasePriority` read the
reservation's.  `returnDonatedSchedContext`'s bottom arm was the last writer still
breaking it.

With one home there is nothing to keep in step on the READ side: the stale-mirror
read is not a defect that was fixed but a state no reader can be misled by, since
no scheduling decision consults the mirror any more.  Since WS-SX SX6.4 the mirror
is gone as well: a scheduling context carries no priority, deadline or domain
(seL4-MCS's `sched_context_t` holds none; `seL4_SchedControl_ConfigureFlags` sets
budget, period, refills, badge and flags), so no bind or configure writes a
thread's priority and `boundThreadPriorityConsistent` is retired with the field.

The state argument is kept so the ~50 call sites and every theorem stated over them
are unchanged by the collapse; it is unread, and `threadBasePriority_eq` says so.

**Base**, not effective: `TCB.pipBoost` is applied by the callers that schedule
(`resolveEffectivePrioDeadline`, `effectiveSchedParams`, `effectiveBucketPriority`),
because a boost is a property of the blocking graph rather than of the thread. -/
def threadBasePriority (_st : SystemState) (tcb : TCB) : SeLe4n.Priority :=
  tcb.priority

/-- The one home, stated: the base priority is the TCB's field, whatever the
binding and whatever the store holds.  Every arm-specific reading the resolver used
to need (`_unbound`, `_donated`, `_bound`, `_bound_missing`) is this theorem, which
is why they are deleted rather than restated. -/
@[simp] theorem threadBasePriority_eq (st : SystemState) (tcb : TCB) :
    st.threadBasePriority tcb = tcb.priority := rfl

/-- `threadBasePriority` reads no object store at all, so every state agrees on it.
The frame every transition discharges, now with no hypothesis: it used to require
agreement at the thread's priority source. -/
theorem threadBasePriority_congr {st st' : SystemState} (tcb : TCB) :
    st'.threadBasePriority tcb = st.threadBasePriority tcb := rfl

/-- WS-RR RR8.16 (`v0.35.199`): **a thread that resolved still resolves.**

The scheduler-side reading of `kindPreservingWrite`, and what
`currentThreadValidOnCore` needs: the relation says a key keeps its kind, so a
key holding a TCB still holds one.  It sits here rather than with the relation's
other algebra because `getTcb?` is declared below that block. -/
theorem _root_.SeLe4n.Model.kindPreservingWrite.getTcb?_isSome {st st' : SystemState}
    (h : kindPreservingWrite st st') (t : SeLe4n.ThreadId)
    (hSome : (st.getTcb? t).isSome) : (st'.getTcb? t).isSome := by
  unfold SystemState.getTcb? at hSome ⊢
  rcases h t.toObjId with e | ⟨pre, post, hp, hq, ht, _⟩
  · rw [e]; exact hSome
  · rw [hp] at hSome
    rw [hq]
    cases pre with
    | tcb _ => cases post <;> simp [KernelObject.objectType] at ht ⊢
    | _ => simp at hSome

/-- WS-SM SM6.D: Read a Reply from the global object store. -/
noncomputable def getReply? (st : SystemState) (replyId : SeLe4n.ReplyId)
    : Option SeLe4n.Kernel.Reply :=
  match st.objects[replyId.toObjId]? with
  | some (.reply r) => some r
  | _               => none

/-- `getReply?` as compiled: through `objectEntry?` (see there). -/
@[inline] def getReplyByEntry? (st : SystemState) (replyId : SeLe4n.ReplyId) :
    Option SeLe4n.Kernel.Reply :=
  match st.objectEntry? replyId.toObjId with
  | some e => match e.value with
    | .reply x => some x
    | _ => none
  | none => none

@[csimp] theorem getReply_eq_byEntry : @getReply? = @getReplyByEntry? := by
  funext st replyId
  simp only [getReply?, getReplyByEntry?, SystemState.objects_get?_eq_objectEntry?]
  rcases st.objectEntry? replyId.toObjId with _ | ⟨_, o, _⟩ <;> try cases o
  all_goals rfl

/-- AL2-A: Read an Endpoint from the global object store. -/
noncomputable def getEndpoint? (st : SystemState) (id : SeLe4n.ObjId) : Option Endpoint :=
  match st.objects[id]? with
  | some (.endpoint ep) => some ep
  | _                   => none

/-- `getEndpoint?` as compiled: through `objectEntry?` (see there). -/
@[inline] def getEndpointByEntry? (st : SystemState) (id : SeLe4n.ObjId) : Option Endpoint :=
  match st.objectEntry? id with
  | some e => match e.value with
    | .endpoint x => some x
    | _ => none
  | none => none

@[csimp] theorem getEndpoint_eq_byEntry : @getEndpoint? = @getEndpointByEntry? := by
  funext st id
  simp only [getEndpoint?, getEndpointByEntry?, SystemState.objects_get?_eq_objectEntry?]
  rcases st.objectEntry? id with _ | ⟨_, o, _⟩ <;> try cases o
  all_goals rfl

/-- AL2-A: Read a Notification from the global object store. -/
noncomputable def getNotification? (st : SystemState) (id : SeLe4n.ObjId) : Option Notification :=
  match st.objects[id]? with
  | some (.notification n) => some n
  | _                      => none

/-- `getNotification?` as compiled: through `objectEntry?` (see there). -/
@[inline] def getNotificationByEntry? (st : SystemState) (id : SeLe4n.ObjId) : Option Notification :=
  match st.objectEntry? id with
  | some e => match e.value with
    | .notification x => some x
    | _ => none
  | none => none

@[csimp] theorem getNotification_eq_byEntry :
    @getNotification? = @getNotificationByEntry? := by
  funext st id
  simp only [getNotification?, getNotificationByEntry?, SystemState.objects_get?_eq_objectEntry?]
  rcases st.objectEntry? id with _ | ⟨_, o, _⟩ <;> try cases o
  all_goals rfl

/-- AL2-A: Read an UntypedObject from the global object store. -/
noncomputable def getUntyped? (st : SystemState) (id : SeLe4n.ObjId) : Option UntypedObject :=
  match st.objects[id]? with
  | some (.untyped ut) => some ut
  | _                  => none

/-- WS-ZA ZA5.4 part 19: the untyped read is the stored object's untyped record. -/
theorem getUntyped?_eq_bind (st : SystemState) (id : SeLe4n.ObjId) :
    st.getUntyped? id = (st.objects[id]?).bind KernelObject.untyped? := by
  unfold getUntyped?
  rcases st.objects[id]? with _ | o
  · rfl
  · cases o <;> rfl

/-- `getUntyped?` as compiled: through `objectEntry?` (see there). -/
@[inline] def getUntypedByEntry? (st : SystemState) (id : SeLe4n.ObjId) : Option UntypedObject :=
  match st.objectEntry? id with
  | some e => match e.value with
    | .untyped x => some x
    | _ => none
  | none => none

@[csimp] theorem getUntyped_eq_byEntry : @getUntyped? = @getUntypedByEntry? := by
  funext st id
  simp only [getUntyped?, getUntypedByEntry?, SystemState.objects_get?_eq_objectEntry?]
  rcases st.objectEntry? id with _ | ⟨_, o, _⟩ <;> try cases o
  all_goals rfl

/-- AN10-B: Read a CNode from the global object store. Same kind-checked
discriminator pattern as the AL2-A helpers, extended to cover Capability
operations that resolve a CSpace root or descend a CNode chain. -/
noncomputable def getCNode? (st : SystemState) (id : SeLe4n.ObjId) : Option CNode :=
  match st.objects[id]? with
  | some (.cnode cn) => some cn
  | _                => none

/-- `getCNode?` as compiled: through `objectEntry?` (see there). -/
@[inline] def getCNodeByEntry? (st : SystemState) (id : SeLe4n.ObjId) : Option CNode :=
  match st.objectEntry? id with
  | some e => match e.value with
    | .cnode x => some x
    | _ => none
  | none => none

@[csimp] theorem getCNode_eq_byEntry : @getCNode? = @getCNodeByEntry? := by
  funext st id
  simp only [getCNode?, getCNodeByEntry?, SystemState.objects_get?_eq_objectEntry?]
  rcases st.objectEntry? id with _ | ⟨_, o, _⟩ <;> try cases o
  all_goals rfl

/-- AN10-B: Read a VSpaceRoot from the global object store. Used by the
IPC-buffer reader and VSpace operations that descend a thread's vspace
root. -/
noncomputable def getVSpaceRoot? (st : SystemState) (id : SeLe4n.ObjId) : Option VSpaceRoot :=
  match st.objects[id]? with
  | some (.vspaceRoot root) => some root
  | _                       => none

/-- `getVSpaceRoot?` as compiled: through `objectEntry?` (see there). -/
@[inline] def getVSpaceRootByEntry? (st : SystemState) (id : SeLe4n.ObjId) : Option VSpaceRoot :=
  match st.objectEntry? id with
  | some e => match e.value with
    | .vspaceRoot x => some x
    | _ => none
  | none => none

@[csimp] theorem getVSpaceRoot_eq_byEntry :
    @getVSpaceRoot? = @getVSpaceRootByEntry? := by
  funext st id
  simp only [getVSpaceRoot?, getVSpaceRootByEntry?, SystemState.objects_get?_eq_objectEntry?]
  rcases st.objectEntry? id with _ | ⟨_, o, _⟩ <;> try cases o
  all_goals rfl

/-- Read a frame — a page of physical memory the kernel handed out as an
object — from the global object store.  The kind-checked member of the
AL2-A / AN10-B typed-accessor family for `KernelObject.frame`: a mapping is
authorised by presenting a capability to one, and its physical address is
the frame's own `base` rather than a number a caller supplies. -/
noncomputable def getFrame? (st : SystemState) (id : SeLe4n.ObjId) : Option FrameObject :=
  match st.objects[id]? with
  | some (.frame f) => some f
  | _               => none

/-- `getFrame?` as compiled: through `objectEntry?` (see there). -/
@[inline] def getFrameByEntry? (st : SystemState) (id : SeLe4n.ObjId) : Option FrameObject :=
  match st.objectEntry? id with
  | some e => match e.value with
    | .frame x => some x
    | _ => none
  | none => none

@[csimp] theorem getFrame_eq_byEntry : @getFrame? = @getFrameByEntry? := by
  funext st id
  simp only [getFrame?, getFrameByEntry?, SystemState.objects_get?_eq_objectEntry?]
  rcases st.objectEntry? id with _ | ⟨_, o, _⟩ <;> try cases o
  all_goals rfl

/-- **WS-BP BP7.1 (`v0.36.12`)**: read an intermediate translation table from the
global object store — the kind-checked member of the typed-accessor family for
`KernelObject.pageTable`. -/
noncomputable def getPageTable? (st : SystemState) (id : SeLe4n.ObjId) : Option PageTableObject :=
  match st.objects[id]? with
  | some (.pageTable p) => some p
  | _                   => none

/-- `getPageTable?` as compiled: through `objectEntry?` (see there). -/
@[inline] def getPageTableByEntry? (st : SystemState) (id : SeLe4n.ObjId) : Option PageTableObject :=
  match st.objectEntry? id with
  | some e => match e.value with
    | .pageTable x => some x
    | _ => none
  | none => none

@[csimp] theorem getPageTable_eq_byEntry : @getPageTable? = @getPageTableByEntry? := by
  funext st id
  simp only [getPageTable?, getPageTableByEntry?, SystemState.objects_get?_eq_objectEntry?]
  rcases st.objectEntry? id with _ | ⟨_, o, _⟩ <;> try cases o
  all_goals rfl

/-- **WS-SM SM8.B**: read a stored object from the global object store without
discriminating its variant — the most general member of the AL2-A / AN10-B
typed-accessor family.

The sibling of `getObjectType?` below, for callers that need the object itself
rather than only what its identity implies.  The re-type's per-core write set is
the motivating consumer: it must case on the destroyed object's *variant* (only
a TCB occupies a core), so the type alone is not enough, and reading the store
raw would put a live-path raw match back into a subsystem that has spent several
cuts removing them.

Definitionally the raw read, so it costs nothing and every existing rewrite
about `objects[id]?` still applies — the value is that the store's
representation is named in one place. -/
noncomputable def getObject? (st : SystemState) (id : SeLe4n.ObjId) : Option KernelObject :=
  st.objects[id]?

/-- `getObject?` as compiled: through `objectEntry?`. -/
@[inline] def getObjectByEntry? (st : SystemState) (id : SeLe4n.ObjId) : Option KernelObject :=
  match st.objectEntry? id with
  | some e => some e.value
  | none => none

@[csimp] theorem getObject_eq_byEntry : @getObject? = @getObjectByEntry? := by
  funext st id
  simp only [getObject?, getObjectByEntry?, SystemState.objects_get?_eq_objectEntry?]
  rcases st.objectEntry? id with _ | ⟨_, o, _⟩ <;> rfl

/-- **WS-SM SM8.B**: `getObject?` is the store read, definitionally. -/
@[simp] theorem getObject?_eq_getElem (st : SystemState) (id : SeLe4n.ObjId) :
    st.getObject? id = st.objects[id]? := rfl

/-- WS-ZA ZA5.12: **the taint words stored at an id** — the object's
(`KernelObject.taintWords`: a thread's or a notification's, the carved words on
every other kind), the carved words where nothing is stored.  One probe. -/
@[inline] def taintWordsAt (st : SystemState) (k : SeLe4n.ObjId) : SeLe4n.Kernel.TaintWords :=
  match st.getObject? k with
  | some o => o.taintWords
  | none => {}

/-- WS-ZA ZA5.12: **the declassification taint, read off the objects** — for
each object id, the identities of the authorized downgrades whose released
content reached it.

The taint lives in the object it describes (WS-ZA ZA5.11): a thread's or a
notification's words, the two kinds that hold content
(`contentTrackedFields`).  This reads them at one key and decodes them, the
empty taint where no thread or notification is, so a reused id names no
provenance.  It is the specification's view, the value every reader and
propagation theorem is stated over; no compiled code calls it — the compiled
taint step reads and writes the words in place, capturing a source's words as
scalars before the arm (`InformationFlow.applySyscallTaint`).

**Information flow**: the words are outside the projection surface — the
projection erases them on every kind (`projectKernelObject_eraseTaint`) — and
no syscall exports them.  What a monitor sees is the per-event snapshot
`DeclassificationEvent.predecessorTags`. -/
@[inline] def declassificationTaint (st : SystemState) : SeLe4n.Kernel.TaintMap :=
  fun k => (st.taintWordsAt k).decode

/-- WS-ZA ZA5.12: the taint words at an id, read off the stored object. -/
theorem taintWordsAt_eq (st : SystemState) (k : SeLe4n.ObjId) :
    st.taintWordsAt k = match st.objects[k]? with
      | some o => o.taintWords
      | none => {} := rfl

/-- WS-ZA ZA5.12: a store that agrees at an id reads the same words there. -/
theorem taintWordsAt_congr {st st' : SystemState} {k : SeLe4n.ObjId}
    (h : st'.objects[k]? = st.objects[k]?) : st'.taintWordsAt k = st.taintWordsAt k := by
  rw [taintWordsAt_eq, taintWordsAt_eq, h]

/-- WS-ZA ZA5.12: a store that agrees at an id reads the same taint there. -/
theorem declassificationTaint_congr {st st' : SystemState} {k : SeLe4n.ObjId}
    (h : st'.objects[k]? = st.objects[k]?) :
    st'.declassificationTaint k = st.declassificationTaint k := by
  show (st'.taintWordsAt k).decode = (st.taintWordsAt k).decode
  rw [taintWordsAt_congr h]

/-- WS-ZA ZA5.12: two states storing the same objects read the same taint. -/
theorem declassificationTaint_eq_of_objects {st st' : SystemState}
    (h : st'.objects = st.objects) : st'.declassificationTaint = st.declassificationTaint :=
  funext fun _ => declassificationTaint_congr (by rw [h])

/-- WS-SM SM9.D.2: **no object carries declassification provenance at boot** —
the boot store holds no object, and the base case of every propagation
result. -/
@[simp] theorem default_declassificationTaint :
    (default : SystemState).declassificationTaint = SeLe4n.Kernel.TaintMap.empty := by
  funext k
  have h : (default : SystemState).objects[k]? = none := RHTable.getElem?_empty _ _ _
  show ((default : SystemState).taintWordsAt k).decode = _
  rw [taintWordsAt_eq, h]
  rfl

/-- **WS-SM SM7.D**: read a stored object's *type* from the global object store,
without discriminating its variant.

The kind-agnostic member of the AL2-A / AN10-B typed-accessor family, for
callers that need only what the object's identity implies — its allocation
footprint — rather than its contents.

Distinct from `lookupObjectTypeMeta`, which reads the *lifecycle metadata*
view: this one reads the store, so it agrees by construction with any transition
that derives behaviour from the stored object. -/
noncomputable def getObjectType? (st : SystemState) (id : SeLe4n.ObjId) : Option KernelObjectType :=
  (st.objects[id]?).map KernelObject.objectType

/-- WS-UC UC2: two states holding objects of the same kind at `id` hold an
object there alike. -/
theorem objects_isSome_of_getObjectType? {s s' : SystemState} {id : SeLe4n.ObjId}
    (h : s'.getObjectType? id = s.getObjectType? id) :
    (s'.objects[id]?).isSome = (s.objects[id]?).isSome := by
  have e := congrArg Option.isSome h
  simpa only [getObjectType?, Option.isSome_map] using e

/-- WS-UC UC2: the store's kind check (`storeKeepsKind`) reads only the kind at
`id`, so two states holding objects of the same kind there answer it alike. -/
theorem storeKeepsKind_of_getObjectType? {s s' : SystemState} {id : SeLe4n.ObjId}
    (h : s'.getObjectType? id = s.getObjectType? id) (ty : KernelObjectType) :
    storeKeepsKind s' id ty = storeKeepsKind s id ty := by
  unfold getObjectType? at h
  unfold storeKeepsKind
  cases a : s'.objects[id]? <;> cases b : s.objects[id]? <;> rw [a, b] at h <;>
    simp_all

/-- `getObjectType?` as compiled: through `objectEntry?`. -/
@[inline] def getObjectTypeByEntry? (st : SystemState) (id : SeLe4n.ObjId) :
    Option KernelObjectType :=
  match st.objectEntry? id with
  | some e => some e.value.objectType
  | none => none

@[csimp] theorem getObjectType_eq_byEntry :
    @getObjectType? = @getObjectTypeByEntry? := by
  funext st id
  simp only [getObjectType?, getObjectTypeByEntry?, SystemState.objects_get?_eq_objectEntry?]
  rcases st.objectEntry? id with _ | ⟨_, o, _⟩ <;> rfl

/-- **WS-SM SM7.D**: `getObjectType?` reports exactly the stored object's type —
the characterisation every consumer reasons through. -/
@[simp] theorem getObjectType?_eq_some_of_getElem {st : SystemState}
    {id : SeLe4n.ObjId} {obj : KernelObject} (h : st.objects[id]? = some obj) :
    st.getObjectType? id = some obj.objectType := by
  simp [getObjectType?, h]

/-- **WS-SM SM7.D**: an absent object has no type. -/
@[simp] theorem getObjectType?_eq_none_of_getElem {st : SystemState}
    {id : SeLe4n.ObjId} (h : st.objects[id]? = none) :
    st.getObjectType? id = none := by
  simp [getObjectType?, h]

-- ============================================================================
-- The object-table frame family, stated once, beside the accessors.
--
-- Every typed accessor reads `objects` and nothing else, so a step that leaves
-- the object table alone leaves every accessor's answer alone.  That is one
-- question, and before this block the tree answered it in four places: a
-- `getTcb?_congr_objects` in `Architecture/InvariantPerCore.lean` and in
-- `IPC/Invariant/PerCore.lean` (both `private`, so neither could serve the
-- other), a third in `IPC/Invariant/PerCoreBundlePreservation.lean`, and a
-- `getSchedContext?_frame` spelled differently again in
-- `Scheduler/PriorityInheritance/Compute.lean`.  Four implementations of one
-- fact is the shape this project keeps paying for; the accessors are defined
-- here, so their frame lemmas belong here too.
--
-- They are the *accessor-level* replacement for rewriting a raw
-- `st'.objects[…]` with an `objects` equation: a consumer that reads the store
-- through `getTcb?` can no longer `rw [hObjects]`, because the store subscript
-- is inside the accessor rather than at the call site -- which is exactly the
-- point of reading through it.
-- ============================================================================

-- The *pointwise* congruences come first and the whole-table frames are their
-- corollaries, because the pointwise fact is the one a per-slot hypothesis
-- supplies -- a `lookup_equiv`-style relation states an equation at one key and
-- says nothing about the rest of the table.  Deriving the frame from it keeps
-- one proof per accessor; stating the frame alone would force every per-slot
-- consumer to unfold the accessor, which desynchronises an induction
-- hypothesis that still speaks of the accessor.

/-- A TCB read depends on the object table only at that thread's own key. -/
theorem getTcb?_congr_at {st st' : SystemState} {tid : SeLe4n.ThreadId}
    (h : st'.objects[tid.toObjId]? = st.objects[tid.toObjId]?) :
    st'.getTcb? tid = st.getTcb? tid := by
  unfold getTcb?; rw [h]

/-- A SchedContext read depends on the object table only at that context's key. -/
theorem getSchedContext?_congr_at {st st' : SystemState} {scId : SeLe4n.SchedContextId}
    (h : st'.objects[scId.toObjId]? = st.objects[scId.toObjId]?) :
    st'.getSchedContext? scId = st.getSchedContext? scId := by
  unfold getSchedContext?; rw [h]

/-- A Reply read depends on the object table only at that reply's key. -/
theorem getReply?_congr_at {st st' : SystemState} {rid : SeLe4n.ReplyId}
    (h : st'.objects[rid.toObjId]? = st.objects[rid.toObjId]?) :
    st'.getReply? rid = st.getReply? rid := by
  unfold getReply?; rw [h]

/-- An Endpoint read depends on the object table only at that endpoint's key. -/
theorem getEndpoint?_congr_at {st st' : SystemState} {id : SeLe4n.ObjId}
    (h : st'.objects[id]? = st.objects[id]?) :
    st'.getEndpoint? id = st.getEndpoint? id := by
  unfold getEndpoint?; rw [h]

/-- A Notification read depends on the object table only at that key. -/
theorem getNotification?_congr_at {st st' : SystemState} {id : SeLe4n.ObjId}
    (h : st'.objects[id]? = st.objects[id]?) :
    st'.getNotification? id = st.getNotification? id := by
  unfold getNotification?; rw [h]

/-- A CNode read depends on the object table only at that key. -/
theorem getCNode?_congr_at {st st' : SystemState} {id : SeLe4n.ObjId}
    (h : st'.objects[id]? = st.objects[id]?) :
    st'.getCNode? id = st.getCNode? id := by
  unfold getCNode?; rw [h]

/-- A kind-agnostic read depends on the object table only at that key. -/
theorem getObject?_congr_at {st st' : SystemState} {id : SeLe4n.ObjId}
    (h : st'.objects[id]? = st.objects[id]?) :
    st'.getObject? id = st.getObject? id := h

/-- A step that preserves the object table preserves every TCB read. -/
theorem getTcb?_frame {st st' : SystemState} (h : st'.objects = st.objects)
    (tid : SeLe4n.ThreadId) : st'.getTcb? tid = st.getTcb? tid :=
  getTcb?_congr_at (by rw [h])

/-- WS-ZA ZA5.11 (**the per-accessor frame**): across a word write every thread
reads alike through any accessor blind to its taint words. -/
theorem getTcb?_map_of_objectsAgreeOffTaint {st st' : SystemState}
    (hA : st.objectsAgreeOffTaint st') {α : Type _} (p : TCB → α)
    (hp : ∀ x, p (x.withTaintWords {}) = p x) (tid : SeLe4n.ThreadId) :
    (st'.getTcb? tid).map p = (st.getTcb? tid).map p := by
  unfold getTcb?
  have hk := hA tid.toObjId
  cases h2 : st'.objects[tid.toObjId]? with
  | none =>
    rw [h2] at hk
    cases h1 : st.objects[tid.toObjId]? with
    | none => rfl
    | some _ => rw [h1] at hk; cases hk
  | some o' =>
    obtain ⟨o, h1, e⟩ := hA.some_iff _ o' h2
    rw [h1]
    cases hH : o'.holdsTaint with
    | false => rw [KernelObject.eq_of_eraseTaint_eq hH e]
    | true =>
      cases o' with
      | tcb x =>
        obtain ⟨y, rfl, ex⟩ := KernelObject.eraseTaint_eq_tcb e
        show some (p x) = some (p y)
        rw [← hp x, ex, hp y]
      | notification n =>
        obtain ⟨m, rfl, -⟩ := KernelObject.eraseTaint_eq_notification e
        rfl
      | _ => simp [KernelObject.holdsTaint] at hH

/-- A step that preserves the object table preserves every SchedContext read. -/
theorem getSchedContext?_frame {st st' : SystemState} (h : st'.objects = st.objects)
    (scId : SeLe4n.SchedContextId) :
    st'.getSchedContext? scId = st.getSchedContext? scId :=
  getSchedContext?_congr_at (by rw [h])

/-- A step that preserves the object table preserves every Reply read. -/
theorem getReply?_frame {st st' : SystemState} (h : st'.objects = st.objects)
    (rid : SeLe4n.ReplyId) : st'.getReply? rid = st.getReply? rid :=
  getReply?_congr_at (by rw [h])

/-- A step that preserves the object table preserves every Endpoint read. -/
theorem getEndpoint?_frame {st st' : SystemState} (h : st'.objects = st.objects)
    (id : SeLe4n.ObjId) : st'.getEndpoint? id = st.getEndpoint? id := by
  unfold getEndpoint?; rw [h]

/-- A step that preserves the object table preserves every Notification read. -/
theorem getNotification?_frame {st st' : SystemState} (h : st'.objects = st.objects)
    (id : SeLe4n.ObjId) : st'.getNotification? id = st.getNotification? id := by
  unfold getNotification?; rw [h]

/-- A step that preserves the object table preserves every Untyped read. -/
theorem getUntyped?_frame {st st' : SystemState} (h : st'.objects = st.objects)
    (id : SeLe4n.ObjId) : st'.getUntyped? id = st.getUntyped? id := by
  unfold getUntyped?; rw [h]

/-- A step that preserves the object table preserves every CNode read. -/
theorem getCNode?_frame {st st' : SystemState} (h : st'.objects = st.objects)
    (id : SeLe4n.ObjId) : st'.getCNode? id = st.getCNode? id := by
  unfold getCNode?; rw [h]

/-- A step that preserves the object table preserves every VSpace-root read. -/
theorem getVSpaceRoot?_frame {st st' : SystemState} (h : st'.objects = st.objects)
    (id : SeLe4n.ObjId) : st'.getVSpaceRoot? id = st.getVSpaceRoot? id := by
  unfold getVSpaceRoot?; rw [h]

/-- A step that preserves the object table preserves every frame read. -/
theorem getFrame?_frame {st st' : SystemState} (h : st'.objects = st.objects)
    (id : SeLe4n.ObjId) : st'.getFrame? id = st.getFrame? id := by
  unfold getFrame?; rw [h]

/-- A step that preserves the object table preserves every kind-agnostic read. -/
theorem getObject?_frame {st st' : SystemState} (h : st'.objects = st.objects)
    (id : SeLe4n.ObjId) : st'.getObject? id = st.getObject? id := by
  unfold getObject?; rw [h]

/-- A step that preserves the object table preserves every object-type read. -/
theorem getObjectType?_frame {st st' : SystemState} (h : st'.objects = st.objects)
    (id : SeLe4n.ObjId) : st'.getObjectType? id = st.getObjectType? id := by
  unfold getObjectType?; rw [h]

-- ============================================================================
-- WS-AL AL2-B (cascades AK7-F): kind-discrimination sanity lemmas.
--
-- Each lemma witnesses the property that if the stored object at `id`
-- is a specific variant, every *other* typed helper returns `none` on
-- the same id. These are the foundation for AL6's `storeObjectKindChecked`
-- kind-guard and its composition into `crossSubsystemInvariant`.
-- Proofs are single-line `simp` on the helper definition + the stored-
-- object witness (mechanical by `rfl` after unfolding).
-- ============================================================================

/-- AL2-B: If the store holds a SchedContext at `tid.toObjId`, the typed
TCB helper returns `none`. -/
theorem getTcb?_none_of_schedContext (st : SystemState) (tid : SeLe4n.ThreadId)
    (sc : SeLe4n.Kernel.SchedContext)
    (h : st.objects[tid.toObjId]? = some (.schedContext sc)) :
    st.getTcb? tid = none := by
  simp [getTcb?, h]

/-- AL2-B: If the store holds an Endpoint at `tid.toObjId`, the typed
TCB helper returns `none`. -/
theorem getTcb?_none_of_endpoint (st : SystemState) (tid : SeLe4n.ThreadId)
    (ep : Endpoint)
    (h : st.objects[tid.toObjId]? = some (.endpoint ep)) :
    st.getTcb? tid = none := by
  simp [getTcb?, h]

/-- AL2-B (audit remediation): If the store holds a Notification at
`tid.toObjId`, the typed TCB helper returns `none`. -/
theorem getTcb?_none_of_notification (st : SystemState) (tid : SeLe4n.ThreadId)
    (n : Notification) (h : st.objects[tid.toObjId]? = some (.notification n)) :
    st.getTcb? tid = none := by
  simp [getTcb?, h]

/-- AL2-B (audit remediation): If the store holds a CNode at
`tid.toObjId`, the typed TCB helper returns `none`. -/
theorem getTcb?_none_of_cnode (st : SystemState) (tid : SeLe4n.ThreadId)
    (cn : CNode) (h : st.objects[tid.toObjId]? = some (.cnode cn)) :
    st.getTcb? tid = none := by
  simp [getTcb?, h]

/-- AL2-B (audit remediation): If the store holds a VSpaceRoot at
`tid.toObjId`, the typed TCB helper returns `none`. -/
theorem getTcb?_none_of_vspaceRoot (st : SystemState) (tid : SeLe4n.ThreadId)
    (vr : VSpaceRoot) (h : st.objects[tid.toObjId]? = some (.vspaceRoot vr)) :
    st.getTcb? tid = none := by
  simp [getTcb?, h]

/-- AL2-B (audit remediation): If the store holds an UntypedObject at
`tid.toObjId`, the typed TCB helper returns `none`. -/
theorem getTcb?_none_of_untyped (st : SystemState) (tid : SeLe4n.ThreadId)
    (ut : UntypedObject) (h : st.objects[tid.toObjId]? = some (.untyped ut)) :
    st.getTcb? tid = none := by
  simp [getTcb?, h]

/-- AL2-B (audit remediation): If the store is empty at `tid.toObjId`,
the typed TCB helper returns `none`. -/
theorem getTcb?_none_of_absent (st : SystemState) (tid : SeLe4n.ThreadId)
    (h : st.objects[tid.toObjId]? = none) :
    st.getTcb? tid = none := by
  simp [getTcb?, h]

-- ============================================================================
-- WS-AL AL2-B (cascades AK7-F): kind-discrimination sanity lemmas.
--
-- Each lemma witnesses the property that if the stored object at `id`
-- is a specific variant, every *other* typed helper returns `none` on
-- the same id. These are the foundation for AL6's `storeObjectKindChecked`
-- kind-guard and its composition into `crossSubsystemInvariant`.
-- Proofs are single-line `simp` on the helper definition + the stored-
-- object witness (mechanical by `rfl` after unfolding).
-- ============================================================================

/-- AL2-B: If the store holds a TCB at `scId.toObjId`, the typed
SchedContext helper returns `none`. -/
theorem getSchedContext?_none_of_tcb (st : SystemState) (scId : SeLe4n.SchedContextId)
    (t : TCB)
    (h : st.objects[scId.toObjId]? = some (.tcb t)) :
    st.getSchedContext? scId = none := by
  simp [getSchedContext?, h]

/-- AL2-B: If the store holds a TCB at `id`, the typed Endpoint helper
returns `none`. -/
theorem getEndpoint?_none_of_tcb (st : SystemState) (id : SeLe4n.ObjId)
    (t : TCB) (h : st.objects[id]? = some (.tcb t)) :
    st.getEndpoint? id = none := by
  simp [getEndpoint?, h]

/-- AL2-B: If the store holds a TCB at `id`, the typed Notification
helper returns `none`. -/
theorem getNotification?_none_of_tcb (st : SystemState) (id : SeLe4n.ObjId)
    (t : TCB) (h : st.objects[id]? = some (.tcb t)) :
    st.getNotification? id = none := by
  simp [getNotification?, h]

/-- AL2-B: If the store holds a TCB at `id`, the typed Untyped helper
returns `none`. -/
theorem getUntyped?_none_of_tcb (st : SystemState) (id : SeLe4n.ObjId)
    (t : TCB) (h : st.objects[id]? = some (.tcb t)) :
    st.getUntyped? id = none := by
  simp [getUntyped?, h]

/-- AL2-B: Unfolding lemma — `getTcb?` returns `some t` iff the store
holds exactly `KernelObject.tcb t` at `tid.toObjId`. -/
theorem getTcb?_eq_some_iff (st : SystemState) (tid : SeLe4n.ThreadId) (t : TCB) :
    st.getTcb? tid = some t ↔ st.objects[tid.toObjId]? = some (.tcb t) := by
  unfold getTcb?
  split
  · rename_i t' heq; constructor
    · intro h; cases h; exact heq
    · intro h; rw [h] at heq; cases heq; rfl
  · rename_i hne; constructor
    · intro h; cases h
    · intro h; exact absurd h (fun h' => hne _ (by rw [h']))

/-- AL2-B: Unfolding lemma — `getSchedContext?` returns `some sc` iff
the store holds exactly `KernelObject.schedContext sc` at
`scId.toObjId`. -/
theorem getSchedContext?_eq_some_iff (st : SystemState) (scId : SeLe4n.SchedContextId)
    (sc : SeLe4n.Kernel.SchedContext) :
    st.getSchedContext? scId = some sc ↔
      st.objects[scId.toObjId]? = some (.schedContext sc) := by
  unfold getSchedContext?
  split
  · rename_i sc' heq; constructor
    · intro h; cases h; exact heq
    · intro h; rw [h] at heq; cases heq; rfl
  · rename_i hne; constructor
    · intro h; cases h
    · intro h; exact absurd h (fun h' => hne _ (by rw [h']))

/-- WS-SM SM6.D: Unfolding lemma — `getReply?` returns `some r` iff the store
holds exactly `KernelObject.reply r` at `replyId.toObjId`. -/
theorem getReply?_eq_some_iff (st : SystemState) (replyId : SeLe4n.ReplyId)
    (r : SeLe4n.Kernel.Reply) :
    st.getReply? replyId = some r ↔
      st.objects[replyId.toObjId]? = some (.reply r) := by
  unfold getReply?
  split
  · rename_i r' heq; constructor
    · intro h; cases h; exact heq
    · intro h; rw [h] at heq; cases heq; rfl
  · rename_i hne; constructor
    · intro h; cases h
    · intro h; exact absurd h (fun h' => hne _ (by rw [h']))

/-- **`v0.35.166`: the bridge from a *kind biconditional* to the typed reading.**

Nearly every step frame in this tree is proved from a biconditional over
`objects[·]?` at one kind — "this step holds a `.schedContext sc` at `k` iff the
pre-state did" — because that is the shape the store's own frame lemmas produce.
The predicate a consumer reads, though, is `getSchedContext?`, and `getSchedContext?`
is *determined* by which `.schedContext` the store holds at the key.  So the two
are one fact and this is the crossing.

It lives here, beside `getSchedContext?_eq_some_iff` — the accessor's own
unfolding lemma, which is the whole of its proof — rather than in whichever
invariant module first needed it: it is a fact about the accessor, and the
cancellation path, the destroy path and the reservation frames all ask it.
(WS-RR RR8.11 wrote it `private` in `IPC/Invariant/CancellationBundle.lean`,
which is downstream of the destroy path; `v0.35.166` moved it here so the
retype's own reservation theorems could be stated at all.) -/
theorem getSchedContext?_eq_of_kind_iff {sa sb : SystemState}
    {scId : SeLe4n.SchedContextId}
    (h : ∀ sc : SeLe4n.Kernel.SchedContext,
      sb.objects[scId.toObjId]? = some (.schedContext sc) ↔
      sa.objects[scId.toObjId]? = some (.schedContext sc)) :
    sb.getSchedContext? scId = sa.getSchedContext? scId := by
  cases hA : sa.getSchedContext? scId with
  | none =>
    cases hB : sb.getSchedContext? scId with
    | none => rfl
    | some sc =>
      exact absurd
        ((getSchedContext?_eq_some_iff sa scId sc).mpr
          ((h sc).mp ((getSchedContext?_eq_some_iff sb scId sc).mp hB)))
        (by rw [hA]; simp)
  | some sc =>
    rw [(getSchedContext?_eq_some_iff sb scId sc).mpr
      ((h sc).mpr ((getSchedContext?_eq_some_iff sa scId sc).mp hA))]

/-- **`v0.35.166`: the shape every TCB-field frame in this tree is proved in.**

A step whose TCB readings refine forward with `f` preserved, and whose post-state
TCBs all have pre-state TCBs at the same key, frames `f` at that key.  The `none`
case of the backward direction is the statement that the step *materialises* no
thread where none was, which is why it is needed at all: a forward refinement
alone leaves the post-state free to invent one.

Beside `getTcb?_eq_some_iff` for the reason the bridge above is beside its own
accessor's: it is a fact about `getTcb?` and one TCB field, and it has askers on
the cancellation path, on the destroy path and in the reservation frames.
(WS-RR RR8.11 wrote it `private` in `IPC/Invariant/CancellationBundle.lean`;
moved here at `v0.35.166`.)

**`v0.35.183` (register row 63): the field is a PARAMETER.**  It was written for
`cpuAffinity`, whose consumer is `determineTargetCore_congr`, and the bridge has
nothing to do with which field is read — *a field is not the relation*, and the
version that fixes one is a bridge the next conjunct cannot use.  Register row 63
needs exactly this shape for `TCB.schedContextBinding`, which
`schedContextBindingConsistent_transfer` consumes, so the fix is to take `f`
rather than to write a second bridge beside this one. -/
theorem map_tcbField_eq_of_refines {α : Type} (f : TCB → α)
    {sa sb : SystemState} {x : SeLe4n.ThreadId}
    (hFwd : ∀ t0, sa.getTcb? x = some t0 →
      ∃ t', sb.getTcb? x = some t' ∧ f t' = f t0)
    (hBwd : ∀ t', sb.getTcb? x = some t' → ∃ t0, sa.getTcb? x = some t0) :
    (sb.getTcb? x).map f = (sa.getTcb? x).map f := by
  cases hA : sa.getTcb? x with
  | none =>
    cases hB : sb.getTcb? x with
    | none => rfl
    | some t' =>
      obtain ⟨t0, h0⟩ := hBwd t' hB
      rw [hA] at h0
      exact absurd h0 (by simp)
  | some t0 =>
    obtain ⟨t', hB, hField⟩ := hFwd t0 hA
    rw [hB]
    simp [hField]

/-- WS-SM SM6.D: link a Reply object to the caller about to block on it
(sets `reply.caller`).  Fails closed with `.replyCapInvalid` if the reply is
absent or already in use (`caller ≠ none`) — an in-use reply cannot be
re-linked, the structural half of reply caps' single-use semantics.  Pure
prep (Phase B): wired into the `Call` path in Phase C.

**WS-OD OD5.1 / `v0.35.4`** (plan §3.4, the confused deputy): the barrier is
`Reply.isFree` — no caller **and no reply-stack link in either direction** — and
it is the one spelling of "this Reply may be linked" that `replyStashValid`, the
retype guard and the boot check read too.  A Reply that still carries a link is
a live frame of some scheduling context's reply stack; re-linking it would make
the pop that later reaches that frame read the **new** caller and hand the
original thread's scheduling context to an unrelated thread, in another domain,
driven by object reuse.

Since `v0.35.4` the stack is doubly linked (seL4's `replyPrev` / `replyNext`), a
cancelled caller's frame is taken off its stack in `O(1)` by the splice, and a
consumed frame leaves the structure as it is consumed (`Reply.consumed`) — so
under `donationChainWellFormed` a Reply with no caller carries no link and this
barrier reduces to the single-use one.  It stays a conjunction because that is
the fail-closed shape: a stale link is refused rather than trusted.

Inert wherever no Reply is linked -- which was every state the tree reached
before OD4.1 (`v0.35.2`), and is every state below the first donating `Call` now
-- and inert on a *live* frame too, because a live frame's donor still holds it
and the `caller ≠ none` barrier already refuses that one. -/
def linkReply (rid : SeLe4n.ReplyId) (caller : SeLe4n.ThreadId) : Kernel Unit :=
  fun st =>
    match st.getReply? rid with
    | some r =>
        if r.isFree then
          storeObject rid.toObjId (.reply { r with callerCode := SeLe4n.ThreadId.optCode (some caller) }) st
        else .error .replyCapInvalid
    | none => .error .replyCapInvalid

/-- WS-SM SM6.D: consume a Reply object's linkage (clears `reply.caller`).  A
delivered reply is consumed so a replay finds `caller = none` and fails closed —
the dynamic half of single-use.  No-op if the reply is absent.

**WS-OD (`v0.35.4`)**: the record stored is `Reply.consumed r` — the caller
cleared, and the stack links cleared too unless the frame heads a stack (the
donation pop that follows the reply leg in the same transition takes a head
off).  One store, as before; what changed is the record, so a frame that no pop
will ever reach — the cut frame the splice has already taken out from between its
neighbours — leaves the structure here rather than pinning its object forever.  See `Reply.consumed`. -/
def consumeReply (rid : SeLe4n.ReplyId) : Kernel Unit :=
  fun st =>
    match st.getReply? rid with
    | some r => storeObject rid.toObjId (.reply r.consumed) st
    | none => .ok ((), st)

/-- WS-SM SM6.D: `consumeReply` on a present reply stores its consumed record —
in particular its `caller` is cleared (`Reply.consumed_caller`). -/
theorem consumeReply_getReply?_caller_none (st : SystemState) (rid : SeLe4n.ReplyId)
    (r : SeLe4n.Kernel.Reply) (hObjInv : st.objects.invExt)
    (hGet : st.getReply? rid = some r) :
    ∀ result, consumeReply rid st = .ok ((), result) →
      result.getReply? rid = some r.consumed := by
  intro result hRun
  unfold consumeReply at hRun
  rw [hGet] at hRun
  have hStore := storeObject_inserted_object_lookup st rid.toObjId
    (.reply r.consumed) hObjInv result hRun
  rw [getReply?_eq_some_iff, RHTable_getElem?_eq_get?]
  exact hStore

/-- The consumed record on a Reply carrying no links is the caller clear alone —
the shape every consumer below the first donating `Call` sees. -/
theorem consumeReply_getReply?_caller_none_of_unlinked (st : SystemState)
    (rid : SeLe4n.ReplyId) (r : SeLe4n.Kernel.Reply) (hObjInv : st.objects.invExt)
    (hGet : st.getReply? rid = some r) (hPrev : r.prev = none) (hNext : r.next = none) :
    ∀ result, consumeReply rid st = .ok ((), result) →
      result.getReply? rid = some { r with callerCode := 0 } := by
  intro result hRun
  rw [consumeReply_getReply?_caller_none st rid r hObjInv hGet result hRun,
    SeLe4n.Kernel.Reply.consumed_of_unlinked r hPrev hNext]

/-- WS-SM SM6.D: `linkReply` on a present, free reply sets its `caller`. -/
theorem linkReply_getReply?_caller_some (st : SystemState) (rid : SeLe4n.ReplyId)
    (caller : SeLe4n.ThreadId) (r : SeLe4n.Kernel.Reply)
    (hObjInv : st.objects.invExt)
    (hGet : st.getReply? rid = some r) :
    ∀ result, linkReply rid caller st = .ok ((), result) →
      result.getReply? rid = some { r with callerCode := SeLe4n.ThreadId.optCode (some caller) } := by
  intro result hRun
  unfold linkReply at hRun
  rw [hGet] at hRun
  simp only at hRun
  -- **WS-OD OD5.1 / `v0.35.4`**: the freshening barrier's second half — a Reply
  -- that still carries a stack link is a live frame and is refused — is *derived*
  -- from the link succeeding rather than taken as a hypothesis, so every caller
  -- of this lemma is unchanged.  The guard is discharged, not rewritten:
  -- substituting it into the stored record would change the object this theorem
  -- is about.
  have hIsFree : r.isFree = true := by
    cases hc : r.isFree with
    | true => rfl
    | false => rw [if_neg (by simp [hc])] at hRun; cases hRun
  rw [if_pos hIsFree] at hRun
  have hStore := storeObject_inserted_object_lookup st rid.toObjId
    (.reply { r with callerCode := SeLe4n.ThreadId.optCode (some caller) }) hObjInv result hRun
  rw [getReply?_eq_some_iff, RHTable_getElem?_eq_get?]
  exact hStore

/-- WS-SM SM6.D: `linkReply` fails closed on an already-linked (in-use) reply. -/
theorem linkReply_inUse_error (st : SystemState) (rid : SeLe4n.ReplyId)
    (caller : SeLe4n.ThreadId) (r : SeLe4n.Kernel.Reply)
    (hGet : st.getReply? rid = some r) (hInUse : r.caller ≠ none) :
    linkReply rid caller st = .error .replyCapInvalid := by
  have hNot : r.caller.isNone = false := by
    cases hc : r.caller with
    | none => exact absurd hc hInUse
    | some _ => rfl
  simp [linkReply, hGet, hNot, SeLe4n.Kernel.Reply.isFree]

/-- WS-SM SM6.D (Reply-cap linkage, Call path): establish the bidirectional
TCB↔Reply link that the `Call` syscall creates.  Sets `reply.caller := some
caller` (via `linkReply`, which **fails closed** with `.replyCapInvalid` on an
absent or already-in-use reply — `caller ≠ none`) and the inverse forward link
`caller.replyObject := some rid` on the caller TCB (seL4's `tcb->tcbReply`).
Fails with `.objectNotFound` if the caller TCB is absent.  Composed after
`endpointCall` by the `.call` dispatch (Phase C-wire); the `replyCallerLinkage`
invariant (Phase D) reads exactly this pair of links.  Standalone prep —
unreferenced by any live path this slice, so the trace fixture is unchanged. -/
def linkCallerReply (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) : Kernel Unit :=
  fun st =>
    match linkReply rid caller st with
    | .error e => .error e
    | .ok ((), st1) =>
        match st1.getTcb? caller with
        | none => .error .objectNotFound
        | some tcb =>
            -- WS-SM SM6.D (PR #822): caller-side single-use — a caller already
            -- holding a reply object must not be re-linked, else the old Reply is
            -- orphaned with a stale `caller` (a later reply cap could resolve to
            -- this caller, and `consumeCallerReply` would clear the newer link).
            -- Fail closed unless `replyObject` is `none`.
            if tcb.replyObject.isNone then
              storeObject caller.toObjId (.tcb { tcb with replyObjectCode := SeLe4n.ReplyId.optCode (some rid) }) st1
            else .error .replyCapInvalid

/-- WS-SM SM6.D (Reply-cap linkage, Reply path): tear down the TCB↔Reply link
when a reply is delivered/consumed.  Clears `reply.caller := none` (via
`consumeReply` — the single-use barrier, so a replay finds `caller = none` and
fails closed) and the inverse `caller.replyObject := none` on the
(now-unblocked) caller TCB.  No-op on the TCB leg if the caller is absent
(the link is then already moot).  Composed by the reply transitions
(Phase C-wire).  Standalone prep — unreferenced this slice, trace unchanged. -/
def consumeCallerReply (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) : Kernel Unit :=
  fun st =>
    match consumeReply rid st with
    | .error e => .error e
    | .ok ((), st1) =>
        match st1.getTcb? caller with
        | none => .ok ((), st1)
        | some tcb =>
            storeObject caller.toObjId (.tcb { tcb with replyObjectCode := 0 }) st1

/-- WS-SM SM6.D (#7.3 fold, server-first Call linkage): link a freshly-dequeued
`Call` caller (now `.blockedOnReply`) to the Reply object the rendezvous `server`
stashed on its earlier server-first `Recv` (`server.pendingReceiveReply`), and clear
that stash (one-shot).  Composed **inside** `endpointCall` / `endpointCallOnCore`'s
server-waiting rendezvous (atomic with the blocking transition), replacing the former
separate `linkServerFirstCaller` dispatch step.  Fails closed `.replyCapInvalid` when
the server provided no reply object (a plain `Recv` cannot answer a `Call`); the
caller-side single-use barrier in `linkCallerReply` rejects an already-linked caller.
Reads the server explicitly (the dequeued thread) rather than re-deriving it from the
caller's `blockedOnReply` payload. -/
def linkServerStashedReply (caller server : SeLe4n.ThreadId) : Kernel Unit :=
  fun st =>
    match (st.getTcb? server).bind (·.pendingReceiveReply) with
    | none => .error .replyCapInvalid
    | some rid =>
        match linkCallerReply caller rid st with
        | .error e => .error e
        | .ok ((), st1) =>
            match st1.getTcb? server with
            | none => .ok ((), st1)
            | some sTcb =>
                storeObject server.toObjId (.tcb { sTcb with pendingReceiveReplyCode := 0 }) st1

/-- WS-SM SM6.D (PR #822 review): does any TCB stash `rid` in its
`pendingReceiveReply` (a *server-first* receive that is waiting to hand this Reply
object to its next `Call`)?  Such a Reply is "in use" even though its `caller` is
still `none` — retyping/deleting it would leave the waiting server pointing at a
removed Reply, so the next `Call` rendezvous rolls back and the server cannot
accept Call IPC.  Used by `lifecyclePreRetypeCleanup` (retype rejection) and by
`replyStashValid` / `resolveRecvReplyId` (stash admission).

PR #822 review: a stash reserves the Reply only while the server is STILL blocked
on its server-first receive, awaiting the next `Call` to link.  The moment the
server is woken by anything *other* than that Call — a bound notification, a `Send`
rendezvous, a cancellation — its receive is over and the Reply is free, even if the
now-`.ready` TCB's `pendingReceiveReply` field has not yet been scrubbed.  (A server
woken *by* its Call is covered by `reply.caller`, set in the same atomic
transition.)  Tying "stashed" to `.blockedOnReceive` makes the predicate robust to
any wake path that does not eager-clear the stash, so a ready server never keeps the
Reply permanently in use.  (Model-level object-store query; lives here — alongside
`getReply?` and the reply-link helpers — so the `endpointReceiveDual` primitive can
reject an already-stashed `rid` without an IPC→Lifecycle import cycle.) -/
def replyIsStashed (st : SystemState) (rid : SeLe4n.ReplyId) : Bool :=
  st.objects.fold (init := false) fun acc _oid obj =>
    acc || match obj with
      | .tcb t =>
          match t.ipcState with
          | .blockedOnReceive _ => t.pendingReceiveReply == some rid
          | _ => false
      | _ => false

/-- **Whether the thread a reply records as its stasher still stashes it**
(`Reply.stasherCode`, seL4-MCS's `reply->replyTCB` for a `BlockedOnReceive`
thread): the named thread is blocked receiving (`ipcStateCode = 1`) with this
reply as its stash.  One field read and one TCB read, re-checked because the
record is cleared lazily; under `pendingReceiveReplyWellFormed`'s record clause
it is exactly `replyIsStashed` (`replyStashedAt_eq_replyIsStashed`). -/
@[inline] def replyStashedAt (st : SystemState) (rid : SeLe4n.ReplyId) (r : SeLe4n.Kernel.Reply) : Bool :=
  match r.stasherCode with
  | 0 => false
  | k + 1 =>
    match st.getTcb? ⟨k⟩ with
    | some t => t.ipcStateCode == 1 && t.pendingReceiveReplyCode == rid.val + 1
    | none => false

/-- **The reply at `rid` records `receiver` as its stasher** — the write a stash
makes beside the receiver's own (`receiveIPC`'s `reply->replyTCB = thread`); the
identity when `replyCode` names no reply (`0`, a receive stashing none) or no
Reply is stored there. -/
noncomputable def recordReplyStasher (st : SystemState) (replyCode : Nat) (receiver : SeLe4n.ThreadId) :
    SystemState :=
  match replyCode with
  | 0 => st
  | k + 1 =>
    match st.getReply? ⟨k⟩ with
    | some r =>
      match storeObject (⟨k⟩ : SeLe4n.ReplyId).toObjId
          (.reply { r with stasherCode := receiver.val + 1 }) st with
      | .ok ((), st') => st'
      | .error _ => st
    | none => st

/-- **What `recordReplyStasher` does**: nothing, or the store of the Reply it
names with that one word set. -/
theorem recordReplyStasher_eq_or (st : SystemState) (code : Nat) (recv : SeLe4n.ThreadId) :
    st.recordReplyStasher code recv = st ∨
    ∃ (rid : SeLe4n.ReplyId) (r : SeLe4n.Kernel.Reply), code = rid.val + 1 ∧
      st.objects[rid.toObjId]? = some (.reply r) ∧
      storeObject rid.toObjId (.reply { r with stasherCode := recv.val + 1 }) st =
        .ok ((), st.recordReplyStasher code recv) := by
  unfold recordReplyStasher
  rcases code with _ | k
  · exact Or.inl rfl
  · dsimp only
    split
    · next r hR =>
      refine Or.inr ⟨⟨k⟩, r, rfl, (getReply?_eq_some_iff _ _ _).mp hR, ?_⟩
      cases h : storeObject (⟨k⟩ : SeLe4n.ReplyId).toObjId
          (.reply { r with stasherCode := recv.val + 1 }) st with
      | error e => unfold storeObject at h; cases h
      | ok p => obtain ⟨⟨⟩, st'⟩ := p; rfl
    · exact Or.inl rfl

/-- On a present Reply the record is that Reply's store. -/
theorem recordReplyStasher_of_reply (st : SystemState) (rid : SeLe4n.ReplyId)
    (recv : SeLe4n.ThreadId) {r : SeLe4n.Kernel.Reply}
    (hR : st.objects[rid.toObjId]? = some (.reply r)) :
    storeObject rid.toObjId (.reply { r with stasherCode := recv.val + 1 }) st =
      .ok ((), st.recordReplyStasher (rid.val + 1) recv) := by
  unfold recordReplyStasher
  dsimp only
  rw [show (⟨rid.val⟩ : SeLe4n.ReplyId) = rid from rfl, (getReply?_eq_some_iff _ _ _).mpr hR]
  dsimp only
  cases h : storeObject rid.toObjId (.reply { r with stasherCode := recv.val + 1 }) st with
  | error e => unfold storeObject at h; cases h
  | ok p => obtain ⟨⟨⟩, st'⟩ := p; rfl

/-- …so the Reply then names its stasher. -/
theorem recordReplyStasher_recorded (st : SystemState) (rid : SeLe4n.ReplyId)
    (recv : SeLe4n.ThreadId) (hObjInv : st.objects.invExt) {r : SeLe4n.Kernel.Reply}
    (hR : st.objects[rid.toObjId]? = some (.reply r)) :
    (st.recordReplyStasher (rid.val + 1) recv).objects[rid.toObjId]? =
      some (.reply { r with stasherCode := recv.val + 1 }) :=
  storeObject_objects_eq st _ _ _ hObjInv (recordReplyStasher_of_reply st rid recv hR)

/-- The record writes no TCB: every thread reads the same. -/
theorem recordReplyStasher_getTcb? (st : SystemState) (code : Nat) (recv : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt) (tid : SeLe4n.ThreadId) :
    (st.recordReplyStasher code recv).getTcb? tid = st.getTcb? tid := by
  rcases recordReplyStasher_eq_or st code recv with h | ⟨rid, r, _, hR, hS⟩
  · rw [h]
  · unfold getTcb?
    by_cases hEq : tid.toObjId = rid.toObjId
    · rw [hEq, storeObject_objects_eq st _ _ _ hObjInv hS, hR]
    · rw [storeObject_objects_ne st _ _ _ _ hEq hObjInv hS]

theorem recordReplyStasher_objects_invExt (st : SystemState) (code : Nat) (recv : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt) : (st.recordReplyStasher code recv).objects.invExt := by
  rcases recordReplyStasher_eq_or st code recv with h | ⟨rid, r, _, _, hS⟩
  · rw [h]; exact hObjInv
  · exact storeObject_preserves_objects_invExt st _ _ _ hObjInv hS

/-- …and every object that is no Reply stays where it is. -/
theorem recordReplyStasher_getElem?_of_not_reply (st : SystemState) (code : Nat)
    (recv : SeLe4n.ThreadId) (hObjInv : st.objects.invExt) {x : SeLe4n.ObjId}
    (hX : ∀ r, st.objects[x]? ≠ some (.reply r)) :
    (st.recordReplyStasher code recv).objects[x]? = st.objects[x]? := by
  rcases recordReplyStasher_eq_or st code recv with h | ⟨rid, r, _, hR, hS⟩
  · rw [h]
  · have hNe : x ≠ rid.toObjId := fun e => hX r (e ▸ hR)
    exact storeObject_objects_ne st _ _ _ _ hNe hObjInv hS

/-- A thread's object is the same object across the record. -/
theorem recordReplyStasher_getElem?_tcb_iff (st : SystemState) (code : Nat)
    (recv : SeLe4n.ThreadId) (hObjInv : st.objects.invExt) {x : SeLe4n.ObjId} {t : TCB} :
    (st.recordReplyStasher code recv).objects[x]? = some (.tcb t) ↔
      st.objects[x]? = some (.tcb t) := by
  rcases recordReplyStasher_eq_or st code recv with h | ⟨rid, r, _, hR, hS⟩
  · rw [h]
  · by_cases hEq : x = rid.toObjId
    · subst hEq
      rw [storeObject_objects_eq st _ _ _ hObjInv hS, hR]
      constructor <;> intro h <;> cases h
    · rw [storeObject_objects_ne st _ _ _ _ hEq hObjInv hS]

/-- …and so does every object that is no Reply, read in either direction. -/
theorem recordReplyStasher_getElem?_nonReply_iff (st : SystemState) (code : Nat)
    (recv : SeLe4n.ThreadId) (hObjInv : st.objects.invExt) {x : SeLe4n.ObjId} {o : KernelObject}
    (ho : ∀ r, o ≠ .reply r) :
    (st.recordReplyStasher code recv).objects[x]? = some o ↔ st.objects[x]? = some o := by
  rcases recordReplyStasher_eq_or st code recv with h | ⟨rid, r, _, hR, hS⟩
  · rw [h]
  · by_cases hEq : x = rid.toObjId
    · subst hEq
      rw [storeObject_objects_eq st _ _ _ hObjInv hS, hR]
      constructor <;> intro h <;> (cases h; exact absurd rfl (ho _))
    · rw [storeObject_objects_ne st _ _ _ _ hEq hObjInv hS]

/-- The record moves a Reply's `stasherCode` and nothing else of it. -/
theorem recordReplyStasher_getElem?_reply (st : SystemState) (code : Nat)
    (recv : SeLe4n.ThreadId) (hObjInv : st.objects.invExt) {x : SeLe4n.ObjId}
    {r' : SeLe4n.Kernel.Reply} (h : (st.recordReplyStasher code recv).objects[x]? = some (.reply r')) :
    ∃ r, st.objects[x]? = some (.reply r) ∧ ∃ k, r' = { r with stasherCode := k } := by
  rcases recordReplyStasher_eq_or st code recv with e | ⟨rid, r, _, hR, hS⟩
  · rw [e] at h; exact ⟨r', h, r'.stasherCode, rfl⟩
  · by_cases hEq : x = rid.toObjId
    · subst hEq
      rw [storeObject_objects_eq st _ _ _ hObjInv hS] at h
      cases h; exact ⟨r, hR, _, rfl⟩
    · rw [storeObject_objects_ne st _ _ _ _ hEq hObjInv hS] at h
      exact ⟨r', h, r'.stasherCode, rfl⟩

/-- …and every Reply stays a Reply, its other fields kept. -/
theorem recordReplyStasher_getElem?_reply_fwd (st : SystemState) (code : Nat)
    (recv : SeLe4n.ThreadId) (hObjInv : st.objects.invExt) {x : SeLe4n.ObjId}
    {r : SeLe4n.Kernel.Reply} (h : st.objects[x]? = some (.reply r)) :
    ∃ k, (st.recordReplyStasher code recv).objects[x]? = some (.reply { r with stasherCode := k }) := by
  rcases recordReplyStasher_eq_or st code recv with e | ⟨rid, r0, _, hR, hS⟩
  · rw [e]; exact ⟨r.stasherCode, by rw [h]⟩
  · by_cases hEq : x = rid.toObjId
    · subst hEq
      rw [h] at hR; cases hR
      exact ⟨_, storeObject_objects_eq st _ _ _ hObjInv hS⟩
    · rw [storeObject_objects_ne st _ _ _ _ hEq hObjInv hS]
      exact ⟨r.stasherCode, by rw [h]⟩

/-- Naming no Reply, the record is the identity. -/
theorem recordReplyStasher_of_not_reply (st : SystemState) (k : Nat) (recv : SeLe4n.ThreadId)
    (h : ∀ r, st.objects[(⟨k⟩ : SeLe4n.ReplyId).toObjId]? ≠ some (.reply r)) :
    st.recordReplyStasher (k + 1) recv = st := by
  unfold recordReplyStasher
  dsimp only
  split
  · next r hR => exact absurd ((getReply?_eq_some_iff _ _ _).mp hR) (h r)
  · rfl

/-- The record writes no SchedContext: every context reads the same. -/
theorem recordReplyStasher_getSchedContext? (st : SystemState) (code : Nat)
    (recv : SeLe4n.ThreadId) (hObjInv : st.objects.invExt) (scId : SeLe4n.SchedContextId) :
    (st.recordReplyStasher code recv).getSchedContext? scId = st.getSchedContext? scId := by
  rcases recordReplyStasher_eq_or st code recv with h | ⟨rid, r, _, hR, hS⟩
  · rw [h]
  · unfold getSchedContext?
    by_cases hEq : scId.toObjId = rid.toObjId
    · rw [hEq, storeObject_objects_eq st _ _ _ hObjInv hS, hR]
    · rw [storeObject_objects_ne st _ _ _ _ hEq hObjInv hS]

theorem recordReplyStasher_scheduler (st : SystemState) (code : Nat) (recv : SeLe4n.ThreadId) :
    (st.recordReplyStasher code recv).scheduler = st.scheduler := by
  rcases recordReplyStasher_eq_or st code recv with h | ⟨rid, r, _, _, hS⟩
  · rw [h]
  · exact storeObject_scheduler_eq st _ _ _ hS

/-- WS-SM SM6.D (PR #827 review #6): is a server-supplied reply object valid to
*stash* on a blocked receiver?  A plain receive (`none`) clears any stale stash and
is always valid; `some rid` is valid iff the Reply is **present**, **free**
(`caller = none`), and **not already stashed** by another blocked receiver — exactly
`replyIdEstablishFresh` in Bool form (under `pendingReceiveReplyWellFormed`, where
every stasher is `.blockedOnReceive`, `!replyIsStashed` coincides with the
∀-over-all-TCBs unstashed clause).  Mirrors the API-side `resolveRecvReplyId` check
so the `endpointReceiveDual` / `endpointReceiveDualOnCore` primitives **structurally
reject** an absent / in-use / already-stashed `rid` rather than stranding a
`.blockedOnReceive` receiver whose stash violates `pendingReceiveReplyWellFormed`
(which a later `Call` would then fail closed on).

**WS-OD (`v0.35.4`)**: the stash admission reads `Reply.isFree`, the same
barrier `linkReply` applies at the rendezvous.  Before, it checked `caller` alone,
so a server's `Recv` could stash a Reply that still carried a stack link and its
next `Call` then failed `.replyCapInvalid` at the rendezvous — with the server
left blocked on a stash nothing could link.  One question, one answer. -/
def replyStashValid (st : SystemState) (replyId : Option SeLe4n.ReplyId) : Bool :=
  match replyId with
  | none => true
  | some rid =>
      match st.getReply? rid with
      | some r => r.isFree && !st.replyStashedAt rid r
      | none => false

/-- WS-SM SM6.D: `linkCallerReply` fails closed (`.replyCapInvalid`) on an
already-linked (in-use) reply — it never touches the caller TCB.  Inherits
`linkReply`'s single-use barrier: a second `Call` cannot re-bind a reply that
already has a `caller`, so a reply capability authorizes at most one
outstanding caller at a time. -/
theorem linkCallerReply_inUse_error (st : SystemState) (rid : SeLe4n.ReplyId)
    (caller : SeLe4n.ThreadId) (r : SeLe4n.Kernel.Reply)
    (hGet : st.getReply? rid = some r) (hInUse : r.caller ≠ none) :
    linkCallerReply caller rid st = .error .replyCapInvalid := by
  unfold linkCallerReply
  rw [linkReply_inUse_error st rid caller r hGet hInUse]

/-- WS-SM SM6.D: `linkReply` preserves the object-store extensional invariant
(its success path is a single `storeObject`). -/
theorem linkReply_preserves_objects_invExt (st st' : SystemState)
    (rid : SeLe4n.ReplyId) (caller : SeLe4n.ThreadId) (hObjInv : st.objects.invExt)
    (hStep : linkReply rid caller st = .ok ((), st')) :
    st'.objects.invExt := by
  unfold linkReply at hStep
  cases hGet : st.getReply? rid with
  | none => rw [hGet] at hStep; simp at hStep
  | some r =>
    simp only [hGet] at hStep
    -- **WS-OD OD5.1 / `v0.35.4`**: the guard is `Reply.isFree`, so the split is on it.
    cases hCond : r.isFree with
    | true =>
      rw [if_pos hCond] at hStep
      exact storeObject_preserves_objects_invExt st st' rid.toObjId _ hObjInv hStep
    | false =>
      rw [if_neg (by simp [hCond])] at hStep
      simp at hStep

/-- WS-SM SM6.D: `consumeReply` preserves the object-store extensional invariant
(no-op when the reply is absent; otherwise a single `storeObject`). -/
theorem consumeReply_preserves_objects_invExt (st st' : SystemState)
    (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hStep : consumeReply rid st = .ok ((), st')) :
    st'.objects.invExt := by
  unfold consumeReply at hStep
  cases hGet : st.getReply? rid with
  | none => rw [hGet] at hStep; cases hStep; exact hObjInv
  | some r =>
    rw [hGet] at hStep
    exact storeObject_preserves_objects_invExt st st' rid.toObjId _ hObjInv hStep

/-- WS-SM SM6.D: a TCB slot and a Reply slot are distinct.  A single object-store
slot holds exactly one `KernelObject`, so if `caller.toObjId` resolves to a TCB
and `rid.toObjId` to a Reply they cannot be the same `ObjId` — the disjointness
that lets the reply-linkage post-conditions frame one store past the other. -/
theorem getTcb?_getReply?_slot_ne (st : SystemState) (caller : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (tcb : TCB) (r : SeLe4n.Kernel.Reply)
    (hT : st.getTcb? caller = some tcb) (hR : st.getReply? rid = some r) :
    caller.toObjId ≠ rid.toObjId := by
  intro hEq
  have hTobj := (getTcb?_eq_some_iff st caller tcb).mp hT
  have hRobj := (getReply?_eq_some_iff st rid r).mp hR
  rw [hEq, hRobj] at hTobj
  simp at hTobj

/-- WS-SM SM6.D: `linkCallerReply` establishes the forward TCB→Reply link —
on success the caller TCB's `replyObject` points at `rid`.  (The final store
of the op writes exactly this field.) -/
theorem linkCallerReply_replyObject_some (st : SystemState) (caller : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt) :
    ∀ result, linkCallerReply caller rid st = .ok ((), result) →
      ∃ tcb', result.getTcb? caller = some tcb' ∧ tcb'.replyObject = some rid := by
  intro result hRun
  unfold linkCallerReply at hRun
  cases hLink : linkReply rid caller st with
  | error e => simp [hLink] at hRun
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hRun
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hRun
    | some tcb =>
      simp only [hT] at hRun
      split at hRun
      · have hInv1 := linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
        have hStore := storeObject_inserted_object_lookup st1 caller.toObjId
          (.tcb { tcb with replyObjectCode := SeLe4n.ReplyId.optCode (some rid) }) hInv1 result hRun
        exact ⟨{ tcb with replyObjectCode := SeLe4n.ReplyId.optCode (some rid) },
          by rw [getTcb?_eq_some_iff, RHTable_getElem?_eq_get?]; exact hStore, rfl⟩
      · simp at hRun

/-- WS-SM SM6.D (PR #822 review): `linkCallerReply` preserves the caller's IPC
state — its final store rewrites only `replyObject`, so a caller blocked on reply
*stays* blocked.  The `replyCallerLinkage` invariant reads this to require a linked
Reply's caller to be `blockedOnReply` (the only state `.reply` can consume). -/
theorem linkCallerReply_caller_ipcState_preserved (st : SystemState) (caller : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (tcbC : TCB) (hObjInv : st.objects.invExt)
    (hPre : st.getTcb? caller = some tcbC) :
    ∀ result tcb', linkCallerReply caller rid st = .ok ((), result) →
      result.getTcb? caller = some tcb' → tcb'.ipcState = tcbC.ipcState := by
  intro result tcb' hRun hPost
  unfold linkCallerReply at hRun
  cases hLink : linkReply rid caller st with
  | error e => simp [hLink] at hRun
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hRun
    have hNe : caller.toObjId ≠ rid.toObjId := by
      cases hGetR : st.getReply? rid with
      | none => unfold linkReply at hLink; rw [hGetR] at hLink; simp at hLink
      | some r0 => exact getTcb?_getReply?_slot_ne st caller rid tcbC r0 hPre hGetR
    have hObjInv1 := linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
    have hFrame : st1.objects[caller.toObjId]? = st.objects[caller.toObjId]? := by
      unfold linkReply at hLink
      cases hGetR : st.getReply? rid with
      | none => rw [hGetR] at hLink; simp at hLink
      | some r0 =>
        simp only [hGetR] at hLink
        split at hLink
        · exact storeObject_objects_ne st st1 rid.toObjId caller.toObjId _ hNe hObjInv hLink
        · simp at hLink
    have hT1 : st1.getTcb? caller = some tcbC := by
      rw [getTcb?_eq_some_iff] at hPre ⊢; rw [hFrame]; exact hPre
    cases hT : st1.getTcb? caller with
    | none => rw [hT1] at hT; cases hT
    | some tcb =>
      have htcb : tcbC = tcb := by rw [hT1] at hT; injection hT
      subst htcb
      simp only [hT] at hRun
      split at hRun
      · have hStore := storeObject_inserted_object_lookup st1 caller.toObjId
          (.tcb { tcbC with replyObjectCode := SeLe4n.ReplyId.optCode (some rid) }) hObjInv1 result hRun
        have hRes : result.getTcb? caller = some { tcbC with replyObjectCode := SeLe4n.ReplyId.optCode (some rid) } := by
          rw [getTcb?_eq_some_iff, RHTable_getElem?_eq_get?]; exact hStore
        rw [hRes] at hPost; injection hPost with hPost; rw [← hPost]
      · simp at hRun

/-- WS-SM SM6.D: `consumeCallerReply` tears down the forward TCB→Reply link —
any caller TCB still present after the op has `replyObject = none`.  (The TCB
leg writes exactly this field; the no-op leg leaves no TCB to observe.) -/
theorem consumeCallerReply_replyObject_none (st : SystemState) (caller : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt) :
    ∀ result tcb', consumeCallerReply caller rid st = .ok ((), result) →
      result.getTcb? caller = some tcb' → tcb'.replyObject = none := by
  intro result tcb' hRun hGetT
  unfold consumeCallerReply at hRun
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hRun
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hRun
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hRun
      subst hRun
      rw [hT] at hGetT; simp at hGetT
    | some tcb =>
      simp only [hT] at hRun
      have hInv1 := consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
      have hStore := storeObject_inserted_object_lookup st1 caller.toObjId
        (.tcb { tcb with replyObjectCode := 0 }) hInv1 result hRun
      have hRes : result.getTcb? caller = some { tcb with replyObjectCode := 0 } := by
        rw [getTcb?_eq_some_iff, RHTable_getElem?_eq_get?]; exact hStore
      rw [hRes] at hGetT; injection hGetT with hEq; rw [← hEq]; rfl

/-- WS-SM SM6.D: `linkCallerReply` establishes the Reply→TCB back-link — on
success the reply's `caller` points at the linking thread.  `linkReply` sets
`reply.caller := some caller`; the subsequent caller-TCB store lands at a slot
distinct from the reply (`getTcb?_getReply?_slot_ne`), so it frames past and the
reply is still observed with `caller = some caller`.  Together with
`linkCallerReply_replyObject_some` this pins both halves of the bidirectional
TCB↔Reply link the Phase-D `replyCallerLinkage` invariant reads. -/
theorem linkCallerReply_getReply?_caller_some (st : SystemState) (caller : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (r : SeLe4n.Kernel.Reply) (hObjInv : st.objects.invExt)
    (hGet : st.getReply? rid = some r) :
    ∀ result, linkCallerReply caller rid st = .ok ((), result) →
      result.getReply? rid = some { r with callerCode := SeLe4n.ThreadId.optCode (some caller) } := by
  intro result hRun
  unfold linkCallerReply at hRun
  cases hLink : linkReply rid caller st with
  | error e => simp [hLink] at hRun
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hRun
    have hR1 : st1.getReply? rid = some { r with callerCode := SeLe4n.ThreadId.optCode (some caller) } :=
      linkReply_getReply?_caller_some st rid caller r hObjInv hGet st1 hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hRun
    | some tcb =>
      simp only [hT] at hRun
      split at hRun
      · have hInv1 : st1.objects.invExt :=
          linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
        have hNe : caller.toObjId ≠ rid.toObjId :=
          getTcb?_getReply?_slot_ne st1 caller rid tcb { r with callerCode := SeLe4n.ThreadId.optCode (some caller) } hT hR1
        have hFrame : result.objects[rid.toObjId]? = st1.objects[rid.toObjId]? :=
          storeObject_objects_ne st1 result caller.toObjId rid.toObjId _ hNe.symm hInv1 hRun
        rw [getReply?_eq_some_iff] at hR1 ⊢
        rw [hFrame]; exact hR1
      · simp at hRun

/-- WS-SM SM6.D: `consumeCallerReply` tears down the Reply→TCB back-link — on a
present reply the reply's `caller` is cleared.  `consumeReply` clears it; the
TCB leg (when the caller is present) stores at a distinct slot
(`getTcb?_getReply?_slot_ne`) and frames past, so the reply is observed with
`caller = none` — the dynamic single-use barrier surfaced as a post-condition. -/
theorem consumeCallerReply_getReply?_caller_none (st : SystemState) (caller : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (r : SeLe4n.Kernel.Reply) (hObjInv : st.objects.invExt)
    (hGet : st.getReply? rid = some r) :
    ∀ result, consumeCallerReply caller rid st = .ok ((), result) →
      result.getReply? rid = some r.consumed := by
  intro result hRun
  unfold consumeCallerReply at hRun
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hRun
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hRun
    have hR1 : st1.getReply? rid = some r.consumed :=
      consumeReply_getReply?_caller_none st rid r hObjInv hGet st1 hCons
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hRun
      subst hRun
      exact hR1
    | some tcb =>
      simp only [hT] at hRun
      have hInv1 : st1.objects.invExt :=
        consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
      have hNe : caller.toObjId ≠ rid.toObjId :=
        getTcb?_getReply?_slot_ne st1 caller rid tcb r.consumed hT hR1
      have hFrame : result.objects[rid.toObjId]? = st1.objects[rid.toObjId]? :=
        storeObject_objects_ne st1 result caller.toObjId rid.toObjId _ hNe.symm hInv1 hRun
      rw [getReply?_eq_some_iff] at hR1 ⊢
      rw [hFrame]; exact hR1

/-- WS-SM SM6.D (PR #827 #3 fold): `consumeReply` is **total** — its only effect
is a plain `storeObject` (which always succeeds) behind a no-op guard. -/
theorem consumeReply_isOk (st : SystemState) (rid : SeLe4n.ReplyId) :
    ∃ st', consumeReply rid st = .ok ((), st') := by
  unfold consumeReply
  cases hGet : st.getReply? rid with
  | none => exact ⟨st, rfl⟩
  | some r => exact ⟨_, rfl⟩

/-- WS-SM SM6.D (PR #827 #3 fold): `consumeCallerReply` is **total** — both legs
are plain `storeObject`s (which always succeed) behind no-op guards.  Folding the
consume into the reply primitives therefore cannot introduce a new failure mode:
the folded transition's error surface is exactly the delivery leg's. -/
theorem consumeCallerReply_isOk (st : SystemState) (caller : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) :
    ∃ st', consumeCallerReply caller rid st = .ok ((), st') := by
  unfold consumeCallerReply
  obtain ⟨st1, hCons⟩ := consumeReply_isOk st rid
  simp only [hCons]
  cases hT : st1.getTcb? caller with
  | none => exact ⟨st1, rfl⟩
  | some tcb => exact ⟨_, rfl⟩

/-- **WS-RR RR8.5: the teardown as a pure, total function — the one state
`consumeCallerReply` leaves.**

The tree carried two spellings of "tear down the caller↔Reply link": this
monadic one on the reply paths, and a pure two-helper one
(`clearTcbReplyObject` then `clearReplyObjectCaller`) on the cancellation path,
which existed only because `cancelIpcBlocking` is a pure composition and could
not run a `Kernel` step.  Two bodies for one question drift, and these two had
already parted on write **order** and on whether the writes went through
`storeObject`'s lifecycle bookkeeping — so the cancellation spelling is deleted
and its teardown is this projection: `consumeReplyLink`
(`Lifecycle/Suspend.lean`) is `st.consumeCallerReplyLink tid rid` under the
victim's own `replyObject`, and every fact proved of the monadic step transfers to
the cancellation path through `consumeCallerReply_eq_link` rather than being
proved a second time.

The `.error` arm is **eliminated, not defaulted**: both legs are `storeObject`s
behind no-op guards (`consumeCallerReply_isOk`), so an "on error, the identity"
fallback here would read as a decision the operation never takes.  The definition
carries the infallibility instead; computationally the arm is unreachable
(`False.elim` erases), so the executable is the `.ok` projection and nothing
else. -/
def consumeCallerReplyLink (st : SystemState) (caller : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) : SystemState :=
  match h : consumeCallerReply caller rid st with
  | .ok ((), st') => st'
  | .error _ =>
      False.elim (by
        obtain ⟨st', hOk⟩ := consumeCallerReply_isOk st caller rid
        rw [hOk] at h
        cases h)

/-- **WS-RR RR8.5: the bridge.**  The monadic teardown *is* `.ok` at the pure
one, so a result stated over `consumeCallerReply caller rid st = .ok ((), st')`
instantiates to the pure spelling with this equation as its step hypothesis —
which is how every `consumeReplyLink_*` theorem on the cancellation path is a
corollary of its reply-path twin. -/
theorem consumeCallerReply_eq_link (st : SystemState) (caller : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) :
    consumeCallerReply caller rid st = .ok ((), st.consumeCallerReplyLink caller rid) := by
  unfold consumeCallerReplyLink
  split
  · next _ h => exact h
  · next _ h =>
    exfalso
    obtain ⟨st', hOk⟩ := consumeCallerReply_isOk st caller rid
    rw [hOk] at h
    cases h

/-- **WS-RR RR8.5: the sharp pointwise reading of the consume at a TCB-holding
key other than the caller's** — untouched.  The Reply leg writes a `.reply`
value, whose key can never be one that holds a TCB, and the TCB leg writes the
caller's key alone.  Stated with no `rid`-distinctness hypothesis, because
`ReplyId.toObjId` and `ThreadId.toObjId` are two wrappers over one `ObjId` and a
collision is representable: the distinctness is derived from the store's
contents instead (a key holding a TCB holds no Reply). -/
theorem consumeCallerReply_tcb_other (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hStep : consumeCallerReply caller rid st = .ok ((), st'))
    (k : SeLe4n.ObjId) (t0 : TCB) (hNe : k ≠ caller.toObjId)
    (hPre : st.objects[k]? = some (.tcb t0)) :
    st'.objects[k]? = some (.tcb t0) := by
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have hInv1 : st1.objects.invExt :=
      consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
    have h1 : st1.objects[k]? = some (.tcb t0) := by
      unfold consumeReply at hCons
      cases hGet : st.getReply? rid with
      | none => rw [hGet] at hCons; cases hCons; exact hPre
      | some r =>
        rw [hGet] at hCons
        have hkr : k ≠ rid.toObjId := by
          intro hk
          rw [hk, (getReply?_eq_some_iff st rid r).mp hGet] at hPre
          cases hPre
        rw [storeObject_objects_ne st st1 rid.toObjId k _ hkr hObjInv hCons]
        exact hPre
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]; exact h1
    | some tcb =>
      simp only [hT] at hStep
      rw [storeObject_objects_ne st1 st' caller.toObjId k _ hNe hInv1 hStep]
      exact h1

/-- **WS-RR RR8.5: the sharp pointwise reading at the caller's own key** — the
record stored is the pre-state TCB with `replyObject` cleared and nothing else
moved.  Together with `consumeCallerReply_tcb_other` this is the whole of what
the consume does to TCBs, stated exactly rather than as field lists. -/
theorem consumeCallerReply_tcb_caller (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hStep : consumeCallerReply caller rid st = .ok ((), st'))
    (t0 : TCB) (hPre : st.objects[caller.toObjId]? = some (.tcb t0)) :
    st'.objects[caller.toObjId]? = some (.tcb { t0 with replyObjectCode := 0 }) := by
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have hInv1 : st1.objects.invExt :=
      consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
    have h1 : st1.objects[caller.toObjId]? = some (.tcb t0) := by
      unfold consumeReply at hCons
      cases hGet : st.getReply? rid with
      | none => rw [hGet] at hCons; cases hCons; exact hPre
      | some r =>
        rw [hGet] at hCons
        have hkr : caller.toObjId ≠ rid.toObjId := by
          intro hk
          rw [hk, (getReply?_eq_some_iff st rid r).mp hGet] at hPre
          cases hPre
        rw [storeObject_objects_ne st st1 rid.toObjId caller.toObjId _ hkr hObjInv hCons]
        exact hPre
    have hT : st1.getTcb? caller = some t0 := (getTcb?_eq_some_iff st1 caller t0).mpr h1
    simp only [hT] at hStep
    exact storeObject_objects_eq st1 st' caller.toObjId _ hInv1 hStep

/-- WS-SM SM6.D (#7.1 fold): `linkCallerReply` preserves `objects.invExt` — its two
stores (`linkReply` at `rid.toObjId`, the caller-TCB `replyObject` write) each
preserve the object-store extensional invariant.

**Relocated from `IPC/Invariant/Defs.lean` at WS-RR RR8.16 (`v0.35.200`)**: it is
built from `linkReply_preserves_objects_invExt` and
`storeObject_preserves_objects_invExt` and mentions nothing of that layer, and
`linkCallerReply_kindPreservingWrite` below — which belongs at the model, where
the relation does — needs it. -/
theorem _root_.SeLe4n.Model.linkCallerReply_preserves_objects_invExt (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hStep : linkCallerReply caller rid st = .ok ((), st')) :
    st'.objects.invExt := by
  unfold linkCallerReply at hStep
  cases hLink : linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    have hObjInv1 := linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · exact storeObject_preserves_objects_invExt st1 st' caller.toObjId _ hObjInv1 hStep
      · simp at hStep

/-- WS-SM SM6.D (#7.3 fold): `linkServerStashedReply` preserves `objects.invExt` —
it composes `linkCallerReply` (which preserves it) with a single `pendingReceiveReply`
TCB store (which preserves it). -/
theorem _root_.SeLe4n.Model.linkServerStashedReply_preserves_objects_invExt (st st' : SystemState)
    (caller server : SeLe4n.ThreadId) (hObjInv : st.objects.invExt)
    (hStep : linkServerStashedReply caller server st = .ok ((), st')) :
    st'.objects.invExt := by
  unfold linkServerStashedReply at hStep
  cases hStash : (st.getTcb? server).bind (·.pendingReceiveReply) with
  | none => simp [hStash] at hStep
  | some rid =>
    simp only [hStash] at hStep
    cases hLink : linkCallerReply caller rid st with
    | error e => simp [hLink] at hStep
    | ok p1 =>
      obtain ⟨_, st1⟩ := p1
      simp only [hLink] at hStep
      have hObjInv1 := _root_.SeLe4n.Model.linkCallerReply_preserves_objects_invExt st st1 caller rid hObjInv hLink
      cases hT : st1.getTcb? server with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
        obtain ⟨_, hEq⟩ := hStep; subst hEq; exact hObjInv1
      | some sTcb =>
        simp only [hT] at hStep
        exact storeObject_preserves_objects_invExt st1 st' server.toObjId _ hObjInv1 hStep

/-- **WS-RR RR8.16** (`v0.35.200`): `linkReply` is a `kindPreservingWrite` — its
one store replaces a Reply with that Reply carrying a caller. -/
theorem linkReply_kindPreservingWrite (st st' : SystemState)
    (rid : SeLe4n.ReplyId) (caller : SeLe4n.ThreadId) (hObjInv : st.objects.invExt)
    (hStep : linkReply rid caller st = .ok ((), st')) :
    kindPreservingWrite st st' := by
  unfold linkReply at hStep
  cases hGet : st.getReply? rid with
  | none => rw [hGet] at hStep; simp at hStep
  | some r =>
    simp only [hGet] at hStep
    cases hCond : r.isFree with
    | true =>
      rw [if_pos hCond] at hStep
      exact storeObject_kindPreservingWrite hObjInv hStep
        ((getReply?_eq_some_iff st rid r).mp hGet) rfl (by simp [KernelObject.objectType])
    | false =>
      rw [if_neg (by simp [hCond])] at hStep
      simp at hStep

/-- **WS-RR RR8.16** (`v0.35.200`): ...and so is `linkCallerReply` — the Reply
store above, then a TCB store at the caller's own key.

The `.call` chain's counterpart of `consumeCallerReply_kindPreservingWrite`, and
what carries register row 85's two bundles across the server-first rendezvous. -/
theorem linkCallerReply_kindPreservingWrite (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hStep : linkCallerReply caller rid st = .ok ((), st')) :
    kindPreservingWrite st st' := by
  unfold linkCallerReply at hStep
  cases hLink : linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    have hInv1 := linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
    have hW1 := linkReply_kindPreservingWrite st st1 rid caller hObjInv hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · exact hW1.trans (storeObject_kindPreservingWrite hInv1 hStep
          ((getTcb?_eq_some_iff st1 caller tcb).mp hT) rfl (by simp [KernelObject.objectType]))
      · simp at hStep

/-- **WS-RR RR8.16** (`v0.35.200`): and `linkServerStashedReply` — the link above
plus the server's stash clear, another TCB for a TCB. -/
theorem linkServerStashedReply_kindPreservingWrite (st st' : SystemState)
    (caller server : SeLe4n.ThreadId) (hObjInv : st.objects.invExt)
    (hStep : linkServerStashedReply caller server st = .ok ((), st')) :
    kindPreservingWrite st st' := by
  unfold linkServerStashedReply at hStep
  cases hStash : (st.getTcb? server).bind (·.pendingReceiveReply) with
  | none => simp [hStash] at hStep
  | some rid =>
    simp only [hStash] at hStep
    cases hLink : linkCallerReply caller rid st with
    | error e => simp [hLink] at hStep
    | ok p1 =>
      obtain ⟨_, st1⟩ := p1
      simp only [hLink] at hStep
      have hW1 := linkCallerReply_kindPreservingWrite st st1 caller rid hObjInv hLink
      have hInv1 := _root_.SeLe4n.Model.linkCallerReply_preserves_objects_invExt st st1 caller rid hObjInv hLink
      cases hT : st1.getTcb? server with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
        rw [← hStep]; exact hW1
      | some sTcb =>
        simp only [hT] at hStep
        exact hW1.trans (storeObject_kindPreservingWrite hInv1 hStep
          ((getTcb?_eq_some_iff st1 server sTcb).mp hT) rfl (by simp [KernelObject.objectType]))

/-- **WS-RR RR8.16** (`v0.35.200`): none of the three link steps writes a CDT
table — every one of their stores is a `storeObject`. -/
theorem linkReply_cdt_eq (st st' : SystemState)
    (rid : SeLe4n.ReplyId) (caller : SeLe4n.ThreadId)
    (hStep : linkReply rid caller st = .ok ((), st')) :
    st'.cdt = st.cdt := by
  unfold linkReply at hStep
  cases hGet : st.getReply? rid with
  | none => rw [hGet] at hStep; simp at hStep
  | some r =>
    simp only [hGet] at hStep
    cases hCond : r.isFree with
    | true =>
      rw [if_pos hCond] at hStep
      exact storeObject_cdt_eq _ _ _ _ hStep
    | false =>
      rw [if_neg (by simp [hCond])] at hStep
      simp at hStep

theorem linkCallerReply_cdt_eq (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hStep : linkCallerReply caller rid st = .ok ((), st')) :
    st'.cdt = st.cdt := by
  unfold linkCallerReply at hStep
  cases hLink : linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    have e1 := linkReply_cdt_eq st st1 rid caller hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · exact (storeObject_cdt_eq _ _ _ _ hStep).trans e1
      · simp at hStep

theorem linkServerStashedReply_cdt_eq (st st' : SystemState)
    (caller server : SeLe4n.ThreadId)
    (hStep : linkServerStashedReply caller server st = .ok ((), st')) :
    st'.cdt = st.cdt := by
  unfold linkServerStashedReply at hStep
  cases hStash : (st.getTcb? server).bind (·.pendingReceiveReply) with
  | none => simp [hStash] at hStep
  | some rid =>
    simp only [hStash] at hStep
    cases hLink : linkCallerReply caller rid st with
    | error e => simp [hLink] at hStep
    | ok p1 =>
      obtain ⟨_, st1⟩ := p1
      simp only [hLink] at hStep
      have e1 := linkCallerReply_cdt_eq st st1 caller rid hLink
      cases hT : st1.getTcb? server with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
        rw [← hStep]; exact e1
      | some sTcb =>
        simp only [hT] at hStep
        exact (storeObject_cdt_eq _ _ _ _ hStep).trans e1

/-- **WS-RR RR8.16** (`v0.35.199`): `consumeReply` is a `kindPreservingWrite` —
its one store replaces a Reply with that Reply's own consumed record. -/
theorem consumeReply_kindPreservingWrite (st st' : SystemState) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : consumeReply rid st = .ok ((), st')) :
    kindPreservingWrite st st' := by
  unfold consumeReply at hStep
  cases hGet : st.getReply? rid with
  | none => rw [hGet] at hStep; cases hStep; exact kindPreservingWrite.refl _
  | some r =>
    rw [hGet] at hStep
    exact storeObject_kindPreservingWrite hObjInv hStep
      ((getReply?_eq_some_iff st rid r).mp hGet) rfl (by simp [KernelObject.objectType])

/-- **WS-RR RR8.16** (`v0.35.199`): and so is `consumeCallerReply` — the Reply
store above, then a TCB store at the caller's own key.

The shape register row 85's two bundle frames consume.  Stated here rather than
at the reply path, because it is a fact about this primitive and every asker (the
reply leg's removal, the cancellation teardown) is downstream of it. -/
theorem consumeCallerReply_kindPreservingWrite (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    kindPreservingWrite st st' := by
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have hInv1 : st1.objects.invExt :=
      consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
    have h1 : kindPreservingWrite st st1 :=
      consumeReply_kindPreservingWrite st st1 rid hObjInv hCons
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]; exact h1
    | some tcb =>
      simp only [hT] at hStep
      exact h1.trans (storeObject_kindPreservingWrite hInv1 hStep
        ((getTcb?_eq_some_iff st1 caller tcb).mp hT) rfl
        (by simp [KernelObject.objectType]))

/-- The stash's Reply record (`recordReplyStasher`) is a `kindPreservingWrite`:
nothing, or a Reply rewritten as a Reply. -/
theorem recordReplyStasher_kindPreservingWrite (st : SystemState) (code : Nat)
    (recv : SeLe4n.ThreadId) (hObjInv : st.objects.invExt) :
    kindPreservingWrite st (st.recordReplyStasher code recv) := by
  rcases recordReplyStasher_eq_or st code recv with h | ⟨_, r, _, hR, hS⟩
  · rw [h]; exact kindPreservingWrite.refl st
  · exact storeObject_kindPreservingWrite hObjInv hS hR rfl
      (by simp [KernelObject.objectType])

/-- WS-SM SM6.D (PR #827 #3 fold): `consumeReply` leaves the scheduler untouched
(object-store writes only). -/
theorem consumeReply_scheduler_eq (st st' : SystemState) (rid : SeLe4n.ReplyId)
    (hStep : consumeReply rid st = .ok ((), st')) :
    st'.scheduler = st.scheduler := by
  unfold consumeReply at hStep
  cases hGet : st.getReply? rid with
  | none => rw [hGet] at hStep; cases hStep; rfl
  | some r =>
    rw [hGet] at hStep
    exact storeObject_scheduler_eq st st' rid.toObjId _ hStep

/-- WS-SM SM6.D (PR #827 #3 fold): `consumeCallerReply` leaves the scheduler
untouched — both legs are object-store writes.  Lets the folded reply primitives'
scheduler-side conclusions (run queues, current, SGI derivation) frame past the
consume unchanged. -/
theorem consumeCallerReply_scheduler_eq (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    st'.scheduler = st.scheduler := by
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have h1 := consumeReply_scheduler_eq st st1 rid hCons
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]; exact h1
    | some tcb =>
      simp only [hT] at hStep
      rw [storeObject_scheduler_eq st1 st' caller.toObjId _ hStep]; exact h1

/-- WS-SM SM6.D (PR #827 #3 fold): `consumeCallerReply` leaves the machine state
untouched — both legs are object-store writes. -/
theorem consumeCallerReply_machine_eq (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    st'.machine = st.machine := by
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have h1 : st1.machine = st.machine := by
      unfold consumeReply at hCons
      cases hGet : st.getReply? rid with
      | none => rw [hGet] at hCons; cases hCons; rfl
      | some r =>
        rw [hGet] at hCons
        exact storeObject_machine_eq st st1 rid.toObjId _ hCons
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]; exact h1
    | some tcb =>
      simp only [hT] at hStep
      rw [storeObject_machine_eq st1 st' caller.toObjId _ hStep]; exact h1

/-- WS-SM SM6.D (PR #827 #3 fold): `consumeCallerReply` preserves the object-store
extensional invariant (each leg is a `storeObject` or a no-op). -/
theorem consumeCallerReply_preserves_objects_invExt (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    st'.objects.invExt := by
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have h1 := consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]; exact h1
    | some tcb =>
      simp only [hT] at hStep
      exact storeObject_preserves_objects_invExt st1 st' caller.toObjId _ h1 hStep

/-- WS-SM SM6.D (PR #827 #3 fold), transport (a): the lookup of any object that is
neither a `.tcb` nor a `.reply` agrees across `consumeCallerReply` — its two writes
land on a slot holding a `.reply` (the consumed Reply) and a slot holding a `.tcb`
(the answered caller), so every endpoint / notification / cnode / schedContext
dereference in an invariant conjunct is unchanged.  The uniform driver behind the
per-conjunct `consumeCallerReply_preserves_*` frame family. -/
theorem consumeCallerReply_nonTcbNonReply_agree
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    ∀ (s : SeLe4n.ObjId) (k : KernelObject),
      (∀ tt, k ≠ .tcb tt) → (∀ rr, k ≠ .reply rr) →
      (st'.objects[s]? = some k ↔ st.objects[s]? = some k) := by
  intro s k hkT hkR
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have hObjInv1 : st1.objects.invExt :=
      consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
    have hLeg1 : st1.objects[s]? = some k ↔ st.objects[s]? = some k := by
      unfold consumeReply at hCons
      cases hGet : st.getReply? rid with
      | none => rw [hGet] at hCons; cases hCons; exact Iff.rfl
      | some r =>
        rw [hGet] at hCons
        by_cases hs : s = rid.toObjId
        · subst hs
          constructor
          · intro h
            rw [storeObject_objects_eq st st1 rid.toObjId _ hObjInv hCons] at h
            cases h; exact absurd rfl (hkR _)
          · intro h
            rw [(getReply?_eq_some_iff st rid r).mp hGet] at h
            cases h; exact absurd rfl (hkR _)
        · rw [storeObject_objects_ne st st1 rid.toObjId s _ hs hObjInv hCons]
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]; exact hLeg1
    | some tcb =>
      simp only [hT] at hStep
      by_cases hs : s = caller.toObjId
      · subst hs
        constructor
        · intro h
          rw [storeObject_objects_eq st1 st' caller.toObjId _ hObjInv1 hStep] at h
          cases h; exact absurd rfl (hkT _)
        · intro h
          have h1 := hLeg1.mpr h
          rw [(getTcb?_eq_some_iff st1 caller tcb).mp hT] at h1
          cases h1; exact absurd rfl (hkT _)
      · rw [storeObject_objects_ne st1 st' caller.toObjId s _ hs hObjInv1 hStep]
        exact hLeg1

/-- WS-SM SM6.D (PR #827 #3 fold), transport (b, forward): a post-`consumeCallerReply`
`.tcb` lookup transports back to a pre-state `.tcb` lookup agreeing on every field
any `ipcInvariantFull` conjunct reads (ipcState, pendingMessage,
queueNext/Prev/PPrev, schedContextBinding, timeoutBudget).  The consume's only TCB
write is the caller's `replyObject := none`, whose other projections are
definitionally unchanged; every other slot is untouched. -/
theorem consumeCallerReply_tcb_forward
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    ∀ (s : SeLe4n.ObjId) (tx : TCB), st'.objects[s]? = some (.tcb tx) →
      ∃ ty, st.objects[s]? = some (.tcb ty) ∧
        tx.ipcState = ty.ipcState ∧ tx.pendingMessage = ty.pendingMessage ∧
        tx.queueNext = ty.queueNext ∧ tx.queuePrev = ty.queuePrev ∧
        tx.queuePPrev = ty.queuePPrev ∧ tx.schedContextBinding = ty.schedContextBinding ∧
        tx.timeoutBudget = ty.timeoutBudget := by
  intro s tx hObj
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have hObjInv1 : st1.objects.invExt :=
      consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
    -- Transport the `.tcb` witness back through the caller-TCB leg into `st1`.
    have hLeg2 : ∃ t1, st1.objects[s]? = some (.tcb t1) ∧
        tx.ipcState = t1.ipcState ∧ tx.pendingMessage = t1.pendingMessage ∧
        tx.queueNext = t1.queueNext ∧ tx.queuePrev = t1.queuePrev ∧
        tx.queuePPrev = t1.queuePPrev ∧ tx.schedContextBinding = t1.schedContextBinding ∧
        tx.timeoutBudget = t1.timeoutBudget := by
      cases hT : st1.getTcb? caller with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
        rw [hStep]
        exact ⟨tx, hObj, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some tcb =>
        simp only [hT] at hStep
        by_cases hs : s = caller.toObjId
        · subst hs
          rw [storeObject_objects_eq st1 st' caller.toObjId _ hObjInv1 hStep] at hObj
          cases hObj
          exact ⟨tcb, (getTcb?_eq_some_iff st1 caller tcb).mp hT,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [storeObject_objects_ne st1 st' caller.toObjId s _ hs hObjInv1 hStep] at hObj
          exact ⟨tx, hObj, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    -- Transport through the `consumeReply` leg (a `.reply` write, TCB-invisible).
    obtain ⟨t1, hT1, hEqs⟩ := hLeg2
    have hLeg1 : st.objects[s]? = some (.tcb t1) := by
      unfold consumeReply at hCons
      cases hGet : st.getReply? rid with
      | none => rw [hGet] at hCons; cases hCons; exact hT1
      | some r =>
        rw [hGet] at hCons
        by_cases hs : s = rid.toObjId
        · subst hs
          rw [storeObject_objects_eq st st1 rid.toObjId _ hObjInv hCons] at hT1
          cases hT1
        · rw [storeObject_objects_ne st st1 rid.toObjId s _ hs hObjInv hCons] at hT1
          exact hT1
    exact ⟨t1, hLeg1, hEqs⟩

/-- WS-SM SM6.D (PR #827 #3 fold), transport (b, backward): a pre-state `.tcb`
lookup transports forward across `consumeCallerReply`, agreeing on every read
field.  Symmetric counterpart of `consumeCallerReply_tcb_forward`; pushes object
witnesses that appear in conjunct *goals* forward to the post-state. -/
theorem consumeCallerReply_tcb_backward
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    ∀ (s : SeLe4n.ObjId) (ty : TCB), st.objects[s]? = some (.tcb ty) →
      ∃ tx, st'.objects[s]? = some (.tcb tx) ∧
        tx.ipcState = ty.ipcState ∧ tx.pendingMessage = ty.pendingMessage ∧
        tx.queueNext = ty.queueNext ∧ tx.queuePrev = ty.queuePrev ∧
        tx.queuePPrev = ty.queuePPrev ∧ tx.schedContextBinding = ty.schedContextBinding ∧
        tx.timeoutBudget = ty.timeoutBudget := by
  intro s ty hObj
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have hObjInv1 : st1.objects.invExt :=
      consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
    -- Push the `.tcb` witness forward through the `consumeReply` leg.
    have hLeg1 : st1.objects[s]? = some (.tcb ty) := by
      unfold consumeReply at hCons
      cases hGet : st.getReply? rid with
      | none => rw [hGet] at hCons; cases hCons; exact hObj
      | some r =>
        rw [hGet] at hCons
        by_cases hs : s = rid.toObjId
        · subst hs
          rw [(getReply?_eq_some_iff st rid r).mp hGet] at hObj
          cases hObj
        · rw [storeObject_objects_ne st st1 rid.toObjId s _ hs hObjInv hCons]
          exact hObj
    -- Push forward through the caller-TCB leg.
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]
      exact ⟨ty, hLeg1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some tcb =>
      simp only [hT] at hStep
      by_cases hs : s = caller.toObjId
      · subst hs
        have hEq : ty = tcb := by
          rw [(getTcb?_eq_some_iff st1 caller tcb).mp hT] at hLeg1
          injection hLeg1 with h; injection h with h2; exact h2.symm
        subst hEq
        exact ⟨{ ty with replyObjectCode := 0 },
          storeObject_objects_eq st1 st' caller.toObjId _ hObjInv1 hStep,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · refine ⟨ty, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [storeObject_objects_ne st1 st' caller.toObjId s _ hs hObjInv1 hStep]
        exact hLeg1

/-- PR #827 #3 fold: `consumeCallerReply` preserves the CDT (both legs are
object stores). -/
theorem consumeCallerReply_cdt_eq (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    st'.cdt = st.cdt := by
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have h1 : st1.cdt = st.cdt := by
      unfold consumeReply at hCons
      cases hGet : st.getReply? rid with
      | none => rw [hGet] at hCons; cases hCons; rfl
      | some r => rw [hGet] at hCons; exact storeObject_cdt_eq st st1 rid.toObjId _ hCons
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]; exact h1
    | some tcb =>
      simp only [hT] at hStep
      rw [storeObject_cdt_eq st1 st' caller.toObjId _ hStep]; exact h1

/-- PR #827 #3 fold: `consumeCallerReply` never removes an object — both legs
overwrite existing slots, so object presence is preserved. -/
theorem consumeCallerReply_objects_isSome (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    ∀ (x : SeLe4n.ObjId), st.objects[x]? ≠ none → st'.objects[x]? ≠ none := by
  intro x hSome
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have hObjInv1 : st1.objects.invExt :=
      consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
    have hLeg1 : st1.objects[x]? ≠ none := by
      unfold consumeReply at hCons
      cases hGet : st.getReply? rid with
      | none => rw [hGet] at hCons; cases hCons; exact hSome
      | some r =>
        rw [hGet] at hCons
        by_cases hx : x = rid.toObjId
        · subst hx
          rw [storeObject_objects_eq st st1 rid.toObjId _ hObjInv hCons]
          exact Option.some_ne_none _
        · rw [storeObject_objects_ne st st1 rid.toObjId x _ hx hObjInv hCons]
          exact hSome
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]; exact hLeg1
    | some tcb =>
      simp only [hT] at hStep
      by_cases hx : x = caller.toObjId
      · subst hx
        rw [storeObject_objects_eq st1 st' caller.toObjId _ hObjInv1 hStep]
        exact Option.some_ne_none _
      · rw [storeObject_objects_ne st1 st' caller.toObjId x _ hx hObjInv1 hStep]
        exact hLeg1

/-- PR #827 #3 fold: `consumeCallerReply` keeps every present Reply object
present — the consumed Reply's `caller` is cleared but the object itself
survives, so reply capabilities stay backed (`replyCapPointsToValidReply`). -/
theorem consumeCallerReply_getReply?_isSome (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    ∀ (rid' : SeLe4n.ReplyId) (r' : SeLe4n.Kernel.Reply), st.getReply? rid' = some r' →
      ∃ r'', st'.getReply? rid' = some r'' := by
  intro rid' r' hGet'
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have hObjInv1 : st1.objects.invExt :=
      consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
    have hLeg1 : ∃ r1, st1.getReply? rid' = some r1 := by
      unfold consumeReply at hCons
      cases hGet : st.getReply? rid with
      | none => rw [hGet] at hCons; cases hCons; exact ⟨r', hGet'⟩
      | some r =>
        rw [hGet] at hCons
        by_cases hEq : rid'.toObjId = rid.toObjId
        · refine ⟨r.consumed, ?_⟩
          rw [getReply?_eq_some_iff, hEq]
          exact storeObject_objects_eq st st1 rid.toObjId _ hObjInv hCons
        · refine ⟨r', ?_⟩
          rw [getReply?_eq_some_iff] at hGet' ⊢
          rw [storeObject_objects_ne st st1 rid.toObjId rid'.toObjId _ hEq hObjInv hCons]
          exact hGet'
    obtain ⟨r1, hGet1⟩ := hLeg1
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]; exact ⟨r1, hGet1⟩
    | some tcb =>
      simp only [hT] at hStep
      have hNe : caller.toObjId ≠ rid'.toObjId :=
        getTcb?_getReply?_slot_ne st1 caller rid' tcb r1 hT hGet1
      refine ⟨r1, ?_⟩
      rw [getReply?_eq_some_iff] at hGet1 ⊢
      rw [storeObject_objects_ne st1 st' caller.toObjId rid'.toObjId _ hNe.symm hObjInv1 hStep]
      exact hGet1

/-- AL2-B (audit remediation): Unfolding lemma — `getEndpoint?` returns
`some ep` iff the store holds exactly `KernelObject.endpoint ep` at
`id`. -/
theorem getEndpoint?_eq_some_iff (st : SystemState) (id : SeLe4n.ObjId) (ep : Endpoint) :
    st.getEndpoint? id = some ep ↔ st.objects[id]? = some (.endpoint ep) := by
  unfold getEndpoint?
  split
  · rename_i ep' heq; constructor
    · intro h; cases h; exact heq
    · intro h; rw [h] at heq; cases heq; rfl
  · rename_i hne; constructor
    · intro h; cases h
    · intro h; exact absurd h (fun h' => hne _ (by rw [h']))

/-- AL2-B (audit remediation): Unfolding lemma — `getNotification?`
returns `some n` iff the store holds exactly `KernelObject.notification
n` at `id`. -/
theorem getNotification?_eq_some_iff (st : SystemState) (id : SeLe4n.ObjId) (n : Notification) :
    st.getNotification? id = some n ↔ st.objects[id]? = some (.notification n) := by
  unfold getNotification?
  split
  · rename_i n' heq; constructor
    · intro h; cases h; exact heq
    · intro h; rw [h] at heq; cases heq; rfl
  · rename_i hne; constructor
    · intro h; cases h
    · intro h; exact absurd h (fun h' => hne _ (by rw [h']))

/-- AL2-B (audit remediation): Unfolding lemma — `getUntyped?` returns
`some ut` iff the store holds exactly `KernelObject.untyped ut` at
`id`. -/
theorem getUntyped?_eq_some_iff (st : SystemState) (id : SeLe4n.ObjId) (ut : UntypedObject) :
    st.getUntyped? id = some ut ↔ st.objects[id]? = some (.untyped ut) := by
  unfold getUntyped?
  split
  · rename_i ut' heq; constructor
    · intro h; cases h; exact heq
    · intro h; rw [h] at heq; cases heq; rfl
  · rename_i hne; constructor
    · intro h; cases h
    · intro h; exact absurd h (fun h' => hne _ (by rw [h']))

/-- AN10-B: Unfolding lemma — `getCNode?` returns `some cn` iff the
store holds exactly `KernelObject.cnode cn` at `id`. -/
theorem getCNode?_eq_some_iff (st : SystemState) (id : SeLe4n.ObjId) (cn : CNode) :
    st.getCNode? id = some cn ↔ st.objects[id]? = some (.cnode cn) := by
  unfold getCNode?
  split
  · rename_i cn' heq; constructor
    · intro h; cases h; exact heq
    · intro h; rw [h] at heq; cases heq; rfl
  · rename_i hne; constructor
    · intro h; cases h
    · intro h; exact absurd h (fun h' => hne _ (by rw [h']))

/-- WS-SM SM6.D / PR #822 Phase H (#1.a): Unfolding lemma — `lookupCNode`
returns `some cn` iff the store holds exactly `KernelObject.cnode cn` at `id`.
Mirrors `getCNode?_eq_some_iff` (the two helpers share a definition); used by the
reply-cap backing discharge (`capTargetKindBacked_of_source_slot`) that connects a
`cspaceLookupSlot` result to the slot's containing CNode object. -/
theorem lookupCNode_eq_some_iff (st : SystemState) (id : SeLe4n.ObjId) (cn : CNode) :
    st.lookupCNode id = some cn ↔ st.objects[id]? = some (.cnode cn) := by
  unfold lookupCNode
  split
  · rename_i cn' heq; constructor
    · intro h; cases h; exact heq
    · intro h; rw [h] at heq; cases heq; rfl
  · rename_i hne; constructor
    · intro h; cases h
    · intro h; exact absurd h (fun h' => hne _ (by rw [h']))

/-- AN10-B: Unfolding lemma — `getVSpaceRoot?` returns `some root` iff
the store holds exactly `KernelObject.vspaceRoot root` at `id`. -/
theorem getVSpaceRoot?_eq_some_iff (st : SystemState) (id : SeLe4n.ObjId)
    (root : VSpaceRoot) :
    st.getVSpaceRoot? id = some root ↔ st.objects[id]? = some (.vspaceRoot root) := by
  unfold getVSpaceRoot?
  split
  · rename_i root' heq; constructor
    · intro h; cases h; exact heq
    · intro h; rw [h] at heq; cases heq; rfl
  · rename_i hne; constructor
    · intro h; cases h
    · intro h; exact absurd h (fun h' => hne _ (by rw [h']))

/-- `getFrame?` returns `some f` iff the store holds exactly
`KernelObject.frame f` at `id`. -/
theorem getFrame?_eq_some_iff (st : SystemState) (id : SeLe4n.ObjId)
    (f : FrameObject) :
    st.getFrame? id = some f ↔ st.objects[id]? = some (.frame f) := by
  unfold getFrame?
  split
  · rename_i f' heq; constructor
    · intro h; cases h; exact heq
    · intro h; rw [h] at heq; cases heq; rfl
  · rename_i hne; constructor
    · intro h; cases h
    · intro h; exact absurd h (fun h' => hne _ (by rw [h']))

/-- `getPageTable?` returns `some p` iff the store holds exactly
`KernelObject.pageTable p` at `id`. -/
theorem getPageTable?_eq_some_iff (st : SystemState) (id : SeLe4n.ObjId)
    (p : PageTableObject) :
    st.getPageTable? id = some p ↔ st.objects[id]? = some (.pageTable p) := by
  unfold getPageTable?
  split
  · rename_i p' heq; constructor
    · intro h; cases h; exact heq
    · intro h; rw [h] at heq; cases heq; rfl
  · rename_i hne; constructor
    · intro h; cases h
    · intro h; exact absurd h (fun h' => hne _ (by rw [h']))

/-- AL2-B (audit remediation): `getTcb?` returns `none` iff the stored
object at `tid.toObjId` is either absent or is not of the `.tcb`
variant. This is the complement of `getTcb?_eq_some_iff` and completes
the characterization of the helper. -/
theorem getTcb?_eq_none_iff (st : SystemState) (tid : SeLe4n.ThreadId) :
    st.getTcb? tid = none ↔
      st.objects[tid.toObjId]? = none ∨
      (∃ obj, st.objects[tid.toObjId]? = some obj ∧ ∀ t, obj ≠ .tcb t) := by
  unfold getTcb?
  constructor
  · intro h
    split at h
    · cases h
    · rename_i hne
      by_cases hObj : ∃ obj, st.objects[tid.toObjId]? = some obj
      · rcases hObj with ⟨obj, hObj⟩
        right
        refine ⟨obj, hObj, ?_⟩
        intro t heq
        subst heq
        exact hne t hObj
      · left
        cases hGet : st.objects[tid.toObjId]?
        · rfl
        · exact absurd ⟨_, hGet⟩ hObj
  · intro h
    match h with
    | Or.inl hNone => simp [hNone]
    | Or.inr ⟨obj, hSome, hNotTcb⟩ =>
        rw [hSome]
        split
        · rename_i t hEq
          exact absurd (Option.some.inj hEq) (hNotTcb t)
        · rfl

/-- Read a capability from a typed slot reference.  Inlined, so a caller that
matches the result builds no `some` (WS-ZA ZA2.5). -/
@[inline] def lookupSlotCap (st : SystemState) (ref : SlotRef) : Option Capability :=
  match lookupCNode st ref.cnode with
  | none => none
  | some cn => cn.lookup ref.slot

/-- The modeled owner of a slot is its containing CNode. -/
def ownerOfSlot (ref : SlotRef) : CSpaceOwner :=
  ref.cnode

/-- Logical ownership relation for occupied slots. -/
def ownsSlot (st : SystemState) (owner : CSpaceOwner) (ref : SlotRef) : Prop :=
  owner = ownerOfSlot ref ∧ ∃ cap, lookupSlotCap st ref = some cap

/-- Enumerate all concrete capability entries held by one modeled owner: a
CNode's occupied slots, or a thread's occupied space slots
(`KernelObject.slotCaps`).
WS-G5: Projects HashMap-backed slots to `List` for enumeration compatibility. -/
noncomputable def ownedSlots (st : SystemState) (owner : CSpaceOwner) : List (SeLe4n.Slot × Capability) :=
  match st.getObject? owner with
  | some o => o.slotCaps
  | none => []

/-- Lifecycle metadata view of object identity typing. -/
noncomputable def lookupObjectTypeMeta (st : SystemState) (id : SeLe4n.ObjId) : Option KernelObjectType :=
  st.lifecycle.objectTypes[id]?

/-- `lookupSlotCap` is determined entirely by the object store. -/
theorem lookupSlotCap_eq_of_objects_eq
    (st₁ st₂ : SystemState)
    (ref : SlotRef)
    (hObj : st₁.objects = st₂.objects) :
    lookupSlotCap st₁ ref = lookupSlotCap st₂ ref := by
  simp [lookupSlotCap, lookupCNode, hObj]

/-- A slot lookup that finds a capability found it in a CNode's slot. -/
theorem lookupSlotCap_cnode {st : SystemState} {addr : SlotRef} {cap : Capability}
    (h : lookupSlotCap st addr = some cap) :
    ∃ cn, st.objects[addr.cnode]? = some (.cnode cn) ∧ cn.lookup addr.slot = some cap := by
  unfold lookupSlotCap lookupCNode at h
  cases hO : st.objects[addr.cnode]? with
  | none => simp [hO] at h
  | some o =>
    cases o <;> simp only [hO] at h
    case cnode cn => exact ⟨cn, rfl, h⟩
    all_goals cases h

/-- Object-type lifecycle metadata is exact for every object-store id.

This is the whole of the M4-A metadata-consistency surface.  `v0.35.78`
retired its second conjunct, `capabilityRefMetadataConsistent`, and the bundle
`lifecycleMetadataConsistent` that carried the two: the reader that conjunct
was stated over read the object store rather than the capability-reference
table, so the conjunct was definitionally true, and a bundle of one conjunct
is the conjunct.  See `LifecycleMetadata`. -/
def objectTypeMetadataConsistent (st : SystemState) : Prop :=
  ∀ oid, lookupObjectTypeMeta st oid = (st.objects[oid]?).map KernelObject.objectType

theorem lookupSlotCap_eq_none_of_lookupCNode_eq_none
    (st : SystemState)
    (ref : SlotRef)
    (hNone : lookupCNode st ref.cnode = none) :
    lookupSlotCap st ref = none := by
  simp [lookupSlotCap, hNone]

theorem ownsSlot_iff
    (st : SystemState)
    (owner : CSpaceOwner)
    (ref : SlotRef) :
    ownsSlot st owner ref ↔
      owner = ref.cnode ∧ ∃ cap, lookupSlotCap st ref = some cap := by
  simp [ownsSlot, ownerOfSlot]

theorem ownedSlots_eq_nil_of_not_holdsSlots
    (st : SystemState)
    (owner : CSpaceOwner)
    (hNone : ∀ o, st.objects[owner]? = some o → o.holdsSlots = false) :
    ownedSlots st owner = [] := by
  unfold ownedSlots getObject?
  cases h : st.objects[owner]? with
  | none => rfl
  | some o =>
    have := hNone o h
    cases o <;> first | rfl | simp [KernelObject.holdsSlots] at this

end SystemState

/-- **The service registry's view** (WS-ZA ZA5.9): a registration for each
service id, or none.  Not a table: the registry is read off the endpoints. -/
structure ServiceRegistryView where
  /-- The registration under a service id, if any. -/
  read : ServiceId → Option ServiceRegistration

instance : GetElem? ServiceRegistryView ServiceId ServiceRegistration
    (fun v sid => (v.read sid).isSome) where
  getElem v sid h := (v.read sid).get h
  getElem? v sid := v.read sid

@[simp] theorem ServiceRegistryView.getElem?_eq (v : ServiceRegistryView) (sid : ServiceId) :
    v[sid]? = v.read sid := rfl

/-- Two views reading alike are one view. -/
theorem ServiceRegistryView.ext {a b : ServiceRegistryView}
    (h : ∀ sid : ServiceId, a[sid]? = b[sid]?) : a = b := by
  cases a; cases b; congr; funext sid; exact h sid

/-- **WS-ZA ZA5.9: the service registry, read off the endpoints.**  A service's
identity is its endpoint's (ZA5.6), and the endpoint holds the registration's
flag (ZA5.7) and words (ZA5.8), so the registration under `sid` is the one the
endpoint with that id records: one read of the object store at that one key —
O(1), never a scan — and no table.  This is the specification's registry; the
compiled register, query and revoke read the endpoint's flag in place and never
build the registration this returns. -/
@[inline] def SystemState.serviceRegistry (st : SystemState) : ServiceRegistryView where
  read sid :=
    match st.getEndpoint? (SeLe4n.ObjId.ofNat sid.toNat) with
    | some ep =>
      if ep.serviceRegistered then some (ep.service.registrationAt (SeLe4n.ObjId.ofNat sid.toNat))
      else none
    | none => none

/-- The registry's entry under `sid`, read at its endpoint. -/
theorem SystemState.serviceRegistry_getElem? (st : SystemState) (sid : ServiceId) :
    st.serviceRegistry[sid]? =
      match st.objects[SeLe4n.ObjId.ofNat sid.toNat]? with
      | some (.endpoint ep) =>
        if ep.serviceRegistered then some (ep.service.registrationAt (SeLe4n.ObjId.ofNat sid.toNat))
        else none
      | _ => none := by
  show (match st.getEndpoint? (SeLe4n.ObjId.ofNat sid.toNat) with
    | some ep =>
      if ep.serviceRegistered then some (ep.service.registrationAt (SeLe4n.ObjId.ofNat sid.toNat))
      else none
    | none => none) = _
  unfold SystemState.getEndpoint?
  cases st.objects[SeLe4n.ObjId.ofNat sid.toNat]? with
  | none => rfl
  | some o => cases o <;> rfl

/-- States with one object store have one registry. -/
theorem SystemState.serviceRegistry_eq_of_objects {st st' : SystemState}
    (h : st'.objects = st.objects) : st'.serviceRegistry = st.serviceRegistry :=
  ServiceRegistryView.ext fun sid => by
    rw [SystemState.serviceRegistry_getElem?, SystemState.serviceRegistry_getElem?, h]

/-- **A store write away from a service's endpoint keeps its registry entry.** -/
theorem SystemState.serviceRegistry_getElem?_insert_ne {st st' : SystemState}
    {e : SeLe4n.ObjId} {o : KernelObject} (hInv : st.objects.invExt)
    (hO : st'.objects = st.objects.insert e o) {sid : ServiceId}
    (h : e ≠ SeLe4n.ObjId.ofNat sid.toNat) :
    st'.serviceRegistry[sid]? = st.serviceRegistry[sid]? := by
  rw [SystemState.serviceRegistry_getElem?, SystemState.serviceRegistry_getElem?, hO]
  simp only [RHTable_getElem?_eq_get?]
  rw [SeLe4n.Kernel.RobinHood.RHTable.get_after_insert_ne st.objects _ _ _
    (fun hb => h (eq_of_beq hb)) hInv]

/-- **An endpoint written into the store answers the registry at its own id**
with the record it holds. -/
theorem SystemState.serviceRegistry_getElem?_insert_endpoint {st st' : SystemState}
    {e : SeLe4n.ObjId} {ep : Endpoint} (hInv : st.objects.invExt)
    (hO : st'.objects = st.objects.insert e (.endpoint ep)) :
    st'.serviceRegistry[ServiceId.ofNat e.toNat]? =
      if ep.serviceRegistered then some (ep.service.registrationAt e) else none := by
  rw [SystemState.serviceRegistry_getElem?, hO]
  show (match (st.objects.insert e (.endpoint ep))[e]? with
    | some (.endpoint ep) => if ep.serviceRegistered then some (ep.service.registrationAt e) else none
    | _ => none) = _
  simp only [RHTable_getElem?_eq_get?]
  rw [SeLe4n.Kernel.RobinHood.RHTable.get_after_insert_eq st.objects _ _ hInv]


theorem storeObject_preserves_objectTypeMetadataConsistent
    (st st' : SystemState)
    (oid : SeLe4n.ObjId)
    (obj : KernelObject)
    (hConsistent : SystemState.objectTypeMetadataConsistent st)
    (hObjInv : st.objects.invExt)
    (hObjTypesInv : st.lifecycle.objectTypes.invExt)
    (hStep : storeObject oid obj st = .ok ((), st')) :
    SystemState.objectTypeMetadataConsistent st' := by
  intro oid'
  have hT := storeObject_objectTypes hStep
  have hKind : ∀ o, st.objects[oid]? = some o →
      st.lifecycle.objectTypes[oid]? = some o.objectType := by
    intro o hO; have := hConsistent oid; simp only [SystemState.lookupObjectTypeMeta] at this
    rw [this, hO]; rfl
  have hU := storeObject_updates_objectTypeMeta st st' oid obj hObjTypesInv hKind hStep
  unfold storeObject at hStep; cases hStep
  simp only [SystemState.lookupObjectTypeMeta] at *
  by_cases hEq : oid' = oid
  · subst hEq
    rw [hU]
    simp only [RHTable_getElem?_eq_get?]
    rw [RHTable.get_after_insert_eq _ _ _ hObjInv]; simp
  · have h1 : ¬((oid == oid') = true) := by intro heq; exact hEq (eq_of_beq heq).symm
    rw [hT]
    simp only [RHTable_getElem?_eq_get?]
    rw [RHTable.get_after_insert_ne _ _ _ _ h1 hObjInv]
    split
    · simpa [RHTable_getElem?_eq_get?] using hConsistent oid'
    · rw [RHTable.get_after_insert_ne _ _ _ _ h1 hObjTypesInv]
      simpa [RHTable_getElem?_eq_get?] using hConsistent oid'

-- ============================================================================
-- T2-G (M-NEW-2): Bundled storeObject preserves allTablesInvExt
-- ============================================================================

/-- T2-G (M-NEW-2): Bundled preservation theorem for `storeObject`.

    Composes the component preservation proofs (objects, objectIndex,
    objectIndexSet, lifecycle.objectTypes, etc.) into
    a single theorem. Callers can invoke this instead
    of manually composing each component.

    The proof works by showing that `storeObject` only modifies fields via
    `insert`, `filter`, or `erase` — all of which preserve `invExt` — and
    leaves unchanged fields (scheduler, CDT maps, registries) structurally equal
    to the pre-state. -/
theorem storeObject_preserves_allTablesInvExtK
    (st st' : SystemState)
    (id : SeLe4n.ObjId)
    (obj : KernelObject)
    (hAll : st.allTablesInvExtK)
    (hStore : storeObject id obj st = .ok ((), st')) :
    st'.allTablesInvExtK := by
  have hSetEq := storeObject_objectIndexSet hStore
  have hTyEq := storeObject_objectTypes hStore
  unfold storeObject at hStore; cases hStore
  -- Extract components from pre-state invariant
  have hObj := hAll.objects
  have hObjTypes := hAll.objectTypes
  have hIfaceReg := hAll.interfaceRegistry
  have hObjIdxSet := hAll.objectIndexSet
  unfold SystemState.allTablesInvExtK
  simp only
  -- Prove the index-set ghost keeps invExtK
  have hObjIdxSet' : (if (st.objects[id]?).isSome then st.objectIndexSet
      else st.objectIndexSet.insert id).table.invExtK := by
    split
    · exact hObjIdxSet
    · exact RHSet.insert_preserves_invExtK st.objectIndexSet id hObjIdxSet
  -- Prove objects insert preserves invExtK
  have hObj' := RHTable.insert_preserves_invExtK st.objects id obj hObj
  -- Prove the type ghost keeps invExtK
  have hObjTypes' : (if storeKeepsKind st id obj.objectType then st.lifecycle.objectTypes
      else st.lifecycle.objectTypes.insert id obj.objectType).invExtK := by
    split
    · exact hObjTypes
    · exact RHTable.insert_preserves_invExtK st.lifecycle.objectTypes id obj.objectType hObjTypes
  -- Compose the components
  refine ⟨hObj', ?_, hIfaceReg, ?_⟩
  · rw [hTyEq]; exact hObjTypes'
  · rw [hSetEq]; exact hObjIdxSet'

-- ============================================================================
-- L-06/WS-E3: Default SystemState initialization proof
-- ============================================================================

/-- L-06/WS-E3: The default (empty) `SystemState` satisfies
`objectTypeMetadataConsistent`.  The metadata map returns `none` for all
inputs, and `objects` returns `none` for all IDs, so the consistency condition
holds trivially. This provides the base case for invariant induction — the
system starts in a valid state. -/
theorem default_systemState_objectTypeMetadataConsistent :
    SystemState.objectTypeMetadataConsistent (default : SystemState) := by
  intro oid
  simp only [SystemState.lookupObjectTypeMeta]
  have h₁ : (default : SystemState).lifecycle.objectTypes[oid]? = none := by
    rw [default_objectTypes]; exact RHTable.getElem?_empty _ _ _
  have h₂ : (default : SystemState).objects[oid]? = none :=
    RHTable.getElem?_empty _ _ _
  rw [h₁, h₂]; rfl



-- ============================================================================
-- WS-H16/A-13: objectIndex liveness — index membership implies object existence
-- ============================================================================

/-- M-09/WS-E3: `storeObject` correctly synchronizes lifecycle metadata even when
the stored object changes the type at `oid`. After storing, the metadata at `oid`
reflects the new object's type, regardless of what was stored previously. -/
theorem storeObject_metadata_sync_type_change
    (st st' : SystemState)
    (oid : SeLe4n.ObjId)
    (obj : KernelObject)
    (hObjTypesInv : st.lifecycle.objectTypes.invExt)
    (hConsistent : SystemState.objectTypeMetadataConsistent st)
    (hStep : storeObject oid obj st = .ok ((), st')) :
    st'.lifecycle.objectTypes[oid]? = some obj.objectType :=
  storeObject_updates_objectTypeMeta st st' oid obj hObjTypesInv (fun o hO => by
    have := hConsistent oid; simp only [SystemState.lookupObjectTypeMeta] at this
    rw [this, hO]; rfl) hStep

-- ============================================================================
-- L-05/WS-E6: objectIndex monotonicity
-- ============================================================================

/-- L-05/WS-E6: `storeObject` preserves existing objectIndex membership.
Any ID present in the index before the store remains present after. This is
the formal monotonicity guarantee documented on `SystemState.objectIndex`. -/
theorem storeObject_objectIndex_monotone
    (st st' : SystemState)
    (oid : SeLe4n.ObjId)
    (obj : KernelObject)
    (id : SeLe4n.ObjId)
    (hMem : id ∈ st.objectIndex)
    (hStep : storeObject oid obj st = .ok ((), st')) :
    id ∈ st'.objectIndex := by
  rw [storeObject_objectIndex hStep]
  split
  · exact hMem
  · exact List.mem_cons_of_mem _ hMem

-- ============================================================================
-- WS-H16/A-13: objectIndex liveness — index membership implies object existence
-- ============================================================================

/-- WS-H16/A-13: Every ID in `objectIndex` has a corresponding object in
`objects`. Since `storeObject` always inserts into both `objects` and
`objectIndex` (and no operation erases from `objects`), this property holds
for any state built through `storeObject` transitions.

This closes the gap identified by A-13 where `objectIndex` grows monotonically
without a bounds proof connecting index membership to object existence. -/
def objectIndexLive (st : SystemState) : Prop :=
  ∀ (id : SeLe4n.ObjId), id ∈ st.objectIndex → st.objects[id]? ≠ none

/-- WS-H16/A-13: `objectIndexLive` holds for the default (empty) state. -/
theorem objectIndexLive_default : objectIndexLive default := by
  intro id hMem
  simp [default, Inhabited.default] at hMem

/-- WS-H16/A-13: `storeObject` preserves `objectIndexLive`.

After `storeObject oid obj st`, every ID in `st'.objectIndex` maps to a
live object: the newly stored `oid` maps to `obj`, and all pre-existing
IDs retain their objects because `HashMap.insert` does not erase other keys. -/
theorem storeObject_preserves_objectIndexLive
    (st st' : SystemState)
    (oid : SeLe4n.ObjId)
    (obj : KernelObject)
    (hLive : objectIndexLive st)
    (hObjInv : st.objects.invExt)
    (hStep : storeObject oid obj st = .ok ((), st')) :
    objectIndexLive st' := by
  have hIdx := storeObject_objectIndex hStep
  unfold storeObject at hStep; cases hStep
  intro id hMem
  rw [hIdx] at hMem
  simp only [RHTable_getElem?_eq_get?]
  by_cases hEq : (oid == id) = true
  · have : oid = id := eq_of_beq hEq; subst this
    rw [RHTable.get_after_insert_eq _ _ _ hObjInv]; simp
  · rw [RHTable.get_after_insert_ne _ _ _ _ hEq hObjInv]
    have hOld : id ∈ st.objectIndex := by
      split at hMem
      · exact hMem
      · rcases List.mem_cons.mp hMem with h | h
        · exact absurd (by rw [h]; exact beq_self_eq_true _) hEq
        · exact h
    simpa [RHTable_getElem?_eq_get?] using hLive id hOld

-- ============================================================================
-- WS-UC UC2: the ghost bookkeeping agrees with the object table
-- ============================================================================

/-- WS-UC UC2: **the ghost bookkeeping agrees with the object table** — the
index lists exactly the stored IDs, each once; the index set holds exactly the
stored IDs; and the type table records each stored object's type and nothing
else; and the index set's and the type table's own table invariants hold, so a
store or a retire keeps them.  It holds on every reachable state: at boot, and
through every store (`storeObject_preserves_bookkeepingAgrees`), rewrite and
retire, so every kernel entry keeps it (`RunQueueLinkStage.bookkeeping`, the
22nd conjunct of `proofLayerInvariantBundle`).  It is what
lets the compiled kernel read the object table where the specification read a
ghost: the object count (`objectIndex_length`), membership and type.

WS-UC UC3: it also carries the object store's own sizing — the object and ASID
tables are at least boot-sized (`SystemState.tablesPresized`).  Every step that
keeps the agreement writes those tables with inserts, erases and in-place
updates, none of which shrinks a table, so the sizing rides on the same proofs,
and a reachable state's inserts never resize
(`SystemState.bookkeepingAgrees.objects_insert_eq_insertNoResize`).

This is the agreement without the object count bound: what the boot's builder
carries (`IntermediateState.hLifecycleConsistent`), whose inserts no capacity
check bounds.  A kernel state carries the bound too
(`SystemState.bookkeepingAgrees`). -/
structure SystemState.bookkeepingAgreesUnbounded (st : SystemState) : Prop where
  index : ∀ id, id ∈ st.objectIndex ↔ st.objects[id]? ≠ none
  nodup : st.objectIndex.Nodup
  indexSet : ∀ id, st.objectIndexSet.contains id = true ↔ st.objects[id]? ≠ none
  types : SystemState.objectTypeMetadataConsistent st
  indexSetInv : st.objectIndexSet.table.invExtK
  typesInv : st.lifecycle.objectTypes.invExtK
  presized : st.tablesPresized

/-- The agreement reads no id pool. -/
theorem SystemState.bookkeepingAgreesUnbounded.withIdPools {st : SystemState}
    (h : st.bookkeepingAgreesUnbounded) (pools : Array ObjIdPool) :
    ({ st with idPools := pools } : SystemState).bookkeepingAgreesUnbounded :=
  ⟨h.index, h.nodup, h.indexSet, h.types, h.indexSetInv, h.typesInv,
    ⟨h.presized.objectsBootSized⟩⟩

/-- **WS-SX SX53.1 (D87): the id pools' ranges are placed** — no two meet, and
none holds the sentinel or an interrupt node's reserved id.  It reads the
ranges alone, which a draw and a return keep (`drawObjIds_extent`,
`returnObjId_extent`); the boot checks it of the configured ranges
(`objIdRangesPlaced`). -/
structure idPoolsPlaced (pools : Array ObjIdPool) : Prop where
  disjoint : ∀ (k l : Nat) (p q : ObjIdPool), pools[k]? = some p → pools[l]? = some q → k ≠ l →
    p.base + p.size ≤ q.base ∨ q.base + q.size ≤ p.base
  clear : ∀ (k : Nat) (p : ObjIdPool), pools[k]? = some p → 0 < p.base ∧
    ∀ x : SeLe4n.ObjId, p.base ≤ x.toNat → x.toNat < p.base + p.size →
      isIrqNodeObjId InterruptLineSet.capacity x = false

/-- Pools with the ranges of placed pools are placed. -/
theorem idPoolsPlaced.of_extent {pools pools' : Array ObjIdPool} (h : idPoolsPlaced pools)
    (hE : ∀ k : Nat, (pools'[k]?).map ObjIdPool.extent = (pools[k]?).map ObjIdPool.extent) :
    idPoolsPlaced pools' := by
  have get : ∀ (k : Nat) (p' : ObjIdPool), pools'[k]? = some p' →
      ∃ p, pools[k]? = some p ∧ p'.base = p.base ∧ p'.size = p.size := by
    intro k p' hp
    have e := hE k
    rw [hp] at e
    cases hq : pools[k]? with
    | none => rw [hq] at e; cases e
    | some p =>
      rw [hq] at e
      simp only [Option.map_some, Option.some.injEq, ObjIdPool.extent, Prod.mk.injEq] at e
      exact ⟨p, rfl, e.1, e.2⟩
  refine ⟨fun k l p' q' hp hq hkl => ?_, fun k p' hp => ?_⟩
  · obtain ⟨p, hpOld, hb, hs⟩ := get k p' hp
    obtain ⟨q, hqOld, hb', hs'⟩ := get l q' hq
    rw [hb, hs, hb', hs']; exact h.disjoint k l p q hpOld hqOld hkl
  · obtain ⟨p, hpOld, hb, hs⟩ := get k p' hp
    rw [hb, hs]; exact h.clear k p hpOld

/-- **WS-SX SX53.1 (D87): every free id is held by no object** — what lets a
retype window take the ids it draws without checking them. -/
def SystemState.idPoolsFresh (st : SystemState) : Prop :=
  ∀ (k : Nat) (p : ObjIdPool), st.idPools[k]? = some p → ∀ x ∈ p.free.toList,
    st.objects[x]? = none

/-- **The pools are fresh after a step that keeps them and stores at no key
that was empty.** -/
theorem SystemState.idPoolsFresh.of_absent {st st' : SystemState} (h : st.idPoolsFresh)
    (hP : st'.idPools = st.idPools)
    (hA : ∀ x : SeLe4n.ObjId, st.objects[x]? = none → st'.objects[x]? = none) :
    st'.idPoolsFresh := fun k p hp x hx => hA x (h k p (hP ▸ hp) x hx)

/-- **WS-SX SX53.1 part 3 (D87): the objects and the free ids fit the table** —
every object stored and every id a retype can still draw, together, at most
`maxObjects`.  It is the count a label's range is the quota of: a window adds
an object for each id it draws, so the store never outgrows the table without
a check of the global count. -/
def SystemState.idPoolsCounted (st : SystemState) : Prop :=
  st.objectIndex.length + idPoolsFreeCount st.idPools ≤ maxObjects

/-- **WS-SX SX53.1 (D87): the bookkeeping agrees, and the id pools are sound
and count the table** — the 22nd conjunct of `proofLayerInvariantBundle`.
Every free id is held by no object (`poolsFresh`) and the ranges are placed
(`poolsPlaced`), so the ids a retype window draws are fresh, distinct, clear
of the reserved ids and outside every other range.  The objects and the free
ids together fit the table (`poolsCounted`), so the table holds at most
`maxObjects` objects (`SystemState.bookkeepingAgrees.countBounded`) with no
global count check: a window refuses a range short of free ids, and stores an
object for each id it draws.  A step that adds no object and keeps the pools
keeps all three; a window's carves store at the ids it draws, which the draw
then takes out of the pool
(`untypedRetypeWindowResult_preserves_bookkeepingAgrees`), and an erase returns
the id it erases (`withObjectErased_preserves_bookkeepingAgrees`). -/
structure SystemState.bookkeepingAgrees (st : SystemState) : Prop
    extends toUnbounded : SystemState.bookkeepingAgreesUnbounded st where
  poolsFresh : st.idPoolsFresh
  poolsPlaced : idPoolsPlaced st.idPools
  poolsCounted : st.idPoolsCounted

/-- WS-UC UC2: the boot's empty state's bookkeeping agrees: every table is empty
(WS-UC UC3: and the object and ASID tables are boot-sized). -/
theorem SystemState.bootEmpty_bookkeepingAgrees :
    SystemState.bookkeepingAgrees (SystemState.bootEmpty ()) where
  index id := by
    have : (SystemState.bootEmpty ()).objects[id]? = none := by
      rw [SystemState.bootEmpty_objects]; exact RHTable.getElem?_empty _ _ _
    have hI : (SystemState.bootEmpty ()).objectIndex = [] := default_objectIndex
    rw [hI, this]; simp
  nodup := by
    have hI : (SystemState.bootEmpty ()).objectIndex = [] := default_objectIndex
    rw [hI]; exact List.nodup_nil
  indexSet id := by
    have : (SystemState.bootEmpty ()).objects[id]? = none := by
      rw [SystemState.bootEmpty_objects]; exact RHTable.getElem?_empty _ _ _
    have hS : (SystemState.bootEmpty ()).objectIndexSet = default := default_objectIndexSet
    simp only [this, ne_eq, not_true_eq_false, iff_false, hS]
    exact Bool.eq_false_iff.mp (RHSet.contains_empty id)
  types oid := by
    simp only [SystemState.lookupObjectTypeMeta]
    have h₁ : (SystemState.bootEmpty ()).lifecycle.objectTypes[oid]? = none := by
      show (default : SystemState).lifecycle.objectTypes[oid]? = none
      rw [default_objectTypes]; exact RHTable.getElem?_empty _ _ _
    have h₂ : (SystemState.bootEmpty ()).objects[oid]? = none := by
      rw [SystemState.bootEmpty_objects]; exact RHTable.getElem?_empty _ _ _
    rw [h₁, h₂]; rfl
  indexSetInv := default_allTablesInvExtK.2.2.2
  typesInv := default_allTablesInvExtK.2.1
  presized := SystemState.bootEmpty_tablesPresized
  poolsFresh _ _ hp := by
    have : (SystemState.bootEmpty ()).idPools = #[] := rfl
    rw [this] at hp; simp at hp
  poolsPlaced := by
    have : (SystemState.bootEmpty ()).idPools = #[] := rfl
    refine ⟨fun _ _ _ _ hp _ _ => ?_, fun _ _ hp => ?_⟩ <;> rw [this] at hp <;> simp at hp
  poolsCounted := by
    have hI : (SystemState.bootEmpty ()).objectIndex = [] := default_objectIndex
    have : (SystemState.bootEmpty ()).idPools = #[] := rfl
    unfold SystemState.idPoolsCounted idPoolsFreeCount
    rw [hI, this]; decide

/-- The boot's empty state's agreement, without the count bound: where the
builder starts. -/
theorem SystemState.bootEmpty_bookkeepingAgreesUnbounded :
    SystemState.bookkeepingAgreesUnbounded (SystemState.bootEmpty ()) :=
  SystemState.bootEmpty_bookkeepingAgrees.toUnbounded

/-- WS-UC UC2: **the index is as long as the object table is large** on a state
whose bookkeeping agrees: what lets every fuel the specification took from
the index's length read `objects.size`. -/
theorem SystemState.bookkeepingAgreesUnbounded.objectIndex_length {st : SystemState}
    (h : SystemState.bookkeepingAgreesUnbounded st)
    (hK : st.objects.invExtK) : st.objectIndex.length = st.objects.size := by
  apply Nat.le_antisymm
  · exact RHTable.length_le_size_of_nodup_present st.objects hK.1 _ h.nodup
      (fun k hk => by simpa [RHTable_getElem?_eq_get?] using (h.index k).mp hk)
  · have hInj : ∀ a b : SeLe4n.ObjId, a.val = b.val → a = b := fun a b e => SeLe4n.ObjId.ext e
    have hS := RHTable.size_le_length_of_keys_mem (fun o : SeLe4n.ObjId => o.val) hInj
      (st.objectIndex.map (·.val)) (List.Pairwise.map _ (fun a b hab e => hab (hInj a b e)) h.nodup)
      st.objects hK.1 hK.2.1 (fun k v hkv => List.mem_map.mpr
        ⟨k, (h.index k).mpr (by simp [RHTable_getElem?_eq_get?, hkv]), rfl⟩)
    simpa using hS

/-- WS-UC UC2: **the bookkeeping still agrees after a step that keeps the ghosts
and the stored IDs**, given the type table still agrees: what every in-place
step (a thread write, a run-queue link, a taint word) discharges. -/
theorem SystemState.bookkeepingAgreesUnbounded.of_frame {st st' : SystemState}
    (h : SystemState.bookkeepingAgreesUnbounded st)
    (hI : st'.objectIndex = st.objectIndex) (hS : st'.objectIndexSet = st.objectIndexSet)
    (hP : ∀ x : SeLe4n.ObjId, (st'.objects[x]?).isSome = (st.objects[x]?).isSome)
    (hT : SystemState.objectTypeMetadataConsistent st')
    (hTI : st'.lifecycle.objectTypes = st.lifecycle.objectTypes := by first | rfl | assumption)
    (hOC : st.objects.capacity ≤ st'.objects.capacity := by capacity_kept) :
    SystemState.bookkeepingAgreesUnbounded st' where
  index id := by
    rw [hI, h.index id, ← Option.isSome_iff_ne_none, ← Option.isSome_iff_ne_none, hP]
  nodup := hI ▸ h.nodup
  indexSet id := by
    rw [hS, h.indexSet id, ← Option.isSome_iff_ne_none, ← Option.isSome_iff_ne_none, hP]
  types := hT
  indexSetInv := hS ▸ h.indexSetInv
  typesInv := hTI ▸ h.typesInv
  presized := ⟨Nat.le_trans h.presized.objectsBootSized hOC⟩

/-- The agreement and its count bound after a step that keeps the ghosts and
the stored IDs: the index is the pre-state's, so the bound is too. -/
theorem SystemState.bookkeepingAgrees.of_frame {st st' : SystemState}
    (h : SystemState.bookkeepingAgrees st)
    (hI : st'.objectIndex = st.objectIndex) (hS : st'.objectIndexSet = st.objectIndexSet)
    (hP : ∀ x : SeLe4n.ObjId, (st'.objects[x]?).isSome = (st.objects[x]?).isSome)
    (hT : SystemState.objectTypeMetadataConsistent st')
    (hTI : st'.lifecycle.objectTypes = st.lifecycle.objectTypes := by first | rfl | assumption)
    (hOC : st.objects.capacity ≤ st'.objects.capacity := by capacity_kept)
    (hPl : st'.idPools = st.idPools := by first | rfl | assumption) :
    SystemState.bookkeepingAgrees st' :=
  { toUnbounded :=
      h.toUnbounded.of_frame hI hS hP hT hTI hOC
    poolsFresh := h.poolsFresh.of_absent hPl fun x hx => by
      have e := hP x; rw [hx] at e; simpa using e
    poolsPlaced := hPl ▸ h.poolsPlaced
    poolsCounted := by unfold SystemState.idPoolsCounted; rw [hI, hPl]; exact h.poolsCounted }

/-- WS-UC UC2: **the stored object IDs, read from the object table** — the
executable reading of the ghost index, in the table's slot order.  On a state
whose bookkeeping agrees it is a permutation of the index
(`SystemState.bookkeepingAgrees.objectIds_perm`), so a walk whose result does
not depend on order may read either. -/
def SystemState.objectIds (st : SystemState) : List SeLe4n.ObjId :=
  st.objects.toList.map Prod.fst

theorem SystemState.bookkeepingAgreesUnbounded.objectIds_perm {st : SystemState}
    (h : SystemState.bookkeepingAgreesUnbounded st) (hInv : st.objects.invExt) :
    st.objectIds.Perm st.objectIndex :=
  SeLe4n.Model.perm_of_nodup_of_mem_iff (SeLe4n.Model.toList_keys_nodup _ hInv) h.nodup
    fun a => by
      rw [SystemState.objectIds, SeLe4n.Model.mem_toList_keys_iff _ hInv, h.index a]
      exact Iff.rfl

/-- WS-UC UC2: a stored ID is in the index set on a state whose bookkeeping
agrees, and an ID the object table does not hold is not. -/
theorem SystemState.bookkeepingAgreesUnbounded.contains_iff {st : SystemState}
    (h : SystemState.bookkeepingAgreesUnbounded st)
    (id : SeLe4n.ObjId) :
    st.objectIndexSet.contains id = (st.objects[id]?).isSome := by
  have := h.indexSet id
  cases hc : st.objectIndexSet.contains id <;> cases ho : st.objects[id]? <;> simp_all

/-- **The object table holds as many objects as the index lists**, on a state
whose bookkeeping agrees: its entries are a permutation of the index
(`objectIds_perm`). -/
theorem SystemState.bookkeepingAgreesUnbounded.objects_size_eq {st : SystemState}
    (h : SystemState.bookkeepingAgreesUnbounded st) (hInv : st.objects.invExt) :
    st.objects.size = st.objectIndex.length := by
  rw [← SeLe4n.Model.toList_length st.objects hInv, ← (h.objectIds_perm hInv).length_eq,
    SystemState.objectIds, List.length_map]

/-- **The index holds at most `maxObjects` objects**, by the counting
argument: the objects and the free ids together fit the table
(`SystemState.idPoolsCounted`). -/
theorem SystemState.bookkeepingAgrees.countBounded {st : SystemState}
    (h : SystemState.bookkeepingAgrees st) : st.objectIndex.length ≤ maxObjects :=
  Nat.le_trans (Nat.le_add_right _ _) h.poolsCounted

/-- **The object table holds at most `maxObjects` objects** on a state whose
bookkeeping agrees (`objectCountBounded`). -/
theorem SystemState.bookkeepingAgrees.objects_size_le {st : SystemState}
    (h : SystemState.bookkeepingAgrees st) (hInv : st.objects.invExt) :
    st.objects.size ≤ maxObjects :=
  h.objects_size_eq hInv ▸ h.countBounded

/-- WS-UC UC2: **a step that moves no bookkeeping** — it writes none of the
three ghosts and keeps every slot's kind: an empty slot stays empty and a stored
object keeps its type.  Every step that writes objects in place (a thread or
context field, a run-queue link, a taint word) is one, and it keeps the
agreement (`SystemState.bookkeepingAgrees.of_kept`). -/
structure SystemState.BookkeepingKept (st' st : SystemState) : Prop where
  index : st'.objectIndex = st.objectIndex
  indexSet : st'.objectIndexSet = st.objectIndexSet
  types : st'.lifecycle.objectTypes = st.lifecycle.objectTypes
  kinds : ∀ x : SeLe4n.ObjId, (st'.objects[x]?).map KernelObject.objectType =
    (st.objects[x]?).map KernelObject.objectType
  /-- WS-UC UC3: the object table does not shrink. -/
  objectsCapacity : st.objects.capacity ≤ st'.objects.capacity
  /-- WS-SX SX53.1 (D87): the id pools read as they did. -/
  pools : st'.idPools = st.idPools := by first | rfl | assumption

theorem SystemState.BookkeepingKept.refl (st : SystemState) : SystemState.BookkeepingKept st st :=
  ⟨rfl, rfl, rfl, fun _ => rfl, Nat.le_refl _, rfl⟩

theorem SystemState.BookkeepingKept.trans {st st' st'' : SystemState}
    (h2 : SystemState.BookkeepingKept st'' st') (h1 : SystemState.BookkeepingKept st' st) :
    SystemState.BookkeepingKept st'' st :=
  ⟨h2.index.trans h1.index, h2.indexSet.trans h1.indexSet, h2.types.trans h1.types,
    fun x => (h2.kinds x).trans (h1.kinds x), Nat.le_trans h1.objectsCapacity h2.objectsCapacity,
    h2.pools.trans h1.pools⟩

/-- A step that writes no object and none of the ghosts moves no bookkeeping. -/
theorem SystemState.BookkeepingKept.of_objects_eq {st st' : SystemState}
    (hO : st'.objects = st.objects) (hI : st'.objectIndex = st.objectIndex)
    (hS : st'.objectIndexSet = st.objectIndexSet)
    (hT : st'.lifecycle.objectTypes = st.lifecycle.objectTypes)
    (hPl : st'.idPools = st.idPools := by first | rfl | assumption) :
    SystemState.BookkeepingKept st' st :=
  ⟨hI, hS, hT, fun x => by rw [hO], by rw [hO]; exact Nat.le_refl _, hPl⟩

/-- A step whose objects agree, through a kind-keeping reading `f`, with the old
ones at every key — and which writes none of the ghosts — moves no bookkeeping. -/
theorem SystemState.BookkeepingKept.of_map {st st' : SystemState} (f : KernelObject → KernelObject)
    (hf : ∀ o, (f o).objectType = o.objectType)
    (hA : ∀ k : SeLe4n.ObjId, (st'.objects[k]?).map f = (st.objects[k]?).map f)
    (hI : st'.objectIndex = st.objectIndex) (hS : st'.objectIndexSet = st.objectIndexSet)
    (hT : st'.lifecycle.objectTypes = st.lifecycle.objectTypes)
    (hOC : st.objects.capacity ≤ st'.objects.capacity := by capacity_kept)
    (hPl : st'.idPools = st.idPools := by first | rfl | assumption) :
    SystemState.BookkeepingKept st' st :=
  ⟨hI, hS, hT, fun x => by
    have e := congrArg (Option.map KernelObject.objectType) (hA x)
    simpa only [Option.map_map, Function.comp_def, hf] using e, hOC, hPl⟩

theorem SystemState.BookkeepingKept.of_kindPreserving {st st' : SystemState}
    (h : kindPreservingWrite st st') : SystemState.BookkeepingKept st' st :=
  ⟨h.ghosts.index, h.ghosts.indexSet, h.ghosts.types, fun x => by
    rcases h x with e | ⟨pre, post, hp, hq, ht, -⟩
    · rw [e]
    · rw [hp, hq]; simp [ht], h.ghosts.objectsCapacity, h.ghosts.pools⟩

/-- A step that moves no bookkeeping keeps every empty key empty. -/
theorem SystemState.BookkeepingKept.absent {st st' : SystemState}
    (k : SystemState.BookkeepingKept st' st) (x : SeLe4n.ObjId) (hx : st.objects[x]? = none) :
    st'.objects[x]? = none := by
  have e := k.kinds x
  rw [hx] at e
  cases h : st'.objects[x]? with
  | none => rfl
  | some _ => rw [h] at e; cases e

/-- WS-UC UC2: **the bookkeeping still agrees after a step that moves none of
it.** -/
theorem SystemState.bookkeepingAgreesUnbounded.of_kept {st st' : SystemState}
    (h : SystemState.bookkeepingAgreesUnbounded st) (k : SystemState.BookkeepingKept st' st) :
    SystemState.bookkeepingAgreesUnbounded st' :=
  have hP : ∀ x : SeLe4n.ObjId, (st'.objects[x]?).isSome = (st.objects[x]?).isSome := fun x => by
    rw [← Option.isSome_map (f := KernelObject.objectType), k.kinds x, Option.isSome_map]
  { index := fun id => by
      rw [k.index, h.index id, ← Option.isSome_iff_ne_none, ← Option.isSome_iff_ne_none, hP]
    nodup := k.index ▸ h.nodup
    indexSet := fun id => by
      rw [k.indexSet, h.indexSet id, ← Option.isSome_iff_ne_none, ← Option.isSome_iff_ne_none, hP]
    types := fun oid => by
      simp only [SystemState.lookupObjectTypeMeta] at *
      rw [k.types, k.kinds oid]; exact h.types oid
    indexSetInv := k.indexSet ▸ h.indexSetInv
    typesInv := k.types ▸ h.typesInv
    presized := ⟨Nat.le_trans h.presized.objectsBootSized k.objectsCapacity⟩ }

/-- WS-UC UC2: **the bookkeeping still agrees after a step that moves none of
it**; WS-SX SX53.1 (D87): the pools with it, since it keeps them and every
empty key empty. -/
theorem SystemState.bookkeepingAgrees.of_kept {st st' : SystemState}
    (h : SystemState.bookkeepingAgrees st) (k : SystemState.BookkeepingKept st' st) :
    SystemState.bookkeepingAgrees st' :=
  { toUnbounded := h.toUnbounded.of_kept k
    poolsFresh := h.poolsFresh.of_absent k.pools k.absent
    poolsPlaced := k.pools ▸ h.poolsPlaced
    poolsCounted := by unfold SystemState.idPoolsCounted; rw [k.index, k.pools]; exact h.poolsCounted }

/-- A step that writes no object and none of the ghosts keeps the agreement. -/
theorem SystemState.bookkeepingAgrees.of_objects_ghosts {st st' : SystemState}
    (h : SystemState.bookkeepingAgrees st) (hO : st'.objects = st.objects)
    (hG : SystemState.ghostsKept st' st) : SystemState.bookkeepingAgrees st' :=
  h.of_kept (.of_objects_eq hO hG.index hG.indexSet hG.types hG.pools)

/-- WS-UC UC2: `storeObject` keeps the bookkeeping in agreement. -/
theorem storeObject_preserves_bookkeepingAgreesUnbounded
    (st st' : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject)
    (h : SystemState.bookkeepingAgreesUnbounded st)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok ((), st')) :
    SystemState.bookkeepingAgreesUnbounded st' := by
  have hSetInv := h.indexSetInv.1
  have hIdx := storeObject_objectIndex hStore
  have hSet := storeObject_objectIndexSet hStore
  have hTypes := storeObject_preserves_objectTypeMetadataConsistent st st' id obj h.types
    hObjInv h.typesInv.1 hStore
  have hObjs : ∀ k : SeLe4n.ObjId, st'.objects[k]? = (st.objects.insert id obj)[k]? := by
    unfold storeObject at hStore; cases hStore; intro k; rfl
  have hAt : ∀ k, st'.objects[k]? ≠ none ↔ (k = id ∨ st.objects[k]? ≠ none) := by
    intro k
    rw [hObjs k]
    simp only [RHTable_getElem?_eq_get?]
    by_cases hk : (id == k) = true
    · have := eq_of_beq hk; subst this
      rw [RHTable.get_after_insert_eq _ _ _ hObjInv]; simp
    · rw [RHTable.get_after_insert_ne _ _ _ _ hk hObjInv]
      have : k ≠ id := fun e => hk (by rw [e]; exact beq_self_eq_true _)
      simp [this]
  refine ⟨fun k => ?_, ?_, fun k => ?_, hTypes, ?_, ?_,
    ⟨Nat.le_trans h.presized.objectsBootSized (storeObject_capacity_le hStore)⟩⟩
  · rw [hIdx, hAt k]
    split
    · next hS =>
      rw [h.index k]
      constructor
      · exact Or.inr
      · rintro (rfl | hk)
        · simpa [Option.isSome_iff_ne_none] using hS
        · exact hk
    · rw [List.mem_cons, h.index k]
  · rw [hIdx]
    split
    · exact h.nodup
    · next hS =>
      refine List.nodup_cons.mpr ⟨fun hm => ?_, h.nodup⟩
      have := (h.index id).mp hm
      simp [Option.isSome_iff_ne_none] at hS
      exact this hS
  · rw [hSet, hAt k]
    split
    · next hS =>
      rw [h.indexSet k]
      constructor
      · exact Or.inr
      · rintro (rfl | hk)
        · simpa [Option.isSome_iff_ne_none] using hS
        · exact hk
    · by_cases hk : (id == k) = true
      · have := eq_of_beq hk; subst this
        simp [RHSet.contains_insert_self _ _ hSetInv]
      · rw [RHSet.contains_insert_ne _ _ _ hk hSetInv, h.indexSet k]
        have : k ≠ id := fun e => hk (by rw [e]; exact beq_self_eq_true _)
        simp [this]
  · rw [hSet]; split
    · exact h.indexSetInv
    · exact RHSet.insert_preserves_invExtK _ _ h.indexSetInv
  · rw [storeObject_objectTypes hStore]; split
    · exact h.typesInv
    · exact RHTable.insert_preserves_invExtK _ _ _ h.typesInv

/-- **A store over a stored key keeps every empty key empty.** -/
theorem storeObject_absent_of_some {st st' : SystemState} {id x : SeLe4n.ObjId}
    {obj : KernelObject} (hStore : storeObject id obj st = .ok ((), st'))
    (hObjInv : st.objects.invExt) (hSome : (st.objects[id]?).isSome)
    (hx : st.objects[x]? = none) : st'.objects[x]? = none := by
  have hne : x ≠ id := fun e => by rw [e] at hx; rw [hx] at hSome; cases hSome
  rw [storeObject_objects_ne _ _ _ _ _ hne hObjInv hStore]; exact hx

/-- **A store over a stored key keeps the bookkeeping in agreement, bounded,
and the pools sound**: it keeps the index, the pools and every empty key empty.
A store at a new key is a retype window's carve, whose id the window then
draws (`untypedRetypeWindow_preserves_bookkeepingAgrees`). -/
theorem storeObject_preserves_bookkeepingAgrees
    (st st' : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject)
    (h : SystemState.bookkeepingAgrees st)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok ((), st'))
    (hSome : (st.objects[id]?).isSome) :
    SystemState.bookkeepingAgrees st' :=
  { toUnbounded := storeObject_preserves_bookkeepingAgreesUnbounded st st' id obj h.toUnbounded
      hObjInv hStore
    poolsFresh := h.poolsFresh.of_absent (storeObject_idPools hStore) fun _ hx =>
      storeObject_absent_of_some hStore hObjInv hSome hx
    poolsPlaced := storeObject_idPools hStore ▸ h.poolsPlaced
    poolsCounted := by
      unfold SystemState.idPoolsCounted
      rw [storeObject_existing_preserves_objectIndex_length st st' id obj hSome hStore,
        storeObject_idPools hStore]
      exact h.poolsCounted }

/-- A store over a stored key keeps the bookkeeping in agreement and bounded. -/
theorem storeObject_preserves_bookkeepingAgrees_of_some
    {st st' : SystemState} {id : SeLe4n.ObjId} {obj old : KernelObject}
    (h : SystemState.bookkeepingAgrees st) (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok ((), st')) (hOld : st.objects[id]? = some old) :
    SystemState.bookkeepingAgrees st' :=
  storeObject_preserves_bookkeepingAgrees st st' id obj h hObjInv hStore (by rw [hOld]; rfl)

/-- WS-UC UC2: **a store over an object of the same kind moves no
bookkeeping**: the key is already indexed, and its type does not change. -/
theorem SystemState.BookkeepingKept.storeObject_sameKind {st st' : SystemState} {id : SeLe4n.ObjId}
    {obj old : KernelObject} (hStore : storeObject id obj st = .ok ((), st'))
    (hOld : st.objects[id]? = some old) (hK : old.objectType = obj.objectType)
    (hObjInv : st.objects.invExt) : SystemState.BookkeepingKept st' st := by
  have hIdx := storeObject_objectIndex hStore
  have hSet := storeObject_objectIndexSet hStore
  have hTy := storeObject_objectTypes hStore
  have hKeep : storeKeepsKind st id obj.objectType = true := by
    unfold storeKeepsKind; rw [hOld]; simp [hK]
  rw [hOld] at hIdx hSet
  rw [hKeep] at hTy
  refine ⟨by simpa using hIdx, by simpa using hSet, by simpa using hTy, fun x => ?_,
    storeObject_capacity_le hStore, storeObject_idPools hStore⟩
  unfold storeObject at hStore; cases hStore
  simp only [RHTable_getElem?_eq_get?]
  by_cases hx : (id == x) = true
  · have := eq_of_beq hx; subst this
    rw [RHTable.get_after_insert_eq _ _ _ hObjInv]
    simp only [RHTable_getElem?_eq_get?] at hOld
    rw [hOld]; simp [hK]
  · rw [RHTable.get_after_insert_ne _ _ _ _ hx hObjInv]

-- ============================================================================
-- The in-place rewrite — a store write that carries no bookkeeping, by proof
-- ============================================================================

/-- The object kinds whose only *derived* bookkeeping is the kind itself.

`storeObject` maintains two things beside the object table: the object index
(`objectIndex` / `objectIndexSet`) and the kind table (`lifecycle.objectTypes`).
Rewriting an existing object of an unchanged kind leaves both exactly as they
are.  VSpace roots have their own in-place write (`storeVSpaceRootWith`), and
every neutral kind may be rewritten in place
(`SystemState.rewriteObject`) with the lookup the site already performed
standing as the proof that no bookkeeping moves.  CNodes are not neutral
either, and since `v0.35.78` not for a bookkeeping reason — the
capability-reference table their slots used to feed is retired — but because
no writer needs the rewrite: every capability operation stores the CNode it
looked up, and that store is `O(1)` now.  Admitting the kind would add a second
CNode write path with no consumer.

Enumerated constructor by constructor rather than with a wildcard: a kind added
to `KernelObjectType` fails to elaborate here until it is classified, where a
wildcard would classify it neutral by default — the fail-open direction. -/
def KernelObjectType.rewriteNeutral : KernelObjectType → Bool
  | .tcb => true
  | .endpoint => true
  | .notification => true
  | .cnode => false
  | .vspaceRoot => false
  | .untyped => true
  | .schedContext => true
  | .reply => true
  | .frame => true
  | .pageTable => true
  -- WS-SX SX53.2 part 8: a pool's array is what the ASID lookup reads, and its
  -- writes are the pool's own (`SystemState.withAsidEntry`).
  | .asidPool => false

/-- `storeObject` never refuses: it is `.ok` at the bookkeeping-carrying record
by definition.  Stated so a pure spelling of the store can *eliminate* its error
arm rather than default it (`SystemState.withObjectStored`). -/
theorem storeObject_isOk (st : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject) :
    ∃ st', storeObject id obj st = .ok ((), st') :=
  ⟨_, rfl⟩

namespace SystemState

/-- `new` may be written over key `id` **in place**: the key already holds an
object of the same kind, and that kind is bookkeeping-neutral
(`KernelObjectType.rewriteNeutral`).

This is the precondition every raw `objects.insert` in the kernel relied on
without stating it: a site that looked an object up, record-updated it and
wrote it back was performing exactly this rewrite, and the lookup it performed
is the witness.  Stated as a proposition so that `rewriteObject` can *take*
it — a rewrite with no witness is a store, and a store maintains the
bookkeeping. -/
def rewriteAdmissible (st : SystemState) (id : SeLe4n.ObjId) (new : KernelObject) : Prop :=
  ∃ old, st.objects[id]? = some old ∧
    old.objectType = new.objectType ∧ new.objectType.rewriteNeutral = true

/-- Rewrite the object at `id` in place.

The body is the record update every raw writer spelled, and nothing more: the
proof argument is erased at code generation, so the executable is one table
insert — which is what makes this the primitive the hot scheduler and IPC paths
can afford where `storeObject`'s bookkeeping (a filter over every capability
reference, a second table insert, an index membership test) is not.  What the
argument buys is that *every* in-place rewrite in the kernel is one of these,
so the facts stated below of the primitive — the object index, the kind table,
the capability references and the ASID table are all **unchanged**,
unconditionally — are proved once rather than site by site, or (as before this
primitive existed) not at all.

A key that holds nothing, or an object of another kind, cannot be rewritten:
that is a store, and `withObjectStored` is its pure spelling.  A CNode or a
VSpace root cannot be rewritten either — their contents *are* bookkeeping. -/
@[inline] def rewriteObject (st : SystemState) (id : SeLe4n.ObjId) (new : KernelObject)
    (_h : st.rewriteAdmissible id new) : SystemState :=
  { st with objects := st.objects.insert id new }

-- The six neutral kinds: the typed lookup the site performed is the witness.

theorem rewriteAdmissible_tcb {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (h : st.getTcb? tid = some t) (t' : TCB) :
    st.rewriteAdmissible tid.toObjId (.tcb t') :=
  ⟨.tcb t, (getTcb?_eq_some_iff st tid t).mp h, rfl, rfl⟩

theorem rewriteAdmissible_schedContext {st : SystemState} {scId : SeLe4n.SchedContextId}
    {sc : SeLe4n.Kernel.SchedContext}
    (h : st.getSchedContext? scId = some sc) (sc' : SeLe4n.Kernel.SchedContext) :
    st.rewriteAdmissible scId.toObjId (.schedContext sc') :=
  ⟨.schedContext sc, (getSchedContext?_eq_some_iff st scId sc).mp h, rfl, rfl⟩

theorem rewriteAdmissible_reply {st : SystemState} {rid : SeLe4n.ReplyId}
    {r : SeLe4n.Kernel.Reply}
    (h : st.getReply? rid = some r) (r' : SeLe4n.Kernel.Reply) :
    st.rewriteAdmissible rid.toObjId (.reply r') :=
  ⟨.reply r, (getReply?_eq_some_iff st rid r).mp h, rfl, rfl⟩

theorem rewriteAdmissible_endpoint {st : SystemState} {id : SeLe4n.ObjId} {ep : Endpoint}
    (h : st.getEndpoint? id = some ep) (ep' : Endpoint) :
    st.rewriteAdmissible id (.endpoint ep') :=
  ⟨.endpoint ep, (getEndpoint?_eq_some_iff st id ep).mp h, rfl, rfl⟩

theorem rewriteAdmissible_notification {st : SystemState} {id : SeLe4n.ObjId}
    {n : Notification}
    (h : st.getNotification? id = some n) (n' : Notification) :
    st.rewriteAdmissible id (.notification n') :=
  ⟨.notification n, (getNotification?_eq_some_iff st id n).mp h, rfl, rfl⟩

theorem rewriteAdmissible_untyped {st : SystemState} {id : SeLe4n.ObjId} {ut : UntypedObject}
    (h : st.getUntyped? id = some ut) (ut' : UntypedObject) :
    st.rewriteAdmissible id (.untyped ut') :=
  ⟨.untyped ut, (getUntyped?_eq_some_iff st id ut).mp h, rfl, rfl⟩

/-- The typed rewrite of a page table is admissible where the store holds one. -/
theorem rewriteAdmissible_pageTable {st : SystemState} {id : SeLe4n.ObjId}
    {p : PageTableObject} (h : st.getPageTable? id = some p) (p' : PageTableObject) :
    st.rewriteAdmissible id (.pageTable p') :=
  ⟨.pageTable p, (getPageTable?_eq_some_iff st id p).mp h, rfl, rfl⟩

-- What the rewrite writes, and what it leaves alone (definitional).

theorem rewriteObject_objects (st : SystemState) (id : SeLe4n.ObjId) (new : KernelObject)
    (h : st.rewriteAdmissible id new) :
    (st.rewriteObject id new h).objects = st.objects.insert id new := rfl

/-- WS-UC UC3: a rewrite never shrinks the object table (`capacity_kept`). -/
@[simp] theorem le_rewriteObject_objects_capacity {n : Nat} (st : SystemState) (id : SeLe4n.ObjId)
    (new : KernelObject) (h : st.rewriteAdmissible id new) (hn : n ≤ st.objects.capacity) :
    n ≤ (st.rewriteObject id new h).objects.capacity :=
  RHTable.le_capacity_insert _ _ _ hn

/-- The rewrite is the object table and nothing else — every other field of the
state is the pre-state's, stated once for all of them.  A consumer that needs a
field this file gives no named frame for rewrites with this and reads the field
off the record. -/
theorem rewriteObject_eq_objects_update (st : SystemState) (id : SeLe4n.ObjId)
    (new : KernelObject) (h : st.rewriteAdmissible id new) :
    st.rewriteObject id new h = { st with objects := (st.rewriteObject id new h).objects } := rfl

theorem rewriteObject_scheduler (st : SystemState) (id : SeLe4n.ObjId) (new : KernelObject)
    (h : st.rewriteAdmissible id new) :
    (st.rewriteObject id new h).scheduler = st.scheduler := rfl

theorem rewriteObject_machine (st : SystemState) (id : SeLe4n.ObjId) (new : KernelObject)
    (h : st.rewriteAdmissible id new) :
    (st.rewriteObject id new h).machine = st.machine := rfl

theorem rewriteObject_lifecycle (st : SystemState) (id : SeLe4n.ObjId) (new : KernelObject)
    (h : st.rewriteAdmissible id new) :
    (st.rewriteObject id new h).lifecycle = st.lifecycle := rfl

theorem rewriteObject_objectIndex (st : SystemState) (id : SeLe4n.ObjId) (new : KernelObject)
    (h : st.rewriteAdmissible id new) :
    (st.rewriteObject id new h).objectIndex = st.objectIndex := rfl

theorem rewriteObject_objectIndexSet (st : SystemState) (id : SeLe4n.ObjId)
    (new : KernelObject) (h : st.rewriteAdmissible id new) :
    (st.rewriteObject id new h).objectIndexSet = st.objectIndexSet := rfl

theorem rewriteObject_asidPools (st : SystemState) (id : SeLe4n.ObjId) (new : KernelObject)
    (h : st.rewriteAdmissible id new) :
    (st.rewriteObject id new h).asidPools = st.asidPools := rfl

-- The table after the rewrite.

theorem rewriteObject_preserves_objects_invExt (st : SystemState) (id : SeLe4n.ObjId)
    (new : KernelObject) (h : st.rewriteAdmissible id new) (hInv : st.objects.invExt) :
    (st.rewriteObject id new h).objects.invExt :=
  RHTable.insert_preserves_invExt st.objects id new hInv

theorem rewriteObject_objects_self (st : SystemState) (id : SeLe4n.ObjId) (new : KernelObject)
    (h : st.rewriteAdmissible id new) (hInv : st.objects.invExt) :
    (st.rewriteObject id new h).objects[id]? = some new := by
  unfold rewriteObject
  simp only [RHTable_getElem?_eq_get?]
  exact RHTable.get_after_insert_eq st.objects id new hInv

theorem rewriteObject_objects_ne (st : SystemState) (id k : SeLe4n.ObjId) (new : KernelObject)
    (h : st.rewriteAdmissible id new) (hNe : id ≠ k) (hInv : st.objects.invExt) :
    (st.rewriteObject id new h).objects[k]? = st.objects[k]? := by
  unfold rewriteObject
  simp only [RHTable_getElem?_eq_get?]
  exact RHTable.get_after_insert_ne st.objects id k new (fun hb => hNe (eq_of_beq hb)) hInv

/-- WS-SX SX53.2 part 8: **a rewrite keeps every pool object**: a pool is no
neutral kind, so the rewrite is of no pool. -/
theorem rewriteObject_asidPoolAt? (st : SystemState) (id : SeLe4n.ObjId) (new : KernelObject)
    (h : st.rewriteAdmissible id new) (hInv : st.objects.invExt) (oid : SeLe4n.ObjId) :
    (st.rewriteObject id new h).asidPoolAt? oid = st.asidPoolAt? oid := by
  have h' := h
  obtain ⟨pre, hPre, hKind, hNeutral⟩ := h'
  by_cases e : id = oid
  · subst e
    unfold SystemState.asidPoolAt?
    rw [rewriteObject_objects_self st id new h hInv, hPre]
    cases new <;> cases pre <;>
      simp_all [KernelObject.objectType, KernelObjectType.rewriteNeutral]
  · unfold SystemState.asidPoolAt?
    rw [rewriteObject_objects_ne st id oid new h e hInv]

/-- WS-SX SX53.2 part 8: the in-place rewrite binds every ASID as it was. -/
theorem rewriteObject_asidLookup (st : SystemState) (id : SeLe4n.ObjId) (new : KernelObject)
    (h : st.rewriteAdmissible id new) (hInv : st.objects.invExt) :
    (st.rewriteObject id new h).asidLookup = st.asidLookup :=
  SystemState.asidLookup_congr
    (SystemState.asidPoolView_congr rfl (rewriteObject_asidPoolAt? st id new h hInv))

/-- WS-SX SX53.2 part 8: **a rewrite keeps every pool object**, under no
premise: the rewritten table is well formed when the table was. -/
theorem _root_.SeLe4n.Model.SystemState.poolsKeptFrom.rewriteObject (st : SystemState) (id : SeLe4n.ObjId)
    (new : KernelObject) (h : st.rewriteAdmissible id new) :
    SystemState.poolsKeptFrom (st.rewriteObject id new h) st := fun hInv =>
  ⟨rewriteObject_preserves_objects_invExt st id new h hInv,
    rewriteObject_asidPoolAt? st id new h hInv⟩

/-- **WS-RR RR8.16** (`v0.35.199`): **every `rewriteObject` is a
`kindPreservingWrite`, with no side condition at all.**

The in-place sibling of `storeObject_kindPreservingWrite`, and strictly cheaper:
a rewrite carries its own proof that the key holds an object of the replacement's
kind *and* that the kind is bookkeeping-neutral (`rewriteAdmissible`), and
`KernelObjectType.rewriteNeutral` is `false` at `.cnode` — so both of the store
lemma's hypotheses are already in the rewrite's proof argument.  That is the
whole difference between the two, and the reason they are separate lemmas rather
than one.

Stated here so register row 85's frame question has one answer per store
primitive, beside the primitive. -/
theorem rewriteObject_kindPreservingWrite (st : SystemState) (id : SeLe4n.ObjId)
    (new : KernelObject) (h : st.rewriteAdmissible id new) (hInv : st.objects.invExt)
    (hSlots : ∀ old, st.objects[id]? = some old → new.tcbSlots = old.tcbSlots)
    (hUntyped : ∀ old, st.objects[id]? = some old → new.untyped? = old.untyped?)
    (hBindings : ∀ old, st.objects[id]? = some old → new.bindingCodes = old.bindingCodes)
    (hBackLinks : ∀ old, st.objects[id]? = some old →
      new.tableBackLinks = old.tableBackLinks := by intro old _; cases old <;> rfl)
    (hMapping : ∀ old, st.objects[id]? = some old →
      new.mappingView = old.mappingView := by intro old _; cases old <;> rfl) :
    kindPreservingWrite st (st.rewriteObject id new h) := by
  refine ⟨fun k => ?_, ⟨rfl, rfl, rfl, by unfold rewriteObject; capacity_kept, rfl, rfl,
    SeLe4n.Model.SystemState.poolsKeptFrom.rewriteObject st id new h⟩⟩
  unfold SeLe4n.Model.kindPreservingWriteAt
  by_cases hEq : id = k
  · subst hEq
    have hAdm := h
    obtain ⟨pre, hPre, hKind, hNeutral⟩ := hAdm
    refine Or.inr ⟨pre, new, hPre, rewriteObject_objects_self st id new h hInv,
      hKind.symm, ?_, hSlots pre hPre, hUntyped pre hPre, hBindings pre hPre,
      hBackLinks pre hPre, hMapping pre hPre⟩
    intro hCn
    rw [hCn] at hNeutral
    exact absurd hNeutral (by simp [KernelObjectType.rewriteNeutral])
  · exact Or.inl (rewriteObject_objects_ne st id k new h hEq hInv)

/-- A rewrite of a thread that keeps its three space slots and their links is a
`kindPreservingWrite`. -/
theorem rewriteObject_tcb_kindPreservingWrite {st : SystemState} {tid : SeLe4n.ThreadId}
    {t : TCB} (h : st.getTcb? tid = some t) (t' : TCB) (hInv : st.objects.invExt)
    (hS : t'.spaceCells = t.spaceCells ∧ t'.spaceLinks = t.spaceLinks ∧
      t'.boundNotificationCode = t.boundNotificationCode)
    (hW : t'.taintWords = t.taintWords := by taint_words_kept) :
    kindPreservingWrite st (st.rewriteObject tid.toObjId (.tcb t') (rewriteAdmissible_tcb h t')) :=
  rewriteObject_kindPreservingWrite _ _ _ _ hInv (fun old hOld => by
    rw [(getTcb?_eq_some_iff st tid t).mp h] at hOld; cases hOld
    simp only [KernelObject.tcbSlots, hS.1, hS.2.1]) (fun old hOld => by
    rw [(getTcb?_eq_some_iff st tid t).mp h] at hOld; cases hOld; rfl)
    (fun old hOld => by
      rw [(getTcb?_eq_some_iff st tid t).mp h] at hOld; cases hOld
      simp only [KernelObject.bindingCodes, hS.2.2])
    (fun old hOld => by
      rw [(getTcb?_eq_some_iff st tid t).mp h] at hOld; cases hOld
      simp only [KernelObject.tableBackLinks, hW])
    fun old hOld => by
      rw [(getTcb?_eq_some_iff st tid t).mp h] at hOld; cases hOld; rfl

-- The bookkeeping, unconditionally.

theorem rewriteObject_preserves_objectCountBounded (st : SystemState) (id : SeLe4n.ObjId)
    (new : KernelObject) (h : st.rewriteAdmissible id new) (hInv : st.objects.invExt)
    (hB : objectCountBounded st) :
    objectCountBounded (st.rewriteObject id new h) := by
  obtain ⟨old, hOld, -, -⟩ := h
  exact Nat.le_trans (RHTable.size_insert_le_of_get? st.objects id new old hInv
    (by rw [← RHTable_getElem?_eq_get?]; exact hOld)) hB

theorem rewriteObject_preserves_objectIndexSetSync (st : SystemState) (id : SeLe4n.ObjId)
    (new : KernelObject) (h : st.rewriteAdmissible id new)
    (hS : objectIndexSetSync st) :
    objectIndexSetSync (st.rewriteObject id new h) :=
  hS

theorem rewriteObject_preserves_objectIndexSetComplete (st : SystemState)
    (id : SeLe4n.ObjId) (new : KernelObject) (h : st.rewriteAdmissible id new)
    (hInv : st.objects.invExt) (hC : objectIndexSetComplete st) :
    objectIndexSetComplete (st.rewriteObject id new h) := by
  intro oid hNe
  show st.objectIndexSet.contains oid = true
  by_cases hEq : id = oid
  · subst hEq
    obtain ⟨old, hOld, -, -⟩ := h
    exact hC id (by rw [hOld]; simp)
  · exact hC oid (by rwa [rewriteObject_objects_ne st id oid new h hEq hInv] at hNe)

theorem rewriteObject_preserves_objectIndexLive (st : SystemState) (id : SeLe4n.ObjId)
    (new : KernelObject) (h : st.rewriteAdmissible id new)
    (hInv : st.objects.invExt) (hL : objectIndexLive st) :
    objectIndexLive (st.rewriteObject id new h) := by
  intro k hMem
  have hMem' : k ∈ st.objectIndex := hMem
  by_cases hEq : id = k
  · subst hEq
    rw [rewriteObject_objects_self st id new h hInv]
    simp
  · rw [rewriteObject_objects_ne st id k new h hEq hInv]
    exact hL k hMem'

theorem rewriteObject_preserves_objectTypeMetadataConsistent (st : SystemState)
    (id : SeLe4n.ObjId) (new : KernelObject) (h : st.rewriteAdmissible id new)
    (hInv : st.objects.invExt) (hC : objectTypeMetadataConsistent st) :
    objectTypeMetadataConsistent (st.rewriteObject id new h) := by
  intro oid
  have hC' := hC oid
  simp only [lookupObjectTypeMeta] at hC' ⊢
  show st.lifecycle.objectTypes[oid]? = ((st.rewriteObject id new h).objects[oid]?).map _
  by_cases hEq : id = oid
  · subst hEq
    obtain ⟨old, hOld, hKind, -⟩ := h
    rw [rewriteObject_objects_self st id new ⟨old, hOld, hKind, by assumption⟩ hInv, hC', hOld]
    simp only [Option.map_some, hKind]
  · rw [rewriteObject_objects_ne st id oid new h hEq hInv]
    exact hC'

/-- WS-UC UC2: **an in-place rewrite moves no bookkeeping**: it writes none of
the ghosts, and the object it rewrites keeps its kind. -/
theorem rewriteObject_bookkeepingKept (st : SystemState)
    (id : SeLe4n.ObjId) (new : KernelObject) (h : st.rewriteAdmissible id new)
    (hInv : st.objects.invExt) :
    SystemState.BookkeepingKept (st.rewriteObject id new h) st :=
  ⟨rfl, rfl, rfl, fun k => by
    by_cases hEq : id = k
    · subst hEq
      obtain ⟨old, hOld, hTy, hN⟩ := h
      rw [rewriteObject_objects_self st id new ⟨old, hOld, hTy, hN⟩ hInv, hOld]
      simp [hTy]
    · rw [rewriteObject_objects_ne st id k new h hEq hInv],
    RHTable.capacity_le_insert _ _ _, rfl⟩

/-- WS-UC UC2: a rewrite keeps the bookkeeping in agreement: it writes one stored
key with an object of the same kind, so the stored IDs and their types are
unchanged. -/
theorem rewriteObject_preserves_bookkeepingAgrees (st : SystemState)
    (id : SeLe4n.ObjId) (new : KernelObject) (h : st.rewriteAdmissible id new)
    (hInv : st.objects.invExt) (hA : bookkeepingAgrees st) :
    bookkeepingAgrees (st.rewriteObject id new h) :=
  hA.of_kept (rewriteObject_bookkeepingKept st id new h hInv)


-- ----------------------------------------------------------------------------
-- The witnessed lookups: the typed read with its own equation
-- ----------------------------------------------------------------------------

/-- `getTcb?` with its own equation: `some ⟨t, h⟩` where `h : st.getTcb? tid = some t`,
`none` where `getTcb?` is `none` (`getTcbWitnessed?_val`).  Matched on the store
rather than on `getTcb?`, because the expected type names `getTcb? tid` and a
`match h : st.getTcb? tid with` would generalise it in the arms; and erased to
the value at code generation, so it costs exactly what `getTcb?` costs.

This is the lookup a site that rewrites what it read should perform: it matches
on **this**, hands `h` to `rewriteObject`, and stays a *plain* `match` — which
`simp only [site, getTcbWitnessed?_eq_some hT]` reduces.  A `match h : st.getTcb?
tid with` written at the site instead is a dependent matcher, and `simp` cannot
rewrite a discriminant that also occurs in the motive, so every consumer proof
would need a per-site equation lemma.  Among the sites that rewrite what they
read, the dependent match is confined to this one definition per kind, with one
equation lemma each; a theorem may still case on a lookup that way. -/
@[inline] def getTcbWitnessed? (st : SystemState) (tid : SeLe4n.ThreadId) :
    Option { t : TCB // st.getTcb? tid = some t } :=
  match hx : st.objects[tid.toObjId]? with
  | some (.tcb t) => some ⟨t, (getTcb?_eq_some_iff st tid t).mpr hx⟩
  | _ => none

theorem getTcbWitnessed?_eq_some {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (h : st.getTcb? tid = some t) :
    st.getTcbWitnessed? tid = some ⟨t, h⟩ := by
  have hx := (getTcb?_eq_some_iff st tid t).mp h
  unfold getTcbWitnessed?
  split
  · next t' hx' =>
      obtain rfl : t = t' := KernelObject.tcb.inj (Option.some.inj (hx.symm.trans hx'))
      rfl
  · next hne => exact absurd hx (hne t)

theorem getTcbWitnessed?_eq_none {st : SystemState} {tid : SeLe4n.ThreadId}
    (h : st.getTcb? tid = none) :
    st.getTcbWitnessed? tid = none := by
  unfold getTcbWitnessed?
  split
  · next t hx => exact absurd ((getTcb?_eq_some_iff st tid t).mpr hx) (by rw [h]; simp)
  · rfl

/-- The witnessed lookup IS the typed lookup, value for value. -/
theorem getTcbWitnessed?_val (st : SystemState) (tid : SeLe4n.ThreadId) :
    (st.getTcbWitnessed? tid).map Subtype.val = st.getTcb? tid := by
  unfold getTcbWitnessed?
  split
  · next t hx =>
      simp only [Option.map_some]
      exact ((getTcb?_eq_some_iff st tid t).mpr hx).symm
  · next hne =>
      simp only [Option.map_none]
      cases hG : st.getTcb? tid with
      | none => rfl
      | some t => exact absurd ((getTcb?_eq_some_iff st tid t).mp hG) (hne t)

/-- `getSchedContext?` with its own equation — `getTcbWitnessed?`'s twin, for the
same reason. -/
@[inline] def getSchedContextWitnessed? (st : SystemState) (scId : SeLe4n.SchedContextId) :
    Option { sc : SeLe4n.Kernel.SchedContext // st.getSchedContext? scId = some sc } :=
  match hx : st.objects[scId.toObjId]? with
  | some (.schedContext sc) => some ⟨sc, (getSchedContext?_eq_some_iff st scId sc).mpr hx⟩
  | _ => none

theorem getSchedContextWitnessed?_eq_some {st : SystemState} {scId : SeLe4n.SchedContextId}
    {sc : SeLe4n.Kernel.SchedContext} (h : st.getSchedContext? scId = some sc) :
    st.getSchedContextWitnessed? scId = some ⟨sc, h⟩ := by
  have hx := (getSchedContext?_eq_some_iff st scId sc).mp h
  unfold getSchedContextWitnessed?
  split
  · next sc' hx' =>
      obtain rfl : sc = sc' :=
        KernelObject.schedContext.inj (Option.some.inj (hx.symm.trans hx'))
      rfl
  · next hne => exact absurd hx (hne sc)

theorem getSchedContextWitnessed?_eq_none {st : SystemState} {scId : SeLe4n.SchedContextId}
    (h : st.getSchedContext? scId = none) :
    st.getSchedContextWitnessed? scId = none := by
  unfold getSchedContextWitnessed?
  split
  · next sc hx =>
      exact absurd ((getSchedContext?_eq_some_iff st scId sc).mpr hx) (by rw [h]; simp)
  · rfl

theorem getSchedContextWitnessed?_val (st : SystemState) (scId : SeLe4n.SchedContextId) :
    (st.getSchedContextWitnessed? scId).map Subtype.val = st.getSchedContext? scId := by
  unfold getSchedContextWitnessed?
  split
  · next sc hx =>
      simp only [Option.map_some]
      exact ((getSchedContext?_eq_some_iff st scId sc).mpr hx).symm
  · next hne =>
      simp only [Option.map_none]
      cases hG : st.getSchedContext? scId with
      | none => rfl
      | some sc => exact absurd ((getSchedContext?_eq_some_iff st scId sc).mp hG) (hne sc)

-- ----------------------------------------------------------------------------
-- The typed read-modify-write over a rewrite: the lookup is the witness
-- ----------------------------------------------------------------------------

/-- Rewrite the TCB at `tid` in place through `f`; the identity when `tid`
resolves to no TCB.  The witnessed lookup is performed once and is the
rewrite's own witness — the shape every scheduler and IPC site spelled as a
`match` on `getTcb?` around a raw insert, and computationally the same code.
A site whose looked-up value is used for more than the write matches on
`getTcbWitnessed?` itself and calls `rewriteObject` directly. -/
@[inline] def updateTcb (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB) :
    SystemState :=
  match st.getTcbWitnessed? tid with
  | some ⟨t, h⟩ => st.rewriteObject tid.toObjId (.tcb (f t)) (rewriteAdmissible_tcb h (f t))
  | none => st

theorem updateTcb_eq_of_some {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (h : st.getTcb? tid = some t) (f : TCB → TCB) :
    st.updateTcb tid f = { st with objects := st.objects.insert tid.toObjId (.tcb (f t)) } := by
  unfold updateTcb
  rw [getTcbWitnessed?_eq_some h]
  rfl

/-- WS-ZA ZA5.2: a typed rewrite of a stored TCB to `f` of itself is
`updateTcb`, so a compiled form can write it in its slot. -/
theorem rewriteObject_tcb_eq_updateTcb {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (h : st.getTcb? tid = some t) (f : TCB → TCB)
    (hAdm : st.rewriteAdmissible tid.toObjId (.tcb (f t))) :
    st.rewriteObject tid.toObjId (.tcb (f t)) hAdm = st.updateTcb tid f := by
  rw [updateTcb_eq_of_some h]; rfl

theorem updateTcb_eq_self_of_none {st : SystemState} {tid : SeLe4n.ThreadId}
    (h : st.getTcb? tid = none) (f : TCB → TCB) :
    st.updateTcb tid f = st := by
  unfold updateTcb
  rw [getTcbWitnessed?_eq_none h]

/-- WS-ZA ZA1.6: **the object at `id` updated in its slot**, the state record
written in place.  Specialised at each call site, so `f` is compiled in and the
state record is the one this function received: the caller's own record update,
inlined among its other reads of the state, is where the compiler stops reusing
it. -/
@[specialize] def modifyObject (st : SystemState) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : SystemState :=
  { st with objects := st.objects.modify id f }

/-- WS-ZA ZA5.4: **the object at `id` rewritten in its slot by an update that
leaves every object as it is** (one that moves a `Squash` field, logically one
value, between objects): the key's slot is written in place when it is found,
and the state is unchanged (`modifyObjectInPlace_of_id`). -/
@[specialize] def modifyObjectInPlace (st : SystemState) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : SystemState :=
  { st with objects := st.objects.modifyInPlace id f }

theorem modifyObjectInPlace_of_id (st : SystemState) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (hf : ∀ o, f o = o) :
    st.modifyObjectInPlace id f = st := by
  unfold modifyObjectInPlace
  rw [SeLe4n.Kernel.RobinHood.RHTable.modifyInPlace_of_id _ _ _ hf]

/-- WS-ZA ZA1.6: the object update a TCB update performs. -/
@[inline] def mapTcbObject (f : TCB → TCB) : KernelObject → KernelObject
  | .tcb t => .tcb (f t)
  | o => o

/-- WS-ZA ZA1.6: the compiled `updateTcb` — the TCB updated in its slot
(`RHTable.modify`), so on an exclusively owned state neither the TCB nor its
`KernelObject` cell is rebuilt.  Specialised, so the update is compiled in and
no closure carries it; a call, so the caller's state arrives exclusive. -/
@[specialize] def updateTcbImpl (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB) :
    SystemState :=
  match st.objects[tid.toObjId]? with
  | some (.tcb _) => st.modifyObject tid.toObjId (mapTcbObject f)
  | _ => st

@[csimp] theorem updateTcb_eq_impl : @updateTcb = @updateTcbImpl := by
  funext st tid f
  unfold updateTcbImpl
  split
  · next t hx =>
    unfold modifyObject
    rw [updateTcb_eq_of_some ((getTcb?_eq_some_iff st tid t).mpr hx),
      RHTable.modify_of_get? hx]
    rfl
  · next hx =>
    apply updateTcb_eq_self_of_none
    unfold getTcb?
    split
    · next t ht => exact absurd ht (hx t)
    · rfl

/-- WS-ZA ZA5.3: the object update a CNode update performs. -/
@[inline] def mapCNodeObject (f : CNode → CNode) : KernelObject → KernelObject
  | .cnode cn => .cnode (f cn)
  | o => o

/-- WS-ZA ZA5.3: **the store of `f` of the CNode at `id`, written in its slot.**
`storeObject id (.cnode (f cn))` over the CNode `cn` stored at `id`
(`storeObject_cnode_eq_storeCNodeWith`): when the store leaves the index, type
and ASID tables as they are (`storeLeavesIndexAndTypes`), the CNode is rewritten
in its table slot (`modifyObject`), so on an exclusively owned state neither the
table, the CNode nor its slot array is copied; otherwise it is the store.  The
identity when `id` holds no CNode. -/
@[specialize] def storeCNodeWith (st : SystemState) (id : SeLe4n.ObjId) (f : CNode → CNode) :
    SystemState :=
  match st.objects[id]? with
  | some (.cnode cn) =>
      if storeLeavesIndexAndTypes st id .cnode then st.modifyObject id (mapCNodeObject f)
      else
        match storeObject id (.cnode (f cn)) st with
        | .ok ((), st') => st'
        | .error _ => st
  | _ => st

theorem storeObject_cnode_eq_storeCNodeWith {st : SystemState} {id : SeLe4n.ObjId} {cn : CNode}
    (h : st.objects[id]? = some (.cnode cn)) (f : CNode → CNode) :
    storeObject id (.cnode (f cn)) st = .ok ((), st.storeCNodeWith id f) := by
  unfold storeCNodeWith
  rw [h]
  dsimp only
  split
  · next hL =>
    rw [storeObject_eq_impl]
    unfold storeObjectImpl modifyObject
    rw [show (KernelObject.cnode (f cn)).objectType = .cnode from rfl, if_pos hL,
      RHTable.modify_of_get? h]
    rfl
  · obtain ⟨st', hS⟩ := storeObject_isOk st id (.cnode (f cn))
    rw [hS]

/-- WS-ZA ZA5.3: what `storeCNodeWith` writes into the object table. -/
theorem storeCNodeWith_objects {st : SystemState} {id : SeLe4n.ObjId} {cn : CNode}
    (h : st.objects[id]? = some (.cnode cn)) (f : CNode → CNode) :
    (st.storeCNodeWith id f).objects = st.objects.insert id (.cnode (f cn)) := by
  have hS := storeObject_cnode_eq_storeCNodeWith h f
  unfold storeObject at hS
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
  rw [← hS]

/-- `storeCNodeWith` is a store of a CNode over the CNode at `id`, or nothing. -/
theorem storeCNodeWith_cases (st : SystemState) (id : SeLe4n.ObjId) (f : CNode → CNode) :
    (∃ cn, st.objects[id]? = some (.cnode cn) ∧
      storeObject id (.cnode (f cn)) st = .ok ((), st.storeCNodeWith id f)) ∨
    st.storeCNodeWith id f = st := by
  cases h : st.objects[id]? with
  | none => exact .inr (by unfold storeCNodeWith; rw [h])
  | some o =>
    cases o
    case cnode cn => exact .inl ⟨cn, rfl, storeObject_cnode_eq_storeCNodeWith h f⟩
    all_goals exact .inr (by unfold storeCNodeWith; rw [h])

theorem storeCNodeWith_scheduler (st : SystemState) (id : SeLe4n.ObjId) (f : CNode → CNode) :
    (st.storeCNodeWith id f).scheduler = st.scheduler := by
  rcases storeCNodeWith_cases st id f with ⟨_, _, hS⟩ | e
  · exact storeObject_scheduler_eq st _ id _ hS
  · rw [e]

theorem storeCNodeWith_machine (st : SystemState) (id : SeLe4n.ObjId) (f : CNode → CNode) :
    (st.storeCNodeWith id f).machine = st.machine := by
  rcases storeCNodeWith_cases st id f with ⟨_, _, hS⟩ | e
  · exact storeObject_machine_eq st _ id _ hS
  · rw [e]

/-- **The store of `f` of the TCB at `id`, written in its slot**: the TCB form
of `storeCNodeWith` (`storeObject_tcb_eq_storeTcbWith`).  The identity when `id`
holds no TCB. -/
@[specialize] def storeTcbWith (st : SystemState) (id : SeLe4n.ObjId) (f : TCB → TCB) :
    SystemState :=
  match st.objects[id]? with
  | some (.tcb t) =>
      if storeLeavesIndexAndTypes st id .tcb then st.modifyObject id (mapTcbObject f)
      else
        match storeObject id (.tcb (f t)) st with
        | .ok ((), st') => st'
        | .error _ => st
  | _ => st

theorem storeObject_tcb_eq_storeTcbWith {st : SystemState} {id : SeLe4n.ObjId} {t : TCB}
    (h : st.objects[id]? = some (.tcb t)) (f : TCB → TCB) :
    storeObject id (.tcb (f t)) st = .ok ((), st.storeTcbWith id f) := by
  unfold storeTcbWith
  rw [h]
  dsimp only
  split
  · next hL =>
    rw [storeObject_eq_impl]
    unfold storeObjectImpl modifyObject
    rw [show (KernelObject.tcb (f t)).objectType = .tcb from rfl, if_pos hL,
      RHTable.modify_of_get? h]
    rfl
  · obtain ⟨st', hS⟩ := storeObject_isOk st id (.tcb (f t))
    rw [hS]

/-- The object update a Reply update performs. -/
@[inline] def mapReplyObject (f : SeLe4n.Kernel.Reply → SeLe4n.Kernel.Reply) : KernelObject → KernelObject
  | .reply r => .reply (f r)
  | o => o

/-- **The store of `f` of the Reply at `id`, written in its slot**: the Reply
form of `storeCNodeWith` (`storeObject_reply_eq_storeReplyWith`).  The identity
when `id` holds no Reply. -/
@[specialize] def storeReplyWith (st : SystemState) (id : SeLe4n.ObjId) (f : SeLe4n.Kernel.Reply → SeLe4n.Kernel.Reply) :
    SystemState :=
  match st.objects[id]? with
  | some (.reply r) =>
      if storeLeavesIndexAndTypes st id .reply then st.modifyObject id (mapReplyObject f)
      else
        match storeObject id (.reply (f r)) st with
        | .ok ((), st') => st'
        | .error _ => st
  | _ => st

theorem storeObject_reply_eq_storeReplyWith {st : SystemState} {id : SeLe4n.ObjId} {r : SeLe4n.Kernel.Reply}
    (h : st.objects[id]? = some (.reply r)) (f : SeLe4n.Kernel.Reply → SeLe4n.Kernel.Reply) :
    storeObject id (.reply (f r)) st = .ok ((), st.storeReplyWith id f) := by
  unfold storeReplyWith
  rw [h]
  dsimp only
  split
  · next hL =>
    rw [storeObject_eq_impl]
    unfold storeObjectImpl modifyObject
    rw [show (KernelObject.reply (f r)).objectType = .reply from rfl, if_pos hL,
      RHTable.modify_of_get? h]
    rfl
  · obtain ⟨st', hS⟩ := storeObject_isOk st id (.reply (f r))
    rw [hS]

/-- **`recordReplyStasher` written in its slot**: the Reply's stasher word set
by `storeReplyWith`, so a stash builds no Reply record. -/
@[inline] def recordReplyStasherImpl (st : SystemState) (replyCode : Nat)
    (receiver : SeLe4n.ThreadId) : SystemState :=
  match replyCode with
  | 0 => st
  | k + 1 =>
    st.storeReplyWith (⟨k⟩ : SeLe4n.ReplyId).toObjId
      (fun (r : SeLe4n.Kernel.Reply) => { r with stasherCode := receiver.val + 1 })

@[csimp] theorem recordReplyStasher_eq_impl : @recordReplyStasher = @recordReplyStasherImpl := by
  funext st replyCode receiver
  unfold recordReplyStasher recordReplyStasherImpl
  cases replyCode with
  | zero => rfl
  | succ k =>
    dsimp only
    cases h : st.objects[(⟨k⟩ : SeLe4n.ReplyId).toObjId]? with
    | none =>
      have hN : st.getReply? ⟨k⟩ = none := by unfold getReply?; rw [h]
      rw [hN]; unfold storeReplyWith; rw [h]
    | some o =>
      cases o with
      | reply r =>
        rw [(getReply?_eq_some_iff _ _ _).mpr h]
        dsimp only
        rw [storeObject_reply_eq_storeReplyWith h (fun (r : SeLe4n.Kernel.Reply) => { r with stasherCode := receiver.val + 1 })]
      | _ =>
        have hN : st.getReply? ⟨k⟩ = none := by unfold getReply?; rw [h]
        rw [hN]; unfold storeReplyWith; rw [h]

/-- WS-ZA ZA5.4: the object update a VSpace root update performs. -/
@[inline] def mapVSpaceRootObject (f : VSpaceRoot → VSpaceRoot) : KernelObject → KernelObject
  | .vspaceRoot r => .vspaceRoot (f r)
  | o => o

/-- WS-ZA ZA5.4: **the store of `f` of the VSpace root at `id`, written in its
slot.**  `storeObject id (.vspaceRoot (f r))` over the root `r` stored at `id`
(`storeObject_vspaceRoot_eq_storeVSpaceRootWith`): a store over a stored root
leaves the index and type ghosts as they are, and (WS-SX SX53.2 part 4) binds no
ASID, so the root is rewritten in its table slot (`modifyObject`), and on an
exclusively owned state neither the table, the root nor its mapping tables are
copied.  The identity when `id` holds no root. -/
@[specialize] def storeVSpaceRootWith (st : SystemState) (id : SeLe4n.ObjId)
    (f : VSpaceRoot → VSpaceRoot) : SystemState :=
  match st.objects[id]? with
  | some (.vspaceRoot _) => st.modifyObject id (mapVSpaceRootObject f)
  | _ => st

theorem storeObject_vspaceRoot_eq_storeVSpaceRootWith {st : SystemState} {id : SeLe4n.ObjId}
    {r : VSpaceRoot} (h : st.objects[id]? = some (.vspaceRoot r)) (f : VSpaceRoot → VSpaceRoot) :
    storeObject id (.vspaceRoot (f r)) st = .ok ((), st.storeVSpaceRootWith id f) := by
  unfold storeVSpaceRootWith
  rw [h]
  dsimp only
  have hKK : storeKeepsKind st id (KernelObject.vspaceRoot (f r)).objectType = true := by
    simp [storeKeepsKind, h, KernelObject.objectType]
  unfold storeObject modifyObject
  rw [RHTable.modify_of_get? h]
  simp only [h, Option.isSome_some, ↓reduceIte, hKK]
  rfl

/-- WS-ZA ZA5.4: what `storeVSpaceRootWith` writes into the object table. -/
theorem storeVSpaceRootWith_objects {st : SystemState} {id : SeLe4n.ObjId} {r : VSpaceRoot}
    (h : st.objects[id]? = some (.vspaceRoot r)) (f : VSpaceRoot → VSpaceRoot) :
    (st.storeVSpaceRootWith id f).objects = st.objects.insert id (.vspaceRoot (f r)) := by
  have hS := storeObject_vspaceRoot_eq_storeVSpaceRootWith h f
  unfold storeObject at hS
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
  rw [← hS]

/-- WS-SX SX53.2 part 8: the object update an ASID pool update performs. -/
@[inline] def mapAsidPoolObject (f : AsidPool → AsidPool) : KernelObject → KernelObject
  | .asidPool p => .asidPool (f p)
  | o => o

/-- WS-SX SX53.2 part 8: **`f` of the ASID pool at `id`, written in its slot**:
the object table's slot for `id` is mapped in place (`RHTable.mapValueAt`), so
on an exclusively owned state neither the table, the pool nor its binding array
is copied, and no other field of the state is written.  An object at `id` that
is no pool is left as it is. -/
@[inline] def storeAsidPoolWith (st : SystemState) (id : SeLe4n.ObjId)
    (f : AsidPool → AsidPool) : SystemState :=
  { st with objects := st.objects.mapValueAt id (mapAsidPoolObject f) }

theorem objects_storeAsidPoolWith (st : SystemState) (id : SeLe4n.ObjId)
    (f : AsidPool → AsidPool) (x : SeLe4n.ObjId) :
    (st.storeAsidPoolWith id f).objects[x]? =
      if id == x then (st.objects[x]?).map (mapAsidPoolObject f) else st.objects[x]? := by
  simp only [storeAsidPoolWith, RHTable_getElem?_eq_get?]
  exact RHTable.get?_mapValueAt _ _ _ _

/-- **The pool write rewrites the pool at `id` and no other pool.** -/
theorem storeAsidPoolWith_asidPoolAt? (st : SystemState) (id : SeLe4n.ObjId)
    (f : AsidPool → AsidPool) (x : SeLe4n.ObjId) :
    (st.storeAsidPoolWith id f).asidPoolAt? x =
      if id = x then (st.asidPoolAt? x).map f else st.asidPoolAt? x := by
  unfold asidPoolAt?
  rw [objects_storeAsidPoolWith]
  by_cases e : id = x
  · rw [if_pos (beq_iff_eq.mpr e), if_pos e]
    cases st.objects[x]? with
    | none => rfl
    | some o => cases o <;> rfl
  · rw [if_neg (fun h => e (beq_iff_eq.mp h)), if_neg e]

theorem storeAsidPoolWith_objects_invExt {st : SystemState} (id : SeLe4n.ObjId)
    (f : AsidPool → AsidPool) (hInv : st.objects.invExt) :
    (st.storeAsidPoolWith id f).objects.invExt :=
  RHTable.mapValueAt_invExt _ _ _ hInv

/-- WS-SX SX53.2 part 8: **write the word `w` into ASID `a`'s entry**, in place
in its pool object (seL4's `poolPtr->array[asid & mask] = w`): the table's word
for `a`'s slot names the pool, whose own slot is checked to be that slot, and
the pool's array is written at `a`'s low bits (`storeAsidPoolWith`,
`AsidPoolEntries.write`).  `ASID.invalid`, a free slot and an object that is no
pool made for the slot are left as they are.  An assign binds with it
(`asidEntryWord` of the root), a root's release clears with it (`0`). -/
def withAsidEntry (st : SystemState) (a : SeLe4n.ASID) (w : Nat) : SystemState :=
  if a = SeLe4n.ASID.invalid then st else
  match st.asidPools.poolAt? a.poolSlot with
  | some oid =>
    match st.asidPoolAt? oid with
    | some p =>
      if p.slot = a.poolSlot then
        st.storeAsidPoolWith oid (fun q => { q with entries := q.entries.write a w })
      else st
    | none => st
  | none => st

/-- **What the entry write is**: the state as it was, or the pool object of
`a`'s slot rewritten with `a`'s entry written. -/
theorem withAsidEntry_cases (st : SystemState) (a : SeLe4n.ASID) (w : Nat) :
    withAsidEntry st a w = st ∨
      ∃ oid p, a ≠ SeLe4n.ASID.invalid ∧ st.asidPools.poolAt? a.poolSlot = some oid ∧
        st.asidPoolAt? oid = some p ∧ p.slot = a.poolSlot ∧
        withAsidEntry st a w =
          st.storeAsidPoolWith oid (fun q => { q with entries := q.entries.write a w }) := by
  unfold withAsidEntry
  by_cases hI : a = SeLe4n.ASID.invalid
  · left; rw [if_pos hI]
  rw [if_neg hI]
  cases hT : st.asidPools.poolAt? a.poolSlot with
  | none => left; rfl
  | some oid =>
    dsimp only
    cases hP : st.asidPoolAt? oid with
    | none => left; rfl
    | some p =>
      dsimp only
      by_cases hS : p.slot = a.poolSlot
      · right
        rw [if_pos hS]
        exact ⟨oid, p, hI, rfl, hP, hS, rfl⟩
      · left; rw [if_neg hS]

/-- **The entry write rewrites the object table alone.** -/
theorem withAsidEntry_eq_objects (st : SystemState) (a : SeLe4n.ASID) (w : Nat) :
    withAsidEntry st a w = { st with objects := (withAsidEntry st a w).objects } := by
  rcases withAsidEntry_cases st a w with h | ⟨_, _, _, _, _, _, h⟩ <;> rw [h] <;> rfl

@[simp] theorem withAsidEntry_asidPools (st : SystemState) (a : SeLe4n.ASID) (w : Nat) :
    (withAsidEntry st a w).asidPools = st.asidPools := by
  rw [withAsidEntry_eq_objects]

@[simp] theorem withAsidEntry_objects_capacity (st : SystemState) (a : SeLe4n.ASID) (w : Nat) :
    (withAsidEntry st a w).objects.capacity = st.objects.capacity := by
  rcases withAsidEntry_cases st a w with h | ⟨_, _, _, _, _, _, h⟩ <;> rw [h]
  simp [storeAsidPoolWith]

@[simp] theorem withAsidEntry_objects_size (st : SystemState) (a : SeLe4n.ASID) (w : Nat) :
    (withAsidEntry st a w).objects.size = st.objects.size := by
  rcases withAsidEntry_cases st a w with h | ⟨_, _, _, _, _, _, h⟩ <;> rw [h]
  simp [storeAsidPoolWith]

/-- **The entry write keeps the object table well formed.** -/
theorem withAsidEntry_objects_invExt {st : SystemState} (a : SeLe4n.ASID) (w : Nat)
    (hInv : st.objects.invExt) : (withAsidEntry st a w).objects.invExt := by
  rcases withAsidEntry_cases st a w with h | ⟨_, _, _, _, _, _, h⟩ <;> rw [h]
  · exact hInv
  · exact storeAsidPoolWith_objects_invExt _ _ hInv

/-- **The entry write rewrites at most one object, a pool over a pool**: every
other object reads as it did. -/
theorem withAsidEntry_objects (st : SystemState) (a : SeLe4n.ASID) (w : Nat) (k : SeLe4n.ObjId) :
    (withAsidEntry st a w).objects[k]? = st.objects[k]? ∨
      ((∃ p, st.objects[k]? = some (.asidPool p)) ∧
        (∃ p', (withAsidEntry st a w).objects[k]? = some (.asidPool p'))) := by
  rcases withAsidEntry_cases st a w with h | ⟨oid, p, _, _, _, _, h⟩
  · left; rw [h]
  · rw [h, objects_storeAsidPoolWith]
    by_cases e : oid = k
    · rw [if_pos (beq_iff_eq.mpr e)]
      cases st.objects[k]? with
      | none => left; rfl
      | some o => cases o <;> first | (left; rfl) | (right; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩)
    · left; rw [if_neg (fun h => e (beq_iff_eq.mp h))]

/-- **The entry clear rewrites at most one object**: the pool the table names
for `a`'s slot, into one that binds within it. -/
theorem withAsidEntry_zero_objects (st : SystemState) (a : SeLe4n.ASID) (k : SeLe4n.ObjId) :
    (withAsidEntry st a 0).objects[k]? = st.objects[k]? ∨
      (a ≠ SeLe4n.ASID.invalid ∧ st.asidPools.poolAt? a.poolSlot = some k ∧
        ∃ p p', st.objects[k]? = some (.asidPool p) ∧
          (withAsidEntry st a 0).objects[k]? = some (.asidPool p') ∧ p'.bindsWithin p) := by
  rcases withAsidEntry_cases st a 0 with h | ⟨oid, p, hV, hT, _, _, h⟩
  · left; rw [h]
  · rw [h, objects_storeAsidPoolWith]
    by_cases e : oid = k
    · rw [if_pos (beq_iff_eq.mpr e)]
      subst e
      cases st.objects[oid]? with
      | none => left; rfl
      | some o =>
        cases o <;> try (left; rfl)
        rename_i q
        exact .inr ⟨hV, hT, q, _, rfl, rfl, rfl,
          fun b r hr => AsidPoolEntries.root?_of_write_zero _ a b hr⟩
    · left; rw [if_neg (fun h => e (beq_iff_eq.mp h))]

/-- **The entry clear binds within every pool.** -/
theorem withAsidEntry_zero_poolsBindWithin (st : SystemState) (a : SeLe4n.ASID) :
    poolsBindWithin st (withAsidEntry st a 0) := by
  intro oid p' h
  unfold asidPoolAt? at h ⊢
  rcases withAsidEntry_zero_objects st a oid with e | ⟨-, -, p, q, h1, h2, hB⟩
  · rw [e] at h; exact ⟨p', h, AsidPool.bindsWithin.refl _⟩
  · rw [h2] at h; cases h; rw [h1]; exact ⟨p, rfl, hB⟩

/-- **An object that is no pool reads as it did after the entry write.** -/
theorem withAsidEntry_objects_of_kind {st : SystemState} (a : SeLe4n.ASID) (w : Nat)
    {k : SeLe4n.ObjId} {o : KernelObject} (h : st.objects[k]? = some o)
    (hK : o.objectType ≠ .asidPool := by simp [KernelObject.objectType]) :
    (withAsidEntry st a w).objects[k]? = some o := by
  rcases withAsidEntry_objects st a w k with e | ⟨⟨p, hp⟩, _⟩
  · rw [e, h]
  · rw [h] at hp; cases hp; exact absurd rfl hK

/-- **Slot `k`'s pool after the entry write**: `a`'s slot holds its array with
`a`'s entry written, and every other slot is as it was. -/
theorem withAsidEntry_asidPoolView (st : SystemState) (a : SeLe4n.ASID) (w : Nat) (k : Nat) :
    (withAsidEntry st a w).asidPoolView k =
      if k = a.poolSlot ∧ a ≠ SeLe4n.ASID.invalid then
        (st.asidPoolView k).map (·.write a w)
      else st.asidPoolView k := by
  unfold withAsidEntry
  by_cases hI : a = SeLe4n.ASID.invalid
  · rw [if_pos hI, if_neg (fun h => h.2 hI)]
  rw [if_neg hI]
  cases hT : st.asidPools.poolAt? a.poolSlot with
  | none =>
    dsimp only
    split
    · next hk => obtain ⟨rfl, -⟩ := hk; unfold asidPoolView; rw [hT]; rfl
    · rfl
  | some oid =>
    dsimp only
    cases hP : st.asidPoolAt? oid with
    | none =>
      dsimp only
      split
      · next hk => obtain ⟨rfl, -⟩ := hk; unfold asidPoolView; rw [hT]; dsimp only; rw [hP]; rfl
      · rfl
    | some p =>
      dsimp only
      by_cases hS : p.slot = a.poolSlot
      · rw [if_pos hS]
        have hTab : (st.storeAsidPoolWith oid
            (fun q => { q with entries := q.entries.write a w })).asidPools = st.asidPools := rfl
        unfold asidPoolView
        rw [hTab]
        by_cases hk : k = a.poolSlot
        · subst hk
          rw [if_pos ⟨rfl, hI⟩, hT]
          dsimp only
          rw [storeAsidPoolWith_asidPoolAt?, if_pos rfl, hP]
          simp [hS]
        · rw [if_neg (fun h => hk h.1)]
          cases st.asidPools.poolAt? k with
          | none => rfl
          | some o =>
            dsimp only
            rw [storeAsidPoolWith_asidPoolAt?]
            by_cases e : oid = o
            · subst e
              rw [if_pos rfl, hP]
              have hk' : ¬ p.slot = k := by rw [hS]; exact fun h => hk h.symm
              simp [hk']
            · rw [if_neg e]
      · rw [if_neg hS]
        split
        · next hk =>
          obtain ⟨rfl, -⟩ := hk
          unfold asidPoolView; rw [hT]; dsimp only; rw [hP]; dsimp only; rw [if_neg hS]; rfl
        · rfl

/-- **The entry written reads back**: in a slot that holds a pool, ASID `a`'s
entry after the write of `w` names what `w` names. -/
theorem withAsidEntry_asidLookup_self {st : SystemState} {a : SeLe4n.ASID} (w : Nat)
    (hV : a ≠ SeLe4n.ASID.invalid) (hT : (st.asidPoolView a.poolSlot).isSome = true) :
    (withAsidEntry st a w).asidLookup a = asidEntryRoot? w := by
  unfold asidLookup
  rw [if_neg hV, withAsidEntry_asidPoolView st a w, if_pos ⟨rfl, hV⟩]
  cases h : st.asidPoolView a.poolSlot with
  | none => rw [h] at hT; cases hT
  | some e => simp

/-- **The entry write leaves every other ASID's entry as it was.** -/
theorem withAsidEntry_asidLookup_ne {st : SystemState} {a b : SeLe4n.ASID} (w : Nat)
    (hNe : b ≠ a) :
    (withAsidEntry st a w).asidLookup b = st.asidLookup b := by
  unfold asidLookup
  by_cases hb : b = SeLe4n.ASID.invalid
  · rw [if_pos hb, if_pos hb]
  rw [if_neg hb, if_neg hb, withAsidEntry_asidPoolView st a w]
  by_cases h : b.poolSlot = a.poolSlot ∧ a ≠ SeLe4n.ASID.invalid
  · rw [if_pos h]
    cases st.asidPoolView b.poolSlot with
    | none => rfl
    | some e =>
      simp only [Option.map_some]
      exact AsidPoolEntries.root?_write_ne e w
        (fun hE => hNe (SeLe4n.ASID.eq_of_slot_entry h.1 hE.symm))
  · rw [if_neg h]

/-- WS-ZA ZA5.4: the object update a frame update performs. -/
@[inline] def mapFrameObject (f : FrameObject → FrameObject) : KernelObject → KernelObject
  | .frame fr => .frame (f fr)
  | o => o

/-- WS-ZA ZA5.4: **the store of `f` of the frame at `id`, written in its slot** —
`storeCNodeWith` for a frame (`storeObject_frame_eq_storeFrameWith`).  The
identity when `id` holds no frame. -/
@[specialize] def storeFrameWith (st : SystemState) (id : SeLe4n.ObjId)
    (f : FrameObject → FrameObject) : SystemState :=
  match st.objects[id]? with
  | some (.frame fr) =>
      if storeLeavesIndexAndTypes st id .frame then st.modifyObject id (mapFrameObject f)
      else
        match storeObject id (.frame (f fr)) st with
        | .ok ((), st') => st'
        | .error _ => st
  | _ => st

theorem storeObject_frame_eq_storeFrameWith {st : SystemState} {id : SeLe4n.ObjId}
    {fr : FrameObject} (h : st.objects[id]? = some (.frame fr)) (f : FrameObject → FrameObject) :
    storeObject id (.frame (f fr)) st = .ok ((), st.storeFrameWith id f) := by
  unfold storeFrameWith
  rw [h]
  dsimp only
  split
  · next hL =>
    rw [storeObject_eq_impl]
    unfold storeObjectImpl modifyObject
    rw [show (KernelObject.frame (f fr)).objectType = .frame from rfl, if_pos hL,
      RHTable.modify_of_get? h]
    rfl
  · obtain ⟨st', hS⟩ := storeObject_isOk st id (.frame (f fr))
    rw [hS]

/-- WS-ZA ZA5.4: what `storeFrameWith` writes into the object table. -/
theorem storeFrameWith_objects {st : SystemState} {id : SeLe4n.ObjId} {fr : FrameObject}
    (h : st.objects[id]? = some (.frame fr)) (f : FrameObject → FrameObject) :
    (st.storeFrameWith id f).objects = st.objects.insert id (.frame (f fr)) := by
  have hS := storeObject_frame_eq_storeFrameWith h f
  unfold storeObject at hS
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
  rw [← hS]

/-- WS-ZA ZA5.4: the object update a page-table update performs. -/
@[inline] def mapPageTableObject (f : PageTableObject → PageTableObject) :
    KernelObject → KernelObject
  | .pageTable t => .pageTable (f t)
  | o => o

/-- WS-ZA ZA5.4: **the store of `f` of the page table at `id`, written in its
slot** — `storeFrameWith` for a page table
(`storeObject_pageTable_eq_storePageTableWith`).  The identity when `id` holds
no page table.  A key holding a page table always passes the store check (a
page table is not a root, and the kind is kept), so the slot is rewritten in
place with no fallback holding the table: an entry write (`withEntry`) then
updates the table's entry array in place. -/
@[specialize] def storePageTableWith (st : SystemState) (id : SeLe4n.ObjId)
    (f : PageTableObject → PageTableObject) : SystemState :=
  match st.objects[id]? with
  | some (.pageTable _) => st.modifyObject id (mapPageTableObject f)
  | _ => st

theorem storeObject_pageTable_eq_storePageTableWith {st : SystemState} {id : SeLe4n.ObjId}
    {t : PageTableObject} (h : st.objects[id]? = some (.pageTable t))
    (f : PageTableObject → PageTableObject) :
    storeObject id (.pageTable (f t)) st = .ok ((), st.storePageTableWith id f) := by
  have hL : storeLeavesIndexAndTypes st id .pageTable = true := by
    simp [storeLeavesIndexAndTypes, storeKeepsKind, h, KernelObject.objectType]
  unfold storePageTableWith
  rw [h]
  dsimp only
  rw [storeObject_eq_impl]
  unfold storeObjectImpl modifyObject
  rw [show (KernelObject.pageTable (f t)).objectType = .pageTable from rfl, if_pos hL,
    RHTable.modify_of_get? h]
  rfl

/-- WS-ZA ZA5.4: what `storePageTableWith` writes into the object table. -/
theorem storePageTableWith_objects {st : SystemState} {id : SeLe4n.ObjId} {t : PageTableObject}
    (h : st.objects[id]? = some (.pageTable t)) (f : PageTableObject → PageTableObject) :
    (st.storePageTableWith id f).objects = st.objects.insert id (.pageTable (f t)) := by
  have hS := storeObject_pageTable_eq_storePageTableWith h f
  unfold storeObject at hS
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
  rw [← hS]

/-- WS-ZA ZA5.4: the object update a store of an untyped performs. -/
@[inline] def mapUntypedObject (f : UntypedObject → UntypedObject) :
    KernelObject → KernelObject
  | .untyped u => .untyped (f u)
  | o => o

/-- WS-ZA ZA5.4: **the store of `f` of the untyped at `id`, written in its
slot** — `storePageTableWith` for an untyped
(`storeObject_untyped_eq_storeUntypedWith`).  The identity when `id` holds no
untyped. -/
@[specialize] def storeUntypedWith (st : SystemState) (id : SeLe4n.ObjId)
    (f : UntypedObject → UntypedObject) : SystemState :=
  match st.objects[id]? with
  | some (.untyped u) =>
      if storeLeavesIndexAndTypes st id .untyped then st.modifyObject id (mapUntypedObject f)
      else
        match storeObject id (.untyped (f u)) st with
        | .ok ((), st') => st'
        | .error _ => st
  | _ => st

theorem storeObject_untyped_eq_storeUntypedWith {st : SystemState} {id : SeLe4n.ObjId}
    {u : UntypedObject} (h : st.objects[id]? = some (.untyped u))
    (f : UntypedObject → UntypedObject) :
    storeObject id (.untyped (f u)) st = .ok ((), st.storeUntypedWith id f) := by
  unfold storeUntypedWith
  rw [h]
  dsimp only
  split
  · next hL =>
    rw [storeObject_eq_impl]
    unfold storeObjectImpl modifyObject
    rw [show (KernelObject.untyped (f u)).objectType = .untyped from rfl, if_pos hL,
      RHTable.modify_of_get? h]
    rfl
  · obtain ⟨st', hS⟩ := storeObject_isOk st id (.untyped (f u))
    rw [hS]

/-- WS-ZA ZA5.3: **the derivation tree rewritten by `f` in its field.**  Since
part 5 the tree's edges are a ghost and its one stored part is the edge bound
(`CapDerivationTree.edgeBound`), so the rewrite is a word store. -/
@[inline] def modifyCdt (st : SystemState) (f : CapDerivationTree → CapDerivationTree) :
    SystemState :=
  { st with cdt := f st.cdt }

theorem modifyCdt_eq (st : SystemState) (f : CapDerivationTree → CapDerivationTree) :
    st.modifyCdt f = { st with cdt := f st.cdt } := rfl

/-- `updateTcb` writes the object table and nothing else (see
`rewriteObject_eq_objects_update`). -/
theorem updateTcb_eq_objects_update (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB) :
    st.updateTcb tid f = { st with objects := (st.updateTcb tid f).objects } := by
  unfold updateTcb; split <;> rfl

theorem updateTcb_scheduler (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB) :
    (st.updateTcb tid f).scheduler = st.scheduler := by
  unfold updateTcb; split <;> rfl

theorem updateTcb_machine (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB) :
    (st.updateTcb tid f).machine = st.machine := by
  unfold updateTcb; split <;> rfl

theorem updateTcb_lifecycle (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB) :
    (st.updateTcb tid f).lifecycle = st.lifecycle := by
  unfold updateTcb; split <;> rfl

theorem updateTcb_objectIndex (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB) :
    (st.updateTcb tid f).objectIndex = st.objectIndex := by
  unfold updateTcb; split <;> rfl

theorem updateTcb_objectIndexSet (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB) :
    (st.updateTcb tid f).objectIndexSet = st.objectIndexSet := by
  unfold updateTcb; split <;> rfl

theorem updateTcb_asidPools (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB) :
    (st.updateTcb tid f).asidPools = st.asidPools := by
  unfold updateTcb; split <;> rfl

/-- **WS-RR RR8.16** (`v0.35.200`): the typed read-modify-write never touches
either derivation table — it is `rewriteObject` at one key, and a rewrite writes
the object store and nothing else. -/
theorem updateTcb_cdt (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB) :
    (st.updateTcb tid f).cdt = st.cdt := by
  unfold updateTcb; split <;> rfl

/-- **WS-RR RR8.16** (`v0.35.200`): ...and it is a `kindPreservingWrite`, with no
side condition — the `none` arm is the identity, and the `some` arm is
`rewriteObject` under `rewriteAdmissible_tcb`, which carries the kind equality
*and* `rewriteNeutral`, false at `.cnode`.

This is the one owner for "a typed TCB rewrite keeps every key's kind".  Every
transition on the IPC and fault paths that edits one thread's record — the four
register-context writers, the fault record, the restart frame, the `.Inactive`
store — is `updateTcb`, so each reaches both invariant bundles through this
lemma rather than re-deriving the rewrite's admissibility at its own site. -/
theorem updateTcb_kindPreservingWrite (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : TCB → TCB) (hInv : st.objects.invExt)
    (hf : ∀ t, (f t).spaceCells = t.spaceCells ∧ (f t).spaceLinks = t.spaceLinks ∧
      (f t).boundNotificationCode = t.boundNotificationCode := by
      intro _; exact ⟨rfl, rfl, rfl⟩)
    (hW : ∀ t, (f t).taintWords = t.taintWords := by taint_words_kept) :
    kindPreservingWrite st (st.updateTcb tid f) := by
  unfold updateTcb
  split
  · next t h _ =>
    refine rewriteObject_kindPreservingWrite _ _ _ _ hInv (fun old hOld => ?_)
      (fun old hOld => ?_) (fun old hOld => ?_) (fun old hOld => ?_) fun old hOld => ?_
    · rw [(getTcb?_eq_some_iff st tid t).mp h] at hOld; cases hOld
      simp only [KernelObject.tcbSlots, (hf t).1, (hf t).2.1]
    · rw [(getTcb?_eq_some_iff st tid t).mp h] at hOld; cases hOld; rfl
    · rw [(getTcb?_eq_some_iff st tid t).mp h] at hOld; cases hOld
      simp only [KernelObject.bindingCodes, (hf t).2.2]
    · rw [(getTcb?_eq_some_iff st tid t).mp h] at hOld; cases hOld
      simp only [KernelObject.tableBackLinks, hW t]
    · rw [(getTcb?_eq_some_iff st tid t).mp h] at hOld; cases hOld; rfl
  · exact kindPreservingWrite.refl st

theorem updateTcb_preserves_objects_invExt (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : TCB → TCB) (hInv : st.objects.invExt) :
    (st.updateTcb tid f).objects.invExt := by
  unfold updateTcb; split
  · exact rewriteObject_preserves_objects_invExt _ _ _ _ hInv
  · exact hInv

/-- The rewritten TCB reads back through `f`, and an absent one stays absent. -/
theorem updateTcb_getTcb?_self (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : st.objects.invExt) :
    (st.updateTcb tid f).getTcb? tid = (st.getTcb? tid).map f := by
  cases hT : st.getTcb? tid with
  | none => rw [updateTcb_eq_self_of_none hT, hT]; rfl
  | some t =>
      rw [updateTcb_eq_of_some hT]
      simp only [getTcb?, RHTable_getElem?_eq_get?]
      rw [RHTable.get_after_insert_eq st.objects tid.toObjId _ hInv]
      rfl

theorem updateTcb_objects_ne (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB)
    (k : SeLe4n.ObjId) (hNe : tid.toObjId ≠ k) (hInv : st.objects.invExt) :
    (st.updateTcb tid f).objects[k]? = st.objects[k]? := by
  unfold updateTcb; split
  · exact rewriteObject_objects_ne _ _ _ _ _ hNe hInv
  · rfl

/-- WS-SX SX53.2 part 8: **the typed TCB write rewrites no ASID pool**: it
writes a thread over a thread, or nothing. -/
theorem updateTcb_asidPoolAt? (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : st.objects.invExt) (x : SeLe4n.ObjId) :
    (st.updateTcb tid f).asidPoolAt? x = st.asidPoolAt? x := by
  by_cases h : tid.toObjId = x
  · subst h
    cases hT : st.getTcb? tid with
    | none => rw [updateTcb_eq_self_of_none hT]
    | some t =>
      have hO := (getTcb?_eq_some_iff st tid t).mp hT
      unfold asidPoolAt?
      rw [updateTcb_eq_of_some hT]
      simp only [RHTable_getElem?_eq_get?] at hO ⊢
      rw [RHTable.get_after_insert_eq st.objects tid.toObjId _ hInv, hO]
  · unfold asidPoolAt?; rw [updateTcb_objects_ne st tid f x h hInv]

/-- WS-UC UC2: `updateTcb` keeps the object count — it rewrites a stored TCB in
place or leaves the table as it is — so the PIP-chain fuel (`objects.size`) is
the same on both sides. -/
theorem updateTcb_objects_size (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : st.objects.invExt) :
    (st.updateTcb tid f).objects.size = st.objects.size := by
  refine SeLe4n.Model.size_eq_of_present_iff _ _
    (updateTcb_preserves_objects_invExt st tid f hInv) hInv fun k => ?_
  change (st.updateTcb tid f).objects[k]? ≠ none ↔ st.objects[k]? ≠ none
  by_cases hk : tid.toObjId = k
  · subst hk
    cases hT : st.getTcb? tid with
    | none => rw [updateTcb_eq_self_of_none hT]
    | some t =>
      rw [updateTcb_eq_of_some hT f, (getTcb?_eq_some_iff st tid t).mp hT]
      simp only [RHTable_getElem?_eq_get?]
      rw [RHTable.get_after_insert_eq st.objects tid.toObjId _ hInv]
      simp
  · rw [updateTcb_objects_ne st tid f k hk hInv]

/-- WS-UC UC2: an insert over an occupied key keeps the object count. -/
theorem objects_size_insert_of_present (st : SystemState) (k : SeLe4n.ObjId) (o : KernelObject)
    (hInv : st.objects.invExt) (h : st.objects[k]? ≠ none) :
    (st.objects.insert k o).size = st.objects.size := by
  refine SeLe4n.Model.size_eq_of_present_iff _ _
    (RHTable.insert_preserves_invExt st.objects k o hInv) hInv fun x => ?_
  by_cases hk : (k == x) = true
  · have hk' : k = x := beq_iff_eq.mp hk
    subst hk'
    rw [RHTable.get_after_insert_eq st.objects k _ hInv]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
    exact h
  · rw [RHTable.get_after_insert_ne st.objects k x _ hk hInv]

theorem updateTcb_preserves_objectIndexSetComplete (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : TCB → TCB) (hInv : st.objects.invExt) (hC : objectIndexSetComplete st) :
    objectIndexSetComplete (st.updateTcb tid f) := by
  unfold updateTcb; split
  · exact rewriteObject_preserves_objectIndexSetComplete _ _ _ _ hInv hC
  · exact hC

theorem updateTcb_preserves_objectIndexLive (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : TCB → TCB) (hInv : st.objects.invExt) (hL : objectIndexLive st) :
    objectIndexLive (st.updateTcb tid f) := by
  unfold updateTcb; split
  · exact rewriteObject_preserves_objectIndexLive _ _ _ _ hInv hL
  · exact hL

theorem updateTcb_preserves_objectTypeMetadataConsistent (st : SystemState)
    (tid : SeLe4n.ThreadId) (f : TCB → TCB) (hInv : st.objects.invExt)
    (hC : objectTypeMetadataConsistent st) :
    objectTypeMetadataConsistent (st.updateTcb tid f) := by
  unfold updateTcb; split
  · exact rewriteObject_preserves_objectTypeMetadataConsistent _ _ _ _ hInv hC
  · exact hC

/-- WS-UC UC2: a TCB rewrite moves no bookkeeping. -/
theorem BookkeepingKept.updateTcb (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : st.objects.invExt) : BookkeepingKept (st.updateTcb tid f) st := by
  unfold SystemState.updateTcb; split
  · exact rewriteObject_bookkeepingKept _ _ _ _ hInv
  · exact .refl st

/-- Rewrite the SchedContext at `scId` in place through `f`; the identity when
`scId` resolves to no SchedContext.  `updateTcb`'s twin, for the same reason. -/
@[inline] def updateSchedContext (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) : SystemState :=
  match st.getSchedContextWitnessed? scId with
  | some ⟨sc, h⟩ =>
      st.rewriteObject scId.toObjId (.schedContext (f sc)) (rewriteAdmissible_schedContext h (f sc))
  | none => st

theorem updateSchedContext_eq_of_some {st : SystemState} {scId : SeLe4n.SchedContextId}
    {sc : SeLe4n.Kernel.SchedContext} (h : st.getSchedContext? scId = some sc)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) :
    st.updateSchedContext scId f =
      { st with objects := st.objects.insert scId.toObjId (.schedContext (f sc)) } := by
  unfold updateSchedContext
  rw [getSchedContextWitnessed?_eq_some h]
  rfl

theorem updateSchedContext_eq_self_of_none {st : SystemState} {scId : SeLe4n.SchedContextId}
    (h : st.getSchedContext? scId = none)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) :
    st.updateSchedContext scId f = st := by
  unfold updateSchedContext
  rw [getSchedContextWitnessed?_eq_none h]

/-- WS-ZA ZA4.3: the object update a SchedContext update performs, as
`mapTcbObject` is a TCB's. -/
@[inline] def mapSchedContextObject (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) :
    KernelObject → KernelObject
  | .schedContext sc => .schedContext (f sc)
  | o => o

/-- WS-ZA ZA5.2: the compiled `updateSchedContext` — the SchedContext updated in
its slot (`RHTable.modify`), as `updateTcbImpl` is a TCB's. -/
@[specialize] def updateSchedContextImpl (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) : SystemState :=
  match st.getSchedContext? scId with
  | some _ => st.modifyObject scId.toObjId (mapSchedContextObject f)
  | none => st

@[csimp] theorem updateSchedContext_eq_impl : @updateSchedContext = @updateSchedContextImpl := by
  funext st scId f
  unfold updateSchedContextImpl
  split
  · next sc hs =>
    have hx := (getSchedContext?_eq_some_iff st scId sc).mp hs
    unfold modifyObject
    rw [updateSchedContext_eq_of_some hs, RHTable.modify_of_get? hx]
    rfl
  · next hs => exact updateSchedContext_eq_self_of_none hs f

/-- `updateSchedContext` writes the object table and nothing else (see
`rewriteObject_eq_objects_update`). -/
theorem updateSchedContext_eq_objects_update (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) :
    st.updateSchedContext scId f =
      { st with objects := (st.updateSchedContext scId f).objects } := by
  unfold updateSchedContext; split <;> rfl

theorem updateSchedContext_scheduler (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) :
    (st.updateSchedContext scId f).scheduler = st.scheduler := by
  unfold updateSchedContext; split <;> rfl

theorem updateSchedContext_machine (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) :
    (st.updateSchedContext scId f).machine = st.machine := by
  unfold updateSchedContext; split <;> rfl

theorem updateSchedContext_lifecycle (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) :
    (st.updateSchedContext scId f).lifecycle = st.lifecycle := by
  unfold updateSchedContext; split <;> rfl

theorem updateSchedContext_objectIndex (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) :
    (st.updateSchedContext scId f).objectIndex = st.objectIndex := by
  unfold updateSchedContext; split <;> rfl

theorem updateSchedContext_objectIndexSet (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) :
    (st.updateSchedContext scId f).objectIndexSet = st.objectIndexSet := by
  unfold updateSchedContext; split <;> rfl

theorem updateSchedContext_asidPools (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) :
    (st.updateSchedContext scId f).asidPools = st.asidPools := by
  unfold updateSchedContext; split <;> rfl

/-- WS-SX SX53.2 part 8: a SchedContext write keeps every ASID pool object. -/
theorem updateSchedContext_poolsKeptFrom (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) :
    SystemState.poolsKeptFrom (st.updateSchedContext scId f) st := by
  unfold updateSchedContext; split
  · exact SystemState.poolsKeptFrom.rewriteObject _ _ _ _
  · exact .refl st

theorem updateSchedContext_preserves_objects_invExt (st : SystemState)
    (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) (hInv : st.objects.invExt) :
    (st.updateSchedContext scId f).objects.invExt := by
  unfold updateSchedContext; split
  · exact rewriteObject_preserves_objects_invExt _ _ _ _ hInv
  · exact hInv

theorem updateSchedContext_objects_ne (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) (k : SeLe4n.ObjId)
    (hNe : scId.toObjId ≠ k) (hInv : st.objects.invExt) :
    (st.updateSchedContext scId f).objects[k]? = st.objects[k]? := by
  unfold updateSchedContext; split
  · exact rewriteObject_objects_ne _ _ _ _ _ hNe hInv
  · rfl

theorem updateSchedContext_preserves_objectIndexSetComplete (st : SystemState)
    (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) (hInv : st.objects.invExt)
    (hC : objectIndexSetComplete st) :
    objectIndexSetComplete (st.updateSchedContext scId f) := by
  unfold updateSchedContext; split
  · exact rewriteObject_preserves_objectIndexSetComplete _ _ _ _ hInv hC
  · exact hC

theorem updateSchedContext_preserves_objectTypeMetadataConsistent (st : SystemState)
    (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) (hInv : st.objects.invExt)
    (hC : objectTypeMetadataConsistent st) :
    objectTypeMetadataConsistent (st.updateSchedContext scId f) := by
  unfold updateSchedContext; split
  · exact rewriteObject_preserves_objectTypeMetadataConsistent _ _ _ _ hInv hC
  · exact hC

/-- WS-UC UC2: a SchedContext rewrite moves no bookkeeping. -/
theorem BookkeepingKept.updateSchedContext (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) (hInv : st.objects.invExt) :
    BookkeepingKept (st.updateSchedContext scId f) st := by
  unfold SystemState.updateSchedContext; split
  · exact rewriteObject_bookkeepingKept _ _ _ _ hInv
  · exact .refl st


-- ============================================================================
-- The endpoint and notification twins of the witnessed lookup (`v0.35.74`) —
-- what the two queue sweeps read before they rewrite
-- ============================================================================

/-- `getEndpoint?` with its own equation — `getTcbWitnessed?`'s twin for the
endpoint kind, keyed by the object id the endpoint sits under (there is no typed
endpoint id in this model).  Matched on the store and erased to the value, for
exactly the reasons `getTcbWitnessed?` records. -/
@[inline] def getEndpointWitnessed? (st : SystemState) (id : SeLe4n.ObjId) :
    Option { ep : Endpoint // st.getEndpoint? id = some ep } :=
  match hx : st.objects[id]? with
  | some (.endpoint ep) => some ⟨ep, (getEndpoint?_eq_some_iff st id ep).mpr hx⟩
  | _ => none

theorem getEndpointWitnessed?_eq_some {st : SystemState} {id : SeLe4n.ObjId} {ep : Endpoint}
    (h : st.getEndpoint? id = some ep) :
    st.getEndpointWitnessed? id = some ⟨ep, h⟩ := by
  have hx := (getEndpoint?_eq_some_iff st id ep).mp h
  unfold getEndpointWitnessed?
  split
  · next ep' hx' =>
      obtain rfl : ep = ep' := KernelObject.endpoint.inj (Option.some.inj (hx.symm.trans hx'))
      rfl
  · next hne => exact absurd hx (hne ep)

theorem getEndpointWitnessed?_eq_none {st : SystemState} {id : SeLe4n.ObjId}
    (h : st.getEndpoint? id = none) :
    st.getEndpointWitnessed? id = none := by
  unfold getEndpointWitnessed?
  split
  · next ep hx => exact absurd ((getEndpoint?_eq_some_iff st id ep).mpr hx) (by rw [h]; simp)
  · rfl

/-- `getNotification?` with its own equation — the notification twin. -/
@[inline] def getNotificationWitnessed? (st : SystemState) (id : SeLe4n.ObjId) :
    Option { n : Notification // st.getNotification? id = some n } :=
  match hx : st.objects[id]? with
  | some (.notification n) => some ⟨n, (getNotification?_eq_some_iff st id n).mpr hx⟩
  | _ => none

theorem getNotificationWitnessed?_eq_some {st : SystemState} {id : SeLe4n.ObjId}
    {n : Notification} (h : st.getNotification? id = some n) :
    st.getNotificationWitnessed? id = some ⟨n, h⟩ := by
  have hx := (getNotification?_eq_some_iff st id n).mp h
  unfold getNotificationWitnessed?
  split
  · next n' hx' =>
      obtain rfl : n = n' :=
        KernelObject.notification.inj (Option.some.inj (hx.symm.trans hx'))
      rfl
  · next hne => exact absurd hx (hne n)

theorem getNotificationWitnessed?_eq_none {st : SystemState} {id : SeLe4n.ObjId}
    (h : st.getNotification? id = none) :
    st.getNotificationWitnessed? id = none := by
  unfold getNotificationWitnessed?
  split
  · next n hx =>
      exact absurd ((getNotification?_eq_some_iff st id n).mpr hx) (by rw [h]; simp)
  · rfl

-- ----------------------------------------------------------------------------
-- What a rewrite of one kind does to the typed lookups (`v0.35.71`)
-- ----------------------------------------------------------------------------

/-- One key holds one object: the two typed witnesses a multi-object transition
carries put their keys apart, with no invariant consulted — `objects[k]?` is a
function.  The kind-disjointness of the store on a reachable state, read off the
witnesses a site already holds rather than assumed of the state. -/
theorem getTcb?_getSchedContext?_keys_distinct {st : SystemState} {tid : SeLe4n.ThreadId}
    {t : TCB} {scId : SeLe4n.SchedContextId} {sc : SeLe4n.Kernel.SchedContext}
    (hT : st.getTcb? tid = some t) (hS : st.getSchedContext? scId = some sc) :
    tid.toObjId ≠ scId.toObjId := by
  intro hEq
  have hT' := (getTcb?_eq_some_iff st tid t).mp hT
  have hS' := (getSchedContext?_eq_some_iff st scId sc).mp hS
  rw [hEq, hS'] at hT'
  exact absurd (Option.some.inj hT') (fun hx => KernelObject.noConfusion hx)

/-- Rewriting a SchedContext in place is invisible to every TCB lookup: at another
key by the frame, and at the key itself because the admissibility witness says
the key held a SchedContext before the rewrite, so no TCB lookup read it. -/
theorem rewriteObject_schedContext_getTcb? (st : SystemState) (id : SeLe4n.ObjId)
    (sc' : SeLe4n.Kernel.SchedContext) (h : st.rewriteAdmissible id (.schedContext sc'))
    (hInv : st.objects.invExt) (tid : SeLe4n.ThreadId) :
    (st.rewriteObject id (.schedContext sc') h).getTcb? tid = st.getTcb? tid := by
  by_cases hEq : id = tid.toObjId
  · subst hEq
    obtain ⟨old, hOld, hKind, -⟩ := h
    unfold getTcb?
    rw [rewriteObject_objects_self st _ _ _ hInv, hOld]
    cases old <;> simp [KernelObject.objectType] at hKind <;> rfl
  · unfold getTcb?
    rw [rewriteObject_objects_ne st _ _ _ _ hEq hInv]

/-- The twin: a TCB rewritten in place is invisible to every SchedContext lookup. -/
theorem rewriteObject_tcb_getSchedContext? (st : SystemState) (id : SeLe4n.ObjId)
    (t' : TCB) (h : st.rewriteAdmissible id (.tcb t'))
    (hInv : st.objects.invExt) (scId : SeLe4n.SchedContextId) :
    (st.rewriteObject id (.tcb t') h).getSchedContext? scId = st.getSchedContext? scId := by
  by_cases hEq : id = scId.toObjId
  · subst hEq
    obtain ⟨old, hOld, hKind, -⟩ := h
    unfold getSchedContext?
    rw [rewriteObject_objects_self st _ _ _ hInv, hOld]
    cases old <;> simp [KernelObject.objectType] at hKind <;> rfl
  · unfold getSchedContext?
    rw [rewriteObject_objects_ne st _ _ _ _ hEq hInv]

/-- A rewrite at another key leaves a TCB lookup alone, whatever it wrote. -/
theorem rewriteObject_getTcb?_ne (st : SystemState) (id : SeLe4n.ObjId) (new : KernelObject)
    (h : st.rewriteAdmissible id new) (hInv : st.objects.invExt) (tid : SeLe4n.ThreadId)
    (hNe : id ≠ tid.toObjId) :
    (st.rewriteObject id new h).getTcb? tid = st.getTcb? tid := by
  unfold getTcb?
  rw [rewriteObject_objects_ne st _ _ _ h hNe hInv]

theorem rewriteObject_getSchedContext?_ne (st : SystemState) (id : SeLe4n.ObjId)
    (new : KernelObject) (h : st.rewriteAdmissible id new) (hInv : st.objects.invExt)
    (scId : SeLe4n.SchedContextId) (hNe : id ≠ scId.toObjId) :
    (st.rewriteObject id new h).getSchedContext? scId = st.getSchedContext? scId := by
  unfold getSchedContext?
  rw [rewriteObject_objects_ne st _ _ _ h hNe hInv]

/-- The rewritten TCB reads back. -/
theorem rewriteObject_tcb_getTcb?_self (st : SystemState) (tid : SeLe4n.ThreadId) (t' : TCB)
    (h : st.rewriteAdmissible tid.toObjId (.tcb t')) (hInv : st.objects.invExt) :
    (st.rewriteObject tid.toObjId (.tcb t') h).getTcb? tid = some t' := by
  unfold getTcb?
  rw [rewriteObject_objects_self st _ _ h hInv]

theorem rewriteObject_schedContext_getSchedContext?_self (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc' : SeLe4n.Kernel.SchedContext)
    (h : st.rewriteAdmissible scId.toObjId (.schedContext sc')) (hInv : st.objects.invExt) :
    (st.rewriteObject scId.toObjId (.schedContext sc') h).getSchedContext? scId = some sc' := by
  unfold getSchedContext?
  rw [rewriteObject_objects_self st _ _ h hInv]

-- The same four facts of the typed read-modify-writes.

theorem updateTcb_getSchedContext? (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : st.objects.invExt) (scId : SeLe4n.SchedContextId) :
    (st.updateTcb tid f).getSchedContext? scId = st.getSchedContext? scId := by
  unfold updateTcb; split
  · exact rewriteObject_tcb_getSchedContext? st _ _ _ hInv scId
  · rfl

theorem updateTcb_getTcb?_ne (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : st.objects.invExt) (tid' : SeLe4n.ThreadId) (hNe : tid.toObjId ≠ tid'.toObjId) :
    (st.updateTcb tid f).getTcb? tid' = st.getTcb? tid' := by
  unfold updateTcb; split
  · exact rewriteObject_getTcb?_ne st _ _ _ hInv tid' hNe
  · rfl

-- `v0.35.158`: `updateTcb_getTcb?_isSome` — the typed read-modify-write keeps
-- every TCB resolvable — is retired with `suspendThreadOnCore_holder_still_placed`,
-- its only consumer; `updateTcb_getTcb?_self` and `updateTcb_getTcb?_ne` above are
-- the two facts it composed and stay.

theorem updateSchedContext_getTcb? (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) (hInv : st.objects.invExt)
    (tid : SeLe4n.ThreadId) :
    (st.updateSchedContext scId f).getTcb? tid = st.getTcb? tid := by
  unfold updateSchedContext; split
  · exact rewriteObject_schedContext_getTcb? st _ _ _ hInv tid
  · rfl

theorem updateSchedContext_getSchedContext?_ne (st : SystemState)
    (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) (hInv : st.objects.invExt)
    (scId' : SeLe4n.SchedContextId) (hNe : scId.toObjId ≠ scId'.toObjId) :
    (st.updateSchedContext scId f).getSchedContext? scId' = st.getSchedContext? scId' := by
  unfold updateSchedContext; split
  · exact rewriteObject_getSchedContext?_ne st _ _ _ hInv scId' hNe
  · rfl

/-- The rewritten SchedContext reads back through `f`, and an absent one stays
absent — `updateTcb_getTcb?_self`'s twin. -/
theorem updateSchedContext_getSchedContext?_self (st : SystemState)
    (scId : SeLe4n.SchedContextId)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext) (hInv : st.objects.invExt) :
    (st.updateSchedContext scId f).getSchedContext? scId = (st.getSchedContext? scId).map f := by
  cases hS : st.getSchedContext? scId with
  | none => rw [updateSchedContext_eq_self_of_none hS, hS]; rfl
  | some sc =>
      rw [updateSchedContext_eq_of_some hS]
      simp only [getSchedContext?, RHTable_getElem?_eq_get?]
      rw [RHTable.get_after_insert_eq st.objects scId.toObjId _ hInv]
      rfl

-- ----------------------------------------------------------------------------
-- Two writes at two keys, reduced to the double insert
-- ----------------------------------------------------------------------------
--
-- A transition that rewrites two objects performs the first under the witness
-- its own lookup carries and the second through the typed read-modify-write
-- over the rewritten state: a witness resolved at the pre-state does not carry
-- across a rewrite without `invExt`, which executable code has no proof of.
-- The proofs do, so each reduction below takes the pre-state's witness and
-- `invExt` and hands back the literal double insert the invariant surface is
-- stated over.

/-- The typed TCB rewrite over a state whose SchedContext at `id` was just
rewritten in place — a bind, an unbind, a donation hand-off. -/
theorem updateTcb_after_rewriteObject_schedContext (st : SystemState) (id : SeLe4n.ObjId)
    (sc' : SeLe4n.Kernel.SchedContext) (h : st.rewriteAdmissible id (.schedContext sc'))
    (tid : SeLe4n.ThreadId) (t : TCB) (f : TCB → TCB)
    (hInv : st.objects.invExt) (hT : st.getTcb? tid = some t) :
    (st.rewriteObject id (.schedContext sc') h).updateTcb tid f
      = { st with objects :=
            (st.objects.insert id (.schedContext sc')).insert tid.toObjId (.tcb (f t)) } := by
  have hT' : (st.rewriteObject id (.schedContext sc') h).getTcb? tid = some t := by
    rw [rewriteObject_schedContext_getTcb? st id sc' h hInv tid]; exact hT
  rw [updateTcb_eq_of_some hT']
  rfl

theorem updateTcb_after_rewriteObject_schedContext_objects (st : SystemState)
    (id : SeLe4n.ObjId) (sc' : SeLe4n.Kernel.SchedContext)
    (h : st.rewriteAdmissible id (.schedContext sc'))
    (tid : SeLe4n.ThreadId) (t : TCB) (f : TCB → TCB)
    (hInv : st.objects.invExt) (hT : st.getTcb? tid = some t) :
    ((st.rewriteObject id (.schedContext sc') h).updateTcb tid f).objects
      = (st.objects.insert id (.schedContext sc')).insert tid.toObjId (.tcb (f t)) := by
  rw [updateTcb_after_rewriteObject_schedContext st id sc' h tid t f hInv hT]

/-- The typed SchedContext rewrite over a state whose TCB at `id` was just
rewritten in place. -/
theorem updateSchedContext_after_rewriteObject_tcb (st : SystemState) (id : SeLe4n.ObjId)
    (t' : TCB) (h : st.rewriteAdmissible id (.tcb t'))
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext)
    (hInv : st.objects.invExt) (hS : st.getSchedContext? scId = some sc) :
    (st.rewriteObject id (.tcb t') h).updateSchedContext scId f
      = { st with objects :=
            (st.objects.insert id (.tcb t')).insert scId.toObjId (.schedContext (f sc)) } := by
  have hS' : (st.rewriteObject id (.tcb t') h).getSchedContext? scId = some sc := by
    rw [rewriteObject_tcb_getSchedContext? st id t' h hInv scId]; exact hS
  rw [updateSchedContext_eq_of_some hS']
  rfl

theorem updateSchedContext_after_rewriteObject_tcb_objects (st : SystemState)
    (id : SeLe4n.ObjId) (t' : TCB) (h : st.rewriteAdmissible id (.tcb t'))
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext)
    (hInv : st.objects.invExt) (hS : st.getSchedContext? scId = some sc) :
    ((st.rewriteObject id (.tcb t') h).updateSchedContext scId f).objects
      = (st.objects.insert id (.tcb t')).insert scId.toObjId (.schedContext (f sc)) := by
  rw [updateSchedContext_after_rewriteObject_tcb st id t' h scId sc f hInv hS]

-- ----------------------------------------------------------------------------
-- The pure spelling of the store — for a key that may hold nothing
-- ----------------------------------------------------------------------------

/-- The typed SchedContext rewrite over a state rewritten at a *different* key,
whatever that key holds — a budget transfer between two reservations. -/
theorem updateSchedContext_after_rewriteObject_ne (st : SystemState) (id : SeLe4n.ObjId)
    (new : KernelObject) (h : st.rewriteAdmissible id new)
    (scId : SeLe4n.SchedContextId) (sc : SeLe4n.Kernel.SchedContext)
    (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext)
    (hInv : st.objects.invExt) (hNe : id ≠ scId.toObjId)
    (hS : st.getSchedContext? scId = some sc) :
    (st.rewriteObject id new h).updateSchedContext scId f
      = { st with objects :=
            (st.objects.insert id new).insert scId.toObjId (.schedContext (f sc)) } := by
  have hS' : (st.rewriteObject id new h).getSchedContext? scId = some sc := by
    rw [rewriteObject_getSchedContext?_ne st id new h hInv scId hNe]; exact hS
  rw [updateSchedContext_eq_of_some hS']
  rfl

theorem updateTcb_after_rewriteObject_ne (st : SystemState) (id : SeLe4n.ObjId)
    (new : KernelObject) (h : st.rewriteAdmissible id new)
    (tid : SeLe4n.ThreadId) (t : TCB) (f : TCB → TCB)
    (hInv : st.objects.invExt) (hNe : id ≠ tid.toObjId) (hT : st.getTcb? tid = some t) :
    (st.rewriteObject id new h).updateTcb tid f
      = { st with objects := (st.objects.insert id new).insert tid.toObjId (.tcb (f t)) } := by
  have hT' : (st.rewriteObject id new h).getTcb? tid = some t := by
    rw [rewriteObject_getTcb?_ne st id new h hInv tid hNe]; exact hT
  rw [updateTcb_eq_of_some hT']
  rfl

-- ----------------------------------------------------------------------------
-- The pure spelling of the store — for a key that may hold nothing
-- ----------------------------------------------------------------------------

/-- The state `storeObject id obj` leaves: the object written **with** its
bookkeeping — the index, the kind table, the capability references and the ASID
table — for a pure transition that must write a key it did not find, or an
object of another kind, where `rewriteObject` has no witness to take.

The `.error` arm is **eliminated, not defaulted** (`storeObject_isOk`), so the
executable is the `.ok` projection and nothing else; the bridge is
`storeObject_eq_withObjectStored`, through which every `storeObject_*` theorem
is a theorem about this spelling. -/
def withObjectStored (st : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject) :
    SystemState :=
  match h : storeObject id obj st with
  | .ok ((), st') => st'
  | .error _ =>
      False.elim (by
        obtain ⟨st', hOk⟩ := storeObject_isOk st id obj
        rw [hOk] at h
        cases h)

/-- The bridge: the monadic store *is* `.ok` at the pure one. -/
theorem storeObject_eq_withObjectStored (st : SystemState) (id : SeLe4n.ObjId)
    (obj : KernelObject) :
    storeObject id obj st = .ok ((), st.withObjectStored id obj) := by
  unfold withObjectStored
  split
  · next _ h => exact h
  · next _ h =>
      exfalso
      obtain ⟨st', hOk⟩ := storeObject_isOk st id obj
      rw [hOk] at h
      cases h

theorem withObjectStored_objects_self (st : SystemState) (id : SeLe4n.ObjId)
    (obj : KernelObject) (hInv : st.objects.invExt) :
    (st.withObjectStored id obj).objects[id]? = some obj :=
  storeObject_objects_eq st _ id obj hInv (storeObject_eq_withObjectStored st id obj)

theorem withObjectStored_preserves_objects_invExt (st : SystemState) (id : SeLe4n.ObjId)
    (obj : KernelObject) (hInv : st.objects.invExt) :
    (st.withObjectStored id obj).objects.invExt :=
  storeObject_preserves_objects_invExt st _ id obj hInv (storeObject_eq_withObjectStored st id obj)

/-- The pure store's object table **is** the insert — the equation a
state-building consumer reads the table back through (`v0.35.73`: the dispatch
payoff's and the reachability pack's inhabitation witnesses, which used to be
the raw insert *by definition* and are the store now, so their per-key
characterisations go through this rather than through `show`). -/
theorem withObjectStored_objects (st : SystemState) (id : SeLe4n.ObjId)
    (obj : KernelObject) :
    (st.withObjectStored id obj).objects = st.objects.insert id obj := by
  have h := storeObject_eq_withObjectStored st id obj
  generalize st.withObjectStored id obj = st' at h ⊢
  unfold storeObject at h; cases h; rfl

/-- The store writes no scheduler field — the retype lever's `hSched`, which a
witness spelled as a raw insert discharged by `rfl`. -/
theorem withObjectStored_scheduler (st : SystemState) (id : SeLe4n.ObjId)
    (obj : KernelObject) :
    (st.withObjectStored id obj).scheduler = st.scheduler :=
  storeObject_scheduler_eq st _ id obj (storeObject_eq_withObjectStored st id obj)

theorem withObjectStored_preserves_objectIndexSet_invExt (st : SystemState) (id : SeLe4n.ObjId)
    (obj : KernelObject) (hSetInv : st.objectIndexSet.table.invExt) :
    (st.withObjectStored id obj).objectIndexSet.table.invExt :=
  storeObject_preserves_objectIndexSet_invExt st _ id obj hSetInv
    (storeObject_eq_withObjectStored st id obj)

theorem withObjectStored_preserves_objectIndexSetComplete (st : SystemState) (id : SeLe4n.ObjId)
    (obj : KernelObject) (hInv : st.objects.invExt) (hSetInv : st.objectIndexSet.table.invExt)
    (hC : objectIndexSetComplete st) :
    objectIndexSetComplete (st.withObjectStored id obj) :=
  storeObject_preserves_objectIndexSetComplete st _ id obj hInv hSetInv hC
    (storeObject_eq_withObjectStored st id obj)

theorem withObjectStored_preserves_objectIndexLive (st : SystemState) (id : SeLe4n.ObjId)
    (obj : KernelObject) (hInv : st.objects.invExt) (hL : objectIndexLive st) :
    objectIndexLive (st.withObjectStored id obj) :=
  storeObject_preserves_objectIndexLive st _ id obj hL hInv
    (storeObject_eq_withObjectStored st id obj)

theorem withObjectStored_preserves_objectTypeMetadataConsistent (st : SystemState)
    (id : SeLe4n.ObjId) (obj : KernelObject) (hInv : st.objects.invExt)
    (hObjTypesInv : st.lifecycle.objectTypes.invExt) (hC : objectTypeMetadataConsistent st) :
    objectTypeMetadataConsistent (st.withObjectStored id obj) :=
  storeObject_preserves_objectTypeMetadataConsistent st _ id obj hC hInv hObjTypesInv
    (storeObject_eq_withObjectStored st id obj)

/-- WS-UC UC2: the pure store keeps the bookkeeping in agreement. -/
theorem withObjectStored_preserves_bookkeepingAgreesUnbounded (st : SystemState)
    (id : SeLe4n.ObjId) (obj : KernelObject) (hAll : st.allTablesInvExtK)
    (h : bookkeepingAgreesUnbounded st) :
    bookkeepingAgreesUnbounded (st.withObjectStored id obj) :=
  storeObject_preserves_bookkeepingAgreesUnbounded st _ id obj h hAll.objects.1
    (storeObject_eq_withObjectStored st id obj)

theorem withObjectStored_preserves_allTablesInvExtK (st : SystemState) (id : SeLe4n.ObjId)
    (obj : KernelObject) (hAll : st.allTablesInvExtK) :
    (st.withObjectStored id obj).allTablesInvExtK :=
  storeObject_preserves_allTablesInvExtK st _ id obj hAll (storeObject_eq_withObjectStored st id obj)

theorem withObjectStored_objectIndex_length_le (st : SystemState) (id : SeLe4n.ObjId)
    (obj : KernelObject) :
    (st.withObjectStored id obj).objectIndex.length ≤ st.objectIndex.length + 1 :=
  storeObject_objectIndex_length_le st _ id obj (storeObject_eq_withObjectStored st id obj)


/-! ### WS-UC UC3: the state-level table writes never shrink a table

Each is a `simp` lemma carrying a lower bound on a table's capacity through the
write, so `capacity_kept` closes the capacity fields of `ghostsKept` and of
`bookkeepingAgrees.of_frame` on a step built from them. -/

@[simp] theorem le_modifyObject_objects_capacity {n : Nat} (st : SystemState) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) (h : n ≤ st.objects.capacity) :
    n ≤ (st.modifyObject id f).objects.capacity :=
  RHTable.le_capacity_modify _ _ _ h

@[simp] theorem modifyObject_asidPools (st : SystemState) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) : (st.modifyObject id f).asidPools = st.asidPools := rfl

@[simp] theorem modifyObjectInPlace_objects_capacity (st : SystemState) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) :
    (st.modifyObjectInPlace id f).objects.capacity = st.objects.capacity :=
  RHTable.modifyInPlace_capacity _ _ _

@[simp] theorem modifyObjectInPlace_asidPools (st : SystemState) (id : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) :
    (st.modifyObjectInPlace id f).asidPools = st.asidPools := rfl

@[simp] theorem le_updateTcb_objects_capacity {n : Nat} (st : SystemState) (tid : SeLe4n.ThreadId)
    (f : TCB → TCB) (h : n ≤ st.objects.capacity) : n ≤ (st.updateTcb tid f).objects.capacity := by
  unfold updateTcb; split
  · exact RHTable.le_capacity_insert _ _ _ h
  · exact h

attribute [simp] updateTcb_asidPools

@[simp] theorem le_updateSchedContext_objects_capacity {n : Nat} (st : SystemState)
    (scId : SeLe4n.SchedContextId) (f : SeLe4n.Kernel.SchedContext → SeLe4n.Kernel.SchedContext)
    (h : n ≤ st.objects.capacity) : n ≤ (st.updateSchedContext scId f).objects.capacity := by
  unfold updateSchedContext; split
  · exact RHTable.le_capacity_insert _ _ _ h
  · exact h

attribute [simp] updateSchedContext_asidPools

@[simp] theorem le_storeCNodeWith_objects_capacity {n : Nat} (st : SystemState) (id : SeLe4n.ObjId)
    (f : CNode → CNode) (h : n ≤ st.objects.capacity) :
    n ≤ (st.storeCNodeWith id f).objects.capacity := by
  unfold storeCNodeWith; split
  · split
    · exact RHTable.le_capacity_modify _ _ _ h
    · split
      · next hS => exact Nat.le_trans h (storeObject_capacity_le hS)
      · exact h
  · exact h

@[simp] theorem le_storeVSpaceRootWith_objects_capacity {n : Nat} (st : SystemState)
    (id : SeLe4n.ObjId) (f : VSpaceRoot → VSpaceRoot) (h : n ≤ st.objects.capacity) :
    n ≤ (st.storeVSpaceRootWith id f).objects.capacity := by
  unfold storeVSpaceRootWith; split
  · exact RHTable.le_capacity_modify _ _ _ h
  · exact h

/-- WS-SX SX53.2 part 4: **a root write keeps the ASID pool table** — the store
binds no ASID. -/
@[simp] theorem storeVSpaceRootWith_asidPools (st : SystemState) (id : SeLe4n.ObjId)
    (f : VSpaceRoot → VSpaceRoot) : (st.storeVSpaceRootWith id f).asidPools = st.asidPools := by
  unfold storeVSpaceRootWith; split <;> rfl

end SystemState

end SeLe4n.Model
