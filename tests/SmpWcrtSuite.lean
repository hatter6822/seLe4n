-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Scheduler.Operations.PerCoreWcrt
import SeLe4n.Kernel.Scheduler.Operations.PerCoreWcrtInventory
import SeLe4n.Testing.StateBuilder

/-!
# WS-SM SM5.J — WCRT-under-fine-locks test suite

Tier-2 (runtime) + Tier-3 (surface anchor) coverage for the WS-SM Phase SM5.J
"WCRT under fine locks" deliverable
(WS-SM SM5.J, §3.9).

* **§1 Surface anchors** — every public SM5.J symbol resolves at elaboration time
  (rename/removal fails the build).
* **§2 Elaboration-time examples** — apply each headline theorem (the §3.9
  Theorem 3.9.1 RPi5 bound, the per-operation bounds, the combined `WCRT_smp`
  decomposition, the no-starvation capstone, the R5-latency bridge) to verified
  inputs.
* **§3 Runtime assertions** — `lake exe smp_wcrt_suite` exercises the actual
  `WCRT_lockSet` / `WCRT_smp` computations on concrete per-core op footprints (the
  SM5.J.5 WCRT scenarios): the per-op exact lock-WCRT values, the RPi5
  `≤ maxLockSetSize · 3 · tCs` bound, the typical-syscall `< 1 ms` tick-budget fit,
  the combined `WCRT_smp` decomposition + monotonicity, the per-core idle no-stall
  on a concrete idle-stored fixture **including the ∀-core form on an
  idle-on-all-4-cores fixture** (the non-vacuity witness for
  `schedulerNoStall_smp`'s premise), the completion-pass
  refinement checks (execution bridge / cycle-commensurate units / access-mode
  soundness), and the SM5.J inventory partition counts.
-/

namespace SeLe4n.Testing.SmpWcrt

open SeLe4n.Model
open SeLe4n.Kernel
open SeLe4n.Kernel.Concurrency
open SeLe4n.Testing

-- ============================================================================
-- §1  Surface anchors (Tier-3): every SM5.J public symbol resolves
-- ============================================================================

-- SM5.J.1 WCRT_lockSet cost function + forms + RPi5 grounding:
#check @WCRT_lockSet
#check @WCRT_lockSet_eq_product
-- WS-RR RR7.31: the budget condition, solved for the measurable factor.
#check @admissibleCriticalSection
#check @WCRT_lockSet_le_budget_of_admissible
#check @WCRT_lockSet_le_budget_of_cost
#check @admissibleCriticalSection_rpi5Tick
#check @rpi5Tick_refuses_sixty_micro_sections
#check @rpi5Tick_sixty_micro_section_footprint_boundary
#check @rpi5Tick_refused_sixty_micro_sections_at_the_previous_ceiling
#check @WCRT_lockSet_nil
#check @WCRT_lockSet_mono_length
#check @WCRT_lockSet_mono_cost
#check @WCRT_lockSet_le_maxLockSetSize
#check @rpi5OtherCoreCount
#check @perLockWaitCost_rpi5
#check @WCRT_lockSet_rpi5

-- SM5.J.2 RPi5 bound + combined WCRT_smp:
#check @wcrt_bound_rpi5_smp
#check @WCRT_smp
#check @WCRT_smp_decomposition
#check @WCRT_smp_r5_component_le
#check @WCRT_smp_lockSet_component_le
#check @wcrt_smp_bound_rpi5
#check @wcrt_op_bounded_of_size
#check @WCRT_smp_cycles
#check @WCRT_smp_cycles_one
#check @WCRT_smp_cycles_decomposition

-- SM5.J.3 per-operation WCRT bounds:
#check @wcrt_op_bounded_of_size
#check @wcrt_chooseThreadOnCore_eq
#check @wcrt_chooseThreadOnCore_bounded
#check @wcrt_switchToThreadOnCore_eq
#check @wcrt_switchToThreadOnCore_bounded
#check @wcrt_wakeThread_eq
#check @wcrt_wakeThread_bounded
#check @wcrt_timerTickOnCore_eq
#check @wcrt_timerTickOnCore_bounded
#check @wcrt_replenishOnCore_eq
#check @wcrt_replenishOnCore_bounded
#check @wcrt_advanceDomainOnCore_bounded
#check @wcrt_handleRescheduleSgiOnCore_bounded
#check @wcrt_timerTickOnCoreComplete_bounded

-- SM5.J access-mode soundness + execution bridge:
#check @WCRT_lockSet_mode_independent
#check @WCRT_lockSet_eq_totalWaitCost_of_length_eq
#check @kernelWait_le_WCRT_lockSet_of_length_eq

-- SM5.J.4 no-thread-starves-under-SMP liveness (the genuine eventually-scheduled keystone):
#check @schedulerNoStall_smp
#check @boundedKernelWait_smp
#check @thread_eventually_scheduled_onCore
#check @thread_eventually_scheduled_within_smp_bound
#check @no_starvation_under_smp
#check @r5_latency_within_smp_bound

-- SM5.J.4 production per-core R5 trace-model generalisation (the substantive backing):
#check @Liveness.selectedAtOnCore
#check @Liveness.WCRTHypothesesOnCore
#check @Liveness.WCRTHypotheses.toOnCore
#check @Liveness.bounded_scheduling_latency_exists_onCore
#check @Liveness.wcrt_bound_rpi5_onCore
#check @Liveness.rpi5_higherBandExhausted_from_progressesOnCore

-- SM5.J inventory:
#check @perCoreWcrtTheorems
#check @perCoreWcrtTheorems_count
#check @perCoreWcrtTheorems_partition_sum
#check @perCoreWcrtTheorems_identifiers_nodup

-- ============================================================================
-- §2  Elaboration-time examples (apply each headline theorem)
-- ============================================================================

-- SM5.J.2: the plan §3.9 Theorem 3.9.1 — for the RPi5 canonical config, any
-- bounded-footprint op's lock-WCRT is ≤ maxLockSetSize · 3 · tCs, and the config is
-- well-formed.
example (lockSet : List (LockKey × AccessMode)) (tCs : Nat)
    (hSize : lockSet.length ≤ maxLockSetSize) :
    Liveness.rpi5CanonicalConfig.wellFormed ∧
    WCRT_lockSet lockSet tCs ≤ maxLockSetSize * (3 * tCs) :=
  wcrt_bound_rpi5_smp Liveness.rpi5CanonicalConfig rfl lockSet tCs hSize

-- SM5.J.3: the chooseThreadOnCore footprint has lock-WCRT exactly 2 · 3 · tCs.
example (c : CoreId) (tCs : Nat) :
    WCRT_lockSet (chooseThreadOnCoreLockSet c) tCs = 2 * (3 * tCs) :=
  wcrt_chooseThreadOnCore_eq c tCs

-- SM5.J.3: the timer tick footprint is within the RPi5 bound.
example (c : CoreId) (tCs : Nat) :
    WCRT_lockSet (timerTickOnCoreLockSet c) tCs ≤ maxLockSetSize * (3 * tCs) :=
  wcrt_timerTickOnCore_bounded c tCs

-- SM5.J.2 (extends R5): the combined SMP WCRT splits into the R5 scheduling-latency
-- term and the SM5.J lock-contention term.
example (D L_max N B P : Nat) (lockSet : List (LockKey × AccessMode)) (tCs : Nat) :
    WCRT_smp D L_max N B P lockSet tCs =
      Liveness.wcrtBound D L_max N B P + WCRT_lockSet lockSet tCs :=
  WCRT_smp_decomposition D L_max N B P lockSet tCs

-- SM5.J.4 (THE genuine per-core eventually-scheduled liveness): a thread runnable on
-- core c with a bounded same-or-higher-priority band IS selected on c within wcrtBound
-- ticks — a *specific thread makes progress* on an *arbitrary* core (not merely "the
-- scheduler picks someone").  This is the real "no thread starves" content.
example (st : SystemState) (tid : SeLe4n.ThreadId) (c : CoreId)
    (trace : Liveness.SchedulerTrace) (hyp : Liveness.WCRTHypothesesOnCore st tid c)
    (hValid : Liveness.ValidTrace st trace)
    (hDom : ∃ k₁, k₁ ≤ Liveness.domainRotationBound st.scheduler.domainSchedule.length
        (Liveness.maxDomainLength st.scheduler.domainSchedule) ∧
      match Liveness.traceStateAt trace k₁ with
      | some st₁ => st₁.scheduler.activeDomainOnCore c = hyp.targetDomain ∧
                     (st₁.scheduler.runQueueOnCore c).contains tid = true
      | none => False)
    (hBand : ∀ k₁ st₁, Liveness.traceStateAt trace k₁ = some st₁ →
      st₁.scheduler.activeDomainOnCore c = hyp.targetDomain →
      (st₁.scheduler.runQueueOnCore c).contains tid = true →
      ∃ k₂, k₂ ≤ Liveness.bandExhaustionBound hyp.N hyp.B hyp.P ∧
        Liveness.selectedAtOnCore trace (k₁ + k₂) tid c) :
    ∃ k, k ≤ Liveness.wcrtBound st.scheduler.domainSchedule.length
              (Liveness.maxDomainLength st.scheduler.domainSchedule) hyp.N hyp.B hyp.P ∧
      Liveness.selectedAtOnCore trace k tid c :=
  thread_eventually_scheduled_onCore st tid c trace hyp hValid hDom hBand

-- SM5.J (execution bridge): the execution-sensitive Concurrency.WCRT (which counts the
-- cores actually contending each lock) is bounded by the static per-core WCRT_lockSet of
-- an equal-size footprint — connecting the two WCRT models.
example (e : Concurrency.KernelExecution) (c : CoreId) (op : Concurrency.KernelOperation)
    (ls : List (LockKey × AccessMode)) (tCs : Nat) (hlen : ls.length = op.lockSet.size) :
    Concurrency.WCRT e c op tCs ≤ WCRT_lockSet ls tCs :=
  kernelWait_le_WCRT_lockSet_of_length_eq e c op ls tCs hlen

-- SM5.J.4 (∀-core no-stall): the premise is the decidable `idleDispatchableOnCore`,
-- established by `decide` on a concrete state and by the boot on the production one.
example (st : SystemState) (hInv : st.objects.invExt)
    (hIdle : ∀ c, idleDispatchableOnCore st c = true) :
    ∀ (c : CoreId) (st' : SystemState), scheduleEffectiveOnCore st c = .ok st' →
      (st'.scheduler.currentOnCore c).isSome :=
  schedulerNoStall_smp st hInv hIdle

-- SM5.J.4 (extends R5): an R5-scheduled thread is within the combined SMP bound.
example (trace : Liveness.SchedulerTrace) (tid : SeLe4n.ThreadId)
    (D L_max N B P : Nat) (lockSet : List (LockKey × AccessMode)) (tCs : Nat)
    (k : Nat) (hk : k ≤ Liveness.wcrtBound D L_max N B P)
    (hSel : Liveness.selectedAt trace k tid) :
    ∃ k', k' ≤ WCRT_smp D L_max N B P lockSet tCs ∧ Liveness.selectedAt trace k' tid :=
  r5_latency_within_smp_bound trace tid D L_max N B P lockSet tCs k hk hSel

-- ============================================================================
-- §3  Runtime assertions (Tier-2): the SM5.J.5 WCRT scenarios
-- ============================================================================

private def assertBool (name : String) (b : Bool) : IO Unit := do
  if b then
    IO.println s!"  PASS: {name}"
  else
    IO.println s!"  FAIL: {name}"
    throw (IO.userError s!"Assertion failed: {name}")

/-- A representative per-lock critical-section cost: `WCRT_per_lock ≈ 60` (µs),
the plan §3.9 bounded-critical-section figure. -/
private def tCs60 : Nat := 60

/-- Core 1 — a non-boot core, used by the per-core footprint scenarios. -/
private def core1 : CoreId := ⟨1, by decide⟩

/-- Empty boot state, and the same state with the boot core's idle thread stored
(`idleDispatchableOnCore` then holds — the SM5.J.4 per-core non-stall fixture). -/
private def stEmpty : SystemState := BootstrapBuilder.empty.build
private def stEmptyIdle : SystemState := storeIdleThreadOnCore stEmpty bootCoreId

/-- The empty boot state with **every** core's idle thread stored — the concrete
∀-core witness for `schedulerNoStall_smp`'s premise (idle dispatchable on all
`numCores` cores simultaneously). -/
private def stAllIdle : SystemState :=
  allCores.foldl (fun st c => storeIdleThreadOnCore st c) stEmpty

/-- The current thread core `c`'s scheduling point leaves. -/
private def scheduledCurrent (st : SystemState) (c : CoreId) : Option SeLe4n.ThreadId :=
  match scheduleEffectiveOnCore st c with
  | .ok s => s.scheduler.currentOnCore c
  | .error _ => none

/-- §3.1: SM5.J.3 — the per-operation lock-WCRT exact values at `tCs = 60`.
`perLockWaitCost 60 = (numCores − 1) · 60 = 3 · 60 = 180`, so each op's lock-WCRT is
`|footprint| · 180`. -/
private def runPerOpExactChecks : IO Unit := do
  IO.println "--- §3.1 SM5.J.3 per-operation lock-WCRT exact values (tCs = 60) ---"
  assertBool "perLockWaitCost 60 = 180 (= (numCores−1)·60 = 3·60)"
    (decide (perLockWaitCost tCs60 = 180))
  assertBool "chooseThreadOnCore (2 locks) lock-WCRT = 360 (= 2·3·60)"
    (decide (WCRT_lockSet (chooseThreadOnCoreLockSet bootCoreId) tCs60 = 360))
  assertBool "switchToThreadOnCore (2 locks) lock-WCRT = 360"
    (decide (WCRT_lockSet (switchToThreadOnCoreLockSet bootCoreId) tCs60 = 360))
  assertBool "wakeThread (2 locks) lock-WCRT = 360"
    (decide (WCRT_lockSet (wakeThreadLockSet core1) tCs60 = 360))
  assertBool "timerTickOnCore (3 locks) lock-WCRT = 540 (= 3·3·60)"
    (decide (WCRT_lockSet (timerTickOnCoreLockSet bootCoreId) tCs60 = 540))
  assertBool "replenishOnCore (1 lock) lock-WCRT = 180 (= 1·3·60)"
    (decide (WCRT_lockSet (replenishOnCoreLockSet bootCoreId) tCs60 = 180))
  assertBool "advanceDomainOnCore (1 lock) lock-WCRT = 180"
    (decide (WCRT_lockSet (advanceDomainOnCoreLockSet bootCoreId) tCs60 = 180))

/-- §3.2: SM5.J.2 — the RPi5 §3.9 bound `≤ maxLockSetSize · 3 · tCs = 32·180 = 5760`,
and the typical `|lockSet| ≤ 4` syscall fits the 1 ms (1000 µs) timer-tick budget
(`4 · 3 · 60 = 720 < 1000`).

**WS-RR RR7.11** moved `maxLockSetSize` from 8 to 9, **WS-OD OD3.5** from 9 to
11, **WS-OD OD3.7** from 11 to 13, **WS-OD OD3.13** from 13 to 14, the
`v0.35.4` reply-stack cut from 14 to 16, PR #894's review from 16 to 21,
**WS-RM (`v0.35.6`)** from 21 to 22, **WS-HP HP3.1** from 22 to 23 and **WS-HP
HP10.6** from 23 to 24, **WS-ZA ZA4.6** from 24 to 27, **WS-ZA ZA4.7** from 27 to 28 and the
`v0.37.5` receive slot from 28 to 29 and the `v0.37.6` reply-receive reply
transfer from 29 to 30, that transfer's CDT lock from 30 to 31 and the receive
slot read after that transfer from 31 to 32, so the uniform envelope moved
1440 → 1620 → 1980 → 2340 → 2520 → 2880 → 3780 → 3960 → 4140 → 4320 → 4860 → 5040 → 5220 → 5400 → 5580 → 5760 µs.  What fits the 1 ms budget is the *typical*
four-lock syscall and the tick's own three-lock footprint (540 µs), never the
envelope — which did not fit at 8 either.  Both figures are pinned below so the
distinction is checked rather than described. -/
private def runRpi5BoundChecks : IO Unit := do
  IO.println "--- §3.2 SM5.J.2 RPi5 bound (maxLockSetSize·3·tCs) + 1 ms tick-budget fit ---"
  -- **The stable half first.**  `3 · tCs` is the per-lock, per-contending-core
  -- cost and moves only with the board; the *envelope* is that times the
  -- ceiling, so it moves with every footprint widening (8 → 9 at RR7.11,
  -- 9 → 11 at WS-OD OD3.5, 11 → 13 at WS-OD OD3.7, 13 → 14 at OD3.13,
  -- 14 → 16 at `v0.35.4`, 16 → 21 at PR #894's review, 21 → 22 at WS-RM
  -- (`v0.35.6`), 22 → 23 at WS-HP HP3.1, 23 → 24 at WS-HP HP10.6, 24 → 27 at
  -- WS-ZA ZA4.6, 27 → 28 at WS-ZA ZA4.7, 28 → 29 at the `v0.37.5` receive slot, 29 → 30 at the `v0.37.6` reply
  -- transfer, 30 → 31 at its CDT lock, 31 → 32 at the receive slot read after it).  Pinning only the product is
  -- what made this witness go stale twice: it reads as a claim about the board
  -- when it is a claim about the ceiling.
  assertBool "the per-lock, per-core cost 3 · tCs = 180 µs (the board's half)"
    (decide (3 * tCs60 = 180))
  assertBool "the RPi5 uniform envelope maxLockSetSize·3·60 = 5760 (moves with the ceiling)"
    (decide (maxLockSetSize * (3 * tCs60) = 5760))
  -- The envelope is NOT the tick-budget claim: it exceeds 1 ms, and did at 8 too.
  assertBool "NEGATIVE: the uniform envelope does not itself fit the 1 ms budget"
    (decide (¬ (maxLockSetSize * (3 * tCs60) < 1000)))
  assertBool "chooseThreadOnCore lock-WCRT (360) ≤ RPi5 bound (5760)"
    (decide (WCRT_lockSet (chooseThreadOnCoreLockSet bootCoreId) tCs60 ≤ maxLockSetSize * (3 * tCs60)))
  assertBool "timerTickOnCore lock-WCRT (540) ≤ RPi5 bound (5760)"
    (decide (WCRT_lockSet (timerTickOnCoreLockSet bootCoreId) tCs60 ≤ maxLockSetSize * (3 * tCs60)))
  -- …and the tick's OWN footprint is what fits the 1 ms budget.
  assertBool "the tick's own lock-WCRT (540 µs) < 1000 µs (the 1 ms tick budget)"
    (decide (WCRT_lockSet (timerTickOnCoreLockSet bootCoreId) tCs60 < 1000))
  assertBool "the §3.9 RPi5 coreCount−1 = 3 (the × 3 factor)"
    (decide (numCores - 1 = 3))
  -- The plan §3.9 worked example: a typical syscall touches ≤ 4 locks, so its WCRT
  -- is ≤ 4 · 3 · 60 µs = 720 µs < 1 ms = 1000 µs — within the timer-tick budget.
  -- **This is a typical-case figure and never was the bound** (WS-RR RR7.31): the
  -- bound's first factor is `maxLockSetSize`, and the negative two blocks above is
  -- the half that says so.  The plan's §7.2 quoted this product as the bound for
  -- three cuts; it is pinned here beside its own boundary so the two cannot be
  -- read as one claim.
  assertBool "typical syscall (4 locks) WCRT = 720 µs < 1000 µs (1 ms tick budget)"
    (decide (4 * (3 * tCs60) < 1000))
  assertBool "a 4-lock footprint's WCRT_lockSet is ≤ the maxLockSetSize bound"
    (decide (4 * (3 * tCs60) ≤ maxLockSetSize * (3 * tCs60)))
  -- WS-RR RR7.31: the boundary at 60 µs is five locks, not four — so "typical ≤ 4"
  -- had a whole lock of headroom and still said nothing about the ceiling.
  assertBool "at 60 µs the 1 ms tick admits five locks and refuses six"
    (decide (5 * (3 * tCs60) ≤ 1000) && decide (¬ (6 * (3 * tCs60) ≤ 1000)))
  -- WS-RR RR7.31: the useful statement — the budget solved for the per-lock cost.
  -- The divisor is `maxLockSetSize · (numCores − 1)`, so a 1 ms budget admits
  -- `1000 ÷ 96 = 10 µs` at the `v0.37.6` post-transfer receive slot's ceiling of
  -- thirty-two (it was `1000 ÷ 93 = 10 µs` at the reply transfer CDT lock's
  -- thirty-one, `1000 ÷ 90 = 11 µs` at the reply transfer's thirty,
  -- `1000 ÷ 87 = 11 µs` at the `v0.37.5` receive slot's twenty-nine,
  -- `1000 ÷ 84 = 11 µs` at WS-ZA ZA4.7's twenty-eight,
  -- `1000 ÷ 81 = 12 µs` at WS-ZA ZA4.6's twenty-seven,
  -- `1000 ÷ 72 = 13 µs` at WS-HP HP10.6's twenty-four,
  -- `1000 ÷ 69 = 14 µs` at WS-HP HP3.1's twenty-three,
  -- `1000 ÷ 66 = 15 µs` at WS-RM (`v0.35.6`)'s twenty-two and
  -- `1000 ÷ 63 = 15 µs` at PR #894's twenty-one — the **same** floor, which is
  -- why *that* raise cost the admissible section nothing and this one does —
  -- `1000 ÷ 48 = 20 µs` at `v0.35.4`'s sixteen, `1000 ÷ 42 = 23 µs` at OD3.13's
  -- fourteen, `1000 ÷ 39 = 25 µs` at OD3.7's
  -- thirteen, `1000 ÷ 33 = 30 µs` at OD3.5's eleven and `1000 ÷ 27 = 37 µs` at
  -- RR7.11's nine), and every declared
  -- footprint then fits by
  -- `WCRT_lockSet_le_budget_of_admissible`.  The divisor is pinned first, as the
  -- thing the figure is a function of: pinning only the quotient is what made
  -- the envelope witness above go stale twice — and it is what makes the
  -- *unchanged* quotient checkable here, since a divisor left at 69 would report
  -- a 14 µs cost while describing a ceiling the tree no longer declares.
  assertBool "the admissible-cost divisor is maxLockSetSize · (numCores − 1) = 96"
    (decide (maxLockSetSize * (numCores - 1) = 96))
  assertBool "…so the 1 ms tick admits a 10 µs per-lock critical section"
    (decide (admissibleCriticalSection rpi5TickBudgetMicros = 10))
  assertBool "…and at that cost the declared ceiling fits the budget"
    (decide (maxLockSetSize * (3 * admissibleCriticalSection rpi5TickBudgetMicros)
      ≤ rpi5TickBudgetMicros))
  assertBool "NEGATIVE: one microsecond more per lock does not fit"
    (decide (¬ (maxLockSetSize * (3 * (admissibleCriticalSection rpi5TickBudgetMicros + 1))
      ≤ rpi5TickBudgetMicros)))

/-- §3.3: SM5.J.2 — the combined `WCRT_smp` decomposition + monotonicity.  With an R5
domain bound of, say, 50 ticks (in a common time base) and the timer-tick lock
contention 540, the combined SMP WCRT is `50 + 540 = 590`. -/
private def runWcrtSmpChecks : IO Unit := do
  IO.println "--- §3.3 SM5.J.2 combined WCRT_smp (R5 latency + lock contention) ---"
  -- Use abstract R5 parameters whose wcrtBound evaluates to a concrete value:
  -- wcrtBound D L_max N B P = D·L_max + N·(B+P).  Take D=5,L_max=10,N=2,B=3,P=2 ⇒
  -- 5·10 + 2·(3+2) = 50 + 10 = 60.
  assertBool "wcrtBound 5 10 2 3 2 = 60 (R5 scheduling-latency term)"
    (decide (Liveness.wcrtBound 5 10 2 3 2 = 60))
  assertBool "WCRT_smp = R5 term (60) + timerTick lock-WCRT (540) = 600"
    (decide (WCRT_smp 5 10 2 3 2 (timerTickOnCoreLockSet bootCoreId) tCs60 = 600))
  assertBool "the R5 term (60) is a lower component of the combined bound (600)"
    (decide (Liveness.wcrtBound 5 10 2 3 2 ≤ WCRT_smp 5 10 2 3 2 (timerTickOnCoreLockSet bootCoreId) tCs60))
  assertBool "the lock term (540) is a lower component of the combined bound (600)"
    (decide (WCRT_lockSet (timerTickOnCoreLockSet bootCoreId) tCs60 ≤ WCRT_smp 5 10 2 3 2 (timerTickOnCoreLockSet bootCoreId) tCs60))
  -- Monotonicity: a longer footprint (timerTick, 3 locks) has a larger lock-WCRT
  -- than a shorter one (replenish, 1 lock).
  assertBool "WCRT_lockSet is monotone in footprint length (replenish 180 ≤ timerTick 540)"
    (decide (WCRT_lockSet (replenishOnCoreLockSet bootCoreId) tCs60
              ≤ WCRT_lockSet (timerTickOnCoreLockSet bootCoreId) tCs60))
  -- Monotonicity in the per-lock cost: the same footprint at a larger tCs costs more.
  assertBool "WCRT_lockSet is monotone in the per-lock cost (chooseThread at tCs=30 ≤ tCs=60)"
    (decide (WCRT_lockSet (chooseThreadOnCoreLockSet bootCoreId) 30
              ≤ WCRT_lockSet (chooseThreadOnCoreLockSet bootCoreId) 60))

/-- §3.4: SM5.J.4 — the per-core idle thread guarantees no core stalls.  On the
idle-stored fixture, `idleDispatchableOnCore` holds and the scheduling point runs
the idle thread from the selection fallback; the bare empty core has no idle to
run. -/
private def runNoStallChecks : IO Unit := do
  IO.println "--- §3.4 SM5.J.4 per-core no-stall (the idle fallback leaves a current thread) ---"
  assertBool "after the store: idleDispatchableOnCore holds"
    (decide (idleDispatchableOnCore stEmptyIdle bootCoreId = true))
  assertBool "after the store: the scheduling point runs the idle thread (no stall)"
    (decide (scheduledCurrent stEmptyIdle bootCoreId = some (idleThreadId bootCoreId)))
  assertBool "bare empty core: no idle thread is dispatchable"
    (decide (idleDispatchableOnCore stEmpty bootCoreId = false))
  -- The ∀-CORE non-vacuity witness: `schedulerNoStall_smp`'s premise (every
  -- core's idle dispatchable) is genuinely satisfiable — store idle on ALL 4
  -- cores and `decide` the premise + per-core scheduling point on the concrete state.
  assertBool "all-cores fixture: idleDispatchableOnCore holds on EVERY core (the ∀-core premise)"
    (allCores.all (fun c => idleDispatchableOnCore stAllIdle c))
  assertBool "all-cores fixture: EVERY core runs its own idle thread (no core stalls)"
    (allCores.all (fun c => scheduledCurrent stAllIdle c == some (idleThreadId c)))
  assertBool "all-cores fixture: no idle thread is on any run queue"
    (allCores.all (fun c' => stAllIdle.runQueueWalk c' == []))

/-- §3.5: the completion-pass refinements — the execution-sensitive bridge formula,
the cycle-commensurate combined bound, and the access-mode soundness. -/
private def runRefinementChecks : IO Unit := do
  IO.println "--- §3.5 SM5.J completion: execution bridge + cycle units + mode soundness ---"
  -- Bridge: WCRT_lockSet = the SM3.D uniform formula |footprint| · (numCores−1) · tCs;
  -- here for the 3-lock timer footprint at tCs=60 ⇒ 3 · 3 · 60 = 540, the same value
  -- Concurrency.totalWaitCost yields for a size-3 LockSet.
  assertBool "execution bridge: WCRT_lockSet(timerTick,60)=540 matches the size·(numCores−1)·tCs formula"
    (decide (WCRT_lockSet (timerTickOnCoreLockSet bootCoreId) tCs60
              = (timerTickOnCoreLockSet bootCoreId).length * ((numCores - 1) * tCs60)))
  -- Cycle-commensurate units: with cyclesPerTick=1000 (1 µs/tick = 1000 ns), the R5
  -- term scales: WCRT_smp_cycles 1000 (wcrtBound=60) ... = 1000·60 + 540 = 60540.
  assertBool "cycle units: WCRT_smp_cycles 1000 5 10 2 3 2 (timerTick) 60 = 1000·60 + 540 = 60540"
    (decide (WCRT_smp_cycles 1000 5 10 2 3 2 (timerTickOnCoreLockSet bootCoreId) tCs60 = 60540))
  assertBool "cycle units: WCRT_smp_cycles 1 = WCRT_smp (cyclesPerTick=1 collapses to the base)"
    (decide (WCRT_smp_cycles 1 5 10 2 3 2 (timerTickOnCoreLockSet bootCoreId) tCs60
              = WCRT_smp 5 10 2 3 2 (timerTickOnCoreLockSet bootCoreId) tCs60))
  -- Access-mode soundness: a read footprint and a write footprint of the same shape
  -- have the same WCRT_lockSet (the worst case is all-writers, mode-agnostic).
  assertBool "mode soundness: read-mode and write-mode 2-lock footprints have equal WCRT_lockSet"
    (decide (WCRT_lockSet [(LockKey.runQueue bootCoreId, AccessMode.read)] tCs60
              = WCRT_lockSet [(LockKey.runQueue bootCoreId, AccessMode.write)] tCs60))
  -- The SGI-handler footprint (= switch, 2 locks) and the complete-timer footprint are
  -- both within the RPi5 bound (the §3 completion per-op bounds).
  assertBool "SGI-handler lock-WCRT (= switch, 360) ≤ RPi5 bound (1980)"
    (decide (WCRT_lockSet (handleRescheduleSgiOnCoreLockSet bootCoreId) tCs60 ≤ maxLockSetSize * (3 * tCs60)))

/-- §3.6: the SM5.J theorem-inventory partition counts (compiled-`decide` guards). -/
private def runInventoryChecks : IO Unit := do
  IO.println "--- §3.6 SM5.J inventory partition counts ---"
  assertBool "inventory has 41 entries"
    (decide (perCoreWcrtTheorems.length = 41))
  assertBool "lockSetWcrt category has 10 entries"
    (decide ((perCoreWcrtTheorems.filter (fun t => t.category == .lockSetWcrt)).length = 10))
  assertBool "rpi5Bound category has 9 entries"
    (decide ((perCoreWcrtTheorems.filter (fun t => t.category == .rpi5Bound)).length = 9))
  assertBool "perOp category has 14 entries"
    (decide ((perCoreWcrtTheorems.filter (fun t => t.category == .perOp)).length = 14))
  assertBool "executionBridge category has 2 entries"
    (decide ((perCoreWcrtTheorems.filter (fun t => t.category == .executionBridge)).length = 2))
  assertBool "liveness category has 6 entries"
    (decide ((perCoreWcrtTheorems.filter (fun t => t.category == .liveness)).length = 6))
  assertBool "inventory identifiers are duplicate-free"
    (decide (perCoreWcrtTheorems.map (·.identifier)).Nodup)

def main : IO Unit := do
  IO.println "=== WS-SM SM5.J — WCRT-under-fine-locks suite ==="
  runPerOpExactChecks
  runRpi5BoundChecks
  runWcrtSmpChecks
  runNoStallChecks
  runRefinementChecks
  runInventoryChecks
  IO.println "=== SM5.J suite: all assertions passed ==="

end SeLe4n.Testing.SmpWcrt

def main : IO Unit := SeLe4n.Testing.SmpWcrt.main
