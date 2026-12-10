-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.API
import SeLe4n.Kernel.InformationFlow.PerCoreSchedulerNonInterference

/-!
# Dispatch arms lifted to the operation they call

Dispatch arms whose projection theorem covered only a below-API, inner or
pre-SMP operation, each restated over the operation the arm calls
(WS-SX SX52, D78/D80):

* `.schedContextBind` (`schedContextBindLabelGate` over the arm, as the checked
  capability-only dispatch runs it): the thread
  branch was covered (`schedContextBind_preserves_projection`); the
  notification branch (`schedContextBindNotification`) is covered here, and the
  arm as a whole, the label gate deciding the bound object's label.

* `.vspaceUnmap` (`vspaceUnmapFrameCap`): the inner `vspaceUnmapPage` was
  covered; the arm's teardown of the page its frame capability records
  (`unmapPageState`, with the shootdown round and the instruction-cache
  broadcast) and the record's clear are covered here.
* `.notificationSignal` (`notificationSignalBoundCrossCoreDispatchChecked`): the
  bound-delivery path was covered in two-state form
  (`notificationSignalBoundOnCore_bound_path_NI_smp`); the checked dispatch the
  arm calls, gates and donation included, is covered here on every core.

The capability-only arms run no flow gate on their target, so each theorem
takes the objects the arm writes hidden (D81).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

section OperationLiftProjection

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **`schedContextBindNotification` is invisible** when the context and the
notification are hidden: the link writes the context's notification word and
the notification's context word, each in its hidden slot. -/
theorem schedContextBindNotification_preserves_projection {st st' : SystemState}
    {vScId : SeLe4n.ValidObjId} {ntfnId : SeLe4n.ObjId}
    (hScHigh : objectObservable ctx observer vScId.val = false)
    (hNtfnHigh : objectObservable ctx observer ntfnId = false)
    (hObjInv : st.objects.invExt)
    (hStep : schedContextBindNotification vScId ntfnId st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold schedContextBindNotification at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · cases hStep
    · split at hStep
      · cases hStep
      · split at hStep
        · cases hStep
        · cases hStep
          unfold bindNotificationSchedLink
          have h1 := hiddenObjectsWrite.updateSchedContext (ctx := ctx) (observer := observer) st
            (SeLe4n.SchedContextId.ofObjId vScId.val)
            (fun sc => { sc with notificationCode := ntfnId.val + 1 }) hObjInv hScHigh
          have hInv1 := SystemState.updateSchedContext_preserves_objects_invExt st
            (SeLe4n.SchedContextId.ofObjId vScId.val)
            (fun sc => { sc with notificationCode := ntfnId.val + 1 }) hObjInv
          exact (h1.trans (hiddenObjectsWrite.modifyObject _ ntfnId _ hInv1 hNtfnHigh)).projection

/-- **The live `.schedContextBind` arm is invisible** when its context is
hidden, and, on the thread path, the bound thread's TCB.  The checked
capability-only dispatch runs this arm as its label gate over the arm
(`dispatchCapabilityOnlyChecked` at `.schedContextBind` on an object).  The label gate binds
only a thread or a notification of the context's label
(`schedContextBindLabelAdmits`, `schedContextBindNotificationLabelAdmits`), so
the notification and the thread's identity are hidden with the context. -/
theorem schedContextBindLabelGate_preserves_projection {st st' : SystemState}
    {decoded : SyscallDecodeResult} {cap : Capability} {tid : SeLe4n.ThreadId}
    {e : CoreId} {k : Kernel Unit} {scId : SeLe4n.ObjId}
    (hSid : decoded.syscallId = .schedContextBind)
    (hTarget : cap.target = .object scId)
    (hC : dispatchCapabilityOnly decoded cap tid e = some k)
    (hScHigh : objectObservable ctx observer scId = false)
    (hTcbHigh : ∀ vT, resolveSchedContextBindThread tid
        (schedContextBindArgsOf st tid decoded.msgInfo.extraCaps) st = .ok vT →
      objectObservable ctx observer vT.val.toObjId = false)
    (hObjInv : st.objects.invExt)
    (hGate : schedContextBindLabelGate ctx decoded.msgInfo.extraCaps tid scId k st =
      .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  have hK := schedContextBindLabelGate_ok hGate
  unfold dispatchCapabilityOnly at hC
  rw [hSid, hTarget] at hC
  simp only [Option.some.injEq] at hC
  subst hC
  dsimp only at hK
  cases hN : resolveSchedContextBindNotificationCode tid
      (schedContextBindArgsOf st tid decoded.msgInfo.extraCaps) st with
  | succ n =>
    have hAdm := schedContextBindLabelGate_admits_notification hGate hN
    rw [hN] at hK
    dsimp only at hK
    split at hK
    · cases hK
    · next vScId hV =>
      have hVal := validateObjIdArg_ok_val scId vScId hV
      have hNtfn : objectObservable ctx observer ⟨n⟩ = false := by
        unfold objectObservable at hScHigh ⊢
        rw [← schedContextBindNotificationLabelAdmits_eq hAdm]; exact hScHigh
      exact schedContextBindNotification_preserves_projection (hVal ▸ hScHigh) hNtfn hObjInv hK
  | zero =>
    rw [hN] at hK
    dsimp only at hK
    split at hK
    · cases hK
    · next vT hT =>
      have hAdm := schedContextBindLabelGate_admits hGate hN hT
      split at hK
      · cases hK
      · next vScId hV =>
        have hVal := validateObjIdArg_ok_val scId vScId hV
        have hThread : threadObservable ctx observer vT.val = false := by
          unfold objectObservable at hScHigh
          unfold threadObservable
          rw [← schedContextBindLabelAdmits_eq hAdm]; exact hScHigh
        exact schedContextBind_preserves_projection hObjInv (hVal ▸ hScHigh) hThread
          (hTcbHigh vT hT) hK

/-- **The configure's resume tail is invisible on every core** when the bound
thread is hidden: it leaves the state, takes the thread off its home core's run
queue, or places it there and raises that core's reschedule flag. -/
theorem configureResumeBound_lowEquivalent (st : SystemState) (t : SeLe4n.ThreadId)
    (sc : SchedContext) (hT : threadObservable ctx observer t = false) :
    lowEquivalent_smp ctx observer (SchedContextOps.configureResumeBound st t sc) st := by
  unfold SchedContextOps.configureResumeBound
  dsimp only
  split
  · split
    · exact lowEquivalent_smp_refl st
    · exact runRemoveOnCore_lowEquivalent st _ t hT
  · split
    · split
      · exact lowEquivalent_smp_trans (markReschedulePendingOnCore_lowEquivalent _ _)
          (runEnqueueOnCore_lowEquivalent st _ t _ hT)
      · split
        · exact markReschedulePendingOnCore_lowEquivalent st _
        · exact lowEquivalent_smp_refl st
    · exact lowEquivalent_smp_refl st

/-- **`schedContextConfigure` preserves the projection, over its step**, when
the context and its bound thread are hidden: the replenishment purge and the
release placement edit only the hidden context's release state, the store
rewrites the context in its hidden slot, the candidacy mark raises reschedule
flags no view shows, and the resume tail moves only the hidden thread
(`configureResumeBound_lowEquivalent`).  Restates the closure form. -/
theorem schedContextConfigure_preserves_projection {st st' : SystemState}
    {vScId : SeLe4n.ValidObjId} {budget period : Nat} {extraRefills badge flags : UInt64}
    (hScHigh : objectObservable ctx observer vScId.val = false)
    (hBoundHigh : ∀ sc t, st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val) = some sc →
      sc.boundThread = some t → threadObservable ctx observer t = false)
    (hObjInv : st.objects.invExt)
    (hStep : SchedContextOps.schedContextConfigure vScId budget period extraRefills badge flags st
      = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold SchedContextOps.schedContextConfigure at hStep
  split at hStep
  · cases hStep
  · split at hStep
    · next sc hSc =>
      dsimp only at hStep
      split at hStep
      · have hPurge := purgeReplenishment_preserves_projection ctx observer st
          ⟨vScId.val.toNat⟩ hScHigh
        have hInvP := SchedContextOps.purgeReplenishment_objects_invExt st ⟨vScId.val.toNat⟩ hObjInv
        split at hStep
        · cases hStep
        · next st0 hStore =>
          have h0 := (storeObject_preserves_projection ctx observer _ st0 _ _ hScHigh hInvP
            hStore).trans hPurge
          split at hStep
          · cases hStep; exact h0
          · next t hB =>
            have hT := hBoundHigh sc t hSc hB
            have h1 := (releasePlace_preserves_projection ctx observer st0
              (determineTargetCore st t) ⟨vScId.val.toNat⟩ hScHigh).trans h0
            split at hStep
            · cases hStep
              exact ((configureResumeBound_lowEquivalent _ t _ hT bootCoreId).trans
                (markCandidacyGainFor_preserves_projection ctx observer _ t _)).trans h1
            · cases hStep; exact h1
      · cases hStep
    · cases hStep

/-- The retired closure form of `schedContextConfigure_preserves_projection`
follows from the step form, its closure premise discharged. -/
example {st : SystemState} {vScId : SeLe4n.ValidObjId} {budget period : Nat}
    {extraRefills badge flags : UInt64}
    (hScHigh : objectObservable ctx observer vScId.val = false)
    (hBoundHigh : ∀ sc t, st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val) = some sc →
      sc.boundThread = some t → threadObservable ctx observer t = false)
    (hObjInv : st.objects.invExt) :
    ∀ stFinal, SchedContextOps.schedContextConfigure vScId budget period extraRefills badge flags st
        = .ok ((), stFinal) →
      projectState ctx observer stFinal = projectState ctx observer st :=
  fun _ hStep => schedContextConfigure_preserves_projection hScHigh hBoundHigh hObjInv hStep

/-- **The live `.schedContextConfigure` arm (`schedControlConfigure`) preserves
the projection** when the context and its bound thread are hidden, with the
contexts that thread names: a context whose thread is homed on another core
moves it first (`setThreadCpuAffinityWithMigration_preserves_projection`), which
keeps the context's binding (`setThreadCpuAffinityWithMigration_scView`), and is
then configured (`schedContextConfigure_preserves_projection`). -/
theorem schedControlConfigure_preserves_projection {st st' : SystemState}
    {core : CoreId} {vScId : SeLe4n.ValidObjId} {budget period : Nat}
    {extraRefills badge flags : UInt64}
    (hScHigh : objectObservable ctx observer vScId.val = false)
    (hBoundHigh : ∀ sc t, st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val) = some sc →
      sc.boundThread = some t → threadHidden ctx observer t)
    (hBoundCtxHigh : ∀ sc t tcb s, st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val)
        = some sc → sc.boundThread = some t → st.getTcb? t = some tcb →
      tcb.schedContextBinding.scId? = some s → objectObservable ctx observer s.toObjId = false)
    (hObjInv : st.objects.invExt)
    (hStep : SchedContextOps.schedControlConfigure core vScId budget period extraRefills badge
      flags st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  rcases SchedContextOps.schedControlConfigure_ok_cases hStep with h |
    ⟨sc, t, stMoved, sgi, hSc, hB, -, hMove, h⟩
  · exact schedContextConfigure_preserves_projection hScHigh
      (fun sc t hS hB => (hBoundHigh sc t hS hB).1) hObjInv h
  · have hT := hBoundHigh sc t hSc hB
    have hM := setThreadCpuAffinityWithMigration_preserves_projection ctx observer st t
      (some core) core stMoved sgi hT.1 hT.2 (fun tcb s hTcb hS => hBoundCtxHigh sc t tcb s hSc hB hTcb hS)
      hObjInv hMove
    have hInvM := setThreadCpuAffinityWithMigration_preserves_objects_invExt st t (some core) core
      hObjInv (stMoved, sgi) hMove
    have hView := (SchedContextOps.setThreadCpuAffinityWithMigration_scView hObjInv hInvM hMove).1
      (SeLe4n.SchedContextId.ofObjId vScId.val)
    refine (schedContextConfigure_preserves_projection hScHigh ?_ hInvM h).trans hM
    intro sc' t' hS' hB'
    rw [hS', hSc] at hView
    simp only [Option.map_some, Option.some.injEq] at hView
    have : sc'.boundThread = sc.boundThread := by
      have := congrArg SchedContext.boundThread hView
      simpa [SchedContext.withoutRelease] using this
    rw [hB', hB] at this
    cases this
    exact hT.1

/-- **`schedContextUnbind` preserves the projection, over its step**, when the
context and its bound thread are hidden: the thread is taken off the core
running it, the context and the thread's binding words are rewritten in their
hidden slots, the thread is requeued on its home core, and the purge, the
candidacy mark and the key-change mark write only the hidden context's release
state and reschedule flags no view shows.  Restates the closure form. -/
theorem schedContextUnbind_preserves_projection {st st' : SystemState}
    {vScId : SeLe4n.ValidObjId}
    (hScHigh : objectObservable ctx observer vScId.val = false)
    (hBoundHigh : ∀ sc t, st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val) = some sc →
      sc.boundThread = some t → threadHidden ctx observer t)
    (hObjInv : st.objects.invExt)
    (hStep : SchedContextOps.schedContextUnbind vScId st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  unfold SchedContextOps.schedContextUnbind at hStep
  split at hStep
  · next sc hSc hW =>
    have hGet : st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val) = some sc := by
      have := SystemState.getSchedContextWitnessed?_val st (SeLe4n.SchedContextId.ofObjId vScId.val)
      rw [hW] at this
      simpa using this.symm
    split at hStep
    · cases hStep
    · next tid hB =>
      have hT := hBoundHigh sc tid hGet hB
      split at hStep
      · next tcb hTcb =>
        cases hStep
        refine (markKeyChangeFor_lowEquivalent (ctx := ctx) (observer := observer) _ tid _
          bootCoreId).trans ?_
        refine (markCandidacyGainFor_preserves_projection ctx observer _ tid _).trans ?_
        refine (purgeReplenishment_preserves_projection ctx observer _ ⟨vScId.val.toNat⟩ hScHigh).trans ?_
        have hQ : ∀ (s0 : SystemState) home prio b,
            projectState ctx observer (SchedContextOps.schedContextUnbindQueueStage s0 home tid prio b)
              = projectState ctx observer s0 := by
          intro s0 home prio b
          unfold SchedContextOps.schedContextUnbindQueueStage
          split
          · exact runRequeueOnCore_preserves_projection ctx observer s0 home tid prio hT.1
          · split
            · exact (lowEquivalent_smp_trans (markReschedulePendingOnCore_lowEquivalent _ _)
                (runEnqueueOnCore_lowEquivalent s0 home tid prio hT.1)) bootCoreId
            · rfl
        refine (hQ _ _ _ _).trans ?_
        have hSched : projectState ctx observer
            { st with scheduler := match runningCoreOf? st tid with
              | some runCore => (st.scheduler.setCurrentOnCore runCore none)
                  |>.markReschedulePendingOnCore runCore
              | none => st.scheduler } = projectState ctx observer st := by
          cases hR : runningCoreOf? st tid with
          | none => rfl
          | some rc =>
            have hCur : currentHiddenOn ctx observer st rc := by
              intro t' ht'
              rw [runningCoreOf?_some_currentOnCore hR] at ht'
              cases ht'; exact hT.1
            exact (lowEquivalent_smp_trans (markReschedulePendingOnCore_lowEquivalent _ rc)
              (setCurrentOnCore_lowEquivalent st rc none hCur (fun _ h => by cases h))) bootCoreId
        refine ((hiddenObjectsWrite.updateTcb _ tid _
          (SystemState.rewriteObject_preserves_objects_invExt _ _ _ _ (by exact hObjInv))
          hT.2).projection).trans ?_
        refine (rewriteObject_lowEquivalent (ctx := ctx) (observer := observer) _ _ _ _
          (by exact hObjInv) hScHigh bootCoreId).trans ?_
        exact hSched
      · cases hStep
        exact (purgeReplenishment_preserves_projection ctx observer _ ⟨vScId.val.toNat⟩ hScHigh).trans
          (rewriteObject_lowEquivalent (ctx := ctx) (observer := observer) _ _ _ _ hObjInv
            hScHigh bootCoreId)
  · cases hStep

/-- The retired closure form of `schedContextUnbind_preserves_projection`
follows from the step form, its closure premise discharged. -/
example {st : SystemState} {vScId : SeLe4n.ValidObjId}
    (hScHigh : objectObservable ctx observer vScId.val = false)
    (hBoundHigh : ∀ sc t, st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val) = some sc →
      sc.boundThread = some t → threadHidden ctx observer t)
    (hObjInv : st.objects.invExt) :
    ∀ stFinal, SchedContextOps.schedContextUnbind vScId st = .ok ((), stFinal) →
      projectState ctx observer stFinal = projectState ctx observer st :=
  fun _ hStep => schedContextUnbind_preserves_projection hScHigh hBoundHigh hObjInv hStep

/-- **The live `.schedContextUnbind` arm (`schedContextUnbindAllOnCore`)
preserves the projection** when the context and its bound thread are hidden:
the per-core thread unbind is the single-core unbind
(`schedContextUnbind_preserves_projection`), then the notification's unbind
(the context's notification word, and the notification's context word, shown
only where the context is) and the reply stack's (a stack link the projection
strips, and the context's head). -/
theorem schedContextUnbindAllOnCore_preserves_projection {st st' : SystemState}
    {vScId : SeLe4n.ValidObjId} {executingCore : CoreId} {sgi : Option (CoreId × SgiKind)}
    (hScHigh : objectObservable ctx observer vScId.val = false)
    (hBoundHigh : ∀ sc t, st.getSchedContext? (SeLe4n.SchedContextId.ofObjId vScId.val) = some sc →
      sc.boundThread = some t → threadHidden ctx observer t)
    (hObjInv : st.objects.invExt)
    (hStep : SchedContextOps.schedContextUnbindAllOnCore vScId executingCore st = .ok (st', sgi)) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨stU, hU, rfl⟩ := SchedContextOps.schedContextUnbindAllOnCore_ok hStep
  have hPU : projectState ctx observer stU = projectState ctx observer st ∧ stU.objects.invExt := by
    rcases hU with ⟨rfl, -⟩ | ⟨-, -, h⟩
    · exact ⟨rfl, hObjInv⟩
    · exact ⟨schedContextUnbind_preserves_projection hScHigh hBoundHigh hObjInv h,
        schedContextUnbind_preserves_objects_invExt vScId st stU hObjInv h⟩
  have hInvN := unbindSchedContextNotification_preserves_objects_invExt stU
    (SeLe4n.SchedContextId.ofObjId vScId.val) hPU.2
  exact (schedContextUnbindReply_hidden ctx observer hInvN hScHigh).trans
    (((projectedObjectsWrite.unbindSchedContextNotification _ _ hPU.2
      (Or.inl hScHigh)).projection).trans hPU.1)

/-- **One page's unmap is invisible** when the root its ASID resolves to is
hidden: the root is stored without the page in its hidden slot, and (WS-SX
SX53.3 part 3.5.2) the page's leaf entry is invalidated in a table that root
holds, which carries the root's label (`tableLabelsFollowRoots`); the
physical-write ledger, the TLB, the shootdown round, the initiator's drain and
the instruction-cache broadcast write state no view shows. -/
theorem unmapPageState_preserves_projection (ec : CoreId) (asid : SeLe4n.ASID)
    (vaddr : SeLe4n.VAddr) (st : SystemState) (hObjInv : st.objects.invExt)
    (hRootHigh : ∀ rootId root, Architecture.resolveAsidRoot st asid = some (rootId, root) →
      objectObservable ctx observer rootId = false)
    (hLabels : tableLabelsFollowRoots ctx st) :
    projectState ctx observer (unmapPageState ec asid vaddr st) = projectState ctx observer st := by
  cases hR : Architecture.resolveAsidRoot st asid with
  | none => unfold unmapPageState; rw [hR]
  | some p =>
    obtain ⟨rootId, root⟩ := p
    cases hU : root.unmapPage vaddr with
    | none => unfold unmapPageState; rw [hR]; simp only [hU]
    | some root' =>
      obtain ⟨-, hObj, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hR
      have hInv0 : (Architecture.recordPhysicalWrites st
          (Architecture.mappingStore? st root' vaddr).toList).objects.invExt := by
        simpa using hObjInv
      have hSt := storeObject_eq_storeObjectState rootId (.vspaceRoot root')
        (Architecture.recordPhysicalWrites st (Architecture.mappingStore? st root' vaddr).toList)
      have hS := storeObject_preserves_projection ctx observer _ _
        rootId (.vspaceRoot root') (hRootHigh rootId root hR) hInv0 hSt
      have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInv0 hSt
      have hTabs : ∀ r, (storeObjectState rootId (.vspaceRoot root')
          (Architecture.recordPhysicalWrites st
            (Architecture.mappingStore? st root' vaddr).toList)).objects[rootId]?
            = some (.vspaceRoot r) → ∀ s ∈ r.tables, objectObservable ctx observer s.table = false := by
        intro r hr s hs
        rw [storeObject_objects_eq _ _ _ _ hInv0 hSt] at hr
        cases hr
        rw [VSpaceRoot.unmapPage_tables_eq _ _ _ hU] at hs
        exact tableLabelsFollowRoots.hidden hLabels hObj (hRootHigh rootId root hR) hs
      have hW := writeSlotEntry_preserves_projection (ctx := ctx) (observer := observer) hInv1
        (hRootHigh rootId root hR) hTabs
        (Architecture.writeSlotEntry_eq_state rootId 4 (Architecture.leafEntryIndex vaddr) 0 0 _)
      refine Eq.trans ?_ (hW.trans (hS.trans rfl))
      unfold unmapPageState
      rw [hR]
      simp only [hU]
      generalize Architecture.writeSlotEntryState rootId 4 (Architecture.leafEntryIndex vaddr) 0 0
        (storeObjectState rootId (.vspaceRoot root') (Architecture.recordPhysicalWrites st
          (Architecture.mappingStore? st root' vaddr).toList)) = X
      cases Architecture.unmapIcacheOperand st asid vaddr <;> rfl

/-- **The live `.vspaceUnmap` arm (`vspaceUnmapFrameCap`) preserves the
projection** when the CNode holding the frame capability is hidden, and the
root the recorded page's ASID resolves to, with every table a root holds
labelled as its root (`tableLabelsFollowRoots`, for the leaf entry the unmap
invalidates): the capability records at most one page (`slotMappedPages`),
whose unmap, when it is still live, is `unmapPageState_preserves_projection`; the record's clear is a store of the
hidden CNode. -/
theorem vspaceUnmapFrameCap_preserves_projection {ec : CoreId} {addr : CSpaceAddr}
    {st st' : SystemState}
    (hCNodeHigh : objectObservable ctx observer addr.cnode = false)
    (hRootHigh : ∀ p ∈ slotMappedPages st addr, ∀ rootId root,
      Architecture.resolveAsidRoot st p.asid = some (rootId, root) →
        objectObservable ctx observer rootId = false)
    (hLabels : tableLabelsFollowRoots ctx st)
    (hObjInv : st.objects.invExt)
    (hStep : vspaceUnmapFrameCap ec addr st = .ok ((), st')) :
    projectState ctx observer st' = projectState ctx observer st := by
  obtain ⟨st1, hU, hC⟩ := vspaceUnmapFrameCap_cases hStep
  have hInv1 := (unmapLivePages_ok_frame ec _ st st1 hObjInv hU).1
  obtain ⟨_, _, -, -, hS⟩ := cspaceClearFrameMapping_ok_decompose addr st1 st' hC
  refine (storeObject_preserves_projection ctx observer st1 st' _ _ hCNodeHigh hInv1 hS).trans ?_
  rw [unmapLivePages_eq_ok_state] at hU
  cases hU
  have hOne : slotMappedPages st addr = [] ∨ ∃ p, slotMappedPages st addr = [p] := by
    unfold slotMappedPages
    cases (st.slotCapAt addr).bind (capabilityMappedPage st) with
    | none => exact .inl rfl
    | some p => exact .inr ⟨p, rfl⟩
  rcases hOne with h0 | ⟨p, h1⟩
  · rw [h0]; rfl
  · have hP := hRootHigh p (by rw [h1]; exact List.mem_singleton_self p)
    rw [h1]
    unfold unmapLivePagesState
    split
    · exact unmapPageState_preserves_projection ec p.asid p.vaddr st hObjInv hP hLabels
    · rfl

/-- **The live `.notificationSignal` arm's transition
(`notificationSignalBoundCrossCoreDispatchChecked`) is invisible on every
core** when what the signal writes is hidden (`boundSignalHidden`): each gate
refuses in the state it was handed, and a passed gate runs seL4's `sendSignal`
(`sendSignalOnCore_lowEquivalent`), the wake and the donation to the thread it
woke. -/
theorem notificationSignalBoundCrossCoreDispatchChecked_lowEquivalent (n : SeLe4n.ObjId)
    (signaler : SeLe4n.ThreadId) (badge : SeLe4n.Badge) (c : CoreId) (st : SystemState)
    (hInv : st.objects.invExt) (h : boundSignalHidden ctx observer st n) :
    lowEquivalent_smp ctx observer
      (notificationSignalBoundCrossCoreDispatchChecked ctx n signaler badge c st).1 st :=
  notificationSignalBoundCrossCoreDispatchChecked_induct
    (fun s => lowEquivalent_smp ctx observer s st) ctx n signaler badge c st
    (lowEquivalent_smp_refl st) (sendSignalOnCore_lowEquivalent n badge c st hInv h)

/-- The boot core's reading of the checked signal's every-core statement. -/
theorem notificationSignalBoundCrossCoreDispatchChecked_preserves_projection
    (n : SeLe4n.ObjId) (signaler : SeLe4n.ThreadId) (badge : SeLe4n.Badge) (c : CoreId)
    (st : SystemState) (hInv : st.objects.invExt) (h : boundSignalHidden ctx observer st n) :
    projectState ctx observer
        (notificationSignalBoundCrossCoreDispatchChecked ctx n signaler badge c st).1 =
      projectState ctx observer st :=
  notificationSignalBoundCrossCoreDispatchChecked_lowEquivalent n signaler badge c st hInv h
    bootCoreId

end OperationLiftProjection

end SeLe4n.Kernel
