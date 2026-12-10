-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Platform.Boot.RootServer
import SeLe4n.Kernel.Architecture.MappingCoverage

/-!
# The root server's stage covers its mapping

WS-SX SX53.3 part 3.2: the boot's root-server stage (`installRootServer`)
installs the level-1 to level-3 tables on the walk to the IPC buffer, each
recorded at the slot that names it (`rootServerTable`, `rootServerTableSlot`),
and then maps the buffer, as seL4's `create_it_pt_cap` installs the initial
thread's tables before `create_ipcbuf_frame_cap` maps its buffer.  So the stage
keeps every mapping's tables (`installRootServer_preserves_mappingsCovered`) and
every slot's record (`installRootServer_preserves_tableRefsRecorded`): the
address space it writes held no slot, and so, by the fact before, no mapping.
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model
open SeLe4n.Model.Builder
open SeLe4n.Kernel
open SeLe4n.Kernel.Architecture

/-- The walk to the buffer address is complete in the stage's address space. -/
theorem rootServerVSpace_walkComplete (r : RootServerReservation) (vs : VSpaceRoot) :
    (rootServerVSpace r vs).walkComplete r.bufferVAddr = true := by
  rw [walkComplete_iff]
  intro l hl
  simp only [VSpaceRoot.translationLevels, List.mem_cons, List.not_mem_nil, or_false] at hl
  refine ⟨rootServerTableSlot r l, ?_, rfl, rfl⟩
  simp only [rootServerVSpace, rootServerTableLinks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rcases hl with rfl | rfl | rfl <;> simp

/-- A table recorded by the stage is recorded at its own slot. -/
theorem rootServerTable_installedIn (r : RootServerReservation) (vsId : SeLe4n.ObjId) (l : Nat) :
    (rootServerTable r vsId l).installedIn = some ⟨vsId, l, PageTableSlot.indexOf l r.bufferVAddr⟩ := by
  unfold rootServerTable
  split <;> simp [PageTableObject.withEntry, PageTableObject.installedAt, PageTableObject.installedIn]

/-- What the stage stores, when it runs: its objects over the state's. -/
theorem installRootServer_objects_when_run (config : PlatformConfig) (ist : IntermediateState) :
    (installRootServer config ist).state.objects = ist.state.objects ∨
    ∃ (r : RootServerReservation) (t : TCB) (cn : CNode) (vs : VSpaceRoot),
      vs.mappings.invExt ∧
      ist.state.objects[r.thread.toObjId]? = some (.tcb t) ∧
      ist.state.objects[t.cspaceRoot]? = some (.cnode cn) ∧
      ist.state.objects[t.vspaceRoot]? = some (.vspaceRoot vs) ∧
      rootServerInstallable ist.state r t cn vs = true ∧
      ∀ k, (installRootServer config ist).state.objects[k]? =
        rootServerObjects r t cn vs (fun k => ist.state.objects[k]?) k := by
  unfold installRootServer
  split
  · exact .inl rfl
  · next r _ =>
    rcases installRootServerAt_cases r ist with e | ⟨t, cn, vs, hvs, hT, hC, hV, hI, e⟩
    · rw [e]; exact .inl rfl
    · refine .inr ⟨r, t, cn, vs, hvs, hT, hC, hV, hI, fun k => ?_⟩
      rw [e, recordBootPhysicalWrites_objects, createEntries_rootServerEntries_objects hvs hT hC hV hI]

/-- An address space with a table page and no slot maps nothing, where every
mapping has its tables. -/
theorem mappings_none_of_noSlots {vs : VSpaceRoot} (hC : vs.mappingsCovered)
    (hB : vs.tableBase.isSome = true) (hT : vs.tables = []) (v : SeLe4n.VAddr) :
    vs.mappings[v]? = none := by
  cases hv : vs.mappings[v]? with
  | none => rfl
  | some e =>
    have hW := (walkComplete_iff vs v).1 (hC hB v e hv) 1 (by simp [VSpaceRoot.translationLevels])
    obtain ⟨s, hs, -⟩ := hW
    rw [hT] at hs; cases hs

/-- **The root server's stage keeps every mapping's tables**: the address space
it writes held no slot and so no mapping, and gains the three tables on the walk
to the buffer with the buffer's translation. -/
theorem installRootServer_preserves_mappingsCovered (config : PlatformConfig)
    (ist : IntermediateState) (hC : mappingsCovered ist.state) :
    mappingsCovered (installRootServer config ist).state := by
  rcases installRootServer_objects_when_run config ist with hO | ⟨r, t, cn, vs, hvs, hT, hCn, hV, hI, hObj⟩
  · intro k R hr; rw [hO] at hr; exact hC k R hr
  obtain ⟨-, -, hBase, hNoSlot, -⟩ := rootServerInstallable_spec hI
  intro k R hr
  rw [hObj k] at hr
  unfold rootServerObjects at hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · cases hr
    intro _ v e hv
    by_cases hEq : r.bufferVAddr = v
    · subst hEq; exact rootServerVSpace_walkComplete r vs
    · simp only [rootServerVSpace, RHTable_getElem?_eq_get?] at hv
      rw [RobinHood.RHTable.get_after_insert_ne _ _ _ _ (fun h => hEq (beq_iff_eq.mp h)) hvs,
        ← RHTable_getElem?_eq_get?, mappings_none_of_noSlots (hC _ vs hV) hBase hNoSlot v] at hv
      cases hv
  split at hr
  · cases hr
  split at hr
  · cases hr
  · exact hC k R hr

/-- **The root server's stage keeps every slot's table recorded**: its three
slots name the three tables it records there, every other slot names a table
the stage does not write (its four ids held nothing, and the address space,
CNode and thread it rewrites are no tables). -/
theorem installRootServer_preserves_tableRefsRecorded (config : PlatformConfig)
    (ist : IntermediateState) (hR : tableRefsRecorded ist.state) :
    tableRefsRecorded (installRootServer config ist).state := by
  rcases installRootServer_objects_when_run config ist with hO | ⟨r, t, cn, vs, hvs, hT, hCn, hV, hI, hObj⟩
  · intro k R s hr hs; rw [hO] at hr ⊢; exact hR k R s hr hs
  obtain ⟨-, hFresh, -, hNoSlot, -⟩ := rootServerInstallable_spec hI
  have hOld : ∀ (oid : SeLe4n.ObjId) (pt : PageTableObject),
      ist.state.objects[oid]? = some (.pageTable pt) →
      (installRootServer config ist).state.objects[oid]? = some (.pageTable pt) := by
    intro oid pt hp
    rw [hObj oid, rootServerObjects_other]
    · exact hp
    · intro i hi e; rw [e, (hFresh i hi).2.2] at hp; cases hp
    · intro e; rw [e, hV] at hp; cases hp
    · intro e; rw [e, hCn] at hp; cases hp
    · intro e; rw [e, hT] at hp; cases hp
  intro k R s hr hs
  rw [hObj k] at hr
  unfold rootServerObjects at hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · next hk =>
    cases hr
    subst hk
    simp only [rootServerVSpace, rootServerTableLinks, hNoSlot, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hs
    have hTab : ∀ l, 1 ≤ l → l ≤ 3 →
        ∃ pt, (installRootServer config ist).state.objects[(rootServerTableSlot r l).table]? =
          some (.pageTable pt) ∧ pt.installedIn = some ⟨t.vspaceRoot, (rootServerTableSlot r l).level,
            (rootServerTableSlot r l).index⟩ := fun l h1 h3 =>
      ⟨_, by rw [hObj]; exact rootServerObjects_table _ h1 h3, rootServerTable_installedIn r _ l⟩
    rcases hs with rfl | rfl | rfl
    · exact hTab 1 (by decide) (by decide)
    · exact hTab 2 (by decide) (by decide)
    · exact hTab 3 (by decide) (by decide)
  split at hr
  · cases hr
  split at hr
  · cases hr
  · obtain ⟨pt, hpt, hi⟩ := hR k R s hr hs
    exact ⟨pt, hOld _ pt hpt, hi⟩

end SeLe4n.Platform.Boot
