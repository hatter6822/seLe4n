-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Capability.Operations
import SeLe4n.Kernel.EntryReportStack
import SeLe4n.Model.CapabilityFinality
import SeLe4n.Kernel.Architecture.PageTeardownClears
import SeLe4n.Kernel.Architecture.PageTableInstall
import SeLe4n.Kernel.Capability.FinalRetire
import SeLe4n.Kernel.IPC.Invariant.CancelAllFrame

/-!
# Frame finalisation — destroying a frame capability unmaps what it mapped

**WS-BP BP7.1 (`v0.36.7`).**  A `VSpaceRoot` records a physical address, not
the capability that installed it, so until this version destroying a frame
capability — by `.cspaceDelete`, or as a descendant swept by `.cspaceRevoke` —
left its mapping in place, and the thread whose address space held it kept
reading and writing a page it no longer held any authority over, until some
holder of the untyped capability reset the untyped.  In seL4 a frame capability
records its mapping (`capFMappedASID`, `capFMappedAddress`) and destroying it
finalises it (`finaliseCap` → `unmapPage`); revoking authority over memory
therefore revokes access to it.

This module is that finalisation.  `.vspaceMap` records the mapping on the
invoked frame capability (`Capability.mapping`, written by
`cspaceRecordFrameMapping`); a derivation — a copy, a mint, an IPC transfer —
does not carry it; and the two destroying arms are composites here:

* `cspaceDeleteSlotFinalising` — the delete, then the page the destroyed
  capability's record names (`slotMappedPages`, read from the slot the delete
  destroys) removed, then the object it was the final capability to finalised
  and retired (`retireFinalisedObject`: an endpoint's or a notification's
  waiters cancelled and a notification unbound, `finaliseFinalObject`, then
  `retireFinalObject`);
* `cspaceRevokeCdtFinalising` — seL4's `cteRevoke`: the source's first child
  deleted by `cspaceDeleteSlotFinalising` until it has none.

Both remove pages through `unmapLivePages`, the page teardown, so
a page is removed only while its address space still maps the address to that
frame: a record gone stale removes nothing that is not its own.  Neither
refuses after its writes: on a well-formed state (`teardownWellFormed` — every
mapping table well formed, every root resolved by its own ASID) no destroyed
capability's page survives, a theorem (`cspaceDeleteSlotFinalising_ok_unmapped`,
`cspaceRevokeCdtFinalising_ok_unmapped`) rather than a check.  Until
`v0.36.110` both decided that result afterwards and refused if it failed.

The one other way a capability can be destroyed is the destruction of the CNode
holding it; the retype of a CNode refuses while any slot holds a capability that
records a mapping (`CNode.holdsFrameMappingRecord`, `.revocationRequired`):
delete those capabilities first, which unmaps.

**Page tables (`v0.36.12`).**  A page table's install is recorded on the table
and in its root rather than on a capability, so what a destroying step owes it is
decided over the destroyed capability: a table a destroyed capability named
when that capability was **final** (read off the capability and its slot's four
derivation links before the step, `slotPageTables` over `SystemState.capIsFinal`,
seL4's `isFinalCapability`, as seL4's `finaliseCap` acts on the capability it
destroys; under the capability bundle, no other slot names the table) has lost
its last capability (`pageTablesOrphaned`), and
seL4's `finaliseCap` → `unmapPageTable` takes it out of its address space.
Until `v0.36.131` finality was a scan of every slot of every object after the
step.
`finaliseDestroyedCapabilities` is the composite both destroying arms run: it
detaches each orphaned table and every table beneath it from its root
(`detachPageTables`), removes the frame capabilities' recorded pages and the
pages that translated through the detached tables; on a well-formed state no
orphan is left in its root (`finaliseDestroyedCapabilities_ok_tables`).  The detach writes roots only; the tables it takes out
keep a stale record, which `Architecture.pageTableInstallLive` reads as
installed nowhere, and their pages, which `Architecture.pageTableMap` keeps out
of every walk by refusing a recorded table until its own unmap zeroes it
(WS-SX SX53.3 part 1, seL4's `capPTIsMapped`).  The retype of a CNode holding a capability to an installed
table is refused for the same reason as a mapping record
(`Architecture.cnodeHoldsInstalledPageTableCap`).

**The perform step (WS-ZA ZA5.3 part 4).**  A delete whose capability finalises
nothing (`capabilityFinalisesNothing`: no mapping record, not a page table) is
admitted by `cspaceDeleteAdmitted` and is the plain store write and splice
`cspaceDeletePerform`, proven equal to the finalising delete
(`cspaceDeleteSlotFinalising_of_admitted`).

**Every delete (WS-ZA ZA5.3 part 7, `v0.36.110`).**  The teardown no longer
decides its result afterwards, so nothing can refuse a finalising delete once
its CNode exists (`cspaceDeleteFinalisingAdmitted`): a delete of a frame or
page-table capability is its writes too (`cspaceDeleteFinalisingPerformAt`,
`cspaceDeleteSlotFinalising_of_slotHolder`) and runs through `ofChecked` like any
other.

**Every revoke (WS-ZA ZA5.3 part 8).**  A revocation is seL4's `cteRevoke`
whatever its subtree holds: the source's first child deleted and finalised until
none is left (the delete loop, `deleteLoopK`, from its revocation head), each step a
finalising delete
(`cspaceRevokeCdtFinalising_chain`).  Its payoff is the chain's: every page a
destroyed capability recorded is not live afterwards, since each delete clears
its own page and every later one only shrinks roots
(`FinalisingDeleteChain.unmapped`).  The general revocation and its batch
teardown are retired.

**Retire on final delete (`v0.36.132`).**  seL4's `finaliseCap` acts on the
final capability, and for memory it ends the object: a delete that destroys the
final capability to a frame, a page table, an address-space root or an untyped
that records no child retires it after the teardown (`retireFinalObject`,
`Capability/FinalRetire.lean`), the object and the untyped that records it read
before the slot is emptied (`slotRetireTarget`, `slotRetireRecorder`).  The
delete fast path admits only a delete that retires nothing
(`capabilityRetiresNothing`), and every revoke retires through its deletes.

**Finalise before the retire (`v0.36.134`).**  For an endpoint seL4's
`finaliseCap` runs `cancelAllIPC`, and for a notification
`unbindMaybeNotification` then `cancelAllSignals`; the delete runs the same
(`finaliseFinalObject`, `IPC/Operations/CancelAll.lean`) before the retire, so a
busy endpoint or a busy or bound notification is emptied and then retired.  The
finalisation writes threads, endpoints and notifications only, keeping their
kinds and slots (`FinaliseFrame`, `IPC/Invariant/CancelAllFrame.lean`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- §1  Is a capability's mapping still live?
-- ============================================================================

/-- **The capability's recorded mapping is still in place**: it records a
mapping, targets a frame, and the address space still maps the recorded address
to that frame.  What `.vspaceMap` refuses to overwrite — a capability maps its
frame once, as in seL4, and mapping it again takes a copy. -/
noncomputable def capabilityMappingLive (st : SystemState) (cap : Capability) : Bool :=
  match capabilityMappedPage st cap with
  | some p => mappedPageLive st p
  | none => false

/-- WS-ZA ZA5.4: `capabilityMappingLive` as compiled: the record's words and the
frame's base are matched where they are read (`mappedPageLiveWords`), so no
`MappedPage` or `Option` is built for a capability whose record has gone stale
(`capabilityMappingLive_eq_words`). -/
@[inline] def capabilityMappingLiveWords (st : SystemState) (cap : Capability) : Bool :=
  if cap.mapped then
    match cap.target with
    | .object frameId =>
      match st.getFrame? frameId with
      | some f => mappedPageLiveWords st cap.mapAsid cap.mapVaddr f.base cap.mapEpoch
      | none => false
    | _ => false
  else false

@[csimp] theorem capabilityMappingLive_eq_words :
    @capabilityMappingLive = @capabilityMappingLiveWords := by
  funext st cap
  unfold capabilityMappingLive capabilityMappingLiveWords capabilityMappedPage
  rw [Capability.mapping]
  by_cases hM : cap.mapped
  · simp only [hM, if_true]
    cases cap.target with
    | object frameId =>
      cases hF : st.getFrame? frameId with
      | none => simp [hF]
      | some f =>
        simp only [hF, Option.map_some]
        exact mappedPageLive_eq_words _ _ _ _ _
    | _ => rfl
  · simp only [hM]
    rfl

-- ============================================================================
-- §2  Page tables: destroying the last capability takes the table out
-- ============================================================================

/-- **The page table a capability names**, if it names one in `st`. -/
@[inline] def capabilityPageTable (st : SystemState) (cap : Capability) : Option SeLe4n.ObjId :=
  match cap.target with
  | .object id => if (st.getPageTable? id).isSome then some id else none
  | _ => none

/-- **The page table whose final capability `addr` holds**, at most one, read
before a destroying step empties the slot: the table the capability names, when
the capability is final (`SystemState.capIsFinal`, seL4's `isFinalCapability`,
read from the slot's four derivation links).  That is the candidate for its
page-table teardown, as seL4's `finaliseCap` acts on the capability being
destroyed when it is the last one naming its object; a table another slot still
names stays where it is, since that slot's holder can still unmap it.  Equal,
under the capability bundle, to the table when no other slot names it
(`slotPageTables_of_bundle`). -/
@[inline] def slotPageTables (st : SystemState) (addr : CSpaceAddr) : List SeLe4n.ObjId :=
  match (st.slotCapAt addr).bind (capabilityPageTable st) with
  | some id => if st.capIsFinal addr.cnode addr.slot then [id] else []
  | none => []

/-- **The page tables a destroying step orphaned**, each with the install its
root holds: a table whose **final** capability the step destroyed (`named`, read
before the step by `slotPageTables`, which reads finality off the slot's
derivation links), still installed after the step (`pageTableInstallLive`).
That is seL4's `finaliseCap` condition for a page table, and reading it off the
destroyed capabilities, not off a state before the step, is what lets the step
write the store in place.  Each table appears once, however many destroyed
capabilities named it. -/
def pageTablesOrphaned (named : List SeLe4n.ObjId) (st : SystemState) :
    List (SeLe4n.ObjId × PageTableInstall) :=
  named.foldl (init := []) fun acc id =>
    if acc.any (·.1 == id) then acc
    else
      match st.getPageTable? id with
      | some p =>
        match p.installedIn with
        | some inst =>
          if Architecture.pageTableInstallLive st id then
            (id, inst) :: acc
          else acc
        | none => acc
      | none => acc

/-- Every orphan is a named table, with the install its record holds. -/
theorem mem_pageTablesOrphaned {named : List SeLe4n.ObjId} {s : SystemState}
    {o : SeLe4n.ObjId × PageTableInstall} (h : o ∈ pageTablesOrphaned named s) :
    o.1 ∈ named ∧ ∃ pt, s.getPageTable? o.1 = some pt ∧ pt.installedIn = some o.2 := by
  unfold pageTablesOrphaned at h
  suffices hS : ∀ (l : List SeLe4n.ObjId) (acc : List (SeLe4n.ObjId × PageTableInstall)),
      (∀ x ∈ l, x ∈ named) →
      (∀ q ∈ acc, q.1 ∈ named ∧ ∃ pt, s.getPageTable? q.1 = some pt ∧ pt.installedIn = some q.2) →
      ∀ q ∈ l.foldl (fun acc id =>
        if acc.any (·.1 == id) then acc
        else
          match s.getPageTable? id with
          | some p =>
            match p.installedIn with
            | some inst => if Architecture.pageTableInstallLive s id then (id, inst) :: acc else acc
            | none => acc
          | none => acc) acc,
        q.1 ∈ named ∧ ∃ pt, s.getPageTable? q.1 = some pt ∧ pt.installedIn = some q.2 from
    hS named [] (fun _ hx => hx) (fun _ h => by cases h) o h
  intro l
  induction l with
  | nil => intro acc _ hA; exact hA
  | cons id rest ih =>
    intro acc hL hA
    simp only [List.foldl_cons]
    refine ih _ (fun x hx => hL x (List.mem_cons_of_mem _ hx)) ?_
    split
    · exact hA
    · split
      · next p hp =>
        split
        · next inst hi =>
          split
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨hL _ List.mem_cons_self, p, hp, hi⟩
            · exact hA q hq
          · exact hA
        · exact hA
      · exact hA

/-- **The pages that stop translating when the orphaned tables leave their
walks** — every mapping whose walk passes through one, read off its root, while
the root's ASID still names it (`rootAsidLive`, seL4's `findVSpaceForASID` in
`unmapPageTable`).  The pages are unmapped through that ASID, so a root whose
ASID pool was deleted gives none: the ASID is no longer its own, and may name
another root by now. -/
def orphanedTableMappings (st : SystemState) (orphans : List (SeLe4n.ObjId × PageTableInstall)) :
    List MappedPage :=
  orphans.flatMap fun o =>
    match st.getVSpaceRoot? o.2.root with
    | some root =>
      if Architecture.rootAsidLive st o.2.root root then
        Architecture.pageTableMappingsBeneath root o.2
      else []
    | none => []

/-- **The root once an orphaned table, and every table beneath it, has left
it.**  While the root's ASID binds it (`rootAsidLive`), the tables alone: the
pages beneath are unmapped through the ASID afterwards (`orphanedTableMappings`,
`unmapLivePagesState`).  A root its ASID no longer binds (its pool was deleted,
seL4's `deleteASIDPool`) is reached through no ASID, so its translations and
epochs beneath the table are erased in it by object, with no TLB write: its
ASID's entries were retired when the pool was deleted, and no core installs
the root again (`threadTranslationOperands`).  seL4 leaves those entries in the
root's memory, where nothing reads them; erasing them keeps every per-address
fact from outliving its table (`finaliseDestroyedCapabilities_ok_tables`). -/
def detachedRoot (st : SystemState) (rootId : SeLe4n.ObjId) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) : VSpaceRoot :=
  if Architecture.rootAsidLive st rootId root then root.withoutTablesBeneath inst table
  else root.withoutSubtree inst table

theorem detachedRoot_asid (st : SystemState) (rootId : SeLe4n.ObjId) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    (detachedRoot st rootId root inst table).asid = root.asid := by
  unfold detachedRoot; split <;> rfl

theorem detachedRoot_tables (st : SystemState) (rootId : SeLe4n.ObjId) (root : VSpaceRoot)
    (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    (detachedRoot st rootId root inst table).tables = (root.withoutTablesBeneath inst table).tables := by
  unfold detachedRoot; split <;> rfl

theorem detachedRoot_mappings_sub {st : SystemState} {rootId : SeLe4n.ObjId} {root : VSpaceRoot}
    {inst : PageTableInstall} {table : SeLe4n.ObjId} (hK : root.mappings.invExtK)
    {v : SeLe4n.VAddr} {e : SeLe4n.PAddr × PagePermissions}
    (h : (detachedRoot st rootId root inst table).mappings[v]? = some e) :
    root.mappings[v]? = some e := by
  unfold detachedRoot at h; split at h
  · exact h
  · exact Architecture.withoutSubtree_mappings_sub hK h

theorem detachedRoot_mappingEpochs_sub {st : SystemState} {rootId : SeLe4n.ObjId}
    {root : VSpaceRoot} {inst : PageTableInstall} {table : SeLe4n.ObjId}
    (hK : root.mappingEpochs.invExtK) {v : SeLe4n.VAddr} {n : Nat}
    (h : (detachedRoot st rootId root inst table).mappingEpochs[v]? = some n) :
    root.mappingEpochs[v]? = some n := by
  unfold detachedRoot at h; split at h
  · exact h
  · exact Architecture.withoutSubtree_mappingEpochs_sub hK h

theorem detachedRoot_invExtK {st : SystemState} {rootId : SeLe4n.ObjId} {root : VSpaceRoot}
    {inst : PageTableInstall} {table : SeLe4n.ObjId}
    (hK : root.mappings.invExtK ∧ root.mappingEpochs.invExtK) :
    (detachedRoot st rootId root inst table).mappings.invExtK ∧
      (detachedRoot st rootId root inst table).mappingEpochs.invExtK := by
  unfold detachedRoot; split
  · exact hK
  · exact Architecture.withoutSubtree_invExtK hK

/-- **A root its ASID no longer binds keeps no translation beneath the table
that left it.** -/
theorem detachedRoot_mappings_beneath {st : SystemState} {rootId : SeLe4n.ObjId}
    {root : VSpaceRoot} {inst : PageTableInstall} {table : SeLe4n.ObjId}
    (hK : root.mappings.invExtK) (hS : Architecture.rootAsidLive st rootId root = false)
    {v : SeLe4n.VAddr} (hv : Architecture.addressBeneath inst.level inst.index v = true) :
    (detachedRoot st rootId root inst table).mappings[v]? = none := by
  unfold detachedRoot; rw [if_neg (by simp [hS])]
  exact Architecture.withoutSubtree_mappings_beneath hK hv

/-- **Take each orphaned table, and every table beneath it, out of its root** —
seL4's `unmapPageTable`.  Per orphan, the root is stored without the orphan's
slots, then the entry naming the orphan is cleared in its parent
(`Architecture.writeSlotEntry`: the root's top level for a level-1 table, else
the parent table's entry), as `unmapPageTable` stores the invalid entry.  The
orphan's own entries are not cleared and its record is not written: it goes
stale (`pageTableInstallLive`), as seL4's `finaliseCap` clears nothing of the
table it unmaps.  An orphan with a stale record is never installed again
(`pageTableMap` installs only a table whose record is clear), and its entries
are built afresh, every one invalid, by the untyped reset or retype that
reuses its memory.  The ledger gets the parent entry's store, the orphan's own
page's zeroing (`tablePageZero?`, a seLe4n hardening beyond seL4's
`finaliseCap`) and the ASID's invalidation, nothing for a table beneath it
(`Architecture.detachWrites`). -/
noncomputable def detachPageTables : List (SeLe4n.ObjId × PageTableInstall) → Kernel Unit
  | [] => fun st => .ok ((), st)
  | o :: rest => fun st =>
    match st.getVSpaceRoot? o.2.root with
    | none => detachPageTables rest st
    | some root =>
      match storeObject o.2.root (.vspaceRoot (detachedRoot st o.2.root root o.2 o.1))
          (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root o.2 o.1)) with
      | .error e => .error e
      | .ok ((), st1) =>
        match Architecture.writeSlotEntry o.2.root o.2.level o.2.index 0 0 st1 with
        | .error e => .error e
        | .ok ((), st2) => detachPageTables rest st2

/-- WS-ZA ZA5.3: **the table detach, as a step that cannot fail**: a store
never refuses (`storeObject_isOk`), so the detach is its stores; the compiled
`detachPageTables` (`detachPageTables_eq_impl`). -/
def detachPageTablesState : List (SeLe4n.ObjId × PageTableInstall) → SystemState → SystemState
  | [], st => st
  | o :: rest, st =>
    match st.getVSpaceRoot? o.2.root with
    | none => detachPageTablesState rest st
    | some root =>
      detachPageTablesState rest
        (Architecture.writeSlotEntryState o.2.root o.2.level o.2.index 0 0
          (storeObjectState o.2.root (.vspaceRoot (detachedRoot st o.2.root root o.2 o.1))
            (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root o.2 o.1))))

theorem detachPageTables_eq_ok_state :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState),
      detachPageTables os st = .ok ((), detachPageTablesState os st)
  | [], _ => rfl
  | o :: rest, st => by
    unfold detachPageTables detachPageTablesState
    cases st.getVSpaceRoot? o.2.root with
    | none => exact detachPageTables_eq_ok_state rest st
    | some root =>
      simp only [storeObject_eq_storeObjectState, Architecture.writeSlotEntry_eq_state]
      exact detachPageTables_eq_ok_state rest _

/-- The table detach never refuses: compiled, it is `detachPageTablesState`. -/
@[inline] def detachPageTablesImpl (os : List (SeLe4n.ObjId × PageTableInstall)) : Kernel Unit :=
  fun st => .ok ((), detachPageTablesState os st)

@[csimp] theorem detachPageTables_eq_impl : @detachPageTables = @detachPageTablesImpl := by
  funext os st
  exact detachPageTables_eq_ok_state os st

/-- **Each orphaned table is out of its root, and nothing translates through the
slot it held** — the teardown's result on a well-formed state
(`pageTablesDetached_of_teardown`). -/
noncomputable def pageTablesDetached (st : SystemState) (orphans : List (SeLe4n.ObjId × PageTableInstall)) :
    Bool :=
  orphans.all fun o =>
    match st.getVSpaceRoot? o.2.root with
    | some root =>
      !root.tables.contains (o.2.slotFor o.1) && !Architecture.pageTableInUse root o.2
    | none => true

-- ============================================================================
-- §2b  The parent-entry write keeps what the detach's proofs read
-- ============================================================================

theorem withTopEntry_asid (r : VSpaceRoot) (j : Nat) (d e : UInt64) :
    (r.withTopEntry j d e).asid = r.asid := by cases r; rfl

/-- **A write that keeps every root object and every ASID binding keeps the
VSpace bundle**: the bundle reads the roots and the bindings alone. -/
theorem vspaceInvariantBundle_of_roots_iff {st st' : SystemState}
    (hV : ∀ (oid : SeLe4n.ObjId) (r : VSpaceRoot), st'.objects[oid]? = some (KernelObject.vspaceRoot r) ↔
      st.objects[oid]? = some (KernelObject.vspaceRoot r))
    (hL : st'.asidLookup = st.asidLookup)
    (h : Architecture.vspaceInvariantBundle st) : Architecture.vspaceInvariantBundle st' := by
  obtain ⟨-, h2, h3, h4, h5, -, h7, h8⟩ := h
  refine ⟨Architecture.vspaceAsidRootsUnique_holds _,
    fun o r a => h2 o r ((hV _ _).mp a), ⟨fun asid oid hT => ?_,
      by rw [hL]; exact h3.2.1, fun oid r a => h3.2.2 oid r ((hV _ _).mp a)⟩,
    fun o r v p q a => h4 o r v p q ((hV _ _).mp a),
    fun o r v p q a => h5 o r v p q ((hV _ _).mp a),
    Architecture.vspaceCrossAsidIsolation_holds _,
    fun o r v p q a => h7 o r v p q ((hV _ _).mp a),
    fun o r a => h8 o r ((hV _ _).mp a)⟩
  obtain ⟨r, hr, ha⟩ := h3.1 asid oid (by rw [hL] at hT; exact hT)
  exact ⟨r, (hV _ _).mpr hr, ha⟩

/-- The parent-entry write binds every ASID as before: it writes no pool and
keeps the pool table. -/
theorem writeSlotEntry_asidLookup {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st')) :
    st'.asidLookup = st.asidLookup := by
  have hK := Architecture.writeSlotEntry_kindPreservingWrite hInv h
  exact SystemState.asidLookup_congr (SystemState.asidPoolView_congr hK.ghosts.asidPools
    (hK.ghosts.asidPoolObjects hInv).2)

/-- **The parent-entry write keeps the teardown's well-formedness**: a root
stored with its top level alone changed, or a table over a table. -/
theorem writeSlotEntry_preserves_teardownWellFormed {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hW : teardownWellFormed st)
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st')) :
    teardownWellFormed st' := by
  refine ⟨Architecture.writeSlotEntry_preserves_objects_invExt hW.1 h, ?_⟩
  rcases Architecture.writeSlotEntry_cases h with hE | ⟨r, -, hR, hS⟩ | ⟨t, -, -, hT, hS⟩
  · rw [hE]; exact hW.2
  · have hK := hW.2.2.2.2.2.2.2.2 _ r hR
    refine Architecture.storeObject_shrunkRoot_preserves_vspaceInvariantBundle st st' rootId r _
      hW.2 hW.1 hR (withTopEntry_asid r index d e) (fun _ _ hm => ?_) ?_
      (fun _ => ⟨fun _ _ he => ?_, fun _ hs => ?_⟩) hS
    · rwa [Architecture.mappings_withTopEntry] at hm
    · rw [Architecture.mappings_withTopEntry, Architecture.mappingEpochs_withTopEntry]; exact hK
    · rwa [Architecture.mappingEpochs_withTopEntry] at he
    · rwa [Architecture.tables_withTopEntry] at hs
  · refine vspaceInvariantBundle_of_roots_iff (fun oid r => ?_) (writeSlotEntry_asidLookup hW.1 h) hW.2
    by_cases hk : oid = Architecture.parentSlotTable st rootId level index
    · rw [hk, storeObject_objects_eq _ _ _ _ hW.1 hS, hT]
      exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · rw [storeObject_objects_ne _ _ _ _ _ hk hW.1 hS]

/-- **The parent-entry write only shrinks roots**: a root it stores keeps its
ASID, translations, epochs and slots. -/
theorem writeSlotEntry_vspaceRootsShrink {rootId : SeLe4n.ObjId} {level index : Nat}
    {d e : UInt64} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st')) :
    vspaceRootsShrink st st' := by
  intro oid r' hr
  obtain ⟨r, hR, hEq⟩ := Architecture.writeSlotEntry_root_back hInv h hr
  refine ⟨r, hR, by rw [← hEq], fun _ _ hm => by rw [← hEq]; exact hm,
    fun _ _ he => by rw [← hEq]; exact he, fun _ hs => by rw [← hEq]; exact hs, ?_⟩
  rw [writeSlotEntry_asidLookup hInv h, ← hEq]; exact id


-- ============================================================================
-- §2a  The detach and the unmap pass take the orphaned tables out
-- ============================================================================

/-- The table detach writes no ASID pool slot. -/
theorem detachPageTablesState_asidPools :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState),
      (detachPageTablesState os st).asidPools = st.asidPools
  | [], _ => rfl
  | o :: rest, st => by
    unfold detachPageTablesState
    split
    · exact detachPageTablesState_asidPools rest st
    · exact (detachPageTablesState_asidPools rest _).trans
        ((writeSlotEntryState_asidPools _ _ _ _ _ _).trans rfl)

/-- WS-SX SX53.2 part 8: **the table detach keeps every ASID pool object**: it
stores each root it detaches from, as a root. -/
theorem detachPageTablesState_poolsKeptFrom :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState),
      SystemState.poolsKeptFrom (detachPageTablesState os st) st
  | [], _ => .refl _
  | o :: rest, st => by
    unfold detachPageTablesState
    split
    · exact detachPageTablesState_poolsKeptFrom rest st
    · next root hR =>
      have hO := (SystemState.getVSpaceRoot?_eq_some_iff st o.2.root root).mp hR
      exact ((detachPageTablesState_poolsKeptFrom rest _).trans
        (writeSlotEntryState_poolsKeptFrom _ _ _ _ _ _)).trans
        ((SystemState.poolsKeptFrom.storeObject_of_kind (old := .vspaceRoot root)
          (obj := .vspaceRoot (detachedRoot st o.2.root root o.2 o.1))
          (storeObject_eq_storeObjectState _ _ _)
          (by rw [Architecture.recordPhysicalWrites_objects]; exact hO) rfl).trans
          (SystemState.poolsKeptFrom.of_objects_eq (Architecture.recordPhysicalWrites_objects _ _)))

/-- ...so after the detach and the unmap pass every ASID binds as before. -/
theorem unmapDetach_asidLookup (ec : Concurrency.CoreId) (ps : List MappedPage)
    (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState)
    (hInv : st.objects.invExt) :
    (unmapLivePagesState ec ps (detachPageTablesState os st)).asidLookup = st.asidLookup :=
  SystemState.asidLookup_congr (SystemState.asidPoolView_congr
    ((unmapLivePagesState_asidPools ec _ _).trans (detachPageTablesState_asidPools _ _))
    (((unmapLivePagesState_poolsKeptFrom ec ps _).trans
      (detachPageTablesState_poolsKeptFrom os st)) hInv).2)

/-- **The detach keeps the state well formed and only shrinks roots, and every
table slot an orphan's root keeps afterwards is outside what that orphan
covered** — its own slot and every deeper one beneath it — **and a root its
ASID does not bind keeps no translation beneath an orphan of it**
(`detachedRoot`). -/
theorem detachPageTablesState_wellFormed :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st : SystemState), teardownWellFormed st →
      teardownWellFormed (detachPageTablesState os st) ∧
        vspaceRootsShrink st (detachPageTablesState os st) ∧
        ∀ o ∈ os, ∀ R : VSpaceRoot,
          (detachPageTablesState os st).objects[o.2.root]? = some (.vspaceRoot R) →
          (∀ s ∈ R.tables, s ≠ o.2.slotFor o.1 ∧ o.2.coversSlot s = false) ∧
          (Architecture.rootAsidLive st o.2.root R = false → ∀ v,
            Architecture.addressBeneath o.2.level o.2.index v = true → R.mappings[v]? = none)
  | [], st, hW => ⟨hW, vspaceRootsShrink.refl st, fun _ h => by cases h⟩
  | o :: rest, st, hW => by
    unfold detachPageTablesState
    cases hG : st.getVSpaceRoot? o.2.root with
    | none =>
      obtain ⟨hW2, hS2, hD2⟩ := detachPageTablesState_wellFormed rest st hW
      refine ⟨hW2, hS2, fun o' ho' R hR => ?_⟩
      rcases List.mem_cons.mp ho' with rfl | ho'
      · obtain ⟨R0, h0, -⟩ := hS2 _ R hR
        rw [(SystemState.getVSpaceRoot?_eq_some_iff st _ R0).mpr h0] at hG
        cases hG
      · exact hD2 o' ho' R hR
    | some root =>
      have hObj := (SystemState.getVSpaceRoot?_eq_some_iff st _ root).mp hG
      let root' := detachedRoot st o.2.root root o.2 o.1
      let sR := Architecture.recordPhysicalWrites st (Architecture.detachWrites st root o.2 o.1)
      let sS := storeObjectState o.2.root (.vspaceRoot root') sR
      have hWR : teardownWellFormed sR := teardownWellFormed_of_tables_eq rfl rfl hW
      have hObjR : sR.objects[o.2.root]? = some (.vspaceRoot root) := hObj
      have hStore : storeObject o.2.root (.vspaceRoot root') sR = .ok ((), sS) :=
        storeObject_eq_storeObjectState _ _ _
      have hK := hW.2.2.2.2.2.2.2.2 _ root hObj
      have hTab : ∀ s ∈ root'.tables, s ∈ root.tables ∧
          s ≠ o.2.slotFor o.1 ∧ o.2.coversSlot s = false := by
        intro s hs
        simp only [root', detachedRoot_tables, VSpaceRoot.withoutTablesBeneath, List.mem_filter,
          Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hs
        exact ⟨hs.1, hs.2.1, hs.2.2⟩
      have hSub : ∀ (v : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions),
          root'.mappings[v]? = some e → root.mappings[v]? = some e :=
        fun _ _ h => detachedRoot_mappings_sub hK.1 h
      have hEp : ∀ (v : SeLe4n.VAddr) (n : Nat),
          root'.mappingEpochs[v]? = some n → root.mappingEpochs[v]? = some n :=
        fun _ _ h => detachedRoot_mappingEpochs_sub hK.2 h
      have hB := Architecture.storeObject_shrunkRoot_preserves_vspaceInvariantBundle
        sR sS o.2.root root root' hWR.2 hWR.1 hObjR (detachedRoot_asid _ _ _ _ _) hSub
        (detachedRoot_invExtK hK) (fun _ => ⟨hEp, fun s hs => (hTab s hs).1⟩) hStore
      have hWStored : teardownWellFormed sS :=
        ⟨storeObject_preserves_objects_invExt sR sS _ _ hWR.1 hStore, hB⟩
      have hS1 : vspaceRootsShrink st sS :=
        (vspaceRootsShrink_of_pools_eq (st := st) (st' := sR) rfl rfl).trans
          (vspaceRootsShrink_of_store hWR.1 hObjR hStore (detachedRoot_asid _ _ _ _ _) hSub
            hEp (fun s hs => (hTab s hs).1))
      have hObjS : sS.objects[o.2.root]? = some (.vspaceRoot root') :=
        storeObject_objects_eq sR sS _ _ hWR.1 hStore
      have hPoolsS0 : sS.asidLookup = st.asidLookup :=
        SystemState.asidLookup_congr (SystemState.asidPoolView_congr
          (by rw [storeObject_asidPools hStore]; rfl)
          (((SystemState.poolsKeptFrom.storeObject_of_kind hStore hObjR rfl).trans
            (SystemState.poolsKeptFrom.of_objects_eq
              (Architecture.recordPhysicalWrites_objects _ _))) hW.1).2)
      -- the parent entry cleared: a same-kind store of a root or a table
      let sE := Architecture.writeSlotEntryState o.2.root o.2.level o.2.index 0 0 sS
      have hEntry := Architecture.writeSlotEntry_eq_state o.2.root o.2.level o.2.index 0 0 sS
      have hWE : teardownWellFormed sE := writeSlotEntry_preserves_teardownWellFormed hWStored hEntry
      have hSE : vspaceRootsShrink sS sE := writeSlotEntry_vspaceRootsShrink hWStored.1 hEntry
      have hPoolsS : sE.asidLookup = st.asidLookup :=
        (writeSlotEntry_asidLookup hWStored.1 hEntry).trans hPoolsS0
      obtain ⟨hW2, hS2', hD2⟩ := detachPageTablesState_wellFormed rest sE hWE
      have hS2 := hSE.trans hS2'
      refine ⟨hW2, hS1.trans hS2, fun o' ho' R hR => ?_⟩
      rcases List.mem_cons.mp ho' with rfl | ho'
      · obtain ⟨R1, h1, hA1, hM1, -, hT1, -⟩ := hS2 _ R hR
        rw [hObjS] at h1
        cases h1
        refine ⟨fun s hs => (hTab s (hT1 s hs)).2, fun hS v hv => ?_⟩
        have hS0 : Architecture.rootAsidLive st o'.2.root root = false := by
          unfold Architecture.rootAsidLive at hS ⊢
          rw [hA1, detachedRoot_asid] at hS; exact hS
        cases hm : R.mappings[v]? with
        | none => rfl
        | some e =>
          have := hM1 v e hm
          rw [detachedRoot_mappings_beneath hK.1 hS0 hv] at this
          cases this
      · obtain ⟨hTd, hMd⟩ := hD2 o' ho' R hR
        exact ⟨hTd, fun hS => hMd (by rw [Architecture.rootAsidLive_congr hPoolsS]; exact hS)⟩

/-- **Every mapping beneath an install is listed** by `pageTableMappingsBeneath`:
the pages the teardown unmaps when it takes the table out. -/
theorem mem_pageTableMappingsBeneath (root : VSpaceRoot) (inst : PageTableInstall)
    (hExt : root.mappings.invExt) (v : SeLe4n.VAddr) (e : SeLe4n.PAddr × PagePermissions)
    (hGet : root.mappings.get? v = some e)
    (hIdx : (PageTableSlot.indexOf inst.level v == inst.index) = true) :
    ({ asid := root.asid, vaddr := v, paddr := e.1 } : MappedPage) ∈
      Architecture.pageTableMappingsBeneath root inst := by
  unfold Architecture.pageTableMappingsBeneath
  split
  · next hCap =>
    exact Architecture.mem_mappingsBeneathFrom root.asid inst.level inst.index hIdx
      root.mappings.size root.mappings hExt hCap (Nat.le_refl _) hGet
  refine SeLe4n.Kernel.RobinHood.RHTable.fold_pointwise root.mappings []
    (fun acc vaddr e => if PageTableSlot.indexOf inst.level vaddr == inst.index then
      { asid := root.asid, vaddr := vaddr, paddr := e.1 } :: acc else acc)
    (fun _ _ => True)
    (fun k acc => ∀ e', root.mappings.get? k = some e' →
      (PageTableSlot.indexOf inst.level k == inst.index) = true →
      ({ asid := root.asid, vaddr := k, paddr := e'.1 } : MappedPage) ∈ acc)
    hExt (fun _ => trivial) (fun _ _ _ _ _ _ => trivial) ?_ ?_ v e hGet e hGet hIdx
  · intro acc k w hk _ e' hk' hI
    rw [hk] at hk'; cases hk'
    simp only [hI, ↓reduceIte, List.mem_cons, true_or]
  · intro acc k k' w' _ hQ e' hk' hI
    have := hQ e' hk' hI
    dsimp only
    split
    · exact List.mem_cons_of_mem _ this
    · exact this

/-- **A root uses an install's table only through a mapping beneath it or a
deeper table**: what the fold in `pageTableInUse` finds, it finds in the root. -/
theorem pageTableInUse_mapping (root : VSpaceRoot) (inst : PageTableInstall)
    (hExt : root.mappings.invExt)
    (h : root.mappings.fold (init := false)
      (fun acc vaddr _ => acc || PageTableSlot.indexOf inst.level vaddr == inst.index) = true) :
    ∃ v e, root.mappings.get? v = some e ∧
      (PageTableSlot.indexOf inst.level v == inst.index) = true := by
  revert h
  refine SeLe4n.Kernel.RobinHood.RHTable.fold_preserves_of_lookup root.mappings false _
    (fun acc => acc = true → ∃ v e, root.mappings.get? v = some e ∧
      (PageTableSlot.indexOf inst.level v == inst.index) = true) hExt (fun h => by cases h) ?_
  intro acc k w hk hP hacc
  cases hA : acc
  · rw [hA, Bool.false_or] at hacc; exact ⟨k, w, hk, hacc⟩
  · exact hP hA

/-- **No translation beneath an orphan survives the teardown**: a translation
beneath it in a root its ASID binds was listed with the orphan's pages
(`orphanedTableMappings`) and unmapped, and one in a root its ASID does not bind
was erased by the detach (`detachedRoot`). -/
theorem teardown_mapping_not_beneath (ec : Concurrency.CoreId) (st : SystemState)
    (hW : teardownWellFormed st) (orphans : List (SeLe4n.ObjId × PageTableInstall))
    (pages : List MappedPage) {o : SeLe4n.ObjId × PageTableInstall} (ho : o ∈ orphans)
    {Rf : VSpaceRoot}
    (hObjF : (unmapLivePagesState ec (pages ++ orphanedTableMappings st orphans)
      (detachPageTablesState orphans st)).objects[o.2.root]? = some (.vspaceRoot Rf))
    {v : SeLe4n.VAddr} {e : SeLe4n.PAddr × PagePermissions} (hGet : Rf.mappings.get? v = some e) :
    (PageTableSlot.indexOf o.2.level v == o.2.index) = false := by
  obtain ⟨hW1, hS1, hD1⟩ := detachPageTablesState_wellFormed orphans st hW
  obtain ⟨hWF, hSF, hCF⟩ := unmapLivePagesState_clears ec
    (pages ++ orphanedTableMappings st orphans) _ hW1
  obtain ⟨R1, h1, -, hMF, -, -, -⟩ := hSF _ Rf hObjF
  have hDead1 := (hD1 o ho R1 h1).2
  cases hIdx : (PageTableSlot.indexOf o.2.level v == o.2.index)
  · rfl
  · exfalso
    obtain ⟨R0, h0, hA0, hM0, -, -, -⟩ := (hS1.trans hSF) _ Rf hObjF
    have hGet0 : R0.mappings.get? v = some e := hM0 v e hGet
    have hK0 : R0.mappings.invExt := (hW.2.2.2.2.2.2.2.2 _ R0 h0).1.1
    -- the pools are the pre-state's through the detach and the unmap
    have hPoolsF : (unmapLivePagesState ec (pages ++ orphanedTableMappings st orphans)
        (detachPageTablesState orphans st)).asidLookup = st.asidLookup :=
      unmapDetach_asidLookup ec _ _ st hW.1
    cases hRL0 : Architecture.rootAsidLive st o.2.root R0 with
    | false =>
      -- a root its ASID does not bind lost every translation beneath
      have hS1' : Architecture.rootAsidLive st o.2.root R1 = false := by
        unfold Architecture.rootAsidLive at hRL0 ⊢
        obtain ⟨R0', h0', hA0', -, -, -, -⟩ := hS1 _ R1 h1
        rw [h0] at h0'; cases h0'
        rw [hA0']; exact hRL0
      have hGet1 := hMF v e hGet
      rw [hDead1 hS1' v hIdx] at hGet1
      cases hGet1
    | true =>
    have hB0 : st.asidLookup R0.asid = some o.2.root :=
      Architecture.asidLookup_of_rootAsidLive hRL0
    have hMem : ({ asid := R0.asid, vaddr := v, paddr := e.1 } : MappedPage) ∈
        pages ++ orphanedTableMappings st orphans := by
      refine List.mem_append_right _ ?_
      unfold orphanedTableMappings
      refine List.mem_flatMap.mpr ⟨o, ho, ?_⟩
      rw [(SystemState.getVSpaceRoot?_eq_some_iff st _ R0).mpr h0]
      dsimp only
      rw [if_pos hRL0]
      exact mem_pageTableMappingsBeneath R0 o.2 hK0 v e hGet0 hIdx
    have hDead := hCF _ hMem
    have hLive : mappedPageLive (unmapLivePagesState ec (pages ++ orphanedTableMappings st orphans)
        (detachPageTablesState orphans st))
        { asid := R0.asid, vaddr := v, paddr := e.1 } = true := by
      unfold mappedPageLive
      rw [← hA0, resolveAsidRoot_of_root hWF hObjF
        (by rw [hPoolsF, hA0]; exact hB0)]
      have hL : Rf.lookup v = some e := hGet
      simp [hL]
    rw [hDead] at hLive; cases hLive

/-- **The teardown takes every orphaned table out**: after the detach and the
unmap pass over the destroyed capabilities' pages and every page beneath an
orphan, no orphan's slot is in its root and nothing translates through it — the
result the finalisation decided afterwards, and refused on, before `v0.36.110`. -/
theorem pageTablesDetached_of_teardown (ec : Concurrency.CoreId) (st : SystemState)
    (hW : teardownWellFormed st) (orphans : List (SeLe4n.ObjId × PageTableInstall))
    (pages : List MappedPage) :
    pageTablesDetached
      (unmapLivePagesState ec (pages ++ orphanedTableMappings st orphans)
        (detachPageTablesState orphans st)) orphans = true := by
  obtain ⟨hW1, hS1, hD1⟩ := detachPageTablesState_wellFormed orphans st hW
  obtain ⟨hWF, hSF, hCF⟩ := unmapLivePagesState_clears ec
    (pages ++ orphanedTableMappings st orphans) _ hW1
  unfold pageTablesDetached
  rw [List.all_eq_true]
  intro o ho
  cases hG : (unmapLivePagesState ec (pages ++ orphanedTableMappings st orphans)
      (detachPageTablesState orphans st)).getVSpaceRoot? o.2.root with
  | none => rfl
  | some Rf =>
    simp only
    have hObjF := (SystemState.getVSpaceRoot?_eq_some_iff _ _ Rf).mp hG
    obtain ⟨R1, h1, hAF, hMF, -, hT1, -⟩ := hSF _ Rf hObjF
    have hKeep := (hD1 o ho R1 h1).1
    have hDead1 := (hD1 o ho R1 h1).2
    have hExtF : Rf.mappings.invExt := (hWF.2.2.2.2.2.2.2.2 _ Rf hObjF).1.1
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ?_⟩
    · cases hc : Rf.tables.contains (o.2.slotFor o.1)
      · rfl
      · have hm : o.2.slotFor o.1 ∈ Rf.tables := List.contains_iff_mem.mp hc
        exact absurd rfl (hKeep _ (hT1 _ hm)).1
    · unfold Architecture.pageTableInUse
      simp only [Bool.or_eq_false_iff]
      refine ⟨?_, ?_⟩
      · cases hf : Rf.mappings.fold (init := false)
            (fun acc vaddr _ => acc || PageTableSlot.indexOf o.2.level vaddr == o.2.index)
        · rfl
        · exfalso
          obtain ⟨v, e, hGet, hIdx⟩ := pageTableInUse_mapping Rf o.2 hExtF hf
          rw [teardown_mapping_not_beneath ec st hW orphans pages ho hObjF hGet] at hIdx
          cases hIdx
      · rw [List.any_eq_false]
        intro s hs
        simp [(hKeep s (hT1 s hs)).2]

/-- The table detach touches address translation objects only — its root
stores and its parent-entry writes — and keeps the scheduler, the machine and
the object table's invariant. -/
theorem detachPageTables_ok_frame :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st st' : SystemState),
      st.objects.invExt → detachPageTables os st = .ok ((), st') →
      st'.objects.invExt ∧ vspaceObjectOnlyWrite st st' ∧ st'.scheduler = st.scheduler ∧
        st'.machine = st.machine
  | [], st, st', hInv, h => by
      simp only [detachPageTables, Except.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h
      exact ⟨hInv, vspaceObjectOnlyWrite.refl _, rfl, rfl⟩
  | o :: rest, st, st', hInv, h => by
      simp only [detachPageTables] at h
      cases hR : st.getVSpaceRoot? o.2.root with
      | none => rw [hR] at h; exact detachPageTables_ok_frame rest st st' hInv h
      | some root =>
        rw [hR] at h
        simp only at h
        cases hS : storeObject o.2.root (.vspaceRoot (detachedRoot st o.2.root root o.2 o.1))
            (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root o.2 o.1)) with
        | error e => rw [hS] at h; cases h
        | ok pr =>
          obtain ⟨⟨⟩, st1⟩ := pr
          rw [hS] at h
          simp only at h
          rw [Architecture.writeSlotEntry_eq_state] at h
          simp only at h
          have hObj := (SystemState.getVSpaceRoot?_eq_some_iff st o.2.root root).mp hR
          have hInv1 := storeObject_preserves_objects_invExt (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root o.2 o.1)) _ _ _ hInv hS
          have hE := Architecture.writeSlotEntry_eq_state o.2.root o.2.level o.2.index 0 0 st1
          have hInvE := Architecture.writeSlotEntry_preserves_objects_invExt hInv1 hE
          obtain ⟨hI2, hW2, hS2, hM2⟩ := detachPageTables_ok_frame rest _ st' hInvE h
          refine ⟨hI2, (vspaceObjectOnlyWrite.trans (fun oid => ?_)
              (writeSlotEntry_vspaceObjectOnlyWrite hInv1 hE)).trans hW2,
            hS2.trans ((Architecture.writeSlotEntry_scheduler hE).trans
              (storeObject_scheduler_eq (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root o.2 o.1)) _ _ _ hS)),
            hM2.trans ((Architecture.writeSlotEntry_machine hE).trans
              (storeObject_machine_eq (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root o.2 o.1)) _ _ _ hS))⟩
          by_cases hK : oid = o.2.root
          · subst hK
            exact Or.inr (Or.inl ⟨⟨root, hObj⟩, ⟨_, storeObject_objects_eq (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root o.2 o.1)) _ _ _ hInv hS⟩⟩)
          · exact Or.inl (storeObject_objects_ne (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root o.2 o.1)) _ _ _ _ hK hInv hS)

/-- The table detach writes no scheduler and no machine state — needing none of
the object table's invariant, since a store writes neither. -/
theorem detachPageTables_ok_scheduler_machine :
    ∀ (os : List (SeLe4n.ObjId × PageTableInstall)) (st st' : SystemState),
      detachPageTables os st = .ok ((), st') →
      st'.scheduler = st.scheduler ∧ st'.machine = st.machine
  | [], st, st', h => by
      simp only [detachPageTables, Except.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h; exact ⟨rfl, rfl⟩
  | o :: rest, st, st', h => by
      simp only [detachPageTables] at h
      cases hR : st.getVSpaceRoot? o.2.root with
      | none => rw [hR] at h; exact detachPageTables_ok_scheduler_machine rest st st' h
      | some root =>
        rw [hR] at h
        simp only at h
        cases hS : storeObject o.2.root (.vspaceRoot (detachedRoot st o.2.root root o.2 o.1))
            (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root o.2 o.1)) with
        | error e => rw [hS] at h; cases h
        | ok pr =>
          obtain ⟨⟨⟩, st1⟩ := pr
          rw [hS] at h
          simp only at h
          rw [Architecture.writeSlotEntry_eq_state] at h
          simp only at h
          have hE := Architecture.writeSlotEntry_eq_state o.2.root o.2.level o.2.index 0 0 st1
          obtain ⟨hS2, hM2⟩ := detachPageTables_ok_scheduler_machine rest _ st' h
          exact ⟨hS2.trans ((Architecture.writeSlotEntry_scheduler hE).trans
              (storeObject_scheduler_eq (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root o.2 o.1)) _ _ _ hS)),
            hM2.trans ((Architecture.writeSlotEntry_machine hE).trans
              (storeObject_machine_eq (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root o.2 o.1)) _ _ _ hS))⟩

/-- **Finalise what a destroying step destroyed**: take out the page tables it
orphaned, then remove the pages its frame capabilities recorded and the pages
that translated through those tables.  `named` is what the destroyed
capabilities named, read before the step (`slotPageTables`), `pages` what its
destroyed frame capabilities recorded.  Neither pass can refuse, so neither does
the finalisation (`finaliseDestroyedCapabilities_eq_ok_state`); on a well-formed
state no recorded page survives it and no orphaned table is left in its root
(`finaliseDestroyedCapabilities_ok_unmapped`, `_ok_tables`), as seL4's
`finaliseCap` leaves nothing to check afterwards. -/
def finaliseDestroyedCapabilities (executingCore : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) : Kernel Unit :=
  fun st =>
    let orphans := pageTablesOrphaned named st
    match detachPageTables orphans st with
    | .error e => .error e
    | .ok ((), st1) => unmapLivePages executingCore (pages ++ orphanedTableMappings st orphans) st1

/-- **The finalisation's post-state**: the orphans and the pages beneath them are
read off the state before the detach, then the two passes run. -/
def finaliseDestroyedCapabilitiesState (executingCore : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) (st : SystemState) : SystemState :=
  let orphans := pageTablesOrphaned named st
  unmapLivePagesState executingCore (pages ++ orphanedTableMappings st orphans)
    (detachPageTablesState orphans st)

/-- The finalisation never refuses: it is its post-state. -/
theorem finaliseDestroyedCapabilities_eq_ok_state (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) (st : SystemState) :
    finaliseDestroyedCapabilities ec named pages st =
      .ok ((), finaliseDestroyedCapabilitiesState ec named pages st) := by
  unfold finaliseDestroyedCapabilities finaliseDestroyedCapabilitiesState
  simp only [detachPageTables_eq_ok_state, unmapLivePages_eq_ok_state]

/-- What a successful finalisation is: the table detach, then the page teardown. -/
theorem finaliseDestroyedCapabilities_ok (ec : Concurrency.CoreId) (named : List SeLe4n.ObjId)
    (pages : List MappedPage) (st st' : SystemState)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    ∃ st1, detachPageTables (pageTablesOrphaned named st) st = .ok ((), st1) ∧
      unmapLivePages ec (pages ++ orphanedTableMappings st (pageTablesOrphaned named st)) st1 =
        .ok ((), st') := by
  refine ⟨_, detachPageTables_eq_ok_state _ st, ?_⟩
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  rw [unmapLivePages_eq_ok_state]
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  rw [← h]; rfl

/-- **The finalisation touches address translation objects only** and keeps the
scheduler and the object table's invariant. -/
theorem finaliseDestroyedCapabilities_ok_frame (ec : Concurrency.CoreId) (named : List SeLe4n.ObjId)
    (pages : List MappedPage) (st st' : SystemState) (hObjInv : st.objects.invExt)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    st'.objects.invExt ∧ vspaceObjectOnlyWrite st st' ∧ st'.scheduler = st.scheduler := by
  obtain ⟨st1, hD, hF⟩ := finaliseDestroyedCapabilities_ok ec named pages st st' h
  obtain ⟨hI1, hW1, hS1, -⟩ := detachPageTables_ok_frame _ st st1 hObjInv hD
  obtain ⟨hI2, hW2, hS2⟩ := unmapLivePages_ok_frame ec _ st1 st' hI1 hF
  exact ⟨hI2, hW1.trans hW2, hS2.trans hS1⟩

/-- **The page teardown writes no ASID pool slot.** -/
theorem finaliseDestroyedCapabilities_asidPools (ec : Concurrency.CoreId) (named : List SeLe4n.ObjId)
    (pages : List MappedPage) {st st' : SystemState}
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    st'.asidPools = st.asidPools := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  unfold finaliseDestroyedCapabilitiesState
  exact (unmapLivePagesState_asidPools ec _ _).trans (detachPageTablesState_asidPools _ _)

/-- **The payoff for frames**: on a well-formed state, no page a destroyed frame
capability recorded survives the finalisation. -/
theorem finaliseDestroyedCapabilities_ok_unmapped (ec : Concurrency.CoreId) (named : List SeLe4n.ObjId)
    (pages : List MappedPage) (st st' : SystemState) (hW : teardownWellFormed st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    ∀ p ∈ pages, mappedPageLive st' p = false := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  intro p hp
  have hW1 := (detachPageTablesState_wellFormed (pageTablesOrphaned named st) st hW).1
  exact (unmapLivePagesState_clears ec _ _ hW1).2.2 p (List.mem_append_left _ hp)

/-- **The payoff for page tables**: on a well-formed state, every table whose
last capability the step destroyed is out of its root, and nothing translates
through the slot it held — no mapping and no deeper table. -/
theorem finaliseDestroyedCapabilities_ok_tables (ec : Concurrency.CoreId) (named : List SeLe4n.ObjId)
    (pages : List MappedPage) (st st' : SystemState) (hW : teardownWellFormed st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    ∀ o ∈ pageTablesOrphaned named st, ∀ root, st'.getVSpaceRoot? o.2.root = some root →
      root.tables.contains (o.2.slotFor o.1) = false ∧
        Architecture.pageTableInUse root o.2 = false := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  have hC := pageTablesDetached_of_teardown ec st hW (pageTablesOrphaned named st) pages
  intro o ho root hR
  have := List.all_eq_true.mp hC o ho
  unfold finaliseDestroyedCapabilitiesState at hR
  rw [hR] at this
  simpa using this

/-- **The finalisation keeps the state well formed.** -/
theorem finaliseDestroyedCapabilities_ok_wellFormed (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) (st st' : SystemState)
    (hW : teardownWellFormed st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    teardownWellFormed st' := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  exact (unmapLivePagesState_clears ec _ _
    (detachPageTablesState_wellFormed (pageTablesOrphaned named st) st hW).1).1

-- ============================================================================
-- §3  The finalising delete
-- ============================================================================

/-- The delete, then the teardown of what its capability named (`named`,
`pages`), then the retire of the object it was the final capability to
(`target`, `recorder`, `retireFinalisedObject`: the object finalised, then
retired), all read before the delete by
`cspaceDeleteSlotFinalising`.  Kept out of line so those reads are made before
the delete writes: the state from before the delete is then dead when the
delete runs, and its stores are made in place. -/
@[noinline] def cspaceDeleteThenFinalise (executingCore : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) (target recorder : Nat)
    (addr : CSpaceAddr) : Kernel Unit :=
  fun st =>
    match cspaceDeleteSlot addr st with
    | .error e => .error e
    | .ok ((), st1) =>
      match finaliseDestroyedCapabilities executingCore named pages st1 with
      | .error e => .error e
      | .ok ((), st2) => .ok ((), retireFinalisedObject executingCore target recorder st2)

/-- **`.cspaceDelete`: delete the capability in `addr`, then remove the mapping it
records, then retire the object it was the last capability to.**  The page and
the page table the destroyed capability names are read off its slot before the
delete (`slotMappedPages`, `slotPageTables`), and so is the object a final
capability takes with it and the untyped recording that object
(`slotRetireTarget`, `slotRetireRecorder`), as seL4's `cteDelete` decides
`isFinalCapability` before it empties the slot; the delete writes only CNodes
and the CDT, so they are still what that capability named when the teardown
runs, and nothing reads the state from before the delete once it has run. -/
def cspaceDeleteSlotFinalising (executingCore : Concurrency.CoreId) (addr : CSpaceAddr) :
    Kernel Unit :=
  fun st =>
    cspaceDeleteThenFinalise executingCore (slotPageTables st addr)
      (slotMappedPages st addr) (slotRetireTarget st addr.cnode addr.slot)
      (slotRetireRecorder st addr.cnode addr.slot) addr st

/-- What a successful finalising delete is: the delete, then the teardown of the
page the destroyed capability recorded, then the retire. -/
theorem cspaceDeleteSlotFinalising_ok (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    (st st' : SystemState) (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    ∃ st1 st2, cspaceDeleteSlot addr st = .ok ((), st1) ∧
      finaliseDestroyedCapabilities ec (slotPageTables st addr) (slotMappedPages st addr)
        st1 = .ok ((), st2) ∧
      st' = retireFinalisedObject ec (slotRetireTarget st addr.cnode addr.slot)
        (slotRetireRecorder st addr.cnode addr.slot) st2 := by
  unfold cspaceDeleteSlotFinalising cspaceDeleteThenFinalise at h
  cases hD : cspaceDeleteSlot addr st with
  | error e => rw [hD] at h; cases h
  | ok pr =>
    obtain ⟨u, st1⟩ := pr; cases u; rw [hD] at h
    dsimp only at h
    rw [finaliseDestroyedCapabilities_eq_ok_state] at h
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    exact ⟨st1, _, rfl, finaliseDestroyedCapabilities_eq_ok_state _ _ _ _, h.symm⟩

/-- Two states whose objects agree off the derivation links hold the same
address-space roots: only CNodes and threads differ, and only in their slot
link words. -/
theorem vspaceRoot_iff_of_agree {st st' : SystemState}
    (h : SystemState.objectsAgreeOffDerivationLinks st' st) (oid : SeLe4n.ObjId) (r : VSpaceRoot) :
    st'.objects[oid]? = some (KernelObject.vspaceRoot r) ↔
      st.objects[oid]? = some (KernelObject.vspaceRoot r) := by
  rcases h oid with hE | ⟨cn, cn', h1, h2, -⟩ | ⟨t, t', h1, h2, -⟩
  · rw [hE]
  · rw [h1, h2]; simp
  · rw [h1, h2]; simp

/-- **A write of derivation links alone keeps the teardown's state well
formed**: it moves no address-space root and leaves the ASID table. -/
theorem teardownWellFormed_of_linkReach {st₀ st : SystemState}
    (h : SystemState.linkReach st₀ st) (hW : teardownWellFormed st₀) : teardownWellFormed st := by
  refine teardownWellFormed_of_roots_eq (h.invExt hW.1) ?_
    (vspaceRoot_iff_of_agree (h.agree hW.1)) hW
  exact SystemState.asidLookup_congr (h.asidPoolView hW.1)

/-- **The core delete keeps the teardown's state well formed**: it writes a
CNode where a CNode stands, never an address-space root or the ASID table. -/
theorem cspaceDeleteSlotCore_preserves_teardownWellFormed {addr : CSpaceAddr}
    {st st' : SystemState} (hW : teardownWellFormed st)
    (hC : cspaceDeleteSlotCore addr st = .ok ((), st')) : teardownWellFormed st' := by
  obtain ⟨o, hO, hH, hS⟩ := cspaceDeleteSlotCore_ok hC
  have hNR : ∀ r, o.removeSlotCap addr.slot ≠ .vspaceRoot r := by
    intro r h; cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap]
  have hNR0 : ∀ r, o ≠ .vspaceRoot r := by
    intro r h; subst h; simp [KernelObject.holdsSlots] at hH
  refine teardownWellFormed_of_roots_eq
    (storeObject_preserves_objects_invExt st _ _ _ hW.1 hS) ?_ (fun oid r => ?_) hW
  · exact storeObject_asidLookup hS hW.1
      (SystemState.asidPoolAt?_of_kind hO (by
        cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.objectType]))
      (by cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap,
        KernelObject.objectType])
  · by_cases hK : oid = addr.cnode
    · subst hK
      rw [storeObject_objects_eq st _ _ _ hW.1 hS, hO]
      simp only [Option.some.injEq]
      exact ⟨fun h => absurd h (hNR r), fun h => absurd h (hNR0 r)⟩
    · rw [storeObject_objects_ne st _ _ oid _ hK hW.1 hS]

/-- **The delete keeps the teardown's state well formed.** -/
theorem cspaceDeleteSlot_preserves_teardownWellFormed {addr : CSpaceAddr} {st st' : SystemState}
    (hW : teardownWellFormed st) (h : cspaceDeleteSlot addr st = .ok ((), st')) :
    teardownWellFormed st' := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  exact teardownWellFormed_of_linkReach (spliceDeletedCdtNode_reach stC addr)
    (teardownWellFormed_of_tables_eq (st := stC) rfl rfl
      (cspaceDeleteSlotCore_preserves_teardownWellFormed hW hC))

/-- **The payoff: no mapping the deleted capability recorded survives it.**  On
a well-formed state, if the capability in `addr` recorded a mapping of a frame,
that frame's page is not mapped at the recorded address in the post-state. -/
theorem cspaceDeleteSlotFinalising_ok_unmapped (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    (st st' : SystemState) (hW : teardownWellFormed st)
    (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st'))
    (cap : Capability) (hCap : st.slotCapAt addr = some cap)
    (p : MappedPage) (hP : capabilityMappedPage st cap = some p) :
    mappedPageLive st' p = false := by
  obtain ⟨_, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  have hW1 := cspaceDeleteSlot_preserves_teardownWellFormed hW hD
  have hW2 := finaliseDestroyedCapabilities_ok_wellFormed ec _ _ _ st2 hW1 hF
  refine mappedPageLive_false_of_shrink hW2
    (retireFinalisedObject_preserves_teardownWellFormed ec _ _ st2 hW2).2
    (finaliseDestroyedCapabilities_ok_unmapped ec _ _ _ st2 hW1 hF p ?_)
  simp [slotMappedPages, hCap, hP]

/-- **The finalising delete keeps the teardown's state well formed.** -/
theorem cspaceDeleteSlotFinalising_preserves_teardownWellFormed (ec : Concurrency.CoreId)
    {addr : CSpaceAddr} {st st' : SystemState} (hW : teardownWellFormed st)
    (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) : teardownWellFormed st' := by
  obtain ⟨_, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  exact (retireFinalisedObject_preserves_teardownWellFormed ec _ _ st2
    (finaliseDestroyedCapabilities_ok_wellFormed ec _ _ _ st2
      (cspaceDeleteSlot_preserves_teardownWellFormed hW hD) hF)).1

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **`seL4_ARM_Page_Unmap`: the frame capability in `addr` takes down the
mapping it records, and records none** (seL4's `performPageInvocationUnmap`).
The page is the capability's own record (`slotMappedPages`, read before any
write), removed only while it is still live (`unmapLivePages`: seL4's
`unmapPage` writes nothing unless the entry at the recorded address still maps
this frame), and the slot's capability then drops its record
(`cspaceClearFrameMapping`) whether or not anything was unmapped, as seL4
clears `capFMappedAddress` and `capFMappedASID` unconditionally.  No message
word is read: the address space and the address are the capability's. -/
def vspaceUnmapFrameCap (executingCore : Concurrency.CoreId) (addr : CSpaceAddr) :
    Kernel Unit :=
  fun st =>
    match unmapLivePages executingCore (slotMappedPages st addr) st with
    | .error e => .error e
    | .ok ((), st1) => cspaceClearFrameMapping addr st1

/-- What a successful `Page_Unmap` is: the teardown of the page the capability
records, then the record's clear. -/
theorem vspaceUnmapFrameCap_cases {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st st' : SystemState} (h : vspaceUnmapFrameCap ec addr st = .ok ((), st')) :
    ∃ st1, unmapLivePages ec (slotMappedPages st addr) st = .ok ((), st1) ∧
      cspaceClearFrameMapping addr st1 = .ok ((), st') := by
  unfold vspaceUnmapFrameCap at h
  rw [unmapLivePages_eq_ok_state] at h
  exact ⟨_, unmapLivePages_eq_ok_state _ _ _, h⟩

/-- **`Page_Unmap` keeps the object table's invariant**: root stores, then one
CNode store. -/
theorem vspaceUnmapFrameCap_objects_invExt {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st st' : SystemState} (hI : st.objects.invExt)
    (h : vspaceUnmapFrameCap ec addr st = .ok ((), st')) : st'.objects.invExt := by
  obtain ⟨st1, hU, hC⟩ := vspaceUnmapFrameCap_cases h
  obtain ⟨hI1, -, -⟩ := unmapLivePages_ok_frame ec _ st st1 hI hU
  obtain ⟨_, _, -, -, hS⟩ := cspaceClearFrameMapping_ok_decompose addr st1 st' hC
  exact storeObject_preserves_objects_invExt _ _ _ _ hI1 hS

/-- **`Page_Unmap`'s teardown on slot `slot` of `cnode`, on the record's words**:
the capability's record and its frame's base are read in place and the one page
is unmapped if it is still live (`mappedPageLiveWords`), so no list, page record
or slot address is built (`unmapLivePagesState_slotMappedPages_eq`). -/
@[inline] def vspaceUnmapFrameCapTeardownAt (executingCore : Concurrency.CoreId)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  match st.slotCapAt ⟨cnode, slot⟩ with
  | some cap =>
    match cap.mapping, cap.target with
    | some m, .object frameId =>
      match st.getFrame? frameId with
      | some f =>
        if mappedPageLiveWords st m.asid m.vaddr f.base m.epoch then
          unmapPageState executingCore m.asid m.vaddr st
        else st
      | none => st
    | _, _ => st
  | none => st

/-- The teardown of the pages a slot's capability records is the words form. -/
theorem unmapLivePagesState_slotMappedPages_eq (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) :
    unmapLivePagesState ec (slotMappedPages st ⟨cnode, slot⟩) st =
      vspaceUnmapFrameCapTeardownAt ec cnode slot st := by
  unfold vspaceUnmapFrameCapTeardownAt
  simp only [slotMappedPages]
  cases st.slotCapAt ⟨cnode, slot⟩ with
  | none => rfl
  | some c =>
    simp only [Option.bind_some, capabilityMappedPage]
    cases c.mapping with
    | none => rfl
    | some m =>
      cases c.target with
      | object fid =>
        dsimp only
        cases st.getFrame? fid with
        | none => rfl
        | some f =>
          simp only [Option.map_some, Option.toList, unmapLivePagesState, ← mappedPageLive_eq_words]
      | _ => rfl

/-- **`Page_Unmap` is its words form**: the teardown on the record's words, then
the record clear as compiled. -/
theorem vspaceUnmapFrameCap_eq_teardownAt (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) :
    vspaceUnmapFrameCap ec ⟨cnode, slot⟩ st =
      cspaceClearFrameMappingImpl ⟨cnode, slot⟩ (vspaceUnmapFrameCapTeardownAt ec cnode slot st) := by
  unfold vspaceUnmapFrameCap
  rw [unmapLivePages_eq_ok_state, cspaceClearFrameMapping_eq_impl,
    unmapLivePagesState_slotMappedPages_eq]

/-- **`Page_Unmap` admitted in place**: the slot is a CNode's and holds a
capability (the record clear's two questions, asked before the teardown), and
the object table has no resize due, so the teardown's root store rewrites the
root where it lies and leaves every other object's lookup, the CNode's among
them, as it was (`vspaceUnmapFrameCapTeardownAt_objects_ne`). -/
@[inline] def vspaceUnmapFrameCapAdmittedAt (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot)
    (st : SystemState) : Bool :=
  (match st.getCNode? cnode with
   | some cn => (cn.lookup slot).isSome
   | none => false) &&
  !decide (st.objects.size * 4 ≥ st.objects.capacity * 3)

/-- **`Page_Unmap` in place**: the teardown on the record's words, then the
record dropped where the CNode lies.  Out of line, so the CNode store is
specialised to the clear and builds no closure; on an admitted state the
teardown consumes the state and the clear writes the state the teardown left,
so neither copies a table (`vspaceUnmapFrameCap_eq_performAt`). -/
@[noinline] def vspaceUnmapFrameCapPerformAt (executingCore : Concurrency.CoreId)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  (vspaceUnmapFrameCapTeardownAt executingCore cnode slot st).storeCNodeWith cnode
    (·.clearMappingCells slot)

/-- **The teardown leaves every object but the root and the leaf table it
rewrites as it was** when no resize is due: one page's unmap stores the root
over a present key and writes its leaf table's entry, each an in-place insert
(`RHTable.get?_insert_ne_of_findsInPlace`), on every table. -/
theorem vspaceUnmapFrameCapTeardownAt_objects_ne (ec : Concurrency.CoreId)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) (x : SeLe4n.ObjId)
    (hNo : st.objects.noResizeDue)
    (hX : ∀ r, st.objects[x]? ≠ some (.vspaceRoot r))
    (hXT : ∀ t, st.objects[x]? ≠ some (.pageTable t)) :
    (vspaceUnmapFrameCapTeardownAt ec cnode slot st).objects[x]? = st.objects[x]? := by
  have hPage : ∀ (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr),
      (unmapPageState ec asid vaddr st).objects[x]? = st.objects[x]? := by
    intro asid vaddr
    cases hR : Architecture.resolveAsidRoot st asid with
    | none => unfold unmapPageState; rw [hR]
    | some p =>
      obtain ⟨rid, r⟩ := p
      cases hU : r.unmapPage vaddr with
      | none => unfold unmapPageState; rw [hR]; simp only [hU]
      | some r' =>
        obtain ⟨-, hObj, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid rid r hR
        rw [(unmapPageState_tables hR hU).1]
        have hNe : rid ≠ x := fun h => hX r (h ▸ hObj)
        have hIn := RobinHood.RHTable.findsInPlace_of_get? hNo hObj
        have hS : (storeObjectState rid (.vspaceRoot r')
            (Architecture.recordPhysicalWrites st (Architecture.mappingStore? st r' vaddr).toList)).objects
            = st.objects.insert rid (.vspaceRoot r') := by
          unfold storeObjectState storeObject; rfl
        have hS0 : (storeObjectState rid (.vspaceRoot r')
            (Architecture.recordPhysicalWrites st (Architecture.mappingStore? st r' vaddr).toList)).objects[x]?
            = st.objects[x]? := by
          rw [hS]
          exact RobinHood.RHTable.get?_insert_ne_of_findsInPlace x _ hIn hNe
        rw [Architecture.writeSlotEntryState_get?_of_not_table (by decide)
          (RobinHood.RHTable.noResizeDue_of_findsInPlace (k := rid) (by
            rw [hS, RobinHood.RHTable.findsInPlace_insert_of_findsInPlace _ _ hIn]; exact hIn))
          (fun t h => hXT t (hS0 ▸ h)), hS0]
  unfold vspaceUnmapFrameCapTeardownAt
  split
  · split
    · split
      · split
        · exact hPage _ _
        · rfl
      · rfl
    · rfl
  · rfl

/-- **`Page_Unmap` admitted is its in-place form**: the CNode the clear reads is
the one the teardown left where it stood, so the clear succeeds and writes the
torn-down state. -/
theorem vspaceUnmapFrameCap_eq_performAt (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState)
    (hA : vspaceUnmapFrameCapAdmittedAt cnode slot st = true) :
    cspaceClearFrameMappingImpl ⟨cnode, slot⟩ (vspaceUnmapFrameCapTeardownAt ec cnode slot st) =
      .ok ((), vspaceUnmapFrameCapPerformAt ec cnode slot st) := by
  unfold vspaceUnmapFrameCapAdmittedAt at hA
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hA
  obtain ⟨hC, hNo⟩ := hA
  split at hC
  · next cn hG0 =>
    have hO := (SystemState.getCNode?_eq_some_iff st cnode cn).1 hG0
    have hT := vspaceUnmapFrameCapTeardownAt_objects_ne ec cnode slot st cnode hNo
      (fun r h => by rw [hO] at h; cases h) (fun t h => by rw [hO] at h; cases h)
    rw [hO] at hT
    have hG : (vspaceUnmapFrameCapTeardownAt ec cnode slot st).getCNode? cnode = some cn :=
      (SystemState.getCNode?_eq_some_iff _ _ _).2 hT
    obtain ⟨cap, hL⟩ := Option.isSome_iff_exists.1 hC
    unfold cspaceClearFrameMappingImpl vspaceUnmapFrameCapPerformAt
    simp only [hG, hL]
  · cases hC

/-- **A property the teardown and the record clear both keep, and that
composes, holds across a `Page_Unmap`.** -/
theorem vspaceUnmapFrameCap_closed {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st st' : SystemState} (R : SystemState → SystemState → Prop)
    (hUnmap : ∀ s s', unmapLivePages ec (slotMappedPages st addr) s = .ok ((), s') → R s s')
    (hClear : ∀ s s', cspaceClearFrameMapping addr s = .ok ((), s') → R s s')
    (hTrans : ∀ a b c, R a b → R b c → R a c)
    (h : vspaceUnmapFrameCap ec addr st = .ok ((), st')) : R st st' := by
  obtain ⟨st1, hU, hC⟩ := vspaceUnmapFrameCap_cases h
  exact hTrans _ _ _ (hUnmap _ _ hU) (hClear _ _ hC)

/-- **The record clear keeps the teardown's state well formed**: it writes a
CNode where a CNode stands, never an address-space root or the ASID table. -/
theorem cspaceClearFrameMapping_preserves_teardownWellFormed {addr : CSpaceAddr}
    {st st' : SystemState} (hW : teardownWellFormed st)
    (h : cspaceClearFrameMapping addr st = .ok ((), st')) : teardownWellFormed st' := by
  obtain ⟨cn, cap, hC, -, hS⟩ := cspaceClearFrameMapping_ok_decompose addr st st' h
  have hO := (SystemState.getCNode?_eq_some_iff st addr.cnode cn).1 hC
  refine teardownWellFormed_of_roots_eq
    (storeObject_preserves_objects_invExt st _ _ _ hW.1 hS) ?_ (fun oid r => ?_) hW
  · exact storeObject_asidLookup hS hW.1 (SystemState.asidPoolAt?_of_kind hO)
  · by_cases hK : oid = addr.cnode
    · subst hK
      rw [storeObject_objects_eq st _ _ _ hW.1 hS, hO]
      simp
    · rw [storeObject_objects_ne st _ _ oid _ hK hW.1 hS]

/-- **A capability whose destruction finalises nothing**: it records no mapping
and names no page table, so destroying it leaves every address space as it is
(seL4's `finaliseCap` on such a capability does no work). -/
@[inline] def capabilityFinalisesNothing (st : SystemState) (cap : Capability) : Bool :=
  cap.mapping.isNone &&
    (match cap.target with
     | .object id => (st.getPageTable? id).isNone
     | _ => true)

/-- WS-ZA ZA5.3: **a finalising delete's checks**, read before any write: the
address names an object that holds slots (a CNode, a thread), and the slot's
capability, if any, finalises nothing and retires nothing
(`capabilityRetiresNothing`: it is not the final capability to a memory
object).  An admitted delete is its two writes
(`cspaceDeleteSlotFinalising_of_admitted`). -/
@[inline] def cspaceDeleteAdmitted (addr : CSpaceAddr) (st : SystemState) : Bool :=
  match st.getObject? addr.cnode with
  | some o =>
    o.holdsSlots &&
      (match o.slotCap addr.slot with
       | some cap =>
         capabilityFinalisesNothing st cap && capabilityRetiresNothing st addr.cnode addr.slot cap
       | none => true)
  | none => false

/-- The thread arm of the compiled `cspaceDeleteAdmitted`, out of line, on the
address's two words. -/
@[noinline] def threadSlotDeleteAdmitted (tcbId : SeLe4n.ObjId) (slot : SeLe4n.Slot)
    (st : SystemState) : Bool :=
  match st.getObject? tcbId with
  | some (.tcb t) =>
    match t.spaceSlotCap slot with
    | some cap => capabilityFinalisesNothing st cap && capabilityRetiresNothing st tcbId slot cap
    | none => true
  | _ => false

/-- `cspaceDeleteAdmitted` as compiled: the CNode arm inline, as before a
thread's slots joined it. -/
@[inline] def cspaceDeleteAdmittedImpl (addr : CSpaceAddr) (st : SystemState) : Bool :=
  match st.getCNode? addr.cnode with
  | some cn =>
    match cn.lookup addr.slot with
    | some cap =>
      capabilityFinalisesNothing st cap && capabilityRetiresNothing st addr.cnode addr.slot cap
    | none => true
  | none => threadSlotDeleteAdmitted addr.cnode addr.slot st

@[csimp] theorem cspaceDeleteAdmitted_eq_impl : @cspaceDeleteAdmitted = @cspaceDeleteAdmittedImpl := by
  funext addr st
  unfold cspaceDeleteAdmitted cspaceDeleteAdmittedImpl threadSlotDeleteAdmitted
  cases hO : st.objects[addr.cnode]? with
  | none => simp [SystemState.getObject?, SystemState.getCNode?, hO]
  | some o =>
    cases o <;> simp [SystemState.getObject?, SystemState.getCNode?, hO, KernelObject.holdsSlots,
      KernelObject.slotCap]

/-- WS-ZA ZA5.3: **an admitted delete's writes**: the slot emptied where its
object stands (`slotCleared`), then spliced out of the derivation tree
(`spliceDeletedCdtNode`). -/
@[inline] def cspaceDeletePerform (addr : CSpaceAddr) (st : SystemState) : SystemState :=
  spliceDeletedCdtNode (slotCleared addr st) addr

/-- A finalisation of nothing is the identity. -/
theorem finaliseDestroyedCapabilities_nil (ec : Concurrency.CoreId) (st : SystemState) :
    finaliseDestroyedCapabilities ec [] [] st = .ok ((), st) := by
  simp [finaliseDestroyedCapabilities, pageTablesOrphaned, detachPageTables,
    orphanedTableMappings, unmapLivePages]

/-- WS-ZA ZA5.3: an admitted finalising delete is its writes. -/
theorem cspaceDeleteSlotFinalising_of_admitted {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st : SystemState} (h : cspaceDeleteAdmitted addr st = true) :
    cspaceDeleteSlotFinalising ec addr st = .ok ((), cspaceDeletePerform addr st) := by
  unfold cspaceDeleteAdmitted SystemState.getObject? at h
  cases hO : st.objects[addr.cnode]? with
  | none => rw [hO] at h; cases h
  | some o =>
    rw [hO] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hH, h⟩ := h
    have hLk : st.slotCapAt addr = o.slotCap addr.slot := SystemState.slotCapAt_of_object hO
    have hNamed : slotPageTables st addr = [] ∧ slotMappedPages st addr = [] ∧
        slotRetireTarget st addr.cnode addr.slot = 0 := by
      cases hC : o.slotCap addr.slot with
      | none =>
        refine ⟨by simp [slotPageTables, hLk, hC],
          by simp [slotMappedPages, hLk, hC], slotRetireTarget_of_empty ?_⟩
        rw [hLk, hC]
      | some cap =>
        rw [hC] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨h, hRet⟩ := h
        simp only [capabilityFinalisesNothing, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
        obtain ⟨hM, hT⟩ := h
        refine ⟨?_, ?_, (slotRetireTarget_eq_zero_iff (by rw [hLk, hC])).mpr hRet⟩
        · cases hTg : cap.target <;> simp_all [slotPageTables, capabilityPageTable]
        · simp [slotMappedPages, hLk, hC, capabilityMappedPage, hM]
    unfold cspaceDeleteSlotFinalising cspaceDeleteThenFinalise
    rw [hNamed.1, hNamed.2.1, hNamed.2.2]
    have hDel : cspaceDeleteSlot addr st = .ok ((), cspaceDeletePerform addr st) := by
      unfold cspaceDeleteSlot cspaceDeletePerform
      rw [cspaceDeleteSlotCore_eq_slotCleared hO hH]
    simp only [hDel, finaliseDestroyedCapabilities_nil, retireFinalisedObject_zero]

/-- WS-ZA ZA5.3 part 7: **a finalising delete's one check**, read before any
write: the address names an object that holds slots, a CNode or a thread.
Nothing else can refuse a finalising delete: the delete itself refuses only for
such a missing object, and the teardown never refuses
(`finaliseDestroyedCapabilities_eq_ok_state`).  The revocation loop asks it of
each child; a user's delete asks the CNode-only `cnodeInvoked` first. -/
@[inline] def cspaceDeleteFinalisingAdmitted (addr : CSpaceAddr) (st : SystemState) : Bool :=
  match st.getObject? addr.cnode with
  | some o => o.holdsSlots
  | none => false

/-- A CNode invocation's object holds slots, so its delete is admitted. -/
theorem cspaceDeleteFinalisingAdmitted_of_cnodeInvoked {addr : CSpaceAddr} {st : SystemState}
    (h : cnodeInvoked addr.cnode st = true) : cspaceDeleteFinalisingAdmitted addr st = true := by
  unfold cnodeInvoked SystemState.getCNode? at h
  unfold cspaceDeleteFinalisingAdmitted SystemState.getObject?
  cases hO : st.objects[addr.cnode]? with
  | none => rw [hO] at h; cases h
  | some o => rw [hO] at h; cases o <;> simp_all [KernelObject.holdsSlots]

/-- **A slot whose holder stands and whose plain delete is refused holds a
capability**: an empty slot's plain delete is admitted. -/
theorem slotCapAt_isSome_of_not_deleteAdmitted {addr : CSpaceAddr} {st : SystemState}
    (hA : cspaceDeleteFinalisingAdmitted addr st = true)
    (hD : cspaceDeleteAdmitted addr st = false) :
    (st.slotCapAt ⟨addr.cnode, addr.slot⟩).isSome = true := by
  unfold cspaceDeleteFinalisingAdmitted at hA
  unfold cspaceDeleteAdmitted at hD
  unfold SystemState.slotCapAt
  cases hO : st.getObject? addr.cnode with
  | none => rw [hO] at hA; cases hA
  | some o =>
    rw [hO] at hA hD
    dsimp only at hA hD ⊢
    cases hc : o.slotCap addr.slot with
    | none => rw [hc] at hD; simp [hA] at hD
    | some _ => rfl

/-- **A delete that finalises something**: what the capability in slot `slot`
of `cnode` names and records, and what it retires, is read first, then the slot
is emptied and spliced out, then the teardown of what it named, then the
retire.  Out of line, so the plain delete builds neither the slot's address nor
the lists. -/
@[noinline] def cspaceDeleteTeardownAt (executingCore : Concurrency.CoreId)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  let addr : CSpaceAddr := ⟨cnode, slot⟩
  let named := slotPageTables st addr
  let pages := slotMappedPages st addr
  let target := slotRetireTarget st cnode slot
  let recorder := recorderFor st target cnode slot
  retireFinalisedObject executingCore target recorder
    (finaliseDestroyedCapabilitiesState executingCore named pages (cspaceDeletePerform addr st))

/-- `cspaceDeletePerform` on slot `slot` of `cnode`: the dispatcher hands the
step the slot's two words, so no address record is built (WS-ZA ZA5.3 part 6). -/
def cspaceDeletePerformAt (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) :
    SystemState :=
  cspaceDeletePerform ⟨cnode, slot⟩ st

/-- WS-ZA ZA5.4: **`cspaceDeleteTeardownAt` for a frame's capability**, on the
record's words: the capability's mapping record, its frame's base and what the
delete retires are read before the delete, then the slot is emptied, then the
one page is unmapped if the capability recorded one and it is still live
(`mappedPageLiveWords`), then the frame is retired if the capability was its
last (`retireFinalisedObject`, whose finalisation does nothing to a frame).  A frame names no page table, so the table pass has
nothing to do and no list, page record or slot address is built.  Any other
capability takes `cspaceDeleteTeardownAt` (`cspaceDeleteTeardownAt_eq_frame`). -/
@[noinline] def cspaceDeleteTeardownAtFrame (executingCore : Concurrency.CoreId)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  match st.slotCapAt ⟨cnode, slot⟩ with
  | some cap =>
    match cap.target with
    | .object frameId =>
      match st.getFrame? frameId with
      | some f =>
        let target := slotRetireTarget st cnode slot
        let recorder := recorderFor st target cnode slot
        let st1 := cspaceDeletePerformAt cnode slot st
        retireFinalisedObject executingCore target recorder
          (match cap.mapping with
           | some m =>
             if mappedPageLiveWords st1 m.asid m.vaddr f.base m.epoch then
               unmapPageState executingCore m.asid m.vaddr st1
             else st1
           | none => st1)
      | none =>
        if (st.getPageTable? frameId).isSome then
          cspaceDeleteTeardownAt executingCore cnode slot st
        else
          let target := slotRetireTarget st cnode slot
          let recorder := recorderFor st target cnode slot
          retireFinalisedObject executingCore target recorder (cspaceDeletePerformAt cnode slot st)
    | _ =>
      let target := slotRetireTarget st cnode slot
      let recorder := recorderFor st target cnode slot
      retireFinalisedObject executingCore target recorder (cspaceDeletePerformAt cnode slot st)
  | none =>
    let target := slotRetireTarget st cnode slot
    let recorder := recorderFor st target cnode slot
    retireFinalisedObject executingCore target recorder (cspaceDeletePerformAt cnode slot st)

/-- A teardown of nothing is the identity. -/
theorem finaliseDestroyedCapabilitiesState_nil (ec : Concurrency.CoreId) (st : SystemState) :
    finaliseDestroyedCapabilitiesState ec [] [] st = st := by
  simp [finaliseDestroyedCapabilitiesState, pageTablesOrphaned, detachPageTablesState,
    orphanedTableMappings, unmapLivePagesState]

/-- **A teardown with nothing to tear down**: when the slot's capability names
no page table and records no page, `cspaceDeleteTeardownAt` is the delete then
the retire, with no list and no slot address built. -/
theorem cspaceDeleteTeardownAt_of_nothing (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState)
    (hNamed : slotPageTables st ⟨cnode, slot⟩ = [])
    (hPages : slotMappedPages st ⟨cnode, slot⟩ = []) :
    cspaceDeleteTeardownAt ec cnode slot st =
      retireFinalisedObject ec (slotRetireTarget st cnode slot)
        (recorderFor st (slotRetireTarget st cnode slot) cnode slot)
        (cspaceDeletePerformAt cnode slot st) := by
  unfold cspaceDeleteTeardownAt
  dsimp only
  rw [hNamed, hPages, finaliseDestroyedCapabilitiesState_nil]
  rfl

theorem cspaceDeleteTeardownAt_eq_frame :
    @cspaceDeleteTeardownAt = @cspaceDeleteTeardownAtFrame := by
  funext ec cnode slot st
  unfold cspaceDeleteTeardownAtFrame
  cases hL : st.slotCapAt ⟨cnode, slot⟩ with
  | none =>
    exact cspaceDeleteTeardownAt_of_nothing ec cnode slot st
      (by simp [slotPageTables, hL]) (by simp [slotMappedPages, hL])
  | some cap =>
    dsimp only
    cases hT : cap.target with
    | cnodeSlotWord _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | replyCap _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | auditTrail _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | schedControl _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | irqControl _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | asidControl _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | asidPool _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | serviceRegistry _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | irqHandler _ =>
      refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
      · simp [slotPageTables, hL, capabilityPageTable, hT]
      · cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hT, hM]
    | object frameId =>
      dsimp only
      cases hF : st.getFrame? frameId with
      | none =>
        dsimp only
        cases hPT : (st.getPageTable? frameId).isSome with
        | true => rfl
        | false =>
          refine cspaceDeleteTeardownAt_of_nothing ec cnode slot st ?_ ?_
          · simp [slotPageTables, hL, capabilityPageTable, hT, hPT]
          · cases hM : cap.mapping <;>
              simp [slotMappedPages, hL, capabilityMappedPage, hT, hF, hM]
      | some f =>
        dsimp only
        have hPT : st.getPageTable? frameId = none := by
          unfold SystemState.getFrame? at hF
          unfold SystemState.getPageTable?
          cases hO : st.objects[frameId]? with
          | none => rfl
          | some o => rw [hO] at hF; cases o <;> simp_all
        have hNamed : slotPageTables st ⟨cnode, slot⟩ = [] := by
          simp [slotPageTables, hL, capabilityPageTable, hT, hPT]
        unfold cspaceDeleteTeardownAt
        dsimp only
        rw [hNamed]
        cases hM : cap.mapping with
        | none =>
          have hPages : slotMappedPages st ⟨cnode, slot⟩ = [] := by
            simp [slotMappedPages, hL, capabilityMappedPage, hM]
          rw [hPages, finaliseDestroyedCapabilitiesState_nil]
          rfl
        | some m =>
          have hPages : slotMappedPages st ⟨cnode, slot⟩ =
              [{ asid := m.asid, vaddr := m.vaddr, paddr := f.base, epoch := some m.epoch }] := by
            simp [slotMappedPages, hL, capabilityMappedPage, hM, hT, hF]
          rw [hPages]
          dsimp only
          simp only [finaliseDestroyedCapabilitiesState, pageTablesOrphaned, List.foldl_nil,
            orphanedTableMappings, List.flatMap_nil, List.append_nil, detachPageTablesState,
            unmapLivePagesState, cspaceDeletePerformAt, mappedPageLive_eq_words]

-- ============================================================================
-- §4a  The detach of one installed table, written in place
-- ============================================================================

/-- **Whether the detach of `table`, installed at `(level, index)`, keeps the
root slot `s`** (`VSpaceRoot.withoutTablesBeneath`), on words, so the slot
record `PageTableInstall.slotFor` is not built.  Out of line, so a walk
branches once on its answer and a kept slot's list cell is reused. -/
@[noinline] def detachKeepsSlot (level index : Nat) (table : SeLe4n.ObjId) (s : PageTableSlot) :
    Bool :=
  !(s.level == level && s.index == index && s.table == table) &&
    !(level < s.level && s.index >>> (9 * (s.level - level)) == index)

theorem detachKeepsSlot_eq (inst : PageTableInstall) (table : SeLe4n.ObjId) (s : PageTableSlot) :
    detachKeepsSlot inst.level inst.index table s =
      (!(s == inst.slotFor table) && !inst.coversSlot s) := by
  obtain ⟨l, i, t⟩ := s
  unfold detachKeepsSlot PageTableInstall.coversSlot PageTableInstall.slotFor
  congr 2
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, PageTableSlot.mk.injEq, and_assoc]

/-- Whether a slot the detach keeps holds a table at `(level, index)`. -/
def slotPresentKeptIn (level index dl di : Nat) (table : SeLe4n.ObjId) :
    List PageTableSlot → Bool
  | [] => false
  | s :: rest => (detachKeepsSlot dl di table s && (s.level == level && s.index == index)) ||
      slotPresentKeptIn level index dl di table rest

/-- The table of the first slot the detach keeps at `(level, index)`. -/
def slotTableKeptIn (level index dl di : Nat) (table : SeLe4n.ObjId) :
    List PageTableSlot → SeLe4n.ObjId
  | [] => ⟨0⟩
  | s :: rest =>
    if detachKeepsSlot dl di table s && (s.level == level && s.index == index) then s.table
    else slotTableKeptIn level index dl di table rest

theorem slotPresentKeptIn_eq (level index dl di : Nat) (table : SeLe4n.ObjId)
    (ts : List PageTableSlot) :
    slotPresentKeptIn level index dl di table ts =
      VSpaceRoot.slotPresentIn level index (ts.filter (detachKeepsSlot dl di table)) := by
  induction ts with
  | nil => rfl
  | cons s rest ih =>
    simp only [slotPresentKeptIn, List.filter_cons]
    cases h : detachKeepsSlot dl di table s
    · simp [ih]
    · simp [ih, VSpaceRoot.slotPresentIn]

theorem slotTableKeptIn_eq (level index dl di : Nat) (table : SeLe4n.ObjId)
    (ts : List PageTableSlot) :
    slotTableKeptIn level index dl di table ts =
      VSpaceRoot.slotTableIn level index (ts.filter (detachKeepsSlot dl di table)) := by
  induction ts with
  | nil => rfl
  | cons s rest ih =>
    simp only [slotTableKeptIn, List.filter_cons]
    cases h : detachKeepsSlot dl di table s
    · simp [ih]
    · simp [ih, VSpaceRoot.slotTableIn]

/-- **The table page at `(level, index)` of the root the detach leaves**, read
off the root before it: `Architecture.tablePageAt?` of
`VSpaceRoot.withoutTablesBeneath` with the kept slots found by first-order
loops, so neither the detached root nor its slot list is built
(`tablePageAtKept_eq`). -/
@[inline] def tablePageAtKept (st : SystemState) (root : VSpaceRoot) (dl di : Nat)
    (table : SeLe4n.ObjId) (level index : Nat) : Option SeLe4n.PAddr :=
  if level = 0 then root.tableBase
  else if slotPresentKeptIn level index dl di table root.tables then
    (st.getPageTable? (slotTableKeptIn level index dl di table root.tables)).map (·.base)
  else none

theorem withoutTablesBeneath_keep (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    (fun s : PageTableSlot => !(s == inst.slotFor table) && !inst.coversSlot s) =
      detachKeepsSlot inst.level inst.index table := by
  funext s; exact (detachKeepsSlot_eq inst table s).symm

theorem tablePageAtKept_eq (st : SystemState) (root : VSpaceRoot) (inst : PageTableInstall)
    (table : SeLe4n.ObjId) (level index : Nat) :
    tablePageAtKept st root inst.level inst.index table level index =
      Architecture.tablePageAt? st (root.withoutTablesBeneath inst table) level index := by
  rw [Architecture.tablePageAt?_eq_loops]
  unfold tablePageAtKept Architecture.tablePageAtLoops VSpaceRoot.withoutTablesBeneath
  simp only [withoutTablesBeneath_keep, slotPresentKeptIn_eq, slotTableKeptIn_eq]

/-- The descriptor word the detach's parent-entry store writes, out of line, as
`Architecture.slotDescriptorWord` is. -/
@[noinline] def detachDescriptorWord (st : SystemState) (root : VSpaceRoot) (dl di : Nat)
    (table : SeLe4n.ObjId) : UInt64 :=
  match tablePageAtKept st root dl di table dl di with
  | some base => Architecture.tableDescriptorValue base
  | none => 0

/-- **The detach's parent-entry store, recorded**, read off the root before the
detach (`recordDetachSlotStore_eq`). -/
@[inline] def recordDetachSlotStore (st : SystemState) (root : VSpaceRoot) (dl di : Nat)
    (table : SeLe4n.ObjId) : SystemState :=
  match tablePageAtKept st root dl di table (dl - 1) (di >>> 9) with
  | some parent =>
    st.recordPhysicalWrite (.storeTableDescriptor (Architecture.tableEntryAddress parent di)
      (detachDescriptorWord st root dl di table))
  | none => st

theorem recordDetachSlotStore_eq (st : SystemState) (root : VSpaceRoot) (inst : PageTableInstall)
    (table : SeLe4n.ObjId) :
    recordDetachSlotStore st root inst.level inst.index table =
      Architecture.recordPhysicalWrites st
        (Architecture.slotStore? st (root.withoutTablesBeneath inst table) inst.level inst.index).toList := by
  unfold recordDetachSlotStore detachDescriptorWord Architecture.slotStore?
  rw [tablePageAtKept_eq, tablePageAtKept_eq]
  cases Architecture.tablePageAt? st (root.withoutTablesBeneath inst table) (inst.level - 1)
    (inst.index >>> 9) <;> rfl

/-- **The zeroing of the detached table's own page**, recorded in place
(`recordTablePageZero_eq`); WS-SX SX53.3 part 1: a table beneath it keeps its
page, which `Architecture.pageTableMap` keeps out of every walk until the
table's own unmap zeroes it. -/
@[inline] def recordTablePageZero (table : SeLe4n.ObjId) (st : SystemState) : SystemState :=
  match st.getPageTable? table with
  | some p => st.recordPhysicalWrite (.zeroPage p.base)
  | none => st

theorem recordTablePageZero_eq (table : SeLe4n.ObjId) (st : SystemState) :
    recordTablePageZero table st =
      Architecture.recordPhysicalWrites st (Architecture.tablePageZero? st table).toList := by
  unfold recordTablePageZero Architecture.tablePageZero?
  cases st.getPageTable? table <;> rfl

/-- WS-SX SX42.1: the walk of a root's slots `ts` for a detach or an unmap of
`table` at `(dl, di)`: the slots kept (`detachKeepsSlot`) in `kept` (reversed)
and the slots removed, the table's own and every one beneath it, in `gone`, each
moved with its own list cell, so nothing is built.  The removed slots become the
root's slot cells in transit (`VSpaceRoot.tableSlotSpare`), each then handed
back to its table (`handRootSpareCells`).  The root's other fields are `r0`'s.
Equal to the filter (`rootDetachSplitLoop_eq`). -/
def rootDetachSplitLoop (dl di : Nat) (table : SeLe4n.ObjId) (r0 : VSpaceRoot) :
    List PageTableSlot → List PageTableSlot → List PageTableSlot → VSpaceRoot
  | kept, gone, [] => { r0 with tables := kept.reverse, tableSlotSpare := Squash.mk gone }
  | kept, gone, s :: tl =>
    if detachKeepsSlot dl di table s then
      rootDetachSplitLoop dl di table r0 (s :: kept) gone tl
    else
      rootDetachSplitLoop dl di table r0 kept (s :: gone) tl

theorem rootDetachSplitLoop_eq (dl di : Nat) (table : SeLe4n.ObjId) (r0 : VSpaceRoot)
    (kept gone ts : List PageTableSlot) :
    rootDetachSplitLoop dl di table r0 kept gone ts =
      { r0 with tables := kept.reverse ++ ts.filter (detachKeepsSlot dl di table) } := by
  induction ts generalizing kept gone with
  | nil =>
    unfold rootDetachSplitLoop
    cases r0
    simp only [List.filter_nil, List.append_nil, VSpaceRoot.mk.injEq, true_and]
    exact Subsingleton.elim _ _
  | cons s tl ih =>
    unfold rootDetachSplitLoop
    split
    · next h => rw [ih, List.filter_cons_of_pos h]; simp
    · next h => rw [ih, List.filter_cons_of_neg h]

/-- **The root the detach leaves**, its slot list split in place, the removed
slots' cells kept in transit (`rootDetachSplitLoop`;
`rootWithoutTablesBeneathCell_eq`).  Out of line, so the root arrives
exclusive. -/
@[noinline] def rootWithoutTablesBeneathCell (dl di : Nat) (table : SeLe4n.ObjId)
    (r : VSpaceRoot) : VSpaceRoot :=
  rootDetachSplitLoop dl di table { r with tables := [] } [] [] r.tables

theorem rootWithoutTablesBeneathCell_eq (inst : PageTableInstall) (table : SeLe4n.ObjId) :
    rootWithoutTablesBeneathCell inst.level inst.index table =
      (·.withoutTablesBeneath inst table) := by
  funext r
  unfold rootWithoutTablesBeneathCell VSpaceRoot.withoutTablesBeneath
  rw [rootDetachSplitLoop_eq, List.reverse_nil, List.nil_append]
  simp only [withoutTablesBeneath_keep]

/-- WS-ZA ZA5.4: the slot cells a root holds in transit. -/
@[inline] def rootSlotSpareOf (st : SystemState) (rootId : SeLe4n.ObjId) : TableSlotCell :=
  match st.getVSpaceRoot? rootId with
  | some r => r.tableSlotSpare
  | none => Squash.mk []

/-- WS-SX SX42.1: **the hand-over of the removed tables' slot cells from the root
to the tables**, at most `fuel` of them — the identity, since neither field is
anything a theorem reads (`VSpaceRoot.with_tableSlotSpare`,
`PageTableObject.with_slotCell`).  Compiled (`handRootSpareCells_eq_impl`), one
cell at a time leaves the root for its own table (`handFirstSpareCell`), so each
table holds its cell alone and a later install of it builds nothing. -/
noncomputable def handRootSpareCells (st : SystemState) (_rootId : SeLe4n.ObjId) (_fuel : Nat) :
    SystemState :=
  st

/-- WS-SX SX42.1: a root's slot cells in transit without their first. -/
@[inline] def rootSpareDropHead (r : VSpaceRoot) : VSpaceRoot :=
  let c : TableSlotCell :=
    Quot.lift (fun l => (Squash.mk l.tail : TableSlotCell)) (fun _ _ _ => Subsingleton.elim _ _)
      r.tableSlotSpare
  { r with tableSlotSpare := c }

/-- WS-SX SX42.1: a table's slot cells cut to their first. -/
@[inline] def tableCellKeepHead (t : PageTableObject) : PageTableObject :=
  let c : TableSlotCell :=
    Quot.lift (fun l => (Squash.mk (match l with | s :: _ => s :: [] | [] => []) : TableSlotCell))
      (fun _ _ _ => Subsingleton.elim _ _) t.slotCell
  { t with slotCell := c }

/-- WS-SX SX42.1: the root's cells in transit `l`, read from the root at
`rootId`, handed whole to the first one's table; then the root's list starts at
the second and the table's is cut to the first, each in its object's slot, so
the first cell's list node is the table's alone and nothing is built. -/
def handFirstSpareCellOn (rootId : SeLe4n.ObjId) : List PageTableSlot → SystemState → SystemState
  | [], st => st
  | l@(s :: _), st =>
    let cells : TableSlotCell := Squash.mk l
    let give := SystemState.mapPageTableObject (fun t => { t with slotCell := cells })
    let st1 := st.modifyObjectInPlace s.table give
    let st2 := st1.modifyObjectInPlace rootId (SystemState.mapVSpaceRootObject rootSpareDropHead)
    st2.modifyObjectInPlace s.table (SystemState.mapPageTableObject tableCellKeepHead)

theorem handFirstSpareCellOn_id (rootId : SeLe4n.ObjId) (l : List PageTableSlot)
    (st : SystemState) : handFirstSpareCellOn rootId l st = st := by
  cases l with
  | nil => rfl
  | cons s rest =>
    unfold handFirstSpareCellOn
    dsimp only
    rw [SystemState.modifyObjectInPlace_of_id _ _ _ (by
        intro o; cases o <;> simp [SystemState.mapPageTableObject, tableCellKeepHead] <;> rfl),
      SystemState.modifyObjectInPlace_of_id _ _ _ (by
        intro o; cases o <;> simp [SystemState.mapVSpaceRootObject, rootSpareDropHead] <;> rfl),
      SystemState.modifyObjectInPlace_of_id _ _ _ (by
        intro o; cases o <;> simp [SystemState.mapPageTableObject] <;> rfl)]

/-- WS-SX SX42.1: one cell handed back: the root's cells read and handed on
(`handFirstSpareCellOn`).  Out of line, so the state arrives exclusive. -/
@[noinline] def handFirstSpareCell (rootId : SeLe4n.ObjId) (st : SystemState) : SystemState :=
  Quot.lift (fun l => handFirstSpareCellOn rootId l st)
    (fun a b _ => by dsimp only; rw [handFirstSpareCellOn_id, handFirstSpareCellOn_id])
    (rootSlotSpareOf st rootId)

theorem handFirstSpareCell_id (rootId : SeLe4n.ObjId) (st : SystemState) :
    handFirstSpareCell rootId st = st := by
  unfold handFirstSpareCell
  generalize rootSlotSpareOf st rootId = c
  induction c using Quot.ind with
  | mk l => exact handFirstSpareCellOn_id rootId l st

/-- WS-SX SX42.1: `fuel` cells handed back, one at a time; the state alone is
carried, so no cell is held beside it. -/
def handRootSpareCellsFuel (rootId : SeLe4n.ObjId) : Nat → SystemState → SystemState
  | 0, st => st
  | n + 1, st => handRootSpareCellsFuel rootId n (handFirstSpareCell rootId st)

theorem handRootSpareCellsFuel_id (rootId : SeLe4n.ObjId) (n : Nat) (st : SystemState) :
    handRootSpareCellsFuel rootId n st = st := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => unfold handRootSpareCellsFuel; rw [ih, handFirstSpareCell_id]

/-- WS-SX SX42.1: the compiled `handRootSpareCells`. -/
def handRootSpareCellsImpl (st : SystemState) (rootId : SeLe4n.ObjId) (fuel : Nat) :
    SystemState :=
  handRootSpareCellsFuel rootId fuel st

@[csimp] theorem handRootSpareCells_eq_impl : @handRootSpareCells = @handRootSpareCellsImpl := by
  funext st rootId fuel
  exact (handRootSpareCellsFuel_id rootId fuel st).symm

/-- **The detach of `table`, installed at `(level, index)` of the root at
`rootId`, written in place**: the parent entry's store, the table's own
page's zeroing and the ASID invalidate recorded one by one, read off the root before
the detach, then the root's slot list filtered in its slot, then the parent's
entry cleared in its array (`Architecture.writeSlotEntryState`).  Out of line, so
the state arrives exclusive.  Equal to the specification's store of the
detached root over its writes, then the entry write (`detachTableAt_eq`). -/
@[noinline] def detachTableAt (rootId : SeLe4n.ObjId) (dl di : Nat) (table : SeLe4n.ObjId)
    (st : SystemState) : SystemState :=
  match st.getVSpaceRoot? rootId with
  | some root =>
    let fuel := root.tables.length
    -- the binding is read before the first write, so no write holds `st`
    let live := Architecture.rootAsidLive st rootId root
    let st1 := recordDetachSlotStore st root dl di table
    let st2 := recordTablePageZero table st1
    let st3 := if live then
        st2.recordPhysicalWrite (.invalidateAsid root.asid)
      else st2
    Architecture.writeSlotEntryState rootId dl di 0 0
      (handRootSpareCells (st3.storeVSpaceRootWith rootId (rootWithoutTablesBeneathCell dl di table))
        rootId fuel)
  | none => st

theorem detachTableAt_eq (inst : PageTableInstall) (table : SeLe4n.ObjId) (st : SystemState)
    (root : VSpaceRoot) (hR : st.getVSpaceRoot? inst.root = some root) :
    detachTableAt inst.root inst.level inst.index table st =
      Architecture.writeSlotEntryState inst.root inst.level inst.index 0 0
        (storeObjectState inst.root (.vspaceRoot (root.withoutTablesBeneath inst table))
          (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root inst table))) := by
  have hO : st.objects[inst.root]? = some (.vspaceRoot root) :=
    (SystemState.getVSpaceRoot?_eq_some_iff st inst.root root).1 hR
  have hO2 : (Architecture.recordPhysicalWrites st (Architecture.detachWrites st root inst table)).objects[inst.root]? =
      some (.vspaceRoot root) := by
    rw [Architecture.recordPhysicalWrites_objects]; exact hO
  unfold storeObjectState
  rw [SystemState.storeObject_vspaceRoot_eq_storeVSpaceRootWith hO2
    (fun r => r.withoutTablesBeneath inst table)]
  dsimp only
  unfold detachTableAt handRootSpareCells
  rw [hR]
  dsimp only
  rw [recordDetachSlotStore_eq, recordTablePageZero_eq, rootWithoutTablesBeneathCell_eq]
  unfold Architecture.detachWrites
  rw [Architecture.recordPhysicalWrites_append, Architecture.recordPhysicalWrites_append]
  split
  · rfl
  · rw [Architecture.recordPhysicalWrites_nil]; rfl

/-- A root none of whose mappings has its level-`inst.level` index at
`inst.index` (`mappingsIndexedFrom`) has none beneath the install. -/
theorem pageTableMappingsBeneath_nil (root : VSpaceRoot) (inst : PageTableInstall)
    (h : Architecture.mappingsIndexedFrom root.mappings.slots inst.level inst.index 0 = false) :
    Architecture.pageTableMappingsBeneath root inst = [] := by
  unfold Architecture.pageTableMappingsBeneath
  split
  · cases hS : root.mappings.size with
    | zero => rfl
    | succ n =>
      unfold Architecture.mappingsBeneathFrom
      rw [dif_neg]
      intro hj
      obtain ⟨e, hs, hB⟩ := Architecture.slotBeneathFrom_found root.mappings.slots inst.level
        inst.index 0 hj
      rw [Architecture.mappingsIndexedFrom_eq, List.drop_zero] at h
      have hMem : root.mappings.slots[Architecture.slotBeneathFrom root.mappings.slots inst.level
          inst.index 0] ∈ root.mappings.slots.toList := Array.getElem_mem_toList _
      have := List.any_eq_false.mp h _ hMem
      rw [hs] at this
      simp only [Option.any_some] at this
      exact absurd hB (by simpa [Architecture.addressBeneath] using this)
  rw [Architecture.mappingsIndexedFrom_eq, List.drop_zero] at h
  unfold RobinHood.RHTable.fold
  rw [← Array.foldl_toList]
  generalize root.mappings.slots.toList = l at h
  generalize ([] : List MappedPage) = acc
  induction l generalizing acc with
  | nil => rfl
  | cons s l ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.foldl_cons]
    cases s with
    | none => exact ih h.2 acc
    | some e =>
      simp only [Option.any_some] at h
      simp only [h.1, Bool.false_eq_true, ↓reduceIte]
      exact ih h.2 acc

/-- **Does the root map `vaddr` to `paddr`?**  Its entry for the address read
where it lies (`RHTable.getEntry?`), so no pair or `Option` is built. -/
@[inline] def rootMapsAt (root : VSpaceRoot) (vaddr : SeLe4n.VAddr) (paddr : SeLe4n.PAddr) : Bool :=
  match root.mappings.getEntry? vaddr with
  | some e => e.value.1 == paddr
  | none => false

/-- A page read off a root its ASID resolves to is live where the root maps it. -/
theorem mappedPageLive_of_rootMapsAt {st : SystemState} {asid : SeLe4n.ASID}
    {rootId : SeLe4n.ObjId} {root : VSpaceRoot} {vaddr : SeLe4n.VAddr} {paddr : SeLe4n.PAddr}
    (hR : Architecture.resolveAsidRoot st asid = some (rootId, root))
    (hM : rootMapsAt root vaddr paddr = true) :
    mappedPageLive st { asid := asid, vaddr := vaddr, paddr := paddr } = true := by
  unfold mappedPageLive
  rw [hR]
  have h1 : root.lookup vaddr = (root.mappings.getEntry? vaddr).map (·.value) := by
    show root.mappings.get? vaddr = _
    rw [SeLe4n.Kernel.RobinHood.RHTable.get?_eq_getEntry?_map]
  unfold rootMapsAt at hM
  simp only [h1, Bool.and_true]
  cases hE : root.mappings.getEntry? vaddr with
  | none => rw [hE] at hM; cases hM
  | some e => rw [hE] at hM; simpa using hM

open SeLe4n.Kernel.RobinHood in
/-- **An admitted unmap leaves the root without the page in its slot**: the
root's store lands in place (`RHTable.findsInPlace`, which the admission
checks), and the leaf entry write below it stores a page table alone. -/
theorem unmapPageState_root_of_admitted {ec : Concurrency.CoreId} {asid : SeLe4n.ASID}
    {vaddr : SeLe4n.VAddr} {rootId : SeLe4n.ObjId} {st : SystemState} {root : VSpaceRoot}
    (hR : st.objects[rootId]? = some (.vspaceRoot root))
    (hA : vspaceUnmapAdmittedAt st asid vaddr rootId = true) :
    Architecture.resolveAsidRoot st asid = some (rootId, root) ∧
      (unmapPageState ec asid vaddr st).objects[rootId]? =
        some (.vspaceRoot (rootWithoutMapping vaddr root)) := by
  have hGR : st.getVSpaceRoot? rootId = some root := by
    simp only [SystemState.getVSpaceRoot?, hR]
  unfold vspaceUnmapAdmittedAt at hA
  simp only [hGR, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isSome_iff_exists] at hA
  obtain ⟨⟨⟨⟨hAs, hVa⟩, e, hE⟩, hH⟩, hIn⟩ := hA
  have hRes := resolveAsidRoot_of_holds hVa hH hR hAs
  refine ⟨hRes, ?_⟩
  have hU : root.unmapPage vaddr = some (rootWithoutMapping vaddr root) := by
    unfold VSpaceRoot.unmapPage
    rw [hE]
    rfl
  rw [(unmapPageState_tables (ec := ec) hRes hU).1]
  generalize hX : Architecture.recordPhysicalWrites st
    (Architecture.mappingStore? st (rootWithoutMapping vaddr root) vaddr).toList = X
  have hXo : X.objects = st.objects := by rw [← hX]; rfl
  have hXR : X.objects[rootId]? = some (.vspaceRoot root) := by rw [hXo]; exact hR
  have hS : storeObjectState rootId (.vspaceRoot (rootWithoutMapping vaddr root)) X =
      X.storeVSpaceRootWith rootId (rootWithoutMapping vaddr) := by
    unfold storeObjectState
    rw [SystemState.storeObject_vspaceRoot_eq_storeVSpaceRootWith hXR (rootWithoutMapping vaddr)]
  rw [hS]
  have hIn' : X.objects.findsInPlace rootId = true := by rw [hXo]; exact hIn
  have hO1 := SystemState.storeVSpaceRootWith_objects hXR (rootWithoutMapping vaddr)
  have hS1 : (X.storeVSpaceRootWith rootId (rootWithoutMapping vaddr)).objects[rootId]? =
      some (.vspaceRoot (rootWithoutMapping vaddr root)) := by
    rw [hO1, RHTable_getElem?_eq_get?, RHTable.get?_insert_self_of_findsInPlace _ hIn']
  have hNo : (X.storeVSpaceRootWith rootId (rootWithoutMapping vaddr)).objects.noResizeDue := by
    rw [hO1]
    refine RHTable.noResizeDue_of_findsInPlace (k := rootId) ?_
    rw [RHTable.findsInPlace_insert_of_findsInPlace rootId _ hIn']
    exact hIn'
  rw [Architecture.writeSlotEntryState_get?_of_not_table (by decide) hNo
    (fun t h => by rw [hS1] at h; cases h)]
  exact hS1

/-- The address a translation entry maps, returned as a value of its own type.
Out of line, so the compiled unmap pass hands the in-place unmap an address
typed as one, not a field read out of the state's table that the unmap
writes. -/
@[noinline] def translationAddressOf
    (e : RobinHood.RHEntry SeLe4n.VAddr (SeLe4n.PAddr × PagePermissions)) : SeLe4n.VAddr :=
  e.key

/-- **WS-SX SX53.3 part 3.7.1: the unmap pass beneath a detached table, as
compiled**, one page per turn of the fuel: the first slot of the root's own
translations holding an address beneath the table (`slotBeneathFrom`) names the
page; while the root maps it there (`rootMapsAt`) and its unmap is admitted
(`vspaceUnmapAdmittedAt`, which finds the root's slot in place), the page is
unmapped in place (`vspaceUnmapPerformAt`), which erases the address, so the
next search finds the next page.  No list, page record or copy of the table is
built.  Anything else takes the specification's pass over the pages left
(`mappingsBeneathFrom`).  Equal to it (`unmapBeneathLoop_eq`). -/
def unmapBeneathLoop (executingCore : Concurrency.CoreId) (asid : SeLe4n.ASID)
    (rootId : SeLe4n.ObjId) (level index : Nat) : Nat → SystemState → SystemState
  | 0, st => st
  | n + 1, st =>
    match st.getVSpaceRoot? rootId with
    | some root =>
      if h : Architecture.slotBeneathFrom root.mappings.slots level index 0 < root.mappings.slots.size then
        match root.mappings.slots[Architecture.slotBeneathFrom root.mappings.slots level index 0] with
        | some e =>
          if vspaceUnmapAdmittedAt st asid e.key rootId && rootMapsAt root e.key e.value.1 then
            unmapBeneathLoop executingCore asid rootId level index n
              (vspaceUnmapPerformAt executingCore asid (translationAddressOf e) rootId st)
          else
            unmapLivePagesState executingCore
              (Architecture.mappingsBeneathFrom asid level index (n + 1) root.mappings) st
        | none => st
      else st
    | none => st

/-- **The compiled pass is the specification's**: on the root at `rootId`, the
pass unmaps the pages read off its translations (`mappingsBeneathFrom`), one
at a time, as `unmapLivePagesState` does. -/
theorem unmapBeneathLoop_eq (ec : Concurrency.CoreId) (asid : SeLe4n.ASID) (rootId : SeLe4n.ObjId)
    (level index : Nat) :
    ∀ (n : Nat) (st : SystemState) (root : VSpaceRoot),
      st.objects[rootId]? = some (.vspaceRoot root) →
      unmapBeneathLoop ec asid rootId level index n st =
        unmapLivePagesState ec (Architecture.mappingsBeneathFrom asid level index n root.mappings) st
  | 0, _, _, _ => rfl
  | n + 1, st, root, hR => by
    have hGR : st.getVSpaceRoot? rootId = some root := by
      simp only [SystemState.getVSpaceRoot?, hR]
    unfold unmapBeneathLoop
    rw [hGR]
    dsimp only
    by_cases hj : Architecture.slotBeneathFrom root.mappings.slots level index 0 < root.mappings.slots.size
    · rw [dif_pos hj]
      cases hs : root.mappings.slots[Architecture.slotBeneathFrom root.mappings.slots level index 0] with
      | none =>
        have hL : Architecture.mappingsBeneathFrom asid level index (n + 1) root.mappings = [] := by
          rw [Architecture.mappingsBeneathFrom.eq_2, dif_pos hj]; simp only [hs]
        dsimp only
        rw [hL]; rfl
      | some e =>
        have hL : Architecture.mappingsBeneathFrom asid level index (n + 1) root.mappings =
            { asid := asid, vaddr := e.key, paddr := e.value.1 } ::
              Architecture.mappingsBeneathFrom asid level index n (root.mappings.erase e.key) := by
          rw [Architecture.mappingsBeneathFrom.eq_2, dif_pos hj]; simp only [hs]
        dsimp only
        rw [show translationAddressOf e = e.key from rfl]
        split
        · next hC =>
          simp only [Bool.and_eq_true] at hC
          obtain ⟨hA, hM⟩ := hC
          obtain ⟨hRes, hR'⟩ := unmapPageState_root_of_admitted (ec := ec) hR hA
          have hP : vspaceUnmapPerformAt ec asid e.key rootId st = unmapPageState ec asid e.key st := by
            have h1 := vspaceUnmapPageWithShootdownAndIcacheBroadcast_of_admitted ec asid e.key
              rootId st hA
            obtain ⟨-, hObj, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hRes
            have hE : (root.mappings[e.key]?).isSome := by
              have hA' := hA
              unfold vspaceUnmapAdmittedAt at hA'
              simp only [hGR, Bool.and_eq_true] at hA'
              exact hA'.1.1.2
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hE
            have hU : root.unmapPage e.key = some (rootWithoutMapping e.key root) := by
              unfold VSpaceRoot.unmapPage; rw [hv]; rfl
            rw [vspaceUnmap_eq_unmapPageState ec asid e.key st rootId root _ hRes hU] at h1
            simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h1
            exact h1.symm
          rw [hP, hL]
          unfold unmapLivePagesState
          rw [if_pos (mappedPageLive_of_rootMapsAt hRes hM)]
          exact unmapBeneathLoop_eq ec asid rootId level index n _ _ hR'
        · rw [hL]
    · rw [dif_neg hj]
      have hL : Architecture.mappingsBeneathFrom asid level index (n + 1) root.mappings = [] := by
        rw [Architecture.mappingsBeneathFrom.eq_2, dif_neg hj]
      rw [hL]; rfl

open SeLe4n.Kernel.RobinHood in
/-- **The detach leaves the root's translations as they were, in its slot**:
the root's store lands in place (`RHTable.findsInPlace`), and the parent
entry's write rewrites the root's top-level entry or stores a page table. -/
theorem detachTableAt_root (inst : PageTableInstall) (table : SeLe4n.ObjId) (st : SystemState)
    (root : VSpaceRoot) (hR : st.getVSpaceRoot? inst.root = some root)
    (hIn : st.objects.findsInPlace inst.root = true) :
    ∃ R, (detachTableAt inst.root inst.level inst.index table st).objects[inst.root]? =
      some (.vspaceRoot R) ∧ R.mappings = root.mappings := by
  rw [detachTableAt_eq inst table st root hR]
  generalize hX : Architecture.recordPhysicalWrites st
    (Architecture.detachWrites st root inst table) = X
  have hXo : X.objects = st.objects := by rw [← hX]; rfl
  have hXR : X.objects[inst.root]? = some (.vspaceRoot root) := by
    rw [hXo]; exact (SystemState.getVSpaceRoot?_eq_some_iff st inst.root root).1 hR
  let f := fun r : VSpaceRoot => r.withoutTablesBeneath inst table
  have hS : storeObjectState inst.root (.vspaceRoot (root.withoutTablesBeneath inst table)) X =
      X.storeVSpaceRootWith inst.root f := by
    unfold storeObjectState
    rw [SystemState.storeObject_vspaceRoot_eq_storeVSpaceRootWith hXR f]
  rw [hS]
  have hIn' : X.objects.findsInPlace inst.root = true := by rw [hXo]; exact hIn
  have hO1 := SystemState.storeVSpaceRootWith_objects hXR f
  have hS1 : (X.storeVSpaceRootWith inst.root f).objects[inst.root]? =
      some (.vspaceRoot (f root)) := by
    rw [hO1, RHTable_getElem?_eq_get?, RHTable.get?_insert_self_of_findsInPlace _ hIn']
  have hInStored : (X.storeVSpaceRootWith inst.root f).objects.findsInPlace inst.root = true := by
    rw [hO1, RHTable.findsInPlace_insert_of_findsInPlace inst.root _ hIn']; exact hIn'
  by_cases hL : inst.level ≤ 1
  · unfold Architecture.writeSlotEntryState
    rw [if_pos hL, SystemState.storeVSpaceRootWith_objects hS1, RHTable_getElem?_eq_get?,
      RHTable.get?_insert_self_of_findsInPlace _ hInStored]
    exact ⟨_, rfl, Architecture.mappings_withTopEntry _ _ _ _⟩
  · rw [Architecture.writeSlotEntryState_get?_of_not_table (by omega)
      (RHTable.noResizeDue_of_findsInPlace hInStored) (fun t h => by rw [hS1] at h; cases h)]
    exact ⟨_, hS1, rfl⟩

/-- **The finalisation of a deleted page-table capability, as compiled**: when
the table is installed, its root still holds the slot and the root's ASID binds
it, the table and every table beneath it leave the root in place
(`detachTableAt`).  With no mapping beneath it there is then nothing to unmap;
otherwise, while the root's translations keep a free slot and the root's slot is
found in place, the pages beneath are unmapped in place, one at a time, read off
the root's own translations (`unmapBeneathLoop`, its fuel and ASID read before
the detach), so no list, page record or copy of the table is built (WS-SX SX53.3
part 3.7.1).  Any other case takes the specification.  Equal to it
(`finaliseInstalledTableCells_eq`). -/
def finaliseInstalledTableCells (executingCore : Concurrency.CoreId) (tableId : SeLe4n.ObjId)
    (st : SystemState) : SystemState :=
  match st.getPageTable? tableId with
  | some p =>
    if p.installed then
      match st.getVSpaceRoot? p.installRoot with
      | some root =>
        if VSpaceRoot.slotHeldIn p.installLevel p.installIndex tableId root.tables &&
            Architecture.rootAsidLive st p.installRoot root then
          if !Architecture.mappingsIndexedFrom root.mappings.slots p.installLevel p.installIndex 0 then
            detachTableAt p.installRoot p.installLevel p.installIndex tableId st
          else if decide (root.mappings.size < root.mappings.capacity) &&
              st.objects.findsInPlace p.installRoot then
            unmapBeneathLoop executingCore root.asid p.installRoot p.installLevel p.installIndex
              root.mappings.size (detachTableAt p.installRoot p.installLevel p.installIndex tableId st)
          else finaliseDestroyedCapabilitiesState executingCore [tableId] [] st
        else finaliseDestroyedCapabilitiesState executingCore [tableId] [] st
      | none => finaliseDestroyedCapabilitiesState executingCore [tableId] [] st
    else finaliseDestroyedCapabilitiesState executingCore [tableId] [] st
  | none => finaliseDestroyedCapabilitiesState executingCore [tableId] [] st

theorem finaliseInstalledTableCells_eq (ec : Concurrency.CoreId) (tableId : SeLe4n.ObjId)
    (st : SystemState) :
    finaliseInstalledTableCells ec tableId st = finaliseDestroyedCapabilitiesState ec [tableId] [] st := by
  unfold finaliseInstalledTableCells
  cases hP : st.getPageTable? tableId with
  | none => rfl
  | some p =>
    dsimp only
    cases hI : p.installed with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      cases hR : st.getVSpaceRoot? p.installRoot with
      | none => rfl
      | some root =>
        dsimp only
        split
        · next hC =>
          simp only [Bool.and_eq_true] at hC
          obtain ⟨hHeld, hRL⟩ := hC
          let inst : PageTableInstall := ⟨p.installRoot, p.installLevel, p.installIndex⟩
          have hIn : p.installedIn = some inst := by
            simp [PageTableObject.installedIn, hI, inst]
          have hLive : Architecture.pageTableInstallLive st tableId = true := by
            rw [Architecture.pageTableInstallLive_eq_loop]
            unfold Architecture.pageTableInstallLiveLoop
            rw [hP]; dsimp only; rw [hIn]; dsimp only [inst]; rw [hR]; exact hHeld
          have hSpec : finaliseDestroyedCapabilitiesState ec [tableId] [] st =
              unmapLivePagesState ec (Architecture.pageTableMappingsBeneath root inst)
                (detachTableAt inst.root inst.level inst.index tableId st) := by
            unfold finaliseDestroyedCapabilitiesState
            have hO : pageTablesOrphaned [tableId] st = [(tableId, inst)] := by
              simp only [pageTablesOrphaned, List.foldl_cons, List.foldl_nil, List.any_nil,
                Bool.false_eq_true, ↓reduceIte, hP, hIn, hLive]
            rw [hO]
            simp only [orphanedTableMappings, List.flatMap_cons, List.flatMap_nil, List.nil_append,
              List.append_nil, detachPageTablesState]
            rw [show st.getVSpaceRoot? inst.root = some root from hR]
            dsimp only
            rw [if_pos (show Architecture.rootAsidLive st inst.root root = true from hRL)]
            unfold detachedRoot
            rw [if_pos (show Architecture.rootAsidLive st inst.root root = true from hRL)]
            rw [detachTableAt_eq inst tableId st root hR]
          rw [hSpec]
          split
          · next hMap =>
            simp only [Bool.not_eq_true'] at hMap
            rw [pageTableMappingsBeneath_nil root inst hMap]
            rfl
          · split
            · next hC2 =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hC2
              obtain ⟨hCap, hFind⟩ := hC2
              obtain ⟨R, hRD, hRM⟩ := detachTableAt_root inst tableId st root hR hFind
              rw [unmapBeneathLoop_eq ec root.asid p.installRoot p.installLevel p.installIndex
                root.mappings.size _ R hRD, hRM]
              unfold Architecture.pageTableMappingsBeneath
              rw [if_pos hCap]
            · rfl
        · rfl

/-- WS-ZA ZA5.4: **`cspaceDeleteTeardownAt` for a page table's capability**, on
the slot's words: the capability names the table and records no page.  When it
is the table's final capability (`SystemState.capIsFinal`, read from the slot's
four derivation links before the delete), the slot is emptied and the table is
taken out of its root only if it is still installed there after the delete
(`pageTablesOrphaned`); a capability that is not final, or a table installed
nowhere, leaves nothing to finalise.  Then the table is retired if the
capability was its last (`retireFinalisedObject`, whose finalisation does nothing
to a page table).  No list or slot address is
built.  Any other capability takes `cspaceDeleteTeardownAtFrame`
(`cspaceDeleteTeardownAt_eq_table`). -/
@[noinline] def cspaceDeleteTeardownAtTable (executingCore : Concurrency.CoreId)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  match st.slotCapAt ⟨cnode, slot⟩ with
  | some cap =>
    match cap.target with
    | .object tableId =>
      match st.getPageTable? tableId with
      | some _ =>
        let target := slotRetireTarget st cnode slot
        let recorder := recorderFor st target cnode slot
        retireFinalisedObject executingCore target recorder
          (if st.capIsFinal cnode slot then
            let st1 := cspaceDeletePerformAt cnode slot st
            if Architecture.pageTableInstallLive st1 tableId then
              finaliseInstalledTableCells executingCore tableId st1
            else st1
          else cspaceDeletePerformAt cnode slot st)
      | none => cspaceDeleteTeardownAtFrame executingCore cnode slot st
    | _ => cspaceDeleteTeardownAtFrame executingCore cnode slot st
  | none => cspaceDeleteTeardownAtFrame executingCore cnode slot st

@[csimp] theorem cspaceDeleteTeardownAt_eq_table :
    @cspaceDeleteTeardownAt = @cspaceDeleteTeardownAtTable := by
  funext ec cnode slot st
  unfold cspaceDeleteTeardownAtTable
  simp only [finaliseInstalledTableCells_eq]
  rw [← cspaceDeleteTeardownAt_eq_frame]
  cases hL : st.slotCapAt ⟨cnode, slot⟩ with
  | none => rfl
  | some cap =>
    dsimp only
    cases hT : cap.target with
    | cnodeSlotWord _ => rfl
    | replyCap _ => rfl
    | auditTrail _ => rfl
    | schedControl _ => rfl
    | irqControl _ => rfl
    | asidControl _ => rfl
    | asidPool _ => rfl
    | serviceRegistry _ => rfl
    | irqHandler _ => rfl
    | object tableId =>
      dsimp only
      cases hPT : st.getPageTable? tableId with
      | none => rfl
      | some p =>
        dsimp only
        have hF : st.getFrame? tableId = none := by
          unfold SystemState.getPageTable? at hPT
          unfold SystemState.getFrame?
          cases hO : st.objects[tableId]? with
          | none => rfl
          | some o => rw [hO] at hPT; cases o <;> simp_all
        have hPages : slotMappedPages st ⟨cnode, slot⟩ = [] := by
          cases hM : cap.mapping <;> simp [slotMappedPages, hL, capabilityMappedPage, hM, hT, hF]
        unfold cspaceDeleteTeardownAt
        dsimp only
        rw [hPages]
        simp only [cspaceDeletePerformAt]
        congr 1
        cases hFin : st.capIsFinal cnode slot with
        | false =>
          have hNamed : slotPageTables st ⟨cnode, slot⟩ = [] := by
            simp [slotPageTables, hL, capabilityPageTable, hT, hPT, hFin]
          rw [hNamed]
          simp only [Bool.false_eq_true, ↓reduceIte, finaliseDestroyedCapabilitiesState,
            pageTablesOrphaned, List.foldl_nil, orphanedTableMappings, List.flatMap_nil,
            List.append_nil, detachPageTablesState, unmapLivePagesState]
        | true =>
        have hNamed : slotPageTables st ⟨cnode, slot⟩ = [tableId] := by
          simp [slotPageTables, hL, capabilityPageTable, hT, hPT, hFin]
        rw [hNamed]
        simp only [↓reduceIte]
        split
        · rfl
        · next hLive =>
          unfold finaliseDestroyedCapabilitiesState
          have hO : pageTablesOrphaned [tableId] (cspaceDeletePerform ⟨cnode, slot⟩ st) = [] := by
            simp only [pageTablesOrphaned, List.foldl_cons, List.foldl_nil, List.any_nil,
              Bool.false_eq_true, ↓reduceIte]
            split
            · split
              · simp [hLive]
              · rfl
            · rfl
          simp only [hO, orphanedTableMappings, List.flatMap_nil, List.append_nil,
            detachPageTablesState, unmapLivePagesState]

/-- WS-ZA ZA5.3 part 7: **an admitted finalising delete's writes**, on slot
`slot` of `cnode`: a capability that finalises nothing (`cspaceDeleteAdmitted`)
is the slot emptied and spliced out (`cspaceDeletePerformAt`) alone; otherwise
the out-of-line teardown (`cspaceDeleteTeardownAt`).  Inline, so the plain
delete's branch is the dispatcher's own check and a call of
`cspaceDeletePerformAt`, as before the teardown joined it. -/
@[inline] def cspaceDeleteFinalisingPerformAt (executingCore : Concurrency.CoreId)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  if cspaceDeleteAdmitted ⟨cnode, slot⟩ st then cspaceDeletePerformAt cnode slot st
  else cspaceDeleteTeardownAt executingCore cnode slot st

/-- The delete, when its address names an object that holds slots, is the slot
emptied and spliced out. -/
theorem cspaceDeleteSlot_of_slotHolder {addr : CSpaceAddr} {st : SystemState}
    (h : cspaceDeleteFinalisingAdmitted addr st = true) :
    cspaceDeleteSlot addr st = .ok ((), cspaceDeletePerform addr st) := by
  unfold cspaceDeleteFinalisingAdmitted SystemState.getObject? at h
  cases hO : st.objects[addr.cnode]? with
  | none => rw [hO] at h; cases h
  | some o =>
    rw [hO] at h
    unfold cspaceDeleteSlot cspaceDeletePerform
    rw [cspaceDeleteSlotCore_eq_slotCleared hO h]

/-- WS-ZA ZA5.3 part 7: **an admitted finalising delete is its writes**, whatever
its capability names. -/
theorem cspaceDeleteSlotFinalising_of_slotHolder {ec : Concurrency.CoreId} {cnode : SeLe4n.ObjId}
    {slot : SeLe4n.Slot} {st : SystemState}
    (h : cspaceDeleteFinalisingAdmitted ⟨cnode, slot⟩ st = true) :
    cspaceDeleteSlotFinalising ec ⟨cnode, slot⟩ st =
      .ok ((), cspaceDeleteFinalisingPerformAt ec cnode slot st) := by
  unfold cspaceDeleteFinalisingPerformAt cspaceDeletePerformAt
  split
  · next hA => exact cspaceDeleteSlotFinalising_of_admitted hA
  · unfold cspaceDeleteSlotFinalising cspaceDeleteThenFinalise cspaceDeleteTeardownAt
    rw [cspaceDeleteSlot_of_slotHolder h]
    dsimp only
    rw [finaliseDestroyedCapabilities_eq_ok_state]
    rfl

-- ============================================================================
-- §4  The finalising revocation
-- ============================================================================

/-- A step that keeps every address-space root it leaves, and every ASID's
binding, shrinks the roots. -/
theorem vspaceRootsShrink_of_roots {st st' : SystemState}
    (h : ∀ (oid : SeLe4n.ObjId) (r : VSpaceRoot),
      st'.objects[oid]? = some (KernelObject.vspaceRoot r) →
        st.objects[oid]? = some (KernelObject.vspaceRoot r))
    (hA : st'.asidLookup = st.asidLookup) :
    vspaceRootsShrink st st' :=
  fun oid r' h' => ⟨r', h oid r' h', rfl, fun _ _ hm => hm, fun _ _ he => he, fun _ hs => hs,
    fun hb => by rwa [hA] at hb⟩

/-- **The core delete keeps every address-space root**: it writes a CNode where
a CNode stands. -/
theorem cspaceDeleteSlotCore_shrinks {addr : CSpaceAddr} {st st' : SystemState}
    (hObjInv : st.objects.invExt) (hC : cspaceDeleteSlotCore addr st = .ok ((), st')) :
    vspaceRootsShrink st st' := by
  obtain ⟨o, hO, hH, hS⟩ := cspaceDeleteSlotCore_ok hC
  refine vspaceRootsShrink_of_roots (fun oid r hR => ?_)
    (storeObject_asidLookup hS hObjInv
      (SystemState.asidPoolAt?_of_kind hO (by
        cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.objectType]))
      (by cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap,
        KernelObject.objectType]))
  by_cases hK : oid = addr.cnode
  · subst hK
    rw [storeObject_objects_eq st _ _ _ hObjInv hS] at hR
    cases o <;> simp_all [KernelObject.holdsSlots, KernelObject.removeSlotCap]
  · rwa [storeObject_objects_ne st _ _ oid _ hK hObjInv hS] at hR

/-- **The delete keeps every address-space root**: the core delete, then a write
of derivation links. -/
theorem cspaceDeleteSlot_shrinks {addr : CSpaceAddr} {st st' : SystemState}
    (hW : teardownWellFormed st) (h : cspaceDeleteSlot addr st = .ok ((), st')) :
    vspaceRootsShrink st st' := by
  obtain ⟨stC, hC, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' h
  have hWC := cspaceDeleteSlotCore_preserves_teardownWellFormed hW hC
  have hR := (spliceDeletedCdtNode_reach stC addr).agree hWC.1
  exact (cspaceDeleteSlotCore_shrinks hW.1 hC).trans
    (vspaceRootsShrink_of_roots (fun oid r h => (vspaceRoot_iff_of_agree hR oid r).1 h)
      (SystemState.asidLookup_congr ((spliceDeletedCdtNode_reach stC addr).asidPoolView hWC.1)))

/-- **The finalisation only shrinks roots**: the table detach, then the unmap
pass. -/
theorem finaliseDestroyedCapabilities_shrinks (ec : Concurrency.CoreId)
    (named : List SeLe4n.ObjId) (pages : List MappedPage) (st st' : SystemState)
    (hW : teardownWellFormed st)
    (h : finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    vspaceRootsShrink st st' := by
  rw [finaliseDestroyedCapabilities_eq_ok_state] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  subst h
  obtain ⟨hW1, hS1, -⟩ := detachPageTablesState_wellFormed (pageTablesOrphaned named st) st hW
  exact hS1.trans (unmapLivePagesState_clears ec _ _ hW1).2.1

/-- **The finalising delete only shrinks roots.** -/
theorem cspaceDeleteSlotFinalising_shrinks (ec : Concurrency.CoreId) {addr : CSpaceAddr}
    {st st' : SystemState} (hW : teardownWellFormed st)
    (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) : vspaceRootsShrink st st' := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' h
  have hW1 := cspaceDeleteSlot_preserves_teardownWellFormed hW hD
  exact ((cspaceDeleteSlot_shrinks hW hD).trans
    (finaliseDestroyedCapabilities_shrinks ec _ _ st1 st2 hW1 hF)).trans
    (retireFinalisedObject_preserves_teardownWellFormed ec _ _ st2
      (finaliseDestroyedCapabilities_ok_wellFormed ec _ _ _ st2 hW1 hF)).2

/-- **A run of finalising deletes and finalisations**, one after another: what
seL4's `cteRevoke` and `cteDelete`'s zombie loop are made of.  A finalisation
step is the finalisation of a thread the zombie loop reaches before it deletes
the thread's space slots (`deleteLoopK`, inside a pass). -/
inductive FinalisingDeleteChain (ec : Concurrency.CoreId) : SystemState → SystemState → Prop
  | refl (st : SystemState) : FinalisingDeleteChain ec st st
  | step {s1 s2 s3 : SystemState} (c : CSpaceAddr)
      (hD : cspaceDeleteSlotFinalising ec c s1 = .ok ((), s2))
      (hRest : FinalisingDeleteChain ec s2 s3) : FinalisingDeleteChain ec s1 s3
  | finalise {s1 s3 : SystemState} (target : Nat)
      (hRest : FinalisingDeleteChain ec (finaliseFinalObject target s1) s3) :
      FinalisingDeleteChain ec s1 s3

/-- **A chain keeps whatever every finalising delete and every finalisation
keeps.** -/
theorem FinalisingDeleteChain.closed {ec : Concurrency.CoreId} (Q : SystemState → Prop)
    (hStep : ∀ (c : CSpaceAddr) (s s' : SystemState), Q s →
      cspaceDeleteSlotFinalising ec c s = .ok ((), s') → Q s')
    (hFin : ∀ (target : Nat) (s : SystemState), Q s → Q (finaliseFinalObject target s)) :
    ∀ {st st' : SystemState}, FinalisingDeleteChain ec st st' → Q st → Q st'
  | _, _, .refl _, h => h
  | _, _, .step c hD hRest, h =>
    FinalisingDeleteChain.closed Q hStep hFin hRest (hStep c _ _ h hD)
  | _, _, .finalise d hRest, h => FinalisingDeleteChain.closed Q hStep hFin hRest (hFin d _ h)

/-- **Two chains run one after the other are a chain.** -/
theorem FinalisingDeleteChain.trans {ec : Concurrency.CoreId} :
    ∀ {s1 s2 s3 : SystemState}, FinalisingDeleteChain ec s1 s2 → FinalisingDeleteChain ec s2 s3 →
      FinalisingDeleteChain ec s1 s3
  | _, _, _, .refl _, h => h
  | _, _, _, .step c hD hRest, h => .step c hD (hRest.trans h)
  | _, _, _, .finalise d hRest, h => .finalise d (hRest.trans h)

/-- **A chain keeps the teardown's state well formed and only shrinks roots.** -/
theorem FinalisingDeleteChain.wellFormed {ec : Concurrency.CoreId} :
    ∀ {st st' : SystemState}, FinalisingDeleteChain ec st st' → teardownWellFormed st →
      teardownWellFormed st' ∧ vspaceRootsShrink st st'
  | _, _, .refl st, hW => ⟨hW, vspaceRootsShrink.refl st⟩
  | _, _, .step _ hD hRest, hW =>
    have hW1 := cspaceDeleteSlotFinalising_preserves_teardownWellFormed ec hW hD
    have hR := FinalisingDeleteChain.wellFormed hRest hW1
    ⟨hR.1, (cspaceDeleteSlotFinalising_shrinks ec hW hD).trans hR.2⟩
  | _, _, .finalise d hRest, hW =>
    have hF := finaliseFinalObject_preserves_teardownWellFormed d _ hW
    have hR := FinalisingDeleteChain.wellFormed hRest hF.1
    ⟨hR.1, hF.2.trans hR.2⟩

/-- **No page a chain's delete destroyed survives the chain.**  The delete
leaves the page its capability recorded not live
(`cspaceDeleteSlotFinalising_ok_unmapped`), and every later delete only shrinks
roots, so no later step brings it back (`mappedPageLive_false_of_shrink`). -/
theorem FinalisingDeleteChain.unmapped {ec : Concurrency.CoreId} {s s2 st' : SystemState}
    {c : CSpaceAddr} (hW : teardownWellFormed s)
    (hD : cspaceDeleteSlotFinalising ec c s = .ok ((), s2))
    (hRest : FinalisingDeleteChain ec s2 st')
    (cap : Capability) (hCap : s.slotCapAt c = some cap)
    (p : MappedPage) (hP : capabilityMappedPage s cap = some p) :
    mappedPageLive st' p = false := by
  have hW2 := cspaceDeleteSlotFinalising_preserves_teardownWellFormed ec hW hD
  exact mappedPageLive_false_of_shrink hW2 (hRest.wellFormed hW2).2
    (cspaceDeleteSlotFinalising_ok_unmapped ec c s s2 hW hD cap hCap p hP)

-- ============================================================================
-- §4a  The zombie loop: the final delete of an object that holds capabilities
-- ============================================================================

/-- **The slot of `o` a final delete empties next**, as a code (`k + 1` for slot
`k`, `0` when `o` holds no capability past `skip`), passing over the slot whose
code is `skip` (`0` passes over none): a CNode's most recently filled occupied
slot, the head of its occupancy links (`CNode.occHead`), or the one linked after
it when the head is `skip`; a thread's CSpace root slot, then its VSpace root
slot.  The one place the order is chosen: seL4's zombie empties a CNode from its
highest slot down, and this loop empties the most recently filled first, the
order the occupancy links give without a scan (decided by Adam on the ZA5.4
thread, card, 2026-10-25: "list order"). -/
@[inline] def zombieNextSlot (o : KernelObject) (skip : Nat) : Nat :=
  match o with
  | .cnode cn =>
    if skip != 0 && cn.occHead == skip then SlotOccupancy.nextWord cn.occ (cn.occHead - 1)
    else cn.occHead
  | .tcb t =>
    if t.spaceCells[0].isSome && skip != 1 then 1
    else if t.spaceCells[1].isSome && skip != 2 then 2
    else if t.spaceCells[2].isSome && skip != 3 then 3
    else if t.spaceCells[3].isSome && skip != 4 then 4 else 0
  | _ => 0

/-- **Whether a thread the loop reaches is finalised**: its own record quiescent
but for its space slots (`threadLinksQuiescent`) and held by no core, so its
space slots are what is left to delete. -/
@[inline] def zombieThreadFinalised (st : SystemState) (t : TCB) : Bool :=
  threadLinksQuiescent t && !threadHeldOnSomeCore st t.tid

/-- The code of the loop's own slot, `rootSlot` of `root`, inside the object
`x`: passed over when the loop empties `x`. -/
@[inline] def zombieSkip (root : SeLe4n.ObjId) (rootSlot : SeLe4n.Slot) (x : SeLe4n.ObjId) : Nat :=
  if x == root then rootSlot.toNat + 1 else 0

/-- **What the zombie loop does at slot `slot` of `cnode`**, as a code: `0`, the
slot is a leaf, emptied by one finalising delete (its capability is not final,
or what it names holds no capability); `1`, its final capability names a thread
not yet finalised, which is finalised first; `k + 2`, its final capability names
an object holding a capability in slot `k` (`zombieNextSlot`), visited next.
The loop's own slot (`rootSlot` of `root`) is passed over. -/
@[inline] def zombieSlotClass (st : SystemState) (root : SeLe4n.ObjId) (rootSlot : SeLe4n.Slot)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) : Nat :=
  let d := slotRetireTarget st cnode slot
  if d = 0 then 0
  else
    let x := SeLe4n.ObjId.ofNat (d - 1)
    match st.getObject? x with
    | some o =>
      let k := zombieNextSlot o (zombieSkip root rootSlot x)
      if k = 0 then 0
      else
        match o with
        | .tcb t => if zombieThreadFinalised st t then k + 1 else 1
        | _ => k + 1
    | none => 0

/-- **One finalising delete of slot `slot` of `cnode`**, when an object holding
slots stands there (`cspaceDeleteFinalisingAdmitted`); nothing otherwise. -/
@[inline] def zombieDeleteSlot (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  if cspaceDeleteFinalisingAdmitted ⟨cnode, slot⟩ st then
    cspaceDeleteFinalisingPerformAt executingCore cnode slot st
  else st

/-- **How many slots of the object at `x` the loop may empty while it stands
there**: a CNode's slot count, a thread's three. -/
@[inline] def zombieObjectSlots (st : SystemState) (x : SeLe4n.ObjId) : Nat :=
  match st.getObject? x with
  | some (.cnode cn) => cn.cells.size
  | some (.tcb _) => 4
  | _ => 0

/-- **The way down's bound**: one more than the store holds.  A pass goes down
only through a final capability, so it never visits an object twice, and the
bound never binds on a state the capability invariants hold in
(`deleteLoopK_depth_never_binds`): the branch that deletes a slot at the bound
never runs there. -/
@[inline] def zombieDepth (st : SystemState) : Nat := st.objects.size + 1

-- ============================================================================
-- §5a  seL4's preemption points: the delete loop as one tail-recursive loop
-- ============================================================================

/-- WS-SX SX53.3 part 2: **seL4's `CONFIG_MAX_NUM_WORK_UNITS_PER_PREEMPTION`**:
the units a delete call runs before it stops and restarts (D91: whether or not
an interrupt is pending). -/
noncomputable def deleteWorkUnitLimit : Nat := 100

theorem deleteWorkUnitLimit_eq : deleteWorkUnitLimit = 100 := rfl

/-- WS-SX SX53.3 part 2: **the ledger entries the delete loop keeps free for
its next unit**: a call stops before a unit when fewer remain below
`Architecture.ledgerCapacity`. -/
noncomputable def deleteUnitLedgerMargin : Nat := 512

theorem deleteUnitLedgerMargin_eq : deleteUnitLedgerMargin = 512 := rfl

/-- WS-SX SX53.3 part 2: **the compiled decision of `deleteWorkUnitLimit ≤
units`**: against the literal (`deleteWorkUnitLimit_eq`), so compiled code holds
no module-level constant for the limit; `deleteWorkUnitLimit` is the one owner.
Its priority puts it ahead of `Nat.decLe` wherever the limit is compared. -/
@[inline] instance (priority := high) decLeDeleteWorkUnitLimit (units : Nat) :
    Decidable (deleteWorkUnitLimit ≤ units) :=
  decidable_of_iff (100 ≤ units) (by rw [deleteWorkUnitLimit_eq])

/-- WS-SX SX53.3 part 2: **the compiled decision of the ledger check**
`ledgerCapacity < n + deleteUnitLedgerMargin`, against the literals
(`ledgerCapacity_eq`, `deleteUnitLedgerMargin_eq`), as
`decLeDeleteWorkUnitLimit`; part 3.7.1: the capacity is the one the ledger is
provisioned with at boot (`Architecture.ledgerCapacity`). -/
@[inline] instance (priority := high) decLtLedgerCapacity (n : Nat) :
    Decidable (Architecture.ledgerCapacity < n + deleteUnitLedgerMargin) :=
  decidable_of_iff (1024 < n + 512)
    (by rw [Architecture.ledgerCapacity_eq, deleteUnitLedgerMargin_eq])

/-- WS-SX SX53.3 part 2: **whether the delete loop stops after a unit**: the
call has run `deleteWorkUnitLimit` units, or the next could overrun the
per-call ledger, the buffer provisioned at boot (D91: no interrupt is read). -/
@[inline] def deletePreemptAfter (units : Nat) (st : SystemState) : Bool :=
  deleteWorkUnitLimit ≤ units ||
    Architecture.ledgerCapacity < st.physicalWrites.baseCount st.physicalWritesDrained +
      deleteUnitLedgerMargin

/-- WS-SX SX53.3 part 3.7.1: **a unit the delete loop goes on to has the
margin's room in the provisioned ledger**: when the loop does not stop after a
unit, the entries owed plus `deleteUnitLedgerMargin` fit in
`ledgerCapacity`. -/
theorem deletePreemptAfter_false_room {units : Nat} {st : SystemState}
    (h : deletePreemptAfter units st = false) :
    st.physicalWrites.baseCount st.physicalWritesDrained + deleteUnitLedgerMargin ≤
      Architecture.ledgerCapacity := by
  unfold deletePreemptAfter at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  exact Nat.le_of_not_lt h.2

/-- WS-SX SX53.3 part 2: **the rank of a phase of the delete loop**: each move
between phases that runs no unit goes to a lower rank. -/
@[inline] def deletePhaseRank (ph : Nat) : Nat := if ph ≤ 3 then ph else 3

/-- WS-SX SX53.3 part 2: **whether a delete loop has reached its goal**: a
revocation's source has no child left, a delete's slot (`zc`, `zs`, which a
delete never moves) is empty. -/
@[inline] def deleteGoalReached (revoking : Bool) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot) (st : SystemState) : Bool :=
  if revoking then st.slotLinkNodeWord src srcSlot .firstChild = 0
  else (st.slotCapAt ⟨zc, zs⟩).isNone

/-- WS-SX SX53.3 part 2: **the delete loop's preemption point**: the loop stops
only while work remains, as seL4 checks for preemption only then; a run whose
last unit reached the goal answers that it finished, not a restart. -/
@[inline] def deletePreemptionExit {α : Type} (done stopped : SystemState → α) (revoking : Bool)
    (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot)
    (st : SystemState) : α :=
  if deleteGoalReached revoking src srcSlot zc zs st then done st else stopped st

/-- WS-SX SX53.3 part 2: **seL4's `cteRevoke` and `cteDelete`, with their
preemption points, as one tail-recursive loop.**  The phase `ph` says where the
loop stands: `3`, the revocation's head, reading the source's first child
(`src`, `srcSlot`; only when `revoking`); `2`, a zombie pass's head, at the slot
being deleted (`zc`, `zs`); `1`, inside a pass, at slot `slot` of `cnode` with
class `cls`, `depth` and `budget` bounding the way down (`zombieDepth`) and the
slots emptied where it stands (`zombieObjectSlots`); `0`, the slot's own final
delete.  A pass empties the object it stands on one leaf at a time, finalising a
thread first (seL4's `finaliseCap` before its Zombie's slots are emptied), and
goes down whenever it meets an object holding capabilities (`zombieSlotClass`,
`zombieNextSlot`).  A unit
is one write step: a child's plain delete, a leaf's delete, a finalisation or a
slot's final delete.  After each the loop stops, its writes committed, when the
call has run `deleteWorkUnitLimit` units or the ledger is short
(`deletePreemptAfter`), as seL4's `preemptionPoint` returns
`EXCEPTION_PREEMPTED` (D91, D92), unless the unit reached the goal
(`deletePreemptionExit`): seL4 checks for preemption only while work remains.  The count is the loop's own, from `0` at each
call, and no fuel bounds the loop: every move runs a unit or goes to a lower
phase, so the count bounds it.  A revoked child whose slot is empty by its
final delete has left the source's children (its passes deleted its slot), so
the loop goes back to the revocation's head, counting the move as a unit; only a
child the source still names with its slot empty, which no state the capability
invariants hold in has, is the loop's illegal exit.  A slot already empty at its
final delete is not deleted again: a delete's goal is reached, and a revoked
child has left the tree. -/
@[specialize] def deleteLoopK {α : Type} (done stopped illegal : SystemState → α) (ec : Concurrency.CoreId) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (revoking : Bool) (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot) (units ph depth budget : Nat)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (cls : Nat) (st : SystemState) : α :=
  if _hU : deleteWorkUnitLimit ≤ units then deletePreemptionExit done stopped revoking src srcSlot zc zs st
  else
  match ph with
  | 3 =>
    if revoking then
      let fc := st.slotLinkNodeWord src srcSlot .firstChild
      if fc = 0 then done st
      else
        let cc := SeLe4n.ObjId.ofNat (fc - 1)
        let cs := SeLe4n.Slot.ofNat (st.slotLinkSlotWord src srcSlot .firstChild - 1)
        if cspaceDeleteAdmitted ⟨cc, cs⟩ st then
          let st1 := cspaceDeletePerformAt cc cs st
          if deletePreemptAfter (units + 1) st1 then deletePreemptionExit done stopped revoking src srcSlot zc zs st1
          else deleteLoopK done stopped illegal ec src srcSlot revoking zc zs (units + 1) 3 0 0 cnode slot 0 st1
        else deleteLoopK done stopped illegal ec src srcSlot revoking cc cs units 2 0 0 cc cs 0 st
    else done st
  | 2 =>
    let c := zombieSlotClass st zc zs zc zs
    if c = 0 then deleteLoopK done stopped illegal ec src srcSlot revoking zc zs units 0 0 0 zc zs 0 st
    else
      deleteLoopK done stopped illegal ec src srcSlot revoking zc zs units 1 (zombieDepth st)
        (zombieObjectSlots st (SeLe4n.ObjId.ofNat (slotRetireTarget st zc zs - 1))) zc zs c st
  | 1 =>
    match depth, budget with
    | 0, _ =>
      if cspaceDeleteFinalisingAdmitted ⟨cnode, slot⟩ st then
        let st1 := zombieDeleteSlot ec cnode slot st
        if deletePreemptAfter (units + 1) st1 then deletePreemptionExit done stopped revoking src srcSlot zc zs st1
        else deleteLoopK done stopped illegal ec src srcSlot revoking zc zs (units + 1) 2 0 0 zc zs 0 st1
      else illegal st
    | _ + 1, 0 =>
      if deletePreemptAfter (units + 1) st then deletePreemptionExit done stopped revoking src srcSlot zc zs st
      else deleteLoopK done stopped illegal ec src srcSlot revoking zc zs (units + 1) 2 0 0 zc zs 0 st
    | d + 1, b + 1 =>
      if cls = 0 then
        if deletePreemptAfter (units + 1) st then deletePreemptionExit done stopped revoking src srcSlot zc zs st
        else deleteLoopK done stopped illegal ec src srcSlot revoking zc zs (units + 1) 2 0 0 zc zs 0 st
      else
        let st1 := if cls = 1 then finaliseFinalObject (slotRetireTarget st cnode slot) st else st
        let c1 := if cls = 1 then zombieSlotClass st1 zc zs cnode slot else cls
        if c1 < 2 then
          if cspaceDeleteFinalisingAdmitted ⟨cnode, slot⟩ st1 then
            let st2 := zombieDeleteSlot ec cnode slot st1
            if deletePreemptAfter (units + 1) st2 then deletePreemptionExit done stopped revoking src srcSlot zc zs st2
            else deleteLoopK done stopped illegal ec src srcSlot revoking zc zs (units + 1) 2 0 0 zc zs 0 st2
          else illegal st1
        else
          let x := SeLe4n.ObjId.ofNat (slotRetireTarget st1 cnode slot - 1)
          let s := SeLe4n.Slot.ofNat (c1 - 2)
          let j := zombieSlotClass st1 zc zs x s
          if j = 0 then
            if cspaceDeleteFinalisingAdmitted ⟨x, s⟩ st1 = false then illegal st1 else
            let st2 := zombieDeleteSlot ec x s st1
            if deletePreemptAfter (units + 1) st2 then deletePreemptionExit done stopped revoking src srcSlot zc zs st2
            else
              let c2 := zombieSlotClass st2 zc zs cnode slot
              if c2 = 0 then deleteLoopK done stopped illegal ec src srcSlot revoking zc zs (units + 1) 2 0 0 zc zs 0 st2
              else deleteLoopK done stopped illegal ec src srcSlot revoking zc zs (units + 1) 1 (d + 1) b cnode slot c2 st2
          else if cls = 1 then
            if deletePreemptAfter (units + 1) st1 then deletePreemptionExit done stopped revoking src srcSlot zc zs st1
            else
              deleteLoopK done stopped illegal ec src srcSlot revoking zc zs (units + 1) 1 d
                (zombieObjectSlots st1 (SeLe4n.ObjId.ofNat (slotRetireTarget st1 x s - 1))) x s j st1
          else
            deleteLoopK done stopped illegal ec src srcSlot revoking zc zs units 1 d
              (zombieObjectSlots st1 (SeLe4n.ObjId.ofNat (slotRetireTarget st1 x s - 1))) x s j st1
  | _ =>
    if (st.slotCapAt ⟨zc, zs⟩).isSome then
      let st1 := zombieDeleteSlot ec zc zs st
      if deletePreemptAfter (units + 1) st1 then deletePreemptionExit done stopped revoking src srcSlot zc zs st1
      else deleteLoopK done stopped illegal ec src srcSlot revoking zc zs (units + 1) 3 0 0 cnode slot 0 st1
    else if revoking then
      let fc := st.slotLinkNodeWord src srcSlot .firstChild
      if fc ≠ 0 ∧ SeLe4n.ObjId.ofNat (fc - 1) = zc ∧
          SeLe4n.Slot.ofNat (st.slotLinkSlotWord src srcSlot .firstChild - 1) = zs then illegal st
      else if deletePreemptAfter (units + 1) st then deletePreemptionExit done stopped revoking src srcSlot zc zs st
      else deleteLoopK done stopped illegal ec src srcSlot revoking zc zs (units + 1) 3 0 0 cnode slot 0 st
    else done st
  termination_by (deleteWorkUnitLimit - units, deletePhaseRank ph, depth, budget)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; simp [deletePhaseRank]; done)

/-- WS-SX SX53.3 part 2: **the state the delete loop leaves**, at whichever
exit. -/
noncomputable def deleteLoop (ec : Concurrency.CoreId) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (revoking : Bool) (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot) (units ph depth budget : Nat)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (cls : Nat) (st : SystemState) : SystemState :=
  deleteLoopK id id id ec src srcSlot revoking zc zs units ph depth budget cnode slot cls st

/-- WS-SX SX53.3 part 2: **whether the delete loop stops before its goal**:
`true` when the run ends at a preemption point (its unit count, or the ledger's
margin, `deletePreemptAfter`).  It states which of the loop's exits a run takes,
the loop at fixed exits. -/
noncomputable def deleteLoopStops (ec : Concurrency.CoreId) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (revoking : Bool) (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot) (units ph depth budget : Nat)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (cls : Nat) (st : SystemState) : Bool :=
  deleteLoopK (fun _ => false) (fun _ => true) (fun _ => false) ec src srcSlot revoking zc zs units
    ph depth budget cnode slot cls st

/-- WS-SX SX53.3 part 2: **whether the delete loop meets a unit it cannot
run**: `true` when the run ends where its next delete is not admitted and a
restart would not progress. -/
noncomputable def deleteLoopIllegal (ec : Concurrency.CoreId) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (revoking : Bool) (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot) (units ph depth budget : Nat)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (cls : Nat) (st : SystemState) : Bool :=
  deleteLoopK (fun _ => false) (fun _ => false) (fun _ => true) ec src srcSlot revoking zc zs units
    ph depth budget cnode slot cls st

/-- The preemption point between two equal exits is that exit. -/
theorem deletePreemptionExit_same {α : Type} (k : SystemState → α) (revoking : Bool)
    (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot)
    (st : SystemState) :
    deletePreemptionExit k k revoking src srcSlot zc zs st = k st := by
  unfold deletePreemptionExit; split <;> rfl

/-- **A preemption point answers its goal exit only at the goal**: whatever the
goal's test implies of the state, the point's done exit gets. -/
theorem deletePreemptionExit_of {done stopped : SystemState → Prop} {revoking : Bool}
    {src : SeLe4n.ObjId} {srcSlot : SeLe4n.Slot} {zc : SeLe4n.ObjId} {zs : SeLe4n.Slot}
    {st : SystemState} (hD : deleteGoalReached revoking src srcSlot zc zs st = true → done st)
    (hS : stopped st) : deletePreemptionExit done stopped revoking src srcSlot zc zs st := by
  unfold deletePreemptionExit
  split
  · next h => exact hD h
  · exact hS

/-- WS-SX SX53.3 part 2: **the loop's answer through a map is the loop with
the map on each exit**: whatever is made of the state the loop leaves, the loop
can make at that exit. -/
theorem deleteLoopK_map {α β : Type} (f : α → β) (done stopped illegal : SystemState → α)
    (ec : Concurrency.CoreId) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (revoking : Bool)
    (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot) (units ph depth budget : Nat) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (cls : Nat) (st : SystemState) :
    f (deleteLoopK done stopped illegal ec src srcSlot revoking zc zs units ph depth budget cnode
        slot cls st) =
      deleteLoopK (f ∘ done) (f ∘ stopped) (f ∘ illegal) ec src srcSlot revoking zc zs units ph
        depth budget cnode slot cls st := by
  fun_induction deleteLoopK done stopped illegal ec src srcSlot revoking zc zs units ph depth budget
    cnode slot cls st
  all_goals conv => rhs; rw [deleteLoopK.eq_def]
  all_goals try subst_vars
  all_goals try simp (config := { zetaDelta := true }) only [dite_eq_ite, if_true] at *
  all_goals simp (config := { zetaDelta := true }) [*, deletePreemptionExit, apply_ite f]
  all_goals first
    | omega
    | (expose_names; by_cases hc : cls = 1 <;>
        simp (config := { zetaDelta := true }) only [hc, if_false, not_true_eq_false]
          at * <;> first
          | omega
          | simp (config := { zetaDelta := true }) [*]
          | (rw [if_neg (by omega)]; simp [*])
          | (rw [if_pos (by omega)]; simp [*]))
    | (rw [if_neg (by omega)]; simp [*])
    | (rw [if_pos (by omega)]; simp [*])

/-- **A delete loop's exit, pushed onto the state's report word**: code `0`
finished, `1` preempted, `2` stuck, with no payload
(`SystemState.pushEntryReport`).  The loop is a recursion, so what it returns
is built before the arm can take it apart: an exit that returned a
`DeleteRunResult` would be two heap cells on every delete.  Pushed, the exit is
a write to the state the loop already owns. -/
@[inline] def deleteExitReported (code : Nat) (s : SystemState) : SystemState :=
  s.pushEntryReport code 0 0 0 0 0

/-- **The delete loop as it runs**: its exits pushed onto the report word
(`deleteExitReported`), out of line, so every caller calls one function and
none hands the loop its exits as closures. -/
@[noinline] def deleteLoopReported (ec : Concurrency.CoreId) (src : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (revoking : Bool) (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot)
    (units ph depth budget : Nat) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (cls : Nat)
    (st : SystemState) : SystemState :=
  deleteLoopK (deleteExitReported 0) (deleteExitReported 1) (deleteExitReported 2) ec src srcSlot
    revoking zc zs units ph depth budget cnode slot cls st

/-- A pushed exit, popped, is the state the exit was handed. -/
theorem popEntryReport_deleteExitReported {code : Nat} (h : code < entryReportBase) :
    SystemState.popEntryReport ∘ deleteExitReported code = id := by
  funext s
  exact s.popEntryReport_pushEntryReport h

/-- `deleteLoop` as it runs: the loop with its exits pushed, the push popped. -/
@[inline] def deleteLoopPopped (ec : Concurrency.CoreId) (src : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (revoking : Bool) (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot)
    (units ph depth budget : Nat) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (cls : Nat)
    (st : SystemState) : SystemState :=
  (deleteLoopReported ec src srcSlot revoking zc zs units ph depth budget cnode slot cls
    st).popEntryReport

@[csimp] theorem deleteLoop_eq_popped : @deleteLoop = @deleteLoopPopped := by
  funext ec src srcSlot revoking zc zs units ph depth budget cnode slot cls st
  unfold deleteLoop deleteLoopPopped deleteLoopReported
  rw [deleteLoopK_map SystemState.popEntryReport,
    popEntryReport_deleteExitReported (by decide : (0 : Nat) < entryReportBase),
    popEntryReport_deleteExitReported (by decide : (1 : Nat) < entryReportBase),
    popEntryReport_deleteExitReported (by decide : (2 : Nat) < entryReportBase)]

/-- WS-SX SX53.3 part 2: **every answer of the loop is its state and its
exit**: the exit the loop takes is read by `deleteLoopStops` and
`deleteLoopIllegal`, and the state it hands that exit is `deleteLoop`. -/
theorem deleteLoopK_eq {α : Type} (done stopped illegal : SystemState → α)
    (ec : Concurrency.CoreId) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (revoking : Bool)
    (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot) (units ph depth budget : Nat) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (cls : Nat) (st : SystemState) :
    deleteLoopK done stopped illegal ec src srcSlot revoking zc zs units ph depth budget cnode slot
        cls st =
      if deleteLoopStops ec src srcSlot revoking zc zs units ph depth budget cnode slot cls st then
        stopped (deleteLoop ec src srcSlot revoking zc zs units ph depth budget cnode slot cls st)
      else if deleteLoopIllegal ec src srcSlot revoking zc zs units ph depth budget cnode slot cls st
      then illegal (deleteLoop ec src srcSlot revoking zc zs units ph depth budget cnode slot cls st)
      else done (deleteLoop ec src srcSlot revoking zc zs units ph depth budget cnode slot cls st) := by
  let pr := deleteLoopK (fun s => (s, 0)) (fun s => (s, 1)) (fun s => (s, 2)) ec src srcSlot
    revoking zc zs units ph depth budget cnode slot cls st
  have h1 : deleteLoop ec src srcSlot revoking zc zs units ph depth budget cnode slot cls st =
      pr.1 := by
    unfold deleteLoop
    show _ = Prod.fst (deleteLoopK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    rw [deleteLoopK_map Prod.fst]
    rfl
  have h2 : deleteLoopStops ec src srcSlot revoking zc zs units ph depth budget cnode slot cls st =
      (pr.2 == 1) := by
    unfold deleteLoopStops
    exact (deleteLoopK_map (fun p : SystemState × Nat => p.2 == 1) (fun s => (s, 0))
      (fun s => (s, 1)) (fun s => (s, 2)) ec src srcSlot revoking zc zs units ph depth budget cnode
      slot cls st).symm
  have h2' : deleteLoopIllegal ec src srcSlot revoking zc zs units ph depth budget cnode slot cls st =
      (pr.2 == 2) := by
    unfold deleteLoopIllegal
    exact (deleteLoopK_map (fun p : SystemState × Nat => p.2 == 2) (fun s => (s, 0))
      (fun s => (s, 1)) (fun s => (s, 2)) ec src srcSlot revoking zc zs units ph depth budget cnode
      slot cls st).symm
  have h3 := deleteLoopK_map (fun p : SystemState × Nat =>
      if p.2 == 1 then stopped p.1 else if p.2 == 2 then illegal p.1 else done p.1)
    (fun s => (s, 0)) (fun s => (s, 1)) (fun s => (s, 2)) ec src srcSlot revoking zc zs units ph
    depth budget cnode slot cls st
  rw [h1, h2, h2']
  rw [h3]
  congr 1 <;> funext s <;> simp

/-- **A revoke run's every goal exit reads no first child**: the loop with the
goal's test on its goal exits and nothing asked of its preemption points holds. -/
theorem deleteLoopK_revoke_exits (ec : Concurrency.CoreId) (src : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (revoking : Bool) (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot)
    (units ph depth budget : Nat) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (cls : Nat)
    (st : SystemState) : revoking = true →
    deleteLoopK (fun s => s.slotLinkNodeWord src srcSlot .firstChild = 0) (fun _ => True)
      (fun _ => True) ec src srcSlot revoking zc zs units ph depth budget cnode slot cls st := by
  fun_induction deleteLoopK (fun s : SystemState => s.slotLinkNodeWord src srcSlot .firstChild = 0)
    (fun _ => True) (fun _ => True) ec src srcSlot revoking zc zs units ph depth budget cnode slot
    cls st
  all_goals intro hR
  all_goals try simp only [deletePreemptionExit, deleteGoalReached] at *
  all_goals first
    | trivial
    | exact absurd hR ‹_›
    | exact ‹revoking = true → _› hR
    | simp_all (config := { zetaDelta := true })

/-- WS-SX SX53.3 part 2: **a revoke the loop does not stop ends at its goal**:
the source has no first child.  Every exit of the loop but its preemption
points is the revoke head reading no first child. -/
theorem deleteLoop_revoke_goal (ec : Concurrency.CoreId) (src : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (revoking : Bool) (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot)
    (units ph depth budget : Nat) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (cls : Nat)
    (st : SystemState) :
    deleteLoopStops ec src srcSlot revoking zc zs units ph depth budget cnode slot cls st = false →
      deleteLoopIllegal ec src srcSlot revoking zc zs units ph depth budget cnode slot cls st = false →
      revoking = true →
      (deleteLoop ec src srcSlot revoking zc zs units ph depth budget cnode slot cls st).slotLinkNodeWord
        src srcSlot .firstChild = 0 := by
  intro hS hI hR
  have key := deleteLoopK_eq (fun s => s.slotLinkNodeWord src srcSlot .firstChild = 0)
    (fun _ => True) (fun _ => True) ec src srcSlot revoking zc zs units ph depth budget cnode slot
    cls st
  rw [hS, hI] at key
  simp only [Bool.false_eq_true, if_false] at key
  exact key ▸ deleteLoopK_revoke_exits ec src srcSlot revoking zc zs units ph depth budget
    cnode slot cls st hR

/-- WS-SX SX53.3 part 2: **the zombie delete of a slot, with its preemption
points**: a capability that finalises and retires nothing is the slot emptied
and spliced out (`cspaceDeletePerformAt`); any other runs the delete loop from
the slot's pass head (`deleteLoop`, phase `2`), which stops after
`deleteWorkUnitLimit` units with its writes committed. -/
@[inline] def zombieDeleteRun (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  if cspaceDeleteAdmitted ⟨cnode, slot⟩ st then cspaceDeletePerformAt cnode slot st
  else deleteLoop executingCore cnode slot false cnode slot 0 2 0 0 cnode slot 0 st

/-- **The zombie delete with its exits as continuations**: `zombieDeleteRun`
whose finished, preempted and stuck ends go to `done`, `stopped` and `illegal`
(the delete loop's own exits, `deleteLoopK`), so a dispatch arm hands the loop's
stop bit on as it answers, never re-deriving it (`zombieDeleteRunK_eq`). -/
@[specialize] def zombieDeleteRunK {α : Type} (done stopped illegal : SystemState → α)
    (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot)
    (st : SystemState) : α :=
  if cspaceDeleteAdmitted ⟨cnode, slot⟩ st then done (cspaceDeletePerformAt cnode slot st)
  else deleteLoopK done stopped illegal executingCore cnode slot false cnode slot 0 2 0 0 cnode
    slot 0 st

/-- Whether the zombie delete stops at a preemption point. -/
noncomputable def zombieDeleteStops (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : Bool :=
  zombieDeleteRunK (fun _ => false) (fun _ => true) (fun _ => false) executingCore cnode slot st

/-- Whether the zombie delete meets a unit that is not admitted. -/
noncomputable def zombieDeleteIllegal (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : Bool :=
  zombieDeleteRunK (fun _ => false) (fun _ => false) (fun _ => true) executingCore cnode slot st

/-- **The zombie delete's three ends, decomposed**: the run is the state it
leaves (`zombieDeleteRun`) handed to the exit its stop bits name. -/
theorem zombieDeleteRunK_eq {α : Type} (done stopped illegal : SystemState → α)
    (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) :
    zombieDeleteRunK done stopped illegal ec cnode slot st =
      if zombieDeleteStops ec cnode slot st then stopped (zombieDeleteRun ec cnode slot st)
      else if zombieDeleteIllegal ec cnode slot st then illegal (zombieDeleteRun ec cnode slot st)
      else done (zombieDeleteRun ec cnode slot st) := by
  unfold zombieDeleteStops zombieDeleteIllegal zombieDeleteRunK zombieDeleteRun
  by_cases hA : cspaceDeleteAdmitted ⟨cnode, slot⟩ st = true
  · simp only [hA, if_true, Bool.false_eq_true, if_false]
  · simp only [hA, Bool.false_eq_true, if_false]
    exact deleteLoopK_eq done stopped illegal ec cnode slot false cnode slot 0 2 0 0 cnode slot 0 st

/-- A dispatch arm's result. -/
abbrev DeleteRunResult := Except (KernelError × SystemState) (Unit × SystemState)

/-- A delete run that finished: its committed state. -/
@[inline] def deleteRunDone (s : SystemState) : DeleteRunResult := .ok ((), s)

/-- A delete run stopped at a preemption point: the internal code `preempted`
with the committed state, which the seam answers by restarting the syscall. -/
@[inline] def deleteRunPreempted (s : SystemState) : DeleteRunResult := .error (.preempted, s)

/-- A delete run whose next unit is not admitted: the internal code
`deleteStuck` with the committed state, which the seam answers with
`illegalState`. -/
@[inline] def deleteRunStuck (s : SystemState) : DeleteRunResult := .error (.deleteStuck, s)

/-- **The zombie delete as a dispatch arm runs it**: the loop's ends answered as
`deleteRunDone`, `deleteRunPreempted` and `deleteRunStuck`. -/
noncomputable def zombieDeleteRunR (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : DeleteRunResult :=
  zombieDeleteRunK deleteRunDone deleteRunPreempted deleteRunStuck executingCore cnode slot st

/-- **A delete loop's exit, read off the report it pushed**
(`deleteExitReported`): the exit the code names, handed the state with the code
popped. -/
@[inline] def deleteReportK {α : Type} (done stopped illegal : SystemState → α)
    (s : SystemState) : α :=
  let c := s.entryReportCode
  let s' := s.popEntryReport
  if c = 0 then done s'
  else if c = 1 then stopped s'
  else illegal s'

theorem deleteReportK_exit {α : Type} (done stopped illegal : SystemState → α) :
    deleteReportK done stopped illegal ∘ deleteExitReported 0 = done ∧
      deleteReportK done stopped illegal ∘ deleteExitReported 1 = stopped ∧
      deleteReportK done stopped illegal ∘ deleteExitReported 2 = illegal := by
  have h0 : (0 : Nat) < entryReportBase := by decide
  have h1 : (1 : Nat) < entryReportBase := by decide
  have h2 : (2 : Nat) < entryReportBase := by decide
  refine ⟨?_, ?_, ?_⟩ <;> funext s <;>
    simp only [Function.comp, deleteReportK, deleteExitReported,
      s.entryReportCode_pushEntryReport h0, s.popEntryReport_pushEntryReport h0,
      s.entryReportCode_pushEntryReport h1, s.popEntryReport_pushEntryReport h1,
      s.entryReportCode_pushEntryReport h2, s.popEntryReport_pushEntryReport h2] <;> rfl

/-- A map of a report's exit is the report read into the mapped exits. -/
theorem deleteReportK_map {α β : Type} (f : α → β) (done stopped illegal : SystemState → α)
    (s : SystemState) :
    f (deleteReportK done stopped illegal s) =
      deleteReportK (f ∘ done) (f ∘ stopped) (f ∘ illegal) s := by
  unfold deleteReportK
  dsimp only
  by_cases h0 : s.entryReportCode = 0
  · simp only [h0, if_true, Function.comp]
  · by_cases h1 : s.entryReportCode = 1 <;> simp [h0, h1, Function.comp]

/-- **A delete run's result, popped off the report its exit pushed**
(`deleteExitReported`): built in the inlined arm, where the dispatch takes it
apart as it is built. -/
@[inline] def deleteRunOfReport (s : SystemState) : DeleteRunResult :=
  deleteReportK deleteRunDone deleteRunPreempted deleteRunStuck s

theorem deleteRunOfReport_done : deleteRunOfReport ∘ deleteExitReported 0 = deleteRunDone :=
  (deleteReportK_exit deleteRunDone deleteRunPreempted deleteRunStuck).1

theorem deleteRunOfReport_preempted :
    deleteRunOfReport ∘ deleteExitReported 1 = deleteRunPreempted :=
  (deleteReportK_exit deleteRunDone deleteRunPreempted deleteRunStuck).2.1

theorem deleteRunOfReport_stuck : deleteRunOfReport ∘ deleteExitReported 2 = deleteRunStuck :=
  (deleteReportK_exit deleteRunDone deleteRunPreempted deleteRunStuck).2.2

/-- **The zombie delete as it runs**: its end pushed onto the report word, the
loop's out of line (`deleteLoopReported`). -/
@[inline] def zombieDeleteReported (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  if cspaceDeleteAdmitted ⟨cnode, slot⟩ st then deleteExitReported 0 (cspaceDeletePerformAt cnode slot st)
  else deleteLoopReported executingCore cnode slot false cnode slot 0 2 0 0 cnode slot 0 st

/-- **The zombie delete's ends are read off its report**. -/
theorem zombieDeleteRunK_eq_report {α : Type} (done stopped illegal : SystemState → α)
    (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (st : SystemState) :
    zombieDeleteRunK done stopped illegal ec cnode slot st =
      deleteReportK done stopped illegal (zombieDeleteReported ec cnode slot st) := by
  obtain ⟨h0, h1, h2⟩ := deleteReportK_exit done stopped illegal
  unfold zombieDeleteRunK zombieDeleteReported deleteLoopReported
  split
  · exact (congrFun h0 _).symm
  · rw [deleteLoopK_map (deleteReportK done stopped illegal), h0, h1, h2]

/-- `zombieDeleteRunR` as it runs: the loop's exits pushed
(`deleteLoopReported`) and popped in the arm (`zombieDeleteRunR_eq_reported`). -/
@[inline] def zombieDeleteRunReported (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : DeleteRunResult :=
  deleteRunOfReport (zombieDeleteReported executingCore cnode slot st)

@[csimp] theorem zombieDeleteRunR_eq_reported : @zombieDeleteRunR = @zombieDeleteRunReported := by
  funext ec cnode slot st
  unfold zombieDeleteRunR zombieDeleteRunReported zombieDeleteReported zombieDeleteRunK
    deleteLoopReported
  split
  · rw [← deleteRunOfReport_done]; rfl
  · rw [deleteLoopK_map deleteRunOfReport, deleteRunOfReport_done, deleteRunOfReport_preempted,
      deleteRunOfReport_stuck]

/-- **`.cspaceDelete`: seL4's `cteDelete`**: when an object holding slots stands
at the address (`cspaceDeleteFinalisingAdmitted`), the zombie delete of its slot
(`zombieDeleteRun`); otherwise the finalising delete's refusal. -/
def cspaceDeleteSlotZombie (executingCore : Concurrency.CoreId) (addr : CSpaceAddr) :
    Kernel Unit :=
  fun st =>
    if cspaceDeleteFinalisingAdmitted addr st then
      .ok ((), zombieDeleteRun executingCore addr.cnode addr.slot st)
    else cspaceDeleteSlotFinalising executingCore addr st

/-- **One slot's delete is a chain**: one finalising delete, or nothing. -/
theorem zombieDeleteSlot_chain (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) :
    FinalisingDeleteChain ec st (zombieDeleteSlot ec cnode slot st) := by
  unfold zombieDeleteSlot
  split
  · next hA => exact .step _ (cspaceDeleteSlotFinalising_of_slotHolder hA) (.refl _)
  · exact .refl st

/-- WS-SX SX53.3 part 2: **a child's plain delete is a chain** of one
finalising delete. -/
theorem cspaceDeletePerformAt_chain (ec : Concurrency.CoreId) {cnode : SeLe4n.ObjId}
    {slot : SeLe4n.Slot} {st : SystemState} (h : cspaceDeleteAdmitted ⟨cnode, slot⟩ st = true) :
    FinalisingDeleteChain ec st (cspaceDeletePerformAt cnode slot st) :=
  .step _ (cspaceDeleteSlotFinalising_of_admitted h) (.refl _)

/-- WS-SX SX53.3 part 2: **the delete loop is a run of finalising deletes and
finalisations**, stopped or not: a preempted call's state is a chain's end, so
whatever every finalising delete and every finalisation keeps, it keeps. -/
theorem deleteLoop_chain (ec : Concurrency.CoreId) (src : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (revoking : Bool) (zc : SeLe4n.ObjId) (zs : SeLe4n.Slot) (units ph depth budget : Nat)
    (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) (cls : Nat) (st : SystemState) :
    FinalisingDeleteChain ec st
      (deleteLoop ec src srcSlot revoking zc zs units ph depth budget cnode slot cls st) := by
  unfold deleteLoop
  fun_induction deleteLoopK id id id ec src srcSlot revoking zc zs units ph depth budget cnode slot
    cls st
  all_goals simp only [deletePreemptionExit_same, id] at *
  all_goals first
    | (first
        | exact .refl _
        | exact zombieDeleteSlot_chain ec _ _ _
        | exact cspaceDeletePerformAt_chain ec ‹_›
        | exact .finalise _ (.refl _)
        | exact .finalise _ (zombieDeleteSlot_chain ec _ _ _)
        | (split <;> first
            | exact .finalise _ (zombieDeleteSlot_chain ec _ _ _)
            | exact .finalise _ (.refl _)
            | exact zombieDeleteSlot_chain ec _ _ _
            | exact .refl _))
    | (refine FinalisingDeleteChain.trans ?_ ‹_›
       first
        | (first
        | exact .refl _
        | exact zombieDeleteSlot_chain ec _ _ _
        | exact cspaceDeletePerformAt_chain ec ‹_›
        | exact .finalise _ (.refl _)
        | exact .finalise _ (zombieDeleteSlot_chain ec _ _ _)
        | (split <;> first
            | exact .finalise _ (zombieDeleteSlot_chain ec _ _ _)
            | exact .finalise _ (.refl _)
            | exact zombieDeleteSlot_chain ec _ _ _
            | exact .refl _))
        | (simp (config := { zetaDelta := true }) only [*]
           first
        | exact .refl _
        | exact zombieDeleteSlot_chain ec _ _ _
        | exact cspaceDeletePerformAt_chain ec ‹_›
        | exact .finalise _ (.refl _)
        | exact .finalise _ (zombieDeleteSlot_chain ec _ _ _)
        | (split <;> first
            | exact .finalise _ (zombieDeleteSlot_chain ec _ _ _)
            | exact .finalise _ (.refl _)
            | exact zombieDeleteSlot_chain ec _ _ _
            | exact .refl _)))
    | (try simp (config := { zetaDelta := true }) only [*]
       first
        | exact .refl _
        | exact zombieDeleteSlot_chain ec _ _ _
        | exact cspaceDeletePerformAt_chain ec ‹_›
        | exact .finalise _ (.refl _)
        | exact .finalise _ (zombieDeleteSlot_chain ec _ _ _)
        | (split <;> first
            | exact .finalise _ (zombieDeleteSlot_chain ec _ _ _)
            | exact .finalise _ (.refl _)
            | exact zombieDeleteSlot_chain ec _ _ _
            | exact .refl _))

/-- **A pass head whose slot retires nothing goes to the final delete**, with no
unit spent. -/
theorem deleteLoopK_pass_class_zero {α : Type} {done stopped illegal : SystemState → α}
    {ec : Concurrency.CoreId} {src : SeLe4n.ObjId}
    {srcSlot : SeLe4n.Slot} {revoking : Bool} {zc : SeLe4n.ObjId} {zs : SeLe4n.Slot}
    {units depth budget : Nat} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot} {cls : Nat}
    {st : SystemState} (hU : units < deleteWorkUnitLimit) (h0 : zombieSlotClass st zc zs zc zs = 0) :
    deleteLoopK done stopped illegal ec src srcSlot revoking zc zs units 2 depth budget cnode slot
        cls st =
      deleteLoopK done stopped illegal ec src srcSlot revoking zc zs units 0 0 0 zc zs 0 st := by
  rw [deleteLoopK.eq_def]
  simp only [show ¬ deleteWorkUnitLimit ≤ units by omega, dite_false, h0, if_true]

theorem deleteLoop_pass_class_zero {ec : Concurrency.CoreId} {src : SeLe4n.ObjId}
    {srcSlot : SeLe4n.Slot} {revoking : Bool} {zc : SeLe4n.ObjId} {zs : SeLe4n.Slot}
    {units depth budget : Nat} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot} {cls : Nat}
    {st : SystemState} (hU : units < deleteWorkUnitLimit) (h0 : zombieSlotClass st zc zs zc zs = 0) :
    deleteLoop ec src srcSlot revoking zc zs units 2 depth budget cnode slot cls st =
      deleteLoop ec src srcSlot revoking zc zs units 0 0 0 zc zs 0 st :=
  deleteLoopK_pass_class_zero hU h0

/-- **The final delete of a delete (not a revoke) is the slot's own delete**,
then the loop's end: stopped when that unit is past the preemption point, and at
its goal otherwise (a delete's revoke head reads nothing). -/
theorem deleteLoopK_final_delete {α : Type} {done stopped illegal : SystemState → α}
    {ec : Concurrency.CoreId} {src : SeLe4n.ObjId}
    {srcSlot : SeLe4n.Slot} {zc : SeLe4n.ObjId} {zs : SeLe4n.Slot}
    {units depth budget : Nat} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot} {cls : Nat}
    {st : SystemState} (hU : units < deleteWorkUnitLimit)
    (hO : (st.slotCapAt ⟨zc, zs⟩).isSome = true) :
    deleteLoopK done stopped illegal ec src srcSlot false zc zs units 0 depth budget cnode slot cls
        st =
      if deletePreemptAfter (units + 1) (zombieDeleteSlot ec zc zs st) then
        deletePreemptionExit done stopped false src srcSlot zc zs (zombieDeleteSlot ec zc zs st)
      else done (zombieDeleteSlot ec zc zs st) := by
  rw [deleteLoopK.eq_def]
  simp only [show ¬ deleteWorkUnitLimit ≤ units by omega, dite_false, hO, if_true]
  by_cases h : deletePreemptAfter (units + 1) (zombieDeleteSlot ec zc zs st) = true
  · simp only [h, if_true]
  · have : ¬ deleteWorkUnitLimit ≤ units + 1 := by
      intro hc; apply h; unfold deletePreemptAfter; simp [hc]
    simp only [h, Bool.false_eq_true, if_false]
    rw [deleteLoopK.eq_def]
    simp only [this, dite_false, Bool.false_eq_true, if_false]
  all_goals (intro h; cases h)

/-- A delete's final delete, in the state the loop leaves: the slot's own
delete when it holds a capability. -/
theorem deleteLoop_final_delete {ec : Concurrency.CoreId} {src : SeLe4n.ObjId}
    {srcSlot : SeLe4n.Slot} {zc : SeLe4n.ObjId} {zs : SeLe4n.Slot}
    {units depth budget : Nat} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot} {cls : Nat}
    {st : SystemState} (hU : units < deleteWorkUnitLimit)
    (hO : (st.slotCapAt ⟨zc, zs⟩).isSome = true) :
    deleteLoop ec src srcSlot false zc zs units 0 depth budget cnode slot cls st =
      zombieDeleteSlot ec zc zs st := by
  unfold deleteLoop
  rw [deleteLoopK_final_delete hU hO]
  split
  · exact deletePreemptionExit_same id _ _ _ _ _ _
  · rfl

/-- WS-SX SX53.3 part 2: **the zombie delete of a slot is a chain**, stopped or
not. -/
theorem zombieDeleteRun_chain (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) :
    FinalisingDeleteChain ec st (zombieDeleteRun ec cnode slot st) := by
  unfold zombieDeleteRun
  split
  · next hD => exact cspaceDeletePerformAt_chain ec hD
  · exact deleteLoop_chain ec _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **A zombie delete is a chain**, preempted or not. -/
theorem cspaceDeleteSlotZombie_chain (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    {st st' : SystemState} (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    FinalisingDeleteChain ec st st' := by
  unfold cspaceDeleteSlotZombie at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    exact zombieDeleteRun_chain ec addr.cnode addr.slot st
  · exact .step addr h (.refl _)

/-- **A zombie delete keeps whatever every finalising delete and every
finalisation keeps.** -/
theorem cspaceDeleteSlotZombie_closed {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st st' : SystemState} (Q : SystemState → Prop)
    (hDel : ∀ (c : CSpaceAddr) (s s' : SystemState), Q s →
      cspaceDeleteSlotFinalising ec c s = .ok ((), s') → Q s')
    (hFin : ∀ (target : Nat) (s : SystemState), Q s → Q (finaliseFinalObject target s))
    (hQ : Q st) (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) : Q st' :=
  (cspaceDeleteSlotZombie_chain ec addr h).closed Q hDel hFin hQ

/-- An admitted zombie delete is its writes. -/
theorem cspaceDeleteSlotZombie_of_admitted {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st : SystemState} (h : cspaceDeleteFinalisingAdmitted addr st = true) :
    cspaceDeleteSlotZombie ec addr st = .ok ((), zombieDeleteRun ec addr.cnode addr.slot st) := by
  unfold cspaceDeleteSlotZombie; rw [if_pos h]

/-- **A zombie delete whose slot names no object left holding a capability is the
finalising delete** (`zombieSlotClass` is `0`: the slot retires nothing, or the
object it retires holds no capability to empty): the loop's passes stop at once,
and the slot's own delete is all that runs. -/
theorem cspaceDeleteSlotZombie_of_class_zero {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st : SystemState} (h0 : zombieSlotClass st addr.cnode addr.slot addr.cnode addr.slot = 0) :
    cspaceDeleteSlotZombie ec addr st = cspaceDeleteSlotFinalising ec addr st := by
  unfold cspaceDeleteSlotZombie
  split
  · next hA =>
    unfold zombieDeleteRun
    split
    · next hD => rw [cspaceDeleteSlotFinalising_of_admitted hD]; rfl
    · next hD =>
      rw [deleteLoop_pass_class_zero (by decide) h0, deleteLoop_final_delete (by decide)
        (slotCapAt_isSome_of_not_deleteAdmitted hA (by simpa using hD))]
      unfold zombieDeleteSlot
      rw [if_pos hA, cspaceDeleteSlotFinalising_of_slotHolder hA]
  · rfl

/-- **The kinds whose final capability's destroy may write a core**: an
endpoint's or a notification's finalisation cancels its waiters and wakes each on
its own core; a thread's suspends it, and a scheduling context's and a reply's
unbind a reservation or suspend a caller, each on the core the state names; and
a CNode's or a thread's last capability is deleted by the zombie loop, which
deletes every capability the object holds, each a finalising delete of its own.
Every other kind's finalisation is nothing (`finaliseFinalObject`), and its
retire writes no scheduler and no machine state (`retireFinalObject_fields`). -/
def finalObjectWritesCores : Option KernelObjectType → Bool
  | some .endpoint | some .notification | some .tcb | some .schedContext
  | some .reply | some .cnode => true
  | _ => false

/-- WS-ZA ZA5.4 part 23, WS-ZA ZA6.37: **the cores a finalising delete of slot
`addr` may write**, read off the state before the delete.  None when the delete
destroys no final capability (`slotRetireTarget` is `0`), or when the final
capability names an object whose destroy writes no core (`finalObjectWritesCores`:
a frame, a page table, a VSpace root, an untyped): the delete, the page teardown
and the retire write no scheduler and no machine state.  Every core when it names
an interrupt line's node, whose retire masks the line at the interrupt controller
every core shares, or an object whose destroy wakes, suspends or unbinds threads
or runs the zombie loop: the cores those threads are homed on are read by the
walk as it runs (`docs/REGISTERED_DEBT.md`, "The final delete's and the
revocation's core sets are every core"). -/
def cspaceDeleteSlotFinalisingCores (st : SystemState) (addr : CSpaceAddr) :
    List Concurrency.CoreId :=
  let target := slotRetireTarget st addr.cnode addr.slot
  if target = 0 then []
  else if retireTargetsIrqNode target ||
      finalObjectWritesCores (st.getObjectType? (SeLe4n.ObjId.ofNat (target - 1)))
    then Concurrency.allCores
  else []

/-- The core set is none or every core. -/
theorem cspaceDeleteSlotFinalisingCores_cases (st : SystemState) (addr : CSpaceAddr) :
    cspaceDeleteSlotFinalisingCores st addr = [] ∨
      cspaceDeleteSlotFinalisingCores st addr = Concurrency.allCores := by
  unfold cspaceDeleteSlotFinalisingCores
  dsimp only
  split
  · exact .inl rfl
  · split
    · exact .inr rfl
    · exact .inl rfl

/-- An empty core set for a slot retiring an object: the object is no interrupt
line's node, and of a kind whose destroy writes no core. -/
theorem cspaceDeleteSlotFinalisingCores_quiet {st : SystemState} {addr : CSpaceAddr}
    (h0 : slotRetireTarget st addr.cnode addr.slot ≠ 0)
    (hNil : cspaceDeleteSlotFinalisingCores st addr = []) :
    retireTargetsIrqNode (slotRetireTarget st addr.cnode addr.slot) = false ∧
      finalObjectWritesCores (st.getObjectType?
        (SeLe4n.ObjId.ofNat (slotRetireTarget st addr.cnode addr.slot - 1))) = false := by
  unfold cspaceDeleteSlotFinalisingCores at hNil
  dsimp only at hNil
  rw [if_neg h0] at hNil
  split at hNil
  · exact absurd hNil fun h => by
      have hm := Concurrency.mem_allCores Concurrency.bootCoreId; rw [h] at hm; cases hm
  · next hQ => simpa [Bool.or_eq_true, not_or] using hQ

/-- A slot whose core set is empty names no object left holding a capability:
it retires nothing, or an object of a kind holding none (a CNode and a thread
are `finalObjectWritesCores` kinds). -/
theorem zombieSlotClass_eq_zero_of_cores_nil {st : SystemState} {addr : CSpaceAddr}
    (hNil : cspaceDeleteSlotFinalisingCores st addr = []) :
    zombieSlotClass st addr.cnode addr.slot addr.cnode addr.slot = 0 := by
  unfold zombieSlotClass
  by_cases h0 : slotRetireTarget st addr.cnode addr.slot = 0
  · simp only [h0, if_true]
  have hQ := (cspaceDeleteSlotFinalisingCores_quiet h0 hNil).2
  simp only [h0, if_false]
  unfold SystemState.getObjectType? at hQ
  unfold SystemState.getObject?
  split
  · next o hO =>
    rw [hO] at hQ
    cases o <;> first | rfl | (simp [finalObjectWritesCores, KernelObject.objectType] at hQ)
  · rfl

/-- The space change's sets once its old CSpace root's delete has finished:
the sets when the old root names nothing holding a capability and the change is
still admitted, otherwise nothing. -/
@[inline] def copyThreadSpacesAfterDelete (executingCore : Concurrency.CoreId)
    (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId) (cnSlot : SeLe4n.Slot)
    (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64) (fhCNode : SeLe4n.ObjId)
    (fhSlot : SeLe4n.Slot) (s : SystemState) : SystemState :=
  if zombieSlotClass s vtid.val.toObjId TCB.cspaceRootSlot vtid.val.toObjId TCB.cspaceRootSlot = 0 &&
      copyThreadSpacesAdmitted s vtid ⟨cnCNode, cnSlot⟩ ⟨vrCNode, vrSlot⟩ cnData ⟨fhCNode, fhSlot⟩ then
    copyThreadSpacesPerform executingCore s vtid.val cnCNode cnSlot vrCNode vrSlot cnData fhCNode
      fhSlot
  else s

/-- WS-SX SX53.3 part 2: **a space change whose old CSpace root names an object
holding capabilities** (`zombieSlotClass` nonzero: the old capability is that
object's last), after its checks have passed.  seL4's `TCB_SetSpace` deletes the
old root by `cteDelete`, preemptibly, before it checks and inserts the new one:
so here the zombie delete of the thread's CSpace root slot runs first
(`zombieDeleteRun`), which stops after `deleteWorkUnitLimit` units with its
writes committed.  When the delete stops (its own exit, `zombieDeleteRunK`)
nothing else is written: the call is restarted, and the re-issued call finds
the old root emptier and carries on.  Otherwise the checks are asked again of the state the delete leaves
(`copyThreadSpacesAdmitted`, so the set reads no state its checks did not) and
the three slots are set (`copyThreadSpacesPerform`).  When the thread no longer
passes the checks — the delete may have finalised it, its last capability inside
the CNode it emptied — the delete's work stands and nothing else is written, as
seL4's `checkCapAt` leaves the deleted root empty.  Out of line: only a space
change replacing the last capability to a populated CNode takes it.  The source
slots cross as words, so the call builds no address record. -/
@[noinline] def copyThreadSpacesAfterZombie (executingCore : Concurrency.CoreId) (st : SystemState)
    (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId) (cnSlot : SeLe4n.Slot)
    (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64) (fhCNode : SeLe4n.ObjId)
    (fhSlot : SeLe4n.Slot) : SystemState :=
  zombieDeleteRunK
    (copyThreadSpacesAfterDelete executingCore vtid cnCNode cnSlot vrCNode vrSlot cnData fhCNode
      fhSlot)
    id id executingCore vtid.val.toObjId TCB.cspaceRootSlot st

/-- **The space change as its dispatch arm runs it, seL4's `ThreadControl`
order**: the old CSpace root's delete first, with its preemption points; a
preempted or stuck delete answers its internal code with the deletes so far
committed and no check or set run, so the re-issued call finds the old root
emptier; a finished one goes on to the sets (`copyThreadSpacesAfterDelete`).
Out of line, as `copyThreadSpacesAfterZombie`. -/
noncomputable def copyThreadSpacesZombieRunR (executingCore : Concurrency.CoreId)
    (st : SystemState) (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId)
    (cnSlot : SeLe4n.Slot) (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64)
    (fhCNode : SeLe4n.ObjId) (fhSlot : SeLe4n.Slot) : DeleteRunResult :=
  if zombieSlotClass st vtid.val.toObjId TCB.cspaceRootSlot vtid.val.toObjId TCB.cspaceRootSlot = 0 then
    .ok ((), copyThreadSpacesPerform executingCore st vtid.val cnCNode cnSlot vrCNode vrSlot cnData
      fhCNode fhSlot)
  else
    zombieDeleteRunK
      (fun s => deleteRunDone (copyThreadSpacesAfterDelete executingCore vtid cnCNode cnSlot vrCNode
        vrSlot cnData fhCNode fhSlot s))
      deleteRunPreempted deleteRunStuck executingCore vtid.val.toObjId TCB.cspaceRootSlot st

/-- `copyThreadSpacesZombieRunR` as it runs: the old root's delete with its end
pushed, the space change run on a finished delete and its own end pushed, out of
line, so the arm pops one code (`copyThreadSpacesZombieRunR_eq_reported`). -/
@[noinline] def copyThreadSpacesZombieReported (executingCore : Concurrency.CoreId)
    (st : SystemState) (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId)
    (cnSlot : SeLe4n.Slot) (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64)
    (fhCNode : SeLe4n.ObjId) (fhSlot : SeLe4n.Slot) : SystemState :=
  if zombieSlotClass st vtid.val.toObjId TCB.cspaceRootSlot vtid.val.toObjId TCB.cspaceRootSlot = 0 then
    deleteExitReported 0 (copyThreadSpacesPerform executingCore st vtid.val cnCNode cnSlot vrCNode
      vrSlot cnData fhCNode fhSlot)
  else
    deleteReportK
      (fun s => deleteExitReported 0 (copyThreadSpacesAfterDelete executingCore vtid cnCNode cnSlot
        vrCNode vrSlot cnData fhCNode fhSlot s))
      (deleteExitReported 1) (deleteExitReported 2)
      (zombieDeleteReported executingCore vtid.val.toObjId TCB.cspaceRootSlot st)

/-- The space change's run, its end popped in the arm. -/
@[inline] def copyThreadSpacesZombieRunReportedR (executingCore : Concurrency.CoreId)
    (st : SystemState) (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId)
    (cnSlot : SeLe4n.Slot) (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64)
    (fhCNode : SeLe4n.ObjId) (fhSlot : SeLe4n.Slot) : DeleteRunResult :=
  deleteRunOfReport (copyThreadSpacesZombieReported executingCore st vtid cnCNode cnSlot vrCNode
    vrSlot cnData fhCNode fhSlot)

@[csimp] theorem copyThreadSpacesZombieRunR_eq_reported :
    @copyThreadSpacesZombieRunR = @copyThreadSpacesZombieRunReportedR := by
  funext ec st vtid cnCNode cnSlot vrCNode vrSlot cnData fhCNode fhSlot
  obtain ⟨h0, h1, h2⟩ := deleteReportK_exit deleteRunDone deleteRunPreempted deleteRunStuck
  unfold copyThreadSpacesZombieRunR copyThreadSpacesZombieRunReportedR
    copyThreadSpacesZombieReported
  split
  · exact (congrFun h0 _).symm
  · rw [zombieDeleteRunK_eq_report, deleteReportK_map deleteRunOfReport]
    congr 1
    · funext s; exact (congrFun h0 _).symm
    · exact h1.symm
    · exact h2.symm

/-- **An admitted space change's writes, the old CSpace root deleted as
`cteDelete` deletes it**: when the old root names nothing holding a capability
the three slot sets (`copyThreadSpacesPerform`) alone, as before the zombie loop;
otherwise the loop first (`copyThreadSpacesAfterZombie`).  A VSpace root holds
no slots, so the VSpace slot's old capability never needs the loop. -/
@[inline] def copyThreadSpacesZombiePerform (executingCore : Concurrency.CoreId) (st : SystemState)
    (vtid : SeLe4n.ValidThreadId) (cnCNode : SeLe4n.ObjId) (cnSlot : SeLe4n.Slot)
    (vrCNode : SeLe4n.ObjId) (vrSlot : SeLe4n.Slot) (cnData : UInt64) (fhCNode : SeLe4n.ObjId)
    (fhSlot : SeLe4n.Slot) : SystemState :=
  if zombieSlotClass st vtid.val.toObjId TCB.cspaceRootSlot vtid.val.toObjId TCB.cspaceRootSlot = 0 then
    copyThreadSpacesPerform executingCore st vtid.val cnCNode cnSlot vrCNode vrSlot cnData fhCNode
      fhSlot
  else
    copyThreadSpacesAfterZombie executingCore st vtid cnCNode cnSlot vrCNode vrSlot cnData fhCNode
      fhSlot

/-- **`.tcbSetSpace`: seL4's `TCB_SetSpace`**, the old roots deleted through the
zombie delete: refused, committing nothing, as `copyThreadSpaces` refuses
(its checks, read before any write); otherwise its writes with the old CSpace
root's object emptied first (`copyThreadSpacesZombiePerform`, on the source
slots' words, so the dispatcher builds no address record). -/
def copyThreadSpacesZombie (executingCore : Concurrency.CoreId) (st : SystemState)
    (vtid : SeLe4n.ValidThreadId) (cnSrc vrSrc : CSpaceAddr) (cnData : UInt64)
    (fhSrc : CSpaceAddr) : Except KernelError SystemState :=
  if copyThreadSpacesAdmitted st vtid cnSrc vrSrc cnData fhSrc then
    .ok (copyThreadSpacesZombiePerform executingCore st vtid cnSrc.cnode cnSrc.slot vrSrc.cnode
      vrSrc.slot cnData fhSrc.cnode fhSrc.slot)
  else copyThreadSpaces executingCore st vtid cnSrc vrSrc cnData fhSrc

/-- An admitted space change through the zombie delete is its writes. -/
theorem copyThreadSpacesZombie_of_admitted {ec : Concurrency.CoreId} {st : SystemState}
    {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr}
    (h : copyThreadSpacesAdmitted st vtid cnSrc vrSrc cnData fhSrc = true) :
    copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc =
      .ok (copyThreadSpacesZombiePerform ec st vtid cnSrc.cnode cnSrc.slot vrSrc.cnode vrSrc.slot cnData
        fhSrc.cnode fhSrc.slot) := by
  unfold copyThreadSpacesZombie; rw [if_pos h]

/-- **What a successful space change through the zombie delete consists of**:
the plain space change from the pre-state (`copyThreadSpaces`), or the zombie
delete of the old CSpace root slot, stopped or not (a `FinalisingDeleteChain`),
and then either nothing more or the plain space change from the state it
leaves. -/
theorem copyThreadSpacesZombie_cases {ec : Concurrency.CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr}
    (h : copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    copyThreadSpaces ec st vtid cnSrc vrSrc cnData fhSrc = .ok st' ∨
      ∃ s, FinalisingDeleteChain ec st s ∧
        (st' = s ∨ copyThreadSpaces ec s vtid cnSrc vrSrc cnData fhSrc = .ok st') := by
  unfold copyThreadSpacesZombie at h
  split at h
  · next hA =>
    simp only [Except.ok.injEq] at h
    subst h
    unfold copyThreadSpacesZombiePerform
    split
    · exact .inl (copyThreadSpaces_of_admitted hA)
    · right
      refine ⟨_, zombieDeleteRun_chain ec vtid.val.toObjId TCB.cspaceRootSlot st, ?_⟩
      unfold copyThreadSpacesAfterZombie
      rw [zombieDeleteRunK_eq]
      split
      · exact .inl rfl
      split
      · exact .inl rfl
      unfold copyThreadSpacesAfterDelete
      split
      · next hB =>
        simp only [Bool.and_eq_true] at hB
        exact .inr (copyThreadSpaces_of_admitted hB.2)
      · exact .inl rfl
  · exact .inl h

/-- **A space change through the zombie delete keeps whatever every finalising
delete, every finalisation and every plain space change keeps.** -/
theorem copyThreadSpacesZombie_closed {ec : Concurrency.CoreId} {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr}
    (Q : SystemState → Prop)
    (hDel : ∀ (c : CSpaceAddr) (s s' : SystemState), Q s →
      cspaceDeleteSlotFinalising ec c s = .ok ((), s') → Q s')
    (hFin : ∀ (target : Nat) (s : SystemState), Q s → Q (finaliseFinalObject target s))
    (hSet : ∀ s s', Q s → copyThreadSpaces ec s vtid cnSrc vrSrc cnData fhSrc = .ok s' → Q s')
    (hQ : Q st) (h : copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    Q st' := by
  rcases copyThreadSpacesZombie_cases h with h1 | ⟨s, hR, rfl | h2⟩
  · exact hSet _ _ hQ h1
  · exact hR.closed Q hDel hFin hQ
  · exact hSet _ _ (hR.closed Q hDel hFin hQ) h2

/-- WS-ZA ZA5.3 part 8: **`.cspaceRevoke`'s check**, read before any write: the
source slot holds a capability. -/
@[inline] def cspaceRevokeAdmitted (addr : CSpaceAddr) (st : SystemState) : Bool :=
  (SystemState.lookupSlotCap st addr).isSome

/-- WS-SX SX53.3 part 2: **an admitted revocation's writes**: the delete loop
from the source's revoke head (`deleteLoop`, phase `3`), which deletes the
source's first child, emptying a child that holds capabilities first, until the
source has none, and stops after `deleteWorkUnitLimit` units with its writes
committed. -/
def cspaceRevokePerformAt (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  deleteLoop executingCore cnode slot true cnode slot 0 3 0 0 cnode slot 0 st

/-- **An admitted revocation as its dispatch arm runs it**: the delete loop
from the revoke head with its ends answered as `deleteRunDone`,
`deleteRunPreempted` and `deleteRunStuck` (`cspaceRevokeRunR_eq`). -/
noncomputable def cspaceRevokeRunR (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : DeleteRunResult :=
  deleteLoopK deleteRunDone deleteRunPreempted deleteRunStuck executingCore cnode slot true cnode
    slot 0 3 0 0 cnode slot 0 st

/-- The revocation arm's three ends, decomposed. -/
theorem cspaceRevokeRunR_eq (ec : Concurrency.CoreId) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot)
    (st : SystemState) :
    cspaceRevokeRunR ec cnode slot st =
      if deleteLoopStops ec cnode slot true cnode slot 0 3 0 0 cnode slot 0 st then
        deleteRunPreempted (cspaceRevokePerformAt ec cnode slot st)
      else if deleteLoopIllegal ec cnode slot true cnode slot 0 3 0 0 cnode slot 0 st then
        deleteRunStuck (cspaceRevokePerformAt ec cnode slot st)
      else deleteRunDone (cspaceRevokePerformAt ec cnode slot st) :=
  deleteLoopK_eq _ _ _ ec cnode slot true cnode slot 0 3 0 0 cnode slot 0 st

/-- `cspaceRevokeRunR` as it runs: the loop's exits pushed
(`deleteExitReported`) and popped in the arm (`cspaceRevokeRunR_eq_reported`). -/
@[inline] def cspaceRevokeRunReported (executingCore : Concurrency.CoreId) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (st : SystemState) : DeleteRunResult :=
  deleteRunOfReport (deleteLoopReported executingCore cnode slot true cnode slot 0 3 0 0 cnode slot
    0 st)

@[csimp] theorem cspaceRevokeRunR_eq_reported : @cspaceRevokeRunR = @cspaceRevokeRunReported := by
  funext ec cnode slot st
  unfold cspaceRevokeRunR cspaceRevokeRunReported deleteLoopReported
  rw [deleteLoopK_map deleteRunOfReport, deleteRunOfReport_done, deleteRunOfReport_preempted,
    deleteRunOfReport_stuck]

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **`.cspaceRevoke`: revoke the capability in `addr`**, seL4's `cteRevoke`:
the source slot is looked up, then its first child deleted and finalised until
it has none (`cspaceRevokePerformAt`, the delete loop from its revocation head),
so every mapping a destroyed frame
capability recorded and every page table that lost its last capability is
torn down with the capability (`FinalisingDeleteChain.unmapped`).  The check
reads the state before any write, so the dispatcher runs the step through
`RefusalCarrying.ofChecked` and the store is written in place. -/
def cspaceRevokeCdtFinalising (executingCore : Concurrency.CoreId) (addr : CSpaceAddr) :
    Kernel Unit :=
  fun st =>
    match SystemState.lookupSlotCap st addr with
    | some _ => .ok ((), cspaceRevokePerformAt executingCore addr.cnode addr.slot st)
    | none =>
      match st.getCNode? addr.cnode with
      | some _ => .error (.invalidCapability 0)
      | none => .error .objectNotFound

/-- An admitted revocation is its writes. -/
theorem cspaceRevokeCdtFinalising_of_admitted {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st : SystemState} (h : cspaceRevokeAdmitted addr st = true) :
    cspaceRevokeCdtFinalising ec addr st =
      .ok ((), cspaceRevokePerformAt ec addr.cnode addr.slot st) := by
  unfold cspaceRevokeAdmitted at h
  unfold cspaceRevokeCdtFinalising
  cases hL : SystemState.lookupSlotCap st addr with
  | none => rw [hL] at h; cases h
  | some _ => rfl

/-- **A successful revocation witnesses an occupied source slot**: the tie that
keeps `cdtNodeIsRevocable` revocation's own precondition rather than a second
opinion about it. -/
theorem cspaceRevokeCdtFinalising_ok_implies_slot_occupied {ec : Concurrency.CoreId}
    {addr : CSpaceAddr} {st st' : SystemState}
    (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    (SystemState.lookupSlotCap st addr).isSome := by
  unfold cspaceRevokeCdtFinalising at h
  split at h
  · next hL => rw [hL]; rfl
  · split at h <;> cases h

/-- **A node `cdtNodeIsRevocable` refuses is a node no revocation can enter.**
Were an IPC transfer to install beneath it anyway, the edge would hang beneath a
slot that cannot be revoked, so nothing could destroy the installed
capability. -/
theorem cdtNodeIsRevocable_false_revoke_refuses (st : SystemState) (node : SlotRef)
    (hNot : cdtNodeIsRevocable st node = false) (ec : Concurrency.CoreId)
    (st' : SystemState) : cspaceRevokeCdtFinalising ec node st ≠ .ok ((), st') := by
  intro hOk
  have hOcc := cspaceRevokeCdtFinalising_ok_implies_slot_occupied hOk
  unfold cdtNodeIsRevocable at hNot
  rw [hOcc] at hNot
  cases hNot

/-- **What a successful finalising revocation is: a run of finalising
deletes.** -/
theorem cspaceRevokeCdtFinalising_chain (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    (st st' : SystemState) (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    FinalisingDeleteChain ec st st' := by
  unfold cspaceRevokeCdtFinalising at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    exact deleteLoop_chain ec _ _ _ _ _ _ _ _ _ _ _ _ st
  · split at h <;> cases h

/-- **The finalising revocation keeps whatever every finalising delete keeps.**
The consumers' one argument: the revocation is a chain of them. -/
theorem cspaceRevokeCdtFinalising_closed {ec : Concurrency.CoreId} {addr : CSpaceAddr}
    {st st' : SystemState} (Q : SystemState → Prop)
    (hDel : ∀ (c : CSpaceAddr) (s s' : SystemState), Q s →
      cspaceDeleteSlotFinalising ec c s = .ok ((), s') → Q s')
    (hFin : ∀ (target : Nat) (s : SystemState), Q s → Q (finaliseFinalObject target s))
    (hQ : Q st) (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) : Q st' :=
  (cspaceRevokeCdtFinalising_chain ec addr st st' h).closed Q hDel hFin hQ

/-- **The payoff: the finalising revocation keeps the teardown's state well
formed, and no page a capability it destroyed recorded survives it.**  Every
step is a finalising delete (`cspaceRevokeCdtFinalising_chain`), so each
destroyed capability's page is not live after the whole revocation
(`FinalisingDeleteChain.unmapped`). -/
theorem cspaceRevokeCdtFinalising_ok_unmapped (ec : Concurrency.CoreId) (addr : CSpaceAddr)
    (st st' : SystemState) (hW : teardownWellFormed st)
    (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    teardownWellFormed st' ∧
      ∀ (s s2 : SystemState) (c : CSpaceAddr), FinalisingDeleteChain ec st s →
        cspaceDeleteSlotFinalising ec c s = .ok ((), s2) → FinalisingDeleteChain ec s2 st' →
        ∀ (cap : Capability), s.slotCapAt c = some cap →
        ∀ (p : MappedPage), capabilityMappedPage s cap = some p → mappedPageLive st' p = false :=
  ⟨((cspaceRevokeCdtFinalising_chain ec addr st st' h).wellFormed hW).1,
   fun _ _ _ hPre hD hRest cap hCap p hP =>
     FinalisingDeleteChain.unmapped (hPre.wellFormed hW).1 hD hRest cap hCap p hP⟩

end SeLe4n.Kernel
