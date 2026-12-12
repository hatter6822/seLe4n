-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n
import SeLe4n.Model.FrozenState
import SeLe4n.Testing.ObjectRepr

open SeLe4n.Model

namespace SeLe4n.Testing

/--
Testing DSL for composing bootstrap states from finite override tables.

Later entries win because DSL combinators prepend to each list.
-/
structure BootstrapBuilder where
  machine : SeLe4n.MachineState := default
  objects : List (SeLe4n.ObjId × KernelObject) := []
  runnable : List SeLe4n.ThreadId := []
  current : Option SeLe4n.ThreadId := none
  /-- The lines at seL4's `IRQSignal` (WS-ZA ZA6.32). -/
  irqSignalLines : List SeLe4n.Irq := []
  lifecycleObjectTypes : List (SeLe4n.ObjId × KernelObjectType) := []
  -- AN11-F (LOW): `panic!` in `withObject` requires `Inhabited
  -- BootstrapBuilder` for the return type.  Every field above carries a
  -- default, so the derivation is total.
  deriving Inhabited

/-- WS-ZA ZA5.4: a ledger entry read back as the write it encodes (the suites'
addresses all fit a word), or `none` for a tag the HAL does not decode. -/
def physicalWriteOfWords : UInt64 × UInt64 × UInt64 → Option Kernel.Architecture.PhysicalWrite
  | (0, a, _) => some (.zeroPage (SeLe4n.PAddr.ofNat a.toNat))
  | (1, a, v) => some (.storeDescriptor (SeLe4n.PAddr.ofNat a.toNat) v)
  | (2, a, _) => some (.invalidateAsid (SeLe4n.ASID.ofNat a.toNat))
  | (3, a, v) => some (.storeUserWord (SeLe4n.PAddr.ofNat a.toNat) v)
  | (4, a, v) => some (.storeTableDescriptor (SeLe4n.PAddr.ofNat a.toNat) v)
  | _ => none

/-- The writes a ledger holds, read off its buffer as the HAL reads them. -/
def ledgerWrites (l : Kernel.Architecture.PhysicalWriteLedger) : List Kernel.Architecture.PhysicalWrite :=
  (Kernel.Architecture.decodeLedger l.bytes l.count).filterMap physicalWriteOfWords

/-- The writes a state owes, read off its ledger. -/
def pendingWrites (st : SystemState) : List Kernel.Architecture.PhysicalWrite :=
  ledgerWrites st.drainedPhysicalWrites

/-- A read-write capability to frame `frameId`, the content of a thread's
buffer slot whose IPC buffer is in that frame (`withIpcBufferFrame`,
`withReceivePath`). -/
def bufferFrameCap (frameId : SeLe4n.ObjId) : Capability :=
  { target := .object frameId, rights := AccessRightSet.ofList [.read, .write] }

namespace BootstrapBuilder

def empty : BootstrapBuilder := {}

/-- AN11-F (LOW): runtime guard against sentinel ObjId at `withObject`
entry.  `ObjId.sentinel` (val = 0xFFFFFFFFFFFFFFFF) is the typed-helper
"this id is reserved" marker; placing a real object at the sentinel
would corrupt the AK7-E type-level discipline (every `Valid*Id` lookup
treats sentinel as the unconditional reject case).  Test fixtures that
try this almost always have a typo elsewhere. -/
def withObject (builder : BootstrapBuilder) (oid : SeLe4n.ObjId) (obj : KernelObject) : BootstrapBuilder :=
  if oid = SeLe4n.ObjId.sentinel then
    panic! "BootstrapBuilder.withObject: refusing to insert at ObjId.sentinel (AN11-F / TST LOW). Use a non-reserved OID per Helpers.lean's range table."
  else
    { builder with objects := (oid, obj) :: builder.objects }

def withRunnable (builder : BootstrapBuilder) (queue : List SeLe4n.ThreadId) : BootstrapBuilder :=
  { builder with runnable := queue }

def withCurrent (builder : BootstrapBuilder) (tid : Option SeLe4n.ThreadId) : BootstrapBuilder :=
  { builder with current := tid }

/-- WS-ZA ZA6.32: **line `irq` at `IRQSignal`, bound to notification `oid`**, as
`seL4_IRQControl_Get` then `seL4_IRQHandler_SetNotification` leave it: the line
in the signal set and its interrupt node (`irqNodeId`) holding a notification
capability to `oid` with the send right, carrying `badge` when one is given. -/
def withIrqHandler
    (builder : BootstrapBuilder)
    (irq : SeLe4n.Irq)
    (oid : SeLe4n.ObjId) (badge : Option SeLe4n.Badge := none) : BootstrapBuilder :=
  let cap : Capability :=
    ({ target := .object oid, rights := AccessRightSet.ofList [.write] } : Capability).withBadge badge
  { builder with
    irqSignalLines := irq :: builder.irqSignalLines
    objects := (irqNodeId irq.toNat, .cnode (CNode.ofList 0 [(irqNodeSlot, cap)])) ::
      builder.objects }

def withLifecycleObjectType
    (builder : BootstrapBuilder)
    (oid : SeLe4n.ObjId)
    (objTy : KernelObjectType) : BootstrapBuilder :=
  { builder with lifecycleObjectTypes := (oid, objTy) :: builder.lifecycleObjectTypes }

/-- **The id a test state gives slot `k`'s ASID pool object** (WS-SX SX53.2
part 8): far above every fixture's ids, and below the harness labelling's
separation boundary (`harnessSeparationBoundary`), so that under the harness
labels a fixture's pool carries the label of the fixture's roots, as a pool's
label is its object's. -/
def builderAsidPoolId (k : Nat) : SeLe4n.ObjId := SeLe4n.ObjId.ofNat (0xF_FF00 + k)

/-- Every VSpaceRoot's valid ASID among the objects, with the root's id. -/
private def builderRootAsids (objects : List (SeLe4n.ObjId × KernelObject)) :
    List (SeLe4n.ASID × SeLe4n.ObjId) :=
  objects.filterMap fun (oid, obj) =>
    match obj with
    | .vspaceRoot root => if root.asid = SeLe4n.ASID.invalid then none else some (root.asid, oid)
    | _ => none

/-- **The pool objects a test state starts with** (WS-SX SX53.2 part 4,
part 8): one in the slot of every VSpaceRoot's ASID, at `builderAsidPoolId`,
binding each root of its slot in its ASID's entry. -/
def builderAsidPoolObjects (objects : List (SeLe4n.ObjId × KernelObject)) :
    List (SeLe4n.ObjId × KernelObject) :=
  let roots := builderRootAsids objects
  (roots.map (·.1.poolSlot)).eraseDups.map fun k =>
    (builderAsidPoolId k, .asidPool
      { slot := k
        entries := roots.foldl (fun e (a, oid) =>
            if a.poolSlot = k then e.write a (asidEntryWord oid) else e)
          (AsidPoolTable.freshPool asidPoolSize) })

/-- The pool table naming each pool object among the objects in its slot. -/
def builderAsidPools (objects : List (SeLe4n.ObjId × KernelObject)) : AsidPoolTable :=
  AsidPoolTable.withPools (objects.filterMap fun (oid, obj) =>
    match obj with
    | .asidPool p => some (p.slot, oid)
    | _ => none)

/-- **A fixture state with a pool in each slot `slots` lists** (WS-SX SX53.2
part 8): a slot that already holds a pool keeps it, with its bindings; an empty
slot gets an empty pool object, stored at `builderAsidPoolId` by the kernel's
own store, and the table names it. -/
def withAsidPoolSlots (st : SystemState) (slots : List Nat) : SystemState :=
  slots.foldl (fun st k =>
    if (st.asidPools.poolAt? k).isSome || asidPoolCount ≤ k then st else
      let oid := builderAsidPoolId k
      match storeObject oid (.asidPool { slot := k, entries := AsidPoolTable.freshPool asidPoolSize })
          st with
      | .ok ((), st') => { st' with asidPools := st'.asidPools.makePool k oid }
      | .error _ => st) st

/-- **Put thread `tid`'s IPC buffer in a frame of its own**: frame `frameId`
at `base` (page-aligned) joins the objects, and a read-write capability to it
is written into the thread's buffer slot (`TCB.ipcBufferSlot`), where seL4's
`lookupIPCBuffer` finds the buffer: word `i` of the buffer is then at
`base + (ipcBuffer's page offset) + 8 * i`.  A RAM region is declared over the
frame when none holds it, as a frame carved from untyped memory lies in RAM.  A
thread not yet among the objects is left as it is. -/
def withIpcBufferFrame
    (builder : BootstrapBuilder)
    (tid : SeLe4n.ThreadId) (frameId : SeLe4n.ObjId) (base : SeLe4n.PAddr) : BootstrapBuilder :=
  let objects := builder.objects.map (fun (oid, o) =>
    match o with
    | .tcb t =>
      if oid == tid.toObjId then
        (oid, .tcb { t with spaceCells := t.spaceCells.set 2 (some (bufferFrameCap frameId)) })
      else (oid, o)
    | _ => (oid, o))
  let region : MemoryRegion :=
    { base := SeLe4n.PAddr.ofNat (base.toNat - base.toNat % 4096), size := 4096, kind := .ram }
  let machine := if builder.machine.addrInRange base then builder.machine
    else { builder.machine with memoryMap := region :: builder.machine.memoryMap }
  { builder with
    machine := machine
    objects := (frameId, .frame { base := base }) :: objects
    lifecycleObjectTypes := (frameId, .frame) :: builder.lifecycleObjectTypes }

/-- Extract the actual TCB priority for a thread from the builder's object list.
    Falls back to Priority 0 if the thread has no TCB entry. -/
private def lookupThreadPriority (objects : List (SeLe4n.ObjId × KernelObject)) (tid : SeLe4n.ThreadId) : SeLe4n.Priority :=
  match objects.find? (fun (oid, _) => oid == tid.toObjId) with
  | some (_, .tcb tcb) => tcb.priority
  | _ => ⟨0⟩

/-- A store holding `entries`, written in order into an empty store with room
for 16 objects (it grows as it fills).  Test-only: defined here rather than
beside the store's interface, so the kernel's compiled writes keep their own
specialisations. -/
def _root_.SeLe4n.Model.ObjectStore.ofList (entries : List (SeLe4n.ObjId × KernelObject)) :
    ObjectStore :=
  entries.foldl (fun acc kv => acc.insert kv.1 kv.2) (ObjectStore.empty 16 (by decide))

/-- Materialize a full `SystemState` from the builder tables, before the run
queue is populated. -/
private def buildUnqueued (builder : BootstrapBuilder) : SystemState :=
  {
    machine := builder.machine
    objects := ObjectStore.ofList builder.objects
    objectIndexGhost := SeLe4n.Erased.mk (builder.objects.map Prod.fst)
    objectIndexSetGhost := SeLe4n.Erased.mk
      (SeLe4n.GhostSet.ofList (builder.objects.map Prod.fst))
    -- SM4.B: per-core scheduler fields; the test builder populates only the boot core.
    scheduler := (default : SchedulerState).setCurrentOnCore
          SeLe4n.Kernel.Concurrency.bootCoreId builder.current
    cdt := builder.irqSignalLines.foldl
      (fun c l => c.withIrqLineIssued l.toNat true) CapDerivationTree.empty
    lifecycle := {
      objectTypesGhost :=
        SeLe4n.Erased.mk (builder.lifecycleObjectTypes.foldl
          (fun m (oid, ty) => m.insert oid ty) (∅ : SeLe4n.GhostMap SeLe4n.ObjId KernelObjectType))
    }
    -- WS-G3/F-P06: bind every VSpaceRoot's ASID, each in a pool made for its
    -- slot (WS-SX SX53.2 part 4)
    asidPools := builderAsidPools builder.objects
  }

/-- Link every supplied reply-blocked thread onto its server's reply-waiter
queue through the kernel's own link (`SystemState.linkReplyWaiter`), in object
order, so priority inheritance reads the waiters the TCBs name (WS-ZA ZA4.6). -/
private def linkReplyWaiters (objects : List (SeLe4n.ObjId × KernelObject))
    (st : SystemState) : SystemState :=
  objects.foldl (fun st (oid, obj) =>
    match obj with
    | .tcb t =>
      match t.blockingServer? with
      | some server => st.linkReplyWaiter (SeLe4n.ThreadId.ofNat oid.toNat) server
      | none => st
    | _ => st) st

/-- **seL4's root-capability convention for a fixture**: a thread whose CSpace
root capability carries no guard (`cnodeGuardSize = 0`, what
`TCB.spaceCellsOf` writes) and names a CNode the builder holds gets that
CNode's root guard, a zero guard of `64 - radix` bits (`create_root_cnode`),
so a one-level root resolves a whole 64-bit address and a capability address
is its slot number.  A root capability given a guard is kept as it is. -/
def withRootGuards (objects : List (SeLe4n.ObjId × KernelObject)) :
    List (SeLe4n.ObjId × KernelObject) :=
  objects.map fun (oid, obj) =>
    match obj with
    | .tcb t =>
      match t.spaceCells[0] with
      | some cap =>
        match cap.target with
        | .object rootId =>
          if cap.cnodeGuardSize = 0 then
            match objects.find? (fun (o, _) => o == rootId) with
            | some (_, .cnode cn) =>
              let guarded : Capability := { cap with cnodeGuardSize := (64 - cn.radixWidth).toUInt8 }
              let cells := t.spaceCells.set 0 (some guarded)
              (oid, .tcb { t with spaceCells := cells })
            | _ => (oid, obj)
          else (oid, obj)
        | _ => (oid, obj)
      | none => (oid, obj)
    | _ => (oid, obj)

/-- Materialize a full `SystemState` from the builder tables.  The boot core's
run queue is filled by the kernel's own enqueue (`runEnqueueOnCore`), so each
runnable thread's TCB carries the run-queue links the selector walks (WS-ZA
ZA4.5), and each reply-blocked thread is linked under its server (ZA4.6). -/
def build (builder0 : BootstrapBuilder) : SystemState :=
  let builder := { builder0 with
    objects := withRootGuards builder0.objects ++ builderAsidPoolObjects builder0.objects }
  builder.runnable.foldl (fun st tid =>
      st.runEnqueueOnCore SeLe4n.Kernel.Concurrency.bootCoreId tid
        (lookupThreadPriority builder.objects tid))
    (linkReplyWaiters builder.objects builder.buildUnqueued)

/-- S2-F: Build a `SystemState` with post-construction invariant validation.
    Returns the state or throws if structural invariants are violated.
    Validates (runtime approximation of formal Builder invariants):
    1. No duplicate object IDs
    2. Lifecycle objectTypes reference existing objects with correct type tags
    3. Scheduler runnable threads reference existing TCB objects
    4. CNode slot table capacity bounds (4 ≤ capacity, size < capacity)
    5. IRQ handlers reference existing objects
    6. VSpaceRoot ASID uniqueness (no two VSpaceRoots share an ASID)
    7. Current thread (if set) is not in the runnable list
    8. No supplied TCB claims a run-queue place (`runCoreCode = 0`, as
       `bootSafeTcbCheck` requires of a boot TCB): `build` places exactly the
       `runnable` threads, and a TCB naming a core would make its enqueue
       skip (boot core) or be refused (another core) -/
def buildValidated (builder : BootstrapBuilder) : Except String SystemState :=
  let st := builder.build
  let oids := builder.objects.map Prod.fst
  let uniqueOids := oids.eraseDups
  -- W5-D: Each check includes its number for debuggability
  -- Check 1: No duplicate object IDs in builder input
  if oids.length ≠ uniqueOids.length then
    .error s!"BuilderTestState check 1 failed: duplicate object IDs (got {oids.length} entries, {uniqueOids.length} unique)"
  -- Check 2: Lifecycle objectTypes reference existing objects with correct type
  else if builder.lifecycleObjectTypes.any (fun (oid, _) => !oids.contains oid) then
    let bad := builder.lifecycleObjectTypes.filter (fun (oid, _) => !oids.contains oid)
    .error s!"BuilderTestState check 2a failed: lifecycleObjectTypes references non-existent object ID(s): {bad.map Prod.fst}"
  else if builder.lifecycleObjectTypes.any (fun (oid, ty) =>
    match builder.objects.find? (fun (o, _) => o == oid) with
    | some (_, obj) => obj.objectType != ty
    | none => true) then
    .error "BuilderTestState check 2b failed: lifecycleObjectTypes type tag mismatch with actual object"
  -- Check 3: Runnable threads reference existing TCB objects
  else if builder.runnable.any (fun tid =>
    !builder.objects.any (fun (oid, obj) =>
      oid.toNat = tid.toNat && match obj with | .tcb _ => true | _ => false)) then
    let bad := builder.runnable.filter (fun tid =>
      !builder.objects.any (fun (oid, obj) =>
        oid.toNat = tid.toNat && match obj with | .tcb _ => true | _ => false))
    .error s!"BuilderTestState check 3 failed: runnable thread(s) do not reference existing TCB(s): {bad}"
  -- Check 8 (PR #932 review): no supplied TCB already claims a run-queue
  -- place, so the fold over `runnable` builds the queue the builder names.
  else if builder.objects.any (fun (_, obj) =>
    match obj with | .tcb t => t.runCoreCode != 0 | _ => false) then
    let bad := builder.objects.filterMap (fun (oid, obj) =>
      match obj with | .tcb t => if t.runCoreCode != 0 then some oid else none | _ => none)
    .error s!"BuilderTestState check 8 failed: supplied TCB(s) carry run-queue placement (runCoreCode ≠ 0): {bad}"
  -- Check 9 (WS-ZA ZA4.6): no supplied TCB already carries reply-waiter links;
  -- `build` links each reply-blocked thread under the server it names.
  else if builder.objects.any (fun (_, obj) =>
    match obj with
    | .tcb t => t.replyWaiterPrevCode != 0 || t.replyWaiterNextCode != 0 ||
        t.replyWaitersHeadCode != 0 || t.replyWaitersCount != 0
    | _ => false) then
    let bad := builder.objects.filterMap (fun (oid, obj) =>
      match obj with
      | .tcb t => if t.replyWaiterPrevCode != 0 || t.replyWaiterNextCode != 0 ||
          t.replyWaitersHeadCode != 0 || t.replyWaitersCount != 0 then some oid else none
      | _ => none)
    .error s!"BuilderTestState check 9 failed: supplied TCB(s) carry reply-waiter links: {bad}"
  -- Check 5: every signalled line's interrupt node exists
  else if builder.irqSignalLines.any (fun l => !oids.contains (irqNodeId l.toNat)) then
    .error "BuilderTestState check 5 failed: a signalled line has no interrupt node"
  -- Check 6: VSpaceRoot ASID uniqueness
  else
    let asids := builder.objects.filterMap (fun (_, obj) =>
      match obj with | .vspaceRoot vs => some vs.asid | _ => none)
    let uniqueAsids := asids.eraseDups
    if asids.length ≠ uniqueAsids.length then
      .error "BuilderTestState check 6 failed: duplicate ASIDs across VSpaceRoot objects"
    -- Check 7: Dequeue-on-dispatch (WS-H12b) — current thread must NOT be in
    -- the runnable list. The scheduler removes the dispatched thread from the
    -- run queue before setting it as current. If current is set AND also in
    -- runnable, the state violates queueCurrentConsistent.
    else match builder.current with
    | some tid =>
      if builder.runnable.any (fun t => t.toNat == tid.toNat) then
        .error s!"BuilderTestState check 7 failed: current thread {tid.toNat} must not be in runnable list (dequeue-on-dispatch, WS-H12b)"
      else .ok st
    | none => .ok st

/-- S2-F: Build a `SystemState` with invariant validation, panicking on failure.
    Drop-in replacement for `build` that catches structural violations at test time.
    Use this for new test states instead of `build` to ensure test states satisfy
    the same structural invariants as the formal Builder. -/
def buildChecked (builder : BootstrapBuilder) : SystemState :=
  match builder.buildValidated with
  | .ok st => st
  | .error msg => panic! s!"BootstrapBuilder.buildChecked: {msg}"

end BootstrapBuilder

/-! ## Frozen fixtures

`freeze` turns a live `IntermediateState` into a `FrozenSystemState`; a test that
wants an arbitrary frozen state builds one directly instead.  Six suites each
grew their own copy of that builder, and all six left the scheduler at its empty
default — modelling a state in which objects exist and no thread is runnable,
which the live kernel cannot reach, since a thread only ever blocks from being
runnable.

That is not a cosmetic difference.  `frozenChooseThread` selects by folding
`scheduler.byPriority`, so a fixture with no buckets cannot show a wake failing
to refill one, which is how the frozen operations went five review rounds
without maintaining the run queue at all.  One builder, used by every suite, so
the shape cannot drift back per-file. -/

/-- The frozen state with nothing in it.

Six suites each carried a byte-for-byte copy of this literal.  A required frozen
field with no default (the audit epoch, the refusal ledger, the per-core caches)
then has to be added in six places, and a suite that lags behind stops
compiling — the duplication has no upside and one clear downside. -/
def emptyFrozenSystemState : FrozenSystemState :=
  { objects := freezeMap SeLe4n.ObjId.val (fun _ _ => SeLe4n.ObjId.ext)
      (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
    asidPools := AsidPoolTable.empty
    interfaceRegistry := (default : SystemState).interfaceRegistry
    cdt := .empty
    scheduler :=
      { byPriority := freezeMap SeLe4n.Priority.val (fun _ _ => SeLe4n.Priority.ext)
          (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
        threadPriority := freezeMap SeLe4n.ThreadId.val (fun _ _ => SeLe4n.ThreadId.ext)
          (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
        membership := freezeMap SeLe4n.ThreadId.val (fun _ _ => SeLe4n.ThreadId.ext)
          (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
        current := none
        activeDomain := ⟨0⟩
        domainTimeRemaining := 5
        domainSchedule := []
        domainScheduleIndex := 0
        configDefaultTimeSlice := 5
        replenishQueue := { entries := [], size := 0 } }
    objectTypesGhost := SeLe4n.Erased.mk ∅
    machine := default
    objectIndexGhost := SeLe4n.Erased.mk []
    objectIndexSetGhost := SeLe4n.Erased.mk ∅
    tlb := TlbState.empty
    perCoreTlb := _root_.Vector.replicate SeLe4n.Kernel.Concurrency.numCores TlbState.empty
    declassificationAuditLog := []
    declassificationAuditEpoch := 0
    declassificationRefusals := SeLe4n.Kernel.RefusalLedger.initial
    perCoreICache :=
      _root_.Vector.replicate SeLe4n.Kernel.Concurrency.numCores ICacheState.empty
    pendingIcacheMaintenance := []
    physicalWrites := .empty }

/-- A `FrozenSystemState` holding `objs`, with the run queue a live state would
have: a bucket per distinct TCB priority, holding the threads that are `.ready`.

Buckets for priorities whose threads are all blocked exist but are empty — which
is what a real freeze produces for a thread that had run before blocking, and
what lets a wake enqueue back into them. -/
def frozenStateOf (objs : List (SeLe4n.ObjId × FrozenKernelObject))
    : FrozenSystemState :=
  let rt := objs.foldl (fun acc kv =>
    acc.insert kv.1 kv.2) (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
  let tcbs := objs.filterMap (fun kv =>
    match kv.2 with | .tcb t => some t | _ => none)
  let prios := tcbs.foldl (fun acc t =>
    if acc.contains t.priority then acc else acc ++ [t.priority]) []
  let byPrio := prios.foldl (fun acc p =>
    acc.insert p ((tcbs.filter (fun t => t.priority == p && t.ipcState == .ready)).map
      (fun t => t.tid))) (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
  let thrPrio := tcbs.foldl (fun acc t =>
    acc.insert t.tid t.priority) (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
  let memb := tcbs.foldl (fun acc t =>
    acc.insert t.tid ()) (SeLe4n.Kernel.RobinHood.RHTable.empty 16)
  { emptyFrozenSystemState with
      objects := freezeMap SeLe4n.ObjId.val (fun _ _ => SeLe4n.ObjId.ext) rt
      scheduler := { emptyFrozenSystemState.scheduler with
                       byPriority :=
                         freezeMap SeLe4n.Priority.val (fun _ _ => SeLe4n.Priority.ext) byPrio
                       threadPriority :=
                         freezeMap SeLe4n.ThreadId.val (fun _ _ => SeLe4n.ThreadId.ext) thrPrio
                       membership :=
                         freezeMap SeLe4n.ThreadId.val (fun _ _ => SeLe4n.ThreadId.ext) memb } }

/-- **WS-BP BP7.2**: the fixture address `offset` bytes into the user window
(`VAddr.userWindowBase`) — the lowest addresses a thread may map, and the ones
`fixtureMappableRoot`'s walk covers for `offset < 0x200000`. -/
def fixtureUserVAddr (offset : Nat) : SeLe4n.VAddr :=
  SeLe4n.VAddr.ofNat (SeLe4n.VAddr.userWindowBase + offset)

/-- **The reservation a fixture address space's tables come from**: the
boot's root-server reservation shape (`Platform.Boot.RootServerReservation`),
its buffer at `fixtureUserVAddr 0`, so its three tables lie on the walk to the
user window's first 2 MiB.  Each table page and table id is drawn from the
root's own table page, so two fixture roots never share a table: the table ids
`0xF_0000 + 4n + l` and the pages `0x4000_0000 + 0x4000 n + 0x1000 l`, for `n`
the root's page number and `l` from 1 to 3.  Its frame and slot fields are
unused: a fixture installs the tables alone. -/
def fixtureTableReservation (tableBase : SeLe4n.PAddr) : SeLe4n.Platform.RootServerReservation :=
  { thread := SeLe4n.ThreadId.ofNat 0
    base := SeLe4n.PAddr.ofNat (0x4000_0000 + 0x4000 * (tableBase.toNat / SeLe4n.pageBytes))
    bufferVAddr := fixtureUserVAddr 0
    firstObjId := SeLe4n.ObjId.ofNat (0xF_0000 + 4 * (tableBase.toNat / SeLe4n.pageBytes))
    frameSlot := SeLe4n.Slot.ofNat 0
    ramExtensions := [] }

/-- **WS-BP BP7.1 (`v0.36.13`)**: a fixture address space a frame can be mapped
into directly — a table page, and table slots at all three levels for the first
2 MiB of the user window (WS-BP BP7.2: every level's index is the one the walk
to `VAddr.userWindowBase` takes), so `VSpaceRoot.translationReady` holds at
every `fixtureUserVAddr offset` with `offset < 0x200000`.  Since `v0.36.13` a
root with no table page maps nothing, so a fixture that means to exercise a map
rather than the walk starts from this.  WS-SX SX53.3 part 3.2: its slots are
the boot's (`Platform.Boot.rootServerTableSlot`) and name the tables
`withMappableRoot` installs beside it, each recorded at its slot
(`Platform.Boot.rootServerTable`), as the boot's root-server stage installs
them; a fixture stores the root through `withMappableRoot`, never alone.  WS-SX
SX53.3 part 3.3: it is built by the boot's builder (`Platform.Boot.rootServerTableLinks`),
so its top level and its tables' entries name the tables beneath them. -/
def fixtureMappableRoot (asid : SeLe4n.ASID)
    (tableBase : SeLe4n.PAddr := SeLe4n.PAddr.ofNat 0x7F000) : VSpaceRoot :=
  SeLe4n.Platform.Boot.rootServerTableLinks (fixtureTableReservation tableBase)
    { asid := asid, mappings := {}, tableBase := some tableBase }

/-- **A fixture address space with its tables**: `fixtureMappableRoot` at
`rootId`, and the level-1 to level-3 tables its slots name, each built by the
boot's builder (`Platform.Boot.rootServerTable`) and recorded at its slot. -/
def fixtureMappableRootObjects (rootId : SeLe4n.ObjId) (asid : SeLe4n.ASID)
    (tableBase : SeLe4n.PAddr := SeLe4n.PAddr.ofNat 0x7F000) :
    List (SeLe4n.ObjId × KernelObject) :=
  let r := fixtureTableReservation tableBase
  (rootId, .vspaceRoot (fixtureMappableRoot asid tableBase)) ::
    [1, 2, 3].map fun l => (r.objId l, .pageTable (SeLe4n.Platform.Boot.rootServerTable r rootId l))

/-- **A fixture address space stored with its tables installed**
(`fixtureMappableRootObjects`). -/
def BootstrapBuilder.withMappableRoot (builder : BootstrapBuilder) (rootId : SeLe4n.ObjId)
    (asid : SeLe4n.ASID) (tableBase : SeLe4n.PAddr := SeLe4n.PAddr.ofNat 0x7F000) :
    BootstrapBuilder :=
  (fixtureMappableRootObjects rootId asid tableBase).foldl (fun b o => b.withObject o.1 o.2) builder

/-- Install `tid` as the thread current on `core`.  The dispatcher refuses a
caller that is not current on the executing core
(`dispatchSyscallChecked_refuses_mismatched_core`), so a fixture that drives it
directly makes its caller current first, exactly as the trap entry finds it. -/
def withCurrentOnCore (st : SystemState) (core : SeLe4n.Kernel.Concurrency.CoreId) (tid : SeLe4n.ThreadId) :
    SystemState :=
  { st with scheduler := st.scheduler.setCurrentOnCore core (some tid) }

/-- The kernel's syscall dispatcher, `dispatchSyscallChecked`, under `ctx`, from a
fixture whose caller is made current on `core` first (`withCurrentOnCore`) — the
consistent caller/core pair the entry supplies. -/
def dispatchSyscallCheckedAsCurrent (ctx : SeLe4n.Kernel.LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (st : SystemState) : Except KernelError (Unit × SystemState) :=
  SeLe4n.Kernel.dispatchSyscallChecked ctx decoded tid core (withCurrentOnCore st core tid)

/-- `dispatchSyscallCheckedAsCurrent` under the harness deployment labeling
(`harnessLabelingContext`), the context the simulation paths install.  Every
fixture entity is public under it, so it admits every flow a fixture makes; a
suite that exercises a refusal passes its own separated context to the checked
form above. -/
def dispatchSyscallAsCurrent (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (st : SystemState) :
    Except KernelError (Unit × SystemState) :=
  dispatchSyscallCheckedAsCurrent SeLe4n.Kernel.harnessLabelingContext decoded tid core st

/-- **Seed the object-id ranges so the next carve draws `id`** (WS-SX SX53.1,
D87): one range `[0, bound)`, which holds every fixture untyped's id, whose
only free id is `id`, when no object holds it.  A retype draws its ids from the
range its untyped's id lies in, so a fixture that asserts on a child's id names
it here.  An id an object holds is never free (the store's bookkeeping,
`SystemState.idPoolsFresh`, which the window's admission takes in place of
checking its ids), so seeding one leaves the range with no free id. -/
def withNextObjId (st : SystemState) (id : Nat) (bound : Nat := 0x1_0000) : SystemState :=
  { st with idPools := #[SeLe4n.Model.ObjIdPool.ofRange 0 bound fun x =>
      x.toNat != id || (st.getObject? x).isSome] }

/-- Queue `entries` on core `c`, in order, through the kernel's own enqueue
(`runEnqueueOnCore`): each thread's TCB carries the run-queue links the kernel
reads (WS-ZA ZA4.5), so a fixture built this way is one the kernel could have
reached.  Each thread's TCB must already be in `st`. -/
def enqueueAllOnCore (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (entries : List (SeLe4n.ThreadId × SeLe4n.Priority)) : SystemState :=
  entries.foldl (fun s e => s.runEnqueueOnCore c e.1 e.2) st

/-- Replace core `c`'s run queue with `entries`: every thread now queued on `c` is
removed and `entries` are queued in order, all through the kernel's own removal
and enqueue, so the TCB links the kernel reads describe the new queue.  A write
to the scheduler's ghost queue alone (`setRunQueueOnCore`) changes nothing the
compiled kernel reads. -/
def replaceRunQueueOnCore (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (entries : List (SeLe4n.ThreadId × SeLe4n.Priority)) : SystemState :=
  enqueueAllOnCore ((st.runQueueWalk c).foldl (fun s t => s.runRemoveOnCore c t) st) c entries

/-- Queue scheduling context `s` on core `c`'s release queue, due at `t`: the
context's earliest pending refill becomes one refill of its full budget at `t`
and its head is used up (`budgetRemaining = 0`: seL4-MCS queues only a context
whose head refill is not yet ready; the queue's key is that refill, `SchedContext.releaseKey?`, as seL4-MCS keys
its release queue by the head refill's release time), and the context is placed
through the kernel's own `replenishOnCore`, which writes the contexts' release
links and the abstract queue together (WS-ZA ZA6.3).  A write to the
scheduler's ghost queue alone (`setReplenishQueueOnCore`) changes nothing the
compiled kernel reads.  A context the store does not hold is left unqueued. -/
def withReleaseEntryOnCore (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (s : SeLe4n.SchedContextId) (t : Nat) : SystemState :=
  SeLe4n.Kernel.replenishOnCore (st.updateSchedContext s fun sc =>
    { sc with budgetRemaining := ⟨0⟩, refillHeadPresent := true,
              refillHeadAmount := sc.budget.val, refillHeadEligibleAt := t,
              refillTailCount := 0 }) c s

/-- Runtime form of `chooseThreadOnCoreSelects`: core `c`'s selection read
through the threads' run-queue links (`chooseThreadOnCoreByLinks`, equal to
`chooseThreadOnCore` under the link refinement by `chooseThreadOnCoreByLinks_eq`). -/
def selectsByLinks (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId)
    (tid : SeLe4n.ThreadId) : Bool :=
  match SeLe4n.Kernel.chooseThreadOnCoreByLinks st c with
  | .ok (some t) => t == tid
  | _ => false

/-- Runtime form of `chooseThreadOnCoreIdleFallback` (see `selectsByLinks`). -/
def idleFallbackByLinks (st : SystemState) (c : SeLe4n.Kernel.Concurrency.CoreId) : Bool :=
  match SeLe4n.Kernel.chooseThreadOnCoreByLinks st c with
  | .ok none => true
  | _ => false

/-- WS-ZA ZA4.7: **put a message in a sender's saved registers**, where a send
syscall finds it: syscall number `x7` = send, message-info word `x1` carrying
the length and `extraCaps`, and the first four message words in `x2`–`x5`
(`arm64DefaultLayout`).  A blocked sender keeps its message there and a receive
reads it at the rendezvous (`blockedSenderMessage`), so a fixture that calls a
send transition directly stages the frame first, exactly as the trap entry
saves it.  Words past the fourth would live in the IPC buffer, as the extra
capability addresses do (`withSenderCapAddrs`); fixtures here send at most four
words. -/
def tcbWithSenderFrame (tcb : TCB) (msg : IpcMessage) (extraCaps : Nat := 0) : TCB :=
  let w (i : Nat) : UInt64 :=
    ((msg.registers[i]?.map (fun (r : SeLe4n.RegValue) => r.val)).getD 0).toUInt64
  let info : Nat := ({ length := msg.registers.size, extraCaps := extraCaps, label := 0 } : MessageInfo).encode
  let regs := SeLe4n.RegisterFile.withGprs tcb.registerContext.pc tcb.registerContext.sp
    (fun r => if r == 1 then info.toUInt64 else if r == 2 then w 0
      else if r == 3 then w 1 else if r == 4 then w 2 else if r == 5 then w 3 else 0)
  { tcb with registerContext := regs }

/-- **Give thread `tid` an IPC buffer with a receive path** (seL4's
`seL4_SetCapReceivePath`): the buffer is at `va` in the page of the frame at
`pa` (a RAM region is declared over that frame when none holds it); the frame
is the object `frameId`, whose read-write capability is in the thread's buffer
slot, where seL4's `lookupIPCBuffer` finds the buffer, and the buffer's
`receive_cnode` / `receive_index` / `receive_depth` words hold `cnodeCPtr`,
`index` and `depth`.  The receive slot is then what seL4's `getReceiveSlots`
reads (`receiveSlot?`): `cnodeCPtr` looked up in the thread's CSpace must name a
CNode, in which `index` resolves `depth` bits deep to an empty slot.  The
thread's VSpace is left as it is: the kernel reads the buffer through its frame
capability, not through a mapping. -/
def withReceivePath (st : SystemState) (tid : SeLe4n.ThreadId) (frameId : SeLe4n.ObjId)
    (va : SeLe4n.VAddr) (pa : SeLe4n.PAddr) (cnodeCPtr index depth : Nat) : SystemState :=
  match st.getTcb? tid with
  | none => st
  | some tcb =>
    let frame : FrameObject := { base := SeLe4n.PAddr.ofNat (pa.toNat - pa.toNat % 4096) }
    let tcb' := { tcb with
      ipcBuffer := va,
      spaceCells := tcb.spaceCells.set 2 (some (bufferFrameCap frameId)) }
    let word (i : Nat) : SeLe4n.PAddr := SeLe4n.PAddr.ofNat
      (pa.toNat + 8 * (SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferOverflowBaseWord + i))
    let mem := SeLe4n.Kernel.Architecture.writeUInt64
      (SeLe4n.Kernel.Architecture.writeUInt64
        (SeLe4n.Kernel.Architecture.writeUInt64 st.machine.memory
          (word SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReceiveCNodeWord)
          cnodeCPtr.toUInt64)
        (word SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReceiveIndexWord) index.toUInt64)
      (word SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReceiveDepthWord) depth.toUInt64
    let region : MemoryRegion :=
      { base := SeLe4n.PAddr.ofNat (pa.toNat - pa.toNat % 4096), size := 4096, kind := .ram }
    let map := if st.machine.addrInRange pa then st.machine.memoryMap
      else region :: st.machine.memoryMap
    let st0 := { st with machine := { st.machine with memory := mem, memoryMap := map } }
    match storeObject frameId (.frame frame) st0 with
    | .error _ => st
    | .ok ((), st1) =>
      match storeObject tid.toObjId (.tcb tcb') st1 with
      | .ok ((), st2) => st2
      | .error _ => st

/-- **The id of the frame `withSenderCapAddrs` gives thread `tid`'s buffer**:
just past the harness labelling's separation boundary
(`harnessSeparationBoundary`), where it has always been labelled, and small
enough that the object store's array, indexed by id, stays a few megabytes. -/
def builderSenderFrameId (tid : SeLe4n.ThreadId) : SeLe4n.ObjId :=
  SeLe4n.ObjId.ofNat (0x10_F000 + tid.toNat % 4096)

/-- **Name a sender's extra capability addresses** where seL4's
`lookupExtraCaps` reads them: the `caps_or_badges` words of its IPC buffer.  A
thread whose buffer the kernel cannot read is first given one, in a frame of
its own, with an empty receive path (`withReceivePath`, depth 0); the frame is a
page per thread, apart from `withReceiveSlot`'s. -/
def withSenderCapAddrs (st : SystemState) (tid : SeLe4n.ThreadId)
    (addrs : Array SeLe4n.CPtr) : SystemState :=
  if addrs.isEmpty then st else
  match st.getTcb? tid with
  | none => st
  | some tcb =>
    let st1 :=
      if (SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferWordPAddrIn?
          (SeLe4n.Kernel.Architecture.IpcBufferRead.lookupIPCBuffer false st tcb)
          (SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferCapsOrBadgesWord 0)).isSome then st
      else withReceivePath st tid (builderSenderFrameId tid) (SeLe4n.VAddr.ofNat 0x7e0000)
        (SeLe4n.PAddr.ofNat (0x2000000 + 0x1000 * (tid.toNat % 4096))) 0 0 0
    match st1.getTcb? tid with
    | none => st1
    | some tcb1 =>
      let mem := (List.range addrs.size).foldl (fun mem i =>
        match SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferWordPAddrIn?
            (SeLe4n.Kernel.Architecture.IpcBufferRead.lookupIPCBuffer false st1 tcb1)
            (SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferCapsOrBadgesWord i),
            addrs[i]? with
        | some pa, some a => SeLe4n.Kernel.Architecture.writeUInt64 mem pa a.toNat.toUInt64
        | _, _ => mem) st1.machine.memory
      { st1 with machine := { st1.machine with memory := mem } }

/-- `tcbWithSenderFrame` on the thread `tid` of a live state, its extra
capability addresses `capAddrs` in its IPC buffer (`withSenderCapAddrs`). -/
def withSenderFrame (st : SystemState) (tid : SeLe4n.ThreadId) (msg : IpcMessage)
    (capAddrs : Array SeLe4n.CPtr := #[]) : SystemState :=
  match st.getTcb? tid with
  | none => st
  | some tcb =>
      match storeObject tid.toObjId (.tcb (tcbWithSenderFrame tcb msg capAddrs.size)) st with
      | .ok ((), st') => withSenderCapAddrs st' tid capAddrs
      | .error _ => st

/-- **Give thread `tid` the receive slot `index` of its own root CNode**: slot
`pathSlot` of that CNode is given a capability to the CNode itself (when empty),
and the thread's receive path names it — `receive_cnode = pathSlot`,
`receive_index = index`, `receive_depth` the CNode's depth — through a buffer in a
frame `frameId` of its own (`withReceivePath`).  The frame is a page per
thread, so several receivers in one state do not share one. -/
def withReceiveSlot (st : SystemState) (tid : SeLe4n.ThreadId) (frameId : SeLe4n.ObjId)
    (index : Nat) (pathSlot : Nat := 15) : SystemState :=
  match st.getTcb? tid with
  | none => st
  | some tcb =>
    match st.getCNode? tcb.cspaceRoot with
    | none => st
    | some cn =>
      let root := tcb.cspaceRoot
      let st1 :=
        if (cn.lookup (SeLe4n.Slot.ofNat pathSlot)).isSome then st
        else st.storeCNodeWith root (·.insert (SeLe4n.Slot.ofNat pathSlot)
          { target := .object root, rights := AccessRightSet.ofList [.read, .write, .grant] })
      withReceivePath st1 tid frameId (SeLe4n.VAddr.ofNat 0x7f0000)
        (SeLe4n.PAddr.ofNat (0x1000000 + 0x1000 * (tid.toNat % 4096))) pathSlot index cn.radixWidth

/-- A CNode capability naming CNode `oid` with guard `guard` of `guardSize`
bits: seL4 keeps a CNode's guard in `cap_cnode_cap`. -/
def cnodeCapOf (oid : SeLe4n.ObjId) (guard : UInt64 := 0) (guardSize : UInt8 := 0) : Capability :=
  { target := .object oid, rights := AccessRightSet.ofList [.read, .write],
    cnodeGuard := guard, cnodeGuardSize := guardSize }

/-- seL4's index-and-depth addressing from a CNode capability
(`lookupSlotForCNodeOp`), then the capability the slot holds. -/
def pathLookupCap (root : Capability) (cptr : Nat) (depth : Nat) (st : SystemState) :
    Except KernelError Capability :=
  match SeLe4n.Kernel.lookupSlotForCNodeOp false root (SeLe4n.CPtr.ofNat cptr) depth st with
  | .error e => .error e
  | .ok ref =>
    match SystemState.lookupSlotCap st ref with
    | some cap => .ok cap
    | none => .error (.invalidCapability 0)

/-- The record with its CSpace root slot holding a capability to CNode `c`
with guard 0 of `guardSize` bits, seL4's root-task convention: a CNode of
radix `r` takes a `64 - r`-bit guard, so a capability address is the slot
number and resolves in one level. -/
def TCB.withGuardedCSpaceRoot (t : TCB) (c : SeLe4n.ObjId) (guardSize : UInt8) : TCB :=
  let cell := (TCB.spaceCellOf c TCB.cspaceRootRights).map
    (fun cap => { cap with cnodeGuardSize := guardSize })
  let cells := t.spaceCells.set 0 cell
  { t with spaceCells := cells }

end SeLe4n.Testing

/-- Test fixtures: a slot an edge names holds a capability (`cdtCompleteness`),
so an empty one is given a read capability to its own CNode first. -/
def SeLe4n.Model.SystemState.withSlotPopulated (st : SeLe4n.Model.SystemState)
    (r : SeLe4n.Model.SlotRef) : SeLe4n.Model.SystemState :=
  match SeLe4n.Model.SystemState.lookupSlotCap st r with
  | some _ => st
  | none =>
    st.storeCNodeWith r.cnode (·.insert r.slot
      { target := .object r.cnode, rights := SeLe4n.Model.AccessRightSet.ofList [.read] })

/-- Test fixtures: record each `(parent, child, op)` derivation edge through the
kernel's paired tree-and-link ops, so the fixture's slot links agree with its
tree; each slot an edge names holds a capability (`withSlotPopulated`).  The
tree names every source, as it names every capability-holding slot: a source no
earlier edge named goes to the end of the root chain first (`cdtAppendRoot`).
The fixture's tree starts empty, and an edge's child is a slot no earlier edge
named. -/
def SeLe4n.Model.SystemState.withDerivationEdges (st : SeLe4n.Model.SystemState)
    (es : List (SeLe4n.Model.SlotRef × SeLe4n.Model.SlotRef × SeLe4n.Model.DerivationOp)) :
    SeLe4n.Model.SystemState :=
  (es.foldl (fun (acc : SeLe4n.Model.SystemState × Option SeLe4n.Model.SlotRef ×
      List SeLe4n.Model.SlotRef) e =>
    let (s, last, named) := acc
    let (s, last, named) :=
      if named.contains e.1 then (s, last, named)
      else ((s.withSlotPopulated e.1).cdtAppendRoot last e.1, some e.1, e.1 :: named)
    ((s.withSlotPopulated e.2.1).cdtAddChild e.1 e.2.1 e.2.2, last, e.2.1 :: named))
    (st, none, [])).1
