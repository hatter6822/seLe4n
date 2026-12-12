# WS-SX — seL4 ABI fidelity

> **Workstream**: WS-SX (the syscall and invocation ABI made seL4's).
> **Status**: **ACTIVE** — registered at `v0.37.19` (this plan, docs only);
> SX1 landed at `v0.37.20`; SX5 landed at `v0.37.31`; SX6 at `v0.37.32`;
> SX7 at `v0.37.33`, which split its remainder into SX8 and SX28–SX31 (D20);
> SX8 at `v0.37.36` (SX8.1 the conformance table, SX8.2 donation and return,
> SX8.3 label 36 and the unbind of a donated holder, D22), which split its own
> remainder into SX9, SX12 and SX25 (D32). The rows after SX8 were renumbered then:
> SX9–SX17 became SX12–SX20. SX9 landed at `v0.37.38` (the two-run theorem, the
> conformance rows, the bind-gate heap steps that SX9.3 substitutes); it added a row, SX10 (the binding-labels invariant,
> D36, D37), and SX10–SX20 became SX11–SX21. SX10 landed at `v0.37.39`, wrapped
> at its validated point (D38: the boot base case, the owner clause, the slot
> toolkit); its remainder became SX11 (blocked threads carry their endpoint's
> label) and SX12 (the equal-binding-labels invariant, completed), and SX11–SX21
> became SX13–SX23; the decisions below cite the new numbers. SX11 landed at
> `v0.37.40` (blocked threads carry their endpoint's label, at boot and across
> every committing entry). When the binding-invariant row started, its reply
> path met the origin redirect, which no clause of the invariant covers; the
> redirect row runs first (D39), so the two rows swapped: the redirect deleted
> is SX12 and the equal-binding-labels invariant completed is SX13. SX12 landed
> at `v0.37.41` (the pop gives the context to the answered caller; the origin
> fields deleted). SX13 landed at `v0.37.42`, wrapped at its validated point
> (D40: the binding grow and the binding-words leaf lemmas); its remainder
> became SX14 (the frame family threaded, the pops as labelled steps), SX17
> (the creating sites) and SX18 (the premise moved, the refusals deleted), and
> SX14–SX23 became SX17–SX26. SX14 landed at `v0.37.43` (the cancel pops to the
> frame's recorded caller, D41), wrapped at its validated point; its remainder
> became SX15 (the binding siblings and the one-slot grow toolkit) and SX16 (the
> frame family threaded, the pops as labelled steps) (D42), and SX15–SX26
> became SX17–SX28. SX15 landed at `v0.37.44` (the binding siblings, the
> finalisation's binding shrink and the one-slot grow toolkit). SX16 landed at
> `v0.37.45` (the frame family threaded with the binding words, the pops as
> labelled steps). SX17 landed at `v0.37.46` (the creating sites' label
> equations proved from their gates and SX11's waiters). SX18 landed at
> `v0.37.47`, wrapped at SX18.1 (D44: the premise moved to the standing
> per-state slot); the notification lend's label check stays until the
> notification waiters' labels are carried (D43); its remainder became SX19
> (the Call lend's refusal deleted, the lend parameter retired), SX20
> (notification label coherence carried) and SX21 (the notification lend's
> check deleted), and SX19–SX28 became SX22–SX31. SX19 landed at
> `v0.37.48` (the Call lend's refusal deleted as unreachable, the lend
> parameter retired). When SX20 started, its measurement found that no carried
> frame keeps what coherence reads, so the records view is extended first
> (D45): SX20 became the records view extended, landed at `v0.37.49`;
> coherence carried became SX21 and the notification lend's check deleted
> SX22, and SX22–SX31 became SX23–SX32. SX21 landed at `v0.37.50` (the
> label part of coherence carried across every committing entry, D46); the
> queue arms' teardown projection, which does not fall out of it, became
> SX22.2. SX22 landed at `v0.37.51`, wrapped at SX22.1 (D47: the notification
> lend's check deleted as unreachable at its four sites); SX22.2's measurement
> found that no carried frame keeps an endpoint queue's links, so its remainder
> became SX23 (the records view extended with the endpoint queue links) and
> SX24 (the endpoint queue links' labels carried, the queue arms' teardown
> projection discharged), and SX23–SX32 became SX25–SX34. SX23 landed at
> `v0.37.52` (the records view extended with the endpoint queue links; their
> writers are endpoint-queue frames, core frames that keep the notification
> queues). SX24 landed at `v0.37.53` (the endpoint queue links'
> labels carried beside the waiters' and the notifications', and the queue
> arms' teardown projection discharged from them: the cancellation's
> non-interference takes no `hTeardownProj`). SX25's measurement put one
> composed ReplyRecv path over all 90 shapes at 6–8 sessions against 3, so it
> was wrapped before the bulk (D48): SX25 keeps the reply leg over the five
> arms and the composed blocking receive, its remainder became SX26 (the
> Send-take leg composed) and SX27 (the Call take, and the composed path's
> acceptance), and SX26–SX34 became SX28–SX36. SX25 landed at `v0.37.54` (one
> in-place reply leg over every reply arm, the composed blocking receive for
> every answer and length under one `_eq`, the held arm reachable in place,
> and the blocking per-arm modules retired). SX26 landed at `v0.37.55` (the
> Send-take leg composed over every reply arm, answer and length under one
> `_eq`, the per-arm take modules retired; the QEMU steps of eight take shapes
> with no scenario to build on carried to SX27.1). SX27's measurement put its
> remaining Call-take shapes at about 4.5–5.5 sessions against 2–3, so it was
> wrapped (D49): SX27 keeps the Call take composed and the composed path's
> acceptance, its remaining QEMU scenarios and the context-holding server's
> measurement became a new SX28, and SX28–SX37 became SX29–SX38. SX27
> landed at `v0.37.56`. SX28's measurement found the context-holding server's
> Call take reachable and allocating on the rendezvous, unlinked and unheld
> arms, with QEMU work beside it, so it was wrapped (D50): SX28 keeps that
> Call take in place (measured at 3.25–4.25 sessions against 2, kept whole)
> and its QEMU steps, the remaining QEMU scenarios became a new SX29, and
> SX29–SX38 became SX30–SX39. During SX28 the general path's table copy was
> traced to the refusal wrappers, and by the owner's ruling (D50, 2026-11-26)
> their sweep became a new SX29, with ReplyRecv moved to seL4's order, and
> SX29–SX39 became SX30–SX40. SX28 landed at `v0.37.57`. SX29's measurement put the sweep at about 17–24
> sessions, so by the owner's ruling (D51, 2026-11-26) SX29 keeps ReplyRecv in
> seL4's order with its legs' checks first, the gate became a new SX30, the
> rest of the sweep became WS-CK after WS-SX, and SX30–SX40 became SX31–SX41.
> SX29 ran past its estimate with the composite still waiting on the owner,
> so it was wrapped at its validated legs (D52): SX29 keeps the legs checks
> first, the composite in seL4's order became a new SX30, and SX30–SX41
> became SX31–SX42. SX29 landed at `v0.37.58`.
> SX30's measurement found that the composite answers its caller last, so
> SX30 was split (D53): SX30 moves the answer into the reply step, the
> refusals in seL4's order became a new SX31, and SX31–SX42 became SX32–SX43.
> SX30 was wrapped again (D54): SX30 lands the commutation toolkit and the
> answer-first equality, the switch became a new SX31, and SX31–SX43 became
> SX32–SX44.
> SX30 was wrapped at its toolkit (D55): the rest of the toolkit and the
> answer-first equality became a new SX31, and SX31–SX44 became SX32–SX45.
> SX30 landed at `v0.37.59`.
> SX33 was wrapped at its validated pieces (D61): the refusal-carrying
> composite and its wrappers became a new SX34, and SX34–SX45 became
> SX35–SX46. SX33 landed at `v0.37.62`.
> SX34 found ReplyRecv's receive capability resolved before the reply (D63):
> its fix became a new SX35, and SX35–SX46 became SX36–SX47.
> SX34 ran past its stop line, so it was wrapped at its validated point (D64):
> the install checked first and the C bound became a new SX35, and SX35–SX47
> became SX36–SX48. SX34 landed at `v0.37.63`, and SX35 at `v0.37.64`.
> SX36 found the donation push's no-refusal claim unproven and false over
> today's invariants (D65): its proof under a new invariant, no orphan frames,
> became a new SX37, and SX37–SX48 became SX38–SX49.
> SX36 was wrapped at its validated point (D66): the allocation-free
> after-reply route and its QEMU scenarios became a new SX38, and SX38–SX49
> became SX39–SX50. SX36 landed at `v0.37.65`.
> SX37 found D65's invariant false on reachable states (D67): seL4's unbind,
> suspend and reply leave linked frames no context heads, so SX37 was restated
> as the push's freshness theorem. SX37 landed at `v0.37.66`, and SX38 at `v0.37.67`.
> SX39's gate reads the IR call graph of the committing exports and decides
> each closure application by the argument types the compiler records (D68).
> Its measurement found compiled specifications no kernel root reaches, so the
> owner added a new SX40, specifications never compile (D69), and SX40–SX50
> became SX41–SX51. SX39 landed at `v0.37.69`.
> SX41 landed at `v0.37.71`: every take shape of the composed path has a
> QEMU heap-gate step. SX42 was narrowed to PageTable_Unmap's teardown under
> D32, its stale frame records proven dead (D71); per-frame W^X became a new
> SX43, sticky (D72), and SX43–SX51 became SX44–SX52. SX42 landed at
> `v0.37.72`.
> SX45's measurement put the Running state per core at about 9–16 sessions
> against its 1–2, and found its self-suspend text against seL4 (D73): SX45
> keeps the call answered by nothing, the Running state became a new SX46,
> the boot's bound contexts a new SX47 and the unschedulable unbound thread a
> new SX48, and SX46–SX52 became SX49–SX55 (the lock-set ceiling SX54, the
> closure SX55).
> SX46–SX55 were measured at about 55–69 sessions, two rows were inserted
> after SX45 (the dead and duplicate theorems SX46, the transport families
> SX47), and the rest split into SX48–SX72, with four rows corrected against
> seL4 (D74).
> SX46 wrapped at its gate, its first wave and the warnings (D75); its
> remainder became four rows, SX47–SX50, and SX47–SX70 became SX51–SX74 (the
> lock-set ceiling SX73, the closure SX74).
> SX49 re-audited every theorem SX46–SX49 deleted and restored the claims
> (D76); its prose rewrite became a new SX51, and SX51–SX74 became SX52–SX75
> (the lock-set ceiling SX74, the closure SX75).
> SX49's second pass decided helper and guarantee by the constants of each
> statement (D77), and a row after SX50 became the code map's name resolution
> matched to Lean's: SX51–SX75 became SX52–SX76 (the lock-set ceiling SX75,
> the closure SX76).
> SX50 found the catch-all non-interference theorems to be one statement, and
> the owner added a row after it (D78): non-interference stated over the
> operation is the new SX51, and SX51–SX76 became SX52–SX77 (the lock-set
> ceiling SX76, the closure SX77).
> SX50 found the lock inventory describing occupancy bounds as wait times
> (D79): lock admission bounds for the ticket lock and RwLock readers are the
> new SX52, and SX52–SX77 became SX53–SX78 (the lock-set ceiling SX77, the
> closure SX78).
> SX51 gated the class SX50 found, every listed claim stating its subject, and
> wrapped after the gate (D80): its non-interference restatement is the new
> SX52, ahead of the lock admission bounds, which became SX53 (the owner
> thread's ordering); the claims restated over their subject are a new SX54,
> and SX53–SX78 became SX55–SX80 (the lock-set ceiling SX79, the closure SX80).
> SX52 part 3 found the capability-only arms ungated, and the owner ruled for
> seL4's authority policy (D81): SX52 keeps the arm lifts, the authority policy
> and `pas_refined` are a new SX53, the dispatch and entry theorems and the
> catch-alls (formerly SX52.2 and SX52.3) a new SX54, and SX53–SX80 became
> SX55–SX82 (the lock-set ceiling SX81, the closure SX82).
> **Baseline**: the tree at `v0.37.18` (WS-UC UC5). Every `file:line` below was
> read against it.
> **Rows**: SX1–SX82, numbered in the order they are implemented, one PR each.
> Each row consumes only lower-numbered rows. A row that changes a transition
> carries the proofs that cover it. No two rows run in parallel.
> **Decisions**: D1–D32, D34, D36–D80 (§3). D1–D17 are each **default taken; owner card open**;
> D7 follows the owner's standing rule (implement seL4's behaviour, never defer
> it). D18–D21 were decided by the owner when SX7 closed; D22 when SX8 started;
> D23–D32 during SX8; D34 when SX9 started; D36 and D37 during SX9; D38 during SX10; D39 when the binding-invariant row
> started; D40 during SX13 (confirmed by the owner's merge of PR #1101); D41 and D42 during SX14
> (each confirmed by the owner, 2026-11-24); D43 and D44 during SX18 (the owner's,
> 2026-11-24); D45 during SX20 (the owner's, 2026-11-24); D46 during SX21
> (default taken, 2026-11-25); D47 during SX22 (SX22's wrap under the owner's D32 rule,
> 2026-11-25); D48 during SX25 (SX25's wrap under the same rule, 2026-11-25); D49 during
> SX27 (SX27's wrap under the same rule, 2026-11-25); D50 during SX28 (SX28's
> wrap under the same rule, and the owner's ruling, 2026-11-26); D51 during
> SX29 (the owner's rulings on its measurement, 2026-11-26); D52 during SX29
> (SX29's wrap under the owner's D32 rule, 2026-11-26); D53–D60 during SX30–SX33;
> D61 during SX33 (SX33's wrap under the owner's D32 rule, 2026-11-26); D62 and
> D63 during SX34 (the coordinator's rulings, 2026-11-27); D64 during SX34
> (SX34's wrap under the owner's D32 rule, 2026-11-27); D65 during SX36 (the
> owner's, 2026-11-28); D66 during SX36 (SX36's wrap under the owner's D32
> rule, 2026-11-28); D67 during SX37 (the owner's "Freshness theorem",
> 2026-11-28); D68 during SX39 (the coordinator's rulings on its design,
> 2026-11-28); D69 during SX39 (the owner's "Sweep and gate", 2026-11-28); D73 during SX45 (the owner's rulings on its measurement, 2026-11-30); D74 after SX45 (the coordinator's ruling on the remaining rows' measurement, 2026-11-30); D75 during SX46 (the coordinator's ruling relaying the owner, 2026-11-30); D76 during SX49 (the owner's "Restore claims", 2026-12-01); D77 during SX49 (the coordinator's rulings on the re-audit, 2026-12-01); D78 during SX50 (the owner's, 2026-12-02); D79 during SX50 (the coordinator's ruling on the owner's question, 2026-12-02); D80 during SX51 (the owner's, 2026-12-02).
> **Supersedes**: the "Next PR" scope in
> `docs/agent_guide/WORKSTREAM_CONTEXT.md` (the root task's boot IPC buffer
> and the guard in the capability with `CNode_Mutate`). Both are rows here
> (SX5, SX2 and SX70). Neither was debt, and neither is now.

## 1. The problem

The kernel's transitions follow seL4. Its ABI does not, in seven places.

- **Errors carry no data.** `KernelError` is a 61-code enum
  (`SeLe4n/Model/KernelError.lean:54`). An error frame is the label alone,
  with length 0 (`SeLe4n/Kernel/Architecture/SyscallReturn.lean:1514`). seL4
  returns a payload in the message registers (`setMRs_syscall_error`,
  `src/object/tcb.c:2091`; `setMRs_lookup_failure`, `src/api/faults.c:29`).
- **Lookups report no lookup fault.**
  - The resolver (`resolveCapAddress`, `SeLe4n/Kernel/Capability/Operations.lean:197`)
    answers `illegalState`, `invalidCapability` or `objectNotFound`.
  - It never stops at a non-CNode capability.
  - It resolves at the root CNode's `depth`, not at 64 (`SeLe4n/Platform/FFI.lean:3085`).
  - UC4 added a second, CNode-only walk beside it (`resolveCNodeOpAddress`, `:328`).
  - seL4 has one resolver: `resolveAddressBits` (`src/kernel/cspace.c:126`).
- **The guard is in the object.** `CNode` holds `guardWidth`, `guardValue` and
  `depth` (`SeLe4n/Model/Object/Types.lean:4210`). seL4's `cnode_cap` holds the
  guard (`include/object/structures_64.bf:71`).
- **The syscall set is not seL4's.**
  - The tree has 47 syscall numbers, one per operation (`Types.lean:4683`).
  - seL4-MCS has 11 (`libsel4/include/api/syscall.xml`, `api-mcs`).
  - seL4 selects an object operation by the invoked capability's type and the
    message label.
  - The tree reads `Recv`'s reply capability from message register 0
    (`SeLe4n/Kernel/Architecture/RegisterDecode.lean:1190`). seL4 reads it
    from `replyRegister` = x6 (`include/arch/arm/arch/64/mode/machine/registerset.h:112`).
- **Capability arguments are words.** Invocations take CPtr words
  (`SeLe4n/Kernel/Architecture/SyscallArgDecode.lean:216`, `:276`, `:300`,
  `:1428`, `:1455`, `:1554`, `:1575`, `:1593`, `:2012`, `:2110`, `:2142`).
  seL4 passes them as extra capabilities, looked up at decode
  (`lookupExtraCaps`, `tcb.c:386`).
- **The thread state model has no Restart, and timeouts unblock blocked IPC.**
  - A cancelled IPC returns `ipcCancelled`.
  - A blocked thread whose budget expires is taken off its queue with
    `ipcTimeout` (`timeoutThread`, `SeLe4n/Kernel/IPC/Operations/Timeout.lean:511`).
  - seL4 restarts the syscall (`ThreadState_Restart`) and raises a timeout
    fault to the thread's timeout handler (`SetTimeoutEndpoint`). Neither
    exists here, and neither does `SetSchedParams`.
- **The root task's IPC buffer is not built by the boot.**
  - The QEMU exerciser gets one from nine kernel invocations after boot
    (`qemuVirtExerciserRootInvoke`, `SeLe4n/Platform/QemuVirt/Exerciser.lean:289`).
    No bundle proof covers them.
  - seL4's boot builds it (`create_ipcbuf_frame_cap`, `src/kernel/boot.c:303`).
- **The CNode invocation set is short.**
  - Missing: Mutate, Rotate and CancelBadgedSends.
  - Delete and Revoke take a bare slot word (`SyscallArgDecode.lean:254`), not seL4's
    index and depth (`decodeCNodeInvocation`, `src/object/cnode.c:42`).
  - Mint overwrites any badge and never sets a CNode capability's guard
    (`mintDerivedCap`, `Operations.lean:1327`). seL4 uses `updateCapData`
    (`src/object/objecttype.c:395`).

The design read behind this plan is at
`/mnt/project-files/za/sel4-error-abi/design.md` (not in the tree). The
facts it rests on are restated here.

## 2. Facts the rows rest on

- **F1. Errors reach only a Call.**
  - `handleInvocation` replies with an error only when `isCall`
    (`src/api/syscall.c:371`).
  - `handleRecv` answers every failure with a capability fault: a failed lookup,
    a capability of the wrong kind, a missing receive right, a notification bound
    to another thread, and a failed `lookupReply` (`syscall.c:387`–`:513`).
  - A cancelled IPC restarts.
  - A budget overrun raises a timeout fault.
  - So no receive ever returns an error frame.
- **F2. D1 resolved by F1.**
  - Today the label carries `errorLabelBase + code` so that a receive's fault tag
    (1–6) or delivered label is never read as an error
    (`ofErrorLabel?_none_of_lt_base`, `faultLabel_lt_errorLabelBase`).
  - Once SX3, SX4, SX7 and SX69 make F1 true here, a receive never yields an error
    frame. seL4's codes 1–10 can then sit in the label with no receive-side collision.
  - One overlap remains, and it is seL4's own: a Call on an endpoint can answer
    `seL4_InvalidCapability` (a capability without the send right,
    `decodeInvocation`, `objecttype.c`) or the server's reply, whose label the
    server chooses.
  - SX73 makes the switch and proves the receive half as a theorem.
- **F3. Extra capabilities need an IPC buffer.** `lookupExtraCaps` with no
  buffer finds none (`tcb.c:392`). So the exerciser's boot-time invocations
  must be gone (SX5) before invocations take extra capabilities (SX6).
- **F4. The heap gate holds every non-carve kernel entry at 0 cells**
  (WS-UC, `scripts/qemu_exerciser_lib.sh`).
  - A nullary `KernelError` is a boxed scalar.
  - A constructor with fields allocates.
  - So a refusal that carries data allocates unless its compiled arm passes the
    data unboxed (D2b).

## 3. Owner decisions

D1–D17 are each **default taken; owner card open**; D18–D32, D34 and D36–D42 are the owner's.
A different answer changes only the rows that cite it.

- **D1. The error label.** *Default:* **seL4's error codes (1–10) in the
  label** (SX71), and the payload in seL4's MR layout (SX1).
  - Every model-only code maps to the seL4 code that shares its meaning, by
    `KernelError.sel4Error`:
    - `objectStoreCapacityExceeded` and `resourceExhausted` map to NotEnoughMemory;
    - `alignmentError` and `mmioUnaligned` map to AlignmentError;
    - every other model-only refusal maps to IllegalOperation.
  - The model code is kept in the refusal ledger.
  - `errorLabelBase` retires. This is F2.
- **D2. Payload codes.** *Default:* all five seL4 payload codes carry their data:
  - `invalidArgument (argNumber)`;
  - `invalidCapability (capNumber)`;
  - `rangeError (min max)`;
  - `failedLookup (wasSource) (LookupFault)`, replacing `depthMismatch`;
  - `untypedRegionExhausted (memoryLeft)`.

  Each site picks its number (`invalidCapability` 558 sites, `invalidArgument` 330).
- **D2b. Heap cost.** *Default:* compiled refusal arms pass the payload as
  unboxed words through their `onErr` continuations, joined to the
  specification by `@[csimp]`, so every refusal reading stays 0 (F4).
- **D3. The fifth FailedLookup word** (a guard mismatch is 5 MRs). *Default:*
  seL4. MR4 is written to the caller's IPC buffer `msg[4]` when the buffer
  resolves, and the length clamps to 4 when it does not.
- **D4. The resolver.** *Default:* `resolveAddressBits`, under seL4's name.
  Lookups are at 64 bits, and the CNode `depth` field retires.
- **D5. Root guards.** *Default:* each deployment keeps its guard, moved into
  the root capability: `virt` 2^58 (the heap gate's large-CPtr reading),
  RPi5 0.
- **D6. Page_Map.** *Default:* seL4. Invoked on the **frame** capability; the
  address space is extra capability 0; the words are vaddr, rights and attr.
  The ASID word goes.
- **D7. SetIPCBuffer.** *Decided by the owner's standing rule:* seL4.
  - The frame capability is extra capability 0, derived into a TCB buffer slot.
  - The kernel reads the buffer through that capability (`lookupIPCBuffer`).
  - The page-table-walk read (`ipcBufferWordPAddr?`, `tlbFillIpcBufferOnCore`)
    retires.
- **D8. Fault handler.** *Default:* MCS.
  - A capability in a TCB slot, set by SetSpace's extra capability 0
    (`tcb.c:1539`).
  - `tcbSetFaultHandler` retires, and fault delivery looks nothing up.
- **D9. Untyped_Retype.** *Default:* seL4's operands.
  - The root is extra capability 0.
  - The words are node_index, node_depth, node_offset and num_objects.
  - num_objects is checked against RangeError(1, the fan-out limit), and the carve loops.
  - The model's caller-chosen object id stays as one word after seL4's six, a
    stated model-only operand.
- **D10. IRQControl_Get.** *Default:* the root is extra capability 0, with
  index and depth.
- **D11. SetPriority / SetMCPriority.** *Default:* the authority TCB is extra
  capability 0 (`tcb.c:1217`).
- **D12. CNode words.** *Default:* seL4's separate words, and `CNodeOpWord`
  retires.
- **D13. Boot buffer placement.** *Default:* a root-server reservation in RAM.
  It is cut from the extension below the region map and subtracted by
  `untypedExtentOf`, as seL4 cuts its rootserver region before making
  untypeds.
- **D14. Boot buffer owners.** *Default:* the root task only (seL4's initial
  thread). The second initial thread is unchanged.
- **D15. Boot-owed writes.** *Default:* the boot entry performs and drains the
  page zeroing and descriptor stores before the first schedule. The base case
  is stated on the drained state.
- **D16. CancelBadgedSends wake.** *Default:* Restart, as seL4 does (SX4
  supplies it).
- **D17. Mint and Mutate data.** *Default:* seL4's `updateCapData`.
  - Re-badging a badged endpoint or notification is IllegalOperation.
  - A CNode capability's data word sets its guard.
- **D18. SchedContext_Unbind of the running thread's context.** *Decided by
  the owner (2026-11-19, "Match seL4"):* refused `IllegalOperation`
  (`illegalState`), as seL4's decode refuses `sc->scTcb == ksCurThread`; the
  model's unbind-and-reschedule path for that case is deleted.
- **D19. A context donated through a notification.** *Decided by the owner
  (2026-11-19, "Map to bound"):* recorded as the receiving thread's `.bound`
  binding, with the notification link kept on the context. seLe4n's
  `.donated scId owner` needs an owner blocked on a reply
  (`donationOwnerValid`), which a notification donation does not have.
- **D20. SX7's remainder.** *Decided by the owner (2026-11-19, "Close and
  split"):* SX7 closes at `v0.37.33` and adds no further behaviour; context
  donation through a notification (SX8), PageTable_Unmap's teardown and
  per-frame W^X (SX42), per-invocation rights (SX43), the Running state per
  core (SX44) and the compound syscalls' invoke phase (SX45) are rows of
  their own.
- **D21. The seL4 conformance table.** *Approved by the owner
  (2026-11-19):* one row per invocation label, sourced from the seL4 source,
  held in code or test data and checked by a test against the decode and the
  return code (SX8.1).
- **D22. SchedContext_Unbind of a context donated through a reply.** *Decided
  by the owner (2026-11-19, "Match seL4"):* Unbind succeeds on a donated
  context, as seL4-MCS's `schedContext_unbindTCB` with `unbindReply` does: the
  context's reply link is cleared, and `donationOwnerValid` is restated so that
  a donation chain may be cut (SX8.3).
- **D23. The seL4 invocations seLe4n lacks.** *Decided by the owner
  (2026-11-20, "New row"):* every invocation label SX8.1's table marks absent
  that no earlier row owns gets a row, now SX72–SX78 (D74, D75), landed before the
  closure (now SX80). `ARM_SMC_Call` stays absent, as in seL4's default build.
- **D24. A thread with no scheduling context.** *Decided by the owner
  (2026-11-20, "Match in SX11", the rows now numbered SX61–SX63, D74, D75):* in SX61–SX63 a thread
  with no scheduling context (`.unbound`, including one whose context SX8.2's
  `maybeReturnSchedContext` returned) becomes unschedulable, as in seL4-MCS,
  which never runs a thread without one. SX8 leaves the scheduler's run rule
  unchanged (SX61.1).
- **D25. SchedContext_Bind of a context heading a reply stack.** *Decided by
  the owner during SX8 ("Flow-checked Bind"):* the two refusals seL4 does not
  make (a context heading a stack, a thread whose frame is on a live stack)
  are lifted, and the checked dispatch admits a bind of a stack's head only
  where every lender on that stack flows to the bound thread. D27 gives the
  rule its static form: the context's label flows to the thread
  (`schedContextBindLabelGate`).
- **D26. The notification lend's lender.** *Decided by the owner during SX8
  ("flow-checked donation"):* a notification lends a context heading another
  thread's reply stack only where that stack's lenders flow to the woken
  thread; otherwise it donates nothing, seL4's "do nothing" branch.
- **D27. The lenders' flow as an invariant.** *Decided by the owner during SX8
  ("Adopt A*"):* every lender on a context's stack flows to the context's label
  (`contextLendersFlow`), carried by every kernel entry, so the lend and bind
  checks read two static labels and no reply object (D25 and D26 in their
  static form).
- **D28. A refused lend.** *Decided by the owner during SX8 ("Donate
  nothing"):* a Call, a received Call or a fault whose lend the label check
  refuses proceeds and lends nothing (`callLendAdmits`, `receiveLendAdmits`).
- **D29. Carrying the reachable pack across a trace.** *Decided by the owner
  during SX8 ("Register and follow"):* the per-entry lender theorems take the
  chain facts as entry premises; carrying `ipcReachable` across a trace is
  registered (`docs/REGISTERED_DEBT.md` table C, two rows) and owned by WS-PK,
  which opens right after WS-SX closes.
- **D30. The notification lend's label rule.** *Decided by the owner
  (2026-11-23, "Equal labels"):* a notification lends its context only where the
  context's label and the woken thread's are equal (each flows to the other).
  The lend is decided by the thread's own binding and writes the context's
  thread end, so a context below the thread would show its domain one bit of
  the thread's state.
- **D31. The donation-origin redirect.** *Decided by the owner (2026-11-23,
  "Match seL4"):* reply_pop gives a context back to the answered frame's own
  caller, as seL4-MCS does; the origin redirect
  (`donationOriginRecipient?`, `SchedContext.donationOrigin`) is deleted (SX12).
- **D32. SX8's close.** *Decided by the owner (2026-11-23, "Wrap up SX8"):*
  SX8 closes at `v0.37.36` with no further kernel work; its remainder becomes
  SX9 (notification-lend assurance), SX12 (D31) and SX25 (one composed
  in-place ReplyRecv path), and the rows after them are renumbered.
- **D34. The cleared observer of the notification lend.** *Decided by the
  owner (2026-11-23, "Finer projection"):* for an observer the context's label
  flows to (and so, under D30, the woken thread's), the projection shows the
  words that decide the lend: the notification's context word
  (`Notification.schedContextCode`), the thread's binding words
  (`TCB.scBindingScCode`, `scBindingOwnerCode`) and the context's thread word
  (`SchedContext.boundThreadCode`).  SX9.1's two-run theorem is stated over
  that projection, not over premises that the two runs agree on those words.
- **D36. The holder-flow invariant.** *Decided by the owner (2026-11-23,
  "New row"):* the invariant that every binding pair (a thread holding a
  context, bound or lent) has the holder's label at or below the context's,
  `L(holder) ⊑ L(context)`, does not land in SX9. It measured as all of SX8's
  context-lender cut again plus about 33 more per-writer proofs (SX10's
  scope). SX9 ships the one receive step that needs it with an explicit
  per-step premise, `receiveLoanReturnHidden`, registered in
  `docs/REGISTERED_DEBT.md`; the new row SX10 holds the invariant and its
  acceptance is that premise's removal. SX10 runs next, so the rows after it
  are renumbered (SX10–SX20 became SX11–SX21). D37 replaces the one-way
  relation with equality and the premise with `bindingLabelsEqual`.
- **D37. Equal binding labels.** *Owner's decision (2026-11-23,
  "Equal labels"):* SX9.1's two-run theorem showed that the one-way relation
  of D36 is too weak. The lend's admission reads the context's thread word and
  the waiting thread's own binding word, and D34 shows each only where the
  object it names is visible. A pair of runs in which a visible thread is bound
  to a hidden context in one run and unbound in the other is low-equivalent,
  satisfies `L(holder) ⊑ L(context)`, and diverges at the lend. So the
  relation is equality: every binding pair (a thread holding a context, bound
  or lent; a context's thread word; a notification bound to a context) has
  equal labels (`bindingLabelsEqual`, read through `twoWayLabelGate_iff_eq`).
  SX9 replaces `receiveLoanReturnHidden` as the receive steps' premise with
  this one predicate, from which the loan-return shape is derived
  (`receiveLoanReturnHidden_of_bindingLabelsEqual`), and the two-run theorem
  takes it of both runs. Still one premise. SX10's invariant (completed in SX13–SX18,
  D38, D40) becomes this equality.  Two consequences recorded in SX10, following from D37 with no new owner
  decision: the return of a lent context to its owner binds the owner, so the
  invariant also says a lent binding's owner has the context's label; and the
  owner and each later owner come off the context's reply stack, so SX8's
  `contextLendersFlow` (D27: every lender on a context's stack flows to the
  context's label) is strengthened in place to label equality, which its
  creating sites discharge from the two-way gates (D33, D35, D30) and the
  invariant at the lend.  The one-way D27 predicate is superseded.
- **D38. SX10's wrap.** *Decided by the owner (2026-11-24, "Wrap, new rows"):*
  SX10 closes at `v0.37.39` at its validated point: the boot base case
  (SX10.1), the owner clause of `bindingLabelsEqual` and the slot-by-slot
  toolkit of its binding words. The rest of the invariant does not land in
  SX10, because one creating site cannot be discharged from the carried
  invariant. A Call lend gives the receiver the caller's context, so its
  thread clause needs `L(receiver) = L(context)`. The Call's gate is two-way
  but checks the caller against the endpoint only at the Call. The receiver
  passed its gate at its own earlier receive, and the state keeps no trace of
  that. The receive-take lend has the same gap the other way round. The only
  state facts are `blockedSenderFlowsToEndpoint` and
  `blockedReceiverFlowsFromEndpoint` (`InformationFlow/Invariant/Composition.lean`).
  Both are one-way and neither is carried across a trace (`ipcReachableUnder`,
  `docs/REGISTERED_DEBT.md` table C, owner WS-PK). So D37's "the step's gates
  make the receiver's label the lender's" needs a state invariant first. SX11
  makes it: every thread blocked on an endpoint carries the endpoint's label,
  as a per-entry stage. SX13 completes the equal-binding-labels invariant on
  it: the rest of the invariant as SX10 first stated it (its preservation, the
  premise moved, the refusals deleted), now SX13–SX18 (D40). The rows after
  SX10 are renumbered (SX11–SX21 became SX13–SX23). No live path was found
  that admits a donating Call or a receive take without the gate on both
  sides; the gap is in the proof, not the kernel.
- **D39. The redirect first.** *Decided by the owner (2026-11-24, "Redirect first").* The
  binding-invariant row (then SX12) stopped at its reply path: the reply's pop
  hands a lent context to `replyDonationRecipient`, which at the bottom of a
  depth-2 out-of-order stack is the context's recorded `donationOrigin` (the
  origin redirect, D31), and no clause of `bindingLabelsEqual` or
  `contextLendersLabelsEqual` names the origin or its back-link
  (`TCB.originScCode`), so the new owner's label cannot be shown to be the
  context's. Not a vulnerability: the back-link is written only on a first push,
  where the donor owns the context, and labels are static; the gap is in the
  invariant. The default deletes the redirect first, as D31 already decided, so
  the reply's recipient is always the answered caller. The two rows swap: the
  redirect deleted becomes SX12 and the binding invariant completed becomes
  SX13. The alternative, a fifth clause naming the origin, would be deleted with
  the field one row later.
- **D40. SX13's wrap.** *The owner's ("Wrap, new rows"; default taken
  2026-11-24, confirmed by the owner's merge of PR #1101).* SX13 closes at `v0.37.42` at its validated point: the binding
  grow and the binding-words leaf lemmas. Its first cut, measured by stubbing
  every failing lender declaration to a fixpoint, needs 37 declarations in 9
  files and a census witness, about 10 sibling lemmas for the summaries that
  forget the binding words, and, uncounted by the stubs, the restatement of 30
  `LendersFrame` theorems: the pops grow the binding views, so they are no
  longer links shrinks. That is well over 1.5 times the row's estimate (owner
  rule D32). The remainder becomes three rows: SX14 (the frame family threaded,
  the pops as labelled steps), SX17 (the creating sites and preservation over
  every writer) and SX18 (the premise moved and the refusals deleted, SX13.2
  and SX13.3 as first stated). The rows after SX13 are renumbered (SX14–SX23
  became SX17–SX26). No live path lends a context across unequal labels; the
  gap is in the proof, not the kernel.
- **D41. The cancel's pop returns to the frame's recorded caller ("Match
  seL4").** *The owner's (default taken 2026-11-24, confirmed by the owner
  the same day).* The cancel's
  donation return (`returnDonationToCancelledCaller`) popped to the cancelled
  thread itself, read from the thread's own reply link, and nothing in the
  pop's pre-state tied that thread to the frame it pops: the labelled pop's
  owner obligation (the recipient's label equals the context's) was not
  dischargeable from the carried invariant, since `contextLendersLabelsEqual`
  names the frame's recorded caller and the owner word, not the cancelled
  thread. seL4's `reply_pop` donates to `reply->replyTCB`, the frame's
  recorded caller. So the cancel's resolver (`cancelledCallerDonation?`) also
  requires the frame to record the cancelled thread as its caller
  (`replyRecordsCaller`, a word compare, allocation-free), and declines
  otherwise; the compiled head cancel (`headReplyCancelInPlace`) reads the same
  word. On every state where the reply linkage holds the two readings agree
  (`cancelledCallerDonation?_eq_unguarded_of_linkage`), as OD1.4's guard did;
  `cancelledCallerDonation?_independent_of_victim` is retired. The other pops
  already pop to a word their own pre-state names: the finalisation's unheld
  pop and head cancel to the reply's recorded caller (`finaliseReply` reads
  `c` off the reply), the pre-receive cleanup to the owner word, and the reply
  to the answered caller, whose obligation the dispatch premise pack's linkage
  discharges with the carry lemma across the reply leg. Alternatives not taken:
  a linkage premise at each cancel's pre-state (unnameable inside the
  finalisation fold, and the row's acceptance allows label equations only), or
  carrying the reply linkage in the lenders stage (its preservation over every
  writer).
- **D42. SX14's remainder split ("Split A then B").** *The owner's (default
  taken 2026-11-24, confirmed by the owner the same day).* SX14 lands SX14.1 at
  `v0.37.43` and wraps there (D32). Its remainder (SX14.2, the frame family
  threaded; SX14.3, the pops as labelled steps), measured on the landed guard at
  45 failing lender declarations in 10 files, a census witness, about 24 pops
  still stated as frames and the creating sites' hypotheses, splits into two
  rows: SX15, the additive part that lands alone on the committed base (the
  sibling lemmas for the summaries that forget the binding words, the
  finalisation steps' binding shrink kept separate from `finaliseWrite`, and the
  one-slot grow toolkit), and SX16, the frame family threaded and the pops as
  labelled steps, one unit because every lender module after Cancel consumes
  the frame family it changes. The rows after SX14 are renumbered (SX15–SX26
  became SX17–SX28). The alternative, one row holding both, would land nothing
  until all of it builds.
- **D43. The notification lend's check stays until coherence is carried
  ("Prove first").** *The owner's (2026-11-24).* SX18.2 first named the
  notification lend's label check (`donationContextFlows`, D30) among the
  refusals the completed invariant makes unreachable. It does not, under the
  carried invariants. The lend goes to the thread the signal wakes
  (`signalWokenThread?`: the notification's bound thread blocked receiving, or
  its wait-queue head), and the step needs that thread's label equal to the
  context's. `bindingLabelsEqual` gives the notification the context's label;
  the thread's equality with the notification is `notificationLabelsCoherent`
  (`IPC/CrossCore/NotificationBindDispatch.lean`), which the boot checks and no
  entry carries (the queue-label-uniformity row of `docs/REGISTERED_DEBT.md`);
  SX11's waiters leave `.blockedOnNotification` out. The live kernel never
  reaches the refusal (the wait and bind gates are two-way and the boot refuses
  an incoherent image); the gap is in the proof. So the check stays until a row
  carries coherence (SX21), and the row after it deletes it at its three sites,
  the signal arm, the declassified signal and the interrupt delivery (SX22).
  The alternatives, deleting it now with coherence as a premise of the three
  signal entries (as the declassified signal's second hop was, gate PR #1096)
  or keeping it for good, were not taken. The Call lend's refusal (D28) is
  unreachable under the carried invariant: the admission asks whether the
  caller flows to the context it holds, and `bindingLabelsEqual` makes them
  equal.
- **D44. SX18's wrap.** *The owner's D32 rule (2026-11-24, "Wrap at
  SX18.1").* SX18 closes at `v0.37.47` at SX18.1, the premise moved. The Call
  lend's refusal (D28), measured before any edit, cannot be deleted as one
  definition: the admission's answer is threaded as a `lend : Bool` argument
  through the gated donation (`applyCallDonationOnCoreWhen`), the gated
  resolver (`callLendSchedContext?`), the in-place unlent arms
  (`callWakesUnlentInPlace`, `receiveCallTakesUnlentInPlace`, the ReplyRecv
  unlent arms) and the Call, fault, receive and ReplyRecv legs, so retiring it
  restates 219 declarations in 57 files that take the argument, well over 1.5
  times the row's estimate. The remainder becomes three rows: SX19 (D28
  deleted, the lend parameter retired), SX20 (notification label coherence
  carried, D43) and SX21 (D30 deleted, D43). The rows after SX18 are
  renumbered (SX19–SX28 became SX22–SX31).
- **D45. Extend the records view, then the coherence stage.** *The owner's
  (2026-11-24, "Extend records view").* Measured when SX20 started:
  `notificationLabelsCoherent` reads a thread's two notification-queue links
  and a notification's bound thread and queue ends, and no frame carried
  per entry keeps them. The records view held a thread's reply view, IPC
  state, thread state and fault flag, and nothing of a notification, so none
  of the 228 records frames that SX11's waiters reused for free keeps
  coherence's reads (a coherence stage over them would be about 380
  theorems, some 2.5 times SX11). The records view gains those fields
  instead, so every records frame keeps them, and the writes of them (the
  bind and the unbind, the notification stores of the signal and the wait,
  the waiter's link, the head's detach and the link-only rewrites) are
  restated as core frames (`RecordsCoreFrame`), which keep the kernel
  records only. That is SX20; the stage is SX21 and the D30 deletion SX22.
  The alternatives, a separate coherence frame proved for every arm (a twin
  of the records family) or a smaller invariant whose queue-head clause is
  an entry premise, were not taken.
- **D46. The label part carried; the queue shape stays with `ipcReachable`.**
  *Default taken (2026-11-25).* Measured when SX21 started:
  `notificationLabelsCoherent` also asks that a thread blocked on no
  notification hold no notification-queue links, and that clause is not
  carriable with no added hypothesis: the send pops the receive queue's head
  and stores it `.ready` without reading its state
  (`endpointSendDualOnCore`), so "it held no links" needs the queues' shape,
  which `ipcReachable` owns (D29, WS-PK). Every consumer reads only the label
  clauses, so the stage carries `notificationLabelsAgree`: a notification's
  bound thread and queue ends pass its two-way gate, a thread blocked on a
  notification passes it, and a thread's queue links name threads of its own
  label. The boot keeps the full check, which implies the carried form
  (`notificationLabelsCoherent_agree`). The structural clause is a table C row
  of `docs/REGISTERED_DEBT.md`, owned by WS-PK beside `ipcReachable`.
- **D47. SX22's wrap.** *The owner's D32 rule (2026-11-25, "Land SX22.1
  alone").* SX22 closes at `v0.37.51` at SX22.1. The check was proved true at
  every site before any edit: the woken thread has its notification's label
  (`notificationLabelsAgree`, carried since SX21) and the notification its
  context's (`bindingLabelsEqual`), and the check is the two-way gate between
  those two labels. The measurement found a fourth site the row did not name:
  the completed-signal arm of a receive (`completeSignalArm`, and the ReplyRecv
  arm that completes a signal), whose lend runs after the checked wait, and
  the wait's two-way gate gives the same equality; the check is deleted there
  too. SX22.2, measured next, does not fit beside it: the records view keeps
  no endpoint queue link (`TcbRecordView`), so no carried frame keeps the
  neighbours' labels the teardown reads, and carrying them is the SX20 and
  SX21 pattern again (the view extended, its writers restated as core frames,
  then a stage), well over 1.5 times the row's estimate. The remainder becomes
  two rows: SX23 (the records view extended with the endpoint queue links,
  as D45 extended it with the notification fields) and SX24 (the endpoint
  queue links' labels carried, the queue arms' `hTeardownProj` discharged).
  The rows after SX22 are renumbered (SX23–SX32 became SX25–SX34).
- **D48. SX25's wrap.** *The owner's D32 rule (2026-11-25), applied before
  the bulk was written.* Measured before any edit: a reply-receive has five
  reply arms (no pop, donated, held, unheld, unlinked), three receive legs
  (block, Send take, Call take), three answers (message, capabilities, fault)
  and two lengths, 90 shapes in all; 37 are in place under 46 per-shape
  functions (16,891 lines across the thirteen modules, `RefusalCarryingReplyRecv`
  and the four modules that build on them), and 11 of the 15 guards the
  receive legs read across the reply arms exist, each written for its shape.
  One composed path over all 90 measured at 6–8 sessions against the row's 3.
  SX25 keeps the reply leg over all five arms, its guard family (the four
  missing guards filled), and the composed blocking receive for every answer
  and length under one `_eq`, and retires the blocking modules. The remainder
  becomes two rows: SX26 (the Send-take leg composed) and SX27 (the Call take
  with its donation and holder deschedule, and the row's final acceptance).
  The rows after SX25 are renumbered (SX26–SX34 became SX28–SX36). The
  narrowed row ran about twice its estimate (one QEMU run found the held arm's
  guard unreachable, and the retirement moved what surviving files read
  first); the coordinator ruled it finished whole rather than split again,
  because the superseded per-arm modules must be deleted in the cut that
  supersedes them.
- **D49. SX27's wrap.** *The owner's D32 rule (2026-11-25), applied by the
  coordinator during the row.* Measured before the bulk: the Call take still
  had 27 shapes to bring in, about 4.5–5.5 sessions against the row's 2–3.
  SX27 keeps the Call take composed for the five reply arms, the three answers
  and both lengths under one `_eq`, the Call-take arms of
  `RefusalCarryingReplyRecv.lean` restated over one out-of-line selector, the
  three Call-take modules retired, the store-reader hygiene rows regenerated,
  the final C size and compile-time acceptance, and the QEMU steps of the
  Call-take shapes with a scenario to build on. The remainder becomes one
  new row, SX28: QEMU scenarios for the remaining Call takes and the eight
  Send-take shapes carried from SX26.1, and a measurement of a server
  holding its own scheduling context taking a Call on any arm (brought in
  place if it is reachable and allocates). The rows after SX27 are
  renumbered (SX28–SX37 became SX29–SX38). During the row, the fault-answer
  Call takes were found to have no lane to build on: the fault lane's root
  task holds its own context, so a Call queued there is not lent, and a lane
  whose server holds none is new work. Their steps moved to SX28.1 with the
  other new scenarios. Before SX27 merged, the `queued-caller-*` scenarios
  its steps were built on were found to run the rendezvous arm, not the
  donated arm (the partner they answer holds no context, so its `Call` lent
  nothing; a debug-only build whose selector refuses the rendezvous arm
  confirmed it): SX27's QEMU steps are the rendezvous and unlinked arms'
  Call takes at 120 words, granting a capability and both (six shapes), and
  the donated arm's six Call-take shapes moved to SX28.1.
- **D50. SX28's wrap.** *The owner's D32 rule (2026-11-25), applied by the
  coordinator before the bulk.* SX28.2's measurement was run first: a server
  bound to its own scheduling context whose reply-receive takes a queued
  `Call` on the rendezvous arm read 141 heap cells (3,168,520 bytes) at the
  first call and at steady state, on both lanes; three of the cells (1 MB
  each) are the object store's table copied on the general path, which
  writes the store while it still shares it (twice under `storeObject`, once
  under `enqueueRunnableOnCore`'s `modifyObject`). On the rendezvous and
  unlinked arms the Call-take guard admits a server holding no context, or
  one whose context the receive returns, and on the unheld arm a server
  holding none; a server bound to its own falls to the specification's
  general path. The donated arm never meets one: its pop's guard
  (`replyPopsInPlace`) needs the context the reply heads bound to the
  server, so the server holds the lent context and the pop unbinds it. So
  18 shapes reach the general path (three arms, three answers, two lengths).
  The row measured at 3.25–4.25 sessions against 2. The coordinator kept it
  whole, because the guard split, the lend flag and the selector are shared
  by the three arms. SX28 keeps the context-holding server's Call take in
  place on the rendezvous, unlinked and unheld arms (no lend, as the held arm
  takes it), its equality over the arm, the restated selector and arms, and
  its QEMU steps.
  The remaining QEMU scenarios (SX28.1, including the donated arm's six Call
  takes) become one new row, SX29. The rows after SX28 are renumbered
  (SX29–SX38 became SX30–SX39).
  *The owner's ruling (2026-11-26).* During the row the general path's three
  1 MB copies were traced to their cause: the refusal-carrying wrapper keeps
  the pre-state live for its error arm across an `Except`-returning operation
  that writes (`replyRecvRendezvousR`, `match replyRecvTransferOnCore … st
  with … | .error e => .error (e, st)`), so every store write inside it meets
  a shared table and copies it. The reply-receive chain
  (`endpointReplyRecvAnsweringOnCore`) has about 33 refusal exits, about 28
  of them after a write, so no read-only check on the pre-state is cheap
  enough to absorb into SX28. The owner ruled:
  - the row is kept whole;
  - the donated arm gets no compiled own-context branch or instance: a lemma
    closes it (`replyPopsInPlace` needs the head context bound to the server,
    so the take always lends), and a Tier 3 negative anchor refuses such a
    branch;
  - SX28 does not carry the copy fix. Its measurement step goes through the
    in-place take, so it reads 0; the general path's copy, with its cause,
    is SX29's;
  - the sweep of every refusal wrapper that keeps the pre-state across a
    writing operation is a new row, SX29, with ReplyRecv moved to seL4's
    order (the reply leg commits, and a refusing receive reports the state
    it stopped in, as seL4's `handleReplyRecv` does, with no undo) and an
    IR- or C-reading gate. The rows after SX28 are renumbered again
    (SX29–SX39 became SX30–SX40).
  The own-context guard also requires that no notification is bound to the
  server, as the held arm's does; a server with a bound notification stays on
  the specification's path and is not refused.
- **D51. SX29's measurement and the owner's rulings.** *SX29.1 was run
  first; the owner ruled on it (2026-11-26).* The set was derived from the
  Lean IR the C emitter prints, over the closure of the 12 committing
  exports (8,241 IR declarations with the compiled closure's replacement
  edges): a call that passes the state at a destructive position while the
  caller keeps it live, so the callee meets a shared state and copies it.
  It found 1,548 such holds, 327 (caller, callee) pairs, over 147 source
  functions, in seven classes: (a) wrappers whose hold drops once their
  callee reports its stopped state (19); (b) ReplyRecv's refusal wrappers
  and its composite (12); (c) invocations that refuse after a write where
  seL4 decodes first (17); (d) specification bodies that refuse after a
  write and report their entry state, exits seL4's C does not have (35);
  (e) the pre-state read after a write, no refusal involved (50); (f) a
  field of the state held across a write (10); (g) the boot, run once (4).
  The closure applications whose callee the IR does not name (1,336 in
  305 declarations) are not counted. The text count of SX28 (58 sites) is
  only a pin. The measurement put the whole sweep at about 17–24 sessions
  against the 8–12 SX29 carried. The owner ruled:
  - *Placement.* SX29 keeps ReplyRecv (class b) and its legs' own holds.
    The gate is a new row, SX30, landing with a pinned list that may only
    shrink and refusing every closure call it cannot resolve. Classes (a),
    (c), (d), (e) and (f) away from the reply-receive chain become a new
    workstream, WS-CK, opening after WS-SX closes
    ([`REFUSAL_CHECKS_FIRST_PLAN.md`](REFUSAL_CHECKS_FIRST_PLAN.md)).
    Class (g) is out of scope: the boot runs once. The rows after SX29 are
    renumbered (SX30–SX40 became SX31–SX41).
  - *seL4's order, both ways.* seL4 has no `handleReplyRecv`: ReplyRecv is
    `handleSyscall`'s `case SysReplyRecv` (`src/api/syscall.c`), which runs
    `handleInvocation(false, false, true, true, reply)` and then
    `handleRecv(true, true)`, skipping the receive only on preemption.
    `handleInvocation` returns `EXCEPTION_NONE` on a syscall error, so a
    refused reply does not stop the receive; `handleRecv` undoes nothing
    the reply committed. A refused reply reports its error and the receive
    still runs (SX33, D60). A receive the kernel refuses after the reply
    step reports the state after the reply (SX34, D60's option (b)). A
    refused receive capability does not yet follow the ruling, which this
    record earlier stated it did. A capability that is not found, is of the
    wrong kind or lacks the receive right is resolved on the entry state,
    before the reply runs, and faults the whole syscall there. seL4's
    `handleRecv` resolves it after the reply, so the deviation is D63's and
    SX36 fixes it. seL4's receive-side capability refusals are capability
    faults on the caller (`handleFault`), and so are seLe4n's since SX3
    (`receiveGateRefuses`). The receive leg's other refusals, each off the
    invariant, are error returns; seL4's `receiveIPC` has none of them.
  - *Checks first.* Each refusal after a write on the reply-receive path
    moves before the first write, as a read-only check on the leg's entry
    state, and each fast form keeps an unconditional equality to its
    specification, with no invariant assumption.
  - seLe4n's features stay: the dual queue never holds a half-unlinked
    state, the flow gate runs before anything observable on each leg, the
    non-interference proofs are restated, not dropped, the lock sets stay
    and nothing allocates. A conflict with any of them goes to the owner.
  The seL4 sources read are `src/api/syscall.c`, `src/object/endpoint.c` and
  `src/kernel/thread.c` at seL4 commit
  `f6978b12e0662da10fc226c5e60ef1f0f7d6fec4` (2026-03-10, master); each file
  is byte-identical there and at `a95bf634`, the parent of `828de76c`, the
  next change to `syscall.c`, which touches only the interrupt entry.
- **D52. SX29's wrap.** *The owner's D32 rule (2026-11-25), applied by the
  coordinator (2026-11-26).* SX29 ran clearly past its 5–7 sessions, and
  the composite waits on two owner questions: what a reply-receive whose
  reply refused and whose receive then ran reports, and WS-CK's order
  beside WS-PK (D29). So SX29 is wrapped at its validated legs:
  - SX29 keeps the legs checks first, as landed: the reply, the splice, the
    pop, the receive's three steps (the migrated cleanup, the handoff, the
    capability receive), and the receive body for plain senders, blocking
    receivers and call senders. Each has an unconditional `@[csimp]`
    equality to its specification. The IR measurement fell from 1,548 holds
    to 1,498, and no hold has a checked form as its caller.
  - The composite in seL4's order (`endpointReplyRecvAnsweringOnCore` and the
    12 class (b) wrappers carrying their callee's state, with the invariant
    and non-interference proofs restated) becomes a new row, SX30. Its
    acceptance: the general path's step reads no 1 MB cell, and then the
    legs are measured again, since a copy made early hides a later hold.
  - The rows after SX29 are renumbered (SX30–SX41 became SX31–SX42): the
    gate is SX31, the QEMU scenarios SX32, the lock-set ceiling SX41 and
    the closure SX42.
  *The reading.* With the in-place take un-routed locally, the own-context
  reply-receive taking a queued `Call` through the general path read 110
  cells (1,061,184 bytes) on both lanes, at the first call and at steady
  state, against SX28's 141 cells (3,168,520 bytes, three 1 MB cells). One
  1 MB cell remains: the object table copied by the reply leg's first store
  (`storeObject` under `endpointReplyOnCoreChecked`), because the composite's
  later reads of the pre-state and the wrapper's error arm still hold it.
  That cell is SX30's.
  *The C.* `RefusalCarryingReplyRecv.c` is 12,944,474 bytes, 2,639 over
  SX28's 12,941,835, and its standalone compile took 488 s and 500 s on
  two quiet runs and 542 s cold, against 479 s and 476 s. Its source is
  unchanged, so the growth is inferred to be the legs' checked forms
  inlined into it. The bound is carried to SX30, which must bring the
  file back to 12,941,835 bytes or less and about 480 s or less,
  measured against a kept copy of SX29's generated C so that the
  difference can be localized.
  *The fallbacks.* Each checked form falls back to its specification where
  its read-only check fails, and the specification still holds its entry
  state there. The receive body takes the specification when a slot it
  writes is not present (`findsKey`; an insert at a present key never
  resizes, so a present slot is written in place at any load), when the
  receiver is reserved or
  is the sender, when the blocking receiver holds a donated context or is
  not admissible to the queue, or when the stasher's reply record is not in
  place. A call sender with a reply link or without one takes it on the
  same terms.
- **D53. SX30's split.** *The owner's D32 rule (2026-11-25), applied by the
  coordinator (2026-11-26).* SX30's measurement put the row at about 7.5
  sessions against its 2–3, and found why: the composite answers its caller
  last. `replyRecvAnswerCaller` runs after the receive and the
  priority-inheritance handoff, so on a refused receive the state "after the
  reply" has the caller ready with its fault record still set and its frame
  not written, and it fails `kernelRecordsSound`. A refused receive cannot
  report that state. So the row is split:
  - SX30 moves the caller's answer into the reply step on every path, in
    seL4's order (`doReplyTransfer` wakes the caller and writes its frame or
    answers its fault before `receiveIPC` runs). No refusal changes: what
    refuses today refuses the same way. The in-place equalities over the
    composite are restated, unconditionally, and the invariant and
    non-interference proofs the move touches with them. SX30 also states
    the lemma SX31 needs: the state after the reply step satisfies the
    invariant families. This is the owner's ruling, 2026-11-26
    ("seL4 order"). The alternative, a tail on the refusal path only, would
    make SX30 unnecessary.
  - SX31 is the refusal order and its proofs: a refused reply lets the
    receive run, a refused receive reports the state after the reply, the
    12 refusal-carrying wrappers carry their callee's state, the report's
    consumers gain that third case, the non-interference proofs cover it,
    and the last 1 MB cell goes (old SX30's acceptance). Two rulings
    are SX31's, each the owner's ruling, 2026-11-26: a flow-denied reply counts as a
    refused reply, so the receive runs; and a refused reply's error is
    dropped, as in seL4, so the thread sees the receive's outcome.
  - The rows after SX30 are renumbered (SX31–SX42 became SX32–SX43): the
    gate is SX32, the QEMU scenarios SX33, the lock-set ceiling SX42 and the
    closure SX43.
  *Decided (the owner, through the coordinator, 2026-11-26).* seL4's reply
  step also takes the server off the run queue when the pop takes its
  context (`reply_pop` → `schedContext_donate`), and seLe4n's
  priority-inheritance reversion belongs to the reply as well. Both stay
  after the receive on the successful path (`replyRecvPostReceiveDonation`),
  because seLe4n keeps the running thread on its run queue and the end state
  matches seL4's once `schedule()` re-enqueues the current thread: a server
  descheduled before a receive that takes a queued `Call` and is handed its
  context would otherwise be left ready but off every queue (PR #822's
  review). The refused receive (SX33) applies them as the outcome with
  nothing received, which is the state seL4 reaches there. A final state
  that differs from seL4's here is a defect, to be reported.
- **D54. SX30 wrapped again.** *The owner's D32 rule (2026-11-25), applied by
  the coordinator (2026-11-26).* SX30's second session measured the move at
  about 5–6 sessions: the composed in-place theorems state the composite at
  an abstract transfer output and answer, and moving the answer before the
  receive puts it under every receive-side step, which needs commutation
  lemmas that do not exist (`DeliveryCommute.lean` covers only message-slot
  writes). So:
  - SX30 lands the commutation toolkit (the answer's writes, including the
    fault record, the physical-write log and a run-queue removal, against
    the receive side's appends, requeues and walks) and a theorem that the
    answer-first composite equals today's, unconditionally where it can be,
    otherwise under the weakest premises, listed. The definition is not
    switched in SX30.
  - SX31 (new) switches the composite to answer-first and restates the
    composed in-place theorems, the invariant families and the write sets,
    and adds the lemma the refusal row reports from.
  - The rows after SX30 are renumbered (SX31–SX43 became SX32–SX44): the
    refusals are SX32, the gate SX33, the QEMU scenarios SX34, the lock-set
    ceiling SX43 and the closure SX44.
- **D55. SX30 wrapped at its toolkit.** *The owner's D32 rule (2026-11-25),
  applied by the coordinator (2026-11-26).* SX30's third session landed the
  answer as one answer-slot write, its commutation family (with the
  message-slot family restated as its identity instance), the receive
  side's stores, the queue pop and the physical-write log, and measured the
  rest of the toolkit and the equality at about 3–4 sessions. So:
  - SX30 lands what is built, proof-only, at `v0.37.59`. Its consumer is
    SX31.
  - SX31 (new) is the rest of the toolkit and the answer-first equality, one
    theorem over every answer kind. A fault abandon's run-queue removal
    commutes with the receive's appends, requeues and removals of other
    threads only when the run queue's links are consistent, so the theorem
    takes `runQueueRefined ∧ objects.invExt` for that case, inside the one
    statement. This is the default; the theorem is not split by answer kind.
  - *The physical-write log.* The answer's overflow words and the receive's
    capability transfer (which records an unwrapped badge) land in the log
    in different orders under the two compositions. Answer-first is seL4's
    order, the addresses written are distinct, and memory after the log is
    drained is equal. The equality therefore carries a log premise (an
    answer that writes no overflow word, or a transfer that records
    nothing) or states the log up to that order; it is not a defect.
  - The rows after SX30 are renumbered (SX31–SX44 became SX32–SX45): the
    switch is SX32, the refusals SX33, the gate SX34, the QEMU scenarios
    SX35, the lock-set ceiling SX44 and the closure SX45.
- **D56. A dequeued run-queue entry clears its links.** *Found in SX31;
  the coordinator's ruling (2026-11-26), taken inside SX31 under the rule
  that errors found along the way are fixed in the PR that finds them.*
  - *The finding.* `RunQueue.remove` marked the entry not queued but kept
    its four links (`prev`, `next`, `bucketPrev`, `bucketNext`), while
    `TCB.detachRun` already cleared the thread's own. An append writes the
    old tail's `next` (and the bucket tail's `bucketNext`), so a thread that
    was the tail when another thread joined and was dequeued afterwards kept
    a link to the joiner, and one dequeued first did not. The queue itself
    was the same either way: these are dead links in an unqueued entry,
    read only while the entry is queued and rewritten by any re-append. It
    is not a vulnerability. But the state depended on the order of a
    removal and another thread's append, so the fault abandon's equality
    across the receive leg (the reply leg wakes the caller as the tail, the
    receive leg wakes a plain sender onto the same core) was false as a
    state equality.
  - *The change.* `RunQueue.remove` (`unlinkLinks`) now clears the four
    links with the flag. This is seL4's own state: `tcb_queue_remove`
    (`src/object/tcb.c`, seL4 `f6978b12`), called from `tcbSchedDequeue`,
    sets whichever of the dequeued thread's `tcbSchedPrev` and
    `tcbSchedNext` is not already `NULL` to `NULL`.
    The clearing is in place, so nothing allocates, and no `@[csimp]`
    equality gains a premise.
  - *The second change* (the coordinator's ruling, 2026-11-26). With the
    links cleared, the resize check still depended on the order:
    `RunQueue.setLink` was `RHTable.insert`, which checks the load threshold
    on every call, a rewrite of a present entry included. A removal's
    rewrites made after another thread's first insert could grow the table
    where the same rewrites made before it did not (SX31's `RQ2`
    counterexample: a core whose link table holds 11 keys of 16 with only the
    caller queued ends at capacity 32 in one order and 16 in the other). So
    `setLink` now rewrites a present entry in place (`RHTable.mapValueAt`,
    no resize check: a rewrite adds no key) and inserts only a thread's first
    entry, the shape its compiled form already had; that compiled form and
    its `@[csimp]` are retired, the specification being the compiled shape.
  - SX31 is therefore not proof-only: these are its two compiled changes.
- **D57. The fault abandon leaves the answer-first equality.** *The
  coordinator's ruling (2026-11-26), reversing D55's "one theorem over every
  answer kind, not split by answer kind".* SX31's equality covers the
  ordinary answer and the fault restart, one theorem over those two. The
  abandon (a declined fault reply) deschedules the caller, and the RQ2
  counterexample (D56) showed the run queue's state depending on whether
  that removal ran before or after the receive's run-queue writes. D56
  removes the difference, but carrying the abandon through an equality
  still needs a commutation family for the run queue (the removal against
  the wake, the receiver's removal, the holder's deschedule and the
  priority requeue, at the queue record, the TCB links and the scheduler)
  and a thread-state generalisation of the answer slots, measured at 2–3.5
  sessions. SX32 switches the definition anyway, so it restates the
  abandon's downstream proofs directly on the switched composite; the
  commutation buys nothing SX32 does not already do.
- **D58. The quiet branch reads its buffer frame per consumer.** *SX32's
  finding 1, the coordinator's ruling (2026-11-26): route (a), the generic
  ledger family.* An ordinary answer longer than four words stages its
  overflow words by recording them in the physical-write log, so SX31's
  equality gains a second premise beside the short message (D55): the
  dequeued sender asks to transfer nothing, so the tail records nothing and
  commutes with the recording (`replyRecvReceiveTail_ledger`), and every
  result of the tail reads the caller's IPC buffer as the reply step left it
  (`ipcWordReadsAgree`). No generic buffer frame of the tail exists; each
  consumer proves it on its own path.
- **D59. Both fault kinds answer first in the compiled forms.** *SX32's
  finding 2, the coordinator's ruling (2026-11-26): option B.* seL4's
  `doReplyTransfer` runs `handleFaultReply` before `handleRecv` for a restart
  and an abandon alike, so the block, take and Call-take fault performers run
  the answer on the popped reply leg and the tail on the answered state. Each
  `@[csimp]` stays unconditional: the receive, take and Call-take guards the
  tail reads are carried across the answer (`answerGuardFrame`: every slot
  but the caller's agrees off its run links, and the caller's keeps the codes
  the guards read). The duplicate fault forms that answered last are retired.
- **D60. A refused reply lets the receive run; a pop refusal refuses the
  whole syscall.** *SX33's first piece and the coordinator's ruling
  (2026-11-26).* seL4's `doReplyTransfer` returns with nothing to do when
  the reply's caller is gone or not blocked on reply, and `handleRecv` then
  runs. So a reply-receive whose caller is not found or not waiting
  (`replyRecvCallerAwaitsReply`), or whose reply leg the flow gate denies, now
  takes the receive alone, the busy reply's holder cancelled where the flow
  admits it; the choice is made in one place (`replyRecvReplyAnswers`). Before,
  the first two refused the syscall at the pre-state. Both are reachable only
  off the invariant (`replyCallerLinkageReciprocal`: a reply's caller is a
  stored thread blocked on that reply), and a flow-denied reply's outcome is
  unchanged (the receive cancels no one and refuses `.replyCapInvalid` on the
  busy reply). seL4's `reply_pop` cannot fail, while seLe4n's pop
  (`replyRecvPopDonation`) has defensive refusals; under the ruling, a pop
  refusal is checked before the reply leg and refuses the whole syscall with
  nothing written, and it is not a refused reply. *Reachability, checked:* no
  pop refusal is reachable on a state that holds the IPC bundle, the chain
  invariant, the binding pair and the dispatch's stated coherence hypothesis.
  The caller's sentinel arm is excluded by the reply leg's own lookup (which
  refuses a reserved id). The holder's is excluded by the binding pair (the
  holder is a stored thread), since no transition stores a thread at the
  reserved id (retype validates its child through `validateObjIdArg`); no
  invariant states that, so it rests on this reasoning. The reply-stack
  resolver's refusals (head, frame below, its caller) are excluded by
  `replyStackOuterCallerResolves_of_chainWellFormed` (the relaxed chain form
  at the answered head is enough, since it reads only the frame below). The
  bound-thread guards are vacuous (`replyFrameHeadHolder?` reads them on the
  same state), and the late thread lookups and the holder's binding guard are
  excluded by the binding pair. The outer caller's guard (`outerCallerAcceptable`)
  is derived in part: the caller is a stored thread blocked on reply
  (`replyCallerLinkageReciprocal`'s backward half) and differs from the
  answered caller (the two hold different reply objects). Its other two
  clauses (it is not the holder, and it holds no loan) are the stated coherence
  hypothesis `replyStacksSettleOnWaitingDonors` (`replyStackOuterCallerValid`),
  which the dispatch payoff already takes and which is not derived. Each
  refusal therefore stays as a defensive check, not deleted. *The
  coordinator's ruling (2026-11-26):* accepted for SX33. Deriving the two
  clauses from a chain invariant over `Reply.caller`, and stating that nothing
  is stored at the reserved id, is registered debt ("The reply pop's
  outer-caller guard rests on a stated hypothesis" in
  `docs/REGISTERED_DEBT.md`), owned by WS-SX with SX80 as its closure row.
  *The check, placed (SX33's second piece).* The arm's transition
  (`replyRecvTransferOnCore`) reads the pop's admission (`replyRecvPopAdmits`)
  on its entry state and refuses `.invalidArgument 0` before the reply leg
  writes. The admission is the pop's own commit test read ahead of the leg
  (the leg writes no context, no other frame and no binding, and keeps a head
  frame's links), with one term the leg's wake would change: the kept pop's
  outer caller must not be the answered caller (`keptPopOuterIsNot`). It is
  exact against the pop on the leg's state (`replyRecvPopDonation_ok_of_admits`,
  `replyRecvPopAdmits_of_pop_ok`, under `objects.invExt`), and each fast form's
  in-place guard implies it with no invariant (`ReplyRecvArm.Admits.popAdmits`,
  `ReplyRecvArm.LegAdmits.popAdmits`), so every `@[csimp]` stays unconditional.
  One refusal is new: a caller whose reply link names a frame other than the
  one answered (`replyRecvCallerFrameIs`) is refused, since the leg's removal
  would then edit that frame's neighbours, which the admission cannot read
  ahead. It is off the invariant (`replyCallerLinkageReciprocal`). The new
  refusal's code is `.invalidArgument 0`, the pop's own sentinel code; before,
  a pop refusal reported the pop's own error. *The refusal arms the general
  path keeps (the coordinator's ruling, 2026-11-26).* The admission
  implies the pop on the leg's state only under `objects.invExt`, because
  every read across a store at another key needs it
  (`RHTable.get_after_insert_ne`), and `invExt` is a proposition the code
  cannot test. So the composite keeps its post-leg pop `.error` arm and its
  leg `.error` arm, and they run only on a state whose object table fails
  `invExt`: defensive checks, as SX29's fallbacks are. The fast forms' in-place
  guards make the same reads without `invExt`, so their equalities stay
  unconditional. *The owner's ruling (2026-11-26):* `objects.invExt` goes
  into the object table's type, as WS-CK's first row, CK1
  ([`REFUSAL_CHECKS_FIRST_PLAN.md`](REFUSAL_CHECKS_FIRST_PLAN.md)), on which
  the checks-first rows build. There every checks-first form gets its
  unconditional equality without an in-place guard, and the two arms above
  (the composite's post-leg pop `.error` arm and its reply-leg `.error` arm),
  which run only off `invExt`, are retired as unreachable by type. Nothing
  else in SX33 changes. *A refused receive (the ruling's option (b)).* A receive the
  kernel refuses after the reply step reports the nothing-received outcome
  (the priority-inheritance reversion, and the holder's deschedule where the
  pop returned a context, D53) on the state the receive returned. That state
  carries the receive's own context return (`receiveReturnSchedContext`),
  which seLe4n runs before the receive's checks and seL4 runs after
  `handleRecv`'s lookup. That is the only difference from seL4 for a receive
  refused after the reply step, and each such refusal is off the invariant.
  The receive capability's refusals (not found, wrong kind, no receive
  right) are reachable on invariant states. They never reach this case
  because the capability is checked on the entry state, before the reply
  runs, and faults the whole syscall there. That is a deviation, recorded
  in D63 and fixed by SX36. Deciding the receive's refusals
  first, before the context return (option (c)), needs frames across that
  return, each under `invExt`; it becomes cheap once `invExt` is in the
  table's type, and belongs to WS-CK's CK1 under the owner's ruling above. The post-receive donation refuses at its
  sentinel (`applyRendezvousCallDonation`, `.invalidArgument 0`, read up
  front) and inside the donation it performs (`donateSchedContext`: the
  context missing or not bound to the donor, the donor's thread missing, its
  push frame refused), each off the invariant; an earlier reading of this
  record said the sentinel was its only refusal, which D61 corrects. The receive's capability transfer never refuses
  (`receiveTransferCaps_ok`: an install that fails transfers fewer
  capabilities, as seL4's `transferCaps` does). *The signal arm.* A
  reply-receive whose receive completes its bound notification
  (`replyRecvCompletesSignalArm`) replies through the `.reply` arm's transfer
  (`replyTransferOnCoreChecked`, `endpointReplyCrossCoreDispatch`), whose pop
  (`applyReplyDonationOnCore`) and recorded-server sentinel refuse after the
  reply leg's writes and report the entry state. The admission above does not
  cover that arm. Those exits are off the invariant only; under the
  coordinator's ruling (2026-11-26) they are not SX33's work and are listed,
  with the admission design (the two sentinels read on the entry state, the
  pop's commit test read before `endpointReplyOnCore`), in WS-CK's CK2 row
  (class (d)) in [`REFUSAL_CHECKS_FIRST_PLAN.md`](REFUSAL_CHECKS_FIRST_PLAN.md).

- **D61. SX33 wrapped at its validated pieces; the refusal-carrying
  composite is SX34.** *SX33's measurement and the coordinator's ruling
  (2026-11-26), under the owner's D32 rule.* The composite's refusal-carrying
  form has to report the state each step stopped in. The reply leg and the
  receive leg already hand back the state they stopped in, so those cost
  nothing. The pop (`replyRecvPopDonation`, off `objects.invExt` only) and the
  post-receive donation (`replyRecvPostReceiveDonation`, its refusals off the
  invariant, D60) return no state on a refusal. Reporting the state they were
  handed keeps it live across them, and their first store then copies the
  object table on the success path of every general-path call whose pop or
  donation writes: a regression on a real path, so it is refused. The ruling:
  refusal-carrying forms of the pop and the post-receive donation, down to
  their stores, each returning its input where its refusal precedes its first
  write (so nothing is held) and carrying the state at that point where it
  follows one, become a new row, SX34, with the rest of the composite's report
  change (the refusal-carrying composite, the 12 wrappers carrying their
  callee's state, the report consumers' third case and the non-interference
  proofs restated), the general path's 1 MB cell and the C bound. The report
  change lands whole in SX34, not in part in SX33. SX33 keeps pieces 1 and 2
  (a refused reply lets the receive run; the pop's admission read before the
  reply leg), the nothing-received outcome (`replyRecvNothingReceived`) and
  the composite's entry-state reads taken before the reply leg
  (`endpointReplyRecvAnsweringOnCoreChecked`, an unconditional `@[csimp]`).
  Where SX34's donation forms reach code WS-CK's CK2 also owns, SX34 does it
  for the reply-receive path only, and CK2 cites it.
  - The rows after SX33 are renumbered (SX34–SX45 became SX35–SX46): the
    gate is SX35, the QEMU scenarios SX36, the lock-set ceiling SX45 and the
    closure SX46.
- **D62. SX34's donation is admitted before its first write.** *SX34's
  measurement and the coordinator's ruling (2026-11-27), the owner's
  checks-first ruling (as for the pop's admission, D60), so no new card.*
  `donateSchedContext` refused at four points after a store: the pushed frame
  named as its own predecessor, a frame below that does not resolve, and the
  donor's and the server's thread lookups. A refusal-carrying form carries the
  state at that point, a donation half done, and the report consumers' families
  that take only `objects.invExt` cannot refute it. The ruling: an admission
  (`donationPushRefusal?`) asks the three of those the state handed in can
  answer, on that state, before the first store, with the error the later check
  gives. The donor's lookup needs no admission: its key holds a thread, and no
  store before it writes a thread.
  - **The pair, under `objects.invExt`.** An admitted donation refuses only on
    the state handed in (`donateSchedContextR_stops_at_entry`, lifted to the
    rendezvous donation as `applyRendezvousCallDonationR_stops_at_entry`), and
    a donation that succeeds was admitted (`donationPushRefusal?_eq_none_of_ok`).
  - **The fast forms.** The in-place donation's guard implies the admission
    with no invariant (`donateSchedContext_eq_inPlace` discharges it from its
    own hypotheses), so every `@[csimp]` stays unconditional.
  - **The defensive checks.** The four checks after the stores stay. They run
    only off `objects.invExt`, and WS-CK's CK1 retires them.
  - **Scope.** The admission is in the shared `donateSchedContext`, so the
    `.call` and `.receive` donations are checked first too. On a state with a
    well-formed object table their results are unchanged. The admission refuses
    exactly where a later check would have, with the same error, because the
    stores before those checks write a context, Replies and the donor's thread
    at keys that hold no Reply the admission reads and no thread but the donor.
    That is a theorem (`donationPushRefusal?_some_exact`): on an
    `objects.invExt` state whose earlier checks pass and whose admission
    refuses, the donation as it stood before the admission (the context's
    store, the frame push, the donor's lookup and store, the server's lookup,
    then any continuation) refuses with the admission's error.
- **D63. ReplyRecv's receive capability is resolved after the reply, as
  seL4's `handleRecv` resolves it; the passive server stays current until
  the scheduling point.** *SX34's sixth session's finding and the
  coordinator's decision (2026-11-27), under the owner's standing rules (an
  seL4 deviation is fixed; rows stay bounded under D32). The current slot
  follows the owner card's recommended option; the card is still pending.*
  - **The finding.** A ReplyRecv whose reply is valid and whose receive
    capability is not found, of the wrong kind or lacks the receive right
    faults the whole syscall on the entry state. The reply never runs, and
    the caller stays blocked on it. The receive capability is resolved before
    the arm: the operand lookup and the receive gate in
    `dispatchOperandCheckedKW` (`RoutedArms/Report.lean`, `receiveRefusedAt`),
    the arm's slot checks in `replyRecvOperandArmThenTaintR`
    (`RefusalCarryingReplyRecv.lean`), and the fault delivered on the state
    the lookup was handed (`FFI.lean`, the lookup arm of the syscall
    dispatch). These refusals are reachable on invariant-holding states.
  - **seL4's order.** seL4-MCS's `case SysReplyRecv` (`src/api/syscall.c`)
    runs `handleInvocation` on the reply capability first and then
    `handleRecv(true, true)`. `handleRecv` looks the receive capability up on
    the state after the reply, and a failed lookup, a capability of the wrong
    kind or one without the receive right raises
    `seL4_Fault_CapFault(epCPtr, true)` through `handleFault` on the current
    thread. The caller has its answer by then.
  - **Corrections.** D51's record of the ruling said a refused receive
    reports the state after the reply. That is true of the refusals after
    the reply step (D60's option (b)), not of the receive capability's, and
    D51's text now says so. Its sentence that seLe4n's receive-side refusals
    are error returns predates SX3: the capability refusals are capability
    faults, and only the receive leg's off-invariant refusals are errors.
    D60's "every receive refusal is off the invariant" holds only because
    the capability check runs before the reply; D60 now gives that reason.
  - **The fix is SX36.** ReplyRecv's receive-capability lookup and gate move
    after the reply step, so a bad receive capability answers the caller and
    then delivers the capability fault on the post-reply state. The receive's
    flow gate still runs before anything the receive makes observable.
  - **A flow-denied receive answers its caller first** (SX36's design,
    accepted 2026-11-27). The receive's flow gate reads the endpoint, which
    is resolved after the reply, so on a reply that answers a caller the
    gate runs on the post-reply state. This follows the owner's rulings: a
    refused receive keeps the completed reply, and a flow-denied leg counts
    as refused. The reply's own flow gate (receiver to caller) still runs
    before anything the reply makes observable, so no new flow opens. The
    order changes only where the reply answers a caller; every other case
    runs the receive alone on the state it was handed.
  - **The lock set is covered, with no second acquisition** (SX36's
    measurement). A `.replyRecv` declares a footprint only when the receive
    capability resolves on entry, in one level of the caller's root CNode,
    with the receive's kind and right. The reply writes CNodes only by its
    capability transfer, which fills empty slots and sets an untyped
    source's free index, so that resolution is the post-reply one
    (`replyRecvReplyStep_cnodeSlotsKept`). A receive capability that does not
    resolve on entry declares no footprint and keeps the coarse
    serialisation.
  - **The definition keeps the entry's order where the entry resolves the
    receive capability** (SX36's fifth session's design, accepted
    2026-11-27). `dispatchReplyRecvAfterReply` reads the receive capability
    after the reply only where the reply answers a caller and the entry
    refuses that capability; where the entry resolves it, the reply-receive
    runs as before. seL4's order is a theorem,
    `dispatchReplyRecvAfterReply_eq_sel4Order`: on a state whose object
    store holds `objects.invExt`, every answering case is the reply step,
    then the receive capability's read on the state it left. The two orders
    can differ only off `objects.invExt`, where the reply step's frame
    (`replyRecvReplyStep_cnodeSlotsKept`) is not proven. The definition
    takes this shape because the compiled route's equations are
    unconditional, and the entry-order branch keeps every in-place arm's
    equation as it is. The difference goes away when WS-CK's CK1 puts
    `objects.invExt` in the object table's type: CK1 then simplifies the
    definition to seL4's order outright, and its row says so. The answering
    counterparts of the type and right orders are
    `dispatchReplyRecvAfterReply_type_after_reply` and
    `dispatchReplyRecvAfterReply_right_after_reply` (the reply step, then
    the entry's verdict), for any capability: the frame keeps every slot's
    target, and changes an untyped capability's free index alone, while the
    type verdict reads the target, so neither carries a hypothesis on the
    kind of object the capability names.
  - **A receive refused after the reply has one outcome on both arms**
    (SX36's third session). In seL4 the reply is complete
    (`handleInvocation`) before `handleRecv` runs, and its signal path
    (`receiveIPC` finding the bound notification active) does not differ, so
    a later refusal leaves the reply's effects as they are. Both arms report
    D53's nothing-received outcome: the holder's deschedule where the pop
    handed a context back, then the recorded server's priority-inheritance
    reversion. In the composite the pop defers the deschedule, so the refusal
    reports `replyRecvNothingReceived` on the state the caller's answer left
    (`endpointReplyRecvAnsweringBodyThenR`), as a refused receive leg does.
    Where the receive completes a bound notification, the reply is the
    `.reply` arm's transition, whose pop deschedules the holder
    (`applyReplyDonationOnCore`) and whose tail reverts the recorded server's
    priority inheritance (`endpointReplyCrossCoreDispatch`). Its state is
    already that outcome, so the refusal carries it as it is
    (`replyRecvCompletesSignalArmThenR`), and a second application would
    repeat the reversion. The two arms cannot share one function, because the
    `.reply` transition applies the outcome inside its own pop and tail.
    `replyRecvNothingReceived` owns the composite's outcome and the `.reply`
    transition owns the signal arm's.
  - **The passive server's current slot.** Once the fix lands, a passive
    server whose pop hands its context back (the holder is the caller of
    ReplyRecv) and whose receive capability is then refused is a reachable
    case on invariant states. seL4's `schedContext_donate` leaves
    `ksCurThread` on the server and calls `rescheduleRequired`, and
    `handleRecv`'s fault runs on that thread. seLe4n's holder deschedule
    (`replyRecvNothingReceived`, `descheduleAtPlacement`) clears the core's
    current slot at once. SX36 keeps the server current until the scheduling
    point, as `rescheduleRequired` leaves it. No invariant requires a
    current thread to hold a context, so the interim state is on the
    invariant. SX34's measurement of that cost is the basis of SX36's
    estimate. SX36.1 and SX36.2 ship together (the coordinator's ruling of
    2026-11-27, which withdrew the earlier wrap).
  - **The drop is scoped to a context the reply step's pop returned**
    (SX36.2's eighth session, the coordinator's ruling of 2026-11-27). An
    unbound thread is fully schedulable in seLe4n: `hasSufficientBudget`'s
    `.unbound` arm is `true`, and `schedContextUnbind` re-enqueues its
    thread at the legacy priority. The owner keeps that feature, so the
    scheduling point does not drop every current thread that has no context.
    The holder-only deschedule (`descheduleKeepingCurrentOnCore`) leaves a
    holder that is current on the named core in place, and
    `descheduleAtPlacement` is unchanged. At the scheduling point,
    `dropReturnedContextCaller` takes the caller off its core without
    re-enqueueing it only when three things hold: the syscall is a
    ReplyRecv, the caller held a context on loan at entry
    (`contextReturnableAtEntry`), and the caller is still current with no
    context. Within a ReplyRecv, only the reply step's pop can unbind the
    caller, because a receive that dequeues a `Call` donates *to* it. So
    the gate selects exactly the case the owner's card ruled on. The drop
    then vacates the slot, and the existing local successor rule chooses
    another thread. On the capability-fault path the drop never fires: the
    fault blocks the server on its fault endpoint, which vacates the slot,
    and the successor rule runs as it does for any blocking leg. The drop
    fires only on a refusal after the reply that raises no fault (a
    flow-denied receive, or the receive leg's off-invariant refusals).
  - **Every path on which a caller can end a syscall without a context**
    (the sweep, by reading the writers of the binding codes,
    `scBindingScCode := 0`):
    - `schedContextUnbind` (and the `.schedContextUnbind` arm's
      `schedContextUnbindAllOnCore`): unchanged. The thread is re-enqueued
      at its legacy priority and stays schedulable.
    - The finalisation of a scheduling context
      (`finaliseSchedContextDeschedule`, then `finaliseSchedContextUnbind`):
      unchanged. A ready holder is descheduled at its placement at the step
      (seL4's `schedContext_unbindTCB`).
    - The `.reply` arm's pop (`applyReplyDonationOnCore`): unchanged. The
      holder is descheduled at the step, and no refusal follows the pop.
    - ReplyRecv's pop, then a receive that blocks: unchanged. The block
      vacates the slot.
    - ReplyRecv's pop, then a `Send` rendezvous
      (`replyRecvPostReceiveDonation`'s second arm): unchanged. The holder
      is descheduled at the step, and the transition succeeds.
    - ReplyRecv's pop, then a `Call` rendezvous: the new client's context is
      donated to the caller, so it keeps running on a context.
    - ReplyRecv's pop, then a refused receive (`replyRecvNothingReceived`):
      **changed**. The holder-only deschedule keeps the caller current, and
      a capability fault blocks it, or the scheduling point drops it.
    - A `Call`'s or a donating `Send`'s donation (`donateSchedContext`):
      unchanged. The donor blocks on the reply, which vacates the slot.
    - The bound notification's return (`maybeReturnSchedContext`, from a
      blocking `Wait` or `Recv`): unchanged. The waiter blocks, which
      vacates the slot.
  - **SX34 needed no interim form** (SX34's seventh session's finding, the
    coordinator's ruling of 2026-11-27). Until SX36, the third case of the
    report's consumers (a refused receive after a pop that returned a
    context) is reachable only off the invariant. Its holder states are not
    refuted from the run-queue and kernel-records consumers' premises, and
    they need not be: those consumers read the current thread, the endpoint
    heads and the caller's readiness only to deliver a capability fault, and
    the third case raises one only where the transition stopped in the state
    it was handed, where the consumers' first case applies
    (`ReplyRecvAnsweringEntry.capFault_none`: the reply's lookup faults only
    on a lookup's refusal, and the transition's refusals are lookups' only
    there, `replyRecvTransferOnCore_refusal_notLookup`). Every other branch
    takes the family's stage of the stopped state. No consumer restates its
    current-thread fact. SX36 still decides the current slot once a bad
    receive capability reaches the post-reply state, since that case is then
    reachable on the invariant.
  - **The lock set.** The receive capability's walk on the post-reply state
    can differ from the entry state's: the reply's capability transfer can
    install a capability in a slot that walk passes through, where the
    caller and the server share a CNode. The declared lock set must cover
    the post-reply walk. SX36 measures it, and it stops and reports if the
    entry footprint cannot cover the walk without a second lock acquisition.
  - **SX65.1's share.** SX65.1 runs ReplyRecv's receive on the state after
    its invoke phase. For a reply capability, that part is SX36's, and both
    rows say so. SX65.1 keeps the invoke phase on any other capability
    (the full `decodeInvocation` on `dest`); NBSendRecv and NBSendWait are
    SX64.1's (D74).
- **D64. SX34 wrapped at its validated point; the install checked first and
  the C bound are SX35.** *SX34's measurement, under the owner's D32 rule
  (2026-11-27).* SX34 ran about nine sessions against its 4.5–5.5, past its
  stop line, so it lands where its validation is complete: SX34.1 (the pop's
  and the post-receive donation's refusal-carrying forms), SX34.2 (the
  composite and the 12 wrappers carrying their callee's state, the refused
  receive's report, the consumers' third case, the non-interference proofs
  re-checked over it with their statements unchanged) and SX34.3's readings. Two of its bounds are not met, and both
  move to SX35.
  - **The C bound.** `RefusalCarryingReplyRecv.c` is 12,966,427 bytes
    against 12,941,835: 24,592 over, 6,989 over SX33's 12,959,438 and
    21,953 over SX29's 12,944,474. It compiles in 485 s against about 480.
    Against SX33, per function: the arm's new report function
    (`replyRecvAnsweringReport`, 5,337 bytes, its boxed form 465 and its
    match splitter 1,029) adds 6,831; a new match splitter for
    `replyRecvReplyRefused`, compiled from a proof's split, adds 2,357. The
    operand and arm reports lose their reduced-arity copies as their
    parameters grow (702 and 467 bytes net), the general arm loses one match
    splitter (1,051), and each rendezvous wrapper shrinks by 344. The general
    path's arm (943,247 bytes) and the other arms keep their size: removing
    the holds does not shrink the C.
  - **The 1 MB cell.** On the general path the own-context reply-receive
    reads 87 cells, 4,776 bytes, with no 1 MB cell (110 cells, one of them
    1 MB, at SX29). The donating Call takes read no 1 MB cell, except the
    four forms that install a capability (short and long, unlinked and
    queued caller): each reads one 1 MB cell (1,052,672 bytes, the object
    table's copy), on both lanes, on the first call and in the steady state,
    at lr `0x40311910` (virt) and `0x311c78` (rpi5). The copy is the CNode
    store under `ipcTransferSingleCap`, called from `ipcUnwrapCapsLoop`
    under `receiveTransferCaps` in the reply-receive's receive body. It
    comes from `ipcUnwrapCapsLoop`'s `.error` fallback, which returns the
    loop's entry state after a refused install and so holds that state
    across the install. That is a class (d) hold in a specification body.
    SX34 exposed it and did not add it: before SX34 the composite's own
    copy of the state came first and masked it.
  - **The IR measurement** reads 1,494 holds against 1,498. The class (b)
    holds of `endpointReplyRecvAnsweringOnCore`, `replyRecvRendezvousR`,
    `replyRecvLongRendezvousR` (one each) and `replyRecvPopDonation` (two)
    are gone. The class (b) holds left are over the signal arm's reply legs
    (WS-CK CK2) and the receive-alone arm (class (a), WS-CK).
    `donateSchedContext` reads five against four: a class (e) read of the
    state after its stores, in the specification body, which SX34 did not
    change.
  - **Every other reading met.** Every heap reading is 0 on both lanes
    (4,490 per lane, the 312 retype readings aside); `test_full.sh`,
    `test_rust.sh`, the archive build and `test_qemu.sh` in both modes pass
    at the wrapped tree.
  - **The remainder** is a new row, SX35: the install checked first, so the
    loop holds nothing across it; `RefusalCarryingReplyRecv.c` brought under
    its bound by the Operations/Invariant split; and the release with both
    readings taken again. The rows after SX34 are renumbered (SX35–SX47
    became SX36–SX48): D63's receive capability is SX36, the gate SX37, the
    lock-set ceiling SX47 and the closure SX48.
- **D65. No orphan frames: the donation push's linked-frame refusal proven
  unreachable is a new row, SX37.** *Decided by the owner (2026-11-28, "No
  orphan frames").* SX36 found that `donationPushFrame?`'s docstring cited a
  theorem, `donationPushFrame?_ok_of_linked`, that did not exist, and that its
  claim is false over the invariants stated today: `donationChainWellFormed`
  constrains only the chains reachable from a scheduling context's head, so two
  replies with callers linked to each other and headed by no context satisfy
  it together with `replyCallerLinkage`, and a donor blocked on reply whose
  reply object is the inner one is refused with `.invalidArgument`.  The owner
  chose a new invariant, every linked reply frame reachable from a scheduling
  context's head, carried over every reply and donation operation, with
  `donationPushFrame?_ok_of_linked` proven from it.  SX36 corrected the
  docstring to say the property is not yet proven and to cite SX37.  The rows
  after SX36 are renumbered (SX37–SX48 became SX38–SX49): the gate is SX38,
  the lock-set ceiling SX48 and the closure SX49.  The invariant was found
  false on reachable states and its row restated (D67).
- **D66. SX36 is wrapped at its validated point, and the allocation-free
  after-reply route is a new row, SX38.** *Decided under the owner's D32 rule
  (2026-11-28).* SX36 moved ReplyRecv's receive capability after the reply
  (SX36.1) and kept the passive server current until the scheduling point
  (SX36.2), with every existing heap reading 0 other than the retypes. Its
  QEMU scenarios for a refused receive capability after a valid reply run
  correctly on both lanes, but the route they take is the general
  (specification) path, not a composed one, and reads 80 to 82 cells:
  - **guard mismatch** (the receive operand a raw empty slot): 80 cells,
    3,152 bytes;
  - **wrong kind** (a CNode capability): 82 cells;
  - **no receive right** (a write-only mint): 82 cells;
  - **flow-denied** (an endpoint in the upper domain): 81 cells.

  The cells come from the general path's operand resolution
  (`resolveAddressBits`, `syscallOperandLookup`), the checked reply leg
  (`endpointReplyOnCoreChecked`, `consumeCallerReply`, `storeObjectImpl`), the
  sender and frame decodes (`blockedSenderDecode`, `senderExtraCapAddrs`,
  `clampedFrameDecode`, each an `Array`/`List` `mapM`), the entry's refusal
  tuple (`replyRecvRefusedOnEntry?`), the routed decode
  (`replyRecvRoutedDecode`), and the receive leg's `receiverCapTarget?`,
  `popUnheldReplyHeadR` and `stageDeliveredMessage`. Making that route
  allocation-free is the in-place reply leg (SX25–SX28's composed forms) with
  the continuation-style lookups and receive endpoint, a multi-session row.
  The rows after SX37 are renumbered (SX38–SX49 became SX39–SX50): the gate is
  SX39, the lock-set ceiling SX49 and the closure SX50.
- **D67. D65's invariant is false on reachable states, so SX37 is the push's
  freshness theorem.** *Decided by the owner (2026-11-28, "Freshness
  theorem").* SX37 measured the writers of reply links and context heads
  before writing the invariant, and found three seL4-faithful writers that
  leave linked reply frames no context heads:
  - **`schedContextUnbindReply`** (seL4-MCS `schedContext_unbindReply`) clears
    only the head's upward link and the context's head.  Trace: C1, holding
    context X, Calls passive server S1, so R1 heads X; S1 Calls passive server
    S2, so R2 heads X with `R2.prev = R1` and `R1.next = .frame R2`;
    `SchedContext_Unbind` on X (a donated holder is admitted, D22) leaves
    `X.scReply = none`, `R2.next = none`, `R2.prev = some R1` and
    `R1.next = .frame R2`.  The finalisation of a context runs the same
    function before its retype.
  - **The suspend's head cut** (`cutHeadFrameKeepingContext`, seL4-MCS
    `reply_remove_tcb`) on a caller whose frame heads a stack three or more
    deep: the context's head is cleared and the frame below cut off, and that
    frame keeps its own `prev`.
  - **A reply to the top of such a stack** (`severReplyFrameBelowStores`,
    seL4's `reply_remove`, `prev->replyNext = 0`) leaves the frame below the
    top of an unheaded stack again when it has a frame under it.

  In each case every clause of `donationChainWellFormed` still holds, and seL4
  itself holds the same links.  Making "every linked frame is reachable from
  a head" true would mean departing from seL4's link data (an O(depth) unlink
  in three writers) for no behaviour: nothing ever heads an unheaded frame
  again.

  **No donation is wrongly refused.**  The frame a donation pushes is the
  donor's own reply object, and every donor reaches the push with that object
  linked to it in the same operation by `linkCallerReply` (the Call's caller,
  or the call-sender a receive takes).  `linkReply` admits only a
  `Reply.isFree` object, with no caller, no `prev` and no `next`, and an
  unheaded frame always has a caller (`Reply.wellFormed`), so no link can hand
  one to a push.  seL4's `reply_push` asserts the same freshness.

  SX37.2's statement as registered, "under the invariant with
  `replyCallerLinkage` and `donationChainWellFormed`, a donor `.blockedOnReply`
  is not refused", **is false as written**: the state every donation leaves
  has its donor blocked on reply with its frame heading the context it lent,
  and a push for that donor is refused, as it should be.  A bound donor does
  not help, since `SchedContext_Bind` admits a lender whose frame is on a live
  stack.  The owner chose the freshness theorem: SX37 is restated as
  `donationPushFrame?_ok_of_linked` over the link itself, with no new
  invariant, and D65's invariant is not pursued.

- **D68. The state-hold gate reads the code that runs, and decides each
  closure application by its argument types.** *The coordinator's rulings on
  SX39's design (2026-11-28).* SX39's first session found that D51's closure
  (the Lean-level compiled closure, 7,748 IR declarations once the `@[csimp]`
  sources are dropped) holds own-IR copies of inlined functions that no
  compiled code calls, so their closure parameters have no caller to resolve
  them by (1,295 of 1,359 applications unresolved), and that a whole-program
  closure flow does not converge on the kernel's state graph.
  - *The closure.* The gate walks the IR call graph (`fap`, `pap`) from the
    committing exports: 4,398 declarations, the code that runs. A
    `@[csimp]`-replaced specification is in it exactly where compiled code
    calls it, as SX39.1 intends. The pinned baseline is what this yields:
    4,047 holds in 1,108 (kind, caller, callee) entries (1,103 of a value
    kept live itself, 264 of a field, 2,667 of a shared alias, 13 captured). Under D51's hold alone (the state and a field kept live across
    a write) the first derivation had 419 holds in 113 entries, where D51's
    measurement over its wider set counted 1,548 (1,321 on SX38's tree); that
    difference is the copies nothing calls. The rest are the shapes below
    that D51's hold did not count.
  - *Closure applications.* Each is decided by the mono-phase types the
    compiler records for its arguments (`LCNF.getMonoDecl?`): when no argument's
    type can carry the state, it is no hold whatever the callee (225 of 243).
    Otherwise its callee is resolved by caller-side flow (16). An application
    neither decides is taken at its worst callee, which consumes every
    argument (and, where its result may be a function, may capture them), and
    is decided only when that callee could make no hold there (2: the two
    `panic` specialisations, whose arguments are the world token or a result
    dead after the call); otherwise the gate fails. A declaration with no mono body fails
    closed. None is unresolved on the tree.
  - *A captured state.* A closure can carry the state in its environment, where
    no argument type shows it, so every `pap` that captures a value at a
    destructive position of its target counts as a hold (`capture`), whatever
    the caller keeps live: the closure may be applied while shared. None is on
    the tree.
  - *The type classification.* `TCB` was taken to carry the state through three
    over-approximations, each corrected and still closed: a value argument of a
    type (`BitVec 64`'s width) was read as a type, a proof field (`Fin`'s bound)
    as a value, and a quotient (`spaceSpare`) as opaque. Only binders that take
    a type, only the fields the compiler's layout keeps as objects, and a
    quotient's carrier are read now.
  - *Sharing, sound by construction (the owner's ruling after the fourth
    review round).* Eleven findings had one cause: each was an IR shape where
    the analysis defaulted to "no sharing". The analysis therefore starts
    from the over-approximation, *may share*, and a rule may only remove a
    case it proves. A value's storage is traced to atoms: each parameter's,
    each cell the body allocates (the allocating variable's), and the global
    atom (a constant's value, and what an extern or an unseen closure
    returns). Two values may share storage when they reach atoms of one
    class; a store of one value into another joins their classes. Each IR
    construct has a transfer rule (`constructRows`: a row per `FnBody`,
    `Expr`, `Alt`, `Arg` and `Decl` constructor, borrowed parameters,
    `_boxed` wrappers and specialisations, and per removal rule), and the
    gate fails on a construct of the IR with no row and on a row whose
    witness did not run; the tag functions match every constructor by name,
    with no default, so a constructor the compiler adds breaks the build.
    The relation rules: a constructor, a reuse, a box and a closure (`pap`)
    hold their arguments; a projection is its parent's storage; a call's
    result is a fresh cell and each argument the callee's summary relates to
    its result, and the callee's own stores between its parameters join its
    caller's arguments; a constant is the global atom; an extern's result is
    what its signature allows (failing closed where it does not line up) and
    the global atom, and it may store any argument into any other; an
    application flow resolves takes its targets' rules, and any other is an
    unseen callee, which may return any argument or the global atom, store
    any into any, and write each; a join point's parameter flows from every
    jump, wherever the argument was computed; `set` joins the stored value
    and its target. Each declaration's summary, its destructive positions (a
    parameter whose class a write in the body reaches: a `reset`, a
    uniqueness test, a field write, a callee's destructive position; masked
    where its mono type cannot carry the state) and the parameter classes
    are one least fixpoint over every body. The least fixpoint of transfer
    rules that each over-approximate one step of the code over-approximates
    every run, so iterating up from "nothing related" is not a default. A
    root's, an export's and a closure target's parameters are one class with
    each other and the global atom (an outside caller may pass anything);
    another declaration's are joined exactly as its callers pass sharing
    values.
  - *What the hold counts.* At each call, every value it passes at a
    destructive position whose type may hold the state: `capture` where the
    call builds a closure over it; `state` where it is itself live after the
    call (used by the rest of the body or a join point it may jump to, or a
    borrowed parameter); otherwise `field` or `alias` where another value
    live after the call, bound before it, may share storage with it (`field`
    when both reach one atom by part-of steps alone). The stores a call
    makes relate values only after it: at a call the classes are those of
    the stores before it on its path (a join point's body takes every store
    of the declaration). *Out of scope:* sharing of storage that cannot hold
    the state, and a body's own in-place write of a value it holds (holds
    are counted at calls, as D51 defines them); the heap gate's readings on
    QEMU measure what these cost.
  - *The removal rules,* each with its argument and a witness.
    (1) *A scalar holds no storage:* a variable of a scalar IR type is an
    unboxed value with no cell to share. (2) *A literal is fresh and holds
    no state:* a number or a string literal is a new value of a type with no
    state in it. (3) *A reset token is no other value's:* a `reset` returns
    a scalar, or the cell of a value no other reference reaches, its fields
    given up, so it shares storage with nothing live. (4) *A field of a
    constructor built here is its argument* where the body names the cell
    only to read it (a projection, a `case`, a uniqueness test, a count
    change): with no other name and passed to no code, no store here or in
    a callee can change what its fields hold. A cell passed, stored, jumped
    with or returned is read through its parent's atoms, and the closure
    query takes its field to hold any closure any `set` or `reuse` in the
    code stores into that field. (5) *A
    value whose type cannot hold the state has no atoms* (the scope): storage
    inside it holds no state. A type is read from the mono parameter and
    result types, a parameterless constructor's inductive, a projection of a
    typed parent, a join parameter's arguments (its value is one of theirs),
    a box or unbox of such a value, and the arguments of an application its
    mono types decide; a type not known may hold it. A type the runtime
    builds in holds only its type arguments' values (`Array`, `ByteArray`,
    `String`, `Nat`, the fixed-width numbers), except a `Thunk` and a
    `Task`, which hold a closure at run time and so may hold anything, as
    may `NonScalar` and `PNonScalar` (what unsafe code casts any object to),
    a function, an opaque type and a type variable; and a field whose type
    is a type another field of the constructor packs may hold anything. *No rule makes a value
    built by `SystemState.mk`, a reuse or a reset, or of a state-carrying
    type, state-free* (the fourth round's second finding). (6) *Parameters
    every caller passes disjoint values are distinct:* a declaration called
    only from bodies the gate reads receives what those calls pass, so two of
    its parameters may share only where some call passes them values that
    may. (7) *A fresh cell's own atom stands in only where the variable
    reaches no other:* every value that reaches the cell does so by a flow
    from that variable, which carries all its atoms. (8) *A value is live at
    a call only if it is bound before it.* The fourth round's two findings (a
    join argument computed after the join point; a state built from fields
    that hold no state) are witnesses that fail on the earlier analysis.
  - *Effects on what a closure captured (the fifth round).* An application
    whose callee is unseen (one its types decide, or its worst callee) may
    write what the closure captured: the closure is written, and it is
    passed there at a destructive position. A flow-resolved target that
    writes a captured parameter writes the closure. An extern handed a
    value that may hold a closure (a function, a thunk, a task), borrowed
    or not, may run it, so that position is written; and an extern may keep
    what it is handed in storage outside the code, so its arguments join
    the global atom's class. The round's three findings (a constructor's
    field read as its argument after a callee stored into the cell, `Thunk`
    read as holding only its type argument, an applied closure's captures
    not written) led to an audit of every removal rule and type shortcut
    against writes through an alias or a callee, closure or opaque
    payloads, and unseen effects on captures, which found the other six
    above (a captured parameter a target writes, an extern that runs a
    closure it borrows, an extern that keeps an argument, a task, a packed
    type, `NonScalar`). Each is a witness that fails on the earlier
    analysis; the unseen callee's write of the closure accounts for every
    hold the round added.
  - *One question, one answer (the sixth round).* Whether code the gate
    does not see may call a declaration, and from which parameter on it
    supplies the arguments, is one predicate (`outsideFrom`): a root, an
    export (`main` among them) and an initializer the runtime runs, from
    the first parameter; a closure's target, whose address escapes in the
    closure, from the first parameter no `pap` captures. Flow resolution
    reads it (such a parameter, where its mono type may hold a closure, is
    resolved by no known caller) and so do the parameter classes (all
    pairs and the global atom), and through them the destructive
    positions: a write through a parameter writes every parameter its
    callers, seen or not, may pass sharing it. Whether an application
    builds or keeps a closure is one function (`buildsClosure`), asked
    before the application's callee is decided: by its targets' arity
    where flow resolved it, and, its target unknown (decided by its types
    or taken at its worst callee), by its declaration's mono closure
    results being functions; the capture rule then runs on every path,
    over the applied closure as well as its arguments. The round's two
    findings were each one question with two answers (an export's closure
    parameter resolved from its known callers while the sharing analysis
    counted the export as called from outside; an application its types
    decide building a closure over a handed one, with no capture rule).
    The audit that followed found four more asked twice, each now
    answered once: a declaration's arity (`Sig.arity`), its applications'
    classification (computed once and read by the state-free rule), its
    parameters' mono types, and whether a parameter may hold the state at
    a destructive position (`stateFree`, where a second mono-type mask had
    stood); a constant's initializer is one function read by the boundary
    values and the outside entries. Each finding, and the destructive
    positions read through the parameter classes, is a witness that fails
    on the earlier analysis; the destructive positions account for 65 of
    the round's holds, and two `Array.ofFn` holds became captures.
  - *A failed derivation is not an empty one (the seventh round).* Every
    place the analysis can fail to derive something, or derive it only in
    part, takes the worst case (every position written, every value
    sharing, every closure capturing) or fails the gate; none is a
    default. An extern's signature is read through its action's head
    (`ST`, `BaseIO`, `EIO` and `EStateM` unfold to a function of the world
    or state its IR takes as a last parameter), so every extern the kernel
    calls lines up (122, none failing closed); one that does not writes
    every object it is handed, borrowed included, and its result may share
    each. A callee with no destructive positions, or an argument past them,
    is destructive; a call whose arguments do not line up with its callee
    is an unseen callee; a mono callee of unknown arity counts each
    argument as a closure application's. Each site the kernel's run can
    take records a tag, and the gate fails on a tag with no row and
    planted witness (`partialRows`) and on a row whose witness did not
    run. The round's finding (a world-taking extern's borrowed closure
    taken as never run) is a witness that fails on the earlier analysis;
    the typed `ST.Prim.Ref` operations replace eleven alias entries with
    22 state entries (on `get`, `set` and `take`), and the pin is 4,047 in
    1,108.
  - *Kept from the earlier design.* The roots, the IR call graph, the pin
    both ways, the closure flow with the worst-callee decision, and the
    `BaseIO` fix: the kernel's two `BaseIO` panics take a direct
    `Inhabited` instance (`Concurrency.instInhabitedBaseIO`, core's `ST`
    default), so core's `instMonadST` record, whose map and seq closures
    nothing applies, is no longer compiled into the kernel.
  - *The routed arms' holds belong to WS-CK.* `replyRecvRoutedArm` (69
    holds of the state at the first derivation, 99 with sharing
    over-approximated) and `replyRecvLongRoutedArm` (108, now 182)
    still hold the state on the refusal-carrying arms they call
    (`endpointReplyCheckedArmRegsKeepingR`,
    `endpointReceiveDualWithCapsOnCoreChecked`,
    `endpointReplyLongGeneralKeepingR`, a `perform*` answer each). These 177
    state holds are D51's class (b) and go to WS-CK with the other
    defensive-exit and wrapper holds (design rulings during the row); they
    stay pinned.

- **D69. Specifications never compile.** *Decided by the owner (2026-11-28,
  "Sweep and gate").* SX39's closure showed compiled IR declarations no kernel
  root reaches (the specifications the compiler replaces keep their own code,
  and definitions nothing names). A new row, SX40, follows SX39, and SX40–SX50
  became SX41–SX51 (the lock-set ceiling SX50, the closure SX51). SX40 sweeps
  every specification no compiled root reaches to `noncomputable`, deletes the
  definitions nothing names, and adds a Tier 2 gate on SX39's IR call graph
  with two root classes: the kernel image's exports, derived from their
  attributes, decide liveness; `Main`, the test executables and the probe
  libraries are roots too, but kernel code reached only from them is pinned,
  each entry citing why it is kept. The harness and the suites may call a
  specification directly, and the sweep points them at the fast form where
  they do. *Added by the owner (2026-11-28):* SX40's gate also checks the
  linked kernel image (the `--gc-sections` link of the RPi5 and QEMU images)
  and fails if any IR declaration outside the kernel-image roots' call graph,
  the standalone copies of `@[inline]` and `@[macro_inline]` definitions
  included, survives as a symbol in it.
- **D70. SX40 wraps at its gate; the image's other code is WS-KI.** *The
  owner's ruling (2026-11-29, "wrap SX40, new workstream"), under D32.*
  SX40's first measurement read the whole kernel image, not D51's closure:
  `libsele4n.a` compiles 517 modules, 43,107 IR declarations with bodies, and
  its 16 roots (the `@[export]` and `[init]` declarations of the image's
  modules) reach 4,203 of them. Outside that call graph lie 14,130
  standalone copies of `@[inline]` definitions, 5,621 copies the compiler
  derived from constants reached code names, 4,318 declarations reached only
  from `Main`, the suites or the probes, and 14,835 reached by nothing (the
  autoParam `_auto` constants, tactic and macro syntax, `Repr`/`ToString`
  instances, derived instances, proofs' and invariants' helpers): twenty
  times SX39's estimate, which read D51's closure only. And the image check
  as D69 words it cannot pass while each module's initializer initialises
  every constant of its module, so every compiled constant survives the
  `--gc-sections` link (15,283 such declarations), a derived or inline copy
  among them, which no `noncomputable` can remove because compiled code
  names it. So SX40 lands at a validated point: the compiled-reach gate in
  Tier 2 with today's unreached and class-(2)-only sets pinned shrink-only
  (keyed by the Lean constant each declaration was compiled from, each
  class-(2) entry with its reason, the frozen stack citing
  `FROZEN_EXECUTE_PHASE_PLAN.md`), and the linked images' survivors pinned
  shrink-only from `llvm-nm` on both ELFs. The rest becomes a new
  workstream, **WS-KI, "the kernel image holds only kernel code"**
  ([`KERNEL_IMAGE_PLAN.md`](KERNEL_IMAGE_PLAN.md)), scheduled right after WS-SX
  (the queue: WS-SX, WS-KI, WS-PK, WS-CK, WS-CB, WS-FZ, the owner's placement of 2026-11-29). Its rows: the
  archive compiles only modules the image's roots reach; no `deriving
  Repr`/`ToString` on kernel types; tactic syntax and `_auto` constants out
  of the image's imports; initializer work only for reached constants. Each
  row shrinks SX40's pins. Before wrapping, SX40 sweeps what its gate can
  already prove: the 184 definitions an `@[csimp]` theorem replaces in
  compiled code and that nothing compiled reaches are `noncomputable`, so
  the image compiles 42,633 IR declarations (474 fewer) and the unreached
  pin holds 2,544 constants (184 fewer). *SX40.2 comes back into SX40* (the
  owner's ruling, 2026-11-29): the dead-definition scan over the merged tree
  finds 95 definitions no constant names; checked against every view
  (compiled callers, proofs, specifications, Tier 1 censuses and by-name
  consumers, Tier 3 anchors, plan and debt rows), 47 are syntax declarations
  (exempt), 42 are Testing census helpers run at elaboration or witnesses
  the gate reads by name, two are the frozen stack's (kept by its debt row)
  and one is named by proofs; three are dead in every view and deleted, with
  the anchor and pins that held them (`RunQueue.ofList`,
  `cancellationVictimBindingObserver`, `isApprovedBootApplication`): the
  unreached pin holds 2,542 constants and each image's survivor pin 2,126.
  *The Rust side is never excluded, by derivation* (the owner's ruling,
  2026-11-29): the class-(1) roots are the image's `@[export]` and `[init]`
  declarations read from their attributes; every `extern "C"` the HAL
  declares that its assembly does not define (derived from the Rust and
  assembly sources, as the kernel-entry reconciliation derives it) must be
  a symbol of a declaration those roots reach, a kernel-image module's
  initializer, or a class-(2) library's own root, or the gate fails; an
  `@[extern]` declaration the HAL implements is reached where a reached body
  calls it; the module initializers are the boot path's (they initialise
  every constant of their module, WS-KI's KI4) and are out of the reach
  gate's roots for that reason, held instead by the survivor pin; the Lean
  runtime's own C entry points are no Lean declaration (the kernel's boot
  calls none of upstream's initialisation, `lean_entry.rs` says why) and
  are held by the link; and the linked-image check refuses an image that
  leaves any reference undefined, weak ones included. Today the HAL
  declares 16 such symbols: 12 are symbols of reached declarations, one is
  the library initializer and three are the exerciser images' entries
  (class-(2) roots). Deleting the `@[export]` of `lean_kernel_main_qemu_virt`
  fails the gate by name. No sweep or deletion touches any of these.

- **D71. The frame records an unmap leaves are proven dead, not cleared.**
  *The owner's ruling (2026-11-30, option (a)), under D32.* SX42.1 as first
  written cleared every frame capability's mapping record whose mapping
  passed through the unmapped table. Measured before writing: the records sit
  on capabilities in any CNode, with no index from a mapping to the slot that
  records it, and a table covers up to 512, 262,144 or 134,217,728 pages at
  levels 3, 2 and 1, so the clear would scan every CNode and name one write
  lock per recording CNode, a footprint with no static bound, past
  `maxLockSetSize` at 29 CNodes. seL4 clears nothing: it leaves
  `capFMappedASID` stale. So does SX42.1, and the stale record is proven
  dead (`pageTableUnmap_ok_recordsDead`). The argument rests on epoch
  uniqueness: a record names the frame's mapping epoch (`FrameMapping.epoch`),
  every reader asks the root's epoch at the address to equal it
  (`mappedPageLive`), the unmap erases every epoch beneath the table, and a
  frame advances its epoch at every map (`FrameObject.mapEpoch`), so no later
  mapping of the frame carries the record's epoch again. The footprint stays
  four. Per-frame W^X moves to a new SX43, and SX43–SX51 became SX44–SX52
  (the lock-set ceiling SX51, the closure SX52).
- **D72. Per-frame W^X is sticky.** *The owner's choice (2026-11-30, "sticky
  mode"), of the three designs SX42 measured.* A frame takes write or
  execute at its first mapping, and only a retype or a reset clears it;
  Page_Map refuses the other permission and adds the frame's lock; no
  teardown writes a frame. Map writable, unmap, map executable on one frame
  is refused until the retype: seLe4n hardening beyond seL4's ABI, kept under
  the owner's standing rule. The exact per-frame count and the scan of every
  root were set aside: both need a footprint with no static bound. SX43
  implements it.
- **D73. SX45 split; a self-suspend resumes past its `SVC`.** *The owner's
  rulings (2026-11-30) on SX45's measurement, under D32.* SX45 as first
  written held four pieces, measured before writing at about 9–16 sessions
  against its 1–2:

  | Piece | Measured scope | Sessions |
  |---|---|---|
  | A call answered by nothing resumes at its `SVC` | every writer of the no-reply caller (spec, per-core, in-place, frozen), the restart PC kept consistent with `contextMatchesCurrent` | about 1 |
  | Running written per core | the table A row's remaining writers (wake, idle-enqueue, suspend and resume, IPC block, wake, cancel, fault suspend); 51 kernel files place threads | 2–4 |
  | The boot's bound contexts | the initial and idle threads' contexts at equal labels (D37), the Rust boot reservation, the base case restated | 1.5–3 |
  | An unbound thread unschedulable | selection and placement named in 197 files and 261 theorems; 39 of 58 scheduler-running suites and harnesses use only unbound threads; three fixtures; QEMU partners (233 `TCB_Resume` sites, 95 binds) and the idle threads need contexts | 4–8 |

  The row also said a thread that suspends itself resumes at its `SVC`.
  seL4 does not: `suspend` (`src/kernel/thread.c`) calls `updateRestartPC` on a
  `Running` target, which sets `FaultIP` to `NextIP`, the instruction after
  the `SVC` (`lel_syscall`, `src/arch/arm/64/traps.S`), so `restart` and
  `activateThread`'s `Restart` arm resume it past the `SVC` with its request
  registers, as the model already does. The owner kept seL4's behaviour (no
  divergence) and the row text is corrected. A Call that links no reply is
  the case that resumes at its `SVC`: `sendIPC` and `receiveIPC` set the
  caller `Inactive` without `updateRestartPC`. SX45 keeps that piece; the
  Running state became a new SX46, the boot's bound contexts a new SX47 and
  the unschedulable unbound thread a new SX48, in that order (SX48 needs
  SX47's bound boot), and SX46–SX52 became SX49–SX55 (the lock-set ceiling
  SX54, the closure SX55).

- **D74. Two proof-hygiene rows; SX46–SX58 measured, split and corrected against seL4.** *The
  coordinator's ruling (2026-11-30), with SX45 validated.* SX46–SX58 were
  measured against `v0.37.74` at the rates in §5, fitted to SX41–SX44's own
  commits, at about 55–69 sessions against their 21.5–32 (the split rows'
  own figures in §5 sum to 55–62). Every row over three sessions is split,
  each part a row; proofs stay with or before the transitions they cover:

  | Was | Now | Measured |
  |---|---|---|
  | SX46, Running per core | SX48 (the scheduler's paths), SX49 (the IPC paths) | 5–6 |
  | SX47, the boot's bound contexts | SX50 | 2.5–3.5 |
  | SX48, an unbound thread unschedulable | SX55 (every running thread bound), SX56 (placement), SX57 (selection) | 8.5–10 |
  | SX49, the compound invoke phase | SX58 (NBSendRecv, NBSendWait), SX59 (ReplyRecv) | 5–6 |
  | SX50, timeout faults and the MCS TCB calls | SX60 (the TCB calls), SX61 (timeout faults) | 5–6 |
  | SX52, the CNode set | SX62 (Delete, Revoke, Mutate), SX63 (Rotate), SX64 (CancelBadgedSends) | 6.5–7.5 |
  | SX55, error codes | SX65 | 1.5–2.5 |
  | SX56, the remaining invocations | SX66–SX72, one group each | 18–22 |
  | SX57, the lock-set ceiling | SX73 | 1–1.5 |
  | SX58, closure | SX74 | 2–2.5 |

  Two rows are inserted after SX45, measured from the theorem reference
  graph at `v0.37.75` (the frozen stack excluded): SX46 deletes the 3,690
  theorems nothing uses, the 439 only a self-pinning anchor names and the 265
  duplicate copies, behind a Tier 2 liveness gate that reads code only; SX47
  replaces the five largest per-invariant transport families (125 members,
  434 referrers) with generic lemmas, ahead of the rows whose fan-out they
  set. SX46 measures 3–4: its gate and its deletions each compile alone, so
  D32 wraps it at SX46.1 if it runs past three. Every later row moved down
  two, once, with the splits.

  Checked against seL4 17.0.0 and the tree before writing:
  - seL4's dispatch (`schedule`, `switchToThread`) writes no thread state, and
    seL4 has neither `Ready` nor `BlockedCall`: `ThreadState_Running` is
    written at the wake sites and by `activateThread`'s `Restart` arm
    (`src/kernel/thread.c`), and a Call's caller is `BlockedOnSend` (SX48,
    SX49).
  - `endTimeslice` raises the timeout fault only when the context is not
    round-robin and the handler is valid; otherwise it appends or postpones
    (SX61).
  - `removeAndRestartBadgedThread` restarts a matching sender only through
    `restart_thread_if_no_fault`, which leaves a faulted one `Inactive`
    (`src/object/endpoint.c`; SX64).
  - The fan-out is checked against the configured limit `retypeFanOutLimit`
    (26, from the ceiling), and the ceiling may not drop: `.replyRecv` already
    requests 32 (SX73).
  - The closure's `RegisterFile` lemmas have 45 citing sites in 12 files, and
    `RegisterFile`'s `BEq` is already lawful (SX74).
  - `compoundSendPhase`, which `Architecture/SyscallSelect.lean`'s docstring
    names, does not exist yet; SX58 builds it.

  Every live citation of a renumbered row moved with it, in this plan, the
  conformance table's strings, `docs/REGISTERED_DEBT.md`,
  `docs/agent_guide/WORKSTREAM_CONTEXT.md` and `CONTEXT_BY_VALUE_PLAN.md`;
  narratives of earlier renumberings keep the numbers they recorded.

- **D75. SX46 wrapped; its remainder four rows; anchor-only theorems deleted.** *The
  coordinator's ruling (2026-11-30), relaying the owner, at SX46's wrap under
  D32.* SX46 lands its gate (SX46.1), its first deletion wave, every unused
  `simp` argument and every Lean warning, with `warningAsError` set for every
  target (SX46.2, the warnings the owner's request: "It appears there are
  several warnings that should also be fixed"). The rest becomes four rows
  after SX46, each measured at `v0.37.78` from the gate's own sets: the Tier 3
  Lean snippets read by the gate (SX47), the unreferenced theorems (SX48), the
  theorems only an anchor keeps (SX49) and the duplicate copies (SX50). The
  rows after SX46 are renumbered (SX47–SX70 became SX51–SX74): the transport
  families are SX51, the lock-set ceiling SX75 and the closure SX76.

  The anchor-only question, decided under the dead-code rule: an anchor that
  pins a theorem nothing else uses is circular, keeping the theorem alive and
  nothing more, so the theorem is deleted with its anchors (SX49). Three
  classes keep the anchor as their root: a claim-index or spec claim, a closed
  `decide` check, and a security-relevant theorem (information flow,
  capability authority, declassification, isolation, W^X, taint), since the
  gate reads no documentation and those are the theorems a reader or an
  auditor names. A Tier 3 Lean snippet's `#check` is an anchor under the same
  rule (SX47).

  Every live citation of a renumbered row moved with it, in this plan, the
  conformance table's strings, `docs/REGISTERED_DEBT.md`,
  `docs/agent_guide/WORKSTREAM_CONTEXT.md` and `CONTEXT_BY_VALUE_PLAN.md`;
  narratives of earlier renumberings keep the numbers they recorded.

- **D76. The deleted claims restored; a guarantee is rooted by a census.** *The
  owner's decision (2026-12-01, "Restore claims": "A new worker restores each
  deleted property theorem that no kept theorem implies, roots it in a claims
  census, and keeps deleting only helper lemmas"; then "Be more thorough
  checking what needs to be deleted" and "Double check the past deletion work
  as well").* SX46, SX48 and SX49 treated "nothing names it but an anchor, or
  nothing at all" as dead, and so deleted theorems that state what a kernel
  operation guarantees: `syscallEntryChecked_preserves_proofLayerInvariantBundle`,
  the checked syscall entry's invariant preservation, which the GitBook
  architecture chapter cites and nothing else proves, is one. That nothing
  names a theorem says it has no root, not that it states nothing.

  Every theorem SX46–SX49 deleted and did not re-add is audited again (SX49.3),
  with KEEP as the default. A deleted theorem stays deleted only if it is a
  helper lemma (a frame, step, rewrite, equality or local fact that exists only
  to prove something else and states no guarantee of its own), or a property a
  kept theorem implies, the implication machine-checked by elaborating
  `example : <the deleted statement> := <one-line proof from the kept theorem>`
  against the tree. Every other one is a claim and is restored: any statement
  of what an operation, entry, dispatch, handler, scheduler or IPC step, VSpace
  or capability operation guarantees (preservation, refusal and error
  behaviour, outcomes, flow, isolation, authority, liveness, bounds), and every
  theorem the documents cite as evidence. A restored claim is rooted in code by
  a census: `SeLe4n.Testing.SecurityTheoremCensus` for the security results,
  `SeLe4n.Testing.KernelGuaranteeCensus` for the other guarantees, grouped by
  subsystem, each checked to be a theorem, listed once, on Lean's three axioms.
  A claim the pin file kept with a documentation or anchor reason moves to a
  census too; the pin keeps the closed statements, the kernel-image survivors
  and what a kept theorem names.

  The liveness gate cannot tell a guarantee from a helper from a name, and no
  name heuristic is added to it: it reports an unrooted or anchor-only theorem
  as needing a census entry or a deletion with its reason, never as dead, and
  the census is the decision record that review keeps honest. SX49.2's prose
  rewrite becomes its own row after SX50 (SX51), and SX51–SX74 became
  SX52–SX75; live citations moved with them as under D75.

- **D77. Helper or guarantee is read off the statement; the code map's
  resolution gets a row.** *The coordinator's rulings during SX49 (2026-12-01:
  "Re-classify all 2,009 with a mechanical rule taken from the statement
  itself, not its name or shape"; then "codebase_map's `called` resolution
  matches Lean's").* SX49.3's first pass called a theorem a helper mostly
  because its conclusion was an equation or an equivalence, which is a shape,
  not a judgement: `handleTimerInterrupt_incrementsTickCount`,
  `decodeSyscallArgsFromState_reads_only_caller` and `hwLookupPage_refines`
  were among the 2,009 it left deleted. The second pass elaborates each
  statement and collects the constants of its type. A theorem whose type
  names a SeLe4n definition that is not Prop-valued (a kernel operation, a
  model function, a data accessor such as a state field, a constructor or an
  instance; a type former is not a definition in this sense) is a guarantee:
  it is restored and rooted in a census, unless a kept theorem states it
  verbatim (the one-line check elaborated) or its conclusion is one of its own
  hypotheses. A theorem whose SeLe4n constants are all Prop-valued relations
  or predicates (frame and stage relations, `*Kept`, `*Agree`, `*Step`,
  `*Frame` and their kin) is a helper and stays deleted unless a restored
  theorem uses it. A private guarantee is made public so a census can name
  it.

  The D76 cross-check against the code map found four left-deleted theorems
  the map said were called and Lean did not use: two through a dot shorthand
  (`.of_eq`) the map resolved by the names in the caller rather than by the
  expected type, one through a private name two modules share. A row after
  SX50 (SX51) makes the map's `called` resolution match Lean's, and SX51–SX75
  became SX52–SX76; live citations moved with them as under D75.

- **D78. The catch-all non-interference theorems are stated over their
  operation.** *The owner's decision during SX50 (2026-12-02).* SX50 found
  `nonInterference_perCore_syscallDispatch`, `_endpointCallWithDonation` and
  `_endpointReplyWithReversion` to be one statement: each takes the
  observer's projection equality for an arbitrary post-state, so none names
  its operation, and `handleInterrupt`'s catch-all has the same shape, as has
  the `*_preserves_lowEquivalent` family. SX50 keeps the copies, since
  `niStepCoverage_perCore_injective` proves the per-operation names distinct,
  and exempts them with this reason in the gate's duplicate-exemption file,
  and a new row after it (SX51) restates each one with the post-state the
  operation's result, the projection equality and the per-core confinement
  proved from the operation's semantics (the cross-core wake's remote write
  included), and retires the constructors' whole-state projection hypothesis
  and the confinement premise once derived. SX51–SX76 became SX52–SX77; live
  citations moved with them as under D75.

- **D79. Each lock's waiter has an admission bound.** *The coordinator's
  ruling during SX50 (2026-12-02), on the owner's question whether the lock
  inventory had other copies.* `lockPrimitives` called
  `ticketLock_bounded_wait` and `rwLock_bounded_wait_read` wait-time bounds,
  but they bound queue occupancy. A new row after SX51 (SX52) proves the
  ticket lock's admission bound under a fairness assumption in steps and in
  cycles, as the writer's is, inventories it with the RwLock reader's, and
  describes the occupancy entries as what they state. The ruling said no
  theorem bounded the reader side's admission; the row's measurement found
  `rwLock_reader_liveness` and the mode-generic cycle bound already proved,
  so the reader half is an instance and the inventory entries (the row is
  SX53 since D80). SX52–SX77 became SX53–SX78; live citations moved with
  them as under D75. The same question trimmed the inventory in SX50: the
  three happens-before components are one entry, the partial order that
  states them together.

- **D80. Each lock's ordering is a theorem over its operations.** *The owner's
  ruling during SX51 (2026-12-02): "Yes implement the fix, but this seems to be
  a recurring class of issues."* `ticketLock_release_acquire_pairing` and
  `rwLock_release_acquire_pairing_read` are the definition of
  `synchronizesWith` at a lock location: neither mentions a lock operation, so
  neither says that a lock orders its critical sections. SX53 proves, per
  lock, that the release's event is a release store to the lock's location and
  the next holder's admitting load reads it, proves distinct lock instances'
  locations disjoint, and keeps the generic pairing lemma once in
  `MemoryModel`, retiring the two lock-named copies once the ordering lands.
  The class is gated (SX51): every listed claim must mention its subject in its
  type, or sit in the claim-subject ledger with its class and its row. SX51
  wrapped after the gate (D32): its non-interference restatement became a new
  row, and the ledger's remainder outside the lock modules a new SX54;
  SX53–SX78 became SX55–SX80. The owner thread's ordering (2026-12-02):
  number is order, so the non-interference row runs before the lock rows and
  is SX52, and the lock admission bounds became SX53. The non-interference
  row is widened to the real gap: `dispatchSyscallChecked_preserves_projection`
  takes every arm's projection as a hypothesis and the checked entry takes the
  dispatch's, and nothing discharges them, so SX52 discharges them for every
  arm (the cross-core arms through the set-of-cores statement), states the
  entry's theorem without the hypothesis, and only then restates the
  catch-alls over it. Every security theorem whose projection-equality
  hypothesis stands in for a named operation's step is in the security
  census, and each that does not state its subject is class (a) in the
  claim-subject ledger, owned by SX52. Live citations moved with them as
  under D75.

- **D81. The capability-only arms' targets come from a capability-authority invariant.** *Recorded 2026-12-02 at SX52 part 3; the owner ruled the same day (below).* The session lead's ruling: the dispatch and entry theorem (SX52.2) takes no per-syscall hiddenness premise from its caller. As in seL4's information-flow proof, whose `pas_refined` says the authority capabilities confer agrees with the label policy, a state invariant says every capability names only objects its holder's label may reach under the configured policy, preserved by every kernel operation and checked on the boot state, and each capability-only arm's target hiddenness is derived from it and a hidden caller. Measured at SX52 part 3: no such invariant exists; the CNode copy, mint and move gates compare the two CNodes' labels and never the label of the object the capability names, IPC transfer reads no label, and 26 of the 30 capability-only arms run no flow gate, so a high thread given a capability to a low object can write low-visible state. The finding was reported as a possible vulnerability. The session lead's recommendation to the owner is seL4's authority policy with `pas_refined`, checked on the boot state, with no runtime ABI change. Until the owner rules, SX52's capability-only arm theorems take their targets hidden; the invariant's size will decide whether it is a sub-task of SX52 or its own row. **The owner's ruling (2026-12-02): seL4's authority policy.** seL4's authority graph; `policyWellformed` (closure under Grant, Control implying the same label, Call/Reply symmetry); the `pasRefined` invariant, proven preserved by every transition that creates or moves a capability; a check of the booted state at `bootFromPlatformCheckedStartedFor`; and a lemma linking the policy to the flow relation. No new runtime refusal path and no ABI change. It builds on the N-domain configurable flow policy and does not replace it: the authority policy is stated over the existing labels (`securityFlowsTo`, the three label maps, the declassification and flow gates), the link lemma derives its well-formedness from the N-domain policy, and the flow gates, declassification, the audit ledger and the service registry stay; a conflict between seL4's `pas_refined` shape and one of these is brought to the owner. The plan is restructured so nothing depends backwards: SX52 keeps the arm lifts and is done when every arm has a step-stated theorem, hidden-target premises allowed; the authority policy and `pas_refined` are a new SX53; the dispatch and entry theorems with no projection hypothesis and the catch-alls (formerly SX52.2 and SX52.3) are a new SX54; and SX53–SX80 became SX55–SX82 (the lock-set ceiling SX81, the closure SX82). Live citations moved with them as under D75.
- **D82. A retype's object ids come from the untyped's memory, not from the caller.** *Recorded 2026-12-02 at SX53's measurement; a session-lead ruling the owner may overrule (his decision card is open). Its address derivation is revised by D87; the removal of the child-id argument stands.* Measured: `.untypedRetype` took the new object's id from a caller-supplied argument word (word 6, after seL4's six), any free id in the address space, unrelated to the untyped, and the arm runs no flow gate. A high thread holding only high capabilities could create an object at an id the labelling marks low, so the low observer's projection changed; and a low thread retyping at an id holding a high object was refused with `.childIdCollision`, which read high state. Reported as a possible vulnerability. Neither `pasRefined` (a retype puts a Control capability to the child into the caller's CNode) nor the retype's projection theorem (it took every child id hidden) can be had while the caller picks the id. Ruling, option (b): the child-id argument is removed, as seL4's `seL4_Untyped_Retype` has none, and the kernel derives each id from the carve's physical address (seL4's `retypeRegion`): a typed object's id is its address over 16 (the smallest object), and a child untyped's adds its nesting depth times `2^48` (above every address of the 52-bit physical space, `config.physicalAddressWidth ≤ 52`), the depth one more than its parent's, so untypeds nested at one address, equal sizes included, keep distinct ids. The ids are internal to the kernel and invisible to the ABI; no refusal is added, and nested untypeds of equal size stay allowed. Labels come from the address, as l4v's `pasObjectAbs` labels addresses: the labelling context's well-formedness gains the condition that every id derived inside an untyped's region carries that untyped's label, checked at boot over the boot untypeds; and an id-ownership invariant (no object at an id derived from an unallocated part of a region; boot ids outside every derived id), preserved by every writer of the object table, replaces the collision refusal as the freshness argument. Rejected, option (c), seL4's shape in which an untyped is a capability and not an object: measured, the untyped constructor has 434 match arms in 82 files and 324 case patterns, 107 Lean files name the untyped kind or its operations (`UntypedObject` 331 references, the children list 162, the ancestor-disjointness family 139, `retypeFromUntyped` 396, `getUntyped?` 468), and it needs a new `untyped_inc`-style invariant over untyped capabilities in the derivation tree; estimated 8–12 parts against (b)'s 3–5, for no difference a program can see.
- **D83. The object store's capacity is split by label.** *Recorded 2026-12-02; a session-lead ruling the owner may overrule. Folded into D87: a label's id range is its quota.* Measured: the retype's `objectStoreCapacityExceeded` refusal reads the global object count (`maxObjects` = 2^16), so a high thread filling the store is seen by a low thread's refused retype. The table cannot hold every id derivable from memory at the smallest object (2^26 on QEMU's 1 GiB, 2^28 on a 4 GiB RPi5, 2^30 at 16 GiB, against a boot capacity of 2^17) without growing, which allocates. Ruling: a fixed per-label quota, the retype checking the count of the untyped holder's label in place of the global count, so no refusal path is added and no allocation either; boot checks that the quotas sum to at most `maxObjects`; and an invariant says the per-label counts agree with the table. It is SX53.1's second part, after the id change.
- **D84. ASIDs come from seL4's ASID pool capabilities.** *Recorded 2026-12-02; a session-lead ruling the owner may overrule.* Measured: a VSpace root's retype takes the first free ASID of a global scan (`freshAsid?`, up to `maxASID`) and is refused with `.resourceExhausted` when none is free, the same channel as D83's. seL4 hands ASIDs out through ASIDControl and ASIDPool capabilities, and l4v labels them (`pasASIDAbs`). Ruling: seL4's ASID pool capabilities, a move of the ABI toward seL4; a sub-task of SX53 of its own, measured before it is placed in the order.
- **D85. Scheduling admission is confined by the policy.** *Recorded 2026-12-02; a session-lead ruling the owner may overrule.* Measured: seLe4n's admission test (`checkAdmission`) sums the utilisation of every scheduling context, a seLe4n-only hardening seL4-MCS does not have, and is reached only through a scheduling-control capability. Ruling: `policyWellformed` requires every scheduling-control capability to be held by a single label, so the shared sum is seen by one label only. No runtime change. The declassification audit trail's capacity (`auditLogCapacityExceeded`) is already documented as a channel and drained by the monitor; it is unchanged. Measured as not channels: the per-core TLB shootdown queue (the initiator is serialised), the refusal counter (it saturates), the derivation tree (no capacity check), the service registry (per endpoint) and IRQ lines (issued through IRQControl, as in seL4).
- **D86. `pasRefined` is established by the initialiser, as in l4v.** *Recorded 2026-12-02; a session-lead ruling the owner may overrule.* Measured: the kernel model has no state after a system initialiser hands capabilities out; boot ends at `bootFromPlatformCheckedStartedFor`, and the root task, which holds every untyped and IRQControl, distributes capabilities at user level. At the booted state the root server's Control capabilities to objects of every label violate "Control implies the same label" under any labelling with two labels. Ruling: `pasRefined` is an invariant preserved from any state satisfying it; establishing it is the initialiser's obligation, an explicit premise, as l4v treats system initialisation as user-level. The boot keeps only the policy's well-formedness check and the labelling condition of D82. This replaces SX53's "the booted state is refined".
- **D87. D82 revised: a retype's object id is drawn from the id range of the untyped's label.** *Recorded 2026-12-02; a session-lead revision of D82 the owner may overrule.* Measured at SX53.1's start: D82's address-and-depth id is unbounded, because equal-size nested untypeds grow the depth without limit (retype a child at full size, delete its parent, repeat), so ids would pass `2^63` and the arbitrary-precision numbers would allocate on every syscall; a depth bound would add a refusal seL4 does not have. Ruling: each label owns a fixed, contiguous range of object ids, configured at boot and checked there to be disjoint, inside the object table's capacity, and clear of the reserved ids (the sentinel, the idle threads, the interrupt nodes); a retype takes the next free id of the range its untyped lies in from that range's free list, a stack in an array of fixed size (O(1), no allocation), and a delete returns the id to its range. The label of an id is the label of its range, so the labelling condition holds by construction; the collision and interrupt-node refusals become unreachable for kernel-chosen ids, proved so and then removed. The range's size is the label's quota, which folds D83 in: exhaustion is per label, so a high thread cannot exhaust low's ids, and exhausting one's own range is the object-table refusal that exists today, scoped to the label. Boot objects take ids in their label's range: measured, the deployments already place them so (the boot domain's objects from id `2`, the untrusted domain's from `0x10_0000`, `confinedDeploymentLabeling`'s boundary), and the idle threads (`0x1_0000`) and interrupt nodes (`0x2_0000`) lie outside both. The ABI result is D82's: no child-id argument, seL4's six words. Measured cost against D82's three parts: the same operation, decode and ABI part, plus a state field for the ranges and their boot initialisation; the free list's distinctness is carried in its type, and its freshness (no object at a free id) is one more conjunct of the object table's bookkeeping agreement, which every step that adds no object already keeps; the projection gains each observable label's free list. Against that, D82's address arithmetic, its labelling condition over regions and D83's separate per-label count invariant are gone: no extra part.
- **D88. Superseded (2026-12-05) by seL4's ASID-control confinement.** *Recorded 2026-12-03 as a session-lead ruling that split the table's high slots by label at boot and drew a MakePool's slot from its untyped's label's slots; the owner chose seL4's form instead (Adam, 2026-12-05).* The ASID-control capability authorises every ASID, so under `pasRefined` its holder's label owns every pool slot (`asidControlConfined`), MakePool takes the table's first free slot as seL4's does, and the per-label slot ranges are retired (SX53.2 part 6). The pools keep their per-slot labels (l4v's `pasASIDAbs`).
- **D89. `ARM_ASIDPool_Assign` refuses across labels.** *Recorded 2026-12-03 at SX53.2's measurement; a session-lead ruling the owner may overrule.* The assign refuses with `.flowDenied` unless the VSpace root's label equals the pool's label (D88), checked after seL4's own checks. The owner's standing rule keeps seLe4n's flow gates while matching seL4's ABI; this is the same kind of gate as the CNode copy's label gates, and `.flowDenied` is an existing error word, so no new word is added. `pasRefined` (SX53.7) is expected to prove the gate never fires in a well-formed deployment, since a policy-refined subject holds a pool capability only of its own label; the gate is defence in depth, and the refinement theorem is what says so.
- **D90. Deletes are bounded as seL4 bounds them, ahead of the pool delete.** *Recorded 2026-12-06 at the review of the pool delete; a session-lead ruling the owner may overrule.* Measured: the per-syscall physical-write ledger reserves 128 entries and grows past them inside the entry (`roomFor`, `growZeros`), so any delete recording more than 128 writes allocates on a kernel entry, against the zero-allocation rule. The pool delete records up to 512, but the growth predates it: a table's detach zeroed every table beneath it, and the revoke and zombie loops run unbounded in one call. Ruling: seL4's shape, in three parts (SX53.3): the one-table detach (a table beneath keeps its stale record and the map refuses it until its own unmap, as seL4's `capPTIsMapped` does), preemption points with restart at seL4's work-unit count, and a ledger fixed at boot with a proved per-unit bound. The pool delete (formerly SX53.2 parts 10 and 11) becomes SX53.4, behind it, and SX53.3 to SX53.8 became SX53.5 to SX53.10, live citations moving with them.
- **D91. Preemption is count-only.** *Recorded 2026-12-06 at SX53.3 part 2's measurement; a session-lead ruling the owner may overrule.* seL4's `preemptionPoint` preempts at its work-unit limit only when an interrupt is pending (`isIRQPending`, a live read of the interrupt controller). seLe4n's kernel is a pure function: a live read inside a transition could be moved, merged or dropped by the compiler, and the specification would need an oracle input threaded through every transition; sampling the controller at entry would miss exactly the interrupts that arrive during a long call. Ruling: a call preempts once its units reach 100, and when the next unit could overrun the ledger, whether or not an interrupt is pending. It is deterministic and gives a fixed worst-case bound in units, which suits WCET analysis better than seL4's interrupt-dependent one. A restart is transparent to the caller, which re-issues the syscall, as seL4 programs already tolerate, so it is no ABI difference. Measured cost: one re-entry per 100 units, on long operations only.
- **D92. The work-unit count is local to each call.** *Recorded 2026-12-06; a session-lead ruling the owner may overrule.* seL4's `ksWorkUnitsCompleted` persists across calls and is reset only at its limit. Under D91 a persisted count would preempt a one-unit delete after 99 units of earlier calls, and, shared across threads of different labels, would make whether one thread's call preempts depend on another label's earlier work, a channel. Ruling: the count starts at 0 at each call and is carried by the delete loop itself, which is one tail-recursive loop, so it is neither a state field nor a returned pair (either would cost a frame proof per predicate or an allocation per call).
- **D93. The O(1) detach follows the hardware.** *Recorded 2026-12-06 as the session lead's recommendation; the owner decided it the same day.* Measured: keeping the root's flat translation table and making a translation live only where the walk reaches it (O(1) detach over reachability) leaves stale entries in the root's fixed-capacity table, so a root could refuse a map seL4 accepts, and per-address state outlives its mapping; each page table holding its own 512 entries, as in seL4, has no such difference, costs about twice as much to prove (about 50 files against 25), and retires the spare-cell machinery. The owner's decision (2026-12-06): per-table entries, option C, as SX53.3 part 3 in four sub-parts (3.1 to 3.4), after part 2 merges. Each table's two per-table arrays are built only through the carve and never shared, so once WS-UC lands a table's cells come from its untyped's region, as UC4's ownership rule already requires. Under the owner's standing rule, part 3 is re-measured against the tree as part 2 leaves it before any 3.1 code, although option C was measured on 2026-12-06.
- **D94. Preemption is visible at the seam, from the loop's own stop bit.** *Recorded 2026-12-06; session-lead rulings the owner may overrule.* The `Kernel`-level specification of a delete, a revoke and a space change answers `.ok` with the committed state whether or not the loop stopped, since `Kernel`'s refusal carries no state; preemption exists at the seam, `syscallDispatchFromAbi`, which is where the specification shows it. The stop bit has one owner, the delete loop (`deleteLoopK`, whose preemption exits are continuations), and the refusal-carrying arm hands it on as the internal refusal code `preempted` with the committed state, which the seam answers with `.restarts`; so the seam's answer is the arm's by construction, not re-derived from the post state. A post-state goal was measured first and refused: the operands re-resolved on the post state may not resolve when the run deleted a capability on the caller's own path, so the post state cannot tell a finished revoke from a preempted one. `preempted` is a `KernelError` constructor marked internal by a structural mark the error-number gates and the conformance table read, so no frame can carry it without a gate failing. The refusal-carrying arms equal their `Kernel` specification with `preempted` read as success (`RefusalCarrying.preemptedAsOk`); every other refusal still carries the state it was refused in. The decision is visible to the caller, so it is an information-flow obligation of SX54. Checked (2026-12-06): a finalisation is one unit whatever its waiters, and the cancel-all writes no ledger entry, so a waiter count reaches neither the unit count nor the ledger margin; the ledger margin reads `physicalWrites`, which no projection shows (`projectState` is invariant under it, `InformationFlow/Invariant/Operations.lean`), but the seam clears the ledger at every commit (`clearPhysicalWrites`, `Architecture/HardwareTables.lean`), so the margin reads only the call's own writes, the teardown of each deleted capability's own mapping (`slotMappedPages`) and the detach of tables named by final capabilities in the subtree; neither is a channel of its own. Finality is: whether a leaf's delete finalises reads the slot's derivation-tree siblings (`capIsFinal`, `linksMissObject`), which may be slots of another label, as seL4's `isFinalCapability` reads MDB neighbours; the preemption point refines that dependence, and SX54 carries it.
- **D95. The internal codes are confined by a check that reads the code, not by a theorem.** *Recorded 2026-12-06; the coordinator's ruling during SX53.3 part 2, which the owner may overrule.* The two internal codes (`preempted`, `deleteStuck`) reach the seam only from a delete run's exits. A theorem would have to say this of every arm: each arm's refusal-carrying form refuses only with a code that is not internal. Measured, that proof is several thousand lines, one case analysis per arm and per refusal path, and it buys little. The seam already handles any internal code safely by its discriminant: the mark (`KernelError.isInternal`) routes it to `.restarts` or to the `illegalState` frame and never encodes it (D94, D96). So the fact is enforced structurally instead. `SeLe4n.Testing.InternalCodeConfinement` (Tier 1) is a Lean metaprogram over the environment, written in the same style as the compiled-reach and census tools. It walks the transitive constant closure from the register-sourced entry's specification, its refusal-carrying form and the compiled entry, and stops at the three delete runs. In that closure it follows the term positions of each body and the `@[csimp]` and `@[implemented_by]` replacements, and it skips any definition whose result type cannot hold a `KernelError`. It fails if the closure contains either internal constructor, either exit, or any function that makes a `KernelError` from a number (`ofDiscriminant?`, `ofPayloadWords`, `ofErrorLabel?`). The walk over-approximates, so it fails closed. Inside each run, an exit may stand only as argument 2 or 3 of a `deleteLoopK` or `zombieDeleteRunK` application, the loop's stopped and stuck continuations, and below the exits each run reaches no internal constructor and no decoder. A run may be named only inside a match arm on `SyscallId`, the arm must be one of the four `invocationPreemptible` lists, and each of the four must be found naming one. The fifth delete path, the IRQ handler bind over a final notification, runs the state-only `zombieDeleteRun` and produces no code. One over-approximation is cut by theorems the check reads: the audit reads decode a ledger word into a refusal record (`RefusalSlot.reason`, through `ofPayloadWords`), so the walk does not descend into `auditReadFastRefusal` or `auditReadWord`, each trusted by a theorem stating its refusal is not internal (`auditReadFastRefusal_not_internal`, `auditReadWord_error_not_internal`). The check accepts a trusted theorem only in one of those two statement shapes. Tested by breaking the relation: a `.preempted` refusal put in `dispatchInvocationByR`'s `tcbSetIPCBuffer` arm makes the check fail and name the path. The eight `isInternal = false` premises of the seam's theorems stay, as scoping: the six FFI frame theorems (`error_of_error`, `error_resumes_of_not_call`, `error_stages_no_frame`, `refusalLedger_write_is_caller_invisible`, `records_refusal`, `exempt_refusal_frames_ledger`), `declassificationRefusals_are_counted_and_attributed` and `refusalLedger_occupancy_is_not_a_covert_channel` each speak of an ordinary refusal, and the check is what says no ordinary arm can falsify the premise.
- **D96. A stuck delete answers the `illegalState` frame on every syscall.** *Recorded 2026-12-06; the coordinator's ruling during SX53.3 part 2, which the owner may overrule.* The loop's stuck exit (`deleteRunStuck`, the internal code `deleteStuck`) is answered at the seam with the `illegalState` refusal frame, as an ordinary refusal answers on a `Call`, on every syscall, and is not resumed with no frame on a non-`Call` as other refusals are. The reason is a gap in the register bank: with `.resumes` and the caller still current, the trapped context and the bank agree only off the x0–x5 window, and the seam's theorems could not prove the resumed context matches the bank there. The frame writes the window, so the answer is proved. The answer is unreachable on invariant states (`deleteLoopK_legal`, with `zombieDelete_legal` and `cspaceRevokeRunR_not_stuck`, stated over the revocation arm's run, for the arms), and a negative test pins it on a state whose derivation tree is broken.
- **D97. The old delete loops are retired; the census entries moved.** *Recorded 2026-12-06; the coordinator's census ruling (b) during SX53.3 part 2.* The rule stays: a definition the compiled entry runs is not listed as unexecuted. The old composition (`revokeFirstChildLoop`, `zombiePasses`, `zombieDescend`, `zombieDeleteAt`) and its measure (`ZombieReach`, `zombieOccupied` and their lemmas) are deleted. Its facts are now stated over the one loop: `deleteLoopK_legal` (no stuck exit on invariant states), `deleteLoop_slotsShrink`, `deleteLoopK_depth_never_binds` (replacing `zombieDescend_depth_never_binds`), `cspaceRevokeCdtFinalising_ok_childless` (replacing `zombiePasses_end`), and the progress measure (D98). Census moves: `KernelGuaranteeCensus` drops `zombieDescend_depth_never_binds` and `zombiePasses_end` and lists `deleteLoopK_depth_never_binds`, `zombieDelete_legal`, `cspaceRevokeRunR_not_stuck`, the restarts' progress (`cspaceRevokeRunR_preempted_lower`, `zombieDeleteRunR_preempted_lower`), `deleteLoop_slotsShrink`, `finaliseThread_keepsFinalised`, the final delete's steps keeping the derivation tree (`finaliseFinalObject_cdt`, `releaseFinalRegistration_cdt`, `retireFinalObject_cdt`), the audit reads' and the refusal frame's seam facts (`auditReadFastRefusal_not_internal`, `auditReadWord_error_not_internal`, `errorRefusalWords_frame_abi`) and `tagWord_restarts_ne`, so the theorem-liveness gate reaches every lemma under them; five helpers only the old loops used are deleted (`holdsSlots_of_zombieNextSlot`, `hasSlot_holdsSlots`, `SlotsShrink.names`, `SlotsShrink.capFinal`, `quiescentKeptOff.mono`). `KernelTransitionReachabilityCensus` drops its refusal-carrying entries (`syscallEntryCheckedR`, the `dispatch*CheckedR` routes, `replyRecvRoutedR`, the reply-receive operand arms and `RefusalCarrying.ofKernel`), which the compiled entry now reaches through the delete arms. `StateHoldPins` drops the `invocationRoutedArm` → `zombiePasses` alias, and `compiled_reach_pins.json` drops `zombieOccupied`. The specification seam (`syscallDispatchFromAbi`) became noncomputable with part 2, so the 29 specification definitions only it reached, and `checkedArmTaint` and `replyRecvAfterReplyTaint` that only they reached, are `noncomputable` and leave the compiled image; the last two drop from the pins. The pins gain the three `.elim`s of the constructors part 2 adds (`KernelError.preempted`, `KernelError.deleteStuck`, `SyscallOutcome.restarts`): the compiler generates one for every constructor of a type, no root reaches them, and the pins already hold every sibling's; they are bloat the gate rightly counts, and WS-KI removes the family. Whether one of these is in the precise kernel image is not this census's question: the compiled-reach and image-survivor gates own it, and this entry records only that the census follows them.
- **D98. A preempted run lowers a measure, so restarts end.** *Recorded 2026-12-06 at SX53.3 part 2.* The measure is the pair (occupied capability slots, unfinalised threads), ordered lexicographically (`occupiedSlots`, `unfinalisedThreads`, `deleteMeasureLt`, well-founded by `deleteMeasureLt_wellFounded`, `Capability/Invariant/Preservation/DeleteProgress.lean`). A unit that writes either empties a slot or finalises an object without filling one, and finalising a thread leaves every finalised thread finalised (`finaliseThread_keepsFinalised`). A unit that writes nothing (a pass whose budget or class is spent, a revoked child already gone) is reached only after a writing unit of the same call, so the state it stands on is already below the start; `deleteLoopK_progress` carries that as its premises. So a run that spends at least one unit ends strictly below its start, and a preempted run spent one: `zombieDeleteRunR_preempted_lower` and `cspaceRevokeRunR_preempted_lower`. Two loop changes made the measure exact. A revoked child whose slot its own passes emptied has left the source's children, so the loop goes back to the revocation's head and counts the move as a unit. And the final delete tests the slot's occupancy (`slotCapAt`) and does not delete an empty slot again. The carrier is the capability bundle with the reachable-delete bundle (`deleteProgressCarrier`), which every unit keeps.
- **D99. A delete loop's exit is pushed onto the report word, and the loop stops only while work remains.** *Recorded 2026-12-06 at SX53.3 part 2's heap measurement; the coordinator's rulings.* Measured: with the exits returned as a `DeleteRunResult`, every delete read 2 heap cells (an `Except` and a pair) and a refusal frame 13, against the gate's 0. The loop is a recursion, so its result is built before the inlined arm can take it apart; the zero-cell shape the other arms get from inlining is not available past a recursive call. Rejected: building the exit as a one-cell value (it still allocates), and running the loop twice to read its state and its exit (the second run's input is shared, so every unit's write copies). Taken: the exits push a code onto the state's report word, the per-entry word every routed arm already hands its result on (`deleteExitReported`, `SystemState.pushEntryReport`), and the arm pops it into the result it hands the dispatch (`deleteRunOfReport`), built where the dispatch takes it apart. The specification is unchanged: `cspaceRevokeRunR` and `zombieDeleteRunR` keep the loop at the three result exits, and the compiled forms are joined to them by `@[csimp]` (`cspaceRevokeRunR_eq_reported`, `zombieDeleteRunR_eq_reported`) from `deleteLoopK_map` and the push-pop identity (`popEntryReport_pushEntryReport`), so no lemma about the units is needed: the push is the exit's last write and the pop the arm's first read. The loop with its exits pushed is one out-of-line function (`deleteLoopReported`), so no caller hands it its exits as closures, which a module initializer would build and the linked image keep; `deleteLoop`, the zombie delete's run and the space change's run (`copyThreadSpacesZombieRunR`, its old root's delete read off the report through `deleteReportK`) are joined to it the same way, and the specifications are `noncomputable`, so no copy of them is compiled. The push and pop moved from `RoutedArms/Report.lean` to `EntryReportStack.lean`, below the delete loop. The confinement check (D95) walks each run's `@[csimp]` replacement with its body; the replacement names the exits only inside `deleteRunOfReport`, and since it is proved equal to the run, the run's own body, where the exits stand only as the loop's continuations, decides what the compiled form can answer. The refusal frame records its state once and branches only on its words (`errorRefusalWordsW`), so each branch returns a literal tuple and the record call is not duplicated per branch, which the state-hold gate counts. Separately, as seL4 checks for preemption only while work remains, a preemption point whose unit reached the loop's goal (a revocation's source has no child, a delete's slot is empty: `deleteGoalReached`) takes the goal exit, not a restart (`deletePreemptionExit`). The loop's limits and the ABI bound (`deleteWorkUnitLimit`, `deleteLedgerCapacity`, `deleteUnitLedgerMargin`, `kernelErrorAbiBound`) are `noncomputable` specification constants, so no module initializer holds them for the linked image to keep: compiled code decides each comparison against the literal through a `Decidable` instance proved from the constant's `_eq` theorem (`decLeDeleteWorkUnitLimit`, `decLtDeleteLedgerCapacity`, `decLeKernelErrorAbiBound`, `decLtKernelErrorAbiBound`), and the suites read the bound through a testing function proved equal to it (`SeLe4n.Testing.kernelErrorAbiBoundRead_eq`); the image's survivor list shrinks, gaining no pin. The Rust mirror of the bound keeps its own constant, which the conformance vectors pin.
- **D100. The heap channel closes with WS-UC, scheduled right after SX53.3.** *Recorded 2026-12-06; the owner's decision.* The carve's capacity check (`CarveRequest.heapAdmitted`) reads the kernel heap's free bytes, which every domain's carves draw from, so whether a carve is admitted depends on what other domains hold: a channel between domains that the flow policy does not account for. The owner's choice: close it by finishing WS-UC (UC6 to UC10), whose UC9 retires `heapAdmitted` once each carve costs its own untyped's region, scheduled right after SX53.3 and before the authority-policy proofs (SX53.6 onward), rather than by a label-partitioned heap check. Under the owner's standing rule that a plan is measured and fixed immediately before its work begins, WS-UC's first step is its plan's refresh against the tree as it then stands, with a measurement of object sizes: charging each carve its real compiled size against seL4's object sizes with a per-label slab, which the owner asked for. UC's rows are not rewritten until then.
- **D101. A table's entries are one interleaved array, an epoch is 64 bits, and the cut is at distinctness.** *Recorded 2026-12-06 at SX53.3 part 3.1; the coordinator's rulings.* Measured (2026-12-06): the HAL heap serves an allocation past its largest small class (4096 bytes) as a run of whole 4 KiB pages (`size.div_ceil(PAGE_SIZE)`), and a scalar array carries a 24-byte header, so a 4 KiB descriptor array and a 4 KiB epoch array would each take two pages, four a table, where one interleaved array of 512 16-byte entries (8216 bytes) takes three: taken, the descriptor word then a second word, the epoch at a leaf entry or the child table's object at a table entry, so the walk needs no map from physical addresses to objects. The carve is charged that run, 12288 bytes, from one Lean function mirroring the HAL's rounding (`kernelHeapCellBytes`), whose two constants Tier 3 pins against the Rust; measured on both QEMU lanes, a page table's carve reads 9 cells, 12528 bytes, and a root's 100 cells, 15816 bytes. The second word holds the epoch in 64 bits, so a map whose frame's counter would reach 2^64 is refused with `resourceExhausted`, the existing word (no seL4 error fits: its `NotEnoughMemory` is modelled as `untypedRegionExhausted`, which carries an untyped's bytes), checked after every seL4 check so the answer is seL4's whenever the bound is not hit; reaching it takes 2^64 maps of one frame, so it is unreachable in practice, and it buys the stale-record fact that an earlier epoch never equals a later one as a word. The agreement between the arrays and the flat maps needs table distinctness, which no fact held: stated as l4v states it, `unique_table_refs` with `valid_vs_lookup`, over the table's install record, which plays the mapped capability's part. The part was cut at a building boundary so one review can take it: 3.1 the storage, the bound, the primitives and distinctness kept by the install, the unmap and frame steps; 3.2 the agreement with distinctness kept by the remaining writers; the sub-parts after shift down by one.

## 4. Rows

Every row is one PR.
- It bumps the patch version and syncs the documents CLAUDE.md lists.
- It runs `test_full.sh`. When `rust/` changes, it also runs `test_rust.sh` and
  `test_aarch64_cross_build.sh`.
- It runs the QEMU exerciser gate (`scripts/qemu_exerciser_lib.sh`, the one
  site of the scenario names and heap pins).

Every Tier 3 anchor scoped to a file a row touches is swept before Tier 3
runs. Every reading a row does not name stays as it was. A sub-task's proofs
land in that sub-task.

### SX1 — Error payloads (D2, D2b, D3)

**LANDED at `v0.37.20`.** Payload fields are machine words (`UInt64`, seL4's
`word_t`), so a refusal is its discriminant and five payload words. The routed
entry report carries five word stacks beside its code stack, and the FFI words
entry hands a refusal on as those words; the error is rebuilt only in the
declassification ledger's records branch. The QEMU exerciser also runs
`failed-lookup-guard-mismatch`, which checks x1–x5; its MR4 (`bitsFound`) goes to the
buffer's `msg[4]`, which the scenario does not read.

The label is unchanged until SX73.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX1.1 | `LookupFault` (`invalidRoot`, `missingCapability bitsLeft`, `depthMismatch bitsLeft bitsFound`, `guardMismatch bitsLeft guardFound bitsFound`, seL4's `lookup_fault`). The D2 payload fields; `depthMismatch` retires into `failedLookup`. Every site sets its number: `invalidCapability` is `0` for the invoked capability and `i + 1` for argument capability `i`, and every argument capability (a receive's or reply-receive's reply capability included) is resolved through one boundary that applies it (`syscallLookupArgumentCap`, and `KernelError.argumentCapRefusal` in the compiled forms). The CNode-op refusals take seL4's: an empty source is `failedLookup true (missingCapability srcDepth)` (`cnode.c:111`). | The discriminant round trip over codes (`toDiscriminant`, `ofDiscriminant?`), the payload ignored; every `cases e <;> decide` restated per code. | `main_trace_smoke.expected` (error `Repr`); Tier 3 `KernelError` anchors; the `rust/sele4n-types/src/error.rs` mirror; `test_rust_conformance.sh` |
| SX1.2 | `errorFrame` carries the payload in seL4's MR order (x2–x5), with MR4 written to the caller's buffer `msg[4]` (D3) and the length as `setMR` returns it. Compiled refusal arms pass the payload unboxed (D2b). `syscallAbiVersion` 4 → 5. | `errorFrame_payload_roundtrip`. The error path's frame theorem restated: it changes only the caller's `msg[4]`, on a 5-word payload with a buffer. `errorFrame_x1_decodes` gains the length. | `syscall_return_abi.expected`; `abi_layout.expected` (version, payload offsets); `rust/sele4n-abi` frame decode |
| SX1.3 | **LANDED at `v0.37.21`.** A user word at or above `2^63` stays a word on the entry path. `RegValue` is a `UInt64` (`RegValue.word`, `.val` its `toNat`); the syscall number, the message info and the capability address are decoded from the word (`@[csimp]` `decodeSyscallId_eq_word`, `decodeMsgInfo_eq_word` and the router's `registerRoutedSyscallOf_eq_word`; `decodeCapPtr` reads the word as the address, and the `invalidCapPtr` refusal of a value past `2^64` it can no longer meet is deleted, its code 35 retired beside 37, no other code renumbered). The routed decodes test a range on the word before making a `Nat` (`wordLtNat`): the VSpace map and unmap's ASID and address and a map's permissions (`pagePermissionsOfWord?`), and an affinity (`SetAffinityArgs.affinityRaw : UInt64`, `decodeAffinity` on the word). A mint's badge is tested on its word (`badge.word = 0`). The fault and overflow words are read as words (`pairAddrIs`, `syncedWordFromW`, `@[csimp] syncedWordFrom_eq_w`). A configure refuses a budget or period above seL4-MCS's `MAX_PERIOD` (`UINT64_MAX / 8` ticks) with `rangeError`, as `decodeSchedContextConfigureArgsChecked` and `validateSchedContextParams` now do, and a deadline word above it with `invalidArgument 4`, so no stored budget, period or deadline reaches `2^63`. The raw-slot decodes that SX6.3, SX6.6 and SX57.1 re-decode, and the model-only calls SX7.1 re-encodes, keep their conversion; they are a registered row. | The register round trips restated on the word (`regMessageBody_word`, `regReplyRecvBody_word`, `regMessageRegs_word`); `setAffinityArgs` round trip without its word hypothesis; `decodeSchedContextConfigureArgsChecked_invariants` and `validateSchedContextParams_implies_wellFormed` gain the bound; `cspaceMintPerformAt_eq_impl` on the badge word; the routed receive and reply-receive decode theorems on `replyAddr.word`. | QEMU: `vspace-map-wide-asid`, `vspace-map-wide-vaddr`, `vspace-map-wide-perms`, `vspace-unmap-wide-vaddr`, `tcb-set-affinity-wide`, `mint-wide-badged-notification` (now measured), `configure-wide-budget-and-period`, `configure-wide-deadline`; `configure-zero-budget-max-period` and `configure-budget-over-wide-period` now expect the `MAX_PERIOD` refusal |

**Acceptance (QEMU):**
- `range-error-payload`: Copy with depth 65 returns MR0 = 1, MR1 = 64.
- `failed-lookup-depth-mismatch`.
- `failed-lookup-missing-source`.
- Each reads 0 heap cells.

### SX2 — The guard in the capability, and `resolveAddressBits` (D4, D5, D17)

**LANDED at `v0.37.23`.** The compiled resolver recurses only for the
capability and the bits where the walk stops (`resolveAddressBitsWalk`) and
answers that level with the caller's continuations (`resolveAddressBitsLevel`),
so a refused second-capability lookup builds no result on the heap. The QEMU
heap gate also runs the five second-capability guard-mismatch refusals
(`receive-reply-cap-`, `reply-recv-reply-cap-`, `configure-sched-context-`,
`set-space-root-` and `bind-notification-guard-mismatch`), `cnode-mint-guardless`,
`cnode-multi-level-copy`, `cnode-mint-unbadge-refused` (data zero) and
`set-space-root-data`/`-refused` beside the acceptance scenarios below.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX2.1 | One sub-task, because neither half compiles alone. **Capability:** `Capability` gains `cnodeGuard` and `cnodeGuardSize`; `CNode` loses `guardWidth`, `guardValue` and `depth`; the boot configs move each guard into the root capability (D5). **Resolver:** `resolveAddressBits (nodeCap) (cptr) (nBits) : Except LookupFault (SlotRef × Nat)` follows `cspace.c:126`: InvalidRoot; the guard checked before the depth; a stop at a non-CNode capability. `lookupSlot` resolves at 64 from the TCB's root capability. `lookupSlotForCNodeOp` follows `cspace.c:64`. **Deleted with their theorems:** `resolveCapAddress`, `resolveCNodeOpAddress`, `resolveCNodeOpSlot`, `resolveCNodeOpSrcRoot`, `cspaceResolvePath`, `cspaceLookupPath`, `cspaceLookupMultiLevel`, `CNode.resolveSlot`, `ResolveError`, the old K forms and `SyscallGate.capDepth`. IPC extra capabilities use `lookupSlot`, still at the rendezvous. | The resolver family restated: congruence, valid CNode, guard reject/match, `resolveAddressBits_callers_check_rights`. The new K forms by `@[csimp]`. Termination on bits, from a carve fact (radix ≥ 1). `cnodeCapGeometry` (guardSize + radix ≤ 64, guard < 2^guardSize) replaces `cspaceDepthConsistent` as the fourth conjunct of `capabilityInvariantBundle`, the position `cspaceDepthConsistent` held, so no other conjunct is re-indexed. Every lock footprint over the root's geometry re-derived. | Tier 3 :4106, :8371, :10988, :11350–:11355, :23522; `main_trace_smoke.expected` |
| SX2.2 | `Fault.capFault` carries a `LookupFault`. `faultMessageLength` becomes 4–7, at seL4's `seL4_CapFault_*` offsets. `ThreadFaultWords.lookup` becomes two words. | The fault encode/decode round trip and `faultLabel` theorems restated. `syscallCapFaultOf` agrees with the arm's refusal. | `fault_handling_4core.expected`; the fault Tier 3 anchors |
| SX2.3 | `updateCapData` (`objecttype.c:395`) under Mint (D17), the parent's kind read from the store (`capDataKind`), and SetSpace's CSpace root guard from `cspace_root_data` through it, never copied from the source. | `mintDerivedCap_rebadge_refused`; `cnodeCapGeometry` kept by Mint and by SetSpace. | `main_trace_smoke.expected` |

**Acceptance:**
- `cap-fault-guard-mismatch`: the handler reads 7 words.
- `lookup-stops-at-non-cnode`.
- `cnode-mint-guard`: a two-level CPtr resolves through a minted guard.
- `cnode-mint-rebadge-refused`.
- Every existing `cap-fault-*` scenario at its new length.

### SX3 — Receive-side refusals are capability faults (F1)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX3.1 | **LANDED at `v0.37.24`.** The wrong-kind and missing-right faults were already the lookup's (`receiveGateRefuses`, scenarios `receive-wrong-type-cap-fault`, `wait-wrong-type-cap-fault`, `reply-recv-wrong-type-cap-fault`, `receive-no-right-cap-fault`); a notification bound to another thread now joins them (`receiveBoundRefuses`, `notificationBoundElsewhere`), checked in the lookup gate and again in the wait arm after the flow check. Recv and Wait answer `CapFault(cptr, inRecv)` with `missingCapability 0` for each of: a capability of the wrong kind, a missing receive right, or a notification bound to another thread (`syscall.c:470`–`:513`). | `capFaultReceivePhase?` partition restated. Every receive arm returns no error frame but the two that SX4 and SX46 retire. | `fault_handling_4core.expected`; `main_trace_smoke.expected` |
| SX3.2 | **LANDED at `v0.37.24`.** `lookupReplyCap` is seL4-MCS's `lookupReply`: a failed lookup is its own lookup fault, a slot that holds no usable reply capability `missingCapability 0`, and the receive and reply-receive refuse with `failedLookup` carrying it. `syscallCapFaultOf` raises it as `CapFault(replyCPtr, true)` when the reply capability's lookup, re-run on the refusal's state, fails with that fault (`receiveReplyFaults`); the compiled entry re-runs the same lookup in place (`lookupReplyCapK`, `replyLookupRefusalW`) and reports the fault under report kind 3. The argument-number refusals of the reply capability are deleted. A reply object that is not free (SX4) and a reply-receive with no caller (SX7.2) keep their error frames until their rows. A failed reply-capability lookup on a receive faults, as `lookupReply` does (`syscall.c:387`). This closes the note at `SeLe4n/Platform/FFI.lean:3073`. | `syscallCapFaultOf` covers the reply lookup. | the same |

**Acceptance:** `recv-wrong-kind-faults`, `recv-no-read-right-faults`,
`reply-recv-bad-reply-faults`. Landed as `receive-wrong-type-cap-fault` and
`receive-no-right-cap-fault` (already present), and `receive-reply-cap-guard-mismatch`,
`reply-recv-reply-cap-guard-mismatch`, `receive-reply-cap-wrong-kind`,
`reply-recv-reply-cap-wrong-kind` and `wait-notification-bound-elsewhere`, each
delivered to the handler in the receive phase with its address and lookup
failure type.

### SX4 — The Restart thread state

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX4.1 | **LANDED at `v0.37.27`.** `ThreadState.Restart` is a state of its own. A cancelled IPC sets it: the endpoint, notification and reply-blocked arms of `cancelIpcBlocking` (`restoreToReadyCancelled`, now `TCB.restoredToRestart`) and `cancelAllIPC`'s waiters (`cancelledEndpointWaiterTcb`); a `cancelAllIPC` waiter carrying a fault is left `Inactive` with the fault kept, as seL4's `restart_thread_if_no_fault` leaves it (`storeEndpointWaiterFaulted`). The restart PC is written when the thread leaves its blocked state, not at activation: the model has one program counter (seL4's `NextIP`), and a rewind at activation would also rewind a Resume of a thread that was not in a system call, where seL4's `FaultIP` equals `NextIP`. `TCB.restartPc` is seL4's `getRestartPC`: the `SVC` (`pc - 4`, as `lel_syscall` stores `ELR - 4`) for a thread blocked in a system call, and the recorded `faultIp` for one blocked on its fault handler. So the thread resumes at the `SVC` with its own arguments and re-issues the call, and its user-visible PC is seL4's `FaultIP` throughout. `ipcCancelled` and its frame (`cancelledIpcFrame`, `stageCancelledIpcFrame`) retire; discriminant 57 is reserved (`retiredDiscriminants`). **A receive on a busy reply cancels its holder**, as seL4-MCS `receiveIPC` runs `cancelIPC(replyTCB)` (`endpoint.c:152`): when the reply the receive presents is linked to another caller, or stashed by another receiver that still waits (`busyReplyHolder?`), and the receiver flows to that thread, the receive arm cancels the holder's IPC in place (`cancelRecvBusyReply`, `cancelReplyHolder`: the suspend's cancel and priority revert, then `Inactive`, as `cancelIPC` leaves it) after its checks and before it receives. The cancel commits as seL4's does: a refusal after it reports the cancelled state (`cancelReceiveBusyReply`), and compiled = specification holds with no condition. The receive's lock footprints name the cancel's writes (`lockSet_receiveCancellingHolder`, `schedLockSet_receiveCancellingHolderOnCore`), and every entry family composes across it. The cancel keeps `ipcInvariantFull` (`cancelReplyHolder_preserves_ipcInvariantFull`, over the head cut's `cutCancelledCallerHead_preserves_ipcInvariantFull`, taking the teardown's queue-connectivity premises at the holder as `cancelIpcBlockingOnCore_preserves_ipcInvariantFull` takes them), and under the same premises the receive refuses nothing after it (`cancelReplyHolder_frees_reply`, `resolveRecvReplyId_cancelRecvBusyReply`). The staged dispatch payoff keeps its scope at a receive whose reply is not busy (`recvReplyNotBusy`): its receive-stage fields describe the state the dispatch is handed, and a busy reply's receive runs on the cancelled state. **Suspend of a thread already `Inactive` succeeds and writes nothing**, as seL4's `suspend` (`suspendThreadOnCore_of_inactive`), where the model refused `illegalState`; the compiled suspend admits it and hands the state back (`suspendPerform`, `suspendThreadOnCore_of_admitted`), so the entry allocates nothing. The frozen suspend cancels a blocked thread through the same `TCB.restoredToRestart`, so the frozen restart resumes it at its `SVC`. | `restoredTcb_eq` names the restart's two fields; `restoreToReadyCancelled_restarts`; `restoreToReadyCancelled_then_switch_resumes_at_restartPc`; the cancellation staging theorems restated over `restart : Bool`. | `smp_ipc_4core.expected`; `main_trace_smoke.expected`; Tier 3 `ipcCancelled` anchors |
| SX4.2 | **LANDED at `v0.37.27`.** Suspend leaves a blocked victim `Inactive` with its PC at its restart PC (its cancel moves it, then G6 writes `Inactive`), and Resume sets `Restart` (seL4's `restart`): `resumeReadyMidState`, `resumeThreadReady`. Resume is seL4's `restart` throughout (`restartThreadOnCore`): it acts only on a stopped thread (`isStopped`), so a thread that is neither `Inactive` nor blocked is left as it is with no error, and one blocked in an IPC has the IPC cancelled through the suspend before it is resumed; the frozen resume follows the same arms, and the frozen suspend cancels the blocking in every arm as the live one does (`frozenCancelIpcBlocking`; the `.tcbSuspend` agreement branches compare it whole). | `resumeReadyMidState_getTcb?_restart`, `resumeThreadOnCore_sets_threadState`, `restoreToReadyWithWake_sets_threadState`. | the same |

**Acceptance:** `cancelled-send-restarts` (a deleted endpoint under a blocked
sender; the restarted send faults), `suspend-resume-restarts`.

### SX5 — The boot builds the root task's IPC buffer (D13, D14, D15)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX5.1 | **LANDED at `v0.37.31`.** `PlatformConfig.rootServer`, supplied by the binding (`PlatformBinding.rootServerFor`, bound by `bindPlatformConfig`): four pages directly below the last boot RAM extension's region map (`rootServerBaseOf`, `rootServerReservationOf`). The sixteenth `wellFormed` conjunct `rootServerPlaced` (its own diagnostic row) holds the memory (`rootServerMemoryPlaced`: in one `.ram` region, clear of every untyped, `kernelReserved`, `kernelDevices` and every region map), the thread (`rootServerTaskPlaced`: empty buffer slot, four empty root CNode slots, a VSpace root with its table page), fresh object ids and a page-aligned user buffer address; the object budget counts the four objects. The last extension's untyped stops below the reservation (`untypedExtentsOf`, `untypedExtentBelowRootServerOf`), and the boot hands the HAL those parts as the RAM each region map describes. `region::thread_ram_covered` decides through the pure `region::thread_ram_admitted`, which admits the reservation. `PlatformConfig.withoutExtents` erases the reservation's memory too. | The `virt`, exerciser and RPi5 layout theorems (`qemuVirtRegionMap_layout` extended); `rootServerPlaced` decided per config. | `boot_map.expected`, `boot_map_qemu_virt.expected`; `test_aarch64_cross_build.sh` |
| SX5.2 | **LANDED at `v0.37.31`.** `TCB.ipcBufferSlot` (slot 2 of `spaceCells`); every slot reader, invariant and teardown covers it. | Every slot invariant over the third slot (`capTargetKindBacked`, the derivation links, `bootDerivationTreeSound`). | Tier 3 slot anchors |
| SX5.3 | **LANDED at `v0.37.31`.** `installRootServer` (`Platform/Boot/RootServer.lean`) runs after `installIrqNodes` and before `linkBootCapabilities`, seL4's `create_ipcbuf_frame_cap` and `create_it_pt_cap`, and records the eight writes it owes (four page scrubs, three table descriptors, the buffer's page descriptor). Every hardware entry passes the HAL's performer (`completePhysicalWrites`) to the boot wrapper, which performs them and installs the drained state (`drainBootPhysicalWrites`), and the host and simulation entries refuse a boot that owes writes; the HAL prints the count at Phase 5. | `proofLayerInvariantBundle_of_bootShape` reproved: the vspace bundle, one recorded live mapping, lifecycle and bookkeeping, the capability bundle, untyped disjointness with the reservation, TLB and icache quiescence. `bootFromPlatformCheckedStartedFor_proofLayerInvariantBundle`. | Tier 3 Boot.lean :3960, :3963 and the `bootSafeObjectCheck` anchors; `qemu_lean_boot_expected.txt` |
| SX5.4 | **LANDED at `v0.37.31`.** Deleted, with the exerciser's IPC-buffer pages, untyped, slots and tile theorem; the root CNode no longer holds an untyped for the buffer. No boot census was numerically pinned: the QEMU lane's census check is relational (the install allocates, with the heap's invariants intact). The boot's owed writes are pinned instead (`BOOT_WRITES`, eight on both platforms). | none (deletion) | Tier 3 negative anchor on the deleted names; `qemu_lean_boot_expected.txt` `BOOT_WRITES` |

**Acceptance:**
- `root-ipc-buffer-at-boot`: the first syscall's overflow word is read from the
  boot-built buffer.
- `root-ipc-buffer-cap`: an Unmap and remap round trip.
- The census re-pinned on both platforms' boot.

### SX6 — Capability arguments as extra capabilities (D6–D12)

`lookupExtraCaps` (`tcb.c:386`) runs in the dispatch prologue, as seL4's `handleInvocation` runs it: after the invoked capability's `lookupCapAndSlot` and before `decodeInvocation` (SX6.1).
- A failed lookup is `CapFault(that cptr, send phase)`.
- The receive-phase syscalls look none up; in SysReplyRecv a failed lookup skips the reply half with no fault.
- A missing extra capability is TruncatedMessage.
- A capability of the wrong kind is `invalidCapability (i + 1)`.
- IPC transfers still look their capabilities up at the rendezvous (`thread.c:213`).

Every sub-task re-derives `maxLockSetSize` for the lookup paths it adds.
SX6 routes and measures the 22 invocation arms that still fall back to `dispatchInvocationBy` on refusal, so each refusal reads 0.
SX6 also renumbers argument capabilities and words to seL4's operand layout, and owns the last open numbering items:
- SetSpace's CSpace root becomes argument 2 and its VSpace root argument 3, because the MCS fault endpoint is argument 1.
- The Untyped_Retype and IRQControl_Get destination lookups become `FailedLookup` with their depth operand.
- Page_Map's invoked and argument capabilities follow seL4: the frame capability is invoked, and the VSpace is extra capability 0.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX6.1 | **LANDED at `v0.37.32`.** seL4's `lookupExtraCaps` in the dispatch prologue (`handleInvocation`): for every invocation, after the invoked capability resolves and before decode and the type and right checks, the message's extra capabilities are looked up from the caller's IPC buffer `caps_or_badges` words (`lookupExtraCaps`, its allocation-free entry form `extraCapsLookupK`). A failed lookup raises `CapFault(that cptr, false)`, delivered through `deliverSyscallLookupFault` at the failing address. The receive-phase syscalls skip it (`handleRecv`). In SysReplyRecv a failed lookup skips the reply half with no fault, and the receive still runs (`handleInvocation` with `isBlocking = false` on the reply capability). An empty invoked slot is no lookup failure (`lookupCapAndSlot` hands the null capability on): the extra capabilities are looked up first, then `decodeInvocation` refuses it with `seL4_InvalidCapability`, an error and no fault, except in the receive phase (`handleRecv`); this is the empty-slot half of SX7.2's lookup rule, brought forward because the prologue fixes its order. A declared lock footprint covers every lookup the prologue makes, because the gate is declared only for a single-level root. | `syscallInvokeTyped_ok` (and `_extraCaps`); `dispatchSyscallChecked_extraCaps_before_null`; `abiEntryGate_lookupSlot_root`; `syscallCapFaultAt` and `syscallCapFaultOfW` at the failing address; `syscallEntryCheckedK_outcome_eq`; `extraCapsLookupK_eq`. | QEMU allocation gate: every non-carve reading 0 |
| SX6.2 | **LANDED at `v0.37.32`.** CNode Copy, Mint and Move: `srcRoot` is extra capability 0, and the words follow seL4 (D12); `CNodeOpWord` retires. | The decode round trips and `_error_iff`; the `capFaultReceivePhase?` send-phase case; the CNode arms' preservation. | `abi_layout.expected` (`cnodeCopyBit` block out, caps base in); `sele4n-abi` `args/cspace.rs`, `encode.rs` |
| SX6.3 | **LANDED at `v0.37.32`.** Untyped_Retype (D9) — a window of up to `CONFIG_RETYPE_FAN_OUT_LIMIT` objects, configured at 26 and derived from the lock ceiling (`retypeFanOutLimit := maxLockSetSize - retypeBaseLocks`), every refusal read before the first carve (`untypedRetypeWindow_admitsEveryCarve`), IRQControl_Get (D10), PageTable_Map, Page_Map on the frame capability (D6). The retype's object id, IRQControl_Get's line and PageTable_Map's address are read on the word (`windowWordOf`, `wordLtNat` before any `Nat`); a line past the board's last is seL4's `RangeError(0, maxIRQ)` and a table address past the user top seL4's `InvalidArgument 0`. | The retype loop's carve theorems; the map arms' preservation; the mapping-record stage; the retype, IRQControl_Get and PageTable_Map round trips below `windowWordBound`. | `args/lifecycle.rs`, `args/vspace.rs`; QEMU: `untyped-retype-wide-child-id`, `irq-control-get-wide-line`, `page-table-map-wide-vaddr` |
| SX6.4 | **LANDED at `v0.37.32`.** SetPriority and SetMCPriority with an authority TCB (D11); BindNotification; SchedContext_Bind; SchedControl_ConfigureFlags; IRQHandler_SetNotification. | The MCP authority theorems restated over the authority capability. | `args/tcb.rs`, `args/sched_context.rs` |
| SX6.5 | **LANDED at `v0.37.32`.** SetSpace in the MCS shape: the fault endpoint, CSpace root and VSpace root as extra capabilities 0–2. A TCB fault-handler slot (D8). `tcbSetFaultHandler` retires. Fault delivery reads the slot, and answers `missingCapability 0` when it holds no endpoint (`faulthandler.c:99`). A CSpace or VSpace root argument whose slot is empty or holds no object capability gets seL4's answer for it, where SX1 still answers `invalidCapability` through `resolveCallerCapSlot`. | The fault-delivery family over the slot; the slot invariants; `cnodeCapGeometry` kept by SetSpace. | `fault_handling_4core.expected` |
| SX6.6 | **LANDED at `v0.37.32`.** SetIPCBuffer: the frame capability is derived into SX5.2's slot (D7). Every buffer read goes through `lookupIPCBuffer`. `ipcBufferWordPAddr?` and `tlbFillIpcBufferOnCore` retire. The buffer address is read on the word (`ipcBufferAddrOfWord`), keeping its zero-ness and page offset, the only parts the kernel reads. | Every theorem citing the retired read, restated over the frame capability. The buffer-in-one-frame fact taken from the capability. `ipcBufferAddrOfWord_eq_zero_iff`, `ipcBufferAddrOfWord_mod_page`. | Tier 3 IPC-buffer anchors; `syscall_return_abi.expected`; QEMU: `tcb-set-ipc-buffer-wide-unaligned` |
| SX6.7 | **LANDED at `v0.37.32`.** The model-only calls get invocation targets of their own, so SX7's labels never select an operation on an endpoint or a notification (seL4: Send/Call on an endpoint is IPC and Send on a notification signals, whatever the label). `declassify` and `declassifySignal` are invoked on the `.auditTrail` capability, with the object or the notification as extra capability 0. A service-registry capability type is the target of `serviceRegister`, `serviceRevoke` and `serviceQuery`, with the endpoint as extra capability 0. Depends on SX6.2. | The service and declassification arms' preservation and non-interference restated over the new target and the extra capability. | The service and declassify QEMU scenarios re-encoded at their pins |

**Acceptance:**
- `extra-cap-lookup-fault`.
- `extra-cap-missing-truncated`.
- `extra-cap-wrong-kind`.
- `retype-num-objects`.
- `set-priority-authority`.
- `fault-handler-not-endpoint`.
- `set-ipc-buffer-frame-cap`.
- the service and declassify scenarios on their new targets.

### SX7 — seL4's syscall set and invocation labels

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX7.1 | **LANDED at `v0.37.33`.** **Labels:** Call or Send on a kernel-object capability selects its operation by the message label, numbered as seL4's generated `invocation_label` for aarch64 MCS. Model-only calls (service, audit, declassify, `mintReplyCap`, and `tcbSetAffinity`, which seL4-MCS does not have) take labels after seL4's last (56, `ARMIRQIssueIRQHandlerTriggerCore`). **Retired with the numbers:** `untypedReset`, whose reset seL4 performs inside `Untyped_Retype` (`resetUntypedCap`), as the model's carve already does (`retypeFreeIndex`). **Error delivery:** only Call receives an error; Send discards it (`syscall.c:371`). **Retired:** the per-operation syscall numbers. | The decode round trips; seam coverage per (capability type, label); the lock footprints per label; the dispatch non-interference cases; `#assert_decoder_arities`. | `abi_layout.expected` (the label table); `rust/sele4n-abi` `SyscallNumber` and labels, and the `sele4n-sys` wrappers; `check_live_arm_per_core_routing.py`; `main_trace_smoke.expected` |
| SX7.2 | **LANDED at `v0.37.33`.** The IPC syscalls become seL4-MCS's 11 (Call −1 … Yield −11, `syscall.xml`, order kept). Signal is Send on a notification; a reply is Send on a reply capability. `.reply`, `.notificationSignal` and `.notificationWait` are retired from the ABI: no register value names them, and the kernel selects each internally by the invoked capability's type after the lookup (Send, NBSend or Call on a reply capability; Send, NBSend or Call on a notification; Recv, NBRecv, Wait or NBWait on a notification), as seL4's `decodeInvocation` and `handleRecv` select `performInvocation_Reply`, `sendSignal` and `receiveSignal`. NBSend, NBRecv, NBWait, NBSendRecv and NBSendWait are added. A failed NBSend lookup is silent; NBRecv does not block. A ReplyRecv with no caller to answer replies to no one and still receives, and Recv on a notification and Wait on an endpoint follow `handleRecv`'s capability-type switch (left by SX3.2). SX7 also settles the invoked capability's two failures as seL4's `handleInvocation` (`syscall.c`) does: a failed lookup of the invoked capability (`lookupCapAndSlot`) is a capability fault on the blocking Send and Call and is dropped on NBSend, and an empty slot, which the lookup answers with a null capability, is `decodeInvocation`'s `seL4_InvalidCapability` error, delivered only to Call (`syscall.c`, `if (isCall) replyFromKernel_error`). The error itself landed in SX6.1; this row keeps its delivery only to Call. | `registerRoutedSyscall` and `syscallReadsOverflow` restated; the `capFaultReceivePhase?` partition; the IPC bundle for each NB arm. | the same; `syscall_return_abi.expected`; `smp_ipc_4core.expected` |
| SX7.3 | **LANDED at `v0.37.33`.** Recv, ReplyRecv and NBSendRecv read the reply capability from x6 (`replyRegister`). | The routed-decode theorems for the receive arms. | `abi_layout.expected` (`register reply x6`) |

**Landed beyond the three rows, at `v0.37.33`** (each a seL4 behaviour the
rows' ABI exposed): Page_Unmap is invoked on the frame capability with no
message words (`vspaceUnmapFrameCap`), and Page_Map onto an entry in use
answers `seL4_DeleteFirst` (`mappingConflict` retired); a syscall writes only
the registers seL4 writes (a Send, NBSend or Yield returns the caller's own
words, message delivery writes only `copyMRs`'s registers, a signal wake only
the badge register, and the value-returning invocations reply only on Call); a
capability fault is dropped by seL4's phase rule (`syscallDropsFault`); a
receive, and ReplyRecv's receive, complete the thread's active bound
notification first (`receiveIPC`); a Call that links no reply (no reply object
waiting, or a sender without Grant and GrantReply) delivers its message and
leaves the caller `Inactive` (`sendIPC` / `receiveIPC`), and a Call whose caller
has no TCB is refused `objectNotFound` on every arm; SchedContext_Bind takes a
notification capability (`schedContext_bindNtfn`), SchedContext_Unbind refuses
the executing core's current thread's context and unbinds the notification
(D18), finalisation clears the link at both ends, and the retire guards read
it. The rest of the piece moved to SX8 and SX42–SX45 (D20).

**Acceptance:**
- The whole exerciser suite re-encoded, at its current heap pins.
- `nb-send-bad-cap-silent`.
- `nb-recv-empty-returns`.
- `send-invocation-error-discarded`.

### SX8 — Notification scheduling-context donation, and the seL4 conformance table

Moved out of SX7 when it closed (owner's decision of 2026-11-19, "Close and
split"). SX7 landed the two link fields (`Notification.schedContextCode`,
`SchedContext.notificationCode`), SchedContext_Bind on a notification
capability, SchedContext_Unbind as seL4-MCS runs it (D18), the finalisation
clears of both ends, and the retire guards that read the link words; this
phase finishes the piece. SX8.1's table is the reference every later row
checks its operations against.

**Status: landed at `v0.37.36`.** SX8.3's restatement of `donationOwnerValid`
turned out to be unnecessary for the unbind: the invariant constrains
`.donated` holders only, and `donationChainWellFormed` constrains stacks from
the contexts that head them, so the state the unbind leaves (the holder
unbound, its caller blocked on a reply no context heads) was already admitted,
as context finalisation already reached it. The unbind and the finalisation
share one `schedContextUnbindReply` (`SchedContext/ReplyLink.lean`). Beyond
the three sub-tasks the row landed, under D25–D30: the lenders' flow invariant
`contextLendersFlow` carried by every entry, with the lend and bind checks in
static form (D27, D28); seL4's held `reply_pop` arm on every pop site, in
place, a bound holder kept bound and `donationOwnerValid`'s owner clause
relaxed from `.unbound` to "not donated"; destroy unbinding a donated context
as `schedContext_unbindTCB` does; SchedContext_Bind's two refusals lifted under
D25's label rule; the retired donation cancellation deleted and the suspend
footprint narrowed; and the notification lend at equal labels (D30). Its
remainder is SX9, SX12 and SX25 (D32).

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX8.1 | **The seL4 conformance table** (D21). One row per invocation label and per syscall: the registers and IPC-buffer words read, the registers written on success and on each error, the seL4 error codes with their payloads, and whether it blocks, each sourced from the seL4 source (the decode and perform function, file and line, of the aarch64 MCS tree). It is held in code or test data (a Lean table under `SeLe4n/Testing/`, or a fixture a producer emits), never in a `.md` file. A Tier 2 suite checks every row against the decode (`decodeSyscallArgs` and its arities, `truncationMinimum`, the register reads), the selection (`Syscall.selectOperation`) and the return (`syscallReturnShape`, the error frame), so a row that changes an operation changes its table row in the same PR. Also moved here from SX7.1: the word-first decodes the debt register's raw-slot row still holds open at its families (2) (`mintReplyCap`'s two slots) and (7) (the service register's interface id), each testing the word before any `Nat` is made. | The table's agreement with the decode and the return shape, decided over every row. The two decodes' round trips below the word bound. | the new suite; QEMU: a word `≥ 2^63` in each of the two decodes, held to 0 |
| SX8.2 | **Donation and return** (consumes SX8.1's rows for Signal, Wait, Recv and SchedContext_Bind). seL4's `maybeDonateSchedContext` in `completeSignal` and in `sendSignal`'s waiter and bound-thread wakes, recorded as the woken thread's `.bound` binding with the notification link kept on the context (D19). **Chokepoints:** the receive and the Wait share `completeSignalArm` and its fast form `notificationWaitGatedR`, once `dispatchWithCapChecked`'s `.notificationWait` arm calls `completeSignalArm` instead of inlining its body (a pure refactor, landed first in the row); every signal (the Signal syscall, `declassifySignal`, IRQ delivery) runs `notificationSignalBoundOnCore` and its in-place form, so the donation lands there, after the wake. **Donation** is `schedContextBind`'s ok-state with a refusal as the identity (`maybeDonate st nid tid`): wake first, then donate, so the bind finds the thread placed and its only scheduler write is the home core's release; the fast form is `schedContextBindAdmitted` / `schedContextBindPerform` under a word guard, `@[noinline]`, the ids passed as `Nat` codes. **Return** (`maybeReturnSchedContext`) runs only on a blocking receive: Wait's block branch, and receiveIPC's blocking path with a bound notification, before the endpoint switch, so it runs even when a sender is then found. It clears the thread's binding and `sc.boundThreadCode`, keeps the notification link, and requests a reschedule if the thread is current. After Wait's block `schedContextUnbind`'s ok-state is the specification; a receive that does not block needs its own operation, since that state clears the running core's current slot. **Decided in the row:** (1) `notificationWaitOnCore_confinedToCores` is `{executingCore}` and the donation's release writes the waiter's home core: prove the thread homed on the executing core at the call site, or widen the write and lock sets by the context and its home core's run and replenish queues; (2) non-interference: `boundSignalHidden` gains the context, and the bind gets a real projection frame (`schedContextBind_preserves_projection` is a closure-form tautology); (3) `notificationWaitOnCore_consumed_scheduler_eq` stays the wait's, and the arm's scheduler change is the bind's. | Each family's arm lemma is the old one composed with the bind's: run-queue stage, readiness, kernel-records frame, mapping-record stage, key frame and step coverage, saved registers, `ipcInvariantFull` (with `schedContextBindingBidirectional` and not-an-owner at the intermediate state), cross-core non-interference, slot confinement; the lock sets name the context and its core's queues. | QEMU: donation on a signal to a waiter, on a bound wake and on a receive that completes a signal; return on a blocking Wait and a blocking receive; every reading 0 |
| SX8.3 | Label 36 `SchedContext_UnbindObject` (the thread or notification capability as extra capability 0). **Unbind of a donated holder** with seL4's `unbindReply` (D22): the unbind succeeds, the reply link is cleared, and `donationOwnerValid` is restated so that a chain may be cut. The frozen twins: `frozenSchedContextBind` on a notification, and `frozenSchedContextUnbind`'s notification half and its success on a context bound to no thread. The link-agreement invariant (template `yieldLinksAgree`, `SchedContext/YieldLinkInvariant.lean`; the retire guards already give an erased object both words 0). | The invariant's preservation over every transition that writes either word; frozen agreement for the two twins. | `frozen_ops_suite` rows; QEMU: UnbindObject on a thread and on a notification, at 0 |

**Acceptance:** the conformance suite passes over every label; each donation
and return path above measured at 0; `sched-context-unbind-object`.

### SX9 — Notification-lend assurance

SX8's remainder on the lend's evidence (D32). No transition changes.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX9.1 | **LANDED at `v0.37.38`.** **The two-run theorem for every observer** over the checked notification lend (`maybeDonateSchedContextFlowing`, D30). An observer the context's label does not flow to: the single-run `maybeDonateSchedContext_lowEquivalent` (`InformationFlow/PerCoreSchedulerNonInterference.lean:1956`) closes it, given that the woken thread is hidden (a thread/object label coherence fact). An observer cleared for the context (so, by D30, for the thread): the lend's writes are visible, and the projection erases the inputs that decide it (`Notification.schedContextCode`, `InformationFlow/Projection.lean:371`; `TCB.scBinding*`, `:214`). **Ruled by the owner (D34):** a finer projection for that observer, which shows those words. The lend's visible writes read three more inputs, ruled when the row started: the thread's `cpuAffinity` (which core it is placed on) is shown with the binding words to an observer cleared for the thread, as D34's principle gives; the machine timer (the context's `releaseReadyHead`) stays outside the projection (covert channel CC-2), and the theorem takes the two runs' agreement on it as a premise, as the tree's one two-run theorem over an unprojected read does (`activateThreadOnCore_lowEquivalent_pair`); the thread's run-core word is read off the run-queue refinement invariant. The NI theorems that were unconditional only because the projection erased those words (the donation push, pop and keep, the Call donation, the affinity write: WS-RR RR7.22, WS-OD OD3.2 and OD4.1, WS-SM SM5.H.4) are restated with the observability hypotheses they need, superseded by D34; each consumer step discharges them from the flow gates it passes (D27, D28, D30), or, where the step makes a legitimate visible flow, is proven in the two-run form with the pair lemmas. **One consumer could not be discharged** (D36): the receive's no-sender path (`endpointReceiveDual_preserves_projection`: `cleanupPreReceiveDonation`, then `popHeldReplyHead`, then return or keep) hands a hidden receiver's loaned context back to its owner, and no gate relates the receiver's label to the context's. It takes the per-step premise `bindingLabelsEqual` (D37: every binding pair has equal labels), from which the shape the receive theorems consume, `receiveLoanReturnHidden` (the returned context or its owner is hidden), is derived, on the `endpointReceiveDualHigh` and `endpointReplyRecvHigh` steps; the two-run theorem takes the same predicate of both runs; SX18 removes it (D38, D40). **Landed:** `maybeDonateSchedContextFlowing_lowEquivalent_pair` (`InformationFlow/NotificationLendTwoRun.lean`) takes `bindingLabelsEqual` of both runs, timer agreement, `runQueueRefined` of both runs (the invariant the run-core reads come off, ruling (ay).3) and the static labelling fact `threadObjectLabelsEqual` (each thread carries its TCB's label: `LabelingContextValid` gives only a flow, and the admission reads the waiter's binding words off its TCB); its corollary `maybeDonateSchedContextFlowing_lowEquivalent_pair_deployment` discharges the labelling fact for every deployment context. | The theorem; pair lemmas (two runs, one write) for `rewriteObject`, `updateTcb`, `runEnqueueOnCore`, `releasePlace` and `markReschedulePending`, none in the tree. | Tier 3 anchors on the theorem and its five pair lemmas |
| SX9.2 | **LANDED at `v0.37.38`.** **The remaining D21 behaviour rows** in `sel4BehaviourRows` (`Testing/Sel4ConformanceTable.lean:512`), each with its scenario in `runBehaviourRows` (`tests/Sel4ConformanceSuite.lean:301`): reply_pop's held arm; SchedContext_Unbind of a donated holder with `unbindReply` (D22); suspend keeps the victim's binding; a blocking receive returns the context; SchedContext_Bind of a lender. | none (rows and scenarios) | `sel4_conformance_suite` |
| SX9.3 | **LANDED at `v0.37.38`.** **Heap scenarios on the two labelled bands** of `Exerciser.deploymentLabeling` (`Platform/Exerciser/Deployment.lean:162`). **As measured** (owner's ruling, 2026-11-24): the row first named a Call whose lend the label check refuses (D28), a notification lend refused low to high and high to low (D30), and SchedContext_Bind of a context heading a stack (D25). Under D33, D35 and D37 the two refusals cannot be reached from a booted image: every way a thread comes to hold a context (Bind, `schedContextBindLabelAdmits`; the notification lend, D30; the Call and receive lends between equal-label endpoints, D33) gives the holder the context's label, so `callLendAdmits` never refuses; a waiter carries its notification's label (the two-way wait gate) and a notification its context's (`schedContextBindNotificationLabelAdmits`), so the lend's label check never refuses. Only a boot image binding unequal labels reaches them, which SX10.1's boot check refuses. So SX9.3 measures the gates that make them unreachable, on the upper band beside `bind-upper-notification-refused`: `sched-context-bind-upper-notification-refused` (the image's context bound to the notification carved at an upper id) and `sched-context-bind-upper-thread-refused` (bound to a thread carved at an upper id), each refused `flowDenied` before any write. D25's thread half (a lender whose frame is on a live stack) is the existing `held-pop-bind-lender`; its context half is unreachable: a bind needs the context bound to no thread, a context heading a stack is held by the stack's server, and an unbind lets go of the stack (`schedContext_unbindReply`), so no state holds an unbound context that heads a stack. The refusal branches stay until SX18 deletes them (SX18.2, D38, D40). | none | `scripts/qemu_exerciser_lib.sh` expected set; QEMU: each reads 0 |

**Acceptance:**
- one two-run theorem and five pair lemmas, with the owner's ruling on the
  cleared observer recorded here;
- five new behaviour rows, each with a passing scenario;
- two new heap steps (the substitution SX9.3 records), each reading 0 on both lanes, twice;
- the one premise (`bindingLabelsEqual`, D37) registered, owned by SX18 (D38, D40): on
  the two receive steps and on the two-run theorem.

### SX10 — The equal-binding-labels invariant, begun (D36, D37, D38)

**LANDED at `v0.37.39`, wrapped at its validated point (D38).** SX9's
remainder on the lend's evidence. It lands the boot base case, the owner
clause and the slot toolkit; the invariant's preservation, the premise's
removal and the refusal deletions move to SX13–SX18 (D40), on SX11's waiter-label
invariant.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX10.1 | **LANDED.** **The boot base case.** As found: the checked boot already refuses every configured binding pair, of equal labels or not (`bootSafeTcbCheck`: a boot thread is unbound; `bootSafeSchedContextCheck`: a boot context binds no thread; `bootSafeNotificationCheck`: a boot notification binds no context), and no boot stage creates one (the idle threads, the starts, the interrupt nodes, the root server and the capability links). The Low finding reported during SX9 (that a boot image binding unequal labels boots) is withdrawn, and no label check is added: its refusal could never run. The base case is the proof: `bootFromPlatformCheckedStartedFor_bindingLabelsEqual` (`Platform/Boot/InitialThreads.lean`), under every labelling, read off the linked boot shape. `bindingLabelsEqual` moves to its own kernel module (`SchedContext/Invariant/BindingLabels.lean`) below the projection. | The boot base case: a booted state satisfies the invariant. | `syscall_dispatch_suite`: the checked boot refuses a thread bound, a thread lent, a context bound and a notification bound across unequal labels, and the unbound control boots with no binding word; Tier 3 anchors |
| SX10.2 | **LANDED.** **The owner clause and the binding words, slot by slot.** `bindingLabelsEqual` gains its fourth clause, D37's first consequence: a lent binding's owner word (`TCB.scBindingOwnerCode`) names a thread with the context's label, because the return to the owner binds the owner. Its views read the four words through the typed readers (`threadContextView`, `threadOwnerView`, `contextThreadView`, `notificationContextView`), and a step after which every binding word was already there carries it (`bindingViewsShrink`, `bindingLabelsEqual_of_shrink`). The slot toolkit states the four words of one object slot (`objBindingWords`), each view as a read of its slot, and a slot's binding shrink (`objBindingShrink`, with its free, unchanged, thread, notification and context forms), lifted to the views (`bindingViewsShrink_of_objects`, `bindingViewsShrink_of_slot`): the leaf lemmas SX14's frame family consumes. | The views' agreement with the predicate; the shrink lemmas. | Tier 3 anchors on the clause and the toolkit |

**Acceptance:**
- the boot base case proves the invariant of every booted image;
- the owner clause and the slot toolkit build, with their anchors;
- the premise `bindingLabelsEqual` stays on the two receive steps and the
  two-run theorem, its debt row now owned by SX18.

### SX11 — Blocked threads carry their endpoint's label (D38)

**LANDED at `v0.37.40`.** `endpointWaitersLabelsEqual` holds of every booted
state and is carried by every committing entry (`QueueLabelsStage`,
`SeLe4n/Kernel/QueueLabels/`). The per-dispatch blocked-sender lifts and
both shrink relations it supersedes are retired.

The state fact the Call and receive-take lends need, which no gate at the lend
can give: every endpoint gate is two-way (`endpointFlowGate`, so equality by
`endpointFlowGate_implies_eq`), and each thread waiting on an endpoint passed
it when it blocked.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX11.1 | **LANDED.** **The equality forms** of `blockedSenderFlowsToEndpoint` and `blockedReceiverFlowsFromEndpoint` (`InformationFlow/Invariant/Composition.lean`): every thread blocked sending, calling or receiving on an endpoint has the endpoint's label. The one-way forms are derived from them and retired where nothing else reads them. **The boot base case**: a booted state blocks no thread. | The boot base case; the one-way forms as corollaries. | Tier 3 anchors |
| SX11.2 | **LANDED.** **A per-entry stage** over every writer of a thread's blocked state: a frame where the write keeps the thread's IPC state, a shrink where it writes a non-blocking state, a creator where it writes a blocking state, discharged from the gate the entry checks on that thread (the send, call, receive and reply-receive arms and fault delivery). Measured on the tree at `v0.37.39`, outside `InformationFlow/` and `Testing/`: 135 files write a thread's IPC state (3,428 matching lines, 76 files outside the invariant and proof modules); 17 files write a blocking state on the line (162 sites), the creators. The existing one-way facts have 111 references in 5 files. It narrows part of `docs/REGISTERED_DEBT.md` table C ("`ipcReachable` is not carried across a trace") to these two conjuncts per entry; carrying the pack across a trace stays WS-PK's. As landed: the frames are the records' frames (the record view holds the IPC state) and the writes that keep every thread's IPC state; the shrinks are the cancellations, restores, timeouts, signal wakes, the finalisation, the carve (a fresh thread is `.ready`) and the delete chain; the creators are the checked send, call and fault delivery, each from its own gate, and the receive and reply-receive, from the gate the dispatch checks before either runs. The capability table is a frame on every arm. Every entry reads the store's invariant at the state it runs from; the syscall entry reads it after the dispatch off the records' stage, as the lenders' entry does. | Preservation by every committing entry. | Tier 3 anchors on the stage and the creators |

**Acceptance:**
- the equality forms hold of every booted state and are kept by every
  committing entry;
- the one-way forms are corollaries.

### SX12 — The origin redirect deleted (D31, D39)

**LANDED at `v0.37.41`.** The reply pop, the dispatch's replenishment
migration and the frozen composite give the context to the answered caller;
`SchedContext.donationOrigin`, `TCB.originScCode` and every resolver, guard,
write, clear, projection clause, boot shape and frozen mirror of them are
deleted, and the reply-receive lenders premise lost its origin conjunct. The
middle-frame witness is `runMiddleFrameRecipientChecks` in
`tests/SmpIpcSuite.lean`. The suspend footprint's state-level member is
deleted: the suspend writes objects in place and changes no table structure.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX12.1 | **LANDED.** **reply_pop gives a context to the answered frame's caller**, as seL4-MCS does: `donationOriginRecipient?` (`IPC/Operations/Endpoint.lean:7518`) and the `SchedContext.donationOrigin` field (`SchedContext/Types.lean:368`) are deleted with every frame lemma, projection clause, boot shape and frozen mirror that reads them: 565 lines in 66 files at `v0.37.36` (`rg -c donationOrigin` outside `docs/`). This fixes the middle-frame recipient bug, also on `main` (Low, reported 2026-11-23): on a stack O→M→N under a server holding the context, a suspend of M and then a reply to N gives the context to O, still blocked on its orphaned reply, where seL4 gives it to N. | Every theorem that splits the redirect, restated or deleted. **Settled in the row:** the origin premise (`ReplyRecvLendersPremises`, `ContextLenders/ReplyRecv.lean:361`) may vanish with the redirect; if it does not, it folds into `contextLendersFlow` or gets a `docs/REGISTERED_DEBT.md` table C line owned by WS-PK. | `smp_ipc_suite`: the middle-frame scenario as a permanent test (N receives the context, O stays unbound); Tier 3 anchors refusing the retired names |
| SX12.2 | **LANDED.** **Prose that still names the code SX8 retired**: `cleanupDonatedSchedContext` (`Capability/Operations.lean:34`, `Lifecycle/Operations/Cleanup.lean:593`, `:623`), `cancelDonation`, `cancelDonationOnCore`, `cancelBoundDonation` and `cancelDonatedDonation` (`IPC/CrossCore/Cancellation.lean:57`–`:72`, `:437`, `:2965`, `:2979`, `:3469`, `:4000`; `IPC/Operations/Endpoint.lean:7575`; `Lifecycle/Operations/Cleanup.lean:642`; `InformationFlow/Invariant/Operations.lean:5392`, `:5437`), and the labels the retargeted checks print (`tests/SuspendResumeSuite.lean:462`–`:526`, `:1672`; `tests/LivenessSuite.lean:182`, `:389`; `tests/SmpCancellationSuite.lean:36`). | none | none (prose and printed labels; no gate reads them) |
| SX12.3 | **LANDED** (deleted). **The suspend footprint's state-level member** (`lockSet_tcbSuspendOnCore`, `IPC/CrossCore/Cancellation.lean:2193`), kept beside the context member when the donation cancellation retired, but never proven needed by the release removal: prove it needed, or delete it. | The suspend's coverage theorem over the narrowed set, if it narrows. | Tier 3 anchor on the footprint's shape |

**Acceptance:**
- `donationOrigin` has no use outside `docs/` and `CHANGELOG.md`;
- the middle-frame test passes, and every other reading is unchanged;
- the origin premise is gone, folded or registered;
- no source comment or printed label names a declaration SX8 retired;
- the suspend footprint has no unproven member.

### SX13 — The equal-binding-labels invariant: the toolkit for its creating sites (D36, D37, D38, D39, D40)

**LANDED at `v0.37.42`, wrapped at its validated point (D40).** SX10's
remainder (D38), on SX11 and SX12 (D39). It lands the binding grow and the
binding-words leaf lemmas. The frame family's threading, the creating sites,
the premise's move and the refusal deletions move to SX14–SX18. No transition
changes.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX13.1 | **LANDED.** **The binding grow** (`SchedContext/Invariant/BindingLabels.lean`): a step that writes a binding word to a new value (a bind, a lend, the return to an owner) is no shrink; it carries `bindingLabelsEqual` when every word after it was there before it or pairs equal labels (`bindingViewsGrow`, with `of_shrink` and `trans`; `bindingLabelsEqual_of_grow`). One slot written, read as a grow: `bindingViewsGrow_of_tcbSlot`, `bindingViewsGrow_of_schedContextSlot`, `bindingViewsGrow_of_notificationSlot`, each taking the label equation its creating site proves. The invariant read at a holder: `bindingLabelsEqual.donated` (a lent holder and its owner both carry the context's label) and `bindingLabelsEqual.bound`. A holder whose lender has gone: `objBindingShrink.ofTcbOwnerCleared`. | The grow lemmas. | Tier 3 anchors on the grow and the readers |
| SX13.2 | **LANDED.** **The binding-words leaf lemmas the frame family's summaries need**: a thread record written keeping its binding is a slot shrink (`objBindingShrink.ofTcbBinding`, lifted to the views as `bindingViewsShrink_of_tcbBinding`), and the priority-inheritance walk keeps every thread's context and owner words (`keepsScBindingAt`, `updatePipBoostOnCore_keepsScBindingAt`, `propagatePipChainCrossCore_keepsScBindingAt`, `Scheduler/PriorityInheritance/Propagate.lean`): the binding-words reading that the walk's pointwise summary leaves out, as a sibling lemma, not a widened summary. | The leaf lemmas. | Tier 3 anchors |

**As measured (D40).** The first cut threads the binding words through the
frame family (`contextStackViewsAgree` and `contextStackLinksShrink` gain them)
and strengthens `contextLendersFlow` in place to `contextLendersLabelsEqual`.
Measured by building every `ContextLenders/*` module on it and stubbing each
failing declaration to a fixpoint: 37 declarations in 9 files (Call 3, Timer 4,
Cancel 4, Reply 3, Receive 4, Interrupt 3, Capability 2, `CapabilityOnly` 13,
`SyscallDispatch` 1) and one census witness (`Testing/ReplyStackWriteCensus.lean`);
nothing outside the lender cut fails (`lake build SeLe4n` is clean, the cut is
staged-only). Of these, 12 sites are summary lemmas that forget the binding words,
needing about 10 sibling lemmas in about 8 files outside the 78 writer files.
A second finding the stubs do not count, because a stub keeps its statement:
the pops (the return to an owner, the keep, the unheld return) grow the binding
views, so they are no longer links shrinks, and the 30 `LendersFrame` theorems
that chain a pop (`CapabilityOnly` 12, Reply 8, Cancel 6, and one each in
Dispatch, `SyscallEntry`, `CapabilityDispatch` and `ReplyRecv`) must be restated
as labelled steps. Together well over 1.5 times the row's estimate. The first
cut, with Call and Timer building on it, is kept as a patch beside the row's
notes for SX14; it cannot land alone, because every lender module after Timer
consumes the frame family it changes.

**Acceptance:**
- the binding grow and the leaf lemmas build, with their anchors;
- the premise `bindingLabelsEqual` stays on the two receive steps and the
  two-run theorem, its debt row now owned by SX18.

### SX14 — The cancel pops to the frame's recorded caller (D40, D41)

**LANDED at `v0.37.43`, wrapped at its validated point (D32).** SX13's
remainder, first half. It lands SX14.1, which changes one transition: the
cancel's pop reads the frame's recorded caller (D41). The rest of the row as
first planned (the frame family threaded, the pops as labelled steps) is split
by D42 into SX15 (the binding siblings and the one-slot grow toolkit, additive)
and SX16 (the frame family threaded and the pops as labelled steps, one unit).

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX14.1 | **LANDED.** **The cancel pops to the frame's recorded caller** (D41, "Match seL4": seL4's `reply_pop` donates to `reply->replyTCB`). `cancelledCallerDonation?` reads the victim's frame only where it records the victim as its caller (`replyRecordsCaller`, a word compare of the stored reply's caller code, allocation-free), and the compiled head cancel's gate (`headReplyCancelInPlace`) reads the same word, so the `@[csimp]` form agrees. The guard agrees with the unguarded read wherever the reply linkage holds (`cancelledCallerDonation?_eq_unguarded_of_linkage`, from `replyRecordsCaller_of_linkage`); its consumers that read the head case take the linkage from `ipcInvariantFull` or the reply's recorded caller from the finalisation (`replyCallerFinalisable_cases`). `cancelledCallerDonation?_independent_of_victim` is retired. So the cancel's pop recipient is the frame's recorded caller, whose label `contextLendersLabelsEqual` equates with the context's (SX16.2 discharges the owner obligation from it). | The agreement lemma; the guard's `some`/`none` cases; the in-place equality. | Tier 3 anchors on the guard, its agreement and the in-place gate; the cancellation suite's foreign-caller witness |

**As measured (D32).** On the landed guard, the cut that threads the frame
family and restates the cancel's pops as labelled steps builds through Call,
Timer and Cancel (the cancel's return now needs no premise:
`returnDonationToCancelledCaller` keeps the stage from the frame's caller).
Building every `ContextLenders/*` module on it and stubbing each failing
declaration to a fixpoint leaves 45 declarations in 10 files (`CapabilityOnly`
21, Receive 6, Interrupt 4, Reply 3, `ReplyRecv` 3, Capability 2, Dispatch 2,
`SyscallDispatch` 2, Fault 1, `SyscallEntry` 1) and the census witness. A stub
keeps its statement, so the count leaves out the pops still stated as frames
(about 24: `CapabilityOnly` 12, Reply 8, and one each in Dispatch,
`SyscallEntry`, `CapabilityDispatch` and `ReplyRecv`) and the creating sites'
hypotheses still to thread (the bind and the notification lend under the
interrupt, the declassified signal and the receive, the fault delivery's
receiver equation). Against the row's 3–4 sessions, two of them spent (the
stop on the cancel's owner obligation, then the guard and the cancel), the
remainder is about four more: well over 1.5 times the estimate. The cut is
kept as a patch beside the row's notes for SX16; it cannot land alone, because
every lender module after Cancel consumes the frame family it changes.

**Acceptance:**
- the cancel's resolver reads the frame's recorded caller, agreeing with the
  unguarded read wherever the reply linkage holds, with its anchors and the
  cancellation suite's foreign-caller witness.

### SX15 — The binding siblings and the one-slot grow toolkit (D40, D42)

**LANDED at `v0.37.44`.** Every sibling, the finalisation's binding shrink and
the toolkit landed as stated, within the measured scope; no transition changes.
The finalisation's binding shrink (`FinaliseBindingShrink`) takes one step
lemma per hypothesis of the finalisation's closure except the two reply pops
(`FinaliseReplyStep`, `FinaliseUnheldStep`), which hand a donated context back
and so write binding words anew: they are SX16's labelled steps.  The cut's
owner-word clear is read as a binding shrink (`bindingViewsShrink.ownerCleared`),
since it keeps the slot's context word.

SX14's remainder, first half (D42): what the frame family needs that does not
depend on threading it, landed alone on the committed base. Each sibling is a
lemma stated beside the summary it complements, never a widened summary, and
no twin of the frame family: it reads the binding words (`objBindingWords`)
the summary forgets. No transition changes.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX15.1 | **The binding siblings.** Each summary that forgets the binding words gets a sibling reading them, as an exact frame of every slot's binding words or as a slot-by-slot keep-or-clear (`bindingWordsKeptOrCleared`, a binding shrink): the capability transfer's object cases, the splice and the notification-queue removal, the slot links' reach, the VSpace-root-only write, the final retire, the off-taint agreement and the timeout abort. The finalisation's steps carry their binding shrink separately from `finaliseWrite` (not a new conjunct of it: 129 `rcases` sites), one sibling per step the finalisation folds over, on the primitive writes they compose. | The siblings. | Tier 3 presence anchors |
| SX15.2 | **The one-slot grow toolkit.** A thread, context or notification slot written by a creating site is read as a stack shrink (`contextStacksShrink`) with a binding grow (`bindingViewsGrow`), each form taking the label equation its creating site proves; the two carry the lenders' flow and equal binding labels together (`contextLendersFlow_bindingLabelsEqual_of_grow`). | The toolkit. | Tier 3 anchors, a relation anchor on the carrying theorem |

**As measured.** About 12 sibling lemmas in 9 files (SX13's measurement:
12 sites, about 10 lemmas in about 8 files), the finalisation's binding shrink
over the steps its fold takes (about 11, with the primitive writes they
compose), and the toolkit's three slot forms with the carrying theorem.

**Acceptance:**
- every sibling and toolkit lemma builds on the committed base, with its
  anchors; nothing in the frame family changes.

### SX16 — The frame family threaded, the pops as labelled steps (D40, D42)

**LANDED at `v0.37.45`.** Both sub-tasks landed as one unit, within the
measured scope, with no transition change and no stub.  The links shrink's
binding field is a keep-or-clear of every slot's binding words; SX15's
carrying theorem is restated over the lending labels
(`lendingLabelsEqual_of_grow`) with its stack half a stack-only slot lemma
(`contextStacksShrink_of_slot`), and the old form is retired.  The reply pops'
owner is the frame's recorded caller at the pre-reply state, carried across
the reply leg's links shrink (`calledFrame_labelEq`) from the reply linkage of
the dispatch's IPC bundle; the finalisation's two reply pops are labelled
steps, the unheld pop's owner read from its own admission
(`LendersStep.finaliseReplyUnheldPop`).  The creating sites' label equations
sit in the entries' premise packs (`LendersDispatchPremises`: `waiters`,
`bindThread`, `bindNotification`, `declassifySignal`; `ReceiveLendersPremises`,
`ReplyRecvLendersPremises`, `FaultLendPremises`), and the flow bridges they
replace are retired; SX17 discharges them.

SX14's remainder, second half (D42), on SX15. The frame family carries both
halves of the lending invariant, and every step that does not create a binding
is shown to keep it. One unit: every lender module after Cancel consumes the
frame family it changes, so nothing lands before all of them build.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX16.1 | **The frame family threaded** per ruling (ag): SX8's `contextLendersFlow` is strengthened in place to label equality and renamed `contextLendersLabelsEqual` (D37's second consequence); the carried stage is its conjunction with `bindingLabelsEqual` (`lendingLabelsEqual`). `contextStackViewsAgree` and `contextStackLinksShrink` gain the binding words, `chainObjectsKept` keeps them on thread and notification slots, and the leaf lemmas take a slot's binding shrink (SX13's toolkit). The leaf lemmas and summaries read the binding words through SX15's siblings and the creating writes through its toolkit. Every creating site takes its label equation as a hypothesis of its step, surfaced in the entry's premise pack, which SX17 discharges; no step is stubbed. | The frames and shrinks over the lender cut: of the 37 measured declarations, the 25 that create no binding (Call 2, Timer 4, Cancel 4, Reply 3, Capability 2, `CapabilityOnly` 8, `SyscallDispatch` 1, Receive 1) and the census witness. | Tier 3 anchors on the strengthened predicate and the threaded frame |
| SX16.2 | **The pops as labelled steps.** A labelled step (`LendersStep ctx st st'`: the stage carried from `st` to `st'`, and the store's invariant at `st'`), with its identity, composition, the frame read as a step and the stage. The 30 `LendersFrame` theorems that chain a pop are restated as labelled steps, each pop discharging its owner obligation inside the step at its own pre-state (FINDING 1: proof obligations, not premises): the cancel's return to the frame's recorded caller (D41: the cancel's guard makes the recipient the frame's caller, so `contextLendersLabelsEqual` names it), the reply's return from the answered caller (since SX12, the frame heading the context, through `contextLendersLabelsEqual` at the pre-reply state), the next owner from `replyStackOuterCaller?` through `contextLendersLabelsEqual`; the keep and the clears are shrinks. | Preservation by every pop, in place and cross-core. | Tier 3 anchors on the labelled step and the pops |

**As measured (D42).** The cut kept from SX14 (the cancel's pops already
labelled steps), the 45 failing declarations in 10 files and the census
witness, about 24 pops still stated as frames, and the creating sites'
hypotheses threaded into the entries' premise packs: about three sessions.

**Acceptance:**
- every lender module builds over the threaded frame family, with no stub;
- every pop is a labelled step whose owner obligation is discharged inside it;
- the creating sites' label equations are the only hypotheses the stage adds.

### SX17 — The creating sites, and preservation over every writer (D40)

**LANDED at `v0.37.46`.** Within the measured scope (17 declarations in 7
lender files, against the plan's 12), with no transition change and no stub.
The receive take and the reply-receive take read the dequeued thread at the
receive leg's own state: the receiver itself, or the send queue's head, which
is blocked on the endpoint and so has its label
(`endpointReceiveDualWithCapsOnCore_dequeued_labelEq`, from the receive gate,
`queueHeadBlockedConsistent` and SX11's `blockedSenderLabelsEqual`).  The Call
lend and the fault delivery read the waiters each entry takes at its own state
beside the records.  Bind reads its label gate
(`dispatchCapabilityOnlyChecked_bindLabels`).  The declassified signal's lend
was found checked, not unchecked: the dispatch runs it under the lifted
context, whose generic check is `donationContextFlows`, so its step takes no
premise.  The packs carry no label equation (Tier 3 negative anchors).  The 41
writer files that write no stack view needed no new theorem: every writer a
committing entry reaches is covered inside that entry's labelled steps since
SX16, and the in-place files are proof support for the `@[csimp]` fast forms.

SX13's remainder, second half: the label equation of every step that writes a
binding word to a new value, discharged, so the stage holds of every committing
entry with no added hypothesis.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX17.1 | **The creating sites.** Bind (D35) and the notification lend (D30) check equal labels directly. The Call lend and the receive-take lend get the receiver's label equal to the lender's from SX11 and the step's gate: the Call's `applyCallDonation` takes the receiver's equation from SX11's `endpointWaitersLabelsEqual` at the pre-state (the receiver blocked receiving on the endpoint) with the caller's gate (`endpointFlowGate_implies_eq`), and the server's from the caller's own binding (`bindingLabelsEqual.bound`); the receive take, from the receive gate and the dequeued caller blocked calling. `LendersDispatchPremises` gains `endpointWaitersLabelsEqual` and the queue heads' consistency at each syscall's pre-state; fault delivery takes its gate from its checked branch with the waiters at its state. Measured: 12 of the 37 declarations, at the binding writes (Call 1, Receive 3, Interrupt 3, `CapabilityOnly` 5: the notification bind and unbind, the context's thread word on Bind and Unbind, the reply unbind), and the 41 of the 78 writer files that write no stack view (SchedContext Bind, Unbind and BindingAffinity; notification bind, link, donation and signal; the lifecycle cleanup and finalise; `ReschedulePendingArms`; the in-place fast forms; `FrozenOps`). | Preservation over every writer: every committing entry carries the stage under SX11's and the records' stages alone. | Tier 3 anchors on the creating sites and the premise pack |

**Acceptance:**
- every writer of a binding view preserves the invariant;
- the stage holds of every committing entry with no hypothesis SX14 added.

### SX18 — The premise moved (D40, D43, D44)

**LANDED at `v0.37.47`, wrapped at SX18.1 (D44).** The premise is off both
receive steps: `NonInterferenceStep.endpointReceiveDualHigh` and
`endpointReplyRecvHigh` carry no `bindingLabelsEqual`, and the standing
per-state slot beside the object-store invariant takes it
(`step_preserves_projection`, `NonInterferenceTrace.cons`,
`composedNonInterference_step`, `composedNI_withSwitchDomain`,
`composedNI_two_steps`, `syscallNI_coverage_witness`, the per-core headline
`nonInterference_perCore` with its lifts and
`PerCoreNonInterferenceStep.kernel`, and
`syscallEntryChecked_success_perCore_NI`). The receive steps read the hidden
loan return off the slot (`receiveLoanReturnHidden_of_bindingLabelsEqual`).
The notification lend's two-run theorem already took it of both runs as a
standing hypothesis and is unchanged. No transition changes. SX18.2 as first
stated became SX19 (the Call lend's refusal, D28) and SX20–SX22 (the
notification lend's check, D30, which the carried invariants do not make
unreachable: D43, D45).

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX18.1 | **LANDED at `v0.37.47`.** **The premise moved**, per ruling (a) under D29: `bindingLabelsEqual` leaves `endpointReceiveDualHigh` and `endpointReplyRecvHigh` and moves to the standing per-state slot beside the object-store invariant (`step_preserves_projection`, `NonInterferenceTrace.cons`); the notification lend's two-run theorem keeps it as a standing hypothesis of both runs. Its `docs/REGISTERED_DEBT.md` row narrows to a table C line owned by WS-PK (carrying it across a trace) and does not close. | `endpointReceiveDual_preserves_projection` and `endpointReplyRecv_preserves_projection` without the per-step premise. | Tier 3 anchor refusing the per-step premise |

**Acceptance:**
- the premise is off both receive steps, standing beside the object-store
  invariant, and its debt row narrowed.

### SX19 — The Call lend's refusal deleted, the lend parameter retired (D28, D44)

SX18.2's first half, as measured (D44).

**LANDED at `v0.37.48`.** Measured before the cut: 295 declarations in 73
files (1.35x SX18's 219/57, under D32's wrap). The admission was first
proved true at every committing entry's arm state from `bindingLabelsEqual`
(the fault leg reads the spilled state, which keeps it), so no reachable
behaviour changed. No heap scenario measured D28's refusal (unreachable from
a booted image), so the heap gate's expected set is unchanged.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX19.1 | **LANDED at `v0.37.48`.** **The Call lend's refusal deleted** as retired code: `callLendAdmits`' refusal (D28) and `receiveLendAdmits` with it, and the `lend : Bool` argument they feed: the gated donation (`applyCallDonationOnCoreWhen`) and resolver (`callLendSchedContext?`), the in-place unlent arms (`callWakesUnlentInPlace`, `receiveCallTakesUnlentInPlace`, the ReplyRecv unlent arms), the Call, fault, receive and ReplyRecv legs' argument, their compiled forms, NI case splits, refusal rows and heap scenarios. Measured at SX18: 219 declarations in 57 files take the argument. | Each consumer restated over the unchecked lend; the Call lend's label equation stays SX17's (the waiters and the gate). | Tier 3 negative anchors on the deleted definitions; the census and anchor sweep over every file the cut touches; the heap gate's expected set |

**Acceptance:**
- no lend admission and no `lend` argument remain; every Call, fault and
  receive-take lend is seL4's.

### SX20 — The records view extended (D45)

**LANDED at `v0.37.49`.** Measured before the cut: the extension touched
17 files (358 lines added, 118 removed). The records view now holds every
field `notificationLabelsCoherent` reads, so each of the records frames keeps
it with no new proof; eight writers became core frames. No transition
changes.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX20.1 | **LANDED at `v0.37.49`.** **The records view extended**: `TcbRecordView` gains the thread's `ntfnPrevCode` and `ntfnNextCode`, and `recordViewOf` a notification's view (`Notification.recordView`: its bound thread, queue head and queue tail). Every records frame that writes or relinks those fields is restated as a core frame (`RecordsCoreFrame`, the view with the links erased and the notification view constant), which keeps the kernel records only: the bind and the unbind, the notification stores of the signal and the wait, `linkNtfnWaiter`, `detachNtfnHead` and `of_ntfnLinksRewritten`. Each consumer of a frame gains a core sibling. The unused `RecordsFrame.of_kept` and `recordViewOf_congr` are deleted. | Every records frame re-proved against the extended view; the core frame's preservation of the kernel records. | Tier 3 anchors on the extended view, the core frame and the restated writers; negative anchors on the deleted lemmas |

**Acceptance:**
- every records frame keeps coherence's reads, and every writer of them is a
  core frame.

### SX21 — Notification label coherence carried (D43, D45, D46)

**LANDED at `v0.37.50`.** Measured before the proofs, by a stub pass to its
fixpoint: the extended family (SX11's, renamed `QueueLabels*`) grew from 3554
to 4602 lines over 14 files, about 90 more in the agreement's definitions and
the boot implication, inside the row's estimate. The carried form is
`notificationLabelsAgree` (D46). No transition changes.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX21.1 | **LANDED at `v0.37.50`** (`QueueLabelsStage`, the label part, D46; the three queue arms' `hTeardownProj` moved to SX22.2, `abortHolderProjectionStable_of_neighbourHigh` having been retired with the holder abort at `v0.36.136`). **`notificationLabelsCoherent` as a per-entry stage**: a notification's bound thread, its wait queue's threads and their queue links carry its label (the two-way `notificationFlowGate`), carried across every kernel entry beside SX11's endpoint waiters. Its boot base case is the boot's check (`bootAndInitialiseFromPlatformOn`). Every records frame is a coherence frame (SX20); the stage's own proofs are the core frames (SX20.1) and the records steps and stages, classified as frame, shrink or creator, each creator (the Wait, the bind) taking the new member's label from its two-way gate. Closes the queue-label-uniformity row of `docs/REGISTERED_DEBT.md`. | Preservation over every writer of a notification's bound thread, its wait queue, the threads' queue links and their IPC states; the coherence hypotheses retired if they fall out of the stage: `declassifiedSignalReceiver_flow_ordinary_of_coherent` and `footprint_receiver_at_notification_label` (`InformationFlow/DeclassifiedSignal.lean`, `InformationFlow/NonInterferenceCrossCore.lean`, `API.lean`), and `abortHolderProjectionStable_of_neighbourHigh`'s neighbour clause with the three queue arms' `hTeardownProj` (`IPC/CrossCore/CancellationNI.lean`); any that does not fall out gets its own row. | Tier 3 anchors on the stage and its entry theorems |

**Acceptance:**
- every committing entry carries notification label coherence with no added
  hypothesis.

### SX22 — The notification lend's check deleted (D30, D43, D46, D47)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX22.1 | **LANDED at `v0.37.51`** (D47: proved true at every site before the deletion; the fourth site is the completed-signal arm of a receive, `completeSignalArm`, and the ReplyRecv arm that completes a signal, whose lend follows the checked wait and its two-way gate; the interrupt path's labelling context, read only for the check, retired with it). **`donationContextFlows` deleted** as retired code, with `maybeDonateSchedContextFlowing`, its generic and compiled forms, NI case splits and refusal rows, at its four sites: the signal arm, the declassified signal, the interrupt delivery and the completed-signal arm. The woken thread's label equation comes from SX21's coherence and `bindingLabelsEqual`'s notification clause. | Each consumer restated over `maybeDonateSchedContext`; the two-run theorem over `maybeDonateSchedContext`. | Tier 3 negative anchors on the deleted definitions; the census and anchor sweep; the heap gate's expected set |

**Acceptance:**
- the notification lend is seL4's, unchecked, and every entry still carries the
  lending labels.

### SX23 — The records view extended with the endpoint queue links (D45, D47)

**LANDED at `v0.37.52`.** Measured by a stub pass to its fixpoint over the 75
modules downstream of the records view: 18 Lean files (386 lines added, 148
removed), the size of SX20's extension. No transition changes.

Measured when SX22.2 started: the queue arms' teardown reads the victim's two
endpoint-queue neighbours and the endpoint's queue ends, and no frame carried
per entry keeps them (`TcbRecordView` holds a thread's reply view, IPC state,
thread state, fault flag and notification-queue links, and nothing of an
endpoint queue). As D45 did for the notification fields, the view gains them,
so every records frame keeps them, and their writers are restated as core
frames. No transition changes.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX23.1 | **LANDED at `v0.37.52`** (the view holds `queuePrevCode`, `queueNextCode` and `Endpoint.recordView`, the four queue-end codes; the back-pointer stays out, naming the same predecessor or the endpoint's head; the writers are `RecordsEndpointFrame`s, core frames that keep the notification queues' reads, so SX21's notification coherence still crosses them with no new proof; the modules named below that also write an IPC state reach the records family as `RecordsStep`s, which claim no view, or through the restated primitives: `storeTcbQueueLinks`, `endpointQueuePopHead`, `endpointQueueEnqueue`, `endpointQueueRemoveDual`, `endpointQueueRemove` with its neighbour patches, and `storePopHead`; `RecordsFrame.storeEndpoint`, `notParked` and `modifyObject` deleted as unused). **The records view gains a thread's endpoint-queue links** (`queuePrev`, `queueNext`) and an endpoint's queue ends, so every records frame keeps them. The writers of them are restated as core frames (`RecordsCoreFrame`): the dual queue's enqueue and remove (`IPC/DualQueue/Core`), the in-place pops and enqueues (`PopInPlace`, `EndpointEnqueueInPlace`), the transport and the Call legs, the four ReplyRecv take-in-place modules, the lifecycle's cleanup and suspend, and the cancellation arms (`ReschedulePendingArms/Cancellation`). | Each writer's core frame; the records family's existing frames re-proved over the wider view where they read it. | Tier 3 anchors on the view's new fields and the core frames |

**Acceptance:**
- every records frame keeps the endpoint queue links and ends, and every writer
  of them is a core frame.

### SX24 — The endpoint queue links' labels carried, the queue arms' teardown discharged (D46, D47)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX24.1 | **LANDED at `v0.37.53`** (`endpointQueueLabelsAgree`, an endpoint's queue ends at its label and a thread's endpoint-queue links at its own, the third part of `QueueLabelsStage`, its boot base `bootFromPlatformCheckedStartedFor_endpointQueueLabelsAgree`; the enqueue a growth under the gate's label equation, every other writer kept, the cancel's in-place pop and removal through `popHead_inPlace` / `queueRemove_inPlace` under the guards they already check; `cancelIpcBlocking_preserves_projection_high` and its per-core form prove the teardown invisible on every arm, so `cancelIpcBlockingOnCore_cancellation_NI` and its SMP form take the carried labels instead of `hTeardownProj`, and the reply-arm corollary is retired; measured at 13 files, about 1,600 lines added, inside the estimate, no wrap).  **The queue arms' teardown projection discharged**: `cancelIpcBlockingOnCore_cancellation_NI` and its SMP form lose `hTeardownProj` for the `.blockedOnSend`, `.blockedOnReceive`, `.blockedOnCall` and `.blockedOnNotification` arms. It did not fall out of SX21 (moved from SX22.2, D47): the dequeue rewrites the endpoint or notification object and splices the victim's neighbours, and no theorem proves those writes invisible for a high victim; and an endpoint queue's links carry no label fact (SX11 carries the waiters' labels, SX21 a notification queue's links). So the row carries, over SX23's view, an endpoint queue's link labels beside `endpointWaitersLabelsEqual`, as `notificationLabelsAgree` carries a notification's, and proves each arm's teardown projection-preserving from them. | The link-label clause carried across every entry; the teardown's projection theorem per arm, from the victim's label, its object's label and its neighbours'. | Tier 3 anchors on the hypothesis-free theorems; the negative anchor on `hTeardownProj` |

**Acceptance:**
- cancelling a high thread blocked on an endpoint or a notification is
  invisible with no teardown-projection hypothesis.

### SX25 — One in-place ReplyRecv reply leg and the composed blocking receive (ruling r, D48)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX25.1 | **LANDED at `v0.37.54`** (`ReplyRecvLegGuards.lean`, `ReplyRecvBlockComposed.lean`; the narrowed row ran about 2x its estimate and was finished whole, D48). **One in-place reply leg over the five reply arms** (no pop, donated, held, unheld, unlinked) with one family of carried guards: each arm's leg carries the receive guard, the Send-take guard and the Call-take guard (15 of 15, the four missing ones filled). **The composed blocking receive** for every answer (message, capabilities, fault) and length (four words, 120 words), one arm-generic performer per answer and length (`performReplyRecvArm{Delivered,CapsDelivered,FaultAnswer}{,Long}`) and one `_eq` to the specification (`replyRecvAnsweringOnCore_arm_inPlace`), the held arm gaining the long, capability and fault shapes. The held arm's guard reads the context the pop leaves the receiver (it owns it, or the popped frame is the stack's last: `replyIsStackBottom`), so a server lent its context by the call it answers blocks in place. | The per-arm leg equalities cased over once; the arm proofs in `RefusalCarryingReplyRecv.lean` restated over one arm selector (`replyRecvBlockArmCode`, out of line). | QEMU: the held reply-receive at one and 120 words, installing at one and 120 words, and answering a fault at one and 120 words, each 0 |
| SX25.2 | **The blocking per-arm modules retired**: `EndpointReplyRecv{,Donated,Unheld}InPlace`, `LongReplyRecv{,Pop}InPlace` and the ReplyRecv half of `EndpointReplyHeldInPlace`, with the per-arm blocking performers of `ReplyRecvCapsDelivered`, `FaultAnswerInPlace` and `LongFaultAnswerInPlace`; what the surviving files use moved first (the reply-leg and pop frames into `ReplyLegFrame`, `ReplyPopFrame`, `ReplyUnheldPopFrame` and `LongReplyRecvFrame`, the per-arm leg equalities and receive guards into `ReplyRecvBlockComposed`). | none beyond SX25.1 | Tier 3 anchors refusing the retired names |

Baseline at `v0.37.53` (`leanc -c -O3 -DNDEBUG`, standalone): `RefusalCarryingReplyRecv.c`
is 21,021,237 bytes and compiles in 769 s.

**Acceptance:**
- every blocking ReplyRecv shape answered in place over every reply arm, under one proof;
- the blocking per-arm modules deleted;
- `RefusalCarryingReplyRecv.c` and its compile time no larger than the baseline (met at `v0.37.54`: 14,643,899 bytes, 607 s);
- every heap reading 0.

### SX26 — The Send-take receive leg composed (D48)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX26.1 | **LANDED at `v0.37.55`** (`ReplyRecvTakeComposed.lean`: `replyRecvAnsweringOnCore_arm_take`, one performer per answer and length `performReplyRecvArm{Take,TakeCaps,FaultTake}Delivered{,Long}`; the take arms of `RefusalCarryingReplyRecv.lean` routed by one out-of-line selector `replyRecvTakeArmCode`; QEMU steps for 13 of the 21 shapes it brings in place: the unheld and unlinked takes at 120 words, inert and installing, the held arm's four takes, and the fault answer's take on the rendezvous arm at 120 words and on the held and unlinked arms at one and 120 words, each 0; the donated arm's six take shapes and the unheld fault take's two have no exerciser scenario to build on, so their steps are carried to SX27.1). **The Send-take leg composed for every arm and answer**: a reply-receive whose receive leg meets a queued sender takes it in place over SX25's reply leg and guard family, for the five reply arms, the three answers and both lengths, under one `_eq`. | The take leg's equality over the arm; the take arms of `RefusalCarryingReplyRecv.lean` restated over it. | QEMU: one step per shape it brings in place, each 0 |
| SX26.2 | **LANDED at `v0.37.55`** (what the Call takes, the leg guards and the composed take read moved first, measured over the constants they use, into `ReplyRecvTakeFrame.lean`). **The take modules retired**: `ReplyRecvTakeInPlace`, `LongReplyRecvTakeInPlace`, `ReplyRecvFaultTakeInPlace`, `ReplyRecvUnlinkedTakeInPlace`. | none beyond SX26.1 | Tier 3 anchors refusing the retired names |

**Acceptance:**
- every Send-take ReplyRecv shape answered in place over every reply arm, under one proof;
- the per-arm take modules deleted;
- `RefusalCarryingReplyRecv.c` and its compile time no larger than SX25's (met at `v0.37.55`: 13,204,415 bytes, 535 s, against 14,643,899 bytes and 607 s);
- every heap reading 0.

### SX27 — The Call take composed, and the composed path's acceptance (D48, D49)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX27.1 | **LANDED at `v0.37.56`** (`ReplyRecvCallTakeComposed.lean`: `replyRecvAnsweringOnCore_arm_callTake`, one performer per answer and length `performReplyRecvArmCall{Take,TakeCaps,FaultTake}Delivered{,Long}`; the Call-take arms of `RefusalCarryingReplyRecv.lean` routed by one out-of-line selector `replyRecvCallTakeArmCode`). **The Call take with its donation for every arm and answer**: a reply-receive whose receive leg meets a caller queued by a capability-free `Call` takes it in place over SX25's reply leg, for the five reply arms, the three answers and both lengths, under one `_eq`; the caller's context is lent to a server holding none (`callLend`), and the held arm, whose server keeps its own context, takes the Call without a lend. | The Call take's equality over the arm; the Call-take arms of `RefusalCarryingReplyRecv.lean` restated over it. | QEMU: the rendezvous and unlinked arms' Call take at 120 words, granting a capability, and both (six shapes, each 0; the `queued-caller-*` scenarios answer a partner whose `Call` lent nothing, so they run the rendezvous arm); the donated arm's six shapes, the rendezvous and unlinked arms' fault-answer shapes and the rest of the QEMU work moved to SX28 (D49) |
| SX27.2 | **LANDED at `v0.37.56`** (what the surviving modules read moved first, measured by a Lean environment closure, into `ReplyRecvCallTakeFrame.lean`). **The Call-take modules retired**: `ReplyRecv{Call,DonatedCall,UnlinkedCall}TakeInPlace`; the store-reader hygiene rows regenerated. The composed path's final acceptance: every ReplyRecv shape (90) in place under one proof; `RefusalCarryingReplyRecv.c` size and compile time against SX25's baseline and SX26's. | none beyond SX27.1 | Tier 3 anchors refusing the retired names and imports, break-tested |

**Acceptance:**
- every ReplyRecv shape (5 reply arms × 3 receive legs × 3 answers × 2 lengths, 90) answered in place under one proof per receive leg;
- the per-arm Call-take modules deleted;
- `RefusalCarryingReplyRecv.c` and its compile time no larger than SX26's (**met at `v0.37.56`**: 13,074,785 bytes against 13,204,415; 480 s and 477 s on two quiet runs against 535 s; the four Call-take and Call-fault arms inline over out-of-line admission tests (a `Bool`, or the selector's code on the fault arms) and out-of-line answers returning the state and taking the reply's inline words, read once by the arm on the pre-state, in place of the replier's register file, so nothing is allocated and the server's frame write copies nothing);
- every heap reading 0.

### SX28 — The context-holding server's Call take in place (D49, D50)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX28.1 | **LANDED at `v0.37.57`** (`ReplyRecvCallTakeComposed.lean`: `ReplyRecvArm.CallAdmitsOwn`, `ReplyRecvArm.CallAdmitsAt`, `ReplyRecvArm.callTakeGuardOwn`, `ReplyRecvArm.callOwnGuard`, `ReplyRecvArm.donated_serverBound_head`; every Call-take performer takes `lends`; `RefusalCarryingReplyRecv.lean`: own-context codes 6 to 8 through `replyRecvArmCallCode`, `replyRecvCallLendsOfCode`; `RefusalCarryingReplyRecv.c` 12,941,835 bytes, standalone compile took 479 s and 476 s on two quiet runs (SX27: 480 s and 477 s); `own-context-reply-recv-takes-call` reads 0 on both lanes, the other the long form at 120 words, the granting forms at one and 120 words and the fault answer at one and 120 words on the rendezvous arm, and all six shapes on the unheld and unlinked arms (17 shapes) left to SX41). **The Call take for a server bound to its own scheduling context, on the rendezvous, unlinked and unheld arms** (the donated arm never meets one, D50): seL4-MCS's `receiveIPC` with `reply_push (canDonate)` and a server that has a context, so nothing is lent and the caller stays bound to its own. It extends the held arm's no-lend shape (`callLends = false`) to the server that holds its own context on the other arms, for every answer and both lengths; the selector and the four Call-take arms of `RefusalCarryingReplyRecv.lean` route it ahead of the specification's general path, in the word form (no register file passed out of line). | The no-lend Call take's equality over the arm to `endpointReplyRecvAnsweringOnCore`; the selector's guard and the four Call-take arms restated over it. | QEMU: the measurement scenario (`own-context-reply-recv-takes-call`) a step, 0 on both lanes, and the other answers and lengths where they build on it, each 0 |

**Acceptance:**
- a server bound to its own context taking a capability-free `Call` on the rendezvous, unlinked and unheld arms answered in place, under one proof with the Call take's; the guard also requires no bound notification (a server with one stays on the specification's path, not refused);
- the donated arm closed by a lemma (the take always lends there), with no compiled own-context branch, held by a Tier 3 negative anchor;
- the measurement scenario reads 0 because it goes through the in-place take; the general path's table copy is SX29's (D50);
- `RefusalCarryingReplyRecv.c` and its compile time no larger than SX27's (13,074,785 bytes, about 480 s);
- every heap reading 0.

### SX29 — ReplyRecv's legs checks first (D50, D51, D52)

**LANDED at `v0.37.58`** (wrapped at its validated legs, D52; the composite in seL4's order is SX30).

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX29.1 | **Measured** (D51): the holds derived from the Lean IR over the committing exports' closure, 1,548 holds, 327 (caller, callee) pairs, 147 source functions in seven classes; ReplyRecv's 12 class (b) functions and its legs' holds are this row's, the rest WS-CK's. | none | the derived set recorded with the IR it was read from |
| SX29.2 | **LANDED at `v0.37.58`** (`endpointReplyOnCoreChecked`, `removeCallerReplyFrameState` and `storeTcbIpcStateAndMessageState` for the reply; `cutReplyFrameOutOrSelfChecked` with `cutReplyFrameStoresState` and `severReplyFrameBelowStoresState` for the splice; `replyRecvPopDonationChecked` for the pop; `cleanupPreReceiveDonationMigratedChecked`, `applyReceiveRendezvousHandoffChecked` and `endpointReceiveDualWithCapsOnCoreChecked` for the receive's three steps; `endpointReceiveDualOnCoreChecked` for the receive body, taking plain senders, call senders with a reply link and without one, and blocking receivers in place, with the specification as its fallback (D52); each with an unconditional `@[csimp]` equality; the IR measurement fell from 1,548 holds to 1,498, none with a checked form as its caller; `RefusalCarryingReplyRecv.c` 12,944,474 bytes against SX28's 12,941,835, its standalone compile 488 s and 500 s on two quiet runs against 479 s and 476 s, the bound carried to SX30; the composite's reply transfer read moved to SX30.1). The legs' checks first. Each leg of the reply-receive path that refuses after a write (`endpointReplyOnCore`, `replyRecvPopDonation`, `endpointReceiveDualOnCore` and `endpointReceiveDualWithCapsOnCore`, `cleanupPreReceiveDonationMigrated`, `applyReceiveRendezvousHandoff`) gets a read-only check on its entry state equal to its post-write refusals, then a perform that writes and does not refuse. | Each leg's unconditional equality to its specification, no invariant assumption. | Tier 3 anchors; the IR measurement shows each leg's hold gone |

**Acceptance:**
- each leg of the reply-receive path checks first, under an unconditional equality to its specification (**met at `v0.37.58`**);
- no checked form holds its entry state across a writing call, by the IR measurement (**met**);
- every heap reading 0 (**met**; the general path, reached only with the in-place take un-routed, keeps one 1 MB cell, which is SX33's, D52 and D53).

### SX30 — The answer's commutation toolkit (D53, D54, D55)

**LANDED at `v0.37.59`** (wrapped at its toolkit, D55; proof-only, no definition changes; the rest of the toolkit and the answer-first equality are SX31).

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX30.1 | **LANDED at `v0.37.59`.** The caller's answer as one write, `TCB.withAnswerSlots` (registers, the pending message, the pending receive code and the fault record), with `withMessageSlots`, a delivered frame and a fault restart's frame as its instances; its commutation family in `DeliveryCommute.lean` (the run queue's append, enqueue, removal, deschedule and requeue, the reply link and unlink, a TCB update, and the priority walk with its boosts), each on a table with no resize due, for distinct threads. The message-slot family is now that family's identity instance, each lemma restated, none kept beside it. `AnswerCommute.lean`: the receive side's stores, the queue pop, the physical-write log through every receive-side step that does not record, and the answer's two staging forms (`stageDeliveredMessage`, `applyFaultRestart`) as answer-slot writes that commute with any step that keeps the table and the log. | the toolkit | Tier 3 anchors (13, each break-tested); `RefusalCarryingReplyRecv.c` unchanged against SX29's kept copy (12,944,474 bytes) |

**Acceptance:**
- the toolkit builds, with every premise stated in its lemma (**met**);
- `RefusalCarryingReplyRecv.c` unchanged against SX29's kept copy, or its difference reported;
- every heap reading 0.

### SX31 — The rest of the toolkit and the answer-first equality (D55, D56, D57)

**LANDED at `v0.37.60`** (not proof-only: the run queue's two compiled changes, D56; the equality covers the ordinary answer and the fault restart, and the abandon is SX32's, D57). The frame family `answerReadsKept` (the caller's IPC state and message kept across the tail), the post-receive donation's and the priority hand-off's commutation, the tail's reordering (`replyRecvReceiveTail_answerFirst`), and `endpointReplyRecvAnsweringOnCore_answerFirst` over `answer ≠ some .abandon`. Premises, on every state the reply step can leave: the caller is not the receiver and not the send queue's head at the receive's entry, no resize of the object table is due, and on an ordinary answer a held message of at most four words.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX31.1 | The toolkit's rest, per step of the receive chain, each commuting with the answer at a caller that is neither the receiver nor the send queue's head and keeping the table free of a due resize and the log: the receiver's state and message stores, the reply stasher's record, the caller's reply link, the wake, the queue append, the pre-receive donation's cleanup, the context return, the capability transfer and the post-receive donation; the reads the receive makes, equal through the answer. A theorem, in one statement over every answer kind, that the answer-first composite equals today's composite. Its premises: the caller is not the receiver and not the send queue's head at the receive's entry; the table has no resize due; for a fault abandon, the run queue's links are consistent (`runQueueRefined ∧ objects.invExt`, D55); and the log premise (D55). The definition is not switched. | the toolkit's rest and the equality | Tier 3 anchors, each break-tested; `RefusalCarryingReplyRecv.c` unchanged against SX29's kept copy (12,944,474 bytes) |

**Acceptance:**
- the equality builds over the ordinary answer and the fault restart (D57), its premises the ones listed (**met**);
- `RefusalCarryingReplyRecv.c` unchanged against SX29's kept copy, or its difference reported;
- every heap reading 0.

### SX32 — The caller's answer in the reply step (D53, D54, D58, D59)

**LANDED at `v0.37.61`** (not proof-only: the fault fast forms answer first, D59). `endpointReplyRecvAnsweringOnCore` answers the caller after the reply leg, the pop and the reply's capability transfer and before the receive leg. The in-place theorems are restated through SX31's equality for the ordinary answer and the restart, at a known reply step (`_answerFirst_at`), and directly for the abandon; the take and Call-take guards are carried across the fault answer (`answerGuardFrame`) with no invariant premise. The families (records, run queues, readiness, saved registers, lenders, queue labels, the IPC bundle) and the write and lock sets follow the new order; KernelRecords closes the caller's fault record before the receive. SX33's lemma is `replyRecvReplyStepState` with each family at it. Weakenings: the CapsDelivered `_transfer` theorems and `held_transfer` take `tid ≠ c`, and `take_of_pop` and `callTake_of_pop` take the head and the caller apart and no resize due, all discharged by their callers from the arm's facts; the quiet branch takes a buffer-read frame per consumer (D58).

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX32.1 | The reply step answers the caller before the receive, on every path, as seL4's `doReplyTransfer` does: the reply leg, the pop and the reply's capability transfer, then the caller's frame written or its fault answered (`replyRecvAnswerCaller`), all before the receive leg. No refusal changes. The priority-inheritance reversion and the holder's deschedule stay after the receive (D53). | The composed in-place theorems, the invariant families and the write sets restated through SX31's equality, unconditionally where it holds, and directly on the switched composite for a fault abandon, which SX31's equality does not cover (D57); the lemma SX33 reports from: the state after the reply step satisfies the invariant families. | Tier 3 anchors, censuses and conformance rows; `RefusalCarryingReplyRecv.c` no larger than SX29's (12,944,474 bytes) and its compile about 500 s or less |

**Acceptance:**
- the caller answered in the reply step on every path, each in-place equality restated without an invariant premise (**met**);
- `RefusalCarryingReplyRecv.c` no larger than 12,944,474 bytes and its compile about 500 s or less (**met**: byte-identical to SX29's, the performers' signatures unchanged);
- every heap reading 0, `own-context-reply-recv-takes-call` among them;
- the IR measurement run again and its count reported against 1,498 (**met**: 1,498, the same lines).

### SX33 — ReplyRecv's refusals in seL4's order, begun (D51, D52, D53, D60, D61)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX33.1 | **LANDED at `v0.37.62`.** A refused reply lets the receive run, as seL4's `doReplyTransfer` returns with nothing to do: a caller not found, not blocked on reply, or a reply leg the flow gate denies, decided in one place (`replyRecvReplyAnswers`), takes the receive alone, the busy reply's holder cancelled where the flow admits it; the reply's error is dropped (D53, D60). | The spec arm and the three refusal-carrying mirrors restated; every invariant family, the dispatch payoff, the seam coverage and the lock footprint over the new skip case (`replyRecvSkipsReply`); a flow-denied reply's outcome shown unchanged (`receiveResolvedArm_error_of_replyFlowDenied`). | Tier 3 anchors, relation-break-tested; the lock-footprint fixture for a caller not waiting |
| SX33.2 | **LANDED at `v0.37.62`.** Checks first for the pop: its admission (`replyRecvPopAdmits`) read on the entry state, before the reply leg writes, refusing the whole syscall with nothing written (D60); a caller whose reply link names another frame is refused there too. The composite's entry-state reads (the recorded server, the reply's capability request and the caller's receive target) taken before the reply leg (`endpointReplyRecvAnsweringOnCoreChecked`). A refused reply takes the receive site of a reply with no caller: the reply test filters the caller where it is looked up (`replyRecvAnsweredReply?`, `replyRecvAnsweredCaller?`), so no further copy of the receive arm is compiled. The nothing-received outcome (`replyRecvNothingReceived`) the refused receive will report. | The admission exact against the pop on the leg's state under `objects.invExt` (`replyRecvPopDonation_ok_of_admits`, `replyRecvPopAdmits_of_pop_ok`); each fast form's in-place guard implies it with no invariant; the reads-first composite an unconditional `@[csimp]` (`endpointReplyRecvAnsweringOnCore_eq_checked`); `replyRecvPostReceiveDonation_of_not_call`. | Tier 3 anchors, relation-break-tested; the pop-admission scenarios |

**Acceptance:**
- a refused reply lets the receive run, in seL4's order (**met**);
- the pop's refusals checked before the first write, every `@[csimp]` unconditional (**met**);
- the refused receive's report, the wrappers carrying their callee's state and the general path's 1 MB cell moved to SX34 (D61);
- `RefusalCarryingReplyRecv.c` no larger than SX29's (12,944,474 bytes) (**not met**: 12,959,438 bytes, 14,964 bytes (0.12%) over, compiled in 427 s; the bound moves to SX34 with the general path's 1 MB cell);
- every heap reading 0; the IR measurement run again and its count reported against 1,498 (**met**: 1,498, the same lines as SX32's).

### SX34 — ReplyRecv's refused receive, and its wrappers carrying their callee's state (D53, D60, D61, D62, D63, D64)

**LANDED at `v0.37.63`, wrapped at its validated point (D64).** Its C bound and the 1 MB cell on the general path's capability installs moved to SX35.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX34.1 | **LANDED at `v0.37.63`.** Refusal-carrying forms of the reply-receive's pop and post-receive donation, down to their stores: where a refusal precedes the operation's first write the form returns its input, so nothing is held; where it follows one, the form carries the state at that point. Where this reaches code WS-CK's CK2 owns, it is done for the reply-receive path only. The donation is admitted before its first write (`donationPushRefusal?`, D62). | Each form's unconditional equality to its specification. | Tier 3 anchors, relation-break-tested |
| SX34.2 | **LANDED at `v0.37.63`** (its C bound moved to SX35.2, D64). The refusal-carrying composite and the arm's transition over it, each refusal carrying the state its step stopped in; a refused receive reports the nothing-received outcome (the priority-inheritance reversion, and the holder's deschedule where the pop returned a context, D53) on the state the receive returned (D60's option (b)); the 12 refusal-carrying reply-receive wrappers carry their callee's state, not the entry state. | The composite's and each wrapper's equality to its specification restated; the report's consumers gain the refused-receive case (the invariant families at the stopped states; the capability-fault delivery on the two cases it always took, since the stopped state raises a fault only where it stopped where it started, so no consumer restates its current-thread fact, D63); the entry and cross-core non-interference proofs restated. | Tier 3 anchors; `RefusalCarryingReplyRecv.c` back to 12,941,835 bytes or less and its compile to about 480 s or less (SX28's), measured against a kept copy of SX29's generated C |
| SX34.3 | **LANDED at `v0.37.63`** (the capability installs' 1 MB cell moved to SX35, D64). QEMU: the own-context reply-receive on the general path (before the in-place take routes it), and a donating one. | none | the step reading no 1 MB cell on both lanes (110 cells, one of them 1 MB, at SX29, D52), then the legs measured again; every other heap reading 0 |

**Acceptance:**
- no hold of the reply-receive chain's state across a writing call, by the IR measurement (**met** for the chain's own holds: 1,494 against 1,498, the composite's, both rendezvous wrappers' and the pop's gone; `ipcUnwrapCapsLoop`'s class (d) hold, which SX34 exposed, moved to SX35.1, D64);
- ReplyRecv in seL4's order both ways, its invariant and non-interference proofs restated (**met**; the receive capability's order is SX36, D63);
- `RefusalCarryingReplyRecv.c` at 12,941,835 bytes or less and its compile about 480 s or less (**not met**: 12,966,427 bytes, 24,592 over, compiled in 485 s; the bound moves to SX35.2, D64);
- the general path's step reads no 1 MB cell (**met** for the own-context step, 87 cells and 4,776 bytes, and the donating Call takes; **not met** for the four that install a capability, one 1 MB cell each, moved to SX35, D64); every other heap reading 0 (**met**).

### SX35 — The install checked first, and the C bound (D64)

**LANDED at `v0.37.64`.**

SX34's remainder (D64): the general path's 1 MB cell on the capability
installs, and `RefusalCarryingReplyRecv.c`'s size and compile bound.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX35.1 | **LANDED at `v0.37.64`** (the loop reads `transferInstallAdmitted` on the turn's state and runs `transferInstallPerform` or stops on that state; `ipcUnwrapCapsLoop_succ` is the specification's turn, unconditionally). `ipcUnwrapCapsLoop` holds nothing across an install: it reads each install's admission (`ipcTransferSingleCap`'s CNode, revocability, derivation and insert checks) on the state before the install writes, or it calls a refusal-carrying install that hands back the state it stopped in, so the `.error` fallback no longer keeps the loop's entry state live. This covers the reply-receive path's capability transfer (`receiveTransferCaps` under `endpointReplyRecvAnsweringBodyR`); WS-CK's class (d) row (CK2) cites it and does not redo the loop. | The loop's (or the install's) unconditional equality to its specification; `ipcUnwrapCapsLoop_rel` and the capability-transfer consumers restated over it. | Tier 3 anchors, relation-break-tested; the IR measurement shows no hold in `ipcUnwrapCapsLoop` |
| SX35.2 | **LANDED at `v0.37.64`** (the proofs are `RefusalCarryingReplyRecvEquations.lean`; none asks for a match's equations, so neither module compiles a splitter, the two SX34 added included). `RefusalCarryingReplyRecv.lean`'s proofs move into a proofs module of their own, following the Operations/Invariant split, so their compiled match splitters leave `RefusalCarryingReplyRecv.c`. The two splits SX34 added (`replyRecvReplyRefused`'s and `replyRecvAnsweringReport`'s) are avoided where a proof can do without them. | The moved proofs unchanged in statement; every consumer's import updated. | `RefusalCarryingReplyRecv.c` at 12,941,835 bytes or less and its compile about 480 s or less, measured against kept copies of SX29's and SX34's generated C |
| SX35.3 | **LANDED at `v0.37.64`.** Release, with the debug QEMU run on the general path (the in-place takes unrouted, the patch never committed) over the own-context reply-receive and the donating Call takes that install a capability. | none | no 1 MB cell on either lane (one per installs-cap form at SX34, D64); every other heap reading 0 |

**Acceptance:**
- no hold of the loop's state across an install, by the IR measurement (**met**: no hold in `ipcUnwrapCapsLoop`; 1,493 holds against SX34's 1,494);
- `RefusalCarryingReplyRecv.c` at 12,941,835 bytes or less and its compile about 480 s or less (**met** for the size: 12,888,652 bytes, and 12,889,913 with the proofs module's 1,261, against SX34's 12,966,427; the compile took 492–496 s on a day SX34's kept C took 495 s and SX29's 517 s, so it matches SX34's and is 21 s under SX29's on the same machine, though not under 480 s there; a match splitter is cheap to compile, so removing them shrank the file, not the time);
- the general path's own-context and installs-cap steps read no 1 MB cell (**met** on both lanes, first call and steady state: the four installs-cap forms read 133, 135, 958 and 960 cells, 7,072 to 31,600 bytes, against one 1 MB cell each at SX34); every other heap reading 0 (**met**).

### SX36 — ReplyRecv's receive capability resolved after the reply (D53, D60, D63)

**LANDED at `v0.37.65`**, wrapped at its validated point (D66).

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX36.1 | **LANDED at `v0.37.65`** (the reply step, then the receive capability's lookup, checks and flow gate on the state it left, `dispatchReplyRecvAfterReply_eq_sel4Order`; the routed arms' refusals told apart on words at one join point, `replyRecvRoutedRefusal_eq`; the after-reply route on the general path, its allocation-free form SX38's). ReplyRecv's receive-capability lookup and receive gate move after the reply step, as seL4's `handleRecv` places them (D63). The entry resolves the reply capability and runs the reply step. It then resolves the receive capability on the post-reply state: the operand lookup, the slot checks, the kind and the receive right. A bad receive capability answers the caller, then delivers `CapFault(epCPtr, true)` on the post-reply state. The receive's flow gate still runs before anything the receive makes observable. This takes ReplyRecv's part of SX59.1 (the receive on the state after the invoke phase, for a reply capability), and SX59.1 says so. The declared lock set is measured against the post-reply walk; if the entry footprint cannot cover it, the row stops and reports (D63). | The arm's and the dispatch's equalities to their specifications restated; every family over the reply-receive's report (the run-queue, kernel-records, queue-label, lender, mapping and reschedule stages, the seam coverage and its refusal footprint, the lock bracket, `FaultEntry`) over a lookup on the post-reply state; the entry and cross-core non-interference proofs. | Tier 3 anchors, relation-break-tested; QEMU: the reply-receive's reply-capability faults (guard mismatch, wrong kind) at 0 on both lanes; the after-reply scenarios are SX38's (D66) |
| SX36.2 | **LANDED at `v0.37.65`** (`descheduleKeepingCurrentOnCore`; the scheduling point's `dropReturnedContextCaller`, `syscallDispatchCrossCoreStep_schedulingPoint_not_current_unbound`). The passive server stays current until the scheduling point, as seL4's `rescheduleRequired` leaves `ksCurThread` (D63). The holder's deschedule in the nothing-received outcome and on the reply-receive's success path keeps the current slot, in a holder-only form (`descheduleAtPlacement` itself is unchanged). The scheduling point's successor step also fires on a current thread that cannot be scheduled. It takes a current thread with no context off the core without re-enqueueing it, so no thread runs without a context. | Every success-path family over the holder's deschedule and the nothing-received outcome restated; the scheduling point's drop step with its invariant suite and seam coverage; the non-interference proofs of the reply-receive step and the scheduling point. The run-queue and kernel-records consumers' fault-delivery branch takes the post-reply case SX36.1 makes reachable (D63: SX34 needed no interim form). | Tier 3 anchors; the passive server's QEMU scenario is SX38's (D66) |
| SX36.3 | **LANDED at `v0.37.65`.** Release: the generated C's size and compile time, and the heap readings, measured again. | none | every heap reading 0 |

**Acceptance:**
- ReplyRecv in seL4's order for a refused receive capability: the caller answered, the fault on the post-reply state (**met**: `dispatchReplyRecvAfterReply_eq_sel4Order`; the after-reply scenarios, run uncommitted, answer the caller and then deliver the fault on both lanes);
- the passive server current until the scheduling point, and never run without a context (**met**: `syscallDispatchCrossCoreStep_schedulingPoint_not_current_unbound`);
- every existing heap reading 0, the retypes aside (**met** on both lanes, first call and steady state, the two reply-capability faults included; the after-reply scenarios are SX38's, D66);
- the generated C within SX35's bound (**met**: `RefusalCarryingReplyRecv.c` and the equations module's C 6,113,032 bytes together against 12,889,913, the two operand-arm specifications `noncomputable` since no compiled path reaches them; the file compiles in 199 s against 779 s for SX35's; the routed arms in 81 s, 8.5 s and 97 s against 74 s, 8.9 s and 107–115 s; the equations module compiles no match splitter); the IR holds at 1,324 against 1,493.

### SX37 — The donation push's linked-frame refusal proven unreachable by freshness (D65, D67)

**LANDED at `v0.37.66`.** Registered at `v0.37.65` by SX36 (D65, the owner's
"No orphan frames").  SX36 found that `donationPushFrame?_ok_of_linked`, which
`donationPushFrame?`'s docstring cited, did not exist and is false over the
invariants of the time.  D65 asked for a new invariant, every linked reply
frame reachable from a scheduling context's head; SX37 found that invariant
false on reachable states, because seL4's unbind, suspend and reply leave
linked frames no context heads, and found the row's theorem false as
registered (D67).  The owner restated the row as the push's freshness theorem
(D67, "Freshness theorem").

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX37.1 | `donationPushFrame?_ok_of_linked` (`IPC/Operations/Endpoint.lean`): a donor whose reply object `linkCallerReply` has just linked is not refused — the linked object resolves, names the donor and carries no stack link.  `donationPushFrame?`'s docstring restated to cite it and to record the unheaded frames of D67.  Proofs only; no compiled change. | The theorem, over the store's `invExt` and the link alone. | Three Tier 3 anchors on the theorem's hypothesis and conclusion and one negative anchor (no whole-store chain invariant among its hypotheses), each break-tested; the debt row in `docs/REGISTERED_DEBT.md` closed |

The two sub-tasks registered by D65 (the invariant and its preservation, and
the theorem under it) are retired by D67: the first states something false of
reachable states, and the second is false as written.

**Acceptance:**
- `donationPushFrame?_ok_of_linked` proven, and the docstring citing it;
- no compiled change.

### SX38 — The after-reply route allocation-free, with its QEMU scenarios (D66)

**LANDED at `v0.37.67`.** All five scenarios read 0 on both lanes, at the
first call and at steady state.  Two causes beyond the general path were found
on the way: the entry state was still live across the route's in-place writes,
so each write copied the object tables (20 cells, one of 1 MB, until the
route read the entry state first), and the passive server's holder-only
deschedule tested the current slot through `Option` equality (3 cells, until
it compared codes).  The compile-time bound was met by putting every
refusal decided before the arm out of line and entering the arm only with
nothing refused, so the arm's refusal paths carry no CSpace root: the long
arm's clang time went from 168 s back to 108 s, against SX36's 98 s, and both
routed arms' C is smaller than SX36's.

Registered at `v0.37.65` by SX36's wrap (D66). SX36 routes a refused receive
capability after a valid reply through the general (specification) path. Its
four after-reply scenarios, written at SX36 and not yet landed, run correctly on
both lanes (the caller answered, `CapFault(epCPtr, true)` delivered on the
post-reply state, the handler's receive taking the fault's words) and read, at
the first call and at steady state alike:

| Scenario | Receive operand | Cells |
|---|---|---|
| guard mismatch | a raw empty slot | 80 (3,152 bytes) |
| wrong kind | a CNode capability | 82 |
| no receive right | a write-only mint | 82 |
| flow-denied | an endpoint in the upper domain | 81 |

Each scenario resumes the partner; the root Calls the endpoint and blocks;
the partner's Receive takes the call; the partner's ReplyRecv on the bad
receive operand is measured as a trap (the round trip reports the fault); the
root's Receive takes the capability fault's words; the root's Reply restarts
the partner, which is then suspended. The cells come from the operand
resolution (`resolveAddressBits`, `syscallOperandLookup`), the checked reply
leg (`endpointReplyOnCoreChecked`, `consumeCallerReply`, `storeObjectImpl`), the
decodes (`blockedSenderDecode`, `senderExtraCapAddrs`, `clampedFrameDecode`),
the entry's refusal tuple (`replyRecvRefusedOnEntry?`), the routed decode
(`replyRecvRoutedDecode`), and the receive leg's `receiverCapTarget?`,
`popUnheldReplyHeadR` and `stageDeliveredMessage`.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX38.1 | **LANDED at `v0.37.67`** (`replyRecvAfterReplyRoute` over `replyRecvAfterReplyRouteOn`, the entry state read before the first write; `descheduleKeepingCurrentOnCoreImpl` by `@[csimp]`). The after-reply route in the composed style: the in-place reply leg (SX25–SX28's forms) in place of the checked reply step, the receive operand resolved by the continuation-style lookups, the receive endpoint's checks continuation-style, and no refusal tuple or decode record built. | The route's equality to the specification's after-reply route (`replyRecvAfterReplyRoutedArm`'s), and the routed arm's (`replyRecvRoutedArm_eq`) restated over it. | Tier 3 anchors, relation-break-tested |
| SX38.2 | **LANDED at `v0.37.67`** (in the exerciser and the heap gate's expected set). The QEMU scenarios: the four above, and a passive server's ReplyRecv with a refused receive capability after its pop. | none | QEMU: all five at 0 on both lanes, at the first call and at steady state |

**Acceptance:**
- the after-reply route allocation-free: all five scenarios at 0 on both lanes (**met**, first call and steady state);
- every other heap reading 0, the retypes aside (**met** on both lanes).

### SX39 — The state-hold gate (D51, D68)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX39.1 | **LANDED at `v0.37.69`** (`tests/StateHoldGate.lean`, `lake exe state_hold_gate`, over `SeLe4n/Testing/StateHoldAnalysis.lean`; the pin `SeLe4n/Testing/StateHoldPins.lean`, 4,047 holds in 1,108 entries; the witnesses `SeLe4n/Testing/StateHoldWitnesses.lean`). A gate over the IR call graph the committing exports reach (`fap`, `pap`: the code that runs) that finds each call passing the state at a destructive position while the caller keeps it live, each field passed at a destructive position of its own value while its parent stays live, each value a callee returned as an alias passed there while the original stays live (an alias summary per declaration, in the same fixpoint, failing closed where it cannot be decided), and each closure built over the state at a destructive position, against a pinned list of the holds WS-CK has still to remove. The list may only shrink: a hold not on it fails, and an entry with fewer holds behind it than it counts fails. Each closure application is decided by the mono argument types the compiler records, by caller-side flow, or at its worst callee where that callee could make no hold; otherwise it fails closed, as does a declaration with no mono body (D68). A `@[csimp]`-replaced specification is counted exactly where compiled code still calls it. | none | the gate in Tier 2 with its planted witnesses (a hold, a captured state, an unresolved application, one with no mono body, one its types decide, one flow resolves, a returned argument and a returned projection written while the original is live, a field of a live parent, a given-up field that is no hold, and the pin both ways), break-tested by restoring one ReplyRecv wrapper's pre-state hold |

**Acceptance:**
- the gate runs in Tier 2 and passes on the tree, with SX29's, SX32's, SX33's and SX34's holds absent from the pinned list (**met** for the wrappers and legs those rows changed; the two routed arms keep 177 state holds of D51's class (b), on the refusal-carrying arms they call, pinned and assigned to WS-CK with the other defensive-exit and wrapper holds, D68);
- an unresolved closure call fails the gate (**met**: a planted witness, and the live tree with flow resolution disabled).

### SX40 — Specifications never compile (D69)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX40.1 | **LANDED at `v0.37.70` for the `@[csimp]`-replaced specifications (D70)**: the 184 no compiled root reaches are `noncomputable`, and the unreached pin shrank by them; the rest of the row is WS-KI's. Every specification, `@[csimp]`-replaced or not, that no compiled root reaches becomes `noncomputable`, in one sweep. The trace harness and the suites may call a specification directly; where they do, the sweep points them at the fast form. | none (the specifications and their theorems are unchanged) | the build; Tier 2 |
| SX40.2 | **LANDED at `v0.37.70`** (the owner's ruling, D70: three definitions dead in every view deleted, `RunQueue.ofList`, `cancellationVictimBindingObserver`, `isApprovedBootApplication`, with the Tier 3 anchor and the pin entries that held them; the scan's other 92 names are live or exempt). The definitions nothing names (no code, proof, test executable, Tier 1 census or Tier 3 anchor, and no plan or `docs/REGISTERED_DEBT.md` row making them live) are deleted under the retired-code rule, each listed in the PR. | none | censuses and anchors swept |
| SX40.3 | **LANDED at `v0.37.70` with pins (D70)** (`tests/CompiledReachGate.lean` run by `scripts/check_compiled_reach.py` in Tier 2, pins `scripts/compiled_reach_pins.json`; the linked images' survivors held by `scripts/check_kernel_image_survivors.py` to `scripts/kernel_image_survivors.json`). A Tier 2 gate on SX39's IR call graph that fails on any compiled IR declaration no root reaches. Two root classes, each derived from the code rather than listed: (1) the kernel image's exports (every `@[export]` it links: the committing exports, both platforms' boot entries, the secondary entry, the per-core timer tick and reschedule, the interrupt and fault entries, the cross-core endpoint call), which decide liveness; (2) `Main`, the `lean_exe` suites and the probe libraries, which are roots too, but kernel code reached only from them is on a pinned list whose every entry cites why it is kept (a `docs/REGISTERED_DEBT.md` row, a plan row, or test-only by design); the frozen stack, which only tests reach until WS-FZ's FZ2 makes it the runtime state or retires it, is pinned so, each entry citing [`FROZEN_EXECUTE_PHASE_PLAN.md`](FROZEN_EXECUTE_PHASE_PLAN.md) (its prerequisite P1), and FZ2 shrinks the list by every such entry). The standalone copies of `@[inline]` and `@[macro_inline]` definitions are the only exempt class, derived from the attribute. The gate also reads the symbols of the linked kernel image (the `--gc-sections` link of the RPi5 and QEMU images) and fails if any IR declaration outside the kernel-image roots' call graph, those standalone copies included, survives as a symbol in it (D69). | none | the gate, break-tested by compiling one specification back in, by an unpinned suite-only declaration, and by a declaration outside the kernel-image call graph kept as a symbol of the linked image |

**Acceptance:**
- no compiled IR declaration outside both root classes and the inline copies (**met with a pin**, D70: today's unreached set, 2,542 constants after SX40.2's deletions, pinned shrink-only; WS-KI empties it);
- every kernel declaration reached only from class (2) pinned with its reason (**met**: 1,364 constants, each with its reason).

### SX41 — The composed path's remaining QEMU scenarios (D49, D50)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX41.1 | **LANDED at `v0.37.71`** (`rust/sele4n-hal/src/smp_exercisers.rs`: the Call-take families `CALL_TAKE_FAMILIES` run by `reply_recv_call_takes` from markers in the invocation scenarios, the donated arm's takes by `reply_recv_donated_takes`, and the fault lane's Call takes and the unheld, donated and context-holding fault takes in `fault_entries`; the 78 take shapes derived from the code, 31 with a step already and 47 given one, each 0 on both lanes at the first call and at steady state, so no kernel allocation was found). QEMU scenarios for the Call takes with no scenario to build on at `v0.37.56`: the held and unheld arms' Call takes (12 shapes), the donated arm's Call takes (6 shapes, carried from SX27.1: no scenario runs the donated arm's Call take), and the rendezvous and unlinked arms' Call takes answering a fault at one and 120 words (4 shapes); every fault-answer shape needs a fault lane whose server holds no context; carried from SX26.1, the Send take's eight shapes (the donated arm at one and 120 words, inert, installing and answering a fault; the unheld arm answering a fault at one and 120 words); and the context-holding server's Call-take shapes SX28.1 leaves without a step. | none | QEMU: one step per shape, each 0 |

### SX42 — Page-table teardown (D71)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX42.1 | **LANDED at `v0.37.72`** (`Architecture.pageTableUnmap` over `VSpaceRoot.withoutSubtree`, the erase `Architecture.eraseBeneath` in `Kernel/Architecture/TableSubtreeErase.lean`; compiled in place by `unmapTableAt` and `rootWithoutSubtreeCell` under `pageTableUnmapPerformAt_eq_cells`; the in-use refusal `pageTableUnmapInUseAt` deleted with its arm). PageTable_Unmap as seL4's `performPageTableInvocationUnmap`: the table is unmapped from its address space and cleared even while mappings pass through it, where the model refused `revocationRequired`: the table and every table beneath it leave the root, each detached table's page is zeroed, the translations and epochs beneath it are erased, and the ASID is invalidated. Every frame capability whose recorded mapping passed through the table keeps its record, as seL4 leaves `capFMappedASID` stale, and the record is **proven dead** (D71): it reads as not live (`pageTableUnmap_ok_recordsDead`), because its epoch is gone from the root and a frame never hands out an epoch twice. | The mapping-record stage (`pageTableUnmap_mappingStage`, over the shrunk root), the erase's lemmas (`eraseBeneath_get?_beneath`, `_of_not`, `_sub`, `_invExtK`), the unmap's writes (`pageTableUnmap_ok_live`) and the records-dead theorem; every frame family the arm carried re-proved over the new root (records, lenders, queue labels, run queue, saved registers, key frame, machine, IPC bundle); the lock footprint stays the four objects it was (`lockSet_pageTableUnmap`: the caller's TCB and CSpace root, the table, the root), since no capability is written. | SX8.1's row; QEMU: unmap of a populated table and of a table with its subtree, at 0 |

**Acceptance:**
- PageTable_Unmap of a table that mappings pass through succeeds and leaves no translation beneath it (**met**);
- the footprint does not grow (**met**: 4).

### SX43 — Per-frame W^X as an invariant (D72)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX43.1 | **LANDED at `v0.37.73`** (the mode as two flags, `FrameObject.writeMode` and `FrameObject.executeMode`; the check `FrameObject.modeConflicts` last in `frameMappingAdmissible`, refused `.invalidCapability 0`, seL4's rights refusal `seL4_InvalidCapability` from `decodeInvocation`; the mode set by `FrameObject.withMappingMode` in `tagFrameMapping`'s frame write; the invariant in the bundle's 18th component, `mappingRecordedAt` carrying `FrameObject.modeAdmits`; `liveMappingsRecorded.writable_executable_distinctFrames` and `pageWxExclusive`). Per-frame W^X as an invariant: no frame is mapped writable and executable at once, in one address space or across two, held in the proof-layer bundle rather than by the map's check alone. **The design is the owner's (D72, "sticky mode", 2026-11-30):** a frame takes write or execute at its first mapping and keeps it until a retype or a reset of its untyped clears it; Page_Map refuses the other permission and adds the frame's lock to its footprint; no teardown writes a frame. So map writable, unmap, map executable on one frame is refused until the frame is retyped: seLe4n hardening beyond seL4's ABI, kept under the owner's standing rule that seLe4n's W^X and memory-type hardening stays. The two designs D72 set aside: an exact per-frame count of writable and executable mappings (every teardown would decrement it, so PageTable_Unmap and the final delete's table teardown would write one frame per mapping beneath, a footprint with no static bound), and a scan of every root at Page_Map (no bound either). | Preservation over Page_Map, Page_Unmap, PageTable_Unmap and every teardown. | Tier 3 anchors; QEMU: map writable, unmap, map executable refused, at 0 |

**Acceptance:**
- no frame is mapped writable and executable at once, in one address space or across two (**met per frame**: every live mapping is recorded on a capability to a frame whose mode admits it, carried by every step that keeps `liveMappingsRecorded`, and two such mappings of one page, one writable and one executable, are recorded on two different frames; the page form, `pageWxExclusive`, reads `SystemState.framesOwnDistinctPages` as a premise, which no bundle invariant carries yet: deferred under D32 to the next row and registered in `REGISTERED_DEBT.md` as frame page uniqueness, since its proof needs a frame-ownership invariant over the untyped child records and `untypedAncestorRegionsDisjoint` in the bundle);
- the footprint does not grow (**met**: the frame was already a write member of `lockSet_vspaceMap`, six members at most);
- QEMU: a frame mapped writable in one root refused an executable mapping through another, a frame mapped writable, unmapped and refused executable, and a retyped frame mapped executable, each at 0 on both lanes (**met**: the compiled fresh-map arm answers the frame's refusals on the call's own state, `vspaceMapOrRemapFromFrameCap_of_frameRefused`, where it fell back to the specification dispatcher and read 22 allocations; the remote-core scenario, which mapped a writable copy of the executable code page, now maps the copy read-only, since the frame's mode refuses that alias).

### SX44 — Per-invocation rights as `Option AccessRight`

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX44.1 | **LANDED at `v0.37.74`** (`SyscallGate.requiredRight : Option AccessRight`, read by `Capability.admitsRight`; `syscallRequiredRight` is `none` for SchedContext_Bind, Page_Map, Page_Unmap, Untyped_Retype and Yield; Bind's extra capability asks no right (`resolveSchedContextBindThread`); `lifecycleRetypeAuthority` asks only that the capability name the untyped, by the owner's ruling "Named four only", the carve's own-target authority refusals deleted as unreachable; Page_Map masks the rights and attributes words by the invoked frame capability's rights before the W^X check, `maskedPageMapRights` and `maskedPageMapAttr` in `vspaceMapArgsOfWords`, seL4's `maskVMRights` and `makeUserPagePTE`'s `cap_read`; the rights table `sel4RightRows` in the conformance table, decided by `sel4RightRows_agree`; every other right stays as seLe4n hardening, each row naming it). Each invocation's required right becomes `Option AccessRight`, `none` where seL4 checks no right: SchedContext_Bind's `.write` and Page_Unmap's `.read` go; Untyped_Retype's rights and Page_Map's `maskVMRights` follow seL4 (consumes SX8.1's rows). The flow gates stay, before anything observable, with their non-interference proofs. | The gate theorems and the dispatch non-interference cases over the optional right. | SX8.1's rows; QEMU: each changed invocation through a capability without the old right, at 0 |

**Acceptance:**
- each invocation's right is `Option AccessRight`, `none` exactly where seL4 checks none of the invoked capability among the four the owner named, every other right seLe4n hardening named in `sel4RightRows` (**met**: `syscallRequiredRight_eq_none_iff`, `sel4RightRows_agree`, both by `decide`);
- the gate theorems over the optional right (**met**: `syscallLookupCap_of_requiredRight_none`, `syscallLookupCap_illegalAuthority_of_resolved`; the dispatch non-interference cases are generic over `Capability.admitsRight` and compile unchanged);
- Page_Map masks first, then W^X refuses as before (**met**: `maskedPageMapRights`, `maskedPageMapAttr` in `vspaceMapArgsOfWords`, `maskedPageMapRights_write`; per-mapping and per-frame W^X unchanged);
- QEMU: each changed invocation through a capability without the old right, at 0 on both lanes (**met**: Page_Map and Page_Unmap through read-only and read-less frame copies, SchedContext_Bind through read-only context and thread copies, Untyped_Retype through a copy without `.retype`);
- pins only shrink (**met**: the state-hold pin 4,033 to 4,030 holds; the compiled-reach and linked-image survivor pins unchanged).

### SX45 — A call answered by nothing resumes at its SVC (D73)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX45.1 | **LANDED at `v0.37.75`** (`TCB.inactiveAfterCall` at every writer, `SendPayload.rewindsCaller` false for a fault; the fault pin `endpointCallCrossCoreDispatch_fault_savedRegsUnwritten`; `endpointCallCrossCoreDispatchChecked_caller_not_runnable` over every successful call; the census over `callWritten` and `sendQueueHead`; seven QEMU steps at 0 on both lanes.) A thread stopped inside its own system call by a Call that links no reply resumes at its `SVC` with its request registers, as seL4 does. seL4-MCS's `sendIPC` and `receiveIPC` (`src/object/endpoint.c`) leave such a caller `Inactive` (`setThreadState(thread, ThreadState_Inactive)`) and write neither its `FaultIP` nor its `NextIP`, so its restart PC stays the `SVC` that `lel_syscall` (`src/arch/arm/64/traps.S`) stored (`ELR - 4`), or a fault sender's fault IP; a later `TCB_Resume` (`restart`, then `activateThread`'s `Restart` arm, `setNextPC(getRestartPC)`, `src/kernel/thread.c`) re-issues the call. The model has one program counter, so every writer of that caller (the spec, per-core, in-place and frozen calls and receives) moves it to the restart PC (`TCB.inactiveAfterCall`), as `TCB.restoredToRestart` does for a cancel. A fault sender is the exception seL4 makes too: its restart PC is the fault record's (`FaultContext.faultIP`, recorded after the call), so its `Inactive` write keeps its context (`SendPayload.rewindsCaller`), and a resume's fail-safe for a thread a core still holds (`discardPendingFault`) never keeps a rewound PC. The caller is off every core's current slot when it is written (`removeRunnable` first), so the core's register bank is not written and `contextMatchesCurrent` reads no change. A thread that suspends itself is not this case, and keeps seL4's behaviour: `suspend` (`src/kernel/thread.c`) calls `updateRestartPC` on a `Running` target (`FaultIP := NextIP`), so it resumes past its `SVC` with its request registers, which the model already does (D73 corrects this row's earlier text). | The writers' restart-PC equalities; every invariant family over the no-reply arms restated over the new writer; the saved-register census restated to say the call writes its caller (`callWritten`, a system call alone; a fault's call writes none) and the receive the send queue's head (`sendQueueHead`); the caller descheduled by every successful call, capabilities or not, so the executing core's bank agreement reads it nowhere; `contextMatchesCurrent` over it. | QEMU: `tcb-suspend-self-by-call` (a self-suspend by `Call` resumes past its `SVC`) and a Call that links no reply, resumed, re-issuing its call, each at 0 |

### SX46 — Dead and duplicate theorems deleted, and a liveness gate (D74)

Measured at `v0.37.75` over the built environment (`getUsedConstants` over every package constant's type and value, auxiliaries folded into their owner, each test module's names as roots): of 27,405 hand-written theorems outside the frozen stack, 3,127 are named by no constant and no by-name consumer, and 563 more are reached only from those, 3,690 in 386 modules (937 of them `@[simp]`); 439 more are named only by a Tier 3 anchor that pins nothing else (up to 800 with what only they reach); and 265 are exact copies of another theorem (201 groups, equal types up to bound and universe names). The frozen stack (`Kernel/FrozenOps/*`, `Model/FrozenState`, `Model/FreezeProofs`, 154 theorems) is out of scope: its row keeps it. Deleting first means SX57 converts only live family members.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX46.1 | **LANDED at `v0.37.78`** (`tests/TheoremLivenessGate.lean`, `scripts/check_theorem_liveness.py`; the graph is the proof terms' constants plus each module's `.ilean` source uses; a `@[simp]` lemma that holds by `rfl` is a root, since simp leaves no reference to it; the pin `scripts/theorem_liveness_pins.txt`.) **The liveness gate first**, in Tier 2: the reference graph read from the built environment by a Lean program (`getUsedConstants`, the real tool, not a text scanner), its roots taken from code alone: every constant a proof, definition, instance or `@[csimp]` names, each test module's and `Main`'s names, the censuses' and Tier 3 anchors' by-name lists. It fails on any theorem outside the frozen stack with no referrer and no root. The gate reads no documentation (CLAUDE.md), so a theorem the claim index names and no code consumes gets a census entry or an anchor in this row. Today's unreferenced set is pinned shrink-only. | none | The gate broken by a new unreferenced theorem (the token kept, the relation broken), and by a pinned theorem gaining no referrer back |
| SX46.2 | **WRAPPED at `v0.37.78` under D32** (D75) after its first wave (152 theorems of the modules with at most 50 importers), every unused `simp` argument, and every Lean warning: 681 at `v0.37.75` (599 unused `simp` arguments, 78 unused variables, 2 uses of the deprecated `List.getLast?_eq_getLast`, an unused section variable and a `simpa` that closes by `simp at`) and the 26 the tree's 21 linter-silencing `set_option`s hid (6 uses of deprecated definitions, 18 unused variables, 2 unused `simp` arguments), each fixed at its cause: an unused hypothesis in a statement removed and its callers repointed, an unused binder of a proof or pattern dropped or written `_`, a definition's parameter that a family of definitions shares named `_`, a definition's dead continuations deleted, the `set_option`s removed, and the deprecated `mmioRead` and `classifyMemoryRegion` deleted with their theorems. `warningAsError` is set for every target in `lakefile.toml`, so a new warning fails the build. The rest of this row is SX47–SX50 (D75): the Tier 3 Lean snippets read by the gate (SX47), the remaining unreferenced theorems (SX48), the theorems only an anchor keeps (SX49) and the duplicate copies (SX50). Kept with a reason: each theorem the claim index or the spec names, each closed statement over concrete definitions (a build-time check), the 55 theorems only a Tier 3 `lake env lean --stdin` snippet names (until SX47), and what those name. Consumes SX46.1. | Every statement that lost an unused hypothesis, with its callers | `warningAsError` broken by a planted unused `simp` argument (the build fails at it); the pin at the kept set and the waves still to run; the module list built |

**Acceptance:** the gate passes with its pin at the kept set and SX47–SX50's sets; the build reports no warning, and a new one fails it.

### SX47 — The Tier 3 Lean snippets read by the liveness gate (D75)

Measured at `v0.37.78`: Tier 3 runs 40 `lake env lean --stdin` heredocs (`scripts/test_tier3_invariant_surface.sh`) that `#check` 2,979 distinct names. The liveness gate reduces only the `rg`/`grep` anchors, so it reads none of them, and 55 theorems that only a snippet names are pinned with that reason. A heredoc is shell, which the gate may not parse by hand, so the snippets move into a Lean module instead.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX47.1 | **LANDED at `v0.37.79`** (`tests/InvariantSurfaceChecks.lean`, the `InvariantSurfaceChecks` library; the gate's `--snippets`, the roots of the `lakefile.toml` libraries rooted under `tests/`.  Measured at the cut: 51 snippets, the 40 heredocs and 11 more written to `/tmp` files and elaborated by `lake env lean`, all moved, with 2,977 distinct `#check` names and 24 `example`s; no anchor read a snippet's output.  The 55 snippet-only theorems, and 167 pins of the unrooted class that the module's names now reach, are anchor-only and pinned with the anchor-only reason for SX49; the pin may name an anchor-only theorem, stale once a code root reaches it or it is gone.) The 40 heredocs become one Lean module under `tests/`, built by Lake, each snippet a section of it, and the heredocs retire. The gate reads that module's names as anchors, the same class as the Tier 3 anchor lines, and not as code roots, so a theorem only a snippet names is anchor-only and falls under SX49's rule. The 55 snippet pins leave the pin file. | none | The module built in Tier 3 in place of the heredocs; the gate broken by a snippet naming a deleted theorem (the name kept, the declaration gone) |

**Acceptance:** no Tier 3 anchor runs `lake env lean --stdin`; the gate classifies every snippet name; no pin carries the snippet reason.

### SX48 — The unreferenced theorems deleted (D74, D75)

Measured at `v0.37.78`: 2,658 pinned theorems, 2,171 named by nothing and 487 reached only from those, in 295 modules (30,399 source lines). Kept as SX46.2 keeps: 247 the claim index or the spec names, 335 closed statements, and what kept theorems name. Consumes SX47.1.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX48.1 | **LANDED at `v0.37.80`** (2,446 deleted: 503 in the 99 modules with at most 300 importers, then 1,943 in the 182 with more, each count including the theorems the deletions left unrooted; 143 of them restored, the security results with the helpers they need, rooted by `SeLe4n.Testing.SecurityTheoremCensus`; the gate made to read the elaborated terms of `example`s and to confirm a module's own `.ilean` uses against its source; the pin from 3,401 entries to 1,138, none with the later-wave reason, 138 of them the gate fix's exposures (SX49.3). Kept beside the claim-index, spec and closed classes, each with its reason: what a document or a test names as evidence, the reply chain's capability lift a negative anchor pins, and the ten theorems whose autoParam auxiliaries the kernel image links. Compiled-reach and state-hold sets unchanged; the store-reader baseline re-anchored.) The waves SX46.2 began, by downstream importer count (51–300 importers, then the rest), each wave building the module list before the next starts, and each theorem a Tier 3 anchor names deleted with that anchor. The pin shrinks by each wave's deletions. | none | The gate's pin shrunk; the anchor sweep over every touched file; the module list built |

**Acceptance:** the pin holds no theorem with the reason "deleted in a later wave".

### SX49 — Theorems only an anchor keeps, and the deleted claims restored (D75, D76)

An anchor that pins a theorem nothing else uses is circular: it keeps the theorem alive and nothing more (D75). But that nothing names a theorem says it has no root, not that it states nothing, so a deleted theorem stays deleted only as a helper lemma or as a property a kept theorem implies, the implication machine-checked; every other one is a claim, restored and rooted by a census (D76). Measured at `v0.37.80` over the gate's anchor-only set: 6,808 theorems, 1,180 of them deleted in two waves by downstream importer count. Consumes SX48.1.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX49.1 | **LANDED at `v0.37.81`** (1,180 anchor-only theorems deleted in two waves, 578 then 694 with the theorems each exposed, with 580 anchors and 242 surface-module `#check` lines; four kernel-image survivors restored with their anchors; then re-audited under D76 by SX49.3.) The anchor-only theorems deleted in waves as SX48.1's, each with every anchor whose matches all fall in deleted theorems; an anchor that also matches a kept declaration is narrowed to it. | none | The anchor sweep, every retired anchor checked to match only deleted text; the module list built |
| SX49.2 | **LANDED at `v0.37.81`** (113 deleted, 4 security results rooted by the census, the rest kept with their reasons; re-audited by SX49.3.) The 138 theorems pinned at `v0.37.80` as unrooted once the gate stopped crediting the `.ilean`'s collapse of a local into one of the module's constants, deleted by SX48.1's rules or rooted. | none | The gate with those pins gone; the module list built |
| SX49.3 | **LANDED at `v0.37.81`** (D76, D77: every theorem SX46–SX49 deleted and did not re-add, 3,764 re-derived from git, audited again in two passes; 3,299 claims restored with the 267 helpers and stated-elsewhere theorems they use, 171 helpers left deleted, 24 implied by a kept theorem with the check elaborated, 1 vacuous, 2 retired with their subject; every left-deleted theorem cross-checked against the code map at `c6bc92402`.) Each deleted theorem is elaborated and the SeLe4n constants of its type collected (D77): one that names a definition that is not Prop-valued (an operation, a model function, a data accessor) is a guarantee, restored against today's definitions without weakening unless a kept theorem implies it (checked by `example : <statement> := <proof>`) or it is vacuous; one whose SeLe4n constants are all Prop-valued relations or predicates is a helper, kept only when a restored theorem uses it. A private guarantee is made public for its census entry. The claims are rooted by `SeLe4n.Testing.KernelGuaranteeCensus` (new, grouped by subsystem) and `SeLe4n.Testing.SecurityTheoremCensus`, as are the claims the pin kept with a documentation or anchor reason. The gate reports an unrooted or anchor-only theorem as needing a census entry or a deletion with its reason, and decides neither. The shape anchors retired with a restored theorem are restored. | Every restored claim, built under `warningAsError` | The censuses (a theorem, listed once, Lean's three axioms); the gate run twice with identical output; the anchor sweep over the touched files; the module list built |

**Acceptance:** every theorem SX46–SX49 deleted is restored and rooted by a census, or left deleted as a helper or a checked implication, with its verdict in the audit; the gate's messages ask for a census entry or a reasoned deletion.

### SX50 — Duplicate copies deleted, their referrers repointed (D74, D75)

Measured at `v0.37.78`: 261 copies in 198 groups (equal types up to bound and universe names). 89 are unrooted and go with SX48, 13 are anchor-only and go with SX49, and 159 are live copies of a live theorem. Those 159 have 2,166 use sites in 1,635 declarations across 333 modules (the modules' `.ilean` references); 153 of them have a use. The `*_crossSubsystemInvariant_bridge` copies in `Kernel/CrossSubsystem.lean` are among them. Consumes SX49.1. Measured again at `v0.37.81`, after SX49.3's restorations: 246 copies in 187 groups, 243 in 184 outside the frozen stack (236 live copies of a live theorem, 7 unrooted), with 2,832 use sites in 1,280 declarations across 274 modules; 61 copies were census entries. Three groups lie in the frozen stack and are exempt.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX50.1 | **LANDED at `v0.37.82`** (241 copies in 183 groups deleted, each after `example : <copy type> := @<kept>` elaborated; 2,520 use sites in 272 files repointed, census entries listed once (54 removed, 13 replaced), seven inventory rows that became a second registration of their theorem removed with their size witnesses, five theorems moved to the module their users share and eleven made public; the gate fails on a copy, with the frozen stack's three groups exempt by name and reason. `rwLock_bounded_wait_write` and `rwLock_release_acquire_pairing_write`, the reader theorems under a second name, are among them, with their `lockPrimitives` entries, and the three happens-before components leave the inventory, the partial-order entry stating them together (D79): the inventory is 25 and the Rust `LOCK_THEOREM_COUNT` with it. One group of two copies, `nonInterference_perCore_syscallDispatch` and `_endpointReplyWithReversion`, which `niStepCoverage_perCore_injective` needs distinct, is exempted until SX51 states them over their operation (D78).) Each live copy's referrers repointed to the theorem it copies, and the copy deleted; where the copy is the better-placed name, the theorem is moved there and the other deleted. | The repointed referrers | The gate's duplicate report empty; the module list built |

**Acceptance:** the gate reports no duplicate theorem; the exemptions name only the frozen stack's three groups and the group SX52 restates (D78).

### SX51 — Every listed claim states its subject (D78, widened)

SX50 found theorems named for an operation or lock whose statement never mentions it: the catch-all `nonInterference_perCore_*` theorems and their `…High` constructors, `endpointCallWithDonation_preserves_lowEquivalent`, the two lock "pairing" theorems (the definition of `synchronizesWith` at a lock location) and the "bounded wait WCRT" inventory entries (queue occupancy only). The owner widened the row to the class (2026-12-02: "this seems to be a recurring class of issues"): every listed claim states its subject, gated, before the non-interference restatement.

**WRAPPED at `v0.37.83`** after SX51.1 (D32): SX51.2, the non-interference restatement, is SX52, widened to discharge the dispatch and entry hypotheses it rests on, and the measured remainder of the class is SX55 (lock statements) and SX56 (the rest).

Measured at `v0.37.82` plus the gate, before any fix (`SeLe4n.Testing.ClaimSubjectCensus` with no pin and an empty ledger): of 4,933 listings (the security census, the kernel-guarantee census, the twelve SMP inventories' theorems and the assumption ledgers' anchors; 181 inventory definitions set apart), **418 fail**: class (a) 1, (b) 3, (c) 0 failing (the two bounded-wait entries mention the lock's state; their descriptions claim the bound they do not state, SX55), (d) 414. Of the 414 (d): 63 name their subject after a property word (`enforcementSoundness_cspaceCopyChecked`, `rpi5Restrictive_adapterReadMemory_preserves`) and are pinned; 116 state a kernel entry's committed state by spelling the composition out, with no constant naming it (`faultEntryState_preserves_residentsHaveTcbs`, `RunQueueAgreement/ResidentsHaveTcbs.lean` 316; the `interruptEntryState_*` family states the unfolded body of `interruptEntryState`, `PerCoreSchedulerNonInterference.lean` 2052); 38 are lock theorems; 189 others; and 8 (`descendantsOf_go_*`) were the name reading's own miss, read correctly once it took a declaration local to its subject (`descendantsOf.go`). The ledger held 346: (a) 1, (b) 2, (d) 343. The security census then listed the 15 theorems whose projection-equality hypothesis stands in for a named operation's step and that no census listed (the four catch-alls, `dispatchCapabilityOnly_preserves_projection`, the checked entry's seven and the three priority theorems with a reschedule premise); the four catch-alls name no subject they state, so the ledger holds 350: (a) 5, (b) 2, (d) 343.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX51.1 | **LANDED at `v0.37.83`.** `SeLe4n.Testing.ClaimSubjectCensus` (machinery in `SeLe4n.Testing.ClaimSubject`): every listed theorem's subject — from its inventory category (`LockPrimitiveCategory.subject?`), else from its name read as Lean reads it, else a pin — must be among the constants of its type, no definition unfolded. Fails closed: no subject fails, an absent subject fails unless the class ledger records it, and a stale ledger entry or pin fails. `decodeSyscallArgs_preserves_lowEquivalent` (the identity on `lowEquivalent`, in the security census) deleted with its census entry, anchor and `#check`. | — | The census in Tier 1; tested by a planted entry whose subject is absent (it fails; not committed); the two pairing theorems fail on their category's subject (`TicketLockState`, `RwLockState`) |
| SX51.2 | Moved to SX52 (D32): the catch-all constructors and per-core theorems restated over the operation's step, after the dispatch and entry hypotheses are discharged. | — | — |

**Acceptance:** every listed claim states its subject or is in the claim-subject ledger with its class, and the ledger names a row for each class.

### SX52 — Every dispatch arm's projection stated over its operation (D78, D80, D81)

Moved from SX51.2 (D32), and placed before the lock rows by the owner thread's ordering (D80). SX50 found `nonInterference_perCore_syscallDispatch`, `nonInterference_perCore_endpointCallWithDonation` and `nonInterference_perCore_endpointReplyWithReversion` to be one statement (D78). Each takes `hProj : projectState ctx observer st' = projectState ctx observer st` for an arbitrary `st'`, so none of them names its operation, and `nonInterference_perCore_handleInterrupt` has the same shape. Their `NonInterferenceStep` constructors (`Kernel/InformationFlow/Invariant/Composition.lean`: `syscallDispatchHigh` 292, `endpointCallWithDonationHigh` 335, `endpointReplyWithReversionHigh` 344, `handleInterrupt` 352) carry the whole-state projection hypothesis instead of the operation's step, and each per-core lift (`Kernel/InformationFlow/NonInterferencePerCore.lean`, "The four catch-all constructors", 2172; the theorems at 2182, 2195, 2208, 2221) takes the confinement premise `observableSlotsConfinedToCore st st' bootCoreId`; `perCoreConfinementDerived_count` (2351) records the four. `endpointCallWithDonation_preserves_lowEquivalent` (`Kernel/InformationFlow/Invariant/Operations.lean` 3546) has the same shape.

The gap is below the catch-alls. `dispatchSyscallChecked_preserves_projection` (`Kernel/API.lean` 11004) takes `hInnerProj` (every arm's projection, over the resolve that admitted it) and `hYieldProj` (the yield's), and `syscallEntryChecked_preserves_projection` and `…OnCore` (`Kernel/InformationFlow/FineLockFlow.lean` 1501, 1590) take `hDispatchProj` (the checked dispatch's projection over every decoded syscall); nothing discharges them. The same hypothesis is carried by `syscallEntryChecked_success_yields_NI_step`, `syscallEntryChecked_success_perCore_NI` and `syscallEntryUnderLockSet_preserves_projectionOnCore` (`…_atCore` and `…_of_entry` take the entry's projection itself), by `dispatchCapabilityOnly_preserves_projection` (`API.lean` 10867, `hArmProj`), and, for a sub-step, by `setPriorityOnCore_preserves_projection`, `setMCPriorityOnCore_preserves_projection` and `priorityRescheduleOnCore_preserves_projection` (`hReschedProj`). All of these are in the security census at `v0.37.83`; the four catch-alls are class (a) in the claim-subject ledger, the rest state their subject.

Measured at `v0.37.83`, the 46 arms of `dispatchWithCapChecked` (`API.lean` 6958; the capability-only arms through `dispatchCapabilityOnly`, 4861, and `dispatchCapabilityOnlyChecked`, 6180; the yield's through `dispatchYield`, 7464), each against the projection theorems that exist for the operation it calls:
- **8 have one, over the arm's operation, with no projection premise:** `.serviceRevoke` (`revokeServiceChecked_preserves_projection`, `InformationFlow/Invariant/Operations.lean` 5302), `.serviceQuery` (`serviceQueryStaged_preserves_projection` 5337), `.serviceRegister` (`registerServiceChecked_preserves_projection` 5264), `.tcbSetIPCBuffer` (`setIPCBufferOp_preserves_projection` 5756), `.tcbSetAffinity` (`setThreadCpuAffinityOnCore_preserves_projection` 4803), `.schedContextYieldTo` (`schedContextYieldToOnCore_lowEquivalent`, `PerCoreSchedulerNonInterference.lean` 1574), `.auditRead` (`auditReadFromCore_perCore_NI`, `DeclassificationPerCore.lean` 3441, with `writeCallReturnWord_preserves_projection`, `Operations.lean` 662) and `.yield` (`yieldOnCore_lowEquivalent`, `PerCoreSchedulerNonInterference.lean` 1195).
- **2 have one that takes a projection premise for a sub-step:** `.tcbSetPriority` (`setPriorityOnCore_preserves_projection`, `Operations.lean` 4943) and `.tcbSetMCPriority` (`setMCPriorityOnCore_preserves_projection` 5080), each `hReschedProj` for the reschedule.
- **14 have one only for a below-API, inner or pre-SMP operation, or in two-run form:** `.vspaceUnmap` (`vspaceUnmapPage_preserves_projection` 1039; the arm calls `vspaceUnmapFrameCap`), `.tcbResume` (`resumeThread_preserves_projection` 5625, closure form; the arm calls `restartThreadOnCore`), `.tcbSuspend` (`suspendThread_preserves_projection` 5583, closure form; the arm calls `suspendThreadOnCore`), `.schedContextConfigure` (`schedContextConfigure_preserves_projection` 5513, closure form; the arm calls `schedControlConfigure`), `.schedContextUnbind` (`schedContextUnbind_preserves_projection` 5534, closure form; the arm calls `schedContextUnbindAllOnCore`), `.schedContextBind` (`schedContextBind_preserves_projection`, `PerCoreSchedulerNonInterference.lean` 1944, the thread branch only), `.tcbSetSpace` (`copyThreadSpaces_preserves_projection` 5852; the arm calls `copyThreadSpacesZombie`), `.cspaceMint`, `.cspaceCopy`, `.cspaceMove` (`cspaceMintChecked_NI` 219, `cspaceCopyChecked_NI` 407, `cspaceMoveChecked_NI` 424, two-run, the last two with a projection premise), `.receive` (`endpointReceiveDual_preserves_projection` 2061; the arm calls `receiveResolvedArm`), `.call` (`endpointCallOnCore_call_path_NI_smp`, `IPC/CrossCore/EndpointCallNiPerCore.lean` 377; the arm calls `endpointCallCrossCoreDispatchChecked`), `.reply` (`endpointReplyOnCore_reply_path_NI_smp`, `IPC/CrossCore/EndpointReplyNI.lean` 123; the arm calls `replyTransferOnCoreChecked`) and `.notificationSignal` (`notificationSignalBoundOnCore_bound_path_NI_smp`, `IPC/CrossCore/NotificationSignalNI.lean` 633; the arm calls `notificationSignalBoundCrossCoreDispatchChecked`).
- **13 have only the set-of-cores statement** (`…_crossCoreNonInterference`, `InformationFlow/NonInterferenceCrossCore.lean`: a core outside the operation's write set sees nothing, given the shared-view premise), which does not give the projection: `.cspaceDelete` (423), `.cspaceRevoke` (439), `.untypedRetype` (453), `.vspaceMap` (380), `.schedContextConsumed` (612), `.schedContextUnbindObject` (317, the thread branch), `.irqHandlerSetNotification` (532), `.irqHandlerClear` (517), `.send` (198), `.notificationWait` (`completeSignalArm`, 1212), `.replyRecv` (`replyRecvTransferOnCore`, 134), `.declassify` (1266) and `.auditDrain` (1335).
- **9 have none:** `.mintReplyCap`, `.vspaceUnifyInstruction`, `.irqHandlerAck`, `.irqControlGet`, `.tcbBindNotification`, `.tcbUnbindNotification`, `.pageTableMap`, `.pageTableUnmap` and `.declassifySignal`.

Also in scope (the session lead's ruling at the row's start, 2026-12-02): the listed theorems that take a projection result through a closure parameter, although they name their subject. These are the closure-form `resumeThread_`, `suspendThread_`, `schedContextConfigure_` and `schedContextUnbind_preserves_projection`, the `cspace*Checked_NI` pair theorems and the `endpoint*_preserves_lowEquivalent` theorems. Each is restated over its step, or retired once a step-stated theorem implies it, with the implication checked by an `example`.

Restructured by the owner's ruling on D81 (2026-12-02): this row keeps the arm lifts, and it is done when every arm has a projection theorem stated over its operation's step; the capability-only arms' theorems may take their targets hidden. Deriving that hiddenness from a hidden caller is SX53 (the authority policy and `pas_refined`, D81). The dispatch and entry theorems with no projection hypothesis (formerly SX52.2) and the catch-alls over the operation (formerly SX52.3) are SX54, which consumes SX52 and SX53. The parts below that name SX52.2 or SX52.3 were written before the ruling; that work is SX54.1 and SX54.2.

The row lands in bounded parts, each its own PR and patch version:
- **Part 1, `v0.37.84` (LANDED):** the priority arms (SX52.1's two with their reschedule discharged, and SX52.2's `hReschedProj`). `setPriorityOnCore_preserves_projection` and `setMCPriorityOnCore_preserves_projection` take the executing core's hidden scheduling point (`schedulingPointHidden`) and `runQueueRefined` in place of `hReschedProj`, through the new `applyPriorityChangeOnCore_preserves_projection`; `priorityRescheduleOnCore_lowEquivalent` (every core) replaces `priorityRescheduleOnCore_preserves_projection`. Module `InformationFlow/PriorityNonInterference.lean` (staged). Figures: 2 theorems restated over their step, 1 replaced by its every-core form, 5 added (3 of them frame lemmas); projection premises left on the priority path: 0.
- **Part 2, `v0.37.85` (LANDED):** the notification-binding arms, two of the 9 with no theorem. `unbindNotification_preserves_projection` covers a hidden target TCB and its bound notification. `bindNotificationChecked_preserves_projection` needs only the target thread hidden, because the bind's two-way gate puts the notification at its label. `tcbBindNotificationArm_checked_preserves_projection` covers the live arm. The 8 arms with an operation-level theorem have it listed in the security census. Module `InformationFlow/NotificationBindNonInterference.lean` (staged). Figures: 4 theorems added; security census 457 to 469; arms with a step-stated projection theorem: 12 of 46 (the 8, the 2 priority arms, the 2 binding arms).
- **Part 3, `v0.37.86` (LANDED):** the seven remaining arms with no theorem, each over the operation the arm calls. `irqHandlerAck_preserves_projection` and `vspaceUnifyInstructionPage_preserves_projection` take no hiddenness premise: the acknowledge writes the controller's mask, and the unify writes the instruction-cache views and the maintenance ledger, which no view shows. `pageTableMap_preserves_projection` takes the table and the root hidden; `pageTableUnmap_preserves_projection` takes the table hidden and the root its record names (the detach's ledger and TLB writes are no view's, `performDetachWrites_preserves_projection`). `mintReplyCapWithCdt_preserves_projection` takes the destination CNode hidden. `irqControlGet_preserves_projection` and the arm's `irqControlGetFromCap_preserves_projection` take the line's interrupt node and the destination CNode hidden. `notificationSignalDeclassifiedCrossCoreDispatch_lowEquivalent` (every core, with its boot-core reading `…_preserves_projection`) takes the ordinary signal's `boundSignalHidden`: the declassifying signal is the ordinary bound-aware signal, an audit record and the donation. Module `InformationFlow/CapabilityArmNonInterference.lean` (staged). Figures: 11 theorems added (2 of them helpers); arms with a step-stated projection theorem: 19 of 46. The capability-only arms' premises are hidden targets; deriving them from a hidden caller needs the capability-authority invariant (D81).
- **Part 4, `v0.37.87` (LANDED):** six of the 14 lifts, each arm's projection over the operation it calls. `cspaceMintChecked_preserves_projection`, `cspaceCopyChecked_preserves_projection` and `cspaceMoveChecked_preserves_projection` take the two CNodes hidden (the gate admits a source below its destination, and the move and an untyped source's set-full write the source); the two-run `cspaceMintChecked_NI`, `cspaceCopyChecked_NI` and `cspaceMoveChecked_NI` are retired, each implied by its step form, checked by an `example`. `schedContextBindLabelGate_preserves_projection` covers the whole `.schedContextBind` arm under its label gate, the notification branch through `schedContextBindNotification_preserves_projection`; the gate's label equality hides the notification or the thread with the context. `schedControlConfigure_preserves_projection` (the affinity move, then the configure) and `schedContextUnbindAllOnCore_preserves_projection` (the thread unbind, the notification's and the reply stack's) take the context and its bound thread hidden, through `schedContextConfigure_preserves_projection` and `schedContextUnbind_preserves_projection`, now stated over their step; their closure forms are retired, each checked by an `example`. The configure's resume tail is invisible on every core (`configureResumeBound_lowEquivalent`). Module `InformationFlow/OperationLiftNonInterference.lean` (staged). Figures: 8 theorems added (1 a helper) and 2 restated over their step; 5 retired (3 two-run pairs, 2 closure forms); arms with a step-stated projection theorem: 25 of 46; lifts left: 8 (`.vspaceUnmap`, `.tcbResume`, `.tcbSuspend` with the closure-form `resumeThread_` and `suspendThread_preserves_projection`, `.tcbSetSpace`, `.receive`, `.call`, `.reply`, `.notificationSignal`).
- **Part 5, `v0.37.88` (LANDED):** two of the eight lifts left, each over the operation the arm calls. `vspaceUnmapFrameCap_preserves_projection` covers the live `.vspaceUnmap` arm, at a hidden CNode holding the frame capability and a hidden root for the page the capability records: the capability records at most one page, whose teardown, while the page is still live, is `unmapPageState` (the root stored without the page, then the TLB flush, the shootdown round, the initiator's drain and the instruction-cache broadcast, which no view shows; `unmapPageState_preserves_projection`), and the record's clear is a store of the CNode. `notificationSignalBoundCrossCoreDispatchChecked_lowEquivalent` covers the live `.notificationSignal` arm's checked dispatch on every core, with its boot-core reading `…_preserves_projection`, under the ordinary signal's `boundSignalHidden`: each gate refuses in the state it was handed, and a passed gate runs seL4's `sendSignal` (`sendSignalOnCore_lowEquivalent`). Module `InformationFlow/OperationLiftNonInterference.lean` (staged). Figures: 4 theorems added (1 a helper), 3 listed in the security census (482 to 485); arms with a step-stated projection theorem: 27 of 46; lifts left: 6. What the six need, measured: `.tcbSuspend` (`suspendThreadOnCore`) has every IPC piece (`cutCancelledCallerHead_hidden`, `cancelIpcBlocking_preserves_projection_high`, `propagatePipChainCrossCore_preserves_projection`, `descheduleAtPlacement_preserves_projection`), and the queue labels carry across the head cut (`RecordsFrame.cutCancelledCallerHead`), but two writes need a fact at the state the pipeline reaches that no lemma yet carries across it: the release-queue removal edits the context the victim runs on (`releaseRemoveThread`; hidden by `bindingLabelsEqual`, which has no preservation lemma over the teardown), and the reschedule at the executing core (`suspendRescheduleState`) needs that core's scheduling point hidden after the teardown. `.tcbResume` (`restartThreadOnCore`) runs the same cancellation, then `resumeThreadOnCore`. `.tcbSetSpace` (`copyThreadSpacesZombie`) runs the zombie loop, a chain of finalising deletes, so it waits on `.cspaceDelete`'s projection, one of the 13 set-of-cores arms. `.receive`, `.call` and `.reply` need the capability transfer, the donation and the fault-reply branch composed over the on-core rendezvous theorems they have now.
- **Part 6, `v0.37.89` (LANDED):** two more of the six lifts left, each over the operation the arm calls. `suspendThreadOnCore_preserves_projection` covers the live `.tcbSuspend` arm at a hidden victim whose blocking chain is hidden, under the queue, notification and binding labels, the executing core's hidden scheduling point and `runQueueRefined`. The two facts part 5 found missing are carried across the teardown: the binding labels by `LendersFrame.suspendThreadOnCore` (the teardown only shrinks the lender links, so `bindingLabelsEqual` holds at the release-queue removal), and the executing core's scheduling point by `schedulingPointShrink`, a per-step relation (the queue and the current thread only lose threads) with `schedulingPointHidden.of_shrink`, so `suspendRescheduleState` runs at a hidden scheduling point. `resumeThreadOnCore_preserves_projection` covers the resume at a hidden thread under `holdersNameTheirContexts`, and `restartThreadOnCore_preserves_projection` covers the live `.tcbResume` arm over its three cases (the resume after the retire, the suspend then the retire then the resume, and the identity). The closure-form `suspendThread_preserves_projection` and `resumeThread_preserves_projection` are retired, with their helper `resumeThread_frame_insert`; each is checked by an `example` over the live operation (the retired forms named the boot-core model operations `suspendThread` and `resumeThread`, which no arm calls). Module `InformationFlow/SuspendResumeNonInterference.lean` (staged). Figures: 26 theorems added (3 at arm level, listed in the security census, which stays at 485 with the 3 retired removed); 3 retired; arms with a step-stated projection theorem: 29 of 46; lifts left: 4 (`.tcbSetSpace`, which waits on `.cspaceDelete`'s projection, `.receive`, `.call`, `.reply`).
- **Part 7, `v0.37.90` (LANDED):** the finalising delete over its operation, the step `.cspaceDelete`, `.cspaceRevoke` and `.tcbSetSpace` all run. `cspaceDeleteSlotFinalising_preserves_projection` takes the CNode holding the slot hidden, the root of each table the capability names and of each page it records hidden, and the retire's premises (`retireHidden`: the object, its waiters, a notification's bound thread, what a thread's, a context's or a reply's finalisation writes, and the untypeds recording it), under the delete chain's own invariants (`reachableDeleteBundle`, `teardownWellFormed`), the object index and `donationOwnerFlowsToHolder`. The teardown (`cspaceDeleteSlotTeardown_preserves_projection`) stores each orphaned table's root and each recorded page's root, both hidden; the roots are named before the delete and carried across it, since every root after a step was a root before it under the same ASID (`resolveAsidRoot_back_of_shrink`). The retire's premises are carried across the delete and the teardown by `spaceRootWrite`, a write of CNodes, threads' space slots and roots that keeps the object index. `cspaceDeleteSlotZombie_leaf_preserves_projection` covers the live `.cspaceDelete` arm when the slot names no object left holding a capability, so the zombie loop makes no pass. Module `InformationFlow/FinalisingDeleteNonInterference.lean` (staged). Figures: 26 theorems and 2 definitions added, 2 listed in the security census (485 to 487); arms with a step-stated projection theorem: 29 of 46 (`.cspaceDelete` covered on a leaf only). Measured, the delete chains: the zombie loop's passes (`.cspaceDelete` on an object holding capabilities, `.tcbSetSpace` through `copyThreadSpacesZombie`) and the revocation's loop (`.cspaceRevoke`) run finalising deletes at slots the loop chooses, so each step's premises must hold at the state the loop reaches. Two things are missing: a hidden-closure predicate (every slot the loop can reach from a hidden slot, and what each retire writes, hidden) preserved by the finalisation and the finalising delete, and a preservation lemma for `donationOwnerFlowsToHolder` over them. The first is the restriction of D81's capability-authority invariant to the hidden objects; under the owner's ruling it is derived in SX53.10. No premise found a real flow. `.receive`, `.call` and `.reply` remain.
- **Part 8, `v0.37.91` (LANDED):** `.receive` over its operation. `receiveResolvedArm_afterBusyReplyCancel_preserves_projection` covers the live `.receive` arm after its gate: the busy reply's holder cancelled (`cancelRecvBusyReply_preserves_projection`; the holder is one the receiver flows to, so hidden with it, and its cancel is the suspend's teardown and inheritance revert, `cancelReplyHolder_preserves_projection`), then `receiveResolvedArm_preserves_projection` on the cancelled state, at a hidden receiver the endpoint admitted (the gate's label equation; `endpointObjectCoherence` hides the endpoint). The resolved receive has three cases. A completed bound notification is `completeSignalArm_preserves_projection`: the checked wait runs at a notification carrying the receiver's label (`notificationWaitCrossCoreDispatchChecked_preserves_projection`, over the per-core wait), and the badge register and the lend or return of the notification's context follow, the context carrying the notification's label under equal binding labels. A non-blocking miss writes the receiver's return frame. Otherwise seL4-MCS's return of the receiver's lent context (`receiveReturnSchedContext_preserves_projection`), the per-core leg with its capability transfer (`endpointReceiveDualWithCapsOnCore_preserves_projection`, over `endpointReceiveDualOnCore_preserves_projection` and `receiveTransferCaps_preserves_projection`), the hand-off (`applyReceiveRendezvousHandoff_preserves_projection`: the call donation lends the dequeued sender's own context, hidden under equal binding labels, and the inheritance walk starts at the hidden receiver), and the staged message. The equal binding labels are carried across the cancel and the return by `LendersStep`. Premises read at the states the steps run from, as `ReceiveLendersPremises` reads them: `receiveLegHidden` at the leg's state (the send queue's head and its successor, the receive queue's tail, and the transfer's CNodes, `capTransferHidden`, the hidden-target kind SX53.10 derives), and the object index at the cancelled state (the return's own transport is proved: `receiveReturnSchedContext_objectIndexSet`, `_objectIndexSetComplete`). The busy holder's reply-frame context is taken hidden, as the suspend takes the victim's. Module `InformationFlow/ReceiveNonInterference.lean` (staged). Figures: 28 theorems and 2 definitions added, 3 listed in the security census (487 to 490); arms with a step-stated projection theorem: 30 of 46. No premise found a real flow: the receive and wait gates are two-way, so the endpoint, the notification and the contexts they lend carry the receiver's label. Measured, the two lifts left: `.call` (`endpointCallCrossCoreDispatchChecked`, then `stageWokenDelivery`) needs the call leg's blocked path (the caller enqueued on the send queue and descheduled; only the rendezvous path has a projection theorem, `endpointCallOnCore_call_path_NI`) and its WithCaps transfer into the woken receiver's slot; the donation and the inheritance walk compose from this part's `applyCallDonationOnCore_preserves_projection` and `propagatePipChainCrossCore_preserves_projection`, and the transfer from `receiveTransferCaps_preserves_projection`. `.reply` (`replyTransferOnCoreChecked`) needs the fault-reply branch (seL4's `doReplyTransfer` for a faulted caller) and the ordinary reply's donation return composed over `endpointReplyOnCore_reply_path_NI`. Neither needs SX53 beyond the transfer's hidden-target premise.
- **Part 9, `v0.37.92` (LANDED):** `.call` over its operation. `endpointCallCrossCoreDispatchChecked_staged_preserves_projection` covers the live `.call` arm: the checked cross-core call, then the woken receiver's staged delivery (outside the projection), at a hidden caller. The call gate is two-way, so the endpoint carries the caller's label and is hidden through `endpointObjectCoherence`. Under the endpoint queues' labels (`endpointQueueLabelsAgree`, a state invariant the kernel carries) every thread the leg writes beside the caller carries the endpoint's label, so the receive queue's head, its successor and the send queue's tail are derived hidden, not assumed. `endpointCallOnCore_preserves_projection` covers the leg's three paths: the linking rendezvous (`endpointCallOnCore_call_path_NI`), the non-linking one (the receiver's receive completed and woken, the caller left `Inactive`), and the block (the caller enqueued, its state written, removed from the executing core, its send capability recorded). `endpointCallWithCapsOnCore_preserves_projection` adds the transfer at the state the leg leaves, whose CNodes are the pre-state's (the leg is a kind-preserving write); the transfer's CNodes are taken hidden (`capTransferHidden`, the hidden-target kind SX53.10 derives). `endpointCallCrossCoreDispatch_preserves_projection` adds the donation of the caller's own context (hidden under equal binding labels, read back across the leg, which keeps every binding) to the hidden receiver, and the inheritance walk from it; `endpointCallCrossCoreDispatchChecked_preserves_projection` the gate. Module `InformationFlow/CallNonInterference.lean` (staged). Figures: 6 theorems added, 3 listed in the security census (490 to 493); arms with a step-stated projection theorem: 31 of 46. No premise found a real flow. Measured, `.reply` (`replyTransferOnCoreChecked`): the gate is one-way (replier to caller), so the caller is hidden with the replier. Every piece has a projection lemma except four compositions: the reply leg over both `server?` cases (`endpointReplyOnCore_reply_path_NI` takes `some`), the reply donation (`applyReplyDonationOnCore`: `popUnheldReplyHead`, `returnDonatedSchedContextResolved` with `settleReturnedContext` and `descheduleAtPlacement`, or `keepDonatedSchedContextResolved`, each over existing lemmas, the frame head's context hidden as the suspend takes it and its holder hidden by equal binding labels), the fault branch (`faultReplyOnCore`: the reply leg, then `applyFaultRestart` or `faultAbandonOnCore`, writes of the hidden caller), and the reply transfer (`replyTransferCaps`, `capTransferHidden` over `endpointReplyCrossCoreDispatch_cnodeSlotsKept`). The inheritance revert from the recorded server needs it hidden, which the blocking-chain labelling gives. Not started: the next part. `.notificationWait` (`completeSignalArm` or the non-blocking miss) has every piece since part 8 and needs only its arm statement, with the notification's tail labels read from `notificationLabelsAgree`.
- **Part 10, `v0.37.93` (LANDED):** `.reply` and `.notificationWait` over their operations. `replyTransferOnCoreChecked_preserves_projection` covers the live `.reply` arm at a hidden replier the reply gate admitted. The gate is one-way, from the replier to the caller, so the caller is hidden with the replier (`threadHigh_of_flowsTo`). A faulted caller takes `faultReplyOnCore_preserves_projection`: the cross-core reply with the empty message, then the restart frame or the abandon, writes of the hidden caller (`faultReplyApplyOnCore_preserves_projection`). Any other caller takes `endpointReplyCrossCoreDispatch_preserves_projection`, then the reply's capability transfer at the state the dispatch leaves. That state's CNodes are the pre-state's (`endpointReplyCrossCoreDispatch_cnodeSlotsKept`), and the transfer's CNodes are taken hidden (`capTransferHidden`, the hidden-target kind SX53.10 derives). The dispatch is the leg, the donation return and the inheritance revert. The leg is `endpointReplyOnCore_preserves_projection`, which covers both cases of the caller's recorded server, with the object index carried across it (`endpointReplyOnCore_objectIndex`). The donation return is `applyReplyDonationOnCore_preserves_projection`, which takes the answered frame's head context hidden. The dispatch derives that context hidden: the caller lent it, and a lender carries its context's label (`answeredFrame_labelEq`, across the leg's links shrink, under `replyCallerLinkageReciprocal` and `lendingLabelsEqual`). The context's holder is hidden under equal binding labels (`replyFrameHeadHolder?_holderHidden`). The return has three cases: the unheld pop or sever, the return from the holder (settled, holder descheduled), or the holder keeping the context. The revert starts at the recorded server, the caller's blocking server (`recordedReplyServer?_blockingServer`), hidden by the blocking-chain labelling. `completeSignalArm_unlessWaitFindsNothing_preserves_projection` covers the live `.notificationWait` arm. The non-blocking miss writes the waiter's return frame. Otherwise the signal completion runs at a notification carrying the waiter's label (`completeSignalArm_label_of_ok`), so the wait queue's tail is derived hidden from `notificationLabelsAgree`. Modules `InformationFlow/ReplyNonInterference.lean` (staged) and `InformationFlow/ReceiveNonInterference.lean`. Figures: 11 theorems added (9 for the reply, 2 for the wait), 6 listed in the security census (493 to 499); arms with a step-stated projection theorem: 33 of 46. No premise found a real flow. Arms left, 13. Three wait on SX53.10's hidden closure across the delete-chain loops, measured at part 7: `.tcbSetSpace` (`copyThreadSpacesZombie`), `.cspaceDelete` beyond a leaf, and `.cspaceRevoke`. The other ten have only the set-of-cores statement and are not yet measured against their operations: `.untypedRetype`, `.vspaceMap`, `.schedContextConsumed`, `.schedContextUnbindObject` (the thread branch), `.irqHandlerSetNotification`, `.irqHandlerClear`, `.send`, `.replyRecv`, `.declassify` and `.auditDrain`.
- **Part 11, `v0.37.94` (LANDED):** the ten unmeasured arms measured against their operations, and the five cheapest lifted. Measurement. `.declassify` and `.auditDrain` need no premise: each writes only the audit trail, plus the returned count for the drain, and no view reads either. `.schedContextConsumed` needs only hidden-target premises: the context and the executing core's current caller. `.schedContextUnbindObject` needs only the context hidden; the thread branch's bound thread is derived from `bindingLabelsEqual`. `.vspaceMap` needs only hidden-target premises: every root of the call's ASID, the CNode holding the frame capability, and the frame it names. `.untypedRetype` needs only hidden-target premises: the untyped, the window's child ids, the destination CNode, and the pages a frame carve zeroes. The child ids are taken hidden, so SX53's child-label question is not needed. It is large, because the window loops over its carves (`RetypeCarveChain`). `.send` needs only hidden-target premises, the transfer's CNodes as `.call` takes them, and is large. `.replyRecv` is part 10's reply composed with part 8's receive. It needs only hidden-target premises and is large. `.irqHandlerSetNotification` and `.irqHandlerClear` delete the IRQ node's slot (`cspaceDeleteSlotZombie`), and `.irqHandlerSetNotification` then copies into it (`cspaceCopy_preserves_projection`). On a leaf, part 7's `cspaceDeleteSlotZombie_leaf_preserves_projection` covers the delete. The general case needs SX53.10's hidden closure, or a new invariant that an IRQ node slot holds only a notification capability; only the Bool check `irqNodeHoldsNotificationCap` exists today. Lifted. `declassifyObjectFromCore_preserves_projection`, `auditDrainVisiblePrefix_preserves_projection`, `schedContextConsumedOnCore_preserves_projection`, `schedContextUnbindNotificationObject_preserves_projection` with `schedContextUnbindThreadObjectOnCore_preserves_projection`, and `vspaceMapOrRemapFromFrameCap_preserves_projection`. A fresh mapping (`vspaceMapFromFrameCap_preserves_projection`) is the map (`vspaceMapPageCheckedWithShootdownFromStatePerCore_preserves_projection`), the epoch tag (`tagFrameMapping_preserves_projection`) and the record (`cspaceRecordFrameMapping_preserves_projection`). A remap first unmaps (`vspaceUnmapPageWithShootdownAndIcacheBroadcast_preserves_projection`). That rewrites one root and keeps the capability's resolution (`vspaceRootOnlyWrite_keepsSlotsAndFrames`, `resolveVSpaceMapFrame_congr`). The map and the unmap each rewrite only the root the ASID resolves to, so every root of the ASID stays hidden (`…_keepsRootsHidden`). `vspaceMapPage_preserves_projection` is strengthened to every permission set, and `vspaceMapPageCheckedWithFlushFromState_preserves_projection` drops its `perms = default` premise; `PagePermissions.default_wxCompliant`, used only by the default-permission proof, is removed. Module `InformationFlow/ArmOperationNonInterference.lean` (staged). Figures: 19 theorems added, 7 listed in the security census (499 to 506); arms with a step-stated projection theorem: 38 of 46. No premise found a real flow. Arms left, 8. `.untypedRetype`, `.send` and `.replyRecv` need only hidden-target premises and are the next parts. `.tcbSetSpace`, `.cspaceDelete` beyond a leaf and `.cspaceRevoke` wait on SX53.10's hidden closure. `.irqHandlerSetNotification` and `.irqHandlerClear` wait on SX53.10 beyond a leaf, unless an IRQ-node invariant is added.
- **Part 12, `v0.37.95` (LANDED):** `.untypedRetype` and `.send` over their operations, with hidden-target premises only. `untypedRetypeFromCap_preserves_projection` covers the live `.untypedRetype` arm when its window writes only hidden state (`untypedRetypeWindowHidden`): the CNode holding the untyped capability, the destination CNode, every child id, and the untyped with every byte of its region. The child ids are premises, so SX53's child-label question is not needed. The window (`untypedRetypeWindow_preserves_projection`) is a refusal that writes nothing, or its carves (`untypedRetypeWindowWrites_eq_carves_of_frame`), taken carve by carve through the window's frame (`untypedRetypeWindowCarves_preserves_projection`, over `RetypeWindowFrame`). Carve `j` writes at index `a0 + j * size` inside the region the window started with. Each carve (`untypedRetypePerformAt_preserves_projection`) writes the untyped's record, the new object, the capability's free index, the scrub (a page inside the region; `CarveRequest.scrub_preserves_projection`, `zeroMemoryRange_preserves_projection`), the destination's capability and the derivation edge. `endpointSendCrossCoreDispatchChecked_staged_preserves_projection` covers the live `.send` arm at a hidden sender. The two-way endpoint gate gives the endpoint the sender's label, and `endpointQueueLabelsAgree` gives the same label to the popped receiver, its successor and the send queue's tail. The parts are the per-core send (`endpointSendDualOnCore_preserves_projection`), the transfer with its CNodes taken hidden (`endpointSendDualWithCapsOnCore_preserves_projection`, `capTransferHidden`), the woken receiver's stash clear (`clearWokenReceiverStash_preserves_projection`) and the staged delivery. Modules `InformationFlow/RetypeNonInterference.lean` and `InformationFlow/SendNonInterference.lean` (staged). Figures: 14 theorems added, 6 listed in the security census (506 to 512); arms with a step-stated projection theorem: 40 of 46. No premise found a real flow. Arms left, 6. `.replyRecv` needs only hidden-target premises and is part 13. `.irqHandlerSetNotification` and `.irqHandlerClear` take the IRQ-node invariant (owner ruling: every slot of the IRQ node holds a notification capability or is empty), then their leaf case. `.tcbSetSpace`, `.cspaceDelete` beyond a leaf and `.cspaceRevoke` wait on SX53.10.
- **Part 13, `v0.37.96` (LANDED):** `.replyRecv` over its operation, with hidden-target premises only. `dispatchWithCapChecked_replyRecv_preserves_projection` covers the live arm at a hidden receiver: a denied receive writes nothing; a skipped or refused reply runs the receive alone (part 8's `receiveResolvedArm_afterBusyReplyCancel_preserves_projection`); an answered reply runs the reply-receive that completes a signal (`replyRecvCompletesSignalArm_preserves_projection`: part 10's `replyTransferOnCoreChecked_preserves_projection` with the keep flag, then part 8's `completeSignalArm_preserves_projection`, the notification holding a word) or the reply-receive (`replyRecvTransferOnCore_preserves_projection`) with the delivered message staged. The receive gate is two-way, so the endpoint carries the receiver's label; the reply gate (`replyRecvReplyAnswers`) is one-way, so the answered caller is hidden with the receiver. The composite (`endpointReplyRecvAnsweringOnCore_preserves_projection`) is the reply leg (part 10), the pop (`replyRecvPopDonation_preserves_projection`), the reply transfer and the caller's answer, seL4-MCS's return, the receive leg with its transfer (part 8), the post-receive donation (`replyRecvPostReceiveDonation_preserves_projection`) and the priority hand-off. Derived, not assumed: the context the answered frame heads carries the answered caller's label (`calledFrame_labelEq` over the reply's recorded caller, across the leg's links shrink), and its holder is hidden under equal binding labels; the recorded server is the answered caller's blocking server, hidden by the blocking-chain labelling; the receive leg's queue neighbours (the send queue's head and its successor, the receive queue's tail) carry the endpoint's label under `endpointQueueLabelsAgree`, carried to the leg's state by the reply step's frames (`QueueLabelsFrame.replyRecvReplyStep`, `receiveLegNeighboursHidden`); the dequeued thread is the receiver or that head, and the context it lends is its own, read back across the leg; the lending labels reach the leg's state through `replyRecvReplyStep_lendersStage`. Premises: the two transfers' CNodes (`capTransferHidden`, the hidden-target kind SX53.10 derives), the object index at the receive leg's state (`replyRecvReceiveLegHidden`), and, for the receive run alone, part 8's premises (`ReplyRecvArmHidden`). Module `InformationFlow/ReplyRecvNonInterference.lean` (staged). Figures: 8 theorems, 1 definition and 1 structure added, 4 listed in the security census (512 to 516); arms with a step-stated projection theorem: 41 of 46. No premise found a real flow. Arms left, 5. `.irqHandlerSetNotification` and `.irqHandlerClear` take the IRQ-node invariant (part 14). `.tcbSetSpace`, `.cspaceDelete` beyond a leaf and `.cspaceRevoke` wait on SX53.10.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX52.1 | **Every arm's projection.** For each of the 46 arms, the projection theorem over the operation the arm calls, from its step and the arm's hiddenness premises, with no projection premise: the 8 used as they are; the 2 with their reschedule discharged; the 14 lifted from their below-API, inner or two-run theorem to the arm's operation; the 13 and the 9 proved. The cross-core arms (those whose `…_confinedToCores` write set is more than the executing core: `.send`, `.call`, `.reply`, `.notificationSignal`, `.declassifySignal`, `.tcbSuspend`'s deschedule) state the shared view and take each core's view from the set-of-cores statement. The closure-form theorems the lifts replace (`resumeThread_`, `suspendThread_`, `schedContextConfigure_`, `schedContextUnbind_preserves_projection`) restated over their step or retired | 46 arm projections | Each in the security census, stating its subject |

**Acceptance:** every dispatch arm has a projection theorem over the operation the arm calls, stated over its step with no projection premise; its remaining premises are hiddenness premises of the arm's targets and kernel invariants. The theorems are listed in the security census, each stating its subject.

### SX53 — Authority policy and `pas_refined` (D81)

The owner's ruling on D81 (2026-12-02): seL4's authority policy. The capability-only arms' target hiddenness comes from a state invariant, as in seL4's information-flow proof, with no new runtime refusal path and no ABI change. Measured at SX52 part 3 (D81): no capability/label agreement invariant exists; the CNode copy, mint and move gates compare the two CNodes' labels and never the label of the object the capability names; IPC transfer reads no label; and 26 of the 30 capability-only arms run no flow gate.

The row builds on seLe4n's N-domain configurable flow policy and does not replace it. The authority policy is stated over the existing labels: `securityFlowsTo`, the three label maps (`objectLabelOf`, `threadLabelOf`, `endpointLabelOf`), and the declassification and flow gates. Everything seLe4n has beyond seL4 stays: the flow gates, declassification, the audit ledger and the service registry. Where seL4's `pas_refined` shape conflicts with one of these, the row says so and brings the conflict to the owner; it does not settle it silently.

Reordered at its measurement (2026-12-02, D82–D86, session-lead rulings the owner may overrule): the retype's caller-chosen object id was a flow from high to low (D82), so the row starts by deriving ids from the untyped and splitting the store's capacity by label (D83); seL4's ASID pools follow (D84); kind stability comes ahead of `pasRefined`, whose authority reads the target's kind; the boot checks the policy's well-formedness and `pasRefined` is the initialiser's obligation (D86).

The transitions that create or move a capability, measured at SX52 part 3 (each needs a preservation proof; every other writer needs a frame proof, and delete, revoke and unmap only remove authority): `cspaceInsertSlot`, `cspaceMint`/`cspaceMintChecked`, `cspaceCopy`/`cspaceCopyChecked`, `cspaceMove`/`cspaceMoveChecked`, `cspaceMutate`, `mintReplyCap`/`mintReplyCapWithCdt`, the IPC transfer (`ipcTransferSingleCap`, `ipcUnwrapCaps`, `endpointSendDualWithCaps` and its on-core form), the retype (`retypeFromUntyped`, `untypedRetypeObject`), `irqControlGet`, the set-space copy (`copyThreadSpaces`, `copyThreadSpacesZombie`), the frozen tier's `frozenCspaceMint`, and the boot's `linkBootCapabilities`, `installRootServer` and `installIrqNodes`. Open questions the measurement named: the label of a CNode's holder (objects and threads are labelled separately, so `pas_refined` needs a thread's label to agree with its CSpace root's, or a new well-formedness conjunct); one object label for endpoints (`endpointLabelOf` against `objectLabelOf`); the retype's child label at a fresh identifier; and a boot path that takes no labelling context today.

- **SX53.1 part 1, `v0.37.97` (LANDED):** the retype names no object id; seL4's six words (`truncationMinimum .untypedRetype = 6`, the Rust `UntypedRetypeArgs` and `sele4n-sys` calls without `child_id`). The ranges are a state field (`SystemState.idPools`, one `ObjIdPool` per configured range, `PlatformBinding.objIdRanges` through `PlatformConfig.objIdRanges`), built by the last boot stage once every boot object is stored (`bootIdPools` in `linkBootCapabilities`; the QEMU and RPi5 bindings configure `confinedObjIdRanges`, the boot domain's and the upper domain's). A window's object `i` takes entry `i` below the top of the pool whose range holds the untyped's id (`windowObjId`), read from the state the carves start from, and the result pops them in place (`untypedRetypeWindowResult`); a range short of the window is `objectStoreCapacityExceeded`. The window's chain is `RetypeWindowSteps` (the carves, then the draw), and its lock footprint is stated over the drawn ids (`carvedChildLocks` over `Nat → ObjId`). The retype's projection theorem keeps its child-ids-hidden premise, now over the drawn ids, until part 7. Moved in at review: a delete returning its id to its range (`returnObjId`, a byte per id of the range), the boot checks of the ranges (`objIdRangesPlaced`) and per-label boot untypeds (`bootUntypedsLabelled`, `confinedMemoryPartitions`; each deployment's root task holds a boot-domain and an upper-domain untyped, so the exerciser's upper-domain scenarios carve from the upper range again). Not yet: the global `maxObjects` refusal (part 3).

- **SX53.1 part 3, `v0.37.99` (LANDED):** no global count refuses a carve. The window's `maxObjects` check, the per-carve admission's and `retypeFromUntyped`'s are removed; a range short of the window's ids is the one capacity refusal (`objectStoreCapacityExceeded`). The bookkeeping carries the pools' count (`SystemState.idPoolsCounted`: the objects and the free ids together fit `maxObjects`) in place of the separate count bound, which is derived from it (`SystemState.bookkeepingAgrees.countBounded`; the count-bounded layer between the builder's agreement and the kernel's is retired). A window keeps the count because its refusal asked the range for its ids (`untypedRetypeWindowRefusal_none_drawable`) and every object it adds is at one of them (`untypedRetypeWindowResult_preserves_bookkeepingAgrees`); an erase returns one id for the one object it removes. The boot proves the count from the placed ranges (`bootFromPlatformCheckedStartedFor_idPoolsCounted`): each range's free ids and the objects inside it fit the range, and every object outside every range is an idle thread, an interrupt node or the boot VSpace root, which the placement check now leaves room for. The unused capacity-checked store (`storeObjectChecked`) is retired with the global check.
- **SX53.1 part 4, `v0.37.100` (LANDED):** `retypeFromUntyped` is retired as a standalone transition; no ABI word changes. Its admission and its three writes are the carve's untyped stage, `untypedStageAdmitted` and `untypedStageWrites` in `Lifecycle/Operations/ScrubAndUntyped.lean`, and `untypedRetypeObject` is one admission check (`untypedRetypeAdmittedAt`) then the writes (`untypedRetypePerformAt`), or the refusal (`untypedRetypeRefusalWith`). The theorems that took a `retypeFromUntyped` success now take the `UntypedStage` relation, the stage's admission and writes over one step; the per-subsystem preservation proofs carry over unchanged in substance. Removed: the `NonInterferenceStep.retypeFromUntyped` constructor and the `KernelOperation.retypeFromUntyped` variant (35 operations, 35 per-core lifts, 31 with derived confinement; the carve's projection is `untypedRetypeWindow_preserves_projection`), the stage's per-core confinement lemmas and its three error-path lemmas, which named no operation any arm runs. The tests that called the transition go through the carve; the main trace's wrong-authority scenario, which only the standalone transition could reach, is removed. The renumbering of the later parts is part of this cut: the collision checks and the two error words are part 6 (renumbered at part 5), as retired holes.
- **SX53.1 part 5, `v0.37.101` (LANDED):** each carve's freshness is a premise its proofs read, no longer a fact read off the carve's own checks; the checks stay until part 6. `carveIdFresh st src childId` (the id holds no object, is no interrupt node's, and no untyped the source capability names records it as a child) is a conjunct of the carve's `UntypedStage`, and the window's chain constructor (`RetypeCarveChain.carve`) carries it for each carve. An admitted window proves it of every carve (`RetypeWindowFrame.carveIdFresh`, `untypedRetypeWindowCarves_chain_of_frame`) from its refusal and four invariants, the store's retype readiness `SystemState.retypeReady`: the object and ASID tables well formed, the bookkeeping agreeing with the store, and the derivation tree's shape (`untypedRetypeWindowResult_steps`). The readiness is one named predicate threaded up to where a premise bundle supplies it: the mapping arms' premises gain the bookkeeping (`MappingArmPremises.bookkeeping`, so `MappingArmPremises.of_kernelRecordsSound` derives the readiness from `proofLayerInvariantBundle` and `kernelRecordsSound`), and the records' and a syscall arm's premises gain it as a field (`RecordsArmPremises.ready`, `SyscallArmPremises.ready`, which `EntryPremises.arm` takes). An entry carries it across the trap-frame save, the IPC-buffer words and the argument spill (`retypeReady_saveCapturedSyscallFrame`, `retypeReady_syncUserWords`, `retypeReady_writeFfiRegistersToTcb`, each from `SystemState.retypeReady.of_kindPreservingWrite`). The theorems no bundle reaches gain the hypothesis `st.retypeReady` on the state they start from: the carve's capability-bundle theorem, the IPC payoff of the two checked dispatchers, the lenders' capability dispatch, the run-queue entry theorems that take `EntryPremises`, the SGI cover of the syscall step and the carve's cross-core non-interference theorem; the CHANGELOG entry lists them. The store-reader hygiene baseline is regenerated by its own tool, which drops the rows of the deleted theorems. The deleted-theorem audit (D76) of part 4 restores the three refusals part 4 deleted with the transition, restated over the carve (`untypedRetypeObject_refused_typeMismatch`, `_allocSizeTooSmall`, `_regionExhausted`) and rooted in the lifecycle guarantee census, and roots twelve stage restatements that no census named.
- **SX53.1 part 6, `v0.37.102` (LANDED):** the per-carve collision checks are removed. The untyped stage's admission (`untypedStageAdmitted`) no longer reads the child id for its own untyped's id, a live object, an interrupt node's id or a child the untyped records; it is the device, address, size, authority, reset and capacity checks, and the id's freshness is the stage's `carveIdFresh` conjunct, which the window proves of every carve (part 5). The refusal (`untypedRetypeRefusalWith`) loses its two branches, and the admission premise only the self-overwrite check needed goes with it: `RetypeWindowChecks.ids` and `windowObjId_admissible` no longer carry an id's distinctness from the untyped. `childIdSelfOverwrite` and `childIdCollision` are removed with every consumer; their words 24 and 25 are retired holes in `retiredDiscriminants` (`ofDiscriminant?_retired_childIdSelfOverwrite`, `ofDiscriminant?_retired_childIdCollision`), and Rust's `KernelError::RETIRED` and `from_u32` handle them as they handle 11, 35, 37, 56 and 57; no other word moves, and the encode bound is unchanged. The suites' guard checks of the two refusals are removed (the main trace's UMT-021 and UMT-023, the negative suite's H2 checks, H16-NEG-01 and S2-H-05); the error matrix's self-overwrite row becomes a row for `untypedAllocSizeTooSmall`, which no row exercised. The deleted-theorem audit (D76) finds no deleted theorem: the changed ones keep their names and lose only the components of the removed checks.
- **SX53.1 part 7, `v0.37.103` (LANDED):** the projection shows each id range's free ids where the range's first id is observable (`ObservableState.freeIds`, `projectFreeIds`; a shared component of the per-core view), and the retype's projection theorem takes no child-id premise. `untypedRetypeWindowHidden` is the source and destination CNodes and the untyped with its region; `untypedRetypeWindow_preserves_projection` and `untypedRetypeFromCap_preserves_projection` take `idPoolsLabelled` (every id a range holds carries the label of the range's first id, the state form of a binding's `labelingConstantOnRanges`, `idPoolsLabelled_deployment`), from which the drawn ids are hidden with the untyped (`windowObjId_hidden`) and the draw is invisible (`projectFreeIds_drawObjIds`). A delete's return of its object's id is invisible for a hidden object (`projectFreeIds_returnObjId`), so the final-delete retire's theorems take `idPoolsLabelled` too. Every other transition keeps the pools, and its projection proof reads that off the step. The deleted-theorem audit (D76) finds no deleted theorem.
- **SX53.1 part 8, `v0.37.104` (LANDED):** the fixtures, the pins and the image re-pin. The main trace carved with the single-object primitive at an id it chose (`untypedRetypeObject` at objects 50 to 60 and 602); every carve in it now runs the retype's own transition (`untypedRetypeWindow`, one object, the id read back from the capability the carve stores) over the trace's id range (`bootIdPools [(0, 64)]`, the boot's construction), so no trace names a child id. The output is unchanged, so `main_trace_smoke.expected` keeps its checksum; the scenario registry's three retype descriptions are brought to the trace's lines. Tier 3 anchors the trace's carve on the window and its range, and refuses `untypedRetypeObject` in the harness. The decode suites (`DecodingSuite`, `NegativeStateSuite`, the Rust ABI tests) already decode seL4's six words and refuse five, and Tier 3 already refuses a child-id word in the decode and the Rust arguments. The image pins (`kernel_image_survivors.json`, `compiled_reach_pins.json`) were re-pinned at parts 4 to 7 and are checked on both boards' images at this head. The deleted-theorem audit (D76) finds no deleted theorem. SX53.1 is complete.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX53.1 | **Retype ids from the label's range (D82, D87).** Part 1: the operation, the decode and the Rust ABI: the child-id argument removed, each carve's id drawn from the free list of the id range its untyped lies in, the ranges a state field set at boot, the window and its lock footprint stated over the drawn ids, and (moved from part 2 at part 1's review) a delete returning its object's id to its range's pool, a constant-time push checked against a byte per id of the range, so the heap exerciser's carve-retirement gate reads the id each carve took back through a read-only Lean seam and sees a retired id drawn again; and (moved from part 2 at part 1's second review, so the exerciser's upper-domain scenarios carve from an upper-domain untyped rather than a stopgap) the boot check of the ranges (`objIdRangesPlaced`: disjoint, inside the table, clear of the reserved ids, every boot object inside a range) and per-label boot untypeds (`bootUntypedsLabelled`: each boot untyped labelled by the range its id lies in, its region inside that label's memory partition, `PlatformConfig.memoryPartitions`; the RPi5, QEMU and exerciser configurations split RAM between their two domains and give the root task an upper-range untyped, which retired the exerciser's upper-domain untyped debt row). Part 2: the free list's invariants (every free id held by no object, kept by the window's draw and the delete's push; the ranges disjoint and clear of the sentinel and the interrupt-node ids, each inside the machine's physical address space, `objIdRangesPlaced`), every range of one label (the labeling agreeing with the ranges on QEMU, RPi5 and the exerciser), and the window's id refusals (its own id, an occupied id, an interrupt node's, an idle thread's, the sentinel) proved unreachable and removed, the window's admission taking the invariant instead; the window keeps its address check, and the global `maxObjects` refusal until part 3; each carve keeps its own collision checks until part 6. Part 3: per-label exhaustion in place of the global `maxObjects` refusal, at the window, in a carve's admission and in `retypeFromUntyped`: the table's bound comes from a count over the ranges (the objects and the free ids together fit the table, `SystemState.idPoolsCounted`, a conjunct of the bookkeeping from which the object count bound is derived), the boot proving it from the placed ranges (`objIdRangesPlaced`, whose sum gives the boot VSpace root its id). Part 4: `retypeFromUntyped` retired as a standalone transition taking a caller's id, with no ABI change: its admission and writes kept as the carve's untyped stage (`untypedStageAdmitted`, `untypedStageWrites`, stated over a step by the `UntypedStage` relation), its non-interference constructor and kernel-operation variant removed, its theorems restated over the stage. Part 5: each carve's freshness a premise its proofs read off the window's refusal and the store's invariants (`carveIdFresh`, `SystemState.retypeReady`), threaded to the entry theorems through the arms' premise bundles, with its carry lemmas across the entry's register writes; the checks stay. Part 6: the per-carve collision checks and the admission premises they need removed, and `childIdCollision` and `childIdSelfOverwrite` removed with every consumer; their words 24 and 25 become retired holes in `retiredDiscriminants` like 11, 35, 37, 56 and 57, each with its `ofDiscriminant?_retired_*` theorem, the Rust side handling them as it handles the earlier holes, and no other word moves (the encode bound and the `payloadLengthOfWords` literals unchanged). Part 7: SX52 part 12's retype theorem restated with no child-id premise, each observable label's free list in the projection. Part 8: the fixtures, the pins and the image re-pin | Child ids drawn from the untyped's label's range; the retype's projection without a child-id premise | The traces, fixtures and decode suites without the child-id word |
| SX53.2 | **ASID pools (D84).** seL4's ASIDControl and ASIDPool capabilities, the VSpace root's ASID taken from a pool, the pools labelled as l4v's `pasASIDAbs` labels them; it does SX78.1. Ahead of the policy, whose ASID labels it supplies. Measured (2026-12-03): a carved VSpace root takes the least free ASID of a global scan (`freshAsid?`, `freshAsidFrom`, from 1 to `maxASID` = 2^16) inside `carveRequestOf?` and, per carve, `CarveRequest.asidAtW` and the window's `CarveRequest.windowAdmissible`; when none is free the retype is refused `.resourceExhausted`. The ASID is a field of the root (`VSpaceRoot.asid`, never unassigned) and the binding a global table (`SystemState.asidTable`, rebound by `storeObject` when a root is stored). The page and table maps read the root from the capability and check that `resolveAsidRoot` binds the root's ASID back to it, as seL4's `findVSpaceForASID` check does. No projection reads the ASID table, so the scan's answer, a cross-label channel (D84), is outside the view. `AsidManager.AsidPool`, a bump allocator with its own proofs, and `asidAllocateWithShootdown` are reached by no kernel path (compiled-reach pins). No capability target, object kind or syscall names an ASID pool; seL4's labels 53 and 54 are absent rows of the conformance table. Parts, in order (approved 2026-12-03, with the ruling D89; D88, approved with it, superseded at part 6): part 1 (v0.37.105), the model with no ABI change: `asidLowBits` = 9 and `asidHighBits` = 7 as seL4's AArch64, ASID 0 `ASID.invalid` (seL4's `asidInvalid`), the high table a state field of exactly `asidPoolCount` = 128 slots (a `Vector`, so its size is carried in its type), two capability targets naming no object (the ASID-control authority, and a pool named by its high slot, so a pool's label is its slot's and no object kind is added), and the boot's configured pools (`bootAsidPools`: each in range and, when any is configured, holding every boot root's ASID, which is never 0, a well-formedness conjunct the started boot carries into the table), with pool 0 holding the deployments' boot roots and the ASID-control and pool-0 capabilities in each deployment's root CNode (the exerciser's land with part 3, its first invocation); the invariant's pool-membership and ASID-0 conjuncts land with part 4, which stops the retype taking ASIDs from the global scan; part 2 (v0.37.106), the labels: the labeling context labels each high slot (`asidPoolLabelOf`, so every ASID carries its pool's label as `pasASIDAbs` labels it), the index-partitioned family splitting the table at its midpoint (`asidUpperSlotBase` = 64); a binding's slot ranges (`asidSlotRanges`) index-aligned with its id ranges and proved to carry their labels (`asidLabelsAgree`) and a twentieth well-formedness conjunct (`bootAsidSlotsLabelled`), both retired at part 6; both confined deployments' untrusted roots moved to pool 64 (ASID 32768), which the boot takes beside pool 0; and the projection showing each slot's taken flag only to an observer its label flows to (`projectAsidPools`), every existing transition's projection proof closing the new component.; part 3 (v0.37.107), `ARM_ASIDPool_Assign`: decode, Rust ABI, the transition with seLe4n's flow gate, its proofs; landed with an unassigned root at ASID 0, which the table never binds (`asidTableConsistent`'s ASID-0 and unnamed-root conjuncts, so no mapping or table install reaches it), the kernel's boot root moved to `globalVSpaceRoot`, the boot root gate refusing a root that holds a table and the root-server stage requiring a named address space; the QEMU assign steps wait for a pool capability in the root task's CSpace; part 4 (v0.37.108), the retype's VSpace root carved unassigned (`freshAsid?`, the window's ASID admission and its `.resourceExhausted` removed), the map, table map, `TCB_SetSpace` and the context switch reading an unassigned root as seL4 does (the map arms refuse it `invalidCapability` 1, `TCB_SetSpace` refuses it `.illegalState`, the context switch falls back to the global VSpace), the ASID storage made two-level as in seL4 (approved 2026-12-04: each pool slot holds its pool's fixed binding array, one word per low-ASID entry, the lookup reading the pool by the high bits and the entry by the low bits through one reader, `asidLookup`; the assign and the retire write and clear an entry in place, and the global `asidTable` Robin Hood table is retired with every name that named it), so the pool invariant (every bound ASID in a taken pool, ASID 0 bound to nothing) holds by the storage's shape (`AsidPoolTable.taken_of_lookup`, `lookup_invalid`) and `asidPoolsWellFormed` is not stated; the labels-agree invariant (`asidBindingsLabelled`: a binding's pool label is its root's label) established by the boot and kept by the assign through its gate; the retire's TLB invalidation and shootdown round posted only for a root that holds an ASID; each boot pool's array built on its own (`freshPool`), never a constant shared between pools; and the exerciser assigning each carved root, and a root into a pool its boot takes empty; part 5 (v0.37.109, split from part 4 on 2026-12-04; it adds only an invariant conjunct and a view component and turns on no transition), in order: the labels-agree invariant carried by every kernel entry as the queue-labels stage's fourth conjunct (`asidBindingsLabelled` beside `QueueLabelsStage`'s three, since the records stage carries no labelling context; its one consumer is this part's projection proofs, the hidden-root delete case), then each observable pool's bindings in the projection, every transition's projection proof closing it; part 6 (v0.37.110), `ARM_ASIDControl_MakePool`: decode, Rust ABI, the untyped stage carving the pool from a 4 KiB non-device untyped with no children, the pool capability a derivation child of the untyped's, the pool's array built through `AsidPoolTable.freshPool` (out of line, as the boot's pools are built at part 4's review, so no closed constant is shared between pools and the pool's first assign writes in place); landed with seL4's check order (the table's free slot, the untyped, its children, the destination) and seL4's pick, the table's first free slot (`asidControlPoolSlot`, global, as seL4's scan of `armKSASIDTable` is), the untyped's free index set to its size and no child record made, and the exerciser's ASID-control capability in root slot 57. By the owner's ruling (2026-12-05) the ASID-control capability is confined as seL4 confines it: it authorises every ASID (l4v's `acap_asid' ASIDControlCap = UNIV`) and Control runs only from a label to itself, so its holder's label is every pool slot's label (`asidControlConfined`, the ASID-control clause of `pasRefined`, SX53.7). This is a state predicate over capabilities, not a property of the policy, so no boot check or well-formedness conjunct states it (D86): the root task, the initialiser, holds the capability at boot (RPi5 root slot 17, `virt` slot 23, as seL4's boot ABI gives it `seL4_CapASIDControl`) and drops or confines it before hand-over; the exerciser, running as the initialiser, makes its pool and deletes the capability before the windows. MakePool's projection theorem takes `asidControlConfined` and a hidden holder as premises. Part 2's per-label slot ranges are retired with it (`PlatformConfig.asidSlotRanges`, `PlatformBinding.asidSlotRanges` and `asidLabelsAgree`, `asidSlotLabelsAgree`, `confinedAsidSlotRanges`, the twentieth well-formedness conjunct `bootAsidSlotsLabelled`, `bootRootAsidLabel_eq`), the pools keeping their per-slot labels (`asidPoolLabelOf`) and the assign its label gate (D89); in their place a twentieth well-formedness conjunct reads the boot's own bindings (`bootRootsAsidLabelled`: each boot address space's pool is paired, by the configuration's `bootAsidPoolLabels`, with an id of its own id range, the binding proving each pair's label, `bootAsidPoolLabelsAgree`), and the boot's labels-agree theorem (`bootFromPlatformCheckedStartedFor_asidBindingsLabelled`) reads it. The table-full refusal is one bit every label's MakePool reads, as in seL4; with the holder confined to a label that owns every slot, no other label reaches it; part 7 (v0.37.111; split into parts 7 to 10 on 2026-12-05 by the owner's ruling, so that no pool delete goes live before pool-capability finality is right), the stale-root model seL4's `deleteASIDPool` implies, with no pool delete wired in: `AsidManager.AsidPool` and `asidAllocateWithShootdown` retired; every path that unmaps or invalidates through a root's ASID gated on the table binding the ASID back to the root, as `findVSpaceForASID` is (the table map's `rootAsidLive` refusal, the detach's and the unmap's invalidation, and a root's final delete releasing its ASID only when the entry names the root, seL4's `deleteASID` check, `releasedAsid`); the ASID invariants restated over bound roots, since a stale root keeps its ASID after its pool is gone (`asidBindingsConsistent` without its completeness conjunct; `vspaceAsidRootsUnique` and `vspaceCrossAsidIsolation` facts of every state; `liveMappingsWitnessed` and the slot witnesses over bound roots), each restatement a D76 row; `ghostsKept` carrying the ASID pool table, from which the one binding relation (`asidBindingsSub`) is derived; and the stale-root fact proved over the bundle (`proofLayerInvariantBundle.staleRootUnusable`: a root its ASID does not name is installed for no thread, restored on no core, and no core caches a translation read from it); part 8 (v0.37.112; split again on 2026-12-05 into parts 8 to 11, the object and its storage first), pools as objects, as in seL4: MakePool carves a 4 KiB ASID pool object from the untyped at an id its label id pool gives (the retype's window), the object holds its slot and its binding array, the table maps a slot to the pool's object id as a word, `asidLookup` reads through the pool object (`asidPoolView`, the lookup's one reader), and the assign and a retired root's release write the entry in place in the pool object (`withAsidEntry`, `@[csimp]` fast forms); the boot makes its pool objects from the configuration's objects (`withBootAsidPools`, checked by `bootPoolsBound`), and `bootRootsAsidLabelled` compares a boot root's label with its pool object's; a pool's label is its object's (`asidPoolLabelOf` reads the object the table names), MakePool's projection theorem takes the retype's premises (the untyped hidden), and the projection shows an observable slot's pool id, the pool's bindings being seen through its object; the pool capability still names its slot, observable to every observer until part 9, and is non-retiring, since no delete path clears the table's slot; every heap-gate reading stays 0 apart from MakePool's carve, which counts the pool object's own cells, and a retype carve's capability store branches on the type outside the CNode rewrite (`CarveRequest.storeCapW`), so a carve allocates no cell beyond its object's; an interim limitation until SX53.4 part 1: the last pool capability's delete leaves the pool recorded under its untyped, so that untyped's memory cannot be recovered (its reset is refused `revocationRequired`), low-impact because only the ASID-control holder, confined to the trusted initialiser, can make a pool; SX53.4 part 1 closes it; for parts 8 and 9 only, the exerciser carves its pool from a dedicated boot untyped (`poolUntyped`, root slot 58) so that its other trips still reset their untyped, and SX53.4 part 1 removes it; part 9 (v0.37.113), the labels and the capability: the pool capability names the pool object (`CapTarget.asidPool` carries its id, as seL4's `capASIDPool`), and the assign reads the base from the object (`asidPoolBaseOf`, as `capASIDBase`), refusing a table slot that names another pool with `invalidCapability 0` (`asidPoolNamedAt`, seL4's `pool != capASIDPool`) after the empty-slot `failedLookup`; finality, the derivation tree's runs, `live`, the retire target and boot linking read it through `namedObject`, with no second finality key, and the capability is observable where its object is; the label gate is the two-way gate over the root's and the pool object's labels; the capability stays non-retiring through `retirableKind`, so finality is computed for it but no delete clears the slot until SX53.4 part 1; `asidControlConfined` has been stated over object labels since part 8, and the object labels make nothing in `asidBindingsLabelled` redundant, since its bindings' labels are what the label gate establishes, so neither is restated; the pool deletes, the fixtures and the pins moved to SX53.4 on 2026-12-06 (D90), behind SX53.3's bounded delete, so the row ends at part 9 | The pool invariant (every bound ASID lies in a taken high slot's pool, and ASID 0 is bound to no root), from part 4, structural in the two-level storage; every ASID labelled by its pool's label (`asidPoolsLabelled`), from the boot's check; Assign's and MakePool's preservation obligations (as SX74.1) and their projection theorems over their steps; the retype's root unassigned and the map arms' refusal of it | The conformance suite's rows 53 and 54 implemented; QEMU: Assign and MakePool, each with its success and its first refusal, and a carved root mapped only after Assign; Tier 3 anchors the pool table's lookup and refuses `freshAsid?`, `asidTable` and `asidPoolsWellFormed` |
| SX53.3 | **seL4's bounded delete (D90).** Every finalising delete records a bounded number of physical writes per unit of work, and the ledger they go to is provisioned once at boot, so no kernel entry grows it. Measured (2026-12-06, from the review of SX53.4 part 1): `PhysicalWriteLedger.empty` reserves 128 entries and `pushWords` grows the buffer past them (`roomFor`, `growZeros`), so a delete that records more allocates inside the entry; this predates the pool delete: a table's detach zeroed every table beneath it, and the revoke and zombie loops (`revokeFirstChildLoop`, `zombiePasses`, `zombieDescend`) run every unit in one call with no preemption point. Parts, in order: part 1 (v0.37.114), the one-table detach as seL4's `unmapPageTable`: the detach records the parent slot's store, the table's own page zero and the ASID invalidation, at most three writes (`detachWrites_length_le`), and a table beneath keeps its install record, which the table map refuses (`invalidCapability 0`, seL4's `capPTIsMapped`, answered in place by the routed arm, `pageTableMapRecordedAt`) until that table's own unmap, finding the record stale, zeroes its page and clears it (`pageTableMap_of_recorded`, `pageTableUnmap_of_stale`); measured after it (2026-12-06): the compiled detach still erases every translation and epoch beneath the table (`rootEraseTranslationsBeneath`, `rootEraseEpochsBeneath`, each turn a scan of the root's slot array from 0, `slotBeneathFrom`) and hands back every removed slot cell (`handRootSpareCells`), so it records a bounded number of writes but runs unbounded in time, where seL4's `unmapPageTable` is O(1); part 2 (v0.37.116), seL4's preemption points (D91, D92, D94–D99): the revoke, the zombie delete and `TCB_SetSpace`'s delete of the old CSpace root run as one tail-recursive loop (`deleteLoopK`: the revoke's children, each child's zombie passes, each pass's descent), written with its exits as continuations, so the loop alone decides whether a run ends at its goal or at a preemption point (`deleteLoop` is the state it leaves and `deleteLoopStops` the stop bit, both the loop at fixed exits, joined by `deleteLoopK_eq`), and it is the specification the dispatch arms call; a unit is one revoke child's delete or one leaf's delete or finalisation in a pass, counted by the loop itself from 0 at each call, and once the count reaches 100 (seL4's `CONFIG_MAX_NUM_WORK_UNITS_PER_PREEMPTION`), or the next unit could overrun the per-syscall ledger (its entries plus 512 past its capacity), the call stops with the deletes so far committed; `TCB_SetSpace` runs the old root's delete first, as seL4's `ThreadControl` runs `cteDelete`, and its checks and slot sets only once the old root names nothing holding a capability, so a restarted call finds the old root emptier and carries on; a stopped arm answers the internal code `preempted` with its committed state (a `KernelError` constructor marked internal, which no frame encodes, proved at the seam), and the seam answers it with the outcome `.restarts` (tag 4: no frame, the trapped registers kept, ELR moved back to the `SVC`), so the thread re-issues the syscall (seL4's `Restart`, which seLe4n cannot use as the signal until SX60 makes `Running` real); the internal codes reach the seam only through the loop's exits, which a Tier 1 check reads off the code (`InternalCodeConfinement`, D95); a stuck run answers the `illegalState` frame on every syscall (D96); the loop answers `IllegalState` where its next unit is not admitted and a restart would not progress, an answer proved unreachable on invariant states and pinned by a negative test on a broken state; QEMU: a revoke and a zombie delete of more than 100 units, completing across restarts with the caller's registers intact; the old composition (`revokeFirstChildLoop`, `zombiePasses`, `zombieDescend`, `zombieDeleteAt`) and its measure are deleted, their facts restated over the loop and the census entries moved (D97), with every call site moved to the loop (the delete, revoke, IRQ handler clear and `TCB_SetSpace` arms, and the IRQ handler bind over a final notification capability); the loop has no fuel (every move runs a unit or goes to a lower phase, so its count bounds it); progress: a preempted run commits at least one unit, and the measure of occupied slots and unfinalised threads strictly decreases, so restarts end (D98); the loop's exits are pushed onto the report word and popped in the arm, so a delete allocates nothing, and a preemption point whose unit reached the goal answers that the run finished (D99); WS-UC's UC6 to UC10 follow SX53.3, before the authority-policy proofs (D100); part 3, the O(1) detach (D93, D101; the owner's decision, 2026-12-06, after part 2 merges; re-measured and re-ordered 2026-12-06): each page table and each address space's top level holds its own 512 entries, as in seL4, in sub-parts, each consuming only the ones before it: 3.1 (v0.37.117) storage, the epoch bound, the entry primitives and table distinctness: one interleaved array per table and for the root's top level (`TableEntries`, SeLe4n/Model/TableEntries.lean:32; `VSpaceRoot.topEntries`, SeLe4n/Model/Object/Structures.lean:237; `PageTableObject.entries`, :875), 16 bytes an entry, the descriptor word then the epoch at a leaf entry or the child table's object at a table entry, built only at the carve and the boot (`TableEntries.fresh`, SeLe4n/Model/TableEntries.lean:74) and never shared; the carve charges the array's real heap run, three pages, from one function mirroring the HAL's rounding (`kernelHeapCellBytes`, SeLe4n/Kernel/Lifecycle/Operations/ScrubAndUntyped.lean:1057, `tableEntriesHeapBytes` :1070, mirroring rust/sele4n-hal/src/lean_heap.rs:846), and the heap gate's carve pins move with it (scripts/qemu_exerciser_lib.sh:302); a map whose frame's epoch counter would reach 2^64 is refused with `resourceExhausted` after every seL4 check and before any write (`mapEpochRoomFor`, SeLe4n/Kernel/Architecture/PageTeardown.lean:122, in `tagFrameMapping` :155, the remap's refusals SeLe4n/Kernel/API.lean:4801 and the in-place admission SeLe4n/Kernel/VSpacePerform.lean:322), with every stored epoch below 2^64 (`tagFrameMapping_epoch_lt`, PageTeardown.lean:239) and a stale record's epoch never equal to a later one as a word (`tagFrameMapping_word_fresh`, :253); an entry's two words written in place and read (`TableEntries.writeEntry`, TableEntries.lean:175, `entryIs_writeEntry_ne` :201); and seL4's `unique_table_refs` with `valid_vs_lookup`, over the table's install record (`tableRefsRecorded`, SeLe4n/Kernel/Architecture/TableReferences.lean:39, `tableRefsRecorded.unique` :46), kept by `pageTableMap` (:94), `pageTableUnmap` (:188) and frame steps; 3.2 mappings covered: every mapping of an address space with a table page has its walk complete (`VSpaceRoot.walkComplete`: its level-1 to level-3 slots are present; the kernel's own boot root, with no table page, takes no table and no user map), so a table install, which installs only at a missing level (`missingLevel?`), never covers a mapping; kept by the map (its readiness check, `asidTranslationReady`), the unmap, `pageTableMap`, `pageTableUnmap` and the finalisation's detach (both erase the mappings beneath, `withoutSubtree`), the retype and delete of a table or root, and the boot builders, proved: the root server's stage already installs the three tables covering its buffer (`rootServerVSpace`, `installRootServer`, SeLe4n/Platform/Boot/RootServer.lean), as seL4's `create_it_pt_cap` does, and a configured user root maps nothing (`bootSafeUserVSpaceRootCheck`); with it `tableRefsRecorded`'s remaining obligations: kept by the finalisation's detach (`detachedRoot`, `rootDetachSplitLoop`, SeLe4n/Kernel/Capability/FrameFinalise.lean), by the retype and delete of a table or root, and by the boot builders; the fixtures (`fixtureMappableRoot`, SeLe4n/Testing/StateBuilder.lean) install real tables through the same builders, no fixture-only path; consumes 3.1's distinctness (landed `v0.37.118`: `MappingCoverageLifecycle.lean` proves the carve, the finalising deletes, the revoke and zombie loops, the live unmap and the remap keep both facts; `RootServerCoverage.lean` proves the root server's stage keeps both; the delete's case needed the retire to follow seL4's `finaliseCap`, each capability retiring only the kind it names (`slotRetireTarget_kind`, `slotRetireTarget_pageTable`), so a page table is retired only through its own capability, after its detach; the fixtures take `rootServerTable` objects; the composition over the whole boot pipeline, `bootFromPlatform` through `linkBootCapabilities`, is stated per stage only); 3.3 the table links agree (re-ordered 2026-12-07 by the session lead): every address space's top level and every installed table hold, at each slot the root's table links name, the child table's descriptor and object, and every other table entry is invalid; every table installed nowhere has every entry invalid (`tableEntriesAgree`, `VSpaceRoot.entriesAgree`, `clearTablesInvalid`, SeLe4n/Kernel/Architecture/TableEntryAgreement.lean); it is not a whole-kernel invariant: this part proves it kept by exactly three transitions, the table install (`pageTableMap_preserves_tableEntriesAgree`), the table unmap and the finalisation's table detach (`detachPageTablesState_preserves_tableEntriesAgree`, SeLe4n/Kernel/TableEntryDetach.lean); the table install and the table unmap write the parent entry in place (`writeSlotEntry`, `writeSlotEntryState`, `@[csimp]`), and so does the detach, spec and compiled (`detachPageTables`, `detachTableAt`): one parent entry cleared per detached table, the orphan's own entries and record left stale, as seL4's `finaliseCap` clears nothing in a table it detaches (the ledger's page zero, `tablePageZero?`, is a seLe4n hardening beyond it); the finalisation's frame becomes a write of roots and page-table entries (`vspaceObjectOnlyWrite`), every consumer moved to it; the clear-record facts: the table install installs only a table installed nowhere, so a stale orphan is never installed again (`pageTableMap_refuses_recorded`, `pageTableMap_installs_clear`), the finalisation keeps every table's record (`finaliseDestroyedCapabilities_keepsRecords`), and a carve builds every table clear (`CarveRequest.object_pageTable_clear`); the label invariant: every table an address space holds carries the address space's label (`tableLabelsFollowRoots`, SeLe4n/Kernel/InformationFlow/Policy.lean), the page-table clause of `pasRefined` in the shape of `asidControlConfined` (D81, D86): a state predicate whose preservation by the transitions that create or move a capability is SX53.7's obligation, kept by every step whose roots only lose tables (`tableLabelsFollowRoots.of_vspaceRootsShrink`) and by the table install of a table and a root of one label (`pageTableMap_preserves_tableLabelsFollowRoots`), and taken as a premise by the projection theorems of the table install, the table unmap and the finalising delete, whose detach now writes a table the root holds; consumes 3.1's primitives and distinctness and 3.2's coverage (an install covers no mapping, so a fresh table's invalid entries agree); its second half (v0.37.120): the agreement kept by the frame map, the unmap, the remap and the epoch tag (`vspaceMapPage`, `vspaceUnmapPage`, `tagFrameMapping`, `vspaceMapFromFrameCap`, `vspaceUnmapPageWithShootdownAndIcacheBroadcast`, `vspaceMapOrRemapFromFrameCap`, each a step keeping every table link, `tableLinksKept`, SeLe4n/Kernel/TableEntryLifecycle.lean), by the teardown's unmap pass (`unmapLivePagesState`), by the retype (`untypedRetypeObject_preserves_tableEntriesAgree`, `untypedRetypeFromCap_preserves_tableEntriesAgree`: the child at a fresh id is a clear table or a root with no slot and fresh top entries), by the finalising delete and its zombie and revoke loops (`finaliseDestroyedCapabilities_preserves_tableEntriesAgree`, `retireFinalisedObject_preserves_tableEntriesAgree`, `cspaceDeleteSlotFinalising_preserves_tableEntriesAgree`, `cspaceDeleteSlotZombie_preserves_tableEntriesAgree`, `cspaceRevokeCdtFinalising_preserves_tableEntriesAgree`: a page table is retired only where no slot names it, `finaliseDestroyedCapabilities_retireUnnamed`, and a retired root takes its slots with it), and by the root-server stage, whose builders write their tables' entries (`rootServerTableLinks`, `rootServerTable`, the fixtures' `fixtureMappableRoot` built through them; `installRootServer_preserves_tableEntriesAgree`, SeLe4n/Platform/Boot/BootTableCoverage.lean); still not a whole-kernel invariant: the other boot stages are 3.4's; consumes the first half; 3.4 (`v0.37.121`) the boot pipeline (cut from 3.3 on 2026-12-07 with the owner's approval): two boot checks, the configured user roots' top entries all invalid (`bootSafeUserVSpaceRootCheck`) and the kernel's boot root holding no table page (`bootSafeVSpaceRootCheck`, `VSpaceRootWellFormed`), each a refusal of trusted platform configuration of the same kind as the checks beside it, not an ABI change; the deployment proofs (the QEMU and RPi5 deployments and exercisers, the simulation contract) restructured through fresh-entries lemmas (a root built with fresh top entries passes both readers) before their `decide`, since the kernel cannot evaluate a table's 8 KiB array (`native_decide` is not used); `mappingsCovered`, `tableRefsRecorded` and `tableEntriesAgree` over the whole checked boot, `bootFromPlatform` through `linkBootCapabilities` (the configured objects, the boot root, the idle threads, the starts, the interrupt nodes, the root-server stage and the linking); and `vspaceRootReferencesReservedIdleSlot` (SeLe4n/Platform/Boot.lean) reading the `tables` slots and every entry's object word; landed at `v0.37.121`: the user root's check reads its entries in place (`TableEntries.allInvalid`, SeLe4n/Model/TableEntriesRead.lean) and the kernel root's eighth conjunct is `VSpaceRootNoTablePage`; the deployments rewrite each configured root through `bootSafeObjectCheck_vspaceRoot_of_freshTop` and `bootObjectReferencesReservedIdleSlot_vspaceRoot_of_freshTop` before `decide`; no table exists before the root-server stage (`tablesAbsent`, `bootFromPlatformChecked_tablesAbsent`), and the started stage meets the three facts (`bootFromPlatformCheckedStartedFor_mappingsCovered`, `bootFromPlatformCheckedStartedFor_tableRefsRecorded`, `bootFromPlatformCheckedStartedFor_tableEntriesAgree`, SeLe4n/Platform/Boot/BootPipelineTables.lean); still not a whole-kernel invariant; consumes 3.3; 3.5 the leaf entries (measured 2026-12-07 and cut in three with the owner's approval, the second cut again in two on 2026-12-07: every frame step stores the root alone, `vspaceMapPage` SeLe4n/Kernel/Architecture/VSpace.lean:175, `vspaceUnmapPage` :235, `tagFrameMapping` SeLe4n/Kernel/Architecture/PageTeardown.lean:153, the teardown's `unmapPageState` :338, and the compiled `vspaceMapPerformAt` SeLe4n/Kernel/VSpacePerform.lean:282 and `vspaceUnmapPerformAt` SeLe4n/Kernel/Architecture/VSpaceUnmapPerform.lean:184, so the leaf write adds a second object to each; their frames conclude a root-only write, `vspaceRootOnlyWrite` (PageTeardown.lean:480), which consumers read; and the map's and unmap's footprints, `lockSet_vspaceMap` and `lockSet_vspaceUnmap` (SeLe4n/Kernel/Concurrency/Locks/LockSetTransitions.lean:1512, :1532), hold no lock on the leaf table): 3.5.1 the frames and the lock: the map's and the unmap's footprints take for write the lock of the leaf table, the table the root's level-3 slot names for the address (`leafTableAt?`), resolved before the arm writes; the map's arm refuses, before any write, a root with no leaf table for the address, as it does today (`asidTranslationReady`), and the footprint is proved to cover every object the leaf write will touch (the root, the leaf table, the frame and the frame capability's CNode), the remap's unmap keeping the leaf table it resolves; every consumer that reads a root-only write off a frame step reads the address-translation-only write (`vspaceObjectOnlyWrite`) instead, and the root-only readers it retires are deleted; consumes 3.4; landed at `v0.37.122`: `leafTableAt?` (SeLe4n/Kernel/Architecture/VSpace.lean), the leaf table's `pageLock` in `lockSet_vspaceMap` (write) and in `lockSet_vspaceUnmap` (write, when one resolves), the coverage theorems in SeLe4n/Kernel/LeafTableFootprint.lean (`vspaceMapFromFrameCap_footprint_covers`, `vspaceMapOrRemapFromFrameCap_footprint_covers`, `vspaceUnmapPage_footprint_covers`, `vspaceMapFromFrameCap_refuses_without_leafTable`), and the root-only readers moved to `vspaceObjectOnlyWrite` (`savedRegsKept.of_vspaceObjectOnlyWrite`, `RecordsStage.of_vspaceObjectOnlyWrite`, `vspaceObjectOnlyWrite_keepsSlotsAndFrames`, `vspaceObjectOnlyWrite.eq_of_not_translation'`); 3.5.2 the leaf writes (cut from the leaf clause on 2026-12-07 with the owner's approval: about 37 proofs unfold the map or the unmap, 33 non-interference theorems name a frame step, and the clause re-proves every transition 3.3 and 3.4 covered; the map and the unmap land together, since the teardown's compiled unmap is the unmap's own, `unmapPageState_eq_inPlace` SeLe4n/Kernel/Architecture/PageTeardown.lean:387, and the remap is the unmap then the map, `vspaceMapOrRemapFromFrameCap_cases`, so the model never holds a stale descriptor): the map writes the leaf entry (the descriptor word, 0) and the unmap the invalid entry (0, 0), as seL4's `storePTE` stores the PTE and `InvalidPTE`, in place with no allocation, spec and compiled (`vspaceMapPerformAt`, `vspaceUnmapPerformAt`, the teardown's `@[csimp]` form), and through them the frame capability's map, the shootdown unmap, the remap and the teardown's unmap (`unmapPageState`, `unmapLivePagesState`); the root-server stage writes the buffer's leaf entry (`rootServerTable` at level 3, SeLe4n/Platform/Boot/RootServer.lean:83), as seL4's `map_it_frame_cap` stores the buffer's PTE; every frame step concludes an address-translation-only write (`vspaceObjectOnlyWrite`) and the root-only write (`vspaceRootOnlyWrite`) is retired; the agreement's existing clauses kept over the new writes; the table unmap and the detach as above; the non-interference theorems restated over the new writes, the leaf table's unobservability from `tableLabelsFollowRoots`, each restatement a D76 row; consumes 3.5.1; landed at `v0.37.123`: `storeThenWriteEntry` (SeLe4n/Kernel/Architecture/TableEntryWrite.lean) under `vspaceMapPage` and `vspaceUnmapPage`, the compiled `vspaceMapStepAt` and `vspaceUnmapPerformAt` writing the same entry, `rootServerTable`'s buffer entry, `tableEntriesAgree_writeSlotEntry_leaf` and `tableFactsKept` (SeLe4n/Kernel/TableEntryLifecycle.lean), and the frame steps' projection theorems given `tableLabelsFollowRoots`; 3.5.3 the leaf clause: the agreement extends to the leaves (a mapped entry's descriptor word is the translation's descriptor, an entry the root maps nothing at is (0, 0)), re-proved over every transition 3.3 and 3.4 proved the agreement over; consumes 3.5.2; landed at `v0.37.124`: `tableEntriesAgree` is the link clause (`tableLinkEntriesAgree`, the agreement 3.3 and 3.4 proved, renamed) and the leaf clause (`leafEntriesAgree`, `VSpaceRoot.leavesAgree`, SeLe4n/Kernel/Architecture/TableEntryAgreement.lean), stated over the level-3 tables a root holds (a table one of its slots names), for a root with a table page: every translation is page aligned, and the entry at index `j` of the slot at index `i` holds `mappingDescriptorWord` of the page `i * 512 + j` and a zero second word, so (0, 0) where nothing is mapped; a stale orphan is left to the clear-record facts, and a live root's translations beneath a detached table, kept until the teardown's unmap pass, are read by no slot it keeps; kept by the table install (`pageTableMap_preserves_leafEntriesAgree`, given `mappingsCovered`), the table unmap (`pageTableUnmap_preserves_leafEntriesAgree`) and the detach (`detachStep_preserves_leafEntriesAgree`, SeLe4n/Kernel/TableEntryDetach.lean), given each root's well-formed translation table, the frame steps through the root store then leaf write (`leafEntriesAgree_storeRootThenLeaf`, `tableFactsKept_storeRootThenLeaf`, SeLe4n/Kernel/TableEntryLifecycle.lean), the retype (a carved root maps nothing), the finalising delete and its loops, the root-server stage (`rootServerVSpace_leavesAgree`, its buffer aligned by `rootServerVAddrPlaced`, `rootServerBufferAligned_of_wellFormed`, SeLe4n/Platform/Boot/BootTableCoverage.lean) and the whole checked boot (`bootFromPlatformCheckedStartedFor_tableEntriesAgree`); 3.5.4 the epoch word: the tag writes the leaf entry's epoch word in place, spec and compiled, the agreement's leaf clause takes the epoch, and the tag's non-interference theorems are restated, each a D76 row; consumes 3.5.3; landed at `v0.37.125`: `tagFrameMapping` stores the root with the epoch, then writes the leaf entry (`storeThenWriteEntry`, the descriptor and `f.mapEpoch.toUInt64`), then the frame; the compiled map writes the same words in place (`vspaceMapPerformAt`, `rootDescriptorWordOf`, joined by `tagFrameMapping_eq_inSlot`); the leaf clause (`VSpaceRoot.leavesAgree`) adds that every recorded epoch is a translation's (needed because the map keeps the epoch table, only the unmap erasing an epoch with its translation) and that the second word is `mappingEpochWord`, zero where no epoch is recorded; the tag keeps the clause at a root that maps the address (`tagFrameMapping_tableFactsKept`, `asidRootMaps`); `tagFrameMapping_preserves_projection` takes `tableLabelsFollowRoots`, supplied after the map by `vspaceMapPageCheckedWithShootdownFromStatePerCore_preserves_tableLabelsFollowRoots`; 3.6 seL4's refusal of a map with no leaf table: the live `.vspaceMap` arm already refuses it, as `.translationFault` (`asidTranslationReady`, SeLe4n/Kernel/API.lean); it becomes `seL4_FailedLookup` with the missing-capability lookup fault and the bits left, as `decodeARMFrameInvocation` reports `lookupPTSlot`'s failure, the reply words checked against seL4's ABI; the suites install tables first; consumes 3.5.4's leaf writes and 3.2's coverage; landed at `v0.37.126`: the live map's refusal (`asidWalkRefused`, SeLe4n/Kernel/Architecture/VSpace.lean) and the remap's (`mapWalkRefused`, in `vspaceRemapRefusal`, SeLe4n/Kernel/API.lean), each branch a constant result (the heap gate's `vspace-map-no-leaf-table` reads 0), answer `.failedLookup false (.missingCapability bits)`, `bits` the walk's (`VSpaceRoot.walkBitsLeft`, SeLe4n/Model/Object/Structures.lean: 39, 30 or 21 where the level-1, level-2 or leaf table is missing, 12 exactly where the walk is complete, `walkBitsLeft_eq_pageBits_iff`); the frame `x2` 0, `x3` 2, `x4` the bits, length 3 (`mapWalkRefusal_errorFrame`), pinned in `tests/fixtures/syscall_return_abi.expected`; the label stays `errorLabelBase` plus the discriminant until SX73; the suites already installed their tables through the live arm or the root-server builders, so only the expected refusals changed; 3.7 the fixed ledger (formerly part 4, run before the walk by the owner's decision of 2026-12-07, "Ledger first"): `PhysicalWriteLedger.fresh` makes its one allocation at boot (1024 entries), `roomFor` and `growZeros` leave the runtime path, `pushWords` takes a room proof, each delete arm's per-unit bound (512 for the pool delete to come; the detach at most three, `detachWrites_length_le`) is a theorem of the kernel guarantee census, the delete loop's preemption check (part 2: stop when the next unit could overrun the ledger) reads the fixed capacity, and the heap gate covers the detach and the restart, each reading 0; measured 2026-12-07: the ledger is a word buffer whose record carries its decoding and its room (`PhysicalWriteLedger`, SeLe4n/Kernel/Architecture/PhysicalWrite.lean:282), made with 128 entries (`ledgerInitialEntries` :194, `empty` :295) and grown by `pushWords` (:379) through `roomFor` (:307) and `growZeros` (:234); the boot gives the installed state its own copy (`PhysicalWriteLedger.fresh`, SeLe4n/Model/State.lean:1960, through `withFreshPhysicalWrites` :1977, SeLe4n/Platform/FFI.lean:1077); the buffer is kept across syscalls, each seam marking it drained (`clearPhysicalWrites`, SeLe4n/Kernel/Architecture/HardwareTables.lean:223) so the next write starts it over (`baseCount`), and the HAL is handed each entry's three words in turn (`completePhysicalWrites`, `ffiApplyPhysicalWrite`, FFI.lean:1252, :1265), never the buffer; the delete loop plans against a capacity of its own (`deleteLedgerCapacity`, SeLe4n/Kernel/Capability/FrameFinalise.lean:2393, read by `deletePreemptAfter` :2417); `pushWords` is reached through `recordPhysicalWriteWords` (State.lean:2069) and `recordPhysicalWrites` (HardwareTables.lean:195) from about 35 compiled record sites in every arm that owes a write (the frame map and unmap, the table install, unmap and detach, the finalising delete, the carve's scrubs, the IPC overflow words and unwrapped badges, the error overflow word, the interrupt mask, the root-server stage), so a room proof at `pushWords` needs a write bound for every arm, not only the delete's; consumes part 2's loop; cut on 2026-12-07 with the owner's approval, in order, each consuming only the ones before it: 3.7.1 the capacity at boot: one owner, `ledgerCapacity` = 1024, which the delete loop's check reads (its own `deleteLedgerCapacity` retired), `empty` and the boot's copy (`fresh`) provisioned with it, and a write below it stored where the buffer lies; the heap gate drives the largest single unit a delete runs, a level-1 table's final delete with its subtree installed and a page live beneath (the detach's three writes and the page's unmap), reading 0; landed at `v0.37.127`: `ledgerCapacity`, `ledgerCapacityBytes`, `empty_bytes_size`, `size_fresh`, `size_pushWords_of_room` (SeLe4n/Kernel/Architecture/PhysicalWrite.lean, SeLe4n/Model/State.lean), `deletePreemptAfter` reading it and `deletePreemptAfter_false_room` (the unit the loop goes on to has the margin's room), and the QEMU steps `populated-table-delete-1` and the deletes after it; that step first read 42 allocations (133 with four pages beneath, `four-pages-table-delete-1`), as the compiled finalisation ran the specification whenever a page lay beneath the table, and is fixed in the same version: the pages beneath are unmapped in place after the detach, read off the root one at a time (`unmapBeneathLoop`, equal to the specification's `mappingsBeneathFrom` order by `unmapBeneathLoop_eq`), inside the loop's one unit for the capability, and every TLB shootdown round of an entry is posted over pools provisioned at boot to fixed sizes, each cell returned to its own pool and none pushed past its size (`pageRoundTargetOver`, `postedOpsOver`, `routeCells`, `routeOpsCells`, `pushCellCapped_length_le`), so the one-page, four-page and eighteen-page table deletes and a revoke over three mapped copies each read 0; the two table scenarios carve in the reverse of their delete order, so the id pool is left as found; measured at it: a unit's whole write bound reads the finalisers (`finaliseFinalObject`: `cancelAllIpc`, `cancelAllSignals`, `finaliseThread`, `finaliseSchedContext`, `finaliseReply`; `retireFinalObject`, `retireIrqNode`) and the teardown's unmap pass beneath a detached table (`orphanedTableMappings`, whose pages record no write once the detach has removed their tables, which is to be proved), none of which has a ledger frame lemma today, so the per-unit bound (at most `deleteUnitLedgerMargin`) moves to 3.7.9 with the other arms' bounds, which need the same lemmas; 3.7.2 the refusal fallback (the owner's decision, 2026-12-07): every compiled arm answers its refusals with constant results proved equal to the specification's, never by falling back to the specification's arm, which allocates; audited 2026-12-07, about eleven arms still run the specification on a refusal (through `dispatchInvocationBy`, `dispatchCopyBy`, `dispatchMintBy`, SeLe4n/Kernel/RefusalCarryingInvocation.lean); a Tier 1 check reads the compiled arms' code and refuses any reference to those three, and the QEMU heap gate drives each refusal, reading 0; consumes 3.7.1; landed at v0.37.128, the arms reading each refusal in place (SeLe4n/Kernel/RefusalReads/), the Tier 1 check `SeLe4n.Testing.SpecificationDispatchUnreached`, and one held-to-0 heap scenario per refusal kind; an arm whose writes would not land in place (a resize-due state) still runs its own operation's specification, a few named sites that 3.7.3 closes; 3.7.3 exactness (the owner's decisions "Staged" and "Retarget, exact in 3.7.3", 2026-12-08): the refusal readers made exact, as seL4's decode/invoke split leaves no invoke that fails: an insert at a key the table holds rewrites it in its slot at any load and never resizes (`RHTable.resizeDue`), so each arm's in-place condition holds wherever its refusal reader finds no refusal, and the 11 sites whose fallback still ran the operation's specification (the IRQ handler's notification bind, the thread's notification bind and unbind, the CNode move, the fresh frame map and the remap, the table map and unmap, MakePool, the scheduling-context configure and the service register) answer that state with a constant result proved unreachable; the IRQ handler's notification bind refuses with `illegalState` the three states seL4's `irq_node` invariant excludes (the capability in the node, an unaddressable node slot, a node slot holding anything but a notification capability or nothing), and the remap refuses a root whose table holds the address in more than one slot, pointing to the well-formedness lemma; the fallbacks' state-hold pins are deleted; consumes 3.7.2; 3.7.4 the direct-indexed object store, with the hash table removed (the owner's decisions, 2026-12-09: the store indexed by id, widened the same day to "remove the hash table code entirely to reduce the kernel size", and run right after 3.7.3): the part's goal is that every `RHTable` and `RHSet` use but the per-root `mappings` and `mappingEpochs` is deleted, and no later part, 3.8 among them, adds one; those two maps are the table's last use, and SeLe4n/Kernel/RobinHood/ dies at 3.8 with them. Its measurement step, before any work starts, enumerates every remaining use; the inventory today: (1) the object store (`SystemState.objects : RHTable ObjId KernelObject`, SeLe4n/Model/State.lean:1353) becomes an array indexed by object id over the per-label id ranges, so a hit and a miss are each one load, with no resize and no load-factor reserve; (2) the run queue's per-thread links: measured (2026-12-09), the compiled kernel already keeps them in the TCB (`TCB.runPrevCode`, …, SeLe4n/Model/Object/Types.lean:2178-2190), and `RunQueue.links` (SeLe4n/Kernel/Scheduler/RunQueue.lean:227) lives only in the ghost queue (`SchedulerState.runQueue : Erased …`), so the item is the ghost links' swap from the table to a function; (3) the interface registry (`SystemState.interfaceRegistry`, SeLe4n/Model/State.lean:1373) becomes an array sorted by interface id, filled at boot, at most `maxInterfaces` = 64 entries (a boot check), read by binary search (the owner's decision, 2026-12-09; the caller names the interface id, so a dense registration index would change the ABI); (4) the per-root `mappings` and `mappingEpochs` (SeLe4n/Model/Object/Structures.lean:200, :222) are not touched: they are the flat maps 3.8 retires, and porting them only for 3.8 to delete them is double work, so they are the table's last use and SeLe4n/Kernel/RobinHood/ dies at 3.8 with them; (5) the ghost tables move to the plain functional maps the proofs need: `LifecycleMetadata.objectTypesGhost` (SeLe4n/Model/State.lean:1188), `UniqueSlotMap`'s table (SeLe4n/Model/Object/UniqueSlotMap.lean:45) and `RHSet` (SeLe4n/Kernel/RobinHood/Set.lean:26); `FrozenMap.indexMap` (SeLe4n/Model/FrozenState.lean:82) is measured (2026-12-09) not a ghost but the executable index `FrozenMap.get?` and `set` read, so it becomes an executable index of its own (a key array sorted for binary search). The object ids become dense (the owner's decision, 2026-12-09: object ids are kernel-internal, so no user observes their numbering): each label's range and the fixed boot ids (the sentinel, the boot address space, the idle threads, the interrupt nodes) are laid out contiguously from 0 below `maxObjects`, so an id is the store's array index with no translation; and `invExt` keeps its name as the store's well-formedness predicate, redefined over the interface, with one D76 row recording that every theorem naming it keeps its statement text and that it means store well-formedness under both representations. The cut, one PR per part, in order: 3.7.4.1 the ghost run-queue links; 3.7.4.2 the interface registry's sorted array; 3.7.4.3 the proof-only object-index set and object-type map; 3.7.4.4 the CNode's whole-map reads from its slot array (the slot capability list, the slot folds, the boot CNode check, the slot-count bound) and the frozen CNode's radix tree taken as the slot array, `buildCNodeRadix` and its configuration deleted; 3.7.4.5 the CNode slot map's ghost table (`UniqueSlotMap`) read from the slot array, the wrapper and the table's `filter` deleted, and the uniqueness predicate `slotsUnique` restated as the bound the slot array gives (every occupied slot within it) (landed `v0.37.135`); 3.7.4.6 `FrozenMap`'s executable index, the keys held in an array sorted by an injective word beside the values and found by the binary search the interface registry compiles (`SeLe4n.lowerBoundIndex`), an absent key inserted where the search stops (landed `v0.37.136`); 3.7.4.7 the object-store interface over the table (landed `v0.37.137`: `SystemState.objects : ObjectStore`, its lemmas the lookup after a write to the same id and to a different id and the write's well-formedness, the type naming no operation of its own until the swap so that unported proofs keep the table's rewrite lemmas); 3.7.4.8 to 3.7.4.11 the proofs ported onto it, one directory slice each: 3.7.4.8 `Model/` and `Platform/Boot` (landed `v0.37.138`: lookups after writes read through `ObjectStore.getElem?_insert_self` and `getElem?_insert_ne` in bracket form with no detour through the table's `get?`, the interface gaining `invExtK_insert`, `modify_of_getElem?` and `invExt_mapValueAt`, the empty stores stated once by `SystemState.bootEmpty_objects_getElem?` and `default_objects_getElem?`, the IPC copy `default_objects_getElem_none` deleted), 3.7.4.9 `Kernel/Capability` and `Kernel/Lifecycle` (landed `v0.37.139`: the interface gaining `getElem?_insert`, `getElem?_mapValueAt` and `getElem?_erase_self`), 3.7.4.10 `Kernel/IPC` (landed `v0.37.140`, no interface lemma added), 3.7.4.11 the rest of `Kernel/` (landed `v0.37.141`, no interface lemma added); the table's own mechanics (size and capacity, `toList` and `ofList`, the erase's load premise, `findsKey`, the `mapValueAt` algebra, `fold`) stay on the table until the swap replaces or deletes them; 3.7.4.12 the dense id layout and its coverage proofs, still over the table (landed `v0.37.142`: lower range `[2, 0x7002)`, idle threads `[0x7002, 0x7006)`, interrupt nodes `[0x7006, 0x7146)`, upper range `[0x7200, 0xE200)`; `objIdRangesPlaced` refuses a range ending past `maxObjects` and `idPoolsPlaced.dense` carries the bound, so every id a retype draws indexes the store; the bound on every stored id of a deployed boot, which the array needs for its writes, is proved with the swap); 3.7.4.13 the array swapped in (landed `v0.37.143`: `ObjectStore` one cell per id, an insert past its capacity growing it to `max (2·capacity) (id+1)` cells and charged so (`storeInsertGrowHeapBytes`, `storeWindowGrowHeapBytes`); every object-index id below `maxObjects` (`SystemState.objectIndexBounded` in `bookkeepingAgrees`, the boot's `bootObjIdsIndexed`, the drawn ids' `idPoolsPlaced.windowObjId_lt`); the table's object-store operations and 72 table lemmas deleted, the one claim among them and the two retype heap claims restated over the store (`ObjectStore.modifyInPlace_capacity`, `storeInsertGrowHeapBytes_objects_eq_zero`, `storeInsertGrowHeapBytes_le_window`), the deletion audit table in the PR; the state-hold gate re-pinned at 4,074 holds by the owner's choice, 3.7.8 shrinking it below 3,794). The order of work: after the measurement, the first step puts a small object-store interface in front of every caller (a lookup, and lemmas for a lookup after a write to the same id and to a different id); the proofs are ported onto that interface; the array is swapped in underneath it as the last step. The dual queue, the flow gates and the service registry keep their meaning unchanged, and the run queue's links stay the intrusive TCB fields they already are. `RHTable`'s own lemmas are helpers and go with the table; every kernel-guarantee theorem whose statement mentions a table is restated over the structure that replaces it, with a D76 row each, and none is deleted; the part's deletion audit table is part of its PR; consumes 3.7.3; 3.7.5 the static no-allocation check: a Tier 1 check over the generated C of every runtime export the HAL calls after boot that refuses every fresh, bignum, closure and array-growth allocation reachable from it, failing closed on a function it cannot read, with a shrink-only pin of the sites still reachable; a copy-if-shared site is reported but does not fail; and heap scenarios crossing every capacity threshold (a table resize, each pool's size, the 16-round shootdown collapse), each held to 0; consumes 3.7.4; 3.7.6 the in-place fault take: the held caller's reply-receive that takes a third thread's fault takes it in place, and its heap scenario, one per fault kind, is held to 0 (it reads 76 to 107 cells today, all freed before the entry returns) (the remap's in-place overwrite is 3.8's, since writing it now would write the per-root flat map that 3.8 deletes); consumes 3.7.5; 3.7.7 the interrupt-node invariant (`irqNodesWellFormed`: each node's slot addressable and empty or holding a notification capability, and no capability a CNode slot or a thread's CSpace root holds naming a node) proved preserved by every kernel transition: the transitions that write a CNode slot or a thread's CSpace root (the copy, mint, move, delete and revoke, the IPC capability transfer and the reply capability, the retype's child capability, the space change, the IRQ issue, bind and clear, MakePool) each by its own proof and the rest by frame lemmas, so the bind's three `illegalState` states are unreachable on every reachable state; until then the dispatch theorem stays unconditional and the invariant feeds only the unreachability lemma (`irqHandlerSetNotificationInPlace_or_overFinal`); consumes 3.7.6; 3.7.8 the uniqueness analysis: every copy-if-shared site 3.7.5's check reports is proved unshared on every kernel entry, and the class then fails the check rather than being reported; consumes 3.7.7; 3.7.9 the per-arm write bounds, each a theorem of the kernel guarantee census: the delete loop's unit (at most 512), the IPC arms (the message's overflow words and unwrapped badges), the carve (its fan-out), the frame and table arms, the interrupt mask, the error return and the boot stage, and the ledger drained at every entry; consumes 3.7.8; 3.7.10 the room proof: `pushWords` takes `baseCount < ledgerCapacity`, every record site takes it from 3.7.9's bounds, and `roomFor` and `growZeros` are deleted; consumes 3.7.9; 3.7.11 the toolchain move to Lean 4.36 (the owner's card, 2026-12-07; it closes the double-release row of docs/REGISTERED_DEBT.md, Lean 4.28's `ExpandResetReuse`, fixed upstream in 4.31), in four PRs, in order: (1) version-agnostic preparation, code that builds under both toolchains; (2) the HAL's runtime glue for the new runtime (rust/sele4n-hal/src/lean_heap.rs and the exported runtime symbols); (3) the bump itself (`lean-toolchain`, the toolchain version in CLAUDE.md and the docs); (4) closed-term hoisting under the new compiler and the re-measurement of every heap-gate pin, survivor and compiled-reach pin; consumes 3.7.10; 3.8 the walk: `lookup` and `mappedPageLive` restated over the walk from the root through the installed tables (at most four object lookups), the O(1) detach (one parent entry cleared, a subtree's entries dying with its tables), and the flat maps and the spare-cell machinery retired (`mappingSpare`, `epochSpare`, `rootWithoutTranslationCell`, `rootEraseTranslationsBeneath`, `rootEraseEpochsBeneath`, `handRootSpareCells`, `slotBeneathFrom`), the invariants restated over reachability (D76); the kernel's own boot root (`rpi5BootVSpaceRoot`, `qemuVirtBootVSpaceRoot`: `globalVSpaceRoot`, ASID 0, no table page) holds identity translations in the flat map, and as measured at 3.2 no executable lookup reaches them: every user lookup resolves an ASID (`resolveAsidRoot`, `none` for ASID 0, `resolveAsidRoot_invalid`), a thread on that root runs on the global operands with no lookup (`globalVSpaceOperands`, SeLe4n/Kernel/Architecture/HardwareTables.lean), `mappingStore?` needs a table page, and the translations are read only by the boot checks (`bootSafeVSpaceRootCheck`, `VSpaceRootWellFormed`) and by invariants quantified over every root; the HAL builds the kernel's real tables itself (`BootPageTables`, rust/sele4n-hal/src/mmu.rs); so 3.8 moves those translations out of the flat map into a kernel-window record the boot checks against the HAL's tables, as seL4 builds its kernel global tables at boot outside every user VSpace, and the invariants over every root lose the kernel root's case, and the 18-page heap scenario comes back, held to 0, once the flat maps retire; consumes 3.7.11 (re-ordered behind the ledger and the toolchain move on 2026-12-07); measured 2026-12-07 and cut, in order, about ten PRs: (1) groundwork: the epoch word holds the epoch plus one (epoch 0 told from none), a descriptor decoder with its round-trip proof, and a canonical-permissions invariant; (2) the kernel-window record checked against the HAL's `BootPageTables` through an FFI query, the kernel's boot root keeping no translations (the record also owns user roots' top entry 0, which the HAL writes as the EL1-only kernel window); (3) the walk and its bridge to the flat maps; (4) the readers moved to the walk (about three PRs); (5) the flat maps retired (the epochs, then the translations), the detach invalidating the ASID in the model; (6) the O(1) detach, and the table list retired; the flat maps (`mappings`, `mappingEpochs`) are the hash table's last use after 3.7.4, so SeLe4n/Kernel/RobinHood/ is deleted with them at step (5), and the module dies at 3.8 with its last use; and the remap written as seL4 writes it, once the walk is in: seL4's `decodeARMFrameInvocation` on a frame capability already mapped at the address hands `performPageInvocationMapPTE` the new entry, which overwrites the old one in its slot, so with the walk a remap is one PTE write: the remap's specification is rewritten to overwrite the entry in place rather than unmap and map again, its perform is that one write, and its noninterference and preservation proofs are restated, each with its D76 row | The detach's bound and the stale record's safety (a refused map is the only way back to a recorded table, and no translation through a detached subtree is live); the restart's preservation obligations; the ledger's room per unit | Tier 3 anchors the detach's shape, the map's refusal of a recorded table and the retired names; QEMU: the stale table refused, unmapped and mapped again; a preempted revoke restarted; the heap gate reads 0 on every entry |
| SX53.4 | **ASID pool delete (D84, D90).** Moved from SX53.2 parts 10 and 11 on 2026-12-06 (D90), behind SX53.3, since a pool's delete records up to 512 invalidations. Part 1, the deletes: a pool capability's final delete is `deleteASIDPool` (a TLB invalidation and shootdown round for each bound ASID, then the table slot cleared and the pool object retired), wired into every finalising delete path, with finality through `namedObject`; deleting the ASID-control capability does nothing to the table; the bundle's and the projection's preservation over each delete path; the regression test for a stale root deleted after its pool is made again and its ASID reassigned; the heap pins, with a scenario binding 129 roots in one pool so the delete overruns the old 128-entry reserve; this closes SX53.2 part 8's stranded pool, and its acceptance includes moving the exerciser's MakePool trip back to a resettable untyped and removing the dedicated pool untyped (`poolUntyped`, root slot 58) and its anchor trips; part 2, the fixtures, the pins and the image re-pin | A pool's delete invalidating every ASID it unbinds (no TLB entry tagged with an unbound ASID); its per-unit ledger bound (SX53.3) | `abi_layout.expected` for the two argument lists; the heap gate's 129-root scenario reads 0; the image and reach pins re-pinned || SX53.5 | **Kind stability (`valid_cap`).** Every capability names a present object of the kind the capability is used as, and that kind is stable while a capability names it; the IRQ node's slot invariant; the two IRQ handler arms; `irqNodeHoldsNotificationCap` retired only behind a refinement theorem. Ahead of `pasRefined`, whose authority reads the target's kind | Kind stability preserved by every kernel transition | Each preservation theorem in the kernel-guarantee census |
| SX53.6 | **The authority policy, its labels and its well-formedness.** seL4's authority graph (`Auth`: Control, Receive, SyncSend, Notify, Reset, Grant, Call, Reply, Write, Read, DeleteDerived and the ASID kind), stated over the existing labels; labels for the targets that name no object (IRQ lines as `pasIRQAbs`, ASID pools as `pasASIDAbs`, and the seLe4n-only audit trail, service registry and scheduling control); `policyWellformed`: closure under Grant, Control implying the same label, Call/Reply symmetry, and every scheduling-control capability held by a single label (D85). The capability's authority (`capAuth`: rights and the target's kind to authority kinds) | — | — |
| SX53.7 | **`pasRefined` and its preservation.** Every capability in every slot of an object labelled `l`, naming `o`, gives `(l, a, label o)` in the policy for each `a` in its authority; with the derivation tree's parent and child labels, the IRQ map and the reply and thread-state authority; and the ASID-control clause `asidControlConfined` (stated at SX53.2 part 6: every CNode holding an ASID-control capability is labelled as every ASID pool slot, as l4v's `acap_asid' ASIDControlCap = UNIV` with Control only to self requires), and the page-table clause `tableLabelsFollowRoots` (stated at SX53.3 part 3.3: every table an address space holds carries the address space's label, as l4v's `pas_refined` labels a page table with its VSpace's label; the projection theorems of the table install, the table unmap and the finalising delete take it as a premise, and the table install keeps it given a table and a root of one label, which the clause's capability form, a PageTable or VSpace capability's holder labelled as its target, supplies), each folded into `pasRefined` and preserved by every transition that creates or moves a capability, MakePool and the table install included. An invariant preserved from any state satisfying it (D86): by every transition listed above, by well-formedness (a new capability's authority is a subset of its source's, and its destination is reached by Control or Grant); a frame proof for every other writer | `pasRefined` preserved by every kernel transition | Each preservation theorem in the kernel-guarantee census |
| SX53.8 | **The boot check (D86).** A decidable well-formedness check of the policy and of SX53.1's labelling condition, with its soundness theorem, at `bootFromPlatformCheckedStartedFor`, the labelling context supplied to the boot path. Establishing `pasRefined` is the initialiser's obligation, an explicit premise | The booted state's policy is well formed | The test labelling contexts given a policy that passes |
| SX53.9 | **The link lemma.** The authority policy's well-formedness derived from the N-domain flow policy, and the policy's edges inside the flow relation (`Write`, `Control` and the like toward `securityFlowsTo`, `Read` the reverse) | The policy refines the flow relation | — |
| SX53.10 | **Target hiddenness derived.** For each capability-only arm, its targets' hiddenness derived from `pasRefined`, the policy's link to the flow relation and a hidden caller, so each SX52 theorem's hidden-target premises are discharged (the `capTransferHidden` premises included); for the delete chains, the hidden closure of every slot the zombie loop and the revocation reach, lifting `.tcbSetSpace`, `.cspaceDelete` beyond a leaf and `.cspaceRevoke`; `donationOwnerFlowsToHolder` preserved | Each capability-only arm's projection from a hidden caller | — |

**Acceptance:** a retype's object ids come from the untyped (D82) and the object store's capacity is split by label (D83); `pasRefined` is preserved by every kernel transition, from any state satisfying it (D86), and the booted state's policy is well formed; the policy's well-formedness is derived from the N-domain flow policy; every capability-only arm's target hiddenness is a theorem from a hidden caller; no runtime refusal path and no ABI is added; any conflict between `pas_refined` and a seLe4n-only feature is recorded and was brought to the owner.

### SX54 — The dispatch and entry with no projection hypothesis, then the catch-alls (D78, D80, D81)

Moved from SX52.2 and SX52.3 by the owner's ruling on D81 (2026-12-02). It consumes SX52's arm theorems and SX53's derived target hiddenness, so no theorem it states takes a per-syscall hiddenness premise from its caller. The gap it closes, measured at `v0.37.83`, is in SX52's text: `dispatchSyscallChecked_preserves_projection` takes `hInnerProj` and `hYieldProj`, the checked entry's theorems take `hDispatchProj`, `dispatchCapabilityOnly_preserves_projection` takes `hArmProj`, and the four catch-all constructors and their per-core theorems take a whole-state projection hypothesis in place of the operation's step.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX54.1 | **The dispatch and entry without the hypothesis.** `hInnerProj` and `hYieldProj` discharged from SX52 and dropped from `dispatchSyscallChecked_preserves_projection`, `hArmProj` from `dispatchCapabilityOnly_preserves_projection`, and `hDispatchProj` from `syscallEntryChecked_preserves_projection`, `…OnCore`, `…_success_yields_NI_step`, `…_success_perCore_NI` and `syscallEntryUnderLockSet_preserves_projectionOnCore`; each premise that remains is a hiddenness premise of the caller, the arm's targets' hiddenness derived from it by SX53.10. `hReschedProj` discharged the same way for the two priority theorems and `priorityRescheduleOnCore_preserves_projection`. The restart-or-return answer of a delete, a revoke and a space change (SX53.3 part 2, D94) depends only on state the caller's label may observe, discharged with `pasRefined`: whether a leaf's delete finalises reads the slot's derivation-tree siblings, which may be capabilities of another label (`capIsFinal`, `linksMissObject`), and so does the count of units the run spends beneath it; the obligation is that under `pasRefined` and well-formedness no hidden subject holds a copy of a capability inside a subtree the caller may delete with finality, or else that the answer differs only in what the caller's label already observes | The entry's projection from its step; the restart answer's independence from hidden state | No theorem in the security census takes a projection-equality premise for a named operation's step |
| SX54.2 | **The catch-alls over the operation.** Each of the four constructors and its per-core theorem restated with `st'` the operation's result (`hStep : op … st = .ok (_, st')`), the projection from SX54.1 and the per-core confinement from the operation's semantics, the cross-core wake's remote write included; `endpointCallWithDonation_preserves_lowEquivalent` restated the same way, with a theorem for the reply-with-reversion path beside it. The constructors' whole-state projection hypothesis and the confinement premise retired once derived, and `perCoreConfinementDerived_count` updated | The projection and confinement of each operation | The four statements distinct, so the two exemptions SX50 added to `scripts/theorem_duplicate_exemptions.txt` for this group are removed and the gate passes without them; `niStepCoverage_perCore_injective` kept; the claim-subject ledger's class (a) empty; the module list built |

**Acceptance:** `dispatchSyscallChecked_preserves_projection` and the entry's theorems take no projection hypothesis; no `NonInterferenceStep` constructor and no per-core non-interference theorem for a kernel operation takes a projection-equality hypothesis in place of the operation's step; and `scripts/theorem_duplicate_exemptions.txt` no longer names `nonInterference_perCore_syscallDispatch` or `nonInterference_perCore_endpointReplyWithReversion`.

### SX55 — Lock admission bounds for the ticket lock and RwLock readers (D79)

`lockPrimitives` describes `ticketLock_bounded_wait` and `rwLock_bounded_wait_read` as "WCRT ≤ (N-1) × T_cs", but each bounds queue occupancy only: `s.nextTicket ≤ s.serving + numCores` (`Kernel/Concurrency/Locks/TicketLock.lean` 1610) and `readers + waiters + writer ≤ numCores` (`Locks/RwLock.lean` 2346). The inventory's only admission bound is the writer's, under `FairTrace` (`rwLock_writer_liveness` 7595, in steps; `rwLock_writer_admitted_within_cycle_budget` 9128, in cycles; `rwLock_writer_cycle_budget_at_unit_cost` 9183).

Measured at `v0.37.82`:
- **RwLock readers.** The bounds exist but are not inventoried. `rwLock_reader_liveness` (8937) admits a queued reader as a reader within `readerWaitDepth × (maxDelay + 1)` steps. `rwLock_queued_admitted_within_cycle_budget` (9155) is the cycle bound at any mode. Their premises are the writer's: `FairTrace e maxDelay` (4904, a release within `maxDelay` steps of each acquire, for readers and writers), `e.initial = RwLockState.unheld`, the window inside the execution (`h_within`), no withdrawal in it (`RwLockExecution.noCancelIn`, 3034) and, for cycles, `RwLockExecution.BoundedCriticalSection tCs` (2933). `readerWaitDepth ≤ numCores - 1` is `readerWaitDepth_bounded` (7877). Missing: a reader instance of the cycle bound and its unit-cost refinement.
- **Ticket lock.** Nothing to build on: `TicketLock.lean` has a state, `TicketLockOp` (429: `tryAcquire`, `release`, `observeServing`), `applyOp` (497) and `Reachable` (`ticketLock_reachability` 1755), but no execution, no fairness assumption and no admission step. The premises to add mirror the RwLock's: a `TicketLockExecution` (initial state, ops, per-step cost), a `FairTrace` that releases each holder within `maxDelay` steps, an initial `unheld` state, the window inside the execution, and a bounded critical section for cycles. A core holding ticket `t` waits behind `t - serving ≤ numCores - 1` holders (`ticketLock_bounded_wait` with INV-T8, count parity), with no withdrawal to exclude.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX55.1 | The ticket lock's execution and `FairTrace`; a core that captured ticket `t` holds the lock within `(t - serving) × (maxDelay + 1)` steps, at most `(numCores - 1) × (maxDelay + 1)`, and within that many critical sections in cycles, with the unit-cost refinement | Ticket-lock admission in steps and cycles, `≤ (N-1)` critical sections | The suites' executions of the ticket lock carry a declared step cost |
| SX55.2 | The RwLock reader instance of the cycle bound and its unit-cost refinement; the ticket-lock and reader admission theorems added to `lockPrimitives` (six, the writer's three per lock), and `LOCK_THEOREM_COUNT` with it; the two occupancy entries described as what they state (queue occupancy, not a wait time) | The reader cycle bound | `lockPrimitives_count` and the Rust count, their size witnesses and suite assertions |

| SX55.3 | **A real ordering guarantee for each lock (D80).** For the ticket lock and the RwLock, the release operation's trace event is a release store to the lock's location, and the next holder's admitting load reads it, so consecutive critical sections are happens-before ordered; stated over the lock's operations and its trace, not over two arbitrary events at its location. Measured first: what `rust_ticketLock_refines_lean`, `rust_rwLock_refines_lean_honest` and `queuedRwLock_refines_rwLockSpec` already give about the events a release and an admission emit | Consecutive critical sections ordered, per lock | The two ordering theorems join `lockPrimitives` |
| SX55.4 | **Distinct lock instances never alias (D80).** The base assignment of lock locations (`AtomicLocation.servingOf`, `AtomicLocation.rwLockStateOf` and the instances' bases) proven disjoint between distinct instances | Base assignment disjoint | — |
| SX55.5 | **The pairing lemma kept once (D80).** The generic release-acquire pairing kept once in `MemoryModel`; `ticketLock_release_acquire_pairing` and `rwLock_release_acquire_pairing_read` (class (b) in the claim-subject ledger, `genericDefinitionInstances`) retired once SX55.3 lands, with their `lockPrimitives` entries, `LOCK_THEOREM_COUNT`, size witnesses and suite assertions. The ledger's 38 lock-module entries (`lockStatementsUnstated`: the serializability, deadlock and lock-set theorems whose name's first word is not a lock constant, the two refinement theorems with `rust_` names, `queuedRwLock_*`, `rwLock_reader_liveness`) restated over their lock or renamed | — | The claim-subject ledger's class (b) and `lockStatementsUnstated` empty |

**Acceptance:** each lock's waiter has an inventoried admission bound under `FairTrace`, in steps and in cycles, and no inventory entry describes an occupancy bound as a wait time; each lock's consecutive critical sections are ordered by a theorem over its operations, distinct lock instances provably do not alias, and the claim-subject ledger has no class (b) or lock-module entry.

### SX56 — Listed claims restated over their subject (SX51's class (d))

The claim-subject census's ledger (`SeLe4n/Testing/ClaimSubjectCensus.lean`) holds, at `v0.37.83`, 305 listed theorems of class (d) outside the lock modules:
- **`committedStateSpelledOut`, 116.** A kernel entry's committed state is spelled out in the statement, and no constant names it: the `faultEntryState_*`, `fpAccessEntryState_*`, `unknownSyscallEntryState_*`, `perCoreTimerTickEntryState_*`, `syscallDispatchEntryState_*` and `perCoreRescheduleEntryState_*` families and their `…Committed_eq` theorems (`FaultEntry.lean` 832, 966, 997), `entryTailAt_*` and `settleThenActivate*` (`RunQueueAgreement/RemoteSave.lean` 166, 173; `YieldLinkedNotResident.lean` 169, 177; `CurrentNotResidentElsewhere.lean` 184); `interruptEntryState_*` states the unfolded body of `interruptEntryState` (`PerCoreSchedulerNonInterference.lean` 2052) through the `…At` forms.
- **`otherStatementsUnstated`, 189.** The statement does not mention the operation or function the name gives: the name abbreviates it (`bindTail_lowEquivalent_pair`, `NotificationLendTwoRun.lean` 401), the statement is about a neighbouring definition (`unknownSyscallEntry_sgis_eq_raised`, `FaultEntry.lean` 1015, over `unknownSyscallEntryStep`), or the name gives no constant (`labelingContextValid_*`-style property names, `composedNI_*`). Each entry's `file:line` is in the ledger's census report.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX56.1 | Each kernel entry's committed state given a definition, and the 116 statements restated over it (the proof unchanged by `show`) | — | Those ledger entries removed (stale entries fail) |
| SX56.2 | Each of the 189 restated over its subject, or renamed to name what its statement states; a theorem whose name and statement agree only after an abbreviation is renamed, never pinned | — | The ledger's class (d) outside the lock modules empty; the module list built |

**Acceptance:** `committedStateSpelledOut` and `otherStatementsUnstated` are empty.

### SX57 — The code map's `called` resolution matches Lean's (D77)

`scripts/generate_codebase_map.py` resolves each declaration's references by text (`scripts/lean_declarations.py`). Two of its resolutions are guesses Lean does not make. A dot shorthand (`.of_eq`, `.trans`) is matched to the one declaration of that leaf name under a type the declaration's text mentions, where Lean resolves it by the expected type; and a private name declared in two modules is one `full_name` in `called`, told apart only by a `private` flag on the declaration. The D76 cross-check found four left-deleted theorems on which the map and the liveness gate disagreed: `chainObjectsKept.of_eq` and `bankFrame.of_eq` (the shorthand), `default_getTcb?_none` (the shared private name) and `resolveEffectivePrioDeadline_fst_raisedBy` (an unused `simp` argument since removed). Measured at `v0.37.81`: 7,419 `called` entries come from a dot form the map resolves by text, 5,405 of them where the leaf names more than one declaration; 12 private names are declared in two modules (24 declarations) and named by 176 `called` entries. Consumes SX50.1.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX57.1 | A dot shorthand is resolved by the expected type, or the entry is marked unresolved instead of guessed; a private declaration's `called` entries carry its module, so two private declarations that share a name stay distinct. | none | The map's `called` set compared with the elaborated references of each declaration (the `.ilean` or the environment) over the tree, no entry the elaborator does not make; a planted pair of same-named private theorems and a planted `.of_eq` with two candidates, each resolved as Lean resolves it |

**Acceptance:** for every declaration, the code map names what the elaborated term names, and nothing it guessed.

### SX58 — The prose naming deleted theorems rewritten (D75, D76)

Moved out of SX49 (D76), so its scan runs over the deletions as they finally stand. The docstrings and comments that name a theorem SX46, SX48 or SX49 deleted, and SX49.3 did not restore, are rewritten to state what the kept code proves, or retired with the theorem they described. Measured at `v0.37.80`, before the restoration: 272 backticked mentions in 101 files. Consumes SX50.1.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX58.1 | Each mention of a left-deleted theorem rewritten to name the surviving evidence; no comment reworded to satisfy a scanner. | none | A one-off scan of the tree for each left-deleted name, empty; review holds the prose (no gate reads comments) |

**Acceptance:** no comment or docstring names a theorem that no declaration carries.

### SX59 — The largest transport families made generic (D74)

The five largest `<invariant>_of_<agreement>` transport families each restate one fact per invariant: an invariant that reads only what an agreement keeps holds on the agreeing state. This row comes before SX60–SX82 because it lowers their fan-out: each later row that adds or changes an invariant then discharges one reads-only premise under a generic lemma, not one family member per agreement. Measured at `v0.37.75`: `*_of_objectsAgreeOffTaint` 31 members with 37 referrers, `*_of_readViewAgreement` 26 with 102, `*_of_storeAgrees` 24 with 49, `*_of_objectsAgreeOffRunLinks` 30 with 232 (13 modules), and `*_of_ntfnLinksRewritten` 14 with 14. Consumes SX50.1's deletions.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX59.1 | Per agreement, one generic lemma over a reads-only predicate (`ReadsOnly V inv`: an invariant whose value is equal on states that agree on view `V`), and each family's invariants given their reads-only proof. The family members are deleted and their referrers call the generic lemma; a member whose invariant reads past the view stays, named in the row. | The generic transports; the reads-only proofs; every referrer repointed | SX46.1's gate holds (no member left unreferenced); the module list built |

**Acceptance:** the five families' members are gone but the named exceptions, and every referrer goes through the generic lemma.

### SX60 — seL4's Running state on the scheduler's paths (D73, D74)

Carried from SX53.3 part 2 (2026-12-06): nothing writes `Running` yet, so a thread SX4 resumed stays `.Restart` for life, and a preempted delete therefore reaches its caller through the seam's `.restarts` outcome, decided from the operation's own goal, rather than through seL4's protocol (`Restart` at every invocation's entry, `Running` on its success). Once this row makes `Running` real, check whether `.restarts` should switch to that protocol.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX60.1 | seL4 has no Ready state: `ThreadState_Running` means runnable, queued or current (`enum _thread_state`, `include/object/structures.h`), and seL4's dispatch (`schedule`, `switchToThread`, `src/kernel/thread.c`) writes no thread state. `Running` is written where a thread is woken and by `activateThread`'s `Restart` arm (`setThreadState(ksCurThread, ThreadState_Running)`). This row writes `Running` on the scheduler's side: `activateThreadOnCore`'s `Restart` arm, the wake and idle-enqueue paths, and the lifecycle suspend and resume, and retires `.Ready`. The dispatch and preemption write nothing, so their frames are untouched (D74). | The thread-state flag invariant (`threadInactiveFlagConsistent`) carried over every writer this row changes; the per-core current-thread theorems over the new state. | `smp_4core_scheduler.expected`; every dispatching path's heap pin re-run |

### SX61 — seL4's Running and Blocked states on the IPC paths (D73, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX61.1 | The IPC block, wake, cancellation and fault-suspend writers write seL4's states: `BlockedOnSend` (a Call's caller too: seL4 has no `BlockedCall`), `BlockedOnReceive`, `BlockedOnReply`, `BlockedOnNotification`, and `Running` at each wake (`sendIPC`, `receiveIPC`, `sendSignal`, `doReplyTransfer`). `threadStateConsistent` becomes an invariant, `syncThreadStates` retires, and the `docs/REGISTERED_DEBT.md` table A row "The scheduler's dispatch and the IPC rendezvous do not write `TCB.threadState`" closes. Consumes SX60.1. | `threadStateConsistent` over every IPC writer, with the `storeTcbIpcState` family restated. | `smp_4core_scheduler.expected`, `main_trace_smoke.expected` |

### SX62 — The boot binds the initial threads' scheduling contexts (D37, D73, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX62.1 | seL4-MCS's boot gives the root thread its initial scheduling context, bound (`create_initial_thread` binding the root server's context), and each idle thread its own (`create_idle_thread`, `ksIdleThreadSC`). The checked boot binds no thread today (`bootSafeTcbCheck`, SX10.1); this row creates the initial and idle threads' contexts and binds them. Each binding is a binding pair, created at equal labels (the thread's and its context's, D37). | The boot base case `bootFromPlatformCheckedStartedFor_bindingLabelsEqual` restated over the bound boot. | The boot fixtures; QEMU boot at 0 |

### SX63 — Every thread that runs is given a scheduling context (D24, D73, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX63.1 | The first of three rows that make a thread with no scheduling context unschedulable (D24, "Match in SX11"): a thread whose context SX8.2 returned (`.unbound`) is still scheduled at its legacy priority, where seL4-MCS never runs a thread with no scheduling context. This row changes no kernel code: every suite, fixture and QEMU partner thread that runs is bound to a context first. Consumes SX62's bound boot. | none | The fixture sweep (`main_trace_smoke`, `smp_4core_scheduler`, `smp_ipc_4core`), the suites' unbound threads given contexts; QEMU: the partner threads bound, every step at 0 |

### SX64 — Placement refuses a thread with no scheduling context (D24, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX64.1 | The run queue admits no unbound thread: `enqueueRunnableOnCore`, `wakeThread` and `ensureRunnable` with its IPC callers place only a thread with a scheduling context. Consumes SX63.1. | The placement theorems over the new rule, with their compiled forms' `_eq`. | QEMU: a step for an unbound thread never placed, at 0 |

### SX65 — Selection runs no thread with no scheduling context (D24, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX65.1 | `hasSufficientBudget` answers false for `.unbound`, `chooseThread` selects no unbound thread, and the legacy-slice path (`timerTickBudgetOnCore`'s unbound arm) retires. Consumes SX64.1. | The selection theorems over the new run rule, with their compiled forms' `_eq`. | QEMU: a step for an unbound thread never running, at 0 |

### SX66 — The invoke phase of NBSendRecv and NBSendWait (D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX66.1 | seL4 runs `handleInvocation(isCall = false, isBlocking = false, canDonate = true, firstPhase = true, dest)` and then `handleRecv`: `dest` is x8 for NBSendRecv and x6 for NBSendWait. A lookup fault is dropped and an error discarded, and the receive still runs; only preemption skips it. The invoke phase is a full `decodeInvocation` on `dest`'s capability (consumes SX8.1's rows and SX45.1's state). In `API.syscallEntryChecked`, before the receive decode, when x7 is NBSendRecv or NBSendWait: select the operation on `dest`'s capability type and the label, decode with `capAddr := CPtr.ofWord dest`, dispatch, keep the handed state on an error and continue on the new state on success, then the receive on it. The frame is already in the TCB (`saveCapturedSyscallFrame`), and `captureEntryWords` captures the invoke phase's overflow words and extra capabilities for `dest`. The function `Syscall.selectOperation`'s docstring names for this (`compoundSendPhase`, `Architecture/SyscallSelect.lean`) does not exist yet; this row builds it. | Every family over `syscallEntryChecked` takes the two-phase case: the compiled entry (`RefusalCarryingEntry`, `syscallEntryRoutedK`, which runs the routed dispatch twice), the seam and its refusal record (receive phase only), `FineLockFlow`, `SyscallLockBracket` (both phases' sets), the per-entry stage lemmas and `FaultEntry`. | `smp_ipc_4core.expected`; QEMU: each of the two with a send-phase fault, an error and a success, and its receive half, at 0 |

### SX67 — The invoke phase of ReplyRecv on any other capability (D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX67.1 | ReplyRecv's invoke phase on `dest` (x6) when its capability is not a reply capability: the full `decodeInvocation` on it, as SX66.1 does for the other two (consumes SX66.1). For a reply capability, the receive on the post-reply state (its capability lookup and gate after the reply) is SX36.1's (D63). | The same families as SX66.1 take ReplyRecv's two-phase case. | QEMU: ReplyRecv on a non-reply capability with a send-phase fault, an error and a success, at 0 |

### SX68 — The MCS TCB calls (D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX68.1 | A TCB timeout-handler slot, and `SetTimeoutEndpoint` (extra capability 0). | The slot invariants. | `sele4n-abi` `args/tcb.rs` |
| SX68.2 | `SetSchedParams`: the authority, scheduling context and fault endpoint as extra capabilities; MCP and priority as words. | The MCP authority and binding theorems. | the same |

**Acceptance:** `set-sched-params`.

### SX69 — Timeout faults (D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX69.1 | A running thread's budget overrun raises `seL4_Fault_Timeout` (MCS tag 5, with the context's badge and consumed time) only when its context is not round-robin and its timeout handler is valid, as seL4's `endTimeslice` (`can_timeout_fault && !isRoundRobin(sc) && validTimeoutHandler(thread)`, `src/kernel/thread.c`); otherwise the round-robin append or the postpone runs. A blocked IPC is no longer timed out: `timeoutThread` and `ipcTimeout` retire, and the discriminant is reserved. Consumes SX68.1's slot. | The budget and CBS theorems; the donation-chain (WS-OD, WS-HP) theorems that cited `timeoutThread`; `faultLabel_ne_timeout` retires into the timeout fault's label theorem. | `fault_handling_4core.expected`; `smp_4core_scheduler.expected` |

**Acceptance:** `timeout-fault-delivered`, `round-robin-overrun-not-faulted`,
`blocked-call-not-timed-out`.

### SX70 — CNode Delete, Revoke and Mutate (D16, D17, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX70.1 | Delete and Revoke address their target by index and depth (`lookupTargetSlot`). | The two arms' decode and preservation. | `args/cspace.rs` |
| SX70.2 | Mutate: a Move with `updateCapData` preserving. A null result is IllegalOperation. The model's `cspaceMutate`, an in-place rewrite of rights and badge, retires in the same cut. | `cspaceMove`'s CDT, link and occupancy theorems over a rewritten capability. | the same |

**Acceptance:**
- `cnode-delete-index-depth` and `cnode-revoke-index-depth`.
- `cnode-mutate-guard` and `cnode-mutate-badged-refused`.

### SX71 — CNode Rotate (D16, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX71.1 | Rotate, per `cnode.c:231`. | The CDT, `cdtLinksAgree` and `CapTreeShape` preservation for two moves; the footprint (3 slots, 2 roots). | `args/cspace.rs` |

**Acceptance:** `cnode-rotate` and `cnode-rotate-pivot-is-source-refused`.

### SX72 — CNode CancelBadgedSends (D16, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX72.1 | CancelBadgedSends: all four endpoint rights; the senders with the badge are removed, and each is set to Restart and woken unless it carries a fault, which leaves it `Inactive` (MCS `removeAndRestartBadgedThread` and `restart_thread_if_no_fault`, `endpoint.c:403` and `:476`; the model's cancel-all arm already does this, `storeEndpointWaiterFaulted`); badge 0 does nothing (`endpoint.c:489`). | Endpoint queue well-formedness; run-queue insertion; non-interference for the arm. | `smp_ipc_4core.expected` |

**Acceptance:** `cnode-cancel-badged-sends`: only the matching senders
restart, and a matching sender carrying a fault is left `Inactive`.

### SX73 — seL4's error codes in the label (D1, D74)

This row needs F1 to hold. SX3, SX4, SX7 and SX69 made it hold.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX73.1 | `KernelError.sel4Error`, total (D1). The error frame's label is the seL4 code. `errorLabelBase` retires. | `receivePhase_noErrorFrame`: no receive-phase syscall returns an error frame. `sendInvocation_noErrorFrame`. The label round trip over seL4 codes with the payload. The `faultLabel_lt_errorLabelBase` family retires into these. | `abi_layout.expected` (`errorLabelBase` out); `syscall_return_abi.expected`; the `sele4n-types` error table; `test_rust_conformance.sh` |

**Acceptance:** every error scenario re-pinned to seL4's codes; a fault
handler's receive reads fault tags only.

### SX74 — seL4's remaining invocations: TCB registers (D23, D74)

SX8.1's conformance table marks every seL4 invocation label seLe4n does not
implement as absent; the ones no earlier row owns are SX74–SX80's, one group per row (D74). Each
invocation is implemented as seL4-MCS's decode and perform (aarch64, the default build) with
its specification, a proven-equal fast form, the flow gate before anything
observable, its NI and invariant obligations, an exact SMP lock set and zero
allocation per entry. `ARM_SMC_Call` stays absent, as in seL4's default build
(`CONFIG_ALLOW_SMC_CALLS` off).

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX74.1 | TCB `ReadRegisters`, `WriteRegisters` and `CopyRegisters` (`tcb.c`, the suspend and resume flags and the arch register order). | Each invocation's preservation obligations (`ipcInvariantFull`, the scheduler bundle, the records and mapping stages, saved registers, slot confinement, cross-core NI) and its fast form's `_eq`. | the conformance suite; QEMU: each invocation's success and first refusal at 0 |

### SX75 — seL4's remaining invocations: TCB configuration (D23, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX75.1 | TCB `Configure`, `SetTLSBase` and `SetFlags` (`UnbindNotification` is implemented already). | As SX74.1. | As SX74.1 |

### SX76 — seL4's remaining invocations: domains (D23, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX76.1 | `DomainSet_Set` and the domain schedule invocations `DomainSet_ScheduleConfigure` and `DomainSet_ScheduleSetStart` (`DomainScheduleConfigure`, `DomainScheduleSetStart` in 17.0.0's `object-api.xml`; `src/object/domain.c`). | As SX74.1. | As SX74.1 |

### SX77 — seL4's remaining invocations: cache maintenance and GetAddress (D23, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX77.1 | `ARM_VSpace_Clean_Data`, `Invalidate_Data` and `CleanInvalidate_Data` (`Unify_Instruction` is implemented already), and the page's `Clean_Data`, `Invalidate_Data`, `CleanInvalidate_Data`, `Unify_Instruction` and `GetAddress`. | As SX74.1. | As SX74.1 |

### SX78 — seL4's remaining invocations: ASIDs (D23, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX78.1 | `ARM_ASIDControl_MakePool` and `ARM_ASIDPool_Assign`. | As SX74.1. | As SX74.1 |

### SX79 — seL4's remaining invocations: IRQ triggers (D23, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX79.1 | `ARM_IRQ_IssueIRQHandlerTrigger` and, in the SMP build, `ARM_IRQ_IssueIRQHandlerTriggerCore`. | As SX74.1. | As SX74.1 |

### SX80 — seL4's remaining invocations: the retype's arguments (D23, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX80.1 | `Untyped_Retype` drops the extra `childId` word to seL4's six-word argument list (**done at `v0.37.97` by SX53.1 part 1**, the ids drawn from the untyped's id range, D87), the child placed at the untyped's free index as seL4 places it (label 1's argument list). With SX74–SX79, every absent conformance-table row of labels 2–5, 16, 17, 30–32, 39–41 and 48–56 of SX8.1's table is implemented, its decode, arity, return shape and errors checked by the suite. | The retype's decode round trip without `childId`, and the obligations of SX74.1 over the placement. | the conformance suite (every row implemented but `ARM_SMC_Call`); `abi_layout.expected` for the retype's arguments; QEMU: the retype steps re-encoded, at 0 |

**Acceptance:** the conformance table has no absent row but `ARM_SMC_Call`;
every new path measured at 0.

### SX81 — The lock-set ceiling set to the kernel's largest footprint

The owner's request (2026-11-25): "Remember to reduce the max lock set from 32
to what the max is after all the changes."  The row runs after every
other WS-SX change has landed, so the footprints it measures are final, and
before the closure (SX82).

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX81.1 | **`Concurrency.maxLockSetSize` lowered from 32** (`SeLe4n/Kernel/Concurrency/Locks/LockSet.lean`) to the largest lock-set footprint the kernel can request with every WS-SX change in place. The value is derived from the code's static size theorems, not estimated: the `_size_le_maxLockSetSize` family (the per-operation lock-set bounds in the IPC, scheduler, CBS, timer and choose-thread footprints) and the CSpace walk's refusal (`declaredLockSetForCSpaceWalk_some_size_le`, the walk refusing a footprint past the ceiling). The largest of them is the new value. `retypeFanOutLimit` is defined from the ceiling (`maxLockSetSize - retypeBaseLocks`), so the row states what the retype fan-out becomes and checks it against the configured fan-out limit (`retypeFanOutLimit`, 26), not seL4's default `CONFIG_RETYPE_FAN_OUT_LIMIT` of 256, which the ceiling already refuses. The widest footprint is already `.replyRecv` at 32 (`maxLockSetSize`'s docstring), and SX66 and SX67's two-phase footprints may widen it, so the ceiling may not drop; it never rises past what the size theorems bound, and the row then records that 32, or the new largest, is the kernel's largest footprint (D74). | Every bound in the family and every consumer of `boundedWait_under_2pl` (`Locks/Deadlock.lean`) and the WCRT results re-proved at the new value. | A Tier 3 anchor pins `maxLockSetSize`'s value; the existing footprint anchors re-read at it |

**Acceptance:**
- `maxLockSetSize` equals the largest footprint the size theorems bound, and every bound and bounded-wait consumer is proved at that value.

### SX82 — Closure

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX82.1 | WS-CV's CV1.2, folded into WS-SX (maintainer's decision; WS-CV closes alongside WS-SX at `v0.38.0`): the information-flow surface (`ObservableState.machineRegs`, the per-core fragments, `lowEquivalentSliceOnCoreCheckWithRegs`) moves to lawful equality, and `RegisterFile.beq_iff_eq'` / `beq_self` / `beq_symm` / `beq_trans` (`SeLe4n/Machine.lean:528-539`) retire with their last consumer. At `v0.37.75` that is 45 citing sites in 12 files besides the definitions in `Machine.lean` (51 when the row was written), and `beq_iff_eq'` is already `beq_iff_eq`: `RegisterFile`'s `BEq` is lawful, so the row is a mechanical rewrite (D74); the build enumerates the sites when the lemmas are deleted. The spec's information-flow equality passages and the evidence-index rows of the re-proved unwinding relations change in the same row. **Zero allocation**: proofs and the test-side `…CheckWithRegs` comparison only, no compiled entry. | The `machineRegs` unwinding relations re-proved on lawful equality; every `beq_*` citing site rewritten to `beq_iff_eq` / decidable equality before the lemmas are deleted. | Tier 3 anchor `machineRegs_beq_self` retires |
| SX82.2 | `docs/CLAIM_EVIDENCE_INDEX.md` gets a row per seL4 behaviour this plan follows. The spec's syscall-boundary section is rewritten to the seL4 ABI. The workstream is closed in `docs/REGISTERED_DEBT.md` and `docs/agent_guide/WORKSTREAM_CONTEXT.md`, and this plan moves to `docs/dev_history/planning/`. **Full documentation sweep against the final tree:** the spec, every GitBook chapter on the syscall ABI and CSpace, README metrics, `docs/DEVELOPMENT.md`, `docs/CLAIM_EVIDENCE_INDEX.md`, the `docs/REGISTERED_DEBT.md` index row, and `docs/agent_guide/WORKSTREAM_CONTEXT.md`, whose WS-SX section moves to `docs/dev_history/planning/CLOSED_WORKSTREAM_CONTEXT.md`. **Refresh every not-yet-started plan** against WS-SX's final tree: the remaining WS-UC rows UC6–UC10, `CONTEXT_BY_VALUE_PLAN.md`, `HIERARCHICAL_CBS_PLAN.md`, `LOCK_STATE_SEPARATION_PLAN.md`, and every other plan under `docs/planning/` — file:line citations, names, rows the new ABI makes obsolete or newly needs, and the decisions it affects. If the refresh is too large for SX82, it is the very next PR, landed before any next-row code. **WS-CV's closure (its CV5.2), in the same row** (consumes SX82.1): the `v0.36.47` register-file debt row is deleted from `docs/REGISTERED_DEBT.md`; the WS-CV section of `docs/agent_guide/WORKSTREAM_CONTEXT.md` moves to `docs/dev_history/planning/CLOSED_WORKSTREAM_CONTEXT.md`; `CONTEXT_BY_VALUE_PLAN.md` moves to `docs/dev_history/planning/`, every live link to it (a search for `CONTEXT_BY_VALUE_PLAN` outside `docs/dev_history/`) repointed to cite it by workstream ID; and `HIERARCHICAL_CBS_PLAN.md` is re-checked against it, which the plan refresh above covers. | none | `check_claim_evidence_citations.py` |

## 5. Estimate

| Row | Sessions |
|---|---|
| SX1 | 2 |
| SX2 | 3–4 |
| SX3 | 1 |
| SX4 | 2 |
| SX5 | 3–4 |
| SX6 | 5–6 |
| SX7 | 3–4 |
| SX8 | 3 |
| SX9 | 2 |
| SX10 | 2 (landed) |
| SX11 | 3–4 |
| SX12 | 3 |
| SX13 | 3 (landed) |
| SX14 | 3 (landed) |
| SX15 | 1–2 (landed) |
| SX16 | 3 (landed) |
| SX17 | 2–3 (landed) |
| SX18 | 1 (landed) |
| SX19 | 3–4 (landed) |
| SX20 | 1 (landed) |
| SX21 | 2–3 (landed) |
| SX22 | 1 (landed) |
| SX23 | 1–2 (landed) |
| SX24 | 2–3 |
| SX25 | 3 (ran about 6, D48) |
| SX26 | 2–3 (landed) |
| SX27 | 2–3 (landed, D49) |
| SX28 | 2 (measured 3.25–4.25, about 3.5, D50) |
| SX29 | 5–7 (measured at SX29.1: the whole sweep about 17–24, its remainder WS-CK's, D51; landed, ran about 7, D52) |
| SX30 | 2–2.5 (the answer's move measured at about 5–6 and wrapped, D54; landed at its toolkit, ran about 3, D55) |
| SX31 | 3–4 (measured at SX30's third session, D55) |
| SX32 | 2.5–3.5 (less where SX31's equality carries a theorem by rewriting) |
| SX33 | 4–5 (wrapped at its validated pieces, ran about 4.5, D61) |
| SX34 | 4.5–5.5 (measured at SX33, D61; wrapped at its validated point, ran about 9, D64) |
| SX35 | 3–4.5 (measured at SX34, D64: the install 1.5–2, the proofs module 1–1.5, the release 0.5–1) |
| SX36 | 6.5–9 (measured at SX34, D63: the move 2.5–3.5, the current slot 3.5–4.5, the release 0.5–1) |
| SX39 | 1 (measured at its first session at 2.5–3, D68; landed, ran about 2) |
| SX40 | 2–3 (D69: the sweep, the deletions, the gate) |
| SX41 | 2–3 (landed, ran about 2) |
| SX42 | 2 (narrowed to SX42.1 under D32; D71) |
| SX43 | 1–1.5 |
| SX44 | 1 |
| SX45 | 1 (D73) |
| SX46 | 3–4 (measured, D74; wrapped at its first wave and the warnings, D75) |
| SX47 | 1–1.5 (measured, D75) |
| SX48 | 1.5–2 (measured, D75) |
| SX49 | 2.5–3 (measured, D75) |
| SX50 | 2–3 (measured, D75) |
| SX51 | 3–4 (estimated from the measured list, D78; widened to the gate, wrapped after it, ran about 1.5, D80) |
| SX52 | 6–9 (moved from SX51, D78; widened to the 46 dispatch arms and the entry, measured at SX51 at 8–12, D80; the dispatch and entry and the catch-alls, 2–3 of it, moved to SX54, D81) |
| SX53 | 6–9 (measured at SX52 part 3, D81: 14 capability-creating transitions with a preservation proof each, a frame proof for every other writer, the boot check with a labelling context on the boot path), plus 5 for SX53.3's three parts and SX53.4's two (D90) |
| SX54 | 2–3 (moved from SX52.2 and SX52.3, D81) |
| SX55 | 2.5–3.5 (measured, D79), plus 2–3 for D80's ordering, disjointness and the lock ledger |
| SX56 | 3–4 (measured at SX51: 305 statements, by `show` or rename, D80) |
| SX57 | 0.5–1 (measured, D77) |
| SX58 | 1–1.5 (moved out of SX49, D76) |
| SX59 | 2.5–3 (measured, D74) |
| SX60 | 2.5–3 (measured, D74) |
| SX61 | 2.5–3 (measured, D74) |
| SX62 | 2.5–3.5 (measured, D74) |
| SX63 | about 3 (measured, D74) |
| SX64 | about 3 (measured, D74) |
| SX65 | 2.5–3 (measured, D74) |
| SX66 | 3–3.5 (measured, D74) |
| SX67 | 2–2.5 (measured, D74) |
| SX68 | about 3 (measured, D74) |
| SX69 | 2.5–3 (measured, D74) |
| SX70 | 2–2.5 (measured, D74) |
| SX71 | 1.5–2 (measured, D74) |
| SX72 | about 3 (measured, D74) |
| SX73 | 1.5–2.5 (measured, D74) |
| SX74 | 3 (measured, D74) |
| SX75 | 2 (measured, D74) |
| SX76 | 2.5 (measured, D74) |
| SX77 | 2.5 (measured, D74) |
| SX78 | 2.5 (measured, D74) |
| SX79 | 2 (measured, D74) |
| SX80 | 3 (measured, D74) |
| SX81 | 1–1.5 (measured, D74) |
| SX82 | 2–2.5 (measured, D74) |

The SX60–SX82 figures are measured at `v0.37.74` (D74) at these rates, fitted
to SX41–SX44's own commits: QEMU steps 0.4 sessions per 10 new and 0.1 per 10
re-encoded; re-proved dependent theorems 1.1 per 100; new theorems 2 per 100; a
compiled allocation-free form with its `@[csimp]` and heap pin 0.5 each; a new
state field with its own invariant family 1.5–2; a new invocation about 1.2–1.5
when it writes state and about 0.4 when it does not. SX46's figure is the
deletion of about 4,400 theorems in some 390 modules by script with each
module rebuilt (1.5–2), the copies' referrers repointed (0.5) and the gate
(1–1.5); SX47–SX50's are measured at `v0.37.78` (D75) from the gate's sets, the deletions at SX46's rate and SX50's repointing at about 0.1 sessions per 100 use sites, a rename between equal types; SX59's is about 430 referrers repointed at the re-proof rate, with
the reads-only proofs as new theorems.

About 205–253 sessions in all (SX53, the authority policy, added 6–9 under D81). The largest risks:
- the boot base case (SX5.3);
- the IPC-buffer read path (SX6.6);
- keeping refusals at 0 heap cells (D2b).

## 6. Asides recorded at planning

- `tcbSetAffinity` has no seL4-MCS counterpart: a thread's core follows its
  scheduling context's `SchedControl` core. SX7.1 gives it a model-only label.
  Retiring it is the owner's call, and it is not registered as debt.
- The `partialResolution` row of `docs/REGISTERED_DEBT.md` table C is
  unaffected. IPC keeps seL4's drop-on-failure, and invocations fault, as seL4
  does.
