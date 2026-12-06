# WS-KI — the kernel image holds only kernel code

**Status:** planned (registered at `v0.37.70`, D70 of
[`SEL4_ABI_FIDELITY_PLAN.md`](SEL4_ABI_FIDELITY_PLAN.md)). Scheduled right
after WS-SX (the owner's placement, 2026-11-29): the queue is WS-SX, WS-KI,
WS-PK, WS-CK, WS-CB, then WS-FZ.

## Why

SX40 measured the whole kernel image, not only the code its roots reach.
`libsele4n.a` compiles every module the `SeLe4n` library imports, proofs,
invariants and test helpers among them, and each module's initializer
initialises every constant it holds, so every compiled constant survives the
`--gc-sections` link. SX40 pins what it found, shrink-only: the compiled IR
declarations no kernel-image root reaches, the kernel code only `Main`, the
suites or the probes reach (each with its reason), and the declarations
outside the roots' call graph that survive as symbols of the two linked
images. WS-KI removes them. Every row shrinks those pins, and none may grow
them.

## Rows (numbered in execution order)

| Row | Content | Acceptance |
|---|---|---|
| KI1 | The archive compiles only the modules the kernel image's roots reach: no proof, `Invariant` or test module is linked into the image. Proof modules move behind an import boundary the kernel modules do not cross. | The compiled-reach gate's unreached pin and the survivor pin lose every entry of a proof, invariant or test module; the archive shrinks. |
| KI2 | No `deriving Repr`/`ToString` on kernel types: the instances the harness and the suites need are test-only instances in testing modules. | No `Repr`/`ToString` instance of a kernel type survives in either image; the pins shrink by those entries. |
| KI3 | Tactic syntax, macros and `_auto` constants out of the image's imports: a module the image links imports no tactic or `autoParam` machinery it does not run. | No `_auto_N` constant and no syntax declaration survives in either image. |
| KI4 | Initializer work only for reached constants: a module's initializer initialises only constants the kernel image's roots reach (the rest are made `noncomputable` or moved out). | Every symbol of the two images is in the roots' call graph; the survivor pin is empty. |

KI2 has started early. At `v0.37.117`, WS-SX SX53.3 part 3.1 moved the
`Repr` of `KernelObject`, `VSpaceRoot`, `PageTableObject`, `TableEntries` and
the spare cells into `SeLe4n/Testing/ObjectRepr.lean`, and dropped those types'
rows from both pins. KI2 owns every other kernel type's instances.

## Standing constraints

- The frozen stack (`FROZEN_EXECUTE_PHASE_PLAN.md`) is kept by its debt row
  and its completion workstream (WS-FZ); WS-KI does not delete it.
- A definition named by a proof or another specification is live: it is made
  `noncomputable` where no compiled root reaches its code, not deleted.
