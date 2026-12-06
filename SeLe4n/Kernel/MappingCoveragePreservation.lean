-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.MappingRecordPreservation
import SeLe4n.Kernel.Architecture.MappingCoverage

/-!
# The kernel's steps keep every mapping's tables

WS-SX SX53.3 part 3.2: the kernel-level steps that write an address space's
translations or tables keep `Architecture.mappingsCovered`.  The live frame map
(`vspaceMapFromFrameCap`) maps only where the walk is complete — its readiness
check, seL4's `lookupPTSlot` finding the leaf table — then tags the epoch, which
the fact does not read, and records the mapping on the capability.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

/-- **The epoch tag keeps the fact**: it writes the root's epoch table, which
the fact does not read, and the frame. -/
theorem tagFrameMapping_preserves_mappingsCovered {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr}
    {frameId : SeLe4n.ObjId} {perms : PagePermissions} {st st' : SystemState} {e : Nat}
    (hObjInv : st.objects.invExt) (hInv : mappingsCovered st)
    (h : tagFrameMapping asid vaddr frameId perms st = .ok (e, st')) : mappingsCovered st' := by
  obtain ⟨f, rootId, root, st1, -, hRes, -, h1, h2⟩ := tagFrameMapping_ok asid vaddr frameId st st' e h
  obtain ⟨-, hObj, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st asid rootId root hRes
  have hC1 := mappingsCovered_store hInv hObjInv
    (fun r hr => by cases hr; exact (hInv _ _ hObj : root.mappingsCovered)) h1
  exact mappingsCovered_store hC1 (storeObject_preserves_objects_invExt _ _ _ _ hObjInv h1)
    (fun r hr => by cases hr) h2

/-- **The live frame map keeps the fact.** -/
theorem vspaceMapFromFrameCap_preserves_mappingsCovered (tid : SeLe4n.ThreadId)
    (ec : Concurrency.CoreId) (args : Architecture.SyscallArgDecode.VSpaceMapArgs)
    {st st' : SystemState} (hObjInv : st.objects.invExt) (hInv : mappingsCovered st)
    (hExt : ∀ (oid : SeLe4n.ObjId) (root : VSpaceRoot),
      st.objects[oid]? = some (.vspaceRoot root) → root.mappings.invExt)
    (h : vspaceMapFromFrameCap tid ec args st = .ok ((), st')) : mappingsCovered st' := by
  obtain ⟨frameSlot, frameCap, frame, st1, -, -, -, hReady, -, hMap, epoch, st2, hT, hRec⟩ :=
    vspaceMapFromFrameCap_ok tid ec args st st' h
  obtain ⟨stB, hB, hO1⟩ :=
    vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_objects _ _ _ _ _ st st1 hMap
  have hCB := vspaceMapPage_preserves_mappingsCovered hObjInv hInv hExt hReady hB
  have hIB : stB.objects.invExt := by
    unfold vspaceMapPage at hB
    split at hB
    · cases hB
    · split at hB
      · cases hB
      · split at hB
        · cases hB
        · split at hB
          · cases hB
          · exact storeObject_preserves_objects_invExt _ _ _ _
              ((recordPhysicalWrites_objects _ _).symm ▸ hObjInv) hB
  have hC1 : mappingsCovered st1 := fun r rt hr => hCB r rt (hO1 ▸ hr)
  have hI1 : st1.objects.invExt := hO1 ▸ hIB
  have hC2 := tagFrameMapping_preserves_mappingsCovered hI1 hC1 hT
  obtain ⟨f, rootId, root, stT, -, -, -, h1, h2⟩ := tagFrameMapping_ok _ _ _ st1 st2 epoch hT
  have hI2 := storeObject_preserves_objects_invExt _ _ _ _
    (storeObject_preserves_objects_invExt _ _ _ _ hI1 h1) h2
  obtain ⟨cn, cap, -, -, h3⟩ := cspaceRecordFrameMapping_ok_decompose _ _ st2 st' hRec
  exact mappingsCovered_store hC2 hI2 (fun r hr => by cases hr) h3

end SeLe4n.Kernel
