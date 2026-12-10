-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
-/
import SeLe4n.Model.Object.Structures

/-!
# Test-only `Repr` of the kernel objects

WS-KI KI2's rule, kept by WS-SX SX53.3 part 3.1: a kernel type has no `Repr`
the kernel modules compile.  Only the suites and the probes print a kernel
object, so the instances live here, in a testing module the kernel image does
not link, and no kernel module's initializer builds them.

The spare cells and a table's entries are shown by name and by byte count;
the address space, the page table and the object are derived over them.
-/

namespace SeLe4n.Testing

open SeLe4n.Model

instance : Repr MappingSpare := ⟨fun _ _ => "spare mapping cells"⟩

instance : Repr EpochSpare := ⟨fun _ _ => "spare epoch cells"⟩

instance : Repr TableSlotCell := ⟨fun _ _ => "spare table slot cell"⟩

instance : Repr TableEntries := ⟨fun t n => reprPrec t.bytes.size n⟩

deriving instance Repr for VSpaceRoot

deriving instance Repr for PageTableObject

deriving instance Repr for KernelObject

end SeLe4n.Testing
