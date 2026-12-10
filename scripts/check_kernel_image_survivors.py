#!/usr/bin/env python3
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
"""What of the Lean kernel's compiled code outside its roots' call graph the
linked kernel image still carries (D69, D70).

`scripts/check_compiled_reach.py --symbols FILE` writes, for every compiled IR
declaration of the kernel image's modules, the C symbols it defines (its
function or constant variable, and its `_init_` initializer), the declaration,
the Lean constant it was compiled from and its class: `reached` from the
kernel image's roots, or outside them (`inline`, `derived`, `class2`,
`unreached`); and each module's initializer (`initializer`).  This script
reads the linked ELF's own symbol table with `llvm-nm` (the real tool, never a
parse of the image by hand), maps every defined symbol back through that file,
and compares the constants whose outside-graph declarations survive the
`--gc-sections` link with the platform's pin in
`scripts/kernel_image_survivors.json`, both ways: a survivor not pinned, and a
pin that no longer survives, each fail, so the list only shrinks (WS-KI's rows
shrink it).

It also asks the image whether every symbol the Rust side needs resolves: the
linked image may leave no symbol undefined, weak references included
(`llvm-nm --undefined-only`, the linker's own record of every reference no
object defined), and it reports how many of the `extern "C"` symbols the HAL
declares and its assembly does not define (`check_kernel_entry_exports.py`'s
derivation) the image defines, refusing an image that defines none.

Exits 77 (NOT RUN) when `llvm-nm` is missing, so an absent tool is not a pass.
"""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
PINS = REPO / "scripts" / "kernel_image_survivors.json"
OUTSIDE = ("inline", "derived", "class2", "unreached")
SKIP_EXIT = 77
sys.path.insert(0, str(REPO / "scripts"))


def llvm_nm() -> str | None:
    """The toolchain-pinned `llvm-nm`, the one every image gate reads with."""
    from check_fp_simd_free_objects import Unreadable, rust_llvm_tool
    try:
        return rust_llvm_tool("llvm-nm")
    except Unreadable:
        return None


def defined_symbols(nm: str, elf: Path) -> set[str]:
    """Every symbol the image defines (`llvm-nm --defined-only`)."""
    out = subprocess.run([nm, "--defined-only", "--format=just-symbols", str(elf)],
                         check=True, capture_output=True, text=True).stdout
    return {line.strip() for line in out.splitlines() if line.strip()}


def read_map(path: Path) -> dict[str, tuple[str, str, str]]:
    """symbol -> (declaration, constant, class); a malformed row is refused."""
    out: dict[str, tuple[str, str, str]] = {}
    for n, line in enumerate(path.read_text().splitlines(), 1):
        if not line:
            continue
        cells = line.split("\t")
        if len(cells) != 4 or cells[3] not in OUTSIDE + ("reached", "initializer", "classTwoRoot"):
            raise SystemExit(f"{path}:{n}: not a symbol row: {line!r}")
        out[cells[0]] = (cells[1], cells[2], cells[3])
    if not out:
        raise SystemExit(f"{path}: no symbol rows (a failed derivation is not an empty one)")
    return out


def survivors(defined: set[str], smap: dict[str, tuple[str, str, str]]) -> dict[str, str]:
    """constant -> class, for each outside-graph declaration a defined symbol
    belongs to (one constant may have several; the first class seen is kept,
    sorted for determinism)."""
    out: dict[str, str] = {}
    for sym in sorted(defined):
        row = smap.get(sym)
        if row and row[2] in OUTSIDE:
            out.setdefault(row[1], row[2])
    return out


def reconcile(found: dict[str, str], pinned: list[str], platform: str) -> list[str]:
    f, p = set(found), set(pinned)
    errs = [f"{platform}: survives in the linked image, not pinned: {c} ({found[c]})" for c in sorted(f - p)]
    errs += [f"{platform}: pinned, but no longer in the linked image: {c}" for c in sorted(p - f)]
    if len(p) != len(pinned):
        errs.append(f"{platform}: the pin names a constant twice")
    return errs


def rust_needs(defined: set[str], undefined: set[str]) -> tuple[list[str], int, int]:
    """The failures, the HAL's `extern "C"` declarations no HAL assembly
    defines, and how many of them the image defines."""
    import check_kernel_entry_exports as kee
    asm, _ = kee.hal_asm_providers()
    need = kee.hal_extern_declarations() - asm
    errs = [f"the linked image leaves `{s}` undefined" for s in sorted(undefined)]
    if not need:
        errs.append("no HAL extern declaration derived (a failed derivation is not an empty one)")
    have = len(need & defined)
    if need and not have:
        errs.append("the linked image defines none of the symbols the HAL declares")
    return errs, len(need), have


def self_test() -> int:
    smap = {"a": ("A", "A", "unreached"), "_init_a": ("A", "A", "unreached"),
            "b": ("B", "Bc", "derived"), "c": ("C", "C", "reached")}
    cases = [
        (survivors({"a", "c"}, smap) == {"A": "unreached"}, "a reached symbol is no survivor"),
        (survivors({"b"}, smap) == {"Bc": "derived"}, "a survivor is keyed by its constant"),
        (reconcile({"A": "unreached"}, [], "p") != [], "an unpinned survivor fails"),
        (reconcile({}, ["A"], "p") != [], "a stale pin fails"),
        (reconcile({"A": "unreached"}, ["A"], "p") == [], "an exact pin passes"),
        (reconcile({"A": "unreached"}, ["A", "A"], "p") != [], "a doubled pin fails"),
        (rust_needs({"lean_kernel_main"}, {"lean_handle_fault"})[0] != [], "an undefined reference fails"),
        (rust_needs(set(), set())[0] != [], "an image defining no HAL-declared symbol fails"),
        (rust_needs({"lean_kernel_main"}, set())[0] == [], "a resolved image passes"),
    ]
    bad = [w for ok, w in cases if not ok]
    for w in bad:
        print(f"self-test FAIL: {w}")
    print(f"kernel-image survivors self-test: {len(cases)} cases, {len(cases) - len(bad)} correct.")
    return 1 if bad else 0


def main(argv: list[str]) -> int:
    if argv[:1] == ["--self-test"]:
        return self_test()
    if len(argv) != 3 or argv[0] != "--platform":
        print("usage: check_kernel_image_survivors.py --platform rpi5|virt ELF", file=sys.stderr)
        return 2
    platform, elf = argv[1], Path(argv[2])
    nm = llvm_nm()
    if nm is None:
        print("check_kernel_image_survivors: llvm-nm not found (NOT RUN)", file=sys.stderr)
        return SKIP_EXIT
    import check_compiled_reach
    with tempfile.TemporaryDirectory() as tmp:
        sym = Path(tmp) / "symbols.tsv"
        rc = check_compiled_reach.main(["--symbols", str(sym)])
        if rc != 0:
            print("check_kernel_image_survivors: the compiled-reach gate failed", file=sys.stderr)
            return 1
        smap = read_map(sym)
    defined = defined_symbols(nm, elf)
    found = survivors(defined, smap)
    pins = json.loads(PINS.read_text()) if PINS.exists() else {}
    errs = reconcile(found, pins.get(platform, []), platform) if platform in pins else [f"{platform}: no pin"]
    from check_kernel_image import undefined_symbols
    missing, needed, have = rust_needs(defined, set(undefined_symbols(elf)))
    errs += missing
    lean_syms = sum(1 for s in defined if s in smap)
    print(f"{platform}: {len(defined)} symbols defined, {lean_syms} of them the Lean kernel's; "
          f"{len(found)} constants outside its roots' call graph survive; "
          f"{have} of the {needed} symbols the HAL declares are defined, and nothing is left undefined"
          if not missing else f"{platform}: {len(missing)} link failures")
    for e in errs:
        print(f"FAIL: {e}", file=sys.stderr)
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
