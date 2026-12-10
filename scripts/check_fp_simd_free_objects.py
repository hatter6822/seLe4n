#!/usr/bin/env python3
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
"""The kernel's AArch64 object code uses no FP/SIMD register.

`boot.S` traps every FP/SIMD access at EL0 and EL1 (`CPACR_EL1 := 0`), and
the trap frame saves general-purpose registers only.  Both are sound only if
the kernel itself never touches an FP/SIMD register: a vector instruction in
kernel code would trap and halt the core, and if the trap were ever lifted it
would silently overwrite the interrupted thread's `q0`-`q31`.  Rust's
`aarch64-unknown-none` target enables `neon` and `fp-armv8`, and the HAL
built for it carried 129 such instructions (vector zeroing, `d8`-`d15`
spills); the HAL is built for `aarch64-unknown-none-softfloat` instead.

This gate is the evidence rather than the flag: it disassembles each object
or archive named on the command line and refuses any instruction with an
FP/SIMD/SVE register operand (`v`, `q`, `d`, `s`, `h`, `b`, `z` registers)
or an `FPCR`/`FPSR` access.  It reads operands only -- symbol names in
`<...>` and `//` comments are dropped -- so a function called `copy_d8`
cannot trip it and an FP register cannot hide in one.

It fails closed on what it cannot read: an input that does not disassemble
as AArch64 ELF, or that yields no instructions at all, is refused, since a
file that could not be read and a clean file must not produce the same PASS.

The one exception (WS-BP BP7.9).  The lazy FP/SIMD switch has to move a
thread's FP context between its TCB and the registers, which only code that
names them can do.  `rust/sele4n-hal/src/fp_context.S` holds that code, in its
own section (`FP_CONTEXT_SECTION`), and exactly two of its routines
(`FP_CONTEXT_ROUTINES`) are exempt -- BY SYMBOL, reconciled both ways:

* an FP/SIMD instruction anywhere but inside an exempt routine still fails;
* an exempt routine found anywhere but in that section fails, since a routine
  moved out of its section is no longer the one `build.rs` pins;
* an exempt routine that names no FP/SIMD register is a stale exemption and
  fails, since an exemption nothing needs reads exactly like one that is used;
* an input holding the section must hold every exempt routine, and every
  function in the section is exempt or FP-free;
* the exempt set equals the set of global routines `fp_context.S` defines
  that name an FP/SIMD register, read from the source.

Data in text (WS-BP BP8.1).  `_start` begins with the arm64 Image header, 60
bytes of data after its first branch, which llvm-objdump prints as `.word`
lines carrying raw bytes.  Those are read as data rather than instructions, and
admitted only inside the first 64 bytes of `_start` (`IMAGE_HEADER_BYTES`); a
data word anywhere else in executable code is a finding.

Scope.  It decides the files it is handed.  The linked image additionally
contains whatever members of the target's `compiler_builtins` the link pulls
in, and that library is **not** FP-free even for the softfloat target (its
complex-arithmetic helpers and `__negsf2` / `__negdf2` use `d` registers), so
the image-level runs decide what was actually linked: the cross lane's over
the HAL-only image (WS-BP BP5.1) and the Lean archive lane's over the image
that carries the Lean kernel (BP5.2).

    check_fp_simd_free_objects.py [--objdump PATH] FILE...
    check_fp_simd_free_objects.py --self-test
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent

# An FP/SIMD/SVE register operand, or an FP control/status register.  The
# lookbehind refuses a register-like fragment inside a longer token (`#0x1d0`,
# `x1d`), and the lookahead refuses one that continues (`at s1e1r` names an
# address-translation operation, not the register `s1`).  `p0`-`p15` are the
# SVE predicate registers (the v0.36.2 audit: a predicate-only SVE instruction
# such as `ptrue p0.b` names no `z` register).
FP_OPERAND = re.compile(r"(?<![\w.#])(?:[vqdshbzp]\d{1,2}(?:\.\w+)?|fpcr|fpsr)(?!\w)")

# SVE/SME instructions that touch FP/SIMD state through NO register operand:
# `setffr` writes the first-fault register, `smstart`/`smstop` switch the
# streaming SVE mode and zero the vector registers, `wrffr`/`rdffr` move the
# FFR (their operand form is a `p` register, caught above).  Matched on the
# mnemonic, since the operand scan cannot see them (the v0.36.2 audit).
FP_MNEMONICS = frozenset({"setffr", "smstart", "smstop", "wrffr", "rdffr", "rdffrs"})

# An instruction the disassembler could not decode.  It is refused rather than
# counted clean: an undecodable word in executable code cannot be shown to be
# FP-free, and "could not read" must not produce the PASS a clean file does
# (the v0.36.2 audit; the release objects hold none today, so a data word in a
# text section is a change this gate then reports rather than reads past).
UNKNOWN_MNEMONIC = "<unknown>"

# WS-BP BP7.9: the lazy FP/SIMD switch's routines, the only kernel code that
# may name an FP/SIMD register, and the section they must live in.
FP_CONTEXT_ROUTINES = frozenset({"sele4n_fp_save_context", "sele4n_fp_load_context"})
FP_CONTEXT_SECTION = ".text.sele4n_fp_context"
FP_CONTEXT_SOURCE = REPO / "rust" / "sele4n-hal" / "src" / "fp_context.S"
SECTION = re.compile(r"^Disassembly of section (\S+):$")

# `  1c:\tmnemonic\toperands` -- llvm-objdump's instruction line with
# `--no-show-raw-insn`.  The optional `<...>:` form is a function header.
INSTRUCTION = re.compile(r"^\s*[0-9a-f]+:\s+(\S+)(?:\s+(.*))?$")
FUNCTION = re.compile(r"^([0-9a-f]+) <(.+)>:$")

# WS-BP BP8.1: a data word in a text section -- what llvm-objdump prints, raw
# bytes and all, for bytes the assembler's mapping symbols mark as data.  Read
# as data rather than as an instruction (its raw bytes are not operands: `00 b0
# 05 04` is not the register `b0`), and admitted in ONE place: the arm64 Image
# header, the first `IMAGE_HEADER_BYTES` of `_start` (`boot.S`, pinned word for
# word by `build.rs`'s `IMAGE_HEADER`).  Any other data word in executable code
# is a finding, since this gate cannot show it is never executed.
DATA_WORD = re.compile(r"^\s*([0-9a-f]+):\s+(?:[0-9a-f]{2} )+\s*\.(?:byte|short|word|quad)\s")
IMAGE_HEADER_FUNCTION = "_start"
IMAGE_HEADER_BYTES = 0x40
FILE_FORMAT = re.compile(r"file format (\S+)")
AARCH64_FORMAT = "elf64-littleaarch64"


class Unreadable(Exception):
    """A file the gate cannot decide."""


def operands_of(text: str) -> str:
    """The operand field with symbol annotations and comments removed."""
    return re.sub(r"<[^>]*>", "", text).split("//", 1)[0]


def fp_findings(disassembly: str) -> tuple[int, list[str]]:
    """(instructions read, FP/SIMD findings) for one `llvm-objdump -d` output.

    Raises `Unreadable` when a member's format is not AArch64 ELF or when no
    instruction was read at all.  An FP/SIMD instruction inside an exempt
    routine (`FP_CONTEXT_ROUTINES`) that sits in `FP_CONTEXT_SECTION` is not a
    finding; the exemption's own relations are findings when they fail."""
    formats = FILE_FORMAT.findall(disassembly)
    if not formats:
        raise Unreadable("no `file format` line: the input did not disassemble")
    foreign = sorted({f for f in formats if f != AARCH64_FORMAT})
    if foreign:
        raise Unreadable(f"not AArch64 ELF: {', '.join(foreign)}")
    count = 0
    findings: list[str] = []
    function = "?"
    function_start = 0
    section = "?"
    fp_in: dict[str, int] = {}
    in_section: set[str] = set()
    section_seen = False
    for line in disassembly.splitlines():
        sec = SECTION.match(line.strip())
        if sec:
            section = sec.group(1)
            section_seen = section_seen or section == FP_CONTEXT_SECTION
            continue
        header = FUNCTION.match(line)
        if header:
            function_start = int(header.group(1), 16)
            function = header.group(2)
            if section == FP_CONTEXT_SECTION:
                in_section.add(function)
            if function in FP_CONTEXT_ROUTINES:
                fp_in.setdefault(function, 0)
                if section != FP_CONTEXT_SECTION:
                    findings.append(
                        f"{function}: an exempt FP/SIMD routine outside {FP_CONTEXT_SECTION} "
                        f"(in {section})"
                    )
            continue
        data = DATA_WORD.match(line)
        if data:
            offset = int(data.group(1), 16) - function_start
            if function != IMAGE_HEADER_FUNCTION or not 0 <= offset < IMAGE_HEADER_BYTES:
                findings.append(f"{function}: a data word in executable code outside the "
                                f"arm64 Image header: {line.strip()}")
            continue
        insn = INSTRUCTION.match(line)
        if not insn:
            continue
        count += 1
        mnemonic = insn.group(1)
        operands = operands_of(insn.group(2) or "")
        if mnemonic == UNKNOWN_MNEMONIC:
            raise Unreadable(f"an undecodable word in {function}: {line.strip()}")
        if mnemonic.split(".", 1)[0] in FP_MNEMONICS or FP_OPERAND.search(operands):
            if function in FP_CONTEXT_ROUTINES and section == FP_CONTEXT_SECTION:
                fp_in[function] += 1
            else:
                findings.append(f"{function}: {mnemonic} {operands.strip()}")
    if count == 0:
        raise Unreadable("no instructions disassembled")
    for routine, used in sorted(fp_in.items()):
        if used == 0:
            findings.append(f"{routine}: a stale exemption -- it names no FP/SIMD register")
    if section_seen:
        for routine in sorted(FP_CONTEXT_ROUTINES - in_section):
            findings.append(f"{routine}: missing from {FP_CONTEXT_SECTION}")
    return count, findings


def source_fp_routines(text: str) -> set[str]:
    """The global routines of `fp_context.S` that name an FP/SIMD register --
    what the exemption must equal.  A routine is a label declared `.global`;
    its body runs to the next such label."""
    code = "\n".join(line.split("//", 1)[0] for line in text.splitlines())
    globals_ = set(re.findall(r"^\s*\.global\s+(\w+)", code, re.MULTILINE))
    routines: set[str] = set()
    current = None
    for line in code.splitlines():
        label = re.match(r"^\s*(\w+):", line)
        if label and label.group(1) in globals_:
            current = label.group(1)
            continue
        stripped = line.strip()
        if current and stripped and not stripped.startswith("."):
            parts = stripped.split(None, 1)
            operands = parts[1] if len(parts) > 1 else ""
            if parts[0].lower() in FP_MNEMONICS or FP_OPERAND.search(operands.lower()):
                routines.add(current)
    return routines


def exemption_reconciled(text: str) -> list[str]:
    """Where the pinned exemption and the source disagree; `[]` when equal."""
    found = source_fp_routines(text)
    out = []
    for r in sorted(found - FP_CONTEXT_ROUTINES):
        out.append(f"fp_context.S's `{r}` names an FP/SIMD register and is not exempt")
    for r in sorted(FP_CONTEXT_ROUTINES - found):
        out.append(f"`{r}` is exempt and fp_context.S defines no such FP routine")
    if f".section {FP_CONTEXT_SECTION}" not in text:
        out.append(f"fp_context.S does not open {FP_CONTEXT_SECTION}")
    return out


def rust_llvm_tool(name: str) -> str:
    """A tool from the toolchain-pinned `llvm-tools` component (rustup), else PATH.

    One owner for "which LLVM binutil does a gate read object code with", so
    the FP gate and the Lean cross-archive driver cannot disagree about it."""
    rustc = shutil.which("rustc")
    if rustc:
        try:
            sysroot = subprocess.run(
                [rustc, "--print", "sysroot"], cwd=REPO / "rust",
                capture_output=True, text=True, check=True,
            ).stdout.strip()
            host = subprocess.run(
                [rustc, "-vV"], cwd=REPO / "rust",
                capture_output=True, text=True, check=True,
            ).stdout
            triple = re.search(r"^host: (\S+)$", host, re.MULTILINE)
            if triple:
                pinned = Path(sysroot) / "lib/rustlib" / triple.group(1) / "bin" / name
                if pinned.is_file():
                    return str(pinned)
        except (OSError, subprocess.CalledProcessError):
            pass
    found = shutil.which(name)
    if found:
        return found
    raise Unreadable(
        f"no {name}: install the `llvm-tools` component "
        f"(listed in rust/rust-toolchain.toml) or put {name} on PATH"
    )


def default_objdump() -> str:
    """The toolchain-pinned `llvm-objdump` (rustup's `llvm-tools`), else PATH."""
    return rust_llvm_tool("llvm-objdump")


def disassemble(objdump: str, path: Path) -> str:
    if not path.is_file():
        raise Unreadable(f"{path}: no such file")
    result = subprocess.run(
        [objdump, "-d", "--no-show-raw-insn", str(path)],
        capture_output=True, text=True,
    )
    if result.returncode != 0:
        raise Unreadable(f"{path}: llvm-objdump exited {result.returncode}: "
                         f"{result.stderr.strip()[:300]}")
    return result.stdout


def check(paths: list[Path], objdump: str) -> int:
    # The tool is named in the output: `rust_llvm_tool` prefers the
    # toolchain's pinned `llvm-tools` and falls back to PATH, and which one
    # decided is part of the verdict (the v0.36.2 audit).
    print(f"disassembling with {objdump}")
    failed = False
    try:
        source = FP_CONTEXT_SOURCE.read_text()
    except OSError as exc:
        print(f"FAIL: cannot read {FP_CONTEXT_SOURCE}: {exc}")
        return 1
    for problem in exemption_reconciled(source):
        print(f"FAIL exemption: {problem}")
        failed = True
    for path in paths:
        try:
            count, findings = fp_findings(disassemble(objdump, path))
        except Unreadable as exc:
            print(f"FAIL {path}: cannot decide -- {exc}")
            failed = True
            continue
        if findings:
            failed = True
            print(f"FAIL {path}: {len(findings)} FP/SIMD instruction(s) in {count}:")
            for finding in findings[:40]:
                print(f"    {finding}")
            if len(findings) > 40:
                print(f"    ... and {len(findings) - 40} more")
        else:
            print(f"PASS {path}: {count} instructions, no FP/SIMD register operand")
    return 1 if failed else 0


# ---------------------------------------------------------------------------
# Self-test.  Every refused case keeps an FP register in the instruction and
# every accepted case keeps a register-like TOKEN outside the operands, so a
# scanner that matched text rather than operands fails one or the other.
# ---------------------------------------------------------------------------

HEADER = "\nlib.o:\tfile format elf64-littleaarch64\n\nDisassembly of section .text:\n\n"


def _disasm(*lines: str, header: str = HEADER) -> str:
    body = "\n".join(f"      {i * 4:x}:      \t{line}" for i, line in enumerate(lines))
    return f"{header}0000000000000000 <f>:\n{body}\n"


_REFUSED = [
    ("vector zeroing", "movi\tv0.2d, #0000000000000000"),
    ("q-register pair store", "stp\tq0, q1, [sp, #0x60]"),
    ("d-register spill", "stp\td9, d8, [sp, #0x80]"),
    ("single-precision move", "fmov\ts0, w1"),
    ("half-precision", "fcvt\th1, s0"),
    ("byte lane", "mov\tb2, v3.b[1]"),
    ("SIMD lane load", "ld1\t{ v0.b }[0], [x0]"),
    ("SVE register", "add\tz0.d, z1.d, z2.d"),
    ("FPCR read", "mrs\tx0, fpcr"),
    ("FPSR write", "msr\tfpsr, x1"),
    ("register after a symbol", "adr\tx0, <sym>\n      9:      \tfmov\td0, x0"),
    ("SVE predicate register", "ptrue\tp0.b"),
    ("SVE predicate move", "mov\tp1.b, p0.b"),
    ("operand-free SVE instruction", "setffr"),
    ("streaming-mode switch", "smstart\tsm"),
]

_ACCEPTED = [
    ("symbol named exactly like a register", "bl\t0x40 <d8>"),
    ("symbol containing a register name", "bl\t0x40 <copy_d8>"),
    ("address-translation operation", "at\ts1e1r, x0"),
    ("register only in a comment", "mov\tx0, #-0x8000000000000000 // =d0"),
    ("hex immediate", "add\tx1, x1, #0x1d0"),
    ("encoded system register", "msr\tS3_0_C1_C0_2, xzr"),
    ("condition code", "b.hs\t0x20 <.L_loop>"),
    ("general registers", "stp\tx29, x30, [sp, #-0x10]!"),
    ("system register name", "msr\tcpacr_el1, xzr"),
    ("a symbol named like a predicate register", "bl\t0x40 <p0>"),
    ("a mnemonic that merely starts like one", "smsubl\tx0, w1, w2, x3"),
]


def self_test() -> int:
    failures: list[str] = []
    for label, insn in _REFUSED:
        _, findings = fp_findings(_disasm("mov\tx0, x1", insn))
        if not findings:
            failures.append(f"refused case accepted: {label}")
    for label, insn in _ACCEPTED:
        _, findings = fp_findings(_disasm(insn))
        if findings:
            failures.append(f"accepted case refused: {label}: {findings}")
    for label, text in [
        ("no format line", "0000000000000000 <f>:\n      0:      \tret\n"),
        ("foreign format", _disasm("ret", header=HEADER.replace(AARCH64_FORMAT, "elf64-x86-64"))),
        ("mixed formats", _disasm("ret") + HEADER.replace(AARCH64_FORMAT, "elf64-x86-64")),
        ("no instructions", HEADER),
        ("an undecodable word", _disasm("ret", "<unknown>")),
    ]:
        try:
            fp_findings(text)
        except Unreadable:
            continue
        failures.append(f"unreadable input decided: {label}")
    # WS-BP BP8.1: the Image header's data words, and each relation that
    # admits them broken while the data word is kept.
    def header_image(name: str, first_data_at: int) -> str:
        lines = [f"   80000:      \tb\t0x80040 <{name}+0x40>"]
        for i, raw in enumerate(["00 b0 05 04", "41 52 4d 64"]):
            addr = 0x80000 + first_data_at + 4 * i
            lines.append(f"   {addr:x}: {raw}  \t.word\t0x0")
        lines.append("   80040:      \tbl\t0x80138 <x>")
        return f"{HEADER}0000000000080000 <{name}>:\n" + "\n".join(lines) + "\n"
    if fp_findings(header_image("_start", 0x10))[1]:
        failures.append(f"the Image header was refused: {fp_findings(header_image('_start', 0x10))[1]}")
    if not fp_findings(header_image("secondary_entry", 0x10))[1]:
        failures.append("a data word outside `_start` was admitted")
    if not fp_findings(header_image("_start", 0x3c))[1]:
        failures.append("a data word past the Image header's 64 bytes was admitted")
    count, findings = fp_findings(_disasm("ret", "stp\tq0, q1, [sp]", "stp\td8, d9, [sp]"))
    if count != 3 or len(findings) != 2:
        failures.append(f"counts wrong: {count} instructions, {len(findings)} findings")
    # WS-BP BP7.9: the by-symbol exemption, and each of its relations broken
    # while the FP instruction is kept.
    def fp_section(*functions: tuple[str, list[str]], section: str = FP_CONTEXT_SECTION) -> str:
        body = ""
        for name, lines in functions:
            insns = "\n".join(f"      {i * 4:x}:      \t{ln}" for i, ln in enumerate(lines))
            body += f"0000000000000000 <{name}>:\n{insns}\n\n"
        return f"{HEADER.replace('.text', section)}{body}"
    exempt_ok = fp_section(
        ("sele4n_fp_save_context", ["stp\tq0, q1, [x0]", "ret"]),
        ("sele4n_fp_load_context", ["ldp\tq0, q1, [x0]", "ret"]),
        ("sele4n_fp_trap_arm", ["msr\tcpacr_el1, xzr", "ret"]),
    )
    if fp_findings(exempt_ok)[1]:
        failures.append(f"the exempt routines were refused: {fp_findings(exempt_ok)[1]}")
    for label, text in [
        ("an FP register in an unexempt routine of the section", fp_section(
            ("sele4n_fp_save_context", ["stp\tq0, q1, [x0]"]),
            ("sele4n_fp_load_context", ["ldp\tq0, q1, [x0]"]),
            ("sele4n_fp_trap_arm", ["fmov\td0, x0"]))),
        ("an exempt routine moved out of its section", fp_section(
            ("sele4n_fp_save_context", ["stp\tq0, q1, [x0]"]), section=".text")),
        ("a stale exemption", fp_section(
            ("sele4n_fp_save_context", ["ret"]),
            ("sele4n_fp_load_context", ["ldp\tq0, q1, [x0]"]))),
        ("an exempt routine missing from its section", fp_section(
            ("sele4n_fp_save_context", ["stp\tq0, q1, [x0]"]))),
        ("a routine named like one but a suffix longer", fp_section(
            ("sele4n_fp_save_context", ["stp\tq0, q1, [x0]"]),
            ("sele4n_fp_load_context", ["ldp\tq0, q1, [x0]"]),
            ("sele4n_fp_save_context2", ["stp\tq2, q3, [x0]"]))),
    ]:
        if not fp_findings(text)[1]:
            failures.append(f"refused exemption case accepted: {label}")
    good_src = (".section .text.sele4n_fp_context\n.global sele4n_fp_save_context\n"
                "sele4n_fp_save_context:\n    stp q0, q1, [x0]\n.global sele4n_fp_load_context\n"
                "sele4n_fp_load_context:\n    ldp q0, q1, [x0]\n.global sele4n_fp_trap_arm\n"
                "sele4n_fp_trap_arm:\n    msr cpacr_el1, xzr\n")
    if exemption_reconciled(good_src):
        failures.append(f"a reconciled source was refused: {exemption_reconciled(good_src)}")
    for label, text in [
        ("a third FP routine the pin does not name",
         good_src.replace("msr cpacr_el1, xzr", "fmov d0, x0")),
        ("an exempt routine the source no longer defines",
         good_src.replace("sele4n_fp_load_context", "sele4n_fp_restore_context")),
        ("the routines outside their section",
         good_src.replace(".section .text.sele4n_fp_context", ".section .text")),
    ]:
        if not exemption_reconciled(text):
            failures.append(f"refused source case accepted: {label}")
    for failure in failures:
        print(f"FAIL self-test: {failure}")
    total = len(_REFUSED) + len(_ACCEPTED) + 6 + 1 + 5 + 1 + 3
    if failures:
        return 1
    print(f"check_fp_simd_free_objects self-test: {total} cases passed")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--objdump", help="llvm-objdump to use")
    parser.add_argument("files", nargs="*", type=Path)
    args = parser.parse_args()
    if args.self_test:
        return self_test()
    if not args.files:
        parser.error("no files to check (a gate over nothing decides nothing)")
    try:
        objdump = args.objdump or default_objdump()
    except Unreadable as exc:
        print(f"FAIL: {exc}")
        return 1
    return check(args.files, objdump)


if __name__ == "__main__":
    sys.exit(main())
