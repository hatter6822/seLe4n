#!/usr/bin/env python3
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
"""Build `libsele4n.a`: the kernel's Lean object code for the bare-metal target.

WS-BP BP1.  The archive holds the C Lean emits for exactly the modules the
production root `SeLe4n` imports -- its own package modules and the `Init` /
`Std` modules they reach -- compiled freestanding for
`aarch64-unknown-none` with the soft-float ABI the HAL is built with.  It is
what `rust/sele4n-hal/src/boot.rs` asserts is linked; BP2 supplies the
runtime and the libc surface it leaves unresolved, and BP5 links the image.

Every set the build depends on is derived, and each derivation is checked
against an independent answer before anything is compiled:

  * **The closure is the elaborator's.**  A probe imports `SeLe4n` and prints
    `Environment.header.moduleNames`.  Its package half must equal Lake's own
    `SeLe4n:modules` query, it may contain nothing outside `SeLe4n` / `Init` /
    `Std` (the elaborator, `Lean.*`, must not reach the image), and it must be
    disjoint from `scripts/staged_module_allowlist.txt` and `SeLe4n.Testing.*`.
  * **Package C is Lake's `c` facet**, built for exactly those modules, and
    **stdlib C is regenerated** from the toolchain's own sources by the
    toolchain's own `lean -c` -- the toolchain ships `libInit.a` / `libStd.a`
    for the host but no C.  Each generated file's `// Module:` header must name
    the module it was generated for.
  * **The allocator is a relation, not a flag.**  `lean.h`'s inline allocation
    paths are selected by `<lean/config.h>`; the kernel's copy
    (`rust/sele4n-hal/lean_include/lean/config.h`) must be the toolchain's with
    `LEAN_MIMALLOC` replaced by `LEAN_SMALL_ALLOCATOR` and nothing else, and
    the archive must then reference `lean_alloc_small` and no `mi_*` symbol --
    which is what shows the shim was the header actually read.
  * **The compile is the toolchain's clang** (the compiler `leanc` uses),
    `-ffreestanding -nostdlibinc`, `-mgeneral-regs-only -mabi=aapcs-soft`
    (Rust's `aarch64-unknown-none-softfloat`: `+v8a,+strict-align,-neon`,
    static relocation), `-Werror`.  `-mabi=aapcs-soft` is not decoration:
    without it clang 19 refuses a `double` parameter under
    `-mgeneral-regs-only`, and with it a `double` travels in general registers
    exactly as a soft-float Rust caller passes it.
  * **The archive is checked, not trusted.**  Every object defines exactly one
    module initializer; the initializers defined are exactly one per closure
    module and every initializer referenced is defined; no symbol is defined
    twice; each regenerated stdlib module defines exactly the global symbols
    the toolchain's own object for that module defines; and
    `scripts/check_fp_simd_free_objects.py` finds no FP/SIMD register operand.

Output (under `.lake/build/aarch64-unknown-none-softfloat/`):

  libsele4n.a              the archive, members sorted, deterministic headers
  libsele4n.unresolved     the symbols it references and does not define --
                           BP2.2's input, derived here rather than guessed
  libsele4n.roots.ld       `EXTERN(...)`: the library initializer and every
                           production `@[export]`, the roots of the reachable
                           link below and of the kernel image's link (BP5.2),
                           which reads this same file
  stdlib-c/<githash>/      the regenerated stdlib C, cached per toolchain
  obj/                     the objects, each keyed on its C's content and
                           all on the toolchain, flags and shim headers
  libsele4n.provenance     what this archive was built from: the git tree
                           of the whole working tree (`tree_digest`, no
                           list of inputs), and the SHA-256 of the archive
                           and roots script themselves.  Written
                           only when every check passed; `--check-fresh`
                           recomputes both and refuses on any
                           difference, so an image linked from it is the tree
                           it claims to be

    build_lean_aarch64_archive.py [--jobs N]
    build_lean_aarch64_archive.py --self-test
    build_lean_aarch64_archive.py --check-fresh
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent
REPO = SCRIPTS.parent
sys.path.insert(0, str(SCRIPTS))

import check_fp_simd_free_objects as fp_gate  # noqa: E402
import check_kernel_entry_exports as entry_gate  # noqa: E402

ROOT_MODULE = "SeLe4n"
# WS-ZA ZA5.13: the allocation exerciser's library root, outside `ROOT_MODULE`'s
# closure, and the Lake library that names it.  Its modules beyond the kernel's
# closure are a second archive with their own roots, which only the exerciser
# image links, so the shipped images carry none of it.
EXERCISER_ROOT_MODULE = "SeLe4n.Platform.Exerciser"
EXERCISER_LIBRARY = "SeLe4nExerciser"
PACKAGE_PREFIX = "SeLe4n"
STDLIB_PREFIXES = ("Init", "Std")
TESTING_PREFIX = "SeLe4n.Testing"
OUT_DIR = REPO / ".lake/build/aarch64-unknown-none-softfloat"
ARCHIVE = OUT_DIR / "libsele4n.a"
UNRESOLVED_REPORT = OUT_DIR / "libsele4n.unresolved"
# WS-BP BP5.2: the link's roots, as the linker script both links read.
ROOTS_SCRIPT = OUT_DIR / "libsele4n.roots.ld"
EXERCISER_ARCHIVE = OUT_DIR / "libsele4n_exerciser.a"
EXERCISER_ROOTS_SCRIPT = OUT_DIR / "libsele4n_exerciser.roots.ld"
PROVENANCE = OUT_DIR / "libsele4n.provenance"
HAL_BUILD_SCRIPT = REPO / "rust/sele4n-hal/build.rs"
SHIM_INCLUDE = REPO / "rust/sele4n-hal/lean_include"
STAGED_ALLOWLIST = SCRIPTS / "staged_module_allowlist.txt"
INITIALIZER = re.compile(r"^initialize_\w+$")

# The toolchain's `config.h` macros this build has classified.  A macro the
# toolchain adds and this table does not name stops the build: an
# unclassified configuration switch is one the shim silently drops.
CONFIG_KNOWN = frozenset({"LEAN_MIMALLOC", "LEAN_IS_STAGE0"})
CONFIG_DROPPED = frozenset({"LEAN_MIMALLOC"})
CONFIG_ADDED = {"LEAN_SMALL_ALLOCATOR": ""}
ALLOCATOR_ENTRY = "lean_alloc_small"
# The small-allocator API `lean.h` declares for `LEAN_SMALL_ALLOCATOR`.  The
# toolchain's host runtime is built with mimalloc and defines none of it, so
# whichever of these the archive calls is BP2.1's to provide.
ALLOCATOR_API = frozenset({"lean_alloc_small", "lean_free_small", "lean_small_mem_size"})
RUST_TARGET = "aarch64-unknown-none-softfloat"

# Who provides each unresolved symbol, in the order a symbol is attributed.
# Every class is DERIVED from the provider's own object code or declarations,
# and a symbol no class accounts for stops the build.
PROVIDERS = (
    ("allocator", "the small-allocator API the kernel's config.h selects -- the HAL's lean_heap defines it (BP2.1)"),
    ("hal", "declared @[extern] by a production kernel module -- the HAL's object code defines it"),
    ("runtime", "defined by the kernel's own Lean runtime -- the HAL's lean_runtime module (BP2.2)"),
    ("compiler-builtins", f"defined by Rust's compiler_builtins for {RUST_TARGET} (linked at BP5)"),
    ("unreachable", "an upstream runtime function or stdlib @[extern] the kernel's runtime does not define; "
                    "the reachable link proves no initializer or kernel entry names it"),
)
# The one upstream runtime entry the kernel's runtime defines that upstream's
# runtime does not: libm's `pow` / `powf`, which `Float.pow` is.  The kernel's
# definitions are fail-closed and strong, and override compiler_builtins' weak
# ones by the linker's own rule.
LIBM_OVERRIDES = frozenset({"pow", "powf"})
MIMALLOC_SYMBOL = re.compile(r"^_?mi_")

# Diagnostics Lean's C generator produces by construction, each with the only
# shape an instance may have.  Every other diagnostic fails the compile
# (`-Werror`), and an instance of one of these that does not match its shape
# fails the census, so "understood" is checked per instance, not asserted.
#
#   unused-but-set-variable -- an IR temporary `x_N` whose value is discarded.
#     Dropping it skips no reference-count decrement only if it holds no heap
#     object, and `check_dropped_values` proves that per instance from clang's
#     AST and Lean's IR (`classify_dropped`).  The generator's own file header
#     disables this diagnostic for GCC; its clang branch predates clang's
#     implementation of it.
#   unused-variable -- `res` in the initializer of a module with no imports
#     (`Init.Prelude`): declared for the per-import checks there are none of,
#     and never assigned, which the same check proves.
GENERATOR_DIAGNOSTICS = {
    "unused-but-set-variable": re.compile(r"^variable 'x_\d+' set but not used$"),
    "unused-variable": re.compile(r"^unused variable 'res'$"),
}
CLANG_SUMMARY = re.compile(r"^\d+ warnings? generated\.$")
DIAGNOSED_NAME = re.compile(r"'(?P<name>[^']+)'")

# What a dropped value may be, by `classify_dropped`.  The C types are clang's
# own spelling (`desugaredQualType`, else `qualType`); the IR types are
# `IRType`'s `toString`.  A value of an `UNBOXED_IR` type is a scalar or a
# tagged pointer (`lean_box`), which owes no reference count: `tagged` is a
# boxed scalar, `void` and `◾` the erased unit and irrelevant value
# (`lean_box(0)`).  `obj` and `tobj` are refused: such a value may be a heap
# object, and dropping it leaks a reference.
SCALAR_C_TYPES = frozenset({
    "_Bool", "char", "signed char", "unsigned char", "short", "unsigned short",
    "int", "unsigned int", "long", "unsigned long", "long long",
    "unsigned long long", "float", "double",
})
OBJECT_C_TYPES = frozenset({"lean_object *", "struct lean_object *"})
UNBOXED_IR = frozenset({"u8", "u16", "u32", "u64", "usize", "float", "float32",
                        "tagged", "void", "◾"})
DROPPED_CLASSES = ("scalar", "boxed", "unboxed-call", "unboxed-binding", "unset")
DIAGNOSTIC = re.compile(r"^(?P<loc>\S+?:\d+:\d+): (?P<sev>warning|error): (?P<msg>.*?) \[(?P<flags>-W[^\]]*)\]$")


# The probe the closure is read from, as a named template with one sentinel
# (the tree's canonical probe spelling: probe text reaches Lean through a
# template and `.replace` over literals).  `loadExts := false`: the question is
# which modules are imported, not what their extensions contain.
CLOSURE_PROBE_TEMPLATE = """import Lean
open Lean

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `@ROOT@ }] {} (loadExts := false)
  for m in env.header.moduleNames do
    IO.println m
  return 0
"""


class Refused(Exception):
    """A condition the build refuses to continue past."""


def run(argv: list[str], **kw) -> subprocess.CompletedProcess:
    result = subprocess.run(argv, capture_output=True, text=True, **kw)
    if result.returncode != 0:
        raise Refused(f"`{' '.join(argv[:4])} …` exited {result.returncode}:\n"
                      f"{(result.stderr or result.stdout).strip()[-2000:]}")
    return result


# ---------------------------------------------------------------------------
# Toolchain
# ---------------------------------------------------------------------------

def toolchain() -> dict[str, str]:
    """The pinned Lean toolchain: prefix, version, githash, clang, llvm-ar."""
    pinned = (REPO / "lean-toolchain").read_text().strip()
    wanted = re.search(r"v(\d+\.\d+\.\d+\S*)$", pinned)
    if not wanted:
        raise Refused(f"lean-toolchain names no version: {pinned!r}")
    version = run(["lean", "--version"], cwd=REPO).stdout
    if f"version {wanted.group(1)}," not in version:
        raise Refused(f"`lean` is not the pinned {pinned}: {version.strip()}")
    prefix = Path(run(["lean", "--print-prefix"], cwd=REPO).stdout.strip())
    githash = run(["lean", "--githash"], cwd=REPO).stdout.strip()
    tools = {"clang": prefix / "bin/clang", "llvm-ar": prefix / "bin/llvm-ar"}
    for name, path in tools.items():
        if not path.is_file():
            raise Refused(f"the toolchain ships no {name} at {path}")
    return {"prefix": str(prefix), "githash": githash, "version": wanted.group(1),
            "clang": str(tools["clang"]), "llvm-ar": str(tools["llvm-ar"])}


def compile_flags(tc: dict[str, str]) -> list[str]:
    prefix = Path(tc["prefix"])
    return [
        "--target=aarch64-unknown-none-elf", "-march=armv8-a",
        "-mgeneral-regs-only", "-mabi=aapcs-soft", "-mstrict-align",
        "-mno-outline-atomics", "-fno-pic",
        "-ffreestanding", "-nostdlibinc",
        "-isystem", str(prefix / "include/clang"),
        "-I", str(SHIM_INCLUDE),
        "-isystem", str(prefix / "include"),
        "-O3", "-DNDEBUG", "-fwrapv", "-fvisibility=hidden",
        "-ffunction-sections", "-fdata-sections",
        "-Wall", "-Wextra", "-Werror",
        # One line per diagnostic, so the census reads every line of stderr
        # rather than guessing which lines are source excerpts.
        "-fno-caret-diagnostics",
        # The two shapes the generator emits by construction are warnings, not
        # errors, and `GENERATOR_DIAGNOSTICS` then classifies every instance:
        # anything else is still an error, and an instance of these two that is
        # not the generator's shape is refused by the census.
        *(f"-Wno-error={d}" for d in GENERATOR_DIAGNOSTICS),
    ]


# ---------------------------------------------------------------------------
# The closure
# ---------------------------------------------------------------------------

def elaborator_closure(root: str = ROOT_MODULE) -> list[str]:
    closure_probe = CLOSURE_PROBE_TEMPLATE.replace("@ROOT@", root)
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "closure_probe.lean"
        probe.write_text(closure_probe)
        out = run(["lake", "env", "lean", "--run", str(probe)], cwd=REPO).stdout
    return [line.strip() for line in out.splitlines() if line.strip()]


def lake_modules(library: str = ROOT_MODULE) -> list[str]:
    out = run(["lake", "query", f"{library}:modules"], cwd=REPO).stdout
    return [line.strip() for line in out.splitlines() if line.strip()]


def staged_modules() -> set[str]:
    staged = set()
    for line in STAGED_ALLOWLIST.read_text().splitlines():
        entry = line.split("#", 1)[0].strip()
        if entry:
            staged.add(entry)
    if not staged:
        raise Refused(f"{STAGED_ALLOWLIST} lists no module: a partition over nothing decides nothing")
    return staged


def module_family(module: str, prefixes: tuple[str, ...]) -> str | None:
    for prefix in prefixes:
        if module == prefix or module.startswith(prefix + "."):
            return prefix
    return None


def classify_closure(closure: list[str], lake: list[str],
                     staged: set[str]) -> tuple[list[str], list[str]]:
    """(package modules, stdlib modules), or `Refused` naming every violation."""
    problems: list[str] = []
    if len(set(closure)) != len(closure):
        problems.append("the elaborator reported a module twice")
    if ROOT_MODULE not in closure:
        problems.append(f"the closure does not contain its root {ROOT_MODULE}")
    package, stdlib, foreign = [], [], []
    for module in closure:
        family = module_family(module, (PACKAGE_PREFIX,) + STDLIB_PREFIXES)
        if family == PACKAGE_PREFIX:
            package.append(module)
        elif family is not None:
            stdlib.append(module)
        else:
            foreign.append(module)
    if foreign:
        problems.append("modules outside SeLe4n/Init/Std reach the image: "
                        + ", ".join(sorted(foreign)[:12]))
    if set(package) != set(lake):
        only_elab = sorted(set(package) - set(lake))
        only_lake = sorted(set(lake) - set(package))
        problems.append(f"the elaborator and Lake disagree about the package closure: "
                        f"elaborator-only {only_elab[:8]}, Lake-only {only_lake[:8]}")
    leaked = sorted(set(package) & staged)
    if leaked:
        problems.append(f"staged modules reach the image: {leaked[:8]}")
    testing = sorted(m for m in package if module_family(m, (TESTING_PREFIX,)))
    if testing:
        problems.append(f"testing modules reach the image: {testing[:8]}")
    if problems:
        raise Refused("; ".join(problems))
    return sorted(package), sorted(stdlib)


# ---------------------------------------------------------------------------
# C sources
# ---------------------------------------------------------------------------

MODULE_HEADER = re.compile(r"^// Module: (\S+)$", re.MULTILINE)


def header_module(text: str) -> str | None:
    match = MODULE_HEADER.search(text[:4096])
    return match.group(1) if match else None


def package_c(module: str) -> Path:
    return REPO / ".lake/build/ir" / (module.replace(".", "/") + ".c")


def stdlib_c(module: str, tc: dict[str, str]) -> Path:
    return OUT_DIR / "stdlib-c" / tc["githash"] / f"{module}.c"


def build_package_c(package: list[str]) -> None:
    """Lake's own `c` facet, for exactly the closure's package modules."""
    run(["lake", "build", *[f"+{m}:c" for m in package]], cwd=REPO)


def generate_one_stdlib_c(module: str, tc: dict[str, str]) -> None:
    target = stdlib_c(module, tc)
    if target.is_file():
        return
    source = Path(tc["prefix"]) / "src/lean" / (module.replace(".", "/") + ".lean")
    if not source.is_file():
        raise Refused(f"the toolchain ships no source for {module} at {source}")
    target.parent.mkdir(parents=True, exist_ok=True)
    partial = target.with_suffix(".c.partial")
    run([str(Path(tc["prefix"]) / "bin/lean"), "-R", str(Path(tc["prefix"]) / "src/lean"),
         "-c", str(partial), str(source)], cwd=REPO)
    partial.replace(target)


def parallel(fn, items, jobs: int) -> None:
    errors: list[str] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = {pool.submit(fn, item): item for item in items}
        for future in concurrent.futures.as_completed(futures):
            try:
                future.result()
            except Refused as exc:
                errors.append(f"{futures[future]}: {exc}")
    if errors:
        raise Refused(f"{len(errors)} failure(s):\n" + "\n".join(sorted(errors)[:20]))


# ---------------------------------------------------------------------------
# The allocator configuration
# ---------------------------------------------------------------------------

def config_items(text: str) -> tuple[dict[str, str], list[str]]:
    """(`#define` NAME -> value, `#include` targets) of a config header."""
    code = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    code = re.sub(r"//[^\n]*", "", code)
    defines: dict[str, str] = {}
    includes: list[str] = []
    for line in code.splitlines():
        line = line.strip()
        define = re.match(r"#\s*define\s+(\w+)(?:\s+(.*))?$", line)
        include = re.match(r"#\s*include\s+[<\"]([^>\"]+)[>\"]$", line)
        if define:
            if define.group(1) in defines:
                raise Refused(f"{define.group(1)} is defined twice")
            defines[define.group(1)] = (define.group(2) or "").strip()
        elif include:
            includes.append(include.group(1))
        elif line and not re.match(r"#\s*pragma\s+once$", line):
            raise Refused(f"unrecognised configuration line: {line!r}")
    return defines, includes


def check_config(toolchain_text: str, shim_text: str) -> None:
    """The shim is the toolchain's `config.h` with exactly the classified swap."""
    tc_defs, tc_incs = config_items(toolchain_text)
    shim_defs, shim_incs = config_items(shim_text)
    unclassified = sorted(set(tc_defs) - CONFIG_KNOWN)
    if unclassified:
        raise Refused(f"the toolchain's config.h defines unclassified macros {unclassified}")
    missing = sorted(CONFIG_KNOWN - set(tc_defs))
    if missing:
        raise Refused(f"the toolchain's config.h no longer defines {missing}: reclassify")
    expected = {k: v for k, v in tc_defs.items() if k not in CONFIG_DROPPED}
    expected.update(CONFIG_ADDED)
    if shim_defs != expected:
        raise Refused(f"the kernel's config.h defines {shim_defs}, expected {expected}")
    if shim_incs != tc_incs:
        raise Refused(f"the kernel's config.h includes {shim_incs}, the toolchain's {tc_incs}")


# ---------------------------------------------------------------------------
# Compilation and archiving
# ---------------------------------------------------------------------------

def object_path(module: str) -> Path:
    return OUT_DIR / "obj" / f"{module}.o"


def diagnostics_path(module: str) -> Path:
    return OUT_DIR / "obj" / f"{module}.diag"


def classify_diagnostics(stderr: str) -> tuple[dict[str, int], list[str]]:
    """(count per generator diagnostic, lines that are anything else).

    Every non-empty line must be a classified diagnostic or clang's closing
    count; a line that is neither -- a `note:`, an unparsed diagnostic, a
    `fatal error:` -- is unexplained, which is the fail-closed reading."""
    counts = {name: 0 for name in GENERATOR_DIAGNOSTICS}
    unexplained: list[str] = []
    for line in stderr.splitlines():
        if not line.strip() or CLANG_SUMMARY.match(line):
            continue
        match = DIAGNOSTIC.match(line)
        if not match:
            unexplained.append(line)
            continue
        flag = match.group("flags").split(",")[-1].removeprefix("-W")
        shape = GENERATOR_DIAGNOSTICS.get(flag)
        if match.group("sev") == "warning" and shape and shape.match(match.group("msg")):
            counts[flag] += 1
        else:
            unexplained.append(line)
    return counts, unexplained


def prepare_objects(stamp: str) -> None:
    """Objects built under other flags or another toolchain are discarded."""
    obj = OUT_DIR / "obj"
    stamp_file = OUT_DIR / "obj.stamp"
    if not stamp_file.is_file() or stamp_file.read_text() != stamp:
        shutil.rmtree(obj, ignore_errors=True)
    obj.mkdir(parents=True, exist_ok=True)
    stamp_file.write_text(stamp)


def compile_one(item: tuple[str, Path], tc: dict[str, str], flags: list[str]) -> None:
    module, source = item
    text = source.read_text()
    named = header_module(text)
    if named != module:
        raise Refused(f"{source} is the C of {named!r}, not of {module}")
    target, diag = object_path(module), diagnostics_path(module)
    key, key_file = hashlib.sha256(text.encode()).hexdigest(), target.with_suffix(".o.key")
    if (target.is_file() and diag.is_file() and key_file.is_file()
            and key_file.read_text() == key):
        return
    partial = target.with_suffix(".o.partial")
    result = run([tc["clang"], *flags, "-c", str(source), "-o", str(partial)])
    _, unexplained = classify_diagnostics(result.stderr)
    if unexplained:
        raise Refused("diagnostics outside the generator's two shapes:\n"
                      + "\n".join(unexplained[:10]))
    diag.write_text(result.stderr)
    partial.replace(target)
    key_file.write_text(key)


def diagnostic_census(modules: list[str]) -> dict[str, int]:
    """Re-read every object's recorded diagnostics, so an up-to-date object
    that was not recompiled this run is still counted and still classified."""
    total = {name: 0 for name in GENERATOR_DIAGNOSTICS}
    for module in modules:
        counts, unexplained = classify_diagnostics(diagnostics_path(module).read_text())
        if unexplained:
            raise Refused(f"{module}: unexplained diagnostics {unexplained[:3]}")
        for name, n in counts.items():
            total[name] += n
    return total


# The IR facts `check_dropped_values` reads, from the compiled IR the
# environment carries (`declMapExt`, its module entries and its `.ir` entries:
# the code the C generator emitted the archive's C from).  Each C function is
# found by the generator's own naming (an `@[export]` name, else the mangled
# name under its package prefix), and each `@[extern]` declaration by its C
# name.  Input lines `var<TAB>symbol<TAB>N` ask for the IR type of variable
# `x_N` (a parameter, a `let`, or a join point's parameter) in the function
# compiled to `symbol`; `ret<TAB>symbol` asks for the result type of the
# function or extern compiled to `symbol`.  An answer that cannot be found is
# `?`, which the check refuses.
DROPPED_IR_PROBE_TEMPLATE = """import Lean
open Lean IR

partial def varType (n : Nat) : FnBody → Option IRType
  | .vdecl x ty _ b => if x.idx == n then some ty else varType n b
  | .jdecl _ xs v b =>
    match xs.find? (·.x.idx == n) with
    | some p => some p.ty
    | none => (varType n v).orElse fun _ => varType n b
  | .case _ _ _ cs => cs.findSome? fun c => varType n c.body
  | b => if b.isTerminal then none else varType n b.body

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (#[@ROOTS@].map ({ module := · })) {} (loadExts := true)
  let mut fns : Std.HashMap String Decl := {}
  let mut rets : Std.HashMap String IRType := {}
  for i in [0:env.header.moduleNames.size] do
    for d in declMapExt.getModuleEntries env i ++ declMapExt.getModuleIREntries env i do
      match d with
      | .fdecl .. =>
        let stem := match getExportNameFor? env d.name with
          | some (.str .anonymous s) => s
          | _ => d.name.mangle (mkPackageSymbolPrefix (env.getModulePackageByIdx? i))
        fns := fns.insert stem d
        rets := rets.insert stem d.resultType
      | .extern .. =>
        if let some c := getExternNameFor env `c d.name then
          unless fns.contains c do rets := rets.insert c d.resultType
  for line in ← IO.FS.lines args[0]! do
    match line.splitOn "\\t" with
    | ["var", sym, n] =>
      let ty := match fns.get? sym, n.toNat? with
        | some (.fdecl _ xs _ body _), some k =>
          ((xs.find? fun (p : Param) => p.x.idx == k).map Param.ty).orElse fun _ => varType k body
        | _, _ => none
      IO.println s!"var\\t{sym}\\t{n}\\t{(ty.map toString).getD "?"}"
    | ["ret", sym] => IO.println s!"ret\\t{sym}\\t{((rets.get? sym).map toString).getD "?"}"
    | _ => IO.eprintln s!"unreadable request: {line}"; return 1
  return 0
"""


def dropped_ir_facts(requests: list[str], roots: list[str]) -> dict[tuple, str]:
    """Answer `DROPPED_IR_PROBE_TEMPLATE`'s requests: `("var", symbol, N)` ->
    IR type, `("ret", symbol)` -> result type; `?` where none is found."""
    if not requests:
        return {}
    probe_text = DROPPED_IR_PROBE_TEMPLATE.replace(
        "@ROOTS@", ", ".join(f"`{r}" for r in roots))
    with tempfile.TemporaryDirectory() as tmp:
        probe, asked = Path(tmp) / "dropped_ir_probe.lean", Path(tmp) / "requests.txt"
        probe.write_text(probe_text)
        asked.write_text("\n".join(sorted(set(requests))) + "\n")
        out = run(["lake", "env", "lean", "--run", str(probe), str(asked)], cwd=REPO).stdout
    facts = {}
    for line in out.splitlines():
        parts = line.split("\t")
        facts[tuple(parts[:-1])] = parts[-1]
    return facts


def _strip_casts(node: dict) -> dict:
    while node.get("kind") in ("ImplicitCastExpr", "ParenExpr", "CStyleCastExpr") and node.get("inner"):
        node = node["inner"][0]
    return node


def _assigned_value(rhs: dict) -> tuple[str, str]:
    """What one assignment stores: `("call", callee)`, `("var", name)`, or
    `("other", kind)`, which no class admits."""
    rhs = _strip_casts(rhs)
    if rhs.get("kind") == "CallExpr" and rhs.get("inner"):
        callee = _strip_casts(rhs["inner"][0])
        if callee.get("kind") == "DeclRefExpr":
            return ("call", callee.get("referencedDecl", {}).get("name", ""))
    if rhs.get("kind") == "DeclRefExpr":
        return ("var", rhs.get("referencedDecl", {}).get("name", ""))
    return ("other", str(rhs.get("kind")))


def _walk(node, fn):
    if isinstance(node, dict):
        fn(node)
        for child in node.get("inner", ()):
            _walk(child, fn)


def function_facts(function: dict, wanted: dict[int, str]) -> list[dict]:
    """The wanted variables (by the byte offset of their declaration) that one
    of clang's `FunctionDecl` nodes declares: each one's C type and every value
    assigned to it."""
    found: dict[str, dict] = {}

    def visit(node: dict) -> None:
        loc = node.get("loc", {})
        if (node.get("kind") == "VarDecl" and loc.get("offset") in wanted
                and wanted[loc["offset"]] == node.get("name")
                and "includedFrom" not in loc and "spellingLoc" not in loc):
            ty = node.get("type", {})
            found[node["id"]] = {"function": function.get("name"), "name": node["name"],
                                 "offset": loc["offset"], "assigns": [],
                                 "ctype": ty.get("desugaredQualType", ty.get("qualType"))}

    _walk(function, visit)

    def assign(node: dict) -> None:
        if node.get("kind") == "BinaryOperator" and node.get("opcode") == "=" and len(node.get("inner", [])) == 2:
            lhs = _strip_casts(node["inner"][0])
            target = lhs.get("referencedDecl", {}).get("id") if lhs.get("kind") == "DeclRefExpr" else None
            if target in found:
                found[target]["assigns"].append(_assigned_value(node["inner"][1]))
        if node.get("kind") == "VarDecl" and node.get("id") in found and node.get("inner"):
            found[node["id"]]["assigns"].append(_assigned_value(node["inner"][0]))

    if found:
        _walk(function, assign)
    return list(found.values())


def dropped_c_facts(source: Path, tc: dict[str, str], flags: list[str],
                    wanted: dict[int, str]) -> list[dict]:
    """Clang's AST (`-ast-dump=json`, the compile's own flags) for the wanted
    variable declarations of one C file, by byte offset.

    The dump of a large module runs to hundreds of megabytes, so it is read as
    a stream: each element of the translation unit's top-level `inner` array is
    one pretty-printed JSON value between a `    {` line and a `    }` line,
    and only an element that names a wanted variable is handed to `json`."""
    names = {f'"name": "{n}",' for n in wanted.values()} | {f'"name": "{n}"' for n in wanted.values()}
    proc = subprocess.Popen([tc["clang"], *flags, "-fsyntax-only", "-Xclang", "-ast-dump=json",
                             str(source)], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                            text=True)
    facts: list[dict] = []
    chunk: list[str] | None = None
    hit = False
    assert proc.stdout is not None
    for line in proc.stdout:
        if chunk is None:
            if line == "    {\n":
                chunk, hit = [line], False
            continue
        chunk.append(line)
        if not hit and line.strip() in names:
            hit = True
        if line in ("    }\n", "    },\n"):
            if hit:
                node = json.loads("".join(chunk).rstrip().rstrip(","))
                if node.get("kind") == "FunctionDecl":
                    facts += function_facts(node, wanted)
            chunk = None
    if proc.wait() != 0:
        raise Refused(f"clang could not dump the AST of {source}")
    return facts


def line_offsets(data: bytes) -> list[int]:
    """The byte offset at which each line of `data` starts, 1-based by index."""
    starts = [0, 0]
    for i, b in enumerate(data):
        if b == 0x0A:
            starts.append(i + 1)
    return starts


def dropped_instances(stderr: str, source: Path) -> dict[int, tuple[str, str]]:
    """Each generator diagnostic of one compile, by the byte offset of the
    variable it names: `offset -> (diagnostic, name)`."""
    starts = line_offsets(source.read_bytes())
    out = {}
    for line in stderr.splitlines():
        match = DIAGNOSTIC.match(line)
        if not match:
            continue
        path, row, col = match.group("loc").rsplit(":", 2)
        name = DIAGNOSED_NAME.search(match.group("msg"))
        if Path(path).resolve() != source.resolve() or not name:
            raise Refused(f"{source}: a generator diagnostic it cannot place: {line}")
        out[starts[int(row)] + int(col) - 1] = (
            match.group("flags").split(",")[-1].removeprefix("-W"), name.group("name"))
    return out


def classify_dropped(diagnostic: str, fact: dict, ir_var: str, ir_ret) -> str | None:
    """The class of one dropped value, or `None` (refused).

    * `scalar`: its C type is a C scalar.
    * `boxed`: a `lean_object*` only ever assigned `lean_box(...)`.
    * `unboxed-call`: a `lean_object*` whose IR type (`ir_var`) is in
      `UNBOXED_IR` and every assignment of which is `lean_box(...)` or a
      call to a function whose IR result type (`ir_ret(callee)`) is too.
    * `unboxed-binding`: as `unboxed-call`, where an assignment is a closure
      application (`lean_apply_N`) or another variable (a join point's
      argument), whose value is typed by the IR binding alone.
    * `unset`: the `unused-variable` diagnostic's variable, never assigned.

    Anything else -- an unknown C type, an IR type of `obj` or `tobj`, a callee
    the IR does not know or that returns an object, an assignment of any other
    form -- is refused: such a value may hold a heap object, and dropping it
    leaks a reference."""
    ctype, assigns = fact["ctype"], fact["assigns"]
    if diagnostic == "unused-variable":
        return "unset" if ctype in OBJECT_C_TYPES and not assigns else None
    if diagnostic != "unused-but-set-variable" or not assigns:
        return None
    if ctype in SCALAR_C_TYPES:
        return "scalar"
    if ctype not in OBJECT_C_TYPES:
        return None
    if all(a == ("call", "lean_box") for a in assigns):
        return "boxed"
    if ir_var not in UNBOXED_IR:
        return None
    cls = "unboxed-call"
    for kind, name in assigns:
        if (kind, name) == ("call", "lean_box"):
            continue
        if kind == "var" or (kind == "call" and re.fullmatch(r"lean_apply_(\d+|m)", name)):
            cls = "unboxed-binding"
            continue
        if kind == "call" and ir_ret(name) in UNBOXED_IR:
            continue
        return None
    return cls


def check_dropped_values(modules: list[str], sources: dict[str, Path], tc: dict[str, str],
                         flags: list[str], roots: list[str]) -> dict[str, int]:
    """Every generator diagnostic's variable, classified by `classify_dropped`
    from clang's AST of its C and the IR it was generated from; refuses the
    build on any instance it cannot place in a class.  Returns the count per
    class.  The AST facts are cached beside each object, under its key."""
    per_module: dict[str, list[dict]] = {}
    for module in modules:
        diag = diagnostics_path(module).read_text()
        source = sources[module]
        instances = dropped_instances(diag, source)
        if not instances:
            continue
        cache = object_path(module).with_suffix(".dropped")
        key = object_path(module).with_suffix(".o.key").read_text()
        cached = json.loads(cache.read_text()) if cache.is_file() else None
        if cached and cached.get("key") == key:
            facts = cached["facts"]
        else:
            facts = dropped_c_facts(source, tc, flags, {o: n for o, (_, n) in instances.items()})
            cache.write_text(json.dumps({"key": key, "facts": facts}))
        by_offset = {f["offset"]: f for f in facts}
        missing = sorted(set(instances) - set(by_offset))
        if missing or len(facts) != len(instances):
            raise Refused(f"{module}: clang's AST places {len(facts)} of {len(instances)} dropped values")
        for f in facts:
            f["diagnostic"] = instances[f["offset"]][0]
        per_module[module] = facts
    requests = []
    for facts in per_module.values():
        for f in facts:
            if f["name"].startswith("x_"):
                requests.append(f"var\t{f['function']}\t{f['name'][2:]}")
            requests += [f"ret\t{n}" for k, n in f["assigns"] if k == "call"]
    ir = dropped_ir_facts(requests, roots)
    counts = {c: 0 for c in DROPPED_CLASSES}
    refused = []
    for module, facts in per_module.items():
        for f in facts:
            ir_var = ir.get(("var", f["function"], f["name"][2:]), "?")
            cls = classify_dropped(f["diagnostic"], f, ir_var, lambda n: ir.get(("ret", n), "?"))
            if cls is None:
                refused.append(f"{module}: {f['function']}: {f['name']} ({f['ctype']}, IR {ir_var}, "
                               f"assigned {f['assigns']})")
            else:
                counts[cls] += 1
    if refused:
        raise Refused("dropped values that may hold a heap object (a leaked reference):\n"
                      + "\n".join(refused[:20]))
    return counts


def build_archive(modules: list[str], tc: dict[str, str], archive: Path = ARCHIVE) -> None:
    archive.unlink(missing_ok=True)
    partial = archive.with_suffix(".a.partial")
    partial.unlink(missing_ok=True)
    run([tc["llvm-ar"], "crsD", str(partial), *[str(object_path(m)) for m in sorted(modules)]])
    partial.replace(archive)


# ---------------------------------------------------------------------------
# Symbol checks
# ---------------------------------------------------------------------------

Symbols = dict[str, tuple[set[str], set[str]]]  # unit -> (defined, undefined)


def parse_nm(output: str, source: str) -> Symbols:
    """`llvm-nm -g -P` output, one unit per archive **member instance**.

    An archive may hold two members with one name -- the toolchain's
    `libInit.a` has `Init/Grind.o` and `Init/Data/String/Grind.o`, both
    `Grind.o` -- so a unit is keyed by its header's position, never by its
    name alone: keyed by name, the two merge into one object defining two
    initializers.  Output with no member header is the single object
    `source`."""
    units: Symbols = {}
    current: str | None = None
    ordinal = 0
    for line in output.splitlines():
        if not line.strip():
            continue
        if line.endswith(":") and " " not in line:
            ordinal += 1
            current = f"{source}[{line[:-1]}]#{ordinal}"
            units[current] = (set(), set())
            continue
        fields = line.split()
        if len(fields) < 2:
            raise Refused(f"unreadable llvm-nm line: {line!r}")
        if current is None:
            current = source
            units[current] = (set(), set())
        name, kind = fields[0], fields[1]
        defined, undefined = units[current]
        (undefined if kind in ("U", "w", "v") else defined).add(name)
    return units


def nm(path: Path) -> Symbols:
    tool = fp_gate.rust_llvm_tool("llvm-nm")
    return parse_nm(run([tool, "-g", "-P", str(path)]).stdout, str(path))


def member_module(unit: str) -> str:
    """The module a unit of *our* archive holds: its members are named
    `<module>.o`, so the name is the module."""
    return unit.rpartition("[")[2].partition("]")[0].removesuffix(".o")


def unit_initializers(units: Symbols) -> dict[str, str]:
    """initializer -> unit, refusing a unit that does not define exactly one."""
    owner: dict[str, str] = {}
    for unit, (defined, _) in units.items():
        inits = sorted(s for s in defined if INITIALIZER.match(s))
        if len(inits) != 1:
            raise Refused(f"{unit} defines {len(inits)} module initializers {inits[:4]}, not one")
        owner[inits[0]] = unit
    return owner


def check_archive_symbols(units: Symbols, module_count: int) -> set[str]:
    """The archive-level relations; returns the unresolved symbol set."""
    problems: list[str] = []
    owner = unit_initializers(units)
    if len(owner) != module_count or len(units) != module_count:
        problems.append(f"{len(units)} objects define {len(owner)} initializers "
                        f"for a closure of {module_count} modules")
    defined_all: dict[str, str] = {}
    for unit, (defined, _) in units.items():
        for sym in defined:
            if sym in defined_all:
                problems.append(f"{sym} is defined by both {defined_all[sym]} and {unit}")
            defined_all[sym] = unit
    undefined_all = set().union(*(u for _, u in units.values())) if units else set()
    unresolved = undefined_all - defined_all.keys()
    missing_inits = sorted(s for s in unresolved if INITIALIZER.match(s))
    if missing_inits:
        problems.append(f"module initializers referenced and not defined: {missing_inits[:8]}")
    if ALLOCATOR_ENTRY not in unresolved:
        problems.append(f"the archive does not call {ALLOCATOR_ENTRY}: the small allocator "
                        "was not the configuration the objects were compiled against")
    mimalloc = sorted(s for s in undefined_all | defined_all.keys() if MIMALLOC_SYMBOL.match(s))
    if mimalloc:
        problems.append(f"mimalloc symbols in the archive: {mimalloc[:8]}")
    if problems:
        raise Refused("; ".join(problems[:12]))
    return unresolved


def check_stdlib_fidelity(ours: Symbols, host: Symbols, stdlib: set[str]) -> None:
    """Each regenerated stdlib module defines exactly what the toolchain's object does.

    `stdlib` is the set of initializers the closure's stdlib modules own; each
    is matched to the toolchain's host object defining the same initializer."""
    host_owner = unit_initializers(host)
    our_owner = unit_initializers(ours)
    problems: list[str] = []
    for init in sorted(stdlib):
        if init not in host_owner:
            problems.append(f"{init}: the toolchain's libraries define no such module")
            continue
        mine = ours[our_owner[init]][0]
        theirs = host[host_owner[init]][0]
        if mine != theirs:
            problems.append(f"{init}: +{sorted(mine - theirs)[:4]} -{sorted(theirs - mine)[:4]}")
    if problems:
        raise Refused(f"{len(problems)} regenerated stdlib module(s) differ from the "
                      "toolchain's own objects:\n  " + "\n  ".join(problems[:20]))


def classify_unresolved(unresolved: set[str], kernel_runtime: set[str], upstream_runtime: set[str],
                        builtins: Symbols, builtins_weak: set[str], hal: set[str],
                        stdlib_externs: set[str]) -> dict[str, list[str]]:
    """Attribute each unresolved symbol to its provider, or `Refused`.

    `kernel_runtime` is the HAL's global functions; `builtins` compiler_builtins'
    symbols with their binding.  Three duplicates are refused, because at the
    image link whichever definition the linker prefers would silently decide
    the behaviour: a kernel `@[extern]` a runtime also defines, and a kernel
    runtime function compiler_builtins defines strongly.  (A weak builtin is
    overridden by the linker's own rule, and `LIBM_OVERRIDES` names the ones
    the kernel overrides on purpose.)"""
    builtins_defined = set().union(*(d for d, _ in builtins.values())) if builtins else set()
    shadowed = sorted(hal & (upstream_runtime | builtins_defined | ALLOCATOR_API))
    if shadowed:
        raise Refused(f"kernel @[extern] symbols another provider also defines: {shadowed[:8]}")
    classes: dict[str, list[str]] = {name: [] for name, _ in PROVIDERS}
    unattributed: list[str] = []
    for sym in sorted(unresolved):
        if sym in ALLOCATOR_API:
            classes["allocator"].append(sym)
        elif sym in hal:
            classes["hal"].append(sym)
        elif sym in kernel_runtime:
            classes["runtime"].append(sym)
        elif sym in builtins_defined:
            classes["compiler-builtins"].append(sym)
        elif sym in upstream_runtime or sym in stdlib_externs:
            classes["unreachable"].append(sym)
        else:
            unattributed.append(sym)
    if unattributed:
        raise Refused(f"{len(unattributed)} unresolved symbol(s) no provider accounts for: "
                      f"{unattributed[:12]}")
    overridden = set(classes["runtime"]) & builtins_defined
    duplicate = sorted(overridden - (LIBM_OVERRIDES & builtins_weak))
    if duplicate:
        raise Refused(f"kernel runtime functions compiler_builtins also defines: {duplicate[:8]} "
                      f"(only a weak {sorted(LIBM_OVERRIDES)} is overridden, on purpose)")
    return classes


def weak_definitions(output: str) -> set[str]:
    """The symbols `llvm-nm -g -P` output defines with a weak binding."""
    return {f[0] for f in (l.split() for l in output.splitlines())
            if len(f) >= 2 and f[1] in ("W", "V")}


LINK_UNDEFINED = re.compile(r"undefined symbol: (\S+)")
ROOT_NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
ROOTS_HEADER = ("/* The kernel image's link roots: the library initializer, then every\n"
                " * production @[export].  Generated by scripts/build_lean_aarch64_archive.py;\n"
                " * read by its reachable link and by the kernel image's link (build.rs). */\n")


def render_roots_script(roots: list[str]) -> str:
    """The roots as a linker script: `EXTERN` makes each one a root of a
    `--gc-sections` link, which is what `--undefined` does on the command line,
    so the lane's reachable link and the image link (which `build.rs` cannot
    hand a derived list to) read one artefact rather than two spellings."""
    bad = [r for r in roots if not ROOT_NAME.match(r)]
    if not roots or bad or len(set(roots)) != len(roots):
        raise Refused(f"link roots must be distinct C identifiers, got {roots[:8]}")
    return ROOTS_HEADER + "EXTERN(\n" + "".join(f"    {r}\n" for r in roots) + ")\n"


def parse_roots_script(text: str) -> list[str]:
    """The roots `render_roots_script` wrote, refused unless the text is
    exactly that shape: a file the image link reads and this parse cannot is a
    root set nobody checked."""
    body = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    match = re.fullmatch(r"\s*EXTERN\(\s*([^()]*?)\s*\)\s*", body)
    if match is None:
        raise Refused("the roots script is not one `EXTERN(...)` command")
    roots = match.group(1).split()
    if not roots or any(not ROOT_NAME.match(r) for r in roots) or len(set(roots)) != len(roots):
        raise Refused(f"the roots script names no roots, a non-identifier or a repeat: {roots[:8]}")
    return roots


BUILD_RS_CONST = re.compile(r'^const (LEAN_(?:EXERCISER_)?ARCHIVE(?:_DIR|_ROOTS)?): &str = "([^"]*)";$',
                            re.MULTILINE)


def check_image_link_paths(build_rs: str) -> None:
    """`build.rs` names the archive and the roots script the image links by
    three constants; they must be this builder's own output paths, or the
    image links a file nothing here writes."""
    found = dict(BUILD_RS_CONST.findall(build_rs))
    want = {"LEAN_ARCHIVE_DIR": str(OUT_DIR.relative_to(REPO)), "LEAN_ARCHIVE": ARCHIVE.name,
            "LEAN_ARCHIVE_ROOTS": ROOTS_SCRIPT.name,
            "LEAN_EXERCISER_ARCHIVE": EXERCISER_ARCHIVE.name,
            "LEAN_EXERCISER_ARCHIVE_ROOTS": EXERCISER_ROOTS_SCRIPT.name}
    if found != want:
        raise Refused(f"build.rs links {found}, the builder writes {want}")


def reachable_unresolved(roots: list[str], extra: list[tuple[Path, list[str], Path]] = ()) -> set[str]:
    """The symbols the image link must resolve: a `--gc-sections` link of the
    archive rooted at the library initializer and every kernel `@[export]`,
    with every undefined reference reported rather than fatal.

    This is the derivation the runtime's surface comes from.  The whole
    archive references far more -- a standard-library function the kernel
    never reaches still names its runtime primitive -- and the image link
    (BP5.2) drops those sections by the same rule, from the same roots: both
    read `ROOTS_SCRIPT`, which this function writes and then links.

    `extra` adds further (roots script, roots, archive) triples to the same
    link, each script written here: the exerciser image's link is the kernel's
    plus the exerciser archive under its own roots (WS-ZA ZA5.13)."""
    ROOTS_SCRIPT.write_text(render_roots_script(roots))
    inputs = [str(ROOTS_SCRIPT), str(ARCHIVE)]
    for script, more_roots, archive in extra:
        script.write_text(render_roots_script(more_roots))
        inputs += [str(script), str(archive)]
    lld = fp_gate.rust_llvm_tool("rust-lld")
    argv = [lld, "-flavor", "gnu", "--gc-sections", "-e", roots[0],
            "--unresolved-symbols=report-all", "--error-limit=0", "-o", os.devnull, *inputs]
    proc = subprocess.run(argv, capture_output=True, text=True)
    found = set(LINK_UNDEFINED.findall(proc.stderr))
    other = [l for l in proc.stderr.splitlines()
             if "error:" in l and "undefined symbol" not in l]
    if other:
        raise Refused(f"the reachable link failed for a reason other than an undefined symbol: {other[:4]}")
    # The v0.36.2 audit: the exit status is read.  `--unresolved-symbols=report-all`
    # makes every undefined symbol an error, so a link that exits nonzero and
    # reports none — a linker that could not start, a crash, an archive it
    # could not read — is not "everything resolved", which is what an empty
    # set would have said to `check_reachable_provided`, silently.
    if proc.returncode != 0 and not found:
        raise Refused(f"the reachable link exited {proc.returncode} reporting no undefined "
                      f"symbol and no other error:\n{proc.stderr[-2000:]}")
    if proc.returncode == 0 and found:
        raise Refused("the reachable link exited 0 while reporting undefined symbols; "
                      "the linker's error reporting and its status disagree")
    return found


RUNTIME_ENVIRONMENT = REPO / "rust/sele4n-hal/src/lean_runtime/io.rs"
GITHASH_CONSTANT = re.compile(r'^pub const LEAN_GITHASH: &str = "([0-9a-f]+)";$', re.MULTILINE)


def exerciser_modules(closure: list[str], staged: set[str]) -> list[str]:
    """WS-ZA ZA5.13: the exerciser library's modules beyond the kernel's
    closure, or `Refused` naming every violation.  The exerciser's root must be
    outside the kernel's closure (else the shipped images carry it), what it
    adds must be package modules Lake's exerciser library names (a stdlib or
    foreign module would be a closure the kernel's checks never saw), and none
    may be staged or testing."""
    problems: list[str] = []
    if EXERCISER_ROOT_MODULE in closure:
        problems.append(f"{EXERCISER_ROOT_MODULE} is in {ROOT_MODULE}'s closure, so the "
                        "shipped images carry the exerciser")
    kernel = set(closure)
    extra = [m for m in elaborator_closure(EXERCISER_ROOT_MODULE) if m not in kernel]
    package = sorted(m for m in extra if module_family(m, (PACKAGE_PREFIX,)))
    other = sorted(set(extra) - set(package))
    if other:
        problems.append(f"the exerciser reaches modules outside the package that the kernel's "
                        f"closure lacks: {other[:8]}")
    if EXERCISER_ROOT_MODULE not in package:
        problems.append(f"the exerciser's closure beyond the kernel's lacks its root "
                        f"{EXERCISER_ROOT_MODULE}")
    lake = set(lake_modules(EXERCISER_LIBRARY))
    if set(package) != lake:
        problems.append(f"the elaborator and Lake disagree about the exerciser library: "
                        f"elaborator-only {sorted(set(package) - lake)[:8]}, "
                        f"Lake-only {sorted(lake - set(package))[:8]}")
    leaked = sorted(set(package) & staged)
    if leaked:
        problems.append(f"staged modules reach the exerciser image: {leaked[:8]}")
    testing = sorted(m for m in package if module_family(m, (TESTING_PREFIX,)))
    if testing:
        problems.append(f"testing modules reach the exerciser image: {testing[:8]}")
    if problems:
        raise Refused("; ".join(problems))
    return package


def check_exerciser_symbols(units: Symbols, ex_units: Symbols, module_count: int) -> None:
    """WS-ZA ZA5.13: the exerciser archive defines one initializer per module it
    holds, no symbol the kernel's archive (or another of its own members)
    defines, and every initializer it references is defined by one of the two."""
    problems: list[str] = []
    owner = unit_initializers(ex_units)
    if len(owner) != module_count or len(ex_units) != module_count:
        problems.append(f"{len(ex_units)} exerciser objects define {len(owner)} initializers "
                        f"for {module_count} modules")
    kernel_defined = set().union(*(d for d, _ in units.values()))
    seen: dict[str, str] = {}
    for unit, (defined, _) in ex_units.items():
        for sym in defined:
            if sym in kernel_defined:
                problems.append(f"{sym} is defined by both the kernel's archive and {unit}")
            if sym in seen:
                problems.append(f"{sym} is defined by both {seen[sym]} and {unit}")
            seen[sym] = unit
    referenced = set().union(*(u for _, u in ex_units.values())) if ex_units else set()
    missing = sorted(s for s in referenced
                     if INITIALIZER.match(s) and s not in kernel_defined and s not in seen)
    if missing:
        problems.append(f"module initializers the exerciser references and neither archive "
                        f"defines: {missing[:8]}")
    if problems:
        raise Refused("; ".join(problems[:12]))


def check_runtime_githash(source: str, githash: str) -> None:
    """`Lean.githash` on the kernel is the runtime's `LEAN_GITHASH`, which must
    be the toolchain's own `lean --githash`: a toolchain bump that forgets the
    constant is refused here rather than reported by a string nobody reads."""
    found = GITHASH_CONSTANT.findall(source)
    if found != [githash]:
        raise Refused(f"the kernel runtime's LEAN_GITHASH is {found}, the toolchain's is {githash}")


def check_reachable_provided(reachable: set[str], classes: dict[str, list[str]]) -> None:
    """Every symbol the reachable link needs has a provider the image links."""
    unreachable = set(classes["unreachable"])
    needed = sorted(reachable & unreachable)
    if needed:
        raise Refused(f"{len(needed)} symbol(s) the initializer or a kernel entry reaches that no "
                      f"provider defines -- the kernel runtime must: {needed[:12]}")
    stray = sorted(reachable - set().union(*map(set, classes.values())))
    if stray:
        raise Refused(f"the reachable link names symbols the archive-level census did not: {stray[:8]}")


def defined_symbols(path: Path) -> set[str]:
    return set().union(*(d for d, _ in nm(path).values()))


def rust_target_builtins() -> Path:
    sysroot = Path(run(["rustc", "--print", "sysroot"], cwd=REPO / "rust").stdout.strip())
    found = sorted((sysroot / "lib/rustlib" / RUST_TARGET / "lib").glob("libcompiler_builtins-*.rlib"))
    if len(found) != 1:
        raise Refused(f"expected one compiler_builtins rlib for {RUST_TARGET}, found {len(found)} "
                      f"(install the target: rust/rust-toolchain.toml lists it)")
    return found[0]


def hal_rlib() -> Path:
    """The HAL built for the target, release, with its hardware exports: the
    rlib path cargo's own `compiler-artifact` message names, never a glob over
    `target/`, so a stale rlib from another profile or target cannot answer."""
    out = run(["cargo", "build", "--release", "--target", RUST_TARGET, "-p", "sele4n-hal",
               "--features", "hw_target", "--message-format=json-render-diagnostics"],
              cwd=REPO / "rust").stdout
    rlibs = []
    for line in out.splitlines():
        try:
            msg = json.loads(line)
        except json.JSONDecodeError:
            continue
        if msg.get("reason") == "compiler-artifact" and msg.get("target", {}).get("name") == "sele4n_hal":
            rlibs += [f for f in msg.get("filenames", []) if f.endswith(".rlib")]
    if len(rlibs) != 1:
        raise Refused(f"expected one sele4n_hal rlib for {RUST_TARGET}, cargo reported {rlibs}")
    return Path(rlibs[0])


def global_text(output: str) -> set[str]:
    """The global TEXT symbols in `llvm-nm -g -P` output: functions.  A data
    object under a function's name would satisfy a call at the link and send
    it into data, so only `T` counts as a provider."""
    names = set()
    for line in output.splitlines():
        fields = line.split()
        if len(fields) >= 2 and not line.endswith(":") and fields[1] == "T":
            names.add(fields[0])
    return names


def check_hal_providers(classes: dict[str, list[str]], hal_text: set[str]) -> None:
    """The `allocator`, `hal` and `runtime` classes name the HAL as provider;
    hold that to the HAL's object code.  Every symbol in those classes, and the
    whole small-allocator API whether or not this archive calls each member,
    must be a global function of the HAL's rlib."""
    wanted = set(classes["allocator"]) | set(classes["hal"]) | set(classes["runtime"]) | ALLOCATOR_API
    missing = sorted(wanted - hal_text)
    if missing:
        raise Refused(f"{len(missing)} symbol(s) attributed to the HAL that its object code does "
                      f"not define as a function: {missing[:12]}")


def extern_symbols(paths: list[Path]) -> set[str]:
    symbols: set[str] = set()
    for path in paths:
        symbols |= entry_gate.lean_extern_symbols_in(path.read_text())
    return symbols


def write_unresolved_report(classes: dict[str, list[str]]) -> None:
    lines = [
        "# The symbols libsele4n.a references and does not define, by provider.",
        "# Generated by scripts/build_lean_aarch64_archive.py.",
    ]
    for name, meaning in PROVIDERS:
        lines.append(f"\n# {name}: {meaning} ({len(classes[name])})")
        lines.extend(classes[name])
    UNRESOLVED_REPORT.write_text("\n".join(lines) + "\n")


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------

def file_digest(path: Path) -> str | None:
    """SHA-256 of a file's bytes, or `None` when it does not exist."""
    if not path.is_file():
        return None
    return hashlib.sha256(path.read_bytes()).hexdigest()


def header_digests() -> dict[str, str | None]:
    """The digest of every header the compile reads besides the toolchain's
    (`SHIM_INCLUDE`): with the toolchain, the compiler and the flags, what an
    object depends on besides its own C (`object_cache_stamp`)."""
    return {str(h.relative_to(REPO)): file_digest(h)
            for h in sorted(SHIM_INCLUDE.rglob("*")) if h.is_file()}


def tree_digest() -> str | None:
    """The identity of the working tree: `git write-tree` over a scratch copy
    of the index after `git add -A`, so every tracked file and every untracked
    file git does not ignore is named at its current content.  Nothing is
    listed: whatever the build reads in the tree, a change to it changes this.
    `None` when git cannot answer (no checkout), which no record matches."""
    git = ["git", "-C", str(REPO)]
    located = subprocess.run([*git, "rev-parse", "--git-path", "index"],
                             capture_output=True, text=True)
    if located.returncode != 0:
        return None
    index = Path(located.stdout.strip())
    index = index if index.is_absolute() else REPO / index
    with tempfile.TemporaryDirectory() as scratch:
        scratch_index = Path(scratch) / "index"
        if index.is_file():
            shutil.copyfile(index, scratch_index)
        env = {**os.environ, "GIT_INDEX_FILE": str(scratch_index)}
        if subprocess.run([*git, "add", "-A", "--", "."], env=env,
                          capture_output=True).returncode != 0:
            return None
        tree = subprocess.run([*git, "write-tree"], env=env, capture_output=True, text=True)
    return tree.stdout.strip() if tree.returncode == 0 and tree.stdout.strip() else None


def object_cache_stamp(tc: dict[str, str], flags: list[str],
                       headers: dict[str, str | None]) -> str:
    """What every object in the cache was compiled under: the toolchain, the
    compiler, the flags and `header_digests`.  Each object is further keyed on
    its own C (`compile_one`)."""
    return hashlib.sha256("\n".join([tc["githash"], tc["clang"], *flags,
                                      json.dumps(headers, sort_keys=True)]).encode()).hexdigest()


def provenance_record(tree: str | None) -> dict:
    """The tree the archive was built from and the outputs it is.  The tree is
    passed in: `build` reads it before it compiles anything, so a file edited
    while the build runs is recorded as it was, not as it is when the build
    ends."""
    outputs = [ARCHIVE, ROOTS_SCRIPT, EXERCISER_ARCHIVE, EXERCISER_ROOTS_SCRIPT]
    return {"tree": tree,
            "outputs": {str(out.relative_to(REPO)): file_digest(out) for out in outputs}}


def stale_files(then: object, now: object, section: str) -> list[str]:
    """Every file of one recorded section whose digest differs now, and every
    file the current reading has that the record lacks (a header added beside
    the shim); a section unrecorded or unread counts as different."""
    if not isinstance(then, dict) or not then or not isinstance(now, dict):
        return [f"<{section} unrecorded>"]
    return ([path for path, digest in sorted(then.items())
             if digest is None or now.get(path) != digest]
            + [f"{path} (new)" for path in sorted(set(now) - set(then))])


def stale_entries(recorded: dict, current: dict) -> list[str]:
    """Why a build record does not describe the current tree and outputs: a
    different (or unrecorded) tree, and `stale_files` over the outputs."""
    tree = recorded.get("tree")
    differs = [] if isinstance(tree, str) and tree and tree == current.get("tree") else ["<working tree>"]
    return differs + stale_files(recorded.get("outputs"), current.get("outputs"), "outputs")


def archive_staleness() -> str | None:
    """Why the archive pair is not this tree's build, or `None` when its
    record names the current tree and outputs.  The one answer to "was this
    archive built from this tree?": `check_fresh` reports it, and the entry
    export gate decides its cross side on it."""
    if not PROVENANCE.is_file():
        return (f"{PROVENANCE.relative_to(REPO)} is absent: the archive predates "
                "provenance or its build failed")
    try:
        recorded = json.loads(PROVENANCE.read_text())
    except json.JSONDecodeError as exc:
        return f"{PROVENANCE.relative_to(REPO)} is unreadable ({exc})"
    stale = stale_entries(recorded if isinstance(recorded, dict) else {},
                          provenance_record(tree_digest()))
    if stale:
        return (f"{ARCHIVE.relative_to(REPO)} is stale: {len(stale)} difference(s) "
                f"from its build record (first: {', '.join(stale[:5])})")
    return None


def check_fresh() -> int:
    """Refuse an archive whose recorded inputs or outputs have changed."""
    stale = archive_staleness()
    if stale is not None:
        print(f"FAIL: {stale}; run scripts/test_lean_aarch64_archive.sh")
        return 1
    print(f"OK: {ARCHIVE.relative_to(REPO)} was built from the current tree")
    return 0


def build(jobs: int) -> int:
    PROVENANCE.unlink(missing_ok=True)
    tc = toolchain()
    fixture_failures = toolchain_fixture_failures(tc)
    if fixture_failures:
        raise Refused("the dropped-value check failed on its fixture: " + "; ".join(fixture_failures))
    print(f"[1/8] toolchain {tc['version']} ({tc['githash'][:12]}); dropped-value fixture refused and classified")
    closure = elaborator_closure()
    package, stdlib = classify_closure(closure, lake_modules(), staged_modules())
    print(f"[2/8] closure: {len(package)} package + {len(stdlib)} stdlib modules "
          f"(elaborator and Lake agree; no staged, testing or Lean.* module)")
    tree = tree_digest()
    if tree is None:
        print("FAIL: git cannot name the working tree, so no build record can describe it")
        return 1
    check_config((Path(tc["prefix"]) / "include/lean/config.h").read_text(),
                 (SHIM_INCLUDE / "lean/config.h").read_text())
    print("[3/8] allocator configuration: toolchain config.h with LEAN_MIMALLOC -> LEAN_SMALL_ALLOCATOR")
    build_package_c(package)
    parallel(lambda m: generate_one_stdlib_c(m, tc), stdlib, jobs)
    print(f"[4/8] C: Lake `c` facet for the package, regenerated stdlib C cached under {tc['githash'][:12]}")
    flags = compile_flags(tc)
    prepare_objects(object_cache_stamp(tc, flags, header_digests()))
    sources = [(m, package_c(m)) for m in package] + [(m, stdlib_c(m, tc)) for m in stdlib]
    parallel(lambda item: compile_one(item, tc, flags), sources, jobs)
    build_archive(package + stdlib, tc)
    census = diagnostic_census(package + stdlib)
    dropped = check_dropped_values(package + stdlib, dict(sources), tc, flags, [ROOT_MODULE])
    print(f"[5/8] compiled {len(sources)} modules and archived {ARCHIVE.relative_to(REPO)}; "
          "diagnostics: " + ", ".join(f"{n} {name} (generator shape)" for name, n in census.items())
          + ", nothing else; dropped values, none a heap object: "
          + ", ".join(f"{n} {c}" for c, n in dropped.items()))
    units = nm(ARCHIVE)
    unresolved = check_archive_symbols(units, len(closure))
    host = {}
    for lib in ("libInit.a", "libStd.a"):
        host.update(nm(Path(tc["prefix"]) / "lib/lean" / lib))
    stdlib_inits = {init for init, unit in unit_initializers(units).items()
                    if module_family(member_module(unit), STDLIB_PREFIXES)}
    if len(stdlib_inits) != len(stdlib):
        raise Refused(f"{len(stdlib_inits)} stdlib initializers for {len(stdlib)} stdlib modules")
    check_stdlib_fidelity(units, host, stdlib_inits)
    prefix = Path(tc["prefix"])
    rlib = hal_rlib()
    hal_text = global_text(run([fp_gate.rust_llvm_tool("llvm-nm"), "-g", "-P", str(rlib)]).stdout)
    builtins_path = rust_target_builtins()
    nm_tool = fp_gate.rust_llvm_tool("llvm-nm")
    classes = classify_unresolved(
        unresolved,
        kernel_runtime=hal_text,
        upstream_runtime=defined_symbols(prefix / "lib/lean/libleanrt.a"),
        builtins=nm(builtins_path),
        builtins_weak=weak_definitions(run([nm_tool, "-g", "-P", str(builtins_path)]).stdout),
        hal=extern_symbols([REPO / (m.replace(".", "/") + ".lean") for m in package]),
        stdlib_externs=extern_symbols(
            [prefix / "src/lean" / (m.replace(".", "/") + ".lean") for m in stdlib]),
    )
    write_unresolved_report(classes)
    print(f"[6/8] symbols: one initializer per module, all resolved, no duplicate definition, "
          f"small allocator; {len(stdlib)} stdlib modules match the toolchain's objects; "
          f"{len(unresolved)} unresolved, every one attributed ("
          + ", ".join(f"{len(v)} {k}" for k, v in classes.items())
          + f") -> {UNRESOLVED_REPORT.relative_to(REPO)}")
    check_hal_providers(classes, hal_text)
    check_image_link_paths(HAL_BUILD_SCRIPT.read_text())
    initializer = unit_initializers({u: d for u, d in units.items()
                                     if member_module(u) == ROOT_MODULE})
    roots = sorted(initializer) + sorted(
        set().union(*(entry_gate.lean_exports_in((REPO / (m.replace(".", "/") + ".lean")).read_text())
                      for m in package)))
    reachable = reachable_unresolved(roots)
    check_reachable_provided(reachable, classes)
    # WS-ZA ZA5.13: the exerciser's archive and roots, linked by its image alone.
    ex_package = exerciser_modules(closure, staged_modules())
    build_package_c(ex_package)
    parallel(lambda item: compile_one(item, tc, flags), [(m, package_c(m)) for m in ex_package], jobs)
    build_archive(ex_package, tc, EXERCISER_ARCHIVE)
    diagnostic_census(ex_package)
    check_dropped_values(ex_package, {m: package_c(m) for m in ex_package}, tc, flags,
                         [ROOT_MODULE, EXERCISER_ROOT_MODULE])
    ex_units = nm(EXERCISER_ARCHIVE)
    check_exerciser_symbols(units, ex_units, len(ex_package))
    ex_initializer = unit_initializers({u: d for u, d in ex_units.items()
                                        if member_module(u) == EXERCISER_ROOT_MODULE})
    ex_roots = sorted(ex_initializer) + sorted(
        set().union(*(entry_gate.lean_exports_in((REPO / (m.replace(".", "/") + ".lean")).read_text())
                      for m in ex_package)))
    ex_reachable = reachable_unresolved(roots, [(EXERCISER_ROOTS_SCRIPT, ex_roots, EXERCISER_ARCHIVE)])
    check_reachable_provided(ex_reachable, classes)
    print(f"      exerciser: {len(ex_package)} module(s) beyond the kernel's closure "
          f"-> {EXERCISER_ARCHIVE.relative_to(REPO)}, no symbol shared with the kernel's archive; "
          f"its image's link adds {len(ex_roots) - 1} export(s) and needs {len(ex_reachable)} "
          f"symbol(s), every one provided; roots -> {EXERCISER_ROOTS_SCRIPT.relative_to(REPO)}")
    check_runtime_githash(RUNTIME_ENVIRONMENT.read_text(), tc["githash"])
    print(f"[7/8] providers: the HAL's {RUST_TARGET} object code defines every allocator, hal and "
          f"runtime symbol ({len(classes['allocator'])} + {len(classes['hal'])} + "
          f"{len(classes['runtime'])}); the link rooted at the initializer and {len(roots) - 1} "
          f"kernel export(s) needs {len(reachable)} symbol(s), every one provided; "
          f"the runtime's githash is the toolchain's; roots -> {ROOTS_SCRIPT.relative_to(REPO)}, "
          f"the file the kernel image links")
    status = fp_gate.check([ARCHIVE, EXERCISER_ARCHIVE], fp_gate.default_objdump())
    print("[8/8] FP/SIMD register operands: " + ("none" if status == 0 else "FOUND"))
    if status != 0:
        return status
    if tree_digest() != tree:
        print("FAIL: the working tree changed while the archive was built; "
              "no provenance record written, so the archive is stale")
        return 1
    PROVENANCE.write_text(json.dumps(provenance_record(tree), indent=1, sort_keys=True) + "\n")
    print(f"provenance -> {PROVENANCE.relative_to(REPO)}")
    return 0


# ---------------------------------------------------------------------------
# Self-test
# ---------------------------------------------------------------------------

_TC_CONFIG = "#pragma once\n#include <lean/version.h>\n\n#define LEAN_MIMALLOC\n\n\n#define LEAN_IS_STAGE0 0\n"
_SHIM_CONFIG = "/* c */\n#pragma once\n#include <lean/version.h>\n#define LEAN_SMALL_ALLOCATOR\n#define LEAN_IS_STAGE0 0\n"


def _refused(fn, *args, **kwargs) -> bool:
    try:
        fn(*args, **kwargs)
    except Refused:
        return True
    return False


def _units(**objs: tuple[list[str], list[str]]) -> Symbols:
    return {f"lib.a[{name}.o]": (set(d), set(u)) for name, (d, u) in objs.items()}


def toolchain_fixture_failures(tc: dict[str, str]) -> list[str]:
    """The dropped-value check through the real tools, before any module compiles.

    The toolchain's clang, with the archive's own flags, on a fixture whose
    dropped `x_2` holds the owned result of `l_owned`: it must be refused, and
    the same diagnostic over a scalar classified.  A build whose tools no longer
    let the check see that difference is refused."""
    failures: list[str] = []

    def expect(label: str, ok: bool) -> None:
        if not ok:
            failures.append(label)

    rets = {"l_flag": "u8", "l_unit": "void", "l_owned": "obj", "l_maybe": "tobj"}.get
    flags = compile_flags(tc)
    fixture = """#include <lean/lean.h>
lean_object* l_owned(lean_object*);
uint8_t l_flag(lean_object*);
LEAN_EXPORT lean_object* l_f(lean_object* x_1) {
{
@DECL@ x_2; uint8_t x_3; lean_object* x_4;
x_2 = @CALL@(x_1);
x_3 = l_flag(x_1);
x_4 = lean_box(0);
return x_1;
}
}
"""

    def fixture_classes(decl: str, call: str) -> dict[str, str | None]:
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "fixture.c"
            source.write_text(fixture.replace("@DECL@", decl).replace("@CALL@", call))
            result = run([tc["clang"], *flags, "-c", str(source), "-o", str(Path(tmp) / "fixture.o")])
            counts, unexplained = classify_diagnostics(result.stderr)
            if unexplained or counts["unused-but-set-variable"] != 3:
                return {"diagnostics": f"{counts} {unexplained}"}
            instances = dropped_instances(result.stderr, source)
            facts = dropped_c_facts(source, tc, flags, {o: n for o, (_, n) in instances.items()})
            ir_vars = {"x_2": "obj", "x_3": "u8", "x_4": "tagged"}
            return {f["name"]: classify_dropped(instances[f["offset"]][0], f, ir_vars[f["name"]], rets)
                    for f in facts}

    got = fixture_classes("lean_object*", "l_owned")
    expect(f"fixture: an owned call's dropped result refused, its siblings classified ({got})",
           got == {"x_2": None, "x_3": "scalar", "x_4": "boxed"})
    # The relation broken, the message kept: the same `variable 'x_2' set but
    # not used`, once over a scalar the call returns and once over the heap
    # object.
    got = fixture_classes("uint8_t", "l_flag")
    expect(f"fixture: the same diagnostic over a scalar is classified ({got})",
           got == {"x_2": "scalar", "x_3": "scalar", "x_4": "boxed"})
    return failures


def self_test() -> int:
    failures: list[str] = []
    checks = 0

    def expect(label: str, ok: bool) -> None:
        nonlocal checks
        checks += 1
        if not ok:
            failures.append(label)

    lake = ["SeLe4n", "SeLe4n.A"]
    good = ["Init.Prelude", "Std.Data.HashMap", "SeLe4n", "SeLe4n.A"]
    expect("a clean closure classifies",
           classify_closure(good, lake, {"SeLe4n.S"}) == (["SeLe4n", "SeLe4n.A"],
                                                         ["Init.Prelude", "Std.Data.HashMap"]))
    for label, closure, lake_mods in [
        ("the elaborator in the image", good + ["Lean.Elab"], lake),
        ("a package module Lake does not list", good + ["SeLe4n.B"], lake),
        ("a Lake module the elaborator does not reach", good, lake + ["SeLe4n.B"]),
        ("a staged module", good + ["SeLe4n.S"], lake + ["SeLe4n.S"]),
        ("a testing module", good + ["SeLe4n.Testing.X"], lake + ["SeLe4n.Testing.X"]),
        ("a module reported twice", good + ["Init.Prelude"], lake),
        ("no root", good[:2] + ["SeLe4n.A"], ["SeLe4n.A"]),
        ("a prefix that only resembles the package", good + ["SeLe4nX.A"], lake),
    ]:
        expect(f"closure refused: {label}", _refused(classify_closure, closure, lake_mods, {"SeLe4n.S"}))

    # WS-ZA ZA5.13: the exerciser archive beside the kernel's -- each case keeps
    # every symbol and breaks one relation.
    kernel_units: Symbols = {"K.c.o": ({"initialize_seLe4n_K", "l_k"}, set())}
    ex_good: Symbols = {"E.c.o": ({"initialize_seLe4n_E", "l_e"}, {"initialize_seLe4n_K", "l_k"})}
    expect("an exerciser archive beside the kernel's",
           not _refused(check_exerciser_symbols, kernel_units, ex_good, 1))
    for label, ex_units, count in [
        ("an exerciser symbol the kernel also defines",
         {"E.c.o": ({"initialize_seLe4n_E", "l_k"}, set())}, 1),
        ("an exerciser initializer referenced and defined nowhere",
         {"E.c.o": ({"initialize_seLe4n_E", "l_e"}, {"initialize_seLe4n_X"})}, 1),
        ("an exerciser module without its object", ex_good, 2),
        ("two exerciser objects defining one symbol",
         {"E.c.o": ({"initialize_seLe4n_E", "l_e"}, set()),
          "F.c.o": ({"initialize_seLe4n_F", "l_e"}, set())}, 2),
    ]:
        expect(f"exerciser archive refused: {label}",
               _refused(check_exerciser_symbols, kernel_units, ex_units, count))

    expect("the shim relation holds", not _refused(check_config, _TC_CONFIG, _SHIM_CONFIG))
    for label, tc_text, shim_text in [
        ("shim keeps mimalloc", _TC_CONFIG, _SHIM_CONFIG + "#define LEAN_MIMALLOC\n"),
        ("shim drops the small allocator", _TC_CONFIG, _SHIM_CONFIG.replace("#define LEAN_SMALL_ALLOCATOR\n", "")),
        ("shim changes a kept value", _TC_CONFIG, _SHIM_CONFIG.replace("STAGE0 0", "STAGE0 1")),
        ("shim drops the version include", _TC_CONFIG, _SHIM_CONFIG.replace("#include <lean/version.h>\n", "")),
        ("toolchain adds an unclassified macro", _TC_CONFIG + "#define LEAN_NEW 1\n", _SHIM_CONFIG),
        ("toolchain drops a classified macro", _TC_CONFIG.replace("#define LEAN_IS_STAGE0 0\n", ""), _SHIM_CONFIG),
        ("shim carries a conditional", _TC_CONFIG, _SHIM_CONFIG + "#ifdef X\n#endif\n"),
        ("a macro defined twice", _TC_CONFIG, _SHIM_CONFIG + "#define LEAN_IS_STAGE0 0\n"),
    ]:
        expect(f"config refused: {label}", _refused(check_config, tc_text, shim_text))
    expect("a define hidden in a comment is not a define",
           config_items("/* #define LEAN_MIMALLOC */\n// #define X\n")[0] == {})

    expect("module header read", header_module("// Lean compiler output\n// Module: Init.Core\n") == "Init.Core")
    expect("no header, no module", header_module("#include <lean/lean.h>\n") is None)

    parsed = parse_nm("A.o:\ninitialize_A T 0 10\nlean_alloc_small U 0 0\n\n"
                      "B.o:\ninitialize_B T 0 4\ninitialize_A U 0 0\n", "lib.a")
    expect("nm parsed per member", parsed == {"lib.a[A.o]#1": ({"initialize_A"}, {"lean_alloc_small"}),
                                              "lib.a[B.o]#2": ({"initialize_B"}, {"initialize_A"})})
    same_name = parse_nm("Grind.o:\ninitialize_Init_Grind T 0 1\n\n"
                         "Grind.o:\ninitialize_Init_Data_String_Grind T 0 1\n", "libInit.a")
    expect("two members with one name stay two units",
           len(same_name) == 2 and len(unit_initializers(same_name)) == 2)
    expect("a lone object is its own unit",
           parse_nm("initialize_A T 0 1\n", "A.o") == {"A.o": ({"initialize_A"}, set())})
    expect("an unreadable nm line refused", _refused(parse_nm, "garbage\n", "x"))
    expect("our member names are modules", member_module("lib.a[Init.Data.List.Basic.o]#3") == "Init.Data.List.Basic")

    base = dict(A=(["initialize_A", "f"], ["lean_alloc_small"]), B=(["initialize_B"], ["initialize_A", "f"]))
    expect("a sound archive passes, unresolved derived",
           check_archive_symbols(_units(**base), 2) == {"lean_alloc_small"})
    for label, units, count in [
        ("a missing module", _units(**base), 3),
        ("an initializer referenced and not defined",
         _units(A=base["A"], B=(["initialize_B"], ["initialize_C"])), 2),
        ("an object with no initializer", _units(A=base["A"], B=(["g"], [])), 2),
        ("an object with two initializers", _units(A=base["A"], B=(["initialize_B", "initialize_C"], [])), 2),
        ("a symbol defined twice", _units(A=base["A"], B=(["initialize_B", "f"], [])), 2),
        ("no small-allocator call", _units(A=(["initialize_A"], []), B=(["initialize_B"], [])), 2),
        ("a mimalloc reference", _units(A=base["A"], B=(["initialize_B"], ["mi_free"])), 2),
    ]:
        expect(f"archive refused: {label}", _refused(check_archive_symbols, units, count))

    ours = _units(I=(["initialize_I", "l_x"], []), S=(["initialize_S", "l_y"], []))
    host = {"libInit.a[I.o]": ({"initialize_I", "l_x"}, set()),
            "libStd.a[S.o]": ({"initialize_S", "l_y"}, set()),
            "libStd.a[T.o]": ({"initialize_T"}, set())}
    expect("matching stdlib passes", not _refused(check_stdlib_fidelity, ours, host, {"initialize_I", "initialize_S"}))
    drift = dict(host)
    drift["libStd.a[S.o]"] = ({"initialize_S", "l_y", "l_z"}, set())
    expect("stdlib drift refused", _refused(check_stdlib_fidelity, ours, drift, {"initialize_I", "initialize_S"}))
    expect("a stdlib module the toolchain lacks refused",
           _refused(check_stdlib_fidelity, ours, {k: v for k, v in host.items() if "I.o" not in k},
                    {"initialize_I", "initialize_S"}))

    counts, other = classify_diagnostics(
        "a.c:1:2: warning: variable 'x_14' set but not used [-Wunused-but-set-variable]\n"
        "b.c:3:4: warning: unused variable 'res' [-Wunused-variable]\n"
        "2 warnings generated.\n")
    expect("the generator's two shapes are classified",
           counts == {"unused-but-set-variable": 1, "unused-variable": 1} and not other)
    for label, line in [
        ("a named variable set but not used",
         "a.c:1:2: warning: variable 'count' set but not used [-Wunused-but-set-variable]"),
        ("an unused variable other than the initializer's",
         "a.c:1:2: warning: unused variable 'x_3' [-Wunused-variable]"),
        ("any other diagnostic", "a.c:1:2: warning: implicit conversion loses precision [-Wshorten-64-to-32]"),
        ("a generator shape reported as an error",
         "a.c:1:2: error: variable 'x_1' set but not used [-Werror,-Wunused-but-set-variable]"),
        ("an unparsed diagnostic line", "fatal error: too many errors emitted"),
        ("a note", "a.c:1:2: note: declared here"),
        ("a summary that also counts errors", "1 warning and 1 error generated."),
    ]:
        expect(f"diagnostic refused: {label}", bool(classify_diagnostics(line)[1]))

    # The dropped-value check: each class, each refusal, and the relation
    # broken under an unchanged diagnostic.
    def fact(ctype, assigns, name="x_2"):
        return {"function": "l_f", "name": name, "offset": 0, "ctype": ctype, "assigns": assigns}
    rets = {"l_flag": "u8", "l_unit": "void", "l_owned": "obj", "l_maybe": "tobj"}.get
    obj, bset = "lean_object *", "unused-but-set-variable"
    for label, args, want in [
        ("a C scalar", (bset, fact("unsigned char", [("call", "l_flag")]), "?", rets), "scalar"),
        ("a lean_box", (bset, fact(obj, [("call", "lean_box")]), "?", rets), "boxed"),
        ("a call whose IR result is unit", (bset, fact(obj, [("call", "l_unit")]), "void", rets),
         "unboxed-call"),
        ("a closure application typed tagged", (bset, fact(obj, [("call", "lean_apply_2")]), "tagged", rets),
         "unboxed-binding"),
        ("a join point's argument typed void", (bset, fact(obj, [("var", "x_9")]), "void", rets),
         "unboxed-binding"),
        ("the initializer's unassigned res", ("unused-variable", fact(obj, [], "res"), "?", rets), "unset"),
        ("a call returning an owned object", (bset, fact(obj, [("call", "l_owned")]), "obj", rets), None),
        ("an owned result under a binding the IR calls tagged",
         (bset, fact(obj, [("call", "l_owned")]), "tagged", rets), None),
        ("a call whose IR result may be an object", (bset, fact(obj, [("call", "l_maybe")]), "tobj", rets), None),
        ("a callee the IR does not know", (bset, fact(obj, [("call", "l_unknown")]), "tagged", rets), None),
        ("a closure application typed obj", (bset, fact(obj, [("call", "lean_apply_1")]), "obj", rets), None),
        ("a binding the IR does not know", (bset, fact(obj, [("var", "x_9")]), "?", rets), None),
        ("another pointer type", (bset, fact("lean_ctor_object *", [("call", "lean_box")]), "?", rets), None),
        ("an assignment of another form", (bset, fact(obj, [("other", "ConditionalOperator")]), "tagged", rets),
         None),
        ("a set-but-unused variable never assigned", (bset, fact(obj, []), "void", rets), None),
        ("an unused variable that is assigned", ("unused-variable", fact(obj, [("call", "lean_box")], "res"),
                                                 "?", rets), None),
    ]:
        expect(f"dropped value: {label}", classify_dropped(*args) == want)

    # The same check through the real tools runs where the tools are: at the
    # start of every archive build (`toolchain_fixture_failures`), since Tier 0
    # has no Lean toolchain.

    bi = {"cb": ({"__adddf3", "sin", "pow"}, set())}
    got = classify_unresolved({"lean_alloc_small", "lean_inc", "__adddf3", "ffi_x", "sin", "lean_io_x"},
                              kernel_runtime={"lean_inc", "ffi_x"}, upstream_runtime={"lean_inc", "lean_io_x"},
                              builtins=bi, builtins_weak={"pow"}, hal={"ffi_x"},
                              stdlib_externs={"sin", "cosh"})
    expect("each unresolved symbol goes to its first provider",
           got == {"allocator": ["lean_alloc_small"], "hal": ["ffi_x"], "runtime": ["lean_inc"],
                   "compiler-builtins": ["__adddf3", "sin"], "unreachable": ["lean_io_x"]})
    kw = dict(kernel_runtime=set(), upstream_runtime=set(), builtins={}, builtins_weak=set(),
              hal=set(), stdlib_externs=set())
    expect("an unattributed symbol refused", _refused(classify_unresolved, {"memcpy"}, **kw))
    expect("a HAL symbol the upstream runtime also defines refused",
           _refused(classify_unresolved, {"ffi_x"}, **{**kw, "upstream_runtime": {"ffi_x"}, "hal": {"ffi_x"}}))
    expect("a HAL symbol compiler_builtins also defines refused",
           _refused(classify_unresolved, {"ffi_x"}, **{**kw, "builtins": {"cb": ({"ffi_x"}, set())},
                                                        "hal": {"ffi_x"}}))
    pow_kw = {**kw, "kernel_runtime": {"pow"}, "builtins": {"cb": ({"pow"}, set())}}
    expect("the kernel runtime overrides a weak libm pow",
           not _refused(classify_unresolved, {"pow"}, **{**pow_kw, "builtins_weak": {"pow"}}))
    expect("a strong compiler_builtins pow is a duplicate, refused",
           _refused(classify_unresolved, {"pow"}, **pow_kw))
    expect("a kernel runtime function compiler_builtins also defines weakly is refused unless named",
           _refused(classify_unresolved, {"sin"}, **{**kw, "kernel_runtime": {"sin"},
                                                       "builtins": {"cb": ({"sin"}, set())},
                                                       "builtins_weak": {"sin"}}))
    expect("weak bindings are read", weak_definitions("pow W 0 8\nsin T 0 8\nx V 0 8\n") == {"pow", "x"})
    expect("the link's undefined-symbol report is read",
           LINK_UNDEFINED.findall("ld.lld: error: undefined symbol: lean_apply_1\n>>> referenced by x.o")
           == ["lean_apply_1"])
    good = 'pub const LEAN_GITHASH: &str = "abc123";\n'
    expect("the runtime githash matching the toolchain passes",
           not _refused(check_runtime_githash, good, "abc123"))
    expect("a stale runtime githash is refused", _refused(check_runtime_githash, good, "def456"))
    expect("a githash only mentioned in a comment is refused",
           _refused(check_runtime_githash, '// pub const LEAN_GITHASH: &str = "abc123";\n', "abc123"))
    expect("a reachable symbol no provider defines is refused",
           _refused(check_reachable_provided, {"lean_io_x"}, got))
    expect("a reachable symbol the census never saw is refused",
           _refused(check_reachable_provided, {"lean_new"}, got))
    expect("a reachable set every provider covers passes",
           not _refused(check_reachable_provided, {"lean_inc", "ffi_x", "__adddf3"}, got))

    nm_out = ("lib.rmeta:\nx.rcgu.o:\nlean_alloc_small T 0 160\nlean_free_small T 0 8\n"
              "lean_small_mem_size T 0 8\nffi_x T 0 4\nffi_data D 0 8\nffi_ref U\n")
    expect("only global text symbols are providers", global_text(nm_out) ==
           {"lean_alloc_small", "lean_free_small", "lean_small_mem_size", "ffi_x"})
    provided = global_text(nm_out)
    called = {"allocator": ["lean_alloc_small"], "hal": ["ffi_x"], "runtime": []}
    expect("a HAL that defines its classes passes", not _refused(check_hal_providers, called, provided))
    for label, classes, text in [
        ("a hal symbol the HAL does not define", {**called, "hal": ["ffi_x", "ffi_y"]}, provided),
        ("a hal symbol the HAL defines only as data", {**called, "hal": ["ffi_data"]}, provided),
        ("an allocator call the HAL does not define", called, provided - {"lean_alloc_small"}),
        ("an allocator entry no object calls but the runtime will", called, provided - {"lean_small_mem_size"}),
        ("a runtime symbol the HAL does not define", {**called, "runtime": ["lean_apply_1"]}, provided),
    ]:
        expect(f"providers refused: {label}", _refused(check_hal_providers, classes, text))

    roots = ["initialize_seLe4n_SeLe4n", "lean_kernel_main", "lean_per_core_timer_tick"]
    expect("the roots script round-trips", parse_roots_script(render_roots_script(roots)) == roots)
    for label, bad in [("no roots", []), ("a repeated root", roots + roots[:1]),
                       ("a root that is not a C identifier", roots + ["x) INPUT(y"])]:
        expect(f"rendering refused: {label}", _refused(render_roots_script, bad))
    rendered = render_roots_script(roots)
    for label, text in [
        ("a second linker command", rendered + "INPUT(libfake.a)\n"),
        ("no EXTERN at all", rendered.replace("EXTERN(", "(")),
        ("an empty EXTERN", ROOTS_HEADER + "EXTERN()\n"),
        ("a repeated root", rendered.replace("lean_per_core_timer_tick", "lean_kernel_main")),
    ]:
        expect(f"the roots script refused: {label}", _refused(parse_roots_script, text))
    try:
        check_image_link_paths(HAL_BUILD_SCRIPT.read_text())
        expect("build.rs links the files this builder writes", True)
    except Refused as exc:
        expect(f"build.rs links the files this builder writes ({exc})", False)
    live_rs = HAL_BUILD_SCRIPT.read_text()
    for label, text in [
        ("a moved archive directory", live_rs.replace(
            'LEAN_ARCHIVE_DIR: &str = ".lake/', 'LEAN_ARCHIVE_DIR: &str = "build/.lake/')),
        ("a renamed roots script", live_rs.replace('"libsele4n.roots.ld"', '"roots.ld"')),
        ("the constants gone", BUILD_RS_CONST.sub("", live_rs)),
    ]:
        expect(f"image link paths refused: {label}", _refused(check_image_link_paths, text))

    expect("the probe asks the elaborator for the header's module names of the root",
           "env.header.moduleNames" in CLOSURE_PROBE_TEMPLATE
           and "module := `@ROOT@" in CLOSURE_PROBE_TEMPLATE)
    expect("the compile is soft-float and freestanding",
           {"-mgeneral-regs-only", "-mabi=aapcs-soft", "-ffreestanding", "-nostdlibinc", "-Werror"}
           <= set(compile_flags({"prefix": "/t"})))

    then = {"tree": "t1", "outputs": {"libsele4n.a": "x"}}
    expect("an unchanged tree is fresh", stale_entries(then, json.loads(json.dumps(then))) == [])
    expect("the record holds the tree read before the build, not the tree's now",
           provenance_record("before")["tree"] == "before")
    expect("a changed tree is stale", stale_entries(then, {**then, "tree": "t2"}) == ["<working tree>"])
    expect("a tree git cannot name is never fresh",
           stale_entries({**then, "tree": None}, {**then, "tree": None}) != [])
    expect("a rebuilt archive is stale against the old record", stale_entries(
        then, {**then, "outputs": {"libsele4n.a": "y"}}) == ["libsele4n.a"])
    expect("an empty record is never fresh", stale_entries({}, then) != [])
    expect("a record of an absent output is never fresh", stale_entries(
        {"tree": "t", "outputs": {"libsele4n.a": None}},
        {"tree": "t", "outputs": {"libsele4n.a": None}}) != [])
    stamp_tc = {"githash": "g", "clang": "c"}
    expect("the object cache is keyed on the headers",
           object_cache_stamp(stamp_tc, ["-O2"], {"h.h": "a"})
           != object_cache_stamp(stamp_tc, ["-O2"], {"h.h": "b"}))
    expect("every shim header keys the object cache",
           all(str(h.relative_to(REPO)) in header_digests()
               for h in SHIM_INCLUDE.rglob("*") if h.is_file()))
    live_tree = tree_digest()
    expect("git names this working tree", isinstance(live_tree, str) and len(live_tree) >= 40)
    expect("the tree's name is stable", tree_digest() == live_tree)

    for failure in failures:
        print(f"FAIL self-test: {failure}")
    if failures:
        return 1
    print(f"build_lean_aarch64_archive self-test: {checks} cases passed")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--check-fresh", action="store_true",
                        help="refuse unless the archive was built from the current tree")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    args = parser.parse_args()
    if args.self_test:
        return self_test()
    if args.check_fresh:
        return check_fresh()
    try:
        return build(max(1, args.jobs))
    except (Refused, fp_gate.Unreadable) as exc:
        print(f"FAIL: {exc}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
