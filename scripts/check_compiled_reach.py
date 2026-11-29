#!/usr/bin/env python3
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/hatter6822/seLe4n/blob/main/LICENSE
"""Run the compiled-reach gate (`tests/CompiledReachGate.lean`, D69/D70) with
its class-(2) roots derived from `lakefile.toml`.

Class (2) is every `lean_exe` root module (`--exe`) and every module of every
`lean_lib` other than the kernel's own `SeLe4n` (`--lib`): the library's
`roots`, or its name, and each module its `globs` name, a `.+`/`.*` glob
expanded over the source tree the way Lake expands it.  The file is read with
`tomllib`, never parsed by hand; a lakefile with no `lean_exe` or no other
`lean_lib` is refused, because a derivation that found nothing decided
nothing.  Every root module is built first, so the gate reads current
`.olean`s.  Remaining arguments (`--print`, `--symbols FILE`) pass through.
"""
import os
import subprocess
import sys
import tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PINS = "scripts/compiled_reach_pins.json"
KERNEL_LIB = "SeLe4n"


def expand_glob(glob):
    """A Lake module glob: `M` names M, `M.+` every proper submodule of M,
    `M.*` M and every submodule."""
    if glob.endswith(".+") or glob.endswith(".*"):
        base = glob[:-2]
        out = [base] if glob.endswith(".*") else []
        top = os.path.join(ROOT, *base.split("."))
        for dirpath, _, files in os.walk(top):
            for f in sorted(files):
                if f.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(dirpath, f[:-5]), ROOT)
                    out.append(".".join(rel.split(os.sep)))
        return sorted(out)
    return [glob]


def derive(lake):
    exes = [e.get("root", e["name"]) for e in lake.get("lean_exe", [])]
    libs = []
    for lib in lake.get("lean_lib", []):
        if lib["name"] == KERNEL_LIB:
            continue
        mods = list(lib.get("roots", [lib["name"]]))
        for g in lib.get("globs", []):
            mods += expand_glob(g)
        libs += mods
    if not exes:
        raise SystemExit("check_compiled_reach: lakefile.toml declares no lean_exe")
    if not libs:
        raise SystemExit("check_compiled_reach: lakefile.toml declares no lean_lib besides SeLe4n")
    if not any(lib["name"] == KERNEL_LIB for lib in lake.get("lean_lib", [])):
        raise SystemExit("check_compiled_reach: lakefile.toml declares no SeLe4n lean_lib")
    return list(dict.fromkeys(exes)), list(dict.fromkeys(libs))


def main(argv):
    with open(os.path.join(ROOT, "lakefile.toml"), "rb") as f:
        exes, libs = derive(tomllib.load(f))
    build = ["lake", "build", "compiled_reach_gate"] + [m + ":olean" for m in exes + libs]
    subprocess.run(build, cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    gate = ["lake", "env", ".lake/build/bin/compiled_reach_gate",
            "--exe", *exes, "--lib", *libs, "--pins", PINS, *argv]
    return subprocess.run(gate, cwd=ROOT).returncode


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
