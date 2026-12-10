#!/usr/bin/env python3
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
"""Run the theorem-liveness gate (`tests/TheoremLivenessGate.lean`, WS-SX SX46,
D74) with its inputs derived from the tree.

* `--mods`: every library module, one per `.lean` file under `SeLe4n/` (the
  filesystem is the module list), and `Main`.
* `--tests`: every `lean_exe` root module other than `Main`, read from
  `lakefile.toml` with `tomllib`.
* `--anchors`: the Lean lines the positive tier anchors match
  (`theorem_anchor_lines.py`, which re-runs each anchor's own search).
* `--snippets`: the Tier 3 Lean surface modules, the roots of every
  `lakefile.toml` library rooted under `tests/` (WS-SX SX47).  The gate reads
  the names they use as anchors, not as code roots.  A library that mixes
  `tests.` roots with others, or names its modules by `globs`, is refused:
  its snippet modules could not be told from the rest.
* `--pins`: `scripts/theorem_liveness_pins.txt`.
* `--duplicate-exemptions`: `scripts/theorem_duplicate_exemptions.txt`, the
  theorems kept although another theorem states the same type: frozen-stack
  copies, and copies a plan row is to restate (WS-SX SX50, SX52).

Every module is built first, so the gate reads current `.olean`s and
`.ilean`s.  An empty derivation is refused.  `--print` passes through.
"""
import os
import subprocess
import sys
import tempfile

import tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PINS = "scripts/theorem_liveness_pins.txt"
DUPLICATE_EXEMPTIONS = "scripts/theorem_duplicate_exemptions.txt"


def library_modules():
    out = []
    for dirpath, _, files in os.walk(os.path.join(ROOT, "SeLe4n")):
        for f in files:
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(dirpath, f[:-5]), ROOT)
                out.append(".".join(rel.split(os.sep)))
    if not out:
        raise SystemExit("check_theorem_liveness: no library module under SeLe4n/")
    return sorted(out) + ["Main"]


def test_modules():
    with open(os.path.join(ROOT, "lakefile.toml"), "rb") as f:
        lake = tomllib.load(f)
    out = [e.get("root", e["name"]) for e in lake.get("lean_exe", [])]
    out = sorted(set(m for m in out if m != "Main"))
    if not out:
        raise SystemExit("check_theorem_liveness: lakefile.toml declares no test lean_exe")
    return out


def snippet_modules():
    with open(os.path.join(ROOT, "lakefile.toml"), "rb") as f:
        lake = tomllib.load(f)
    out = []
    for lib in lake.get("lean_lib", []):
        roots = lib.get("roots", [lib["name"]])
        under = [r.split(".")[0] == "tests" for r in roots]
        if not any(under):
            continue
        if not all(under) or "globs" in lib:
            raise SystemExit(f"check_theorem_liveness: library {lib['name']} mixes tests/ roots "
                             "with others or uses globs; its snippet modules cannot be derived")
        out += roots
    if not out:
        raise SystemExit("check_theorem_liveness: lakefile.toml declares no library rooted under tests/")
    return sorted(set(out))


def main(argv):
    mods, tests, snippets = library_modules(), test_modules(), snippet_modules()
    build = ["lake", "build", "theorem_liveness_gate"] + [m + ":olean" for m in mods + tests + snippets]
    subprocess.run(build, cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    with tempfile.TemporaryDirectory() as tmp:
        paths = {k: os.path.join(tmp, k + ".txt") for k in ("mods", "tests", "snippets", "anchors")}
        with open(paths["mods"], "w") as f:
            f.write("\n".join(mods) + "\n")
        with open(paths["tests"], "w") as f:
            f.write("\n".join(tests) + "\n")
        with open(paths["snippets"], "w") as f:
            f.write("\n".join(snippets) + "\n")
        with open(paths["anchors"], "w") as f:
            r = subprocess.run([sys.executable, os.path.join(ROOT, "scripts", "theorem_anchor_lines.py")],
                               cwd=ROOT, stdout=f, check=False)
        if r.returncode != 0:
            print("FAIL: the anchor lines could not be derived", file=sys.stderr)
            return 1
        gate = ["lake", "env", ".lake/build/bin/theorem_liveness_gate",
                "--mods", paths["mods"], "--tests", paths["tests"],
                "--anchors", paths["anchors"], "--snippets", paths["snippets"], "--pins", PINS,
                "--duplicate-exemptions", DUPLICATE_EXEMPTIONS, *argv]
        return subprocess.run(gate, cwd=ROOT, check=False).returncode


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
