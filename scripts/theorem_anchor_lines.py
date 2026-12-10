#!/usr/bin/env python3
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
"""The Lean source lines the positive tier anchors match, for the
theorem-liveness gate (`tests/TheoremLivenessGate.lean`, WS-SX SX46).

An anchor roots the declarations whose source lines it matches, so the lines
are found by running each anchor's own search, not by reading its pattern:
`check_anchor_consistency.classify_search` decides what is a positive anchor and
reduces it to its search command (one answer for both gates), and the search is
re-run with its match language and file filters kept and its output options
replaced (`rg --json`, `grep -nH`).  Only `.lean` files under `SeLe4n/` and
`tests/` and `Main.lean` are kept.  Output: one `path<TAB>first<TAB>last` per
match, 1-based lines.

Every search runs in the comment-free code view the anchors themselves run in
(`lean_code_view.overlay`, the overlay `test_lib.sh`'s `_run_with_view` builds
at the same path), so a pattern that matches only inside a comment or a
docstring is no evidence that a declaration is live.  The view keeps every
line where it was, so its line numbers are the source's.

A search that errors (exit status 2), an option neither table knows, or a tree
whose anchors match no Lean line fails the run: a derivation that found nothing
decided nothing.
"""
import concurrent.futures
import glob
import json
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_anchor_consistency as anchors  # noqa: E402
import lean_code_view  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

#: The options kept: those that change what matches or which files are read.
KEEP = {
    "rg": ({"-e", "--regexp", "-f", "--file", "-g", "--glob", "--iglob", "-t", "--type",
            "-T", "--type-not", "--type-add", "--type-clear", "--engine", "-E", "--encoding"},
           {"-i", "--ignore-case", "-s", "--case-sensitive", "-S", "--smart-case", "-F",
            "--fixed-strings", "-w", "--word-regexp", "-x", "--line-regexp", "-U",
            "--multiline", "--multiline-dotall", "-P", "--pcre2", "--hidden", "--no-ignore",
            "-u", "--unrestricted", "-a", "--text", "--crlf", "-L", "--follow", "--no-config"}),
    "grep": ({"-e", "--regexp", "-f", "--file", "--include", "--exclude", "--exclude-dir"},
             {"-E", "--extended-regexp", "-F", "--fixed-strings", "-G", "--basic-regexp", "-P",
              "--perl-regexp", "-i", "--ignore-case", "-y", "-w", "--word-regexp", "-x",
              "--line-regexp", "-r", "--recursive", "-R", "--dereference-recursive", "-a",
              "--text"}),
}
KEEP["egrep"] = KEEP["fgrep"] = KEEP["grep"]


def lean_target(t: str) -> bool:
    """A target whose search can match a package Lean source line."""
    if "$" in t:
        return False
    p = os.path.normpath(t)
    if p == "Main.lean":
        return True
    if not (p == "SeLe4n" or p == "tests" or p.startswith("SeLe4n/") or p.startswith("tests/")):
        return False
    return p.endswith(".lean") or os.path.isdir(os.path.join(ROOT, p))


def rerun_argv(argv: list[str]):
    """The search with its output options replaced, or `None` when it reads no
    Lean source.  Raises on an option neither table knows."""
    tool = argv[0]
    valued, bare = anchors._OPTION_TABLES[tool]
    keep_valued, keep_bare = KEEP[tool]
    out, i, pattern_given = [], 1, False
    while i < len(argv) and argv[i].startswith("-") and argv[i] != "--":
        tok = argv[i]
        name = tok.split("=", 1)[0] if tok.startswith("--") else tok
        if tok.startswith("--") and "=" in tok:
            if name in keep_valued:
                out.append(tok)
                pattern_given |= name in ("--regexp", "--file")
            elif name not in valued and name not in bare:
                raise ValueError(f"unknown option {tok} in {argv}")
            i += 1
            continue
        if tok in valued:
            if tok in keep_valued:
                out += [tok, argv[i + 1]]
                pattern_given |= tok in ("-e", "--regexp", "-f", "--file")
            i += 2
            continue
        if tok in bare:
            if tok in keep_bare:
                out.append(tok)
            i += 1
            continue
        if anchors._split_short_cluster(tok, valued, bare):
            out += ["-" + ch for ch in tok[1:] if "-" + ch in keep_bare]
            i += 1
            continue
        raise ValueError(f"unknown option {tok} in {argv}")
    if i < len(argv) and argv[i] == "--":
        i += 1
    rest = argv[i:]
    if not pattern_given:
        out += ["-e", rest[0]]
        rest = rest[1:]
    # A target the anchor's shell would glob-expand is expanded the same way.
    expanded = []
    for t in rest:
        if any(ch in t for ch in "*?[") and "$" not in t:
            expanded += sorted(os.path.relpath(x, ROOT) for x in glob.glob(os.path.join(ROOT, t)))
        else:
            expanded.append(t)
    targets = [t for t in expanded if lean_target(t)]
    if not targets:
        return None
    head = [tool, "--json"] if tool == "rg" else [tool, "-nH"]
    return head + out + ["--"] + targets


#: The code view's directory, the one `test_lib.sh`'s `_ensure_lean_code_view`
#: builds, so the gate and the anchors read one overlay.
CODE_VIEW = os.path.join(ROOT, ".lake", "build", "leancodeview")


def matches(view: str, cmd: list[str]) -> list[tuple[str, int, int]]:
    """The `(path, first, last)` of each Lean line span the search matches in
    the code view `view`."""
    r = subprocess.run(cmd, cwd=view, capture_output=True, text=True, check=False)
    if r.returncode not in (0, 1):
        raise RuntimeError(f"search failed ({r.returncode}): {cmd}: {r.stderr.strip()}")
    out = []
    if cmd[0] == "rg":
        for line in r.stdout.splitlines():
            msg = json.loads(line)
            if msg.get("type") != "match":
                continue
            d = msg["data"]
            path = d["path"].get("text")
            text = d["lines"].get("text", "")
            first = d["line_number"]
            out.append((path, first, first + max(text.rstrip("\n").count("\n"), 0)))
    else:
        for line in r.stdout.splitlines():
            path, num, _ = line.split(":", 2)
            out.append((path, int(num), int(num)))
    return [(os.path.normpath(p), a, b) for p, a, b in out if p and p.endswith(".lean")]


def searches() -> list[list[str]]:
    """Every positive anchor's re-run search over Lean source, deduplicated."""
    seen, out = set(), []
    for script in anchors.discover_anchor_scripts():
        with open(os.path.join(ROOT, script), encoding="utf-8") as f:
            text = f.read()
        for _, raw in anchors.logical_lines(text):
            line = raw.strip()
            if line.startswith("#"):
                continue
            got = anchors.classify_search(line)
            if got is None or got[0] != "anchor" or got[1]:
                continue
            cmd = rerun_argv(got[5])
            if cmd is not None and tuple(cmd) not in seen:
                seen.add(tuple(cmd))
                out.append(cmd)
    return out


def main() -> int:
    cmds = searches()
    view = lean_code_view.overlay(CODE_VIEW)
    spans = set()
    with concurrent.futures.ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as pool:
        for got in pool.map(lambda c: matches(view, c), cmds):
            spans.update(got)
    if not cmds or not spans:
        print("theorem_anchor_lines: no positive anchor matched a Lean line", file=sys.stderr)
        return 1
    for path, first, last in sorted(spans):
        print(f"{path}\t{first}\t{last}")
    print(f"theorem_anchor_lines: {len(cmds)} searches, {len(spans)} spans", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
