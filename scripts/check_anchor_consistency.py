#!/usr/bin/env python3
"""Anchor-set satisfiability gate.

The tiered suites pin the invariant surface with two opposed helpers:
`run_check` (and `run_prose_check`) assert a pattern is PRESENT, while
`run_negative_check` (and `run_prose_negative_check`) assert it is ABSENT.
Nothing previously checked that the two sets are consistent, so a cut that
deleted a theorem, added the negative pin forbidding its return, and left the
original positive anchor in place produced an anchor set no tree can satisfy.

That is a silent failure in the worst place: the contradiction only surfaces in
the Full lane, several commits after the cut that introduced it, and it reads as
"the invariant surface regressed" rather than "two anchors disagree".

This gate is deliberately STATIC — it reads the anchor declarations rather than
running them — so it belongs in the fast hygiene lane and fires on the PR that
introduces the contradiction.

**Every helper invocation is classified, and the classification is exhaustive.**
An absence pin is not always spelled `run_negative_check`: a couple of dozen live
anchors say it with `run_check "…" bash -c "! rg …"` or
`run_check "…" bash -c "if rg …; then …; exit 1; fi"`, and a parser that expected
`rg` immediately after the label filed none of them — so a positive anchor could
contradict one and this gate would still report PASS.  Reading the shell wrapper
is half the fix; the other half is that an invocation which searches but cannot
be reduced to a single (pattern, target) is a **hard failure** rather than a
skip, because "the gate could not read it" and "the gate checked it" must never
produce the same PASS line.  The one tolerated middle case is a search whose
result is *composed* — piped through a filter, conjoined, or read out of a
process substitution.  Those pin a property of the composition rather than of a
pattern, so they have no counterpart to contradict; they are counted and named
(`--list`) instead of being silently dropped.

**And "composed" means composed, not "quoted through a shell"** (`v0.35.120`).
The paragraph above was written when the shell-wrapper reader recognised only the
two *absence* forms (`! rg …`, `if rg …; then … fi`), so everything else inside a
`bash -lc` fell to `filtered` — and that exclusion carried the justification
above, which is true of a pipeline and **false** of a bare `rg PATTERN FILE` that
happens to be quoted through a shell.  Measured: of the 987 invocations filed
`filtered`, **976 reduced to exactly one (pattern, target)** and 11 were
genuinely composed.  So this gate compared 4475 of the tree's 5704 anchors — 83%
— while its PASS line read as coverage of the anchor *set*, and the 17% it
skipped is exactly the family the bounded-gap rule mandates: a gap pattern
carries a `\n`, so it cannot be written as a bare argv and every one of those
anchors is a `bash -lc`.  A shell-quoted search is reduced the same way a bare
one is now, so the two spellings are one answer rather than two, and 5573
anchors are compared with 11 honestly excluded.

The class is this file's own (*a recognised set is not a derived set*), inside the
gate written to keep the anchor set honest, and it failed silently by
construction: an excluded anchor is never examined, so no count moved and nothing
read as missing.  What it could not have caught either way is **two positives**
over one subject — jointly satisfiable in the abstract, since a file may hold two
matching lines, and unsatisfiable only given a fact about the subject that no
scanner has (*this file declares that name once*).  That question is decided by
running the anchor, which is `scripts/check_changed_file_anchors.sh`'s job.

Exit status: 0 when the anchor set is satisfiable, 1 otherwise.
"""

from __future__ import annotations

import os
import argparse
import pathlib
import re
import shlex
import subprocess
import sys
import tempfile

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent

# Scripts whose anchors are checked — **discovered, not listed**.
#
# The hand-written list this replaces had gone stale in the way a hand-written
# list does: it named `test_tier2_smoke.sh`, which does not exist, and omitted
# `test_tier2_{trace,determinism,negative}.sh`, both Tier 4 suites and Tier 5.
# Five live suites were therefore unchecked, and because a missing path was
# skipped in silence the gate reported PASS over them just as confidently as
# over the four it actually read.  A satisfiability gate that quietly covers
# less than it claims is worse than none: it converts "unverified" into
# "verified", which is the reading its PASS line invites.
#
# Discovery keeps it honest — a tier script added tomorrow is covered the day it
# lands, and one renamed cannot silently drop out.
TIER_SCRIPT_GLOB = "test_tier*.sh"


def discover_anchor_scripts() -> list[str]:
    """Every tiered suite, by discovery.

    Sorted for a stable report order.  An empty result is a hard error rather
    than an empty pass: it means the glob has stopped matching the tree, which
    is the same fail-open this function exists to remove.
    """
    scripts = sorted(
        str(p.relative_to(REPO_ROOT))
        for p in (REPO_ROOT / "scripts").glob(TIER_SCRIPT_GLOB)
        if p.is_file()
    )
    if not scripts:
        raise SystemExit(
            f"FAIL: anchor-set satisfiability — no tier suites matched "
            f"scripts/{TIER_SCRIPT_GLOB}; the gate would have checked nothing "
            f"and reported PASS."
        )
    return scripts

# A helper invocation, split at the label.  Everything after it is a command,
# and *which* command decides whether the line is an anchor at all — which is
# why the rest is handed to a shell-aware splitter rather than matched by a
# regex that assumed `rg` came next.
HELPER_RE = re.compile(
    r"""^run_(?P<prose>prose_)?(?P<neg>negative_)?check(?:_with_timeout)?\s+
        "(?P<label>[A-Z-]+)"\s+
        (?P<rest>.+)$
    """,
    re.VERBOSE,
)

# Helper *detection*, deliberately weaker than `HELPER_RE`: the name alone.
# Whether the rest parses decides `anchor` vs `unparsed`; it must not decide
# whether the line is an anchor at all, or a label spelling nobody anticipated
# silently removes a pin from the comparison.
HELPER_NAME_RE = re.compile(r"^run_(?:prose_)?(?:negative_)?check(?:_with_timeout)?\s")

# The tools an anchor can be built out of.  Word-bounded so a path like
# `scripts/egrep_wrapper.sh` is not read as naming one.
SEARCH_TOOLS = ("rg", "grep", "egrep", "fgrep")
SEARCH_TOOL_RE = re.compile(
    r"(?<![\w./-])(?:" + "|".join(SEARCH_TOOLS) + r")(?![\w-])")

# Anything that composes a command with another one, or derives its input.  A
# search whose result is piped, conjoined, or read out of a process substitution
# does not pin "this pattern is absent from this file" — it pins something about
# the composition — so these mark the boundary of what can be compared.
#
# Tested against *tokens*, never against the raw text.  Half the suites' patterns
# are alternations — `rg "SeLe4n\.Testing\.rc(AcceptAll|DenyAll)" …` — so a
# substring test for `|` or `(` reads the regex as a pipeline and files a live
# absence pin as uncomparable.  `shlex` with `punctuation_chars` splits an
# *unquoted* operator into its own token and leaves a quoted one inside the word,
# which is exactly the distinction that matters here.
_OPERATOR_CHARS = set("();<>|&")
_OPERATOR_WORDS = {"[[", "]]", "!", "{", "}"}


def _shell_tokens(s: str) -> list[str]:
    """Bash's words for `s`, with unquoted operators as separate tokens."""
    lexer = shlex.shlex(s, posix=True, punctuation_chars=True)
    lexer.whitespace_split = True
    return list(lexer)


def _is_composed(tokens: list[str]) -> bool:
    """Does this token stream join commands, or derive one's input?"""
    return any(
        tok in _OPERATOR_WORDS or (tok != "" and set(tok) <= _OPERATOR_CHARS)
        for tok in tokens)


# Option arity, **per tool**.  The word after an option is its value or the
# pattern depending on the option, and skipping the flag alone made
# `rg -g '*.lean' forbidden SeLe4n` parse as pattern `*.lean` with `forbidden` as
# a target — filed under a key nothing could contradict, so the gate passed over
# it.
#
# Per tool because the two disagree on a letter the suites actually use: `-E` is
# `--extended-regexp` in `grep` (a bare switch, live here as `grep -nwE`) and
# `--encoding` in `rg` (which takes a value).  One shared table would either
# refuse `grep -nwE` or swallow rg's encoding argument.
#
# `-e`/`--regexp` is the special one in both: its value IS the pattern.
_RG_VALUE = {
    "-e", "--regexp", "-f", "--file", "-g", "--glob", "--iglob",
    "-t", "--type", "-T", "--type-not", "--type-add", "--type-clear",
    "-m", "--max-count", "-A", "--after-context", "-B", "--before-context",
    "-C", "--context", "-M", "--max-columns", "-d", "--max-depth",
    "-r", "--replace", "--sort", "--sortr", "--color", "--colors",
    "-E", "--encoding", "--pre", "--ignore-file", "--context-separator",
    "--field-context-separator", "--field-match-separator",
    "--path-separator", "-j", "--threads", "--engine", "--stats-format",
}
_RG_BARE = {
    "-n", "--line-number", "-N", "--no-line-number", "-q", "--quiet",
    "-w", "--word-regexp", "-x", "--line-regexp", "-i", "--ignore-case",
    "-s", "--case-sensitive", "-S", "--smart-case", "-F", "--fixed-strings",
    "-U", "--multiline", "--multiline-dotall", "-o", "--only-matching",
    "-c", "--count", "--count-matches", "-l", "--files-with-matches",
    "--files-without-match", "-H", "--with-filename", "-I", "--no-filename",
    "--hidden", "--no-ignore", "-u", "--unrestricted", "-a", "--text",
    "-z", "--search-zip", "--no-heading", "--heading", "--vimgrep",
    "--json", "--null", "-0", "--no-config", "--pcre2", "-P",
    "--no-messages", "--binary", "-p", "--pretty", "--trim", "--invert-match",
    "-v", "-L", "--follow", "--one-file-system", "--crlf", "--debug",
}
_GREP_VALUE = {
    "-e", "--regexp", "-f", "--file", "-m", "--max-count",
    "-A", "--after-context", "-B", "--before-context", "-C", "--context",
    "-d", "--directories", "-D", "--devices", "--include", "--exclude",
    "--exclude-dir", "--exclude-from", "--label", "--binary-files",
    "--color", "--colour", "--group-separator", "--NUM",
}
_GREP_BARE = {
    "-E", "--extended-regexp", "-F", "--fixed-strings", "-G", "--basic-regexp",
    "-P", "--perl-regexp", "-i", "--ignore-case", "-y", "-v", "--invert-match",
    "-w", "--word-regexp", "-x", "--line-regexp", "-c", "--count",
    "-l", "--files-with-matches", "-L", "--files-without-match",
    "-o", "--only-matching", "-q", "--quiet", "--silent", "-s", "--no-messages",
    "-n", "--line-number", "-H", "--with-filename", "-h", "--no-filename",
    "-b", "--byte-offset", "-u", "--unix-byte-offsets", "-Z", "--null",
    "-z", "--null-data", "-a", "--text", "-I", "-r", "--recursive",
    "-R", "--dereference-recursive", "-U", "--binary", "--line-buffered",
    "-T", "--initial-tab", "--no-group-separator",
}

# `egrep`/`fgrep` are `grep` with a preset pattern mode.
_OPTION_TABLES = {
    "rg": (_RG_VALUE, _RG_BARE),
    "grep": (_GREP_VALUE, _GREP_BARE),
    "egrep": (_GREP_VALUE, _GREP_BARE),
    "fgrep": (_GREP_VALUE, _GREP_BARE),
}
_PATTERN_OPTIONS = {"-e", "--regexp"}

# Options that NARROW which files are searched.  Two anchors carrying different
# ones can both hold — `-g '*.md'` and `-g '*.lean'` over one directory search
# disjoint files — so they must reach the comparison rather than be consumed and
# forgotten.
_FILE_FILTER_OPTIONS = {"-g", "--glob", "--iglob", "-t", "--type", "-T",
                        "--type-not", "--glob-case-insensitive"}

# PR #873 round 10: the flags that change the **match language**, not just the
# output.  They were parsed and thrown away, so `rg -i foo F` and `rg foo F`
# collapsed to one `(pattern, target)` key and a file containing only `FOO` —
# which satisfies the first and not the second — was reported as a contradiction.
# Retaining them lets `_mode_allows` compare only languages that can contradict.
_MODE_FLAGS: dict[str, set[str]] = {
    "-i": {"i"}, "--ignore-case": {"i"},
    "-s": {"s"}, "--case-sensitive": {"s"},
    "-S": {"S"}, "--smart-case": {"S"},
    "-F": {"F"}, "--fixed-strings": {"F"},
    "-w": {"w"}, "--word-regexp": {"w"},
    "-x": {"x"}, "--line-regexp": {"x"},
    "-G": set(), "--basic-regexp": set(),
    "-E": set(), "--extended-regexp": set(),
    "-P": set(), "--perl-regexp": set(),
}


def _mode_allows(p_mode: frozenset, n_mode: frozenset) -> bool:
    """May a negative anchor in `n_mode` contradict a positive one in `p_mode`?

    A contradiction says *every* line the positive requires also contains what
    the negative forbids.  That needs the negative's match language to be **no
    stricter** than the positive's:

    * a negative anchored at a word or line boundary (`-w`, `-x`) does not match
      the same text found mid-token, so containment inside the positive's
      literal run implies nothing;
    * a case-sensitive negative against a case-insensitive positive is escaped
      by any line whose case differs — the reviewer's `rg -i foo` / `rg foo`
      pair, satisfied together by a file holding only `FOO`;
    * `-S` (smart case) is case-sensitivity that depends on the pattern's own
      spelling, which this gate does not model, so it refuses rather than guess;
    * differing **file filters** (`-g`, `-t`) mean the two searches may be
      looking at disjoint files, so no contradiction can be proven.

    The converse directions are all sound: a *more* permissive negative, or a
    boundary-anchored positive, only narrows what the positive can be satisfied
    by."""
    if {"w", "x"} & n_mode:
        return False
    if "S" in p_mode or "S" in n_mode:
        return False
    if "i" in p_mode and "i" not in n_mode:
        return False
    # PR #873 round 16: **the negative's file set must cover the positive's.**
    # `-g`, `-t` and friends narrow which files are searched, so `rg -g '*.md'
    # foo D` and `rg -g '*.lean' foo D` are satisfiable together over one
    # directory -- they look at disjoint files.  The options were consumed and
    # dropped, collapsing both to the same (pattern, target, mode) and reporting
    # a contradiction that would fail CI on a sound suite.
    #
    # Directional, like `_scope_contains` and for the same reason: an unfiltered
    # negative searches everything and so covers any filtered positive, while a
    # filtered negative forbids nothing outside its own files and cannot
    # contradict an unfiltered positive.  Identical filters are the same set.
    # Anything else is two glob languages whose overlap this gate does not
    # model, and a difference it cannot reason about stops the comparison rather
    # than being assumed away.
    p_filters = {m for m in p_mode if m.startswith("filter:")}
    n_filters = {m for m in n_mode if m.startswith("filter:")}
    if n_filters and n_filters != p_filters:
        return False
    return True


def _scope_contains(outer: str, inner: str) -> bool:
    """Does search scope `outer` cover everything scope `inner` covers?

    `rg` positional arguments are files **or directories**, and the suites use
    both — so comparing the target strings for equality (PR #873 round 10's
    finding) skipped a negative anchor over `SeLe4n/` against a positive over
    `SeLe4n/Foo.lean`, which is a real contradiction: the positive requires a
    match in a file the negative forbids it in.

    Directional on purpose.  The reverse — a positive over a *directory* and a
    negative over one file in it — is satisfiable, because the positive can be
    met by a different file, so it must not be reported."""
    o, i = outer.rstrip("/"), inner.rstrip("/")
    return o == i or i.startswith(o + "/")


def _split_short_cluster(tok: str, valued: set[str], bare: set[str]) -> bool:
    """Is `-nwE` a cluster of *bare* short flags for this tool?

    Clustered short flags are live in the suites (`grep -nwE`, `rg -Un`), and a
    cluster is only safe to skip when every letter is a bare switch: a valued one
    hiding inside (`-nge`) would swallow the next word as its argument while the
    parser went looking for the pattern.
    """
    if len(tok) < 2 or tok.startswith("--"):
        return False
    for ch in tok[1:]:
        flag = "-" + ch
        if flag in valued or flag not in bare:
            return False
    return True


#: Environment assignments a search may carry and still be reducible to
#: `(pattern, target)`.  A `NAME=VALUE` prefix is part of the command, so
#: `LC_ALL=C rg P F` still pins pattern `P` in file `F` -- but only where the
#: variable cannot change what MATCHES.  `RIPGREP_CONFIG_PATH` and
#: `GREP_OPTIONS` can (they inject flags), so the set is closed and anything
#: outside it makes the invocation unreadable rather than silently reduced.
#:
#: **And "collation-only" was a claim about these members that is FALSE of a
#: locale-sensitive tool** (`v0.35.152`, PR #897 review).  POSIX gives `LC_CTYPE`
#: the character-class question, and `LC_ALL` and `LANG` set it; measured on this
#: runner, GNU `grep -c '^[[:alpha:]]*$'` over `aeb` spelled with a U+00E9
#: answers **0** under `LC_ALL=C` and **1** under `LC_ALL=C.UTF-8`.  So a
#: C-locale negative and a UTF-8 positive over one pattern and one file are two
#: DIFFERENT searches, and stripping both prefixes collapsed them into one key
#: and reported a contradiction that is not one -- a gate refusing valid input,
#: which `v0.35.120` records as a defect in its own right.
#:
#: *An exclusion's stated reason is a claim about its members*, so the membership
#: test is now that relation: the prefix is strippable only ahead of a tool whose
#: matching the locale cannot reach.  Measured before choosing, and the answer is
#: per tool rather than per variable -- the same probe under `rg` answers
#: identically in all three locales, because Rust's regex engine consults no
#: locale at all.
LOCALE_ASSIGNMENTS = frozenset({"LC_ALL", "LANG", "LC_CTYPE"})

#: ...and the tools those are inert ahead of.  `rg` alone: `grep`, `egrep` and
#: `fgrep` are GNU's, and the measurement above is theirs.  A locale-prefixed
#: `grep` anchor is REFUSED (the caller's `unparsed` arm, a hard failure) rather
#: than reduced, which is the fail-closed direction for a scanner building
#: requirements and costs the tree nothing: it carries **zero** locale-prefixed
#: anchors today, against 6032 `rg` and 3 `grep` invocations.
LOCALE_INDEPENDENT_SEARCH_TOOLS = frozenset({"rg"})

COLLATION_ONLY_ASSIGNMENTS = frozenset({"LC_COLLATE"}) | LOCALE_ASSIGNMENTS

_ENV_ASSIGNMENT = re.compile(r"^([A-Za-z_][A-Za-z_0-9]*)=")


def _strip_env_prefix(argv: list[str]) -> list[str] | None:
    """`argv` without its leading `NAME=VALUE` words, or `None` to refuse it.

    `None` for an assignment outside `COLLATION_ONLY_ASSIGNMENTS`, so an
    unmodelled variable reaches the caller's `unparsed` arm -- a hard failure --
    rather than being reduced as though the prefix were absent.  That is the
    fail-closed direction for a scanner building *requirements*: a requirement
    dropped is a check nobody runs.

    ...and `None` for a LOCALE assignment ahead of a tool whose matching the
    locale reaches, which is every one of them but `rg`.  Stripping it would make
    two different searches share a key; see `LOCALE_ASSIGNMENTS` for the
    measurement.  The head is read AFTER the prefix, because that is where the
    tool is.
    """
    i = 0
    locale_seen = False
    while i < len(argv):
        m = _ENV_ASSIGNMENT.match(argv[i])
        if m is None:
            break
        if m.group(1) not in COLLATION_ONLY_ASSIGNMENTS:
            return None
        locale_seen = locale_seen or m.group(1) in LOCALE_ASSIGNMENTS
        i += 1
    rest = argv[i:]
    if locale_seen and (not rest
                        or os.path.basename(rest[0])
                        not in LOCALE_INDEPENDENT_SEARCH_TOOLS):
        return None
    return rest


def _search_invocation(argv: list[str]):
    """`(pattern, targets)` if `argv` is a plain search, else `None`.

    Option arity is read from a table rather than guessed from shape.  The
    previous version skipped any word starting with `-` and took the next word as
    the pattern, which is right for a bare switch and wrong for every option that
    takes a separate value — `rg -g '*.lean' forbidden SeLe4n` was parsed as
    pattern `*.lean`.  An option in neither table is refused (`None` → the caller
    reports it as unparsed, which is a hard failure) rather than parsed on a
    guess: an unknown flag has unknown arity.

    A search with no target reads stdin and pins nothing about the tree, so it is
    not an anchor.
    """
    if not argv or argv[0] not in _OPTION_TABLES:
        return None
    valued, bare = _OPTION_TABLES[argv[0]]
    i, pattern = 1, None
    mode: set[str] = set()
    filters: set[str] = set()
    while i < len(argv) and argv[i].startswith("-") and argv[i] != "--":
        tok = argv[i]
        # `-v` inverts the match, so the invocation succeeds on the lines that do
        # NOT contain the pattern — the opposite of what a positive anchor
        # claims.  Reading it as a plain pin would invert the polarity silently.
        if tok == "--invert-match" or (
                not tok.startswith("--") and "v" in tok[1:]):
            return None
        if tok.startswith("--") and "=" in tok:
            # `--glob=…` carries its value; nothing to consume.
            name = tok.split("=", 1)[0]
            if name not in valued and name not in bare:
                return None
            if name in _PATTERN_OPTIONS:
                if pattern is not None:
                    return None          # two patterns: not one pinned string
                pattern = tok.split("=", 1)[1]
            elif name in _FILE_FILTER_OPTIONS:
                # PR #873 round 16: a file filter NARROWS the search, so two
                # anchors carrying different ones may be searching disjoint
                # files and cannot contradict.  Consuming the value and
                # forgetting it made `-g '*.md'` and `-g '*.lean'` compare as
                # the same target.
                filters.add(f"{name}={tok.split('=', 1)[1]}")
            i += 1
            continue
        if tok in valued:
            if i + 1 >= len(argv):
                return None
            if tok in _PATTERN_OPTIONS:
                if pattern is not None:
                    return None
                pattern = argv[i + 1]
            elif tok in _FILE_FILTER_OPTIONS:
                filters.add(f"{tok}={argv[i + 1]}")
            i += 2
            continue
        if tok in bare:
            mode |= _MODE_FLAGS.get(tok, set())
            i += 1
            continue
        if _split_short_cluster(tok, valued, bare):
            for ch in tok[1:]:
                mode |= _MODE_FLAGS.get("-" + ch, set())
            i += 1
            continue
        return None                       # unknown flag, unknown arity
    if i < len(argv) and argv[i] == "--":
        i += 1
    if pattern is None:
        if i >= len(argv):
            return None
        pattern, targets = argv[i], argv[i + 1:]
    else:
        targets = argv[i:]
    if not targets:
        return None
    # `-s` is an explicit case-sensitive override, so it cancels a preceding `-i`.
    if "s" in mode:
        mode.discard("i")
        mode.discard("s")
    # PR #873 round 16: file filters ride in the mode, so `_mode_allows` refuses
    # to compare two anchors whose filters differ — they may be searching
    # disjoint files, and a difference this gate cannot reason about must stop
    # the comparison rather than be dropped from it.
    mode |= {f"filter:{x}" for x in sorted(filters)}
    return pattern, targets, frozenset(mode)


def _wrapped_search(script: str):
    """`(tokens, asserts_absent)` for a shell-wrapped search, or `None`.

    Three shapes, and the third is why this returns a polarity instead of just
    the argv:

        ! rg 'P' F                                   → P must be ABSENT
        if rg 'P' F; then echo …; exit 1; fi         → P must be ABSENT
        if rg 'P' F; then echo ok; else exit 1; fi   → P must be PRESENT

    The earlier version looked for `exit 1` anywhere after `then` and called every
    match an absence assertion.  That reads the third shape backwards: the failing
    exit is in the **else** branch, so the check fails when the search finds
    *nothing*.  Pairing such a line with an ordinary positive anchor for the same
    pattern would have produced a false contradiction and blocked CI on a
    perfectly satisfiable suite — a gate that invents failures is as bad as one
    that misses them.

    So the branches are separated and the polarity comes from *which* branch
    exits: then-only → absent, else-only → present, both or neither → `None`, and
    the caller reports it as unparsed rather than guessing.

    Composition disqualifies: `rg … | grep -v …` asserts that nothing *survives
    the filter*, which is a weaker claim than absence and would be a false
    contradiction if compared as one.  Those are reported as uncompared rather
    than guessed at.
    """
    s = script.strip()
    m = re.match(r"^!\s+(.*)$", s, re.S)
    if m:
        body, asserts_absent = m.group(1), True
    else:
        m = re.match(r"^if\s+(.*?);\s*then\b(.*)\bfi$", s, re.S)
        if not m:
            return None
        body, tail = m.group(1), m.group(2)
        # Split the two branches at a top-level `else`.  `elif` is a third
        # branch this cannot reason about, so it is refused outright.
        if re.search(r"(^|[;\s])elif(\s|$)", tail):
            return None
        parts = re.split(r"(?:^|[;\s])else(?:\s|$)", tail, maxsplit=1)
        then_part = parts[0]
        else_part = parts[1] if len(parts) > 1 else ""
        exits_on_found = bool(re.search(r"\bexit\s+1\b", then_part))
        exits_on_missing = bool(re.search(r"\bexit\s+1\b", else_part))
        if exits_on_found == exits_on_missing:
            # Neither branch fails (a report, not an assertion), or both do
            # (asserts nothing about the pattern either way).
            return None
        asserts_absent = exits_on_found
    try:
        tokens = _shell_tokens(body)
    except ValueError:
        return None
    if _is_composed(tokens):
        return None
    return tokens, asserts_absent


def _bash_script(argv: list[str]):
    """The script `bash -c` / `bash -lc` was handed, if this is such a call."""
    if not argv or argv[0] != "bash":
        return None
    for i, tok in enumerate(argv[1:], 1):
        if tok.startswith("-") and "c" in tok[1:]:
            return argv[i + 1] if i + 1 < len(argv) else None
    return None


def classify_search(line: str):
    """`(kind, is_negative, pattern, targets, mode, argv)` for one helper invocation.

    `argv` is the search command an `anchor` reduces to (the tool, its options,
    its pattern and its targets), and `None` for every other kind; the rest is
    `classify_line`'s answer.

    `kind` is one of:

    * `anchor` — a single pattern pinned present or absent in named files.
    * `plain` — the command names no search tool, so it is not an anchor at all
      (a build, a python gate, a `test -x`).  Decided by evidence, not by the
      regex failing to match.
    * `filtered` — it *does* search, but composes the result, so no single
      (pattern, target) is pinned.  Counted and reportable, never silently
      dropped.  Since `v0.35.120` this means *composed* and no longer "inside a
      shell wrapper": a plain single search in a `bash -lc` is reduced to an
      `anchor`, because it pins one pattern in one file whatever quotes it.
    * `unparsed` — it searches and this parser cannot say what it pins.  A hard
      failure: an anchor the gate cannot read is an anchor it cannot compare,
      and reporting PASS over it is the fail-open this gate exists to remove.
    """
    m = HELPER_RE.match(line)
    if not m:
        # PR #873 round 14: **a helper line this cannot parse is `unparsed`, not
        # absent.**  `HELPER_RE` demands a `[A-Z-]+` label, but `test_lib.sh`
        # accepts any category string through `log_section`'s default arm.
        # An anchor labelled `"SM9_D"` or `"Tier1"` therefore failed the regex,
        # returned `None`, and the caller read that as "not a helper line" --
        # the anchor vanished from the comparison while the gate reported PASS.
        # That is the fail-open the `unparsed` kind exists to remove, reaching
        # the gate one step earlier than the kind could see: at detection rather
        # than at parsing.  Detection is now by helper NAME alone, so a label
        # grammar can no longer decide whether an anchor is counted.
        if HELPER_NAME_RE.match(line):
            return ("unparsed", False, None, [], frozenset(), None)
        return None
    rest = m.group("rest")
    searches = bool(SEARCH_TOOL_RE.search(rest))
    try:
        argv = _shell_tokens(rest)
    except ValueError:
        # An unbalanced quote — a form this cannot read.
        return ("unparsed" if searches else "plain", False, None, [], frozenset(), None)

    bare = None if _is_composed(argv) else _strip_env_prefix(argv)
    inv = None if bare is None else _search_invocation(bare)
    if inv is not None:
        return ("anchor", bool(m.group("neg")), inv[0], inv[1], inv[2], bare)
    if bare and bare[0] in SEARCH_TOOLS:
        return ("unparsed", False, None, [], frozenset(), None)

    script = _bash_script(argv)
    if script is not None:
        wrapped = _wrapped_search(script)
        if wrapped is not None:
            inner, asserts_absent = wrapped
            inv = _search_invocation(inner)
            if inv is not None:
                # The wrapper's own polarity composes with the helper's.  A script
                # that asserts ABSENCE under `run_check` is a negative anchor; one
                # that asserts PRESENCE under `run_check` is a positive one, and
                # under `run_negative_check` each flips again.
                is_neg = asserts_absent != bool(m.group("neg"))
                return ("anchor", is_neg, inv[0], inv[1], inv[2], inner)
        # `v0.35.120`: A PLAIN SEARCH INSIDE A SHELL WRAPPER IS NOT COMPOSED.
        #
        # Until here, any `bash -lc '…'` whose script this function did not
        # recognise as a *wrapper* fell straight to `filtered` — and `filtered`
        # is excluded from the comparison on the stated ground that such an
        # invocation "pins a property of the composition rather than of a
        # pattern, so it has no counterpart to contradict".  That sentence is
        # true of a pipeline and **false** of a bare `rg PATTERN FILE` that
        # happens to be quoted through a shell, which is the form every
        # multi-line-regex anchor in this tree has to take: the bounded gap
        # `[^\n]*(\n([ \t][^\n]*)?)*` carries a `\n`, so it cannot be written
        # as a bare argv.
        #
        # Measured before changing anything: of the 987 invocations this branch
        # filed as `filtered`, **976 reduce to exactly one (pattern, target)**
        # and 11 are genuinely composed.  So the gate whose whole purpose is
        # "no two anchors disagree" was comparing 4579 records where it now
        # compares 5573, and its NEGATIVE half was 470 of 742 — over a third of
        # the tree's absence pins compared against nothing, while its PASS line
        # read as coverage of the set.  The skipped family is
        # precisely the one the bounded-gap rule mandates.  That
        # is this file's own domain rule (*a recognised set is not a derived
        # set*) inside the gate written to keep the anchor set honest, and it is
        # silent by construction: an excluded anchor is never examined, so no
        # count moves.
        #
        # The reduction is the same one a bare argv gets, so a shell-quoted
        # anchor and an unquoted one are now compared by one answer rather than
        # by two. `_is_composed` still decides what a composition is, so the 11
        # keep their honest exclusion.
        try:
            inner = _shell_tokens(script)
        except ValueError:
            # An unbalanced quote inside the script.  Fail closed if it searches:
            # "could not read" must not answer the same as "read and clean".
            return ("unparsed" if SEARCH_TOOL_RE.search(script) else "plain",
                    False, None, [], frozenset(), None)
        # `v0.35.147`: `filtered` IS DECIDED, NOT FALLEN INTO.
        #
        # `v0.35.120` narrowed this branch by reducing an uncomposed script to
        # an anchor, and left the *membership* test for `filtered` where it was:
        # a fall-through from every other arm.  A bucket whose stated reason is
        # "it composes the result" and whose membership is "nothing else
        # matched" is this file's own finding one level up — the reason is a
        # claim about the members, and a default branch is a decision.
        #
        # Measured: `LC_ALL=C rg PATTERN FILE` inside a `bash -lc` reduced to
        # nothing (`LC_ALL=C` heads no option table), was not a `SEARCH_TOOLS`
        # head either, and so landed in `filtered` — EXCLUDED from the
        # comparison on a stated ground that is false of it, since an
        # env-prefixed search is a single search.  The bare-argv branch above
        # had no such fall-through and answered `unparsed`, so one spelling of
        # one anchor was compared and the other was not.
        #
        # `_is_composed` now decides `filtered` positively and everything else
        # that searches and does not reduce is `unparsed` — a hard failure,
        # whatever its head, which is strictly the fail-closed direction and is
        # what makes an unmodelled prefix visible on the day it is written
        # rather than silently uncompared.
        if _is_composed(inner):
            return ("filtered" if SEARCH_TOOL_RE.search(script) else "plain",
                    False, None, [], frozenset(), None)
        stripped = _strip_env_prefix(inner)
        reduced = None if stripped is None else _search_invocation(stripped)
        if reduced is not None:
            return ("anchor", bool(m.group("neg")),
                    reduced[0], reduced[1], reduced[2], stripped)
        return ("unparsed" if SEARCH_TOOL_RE.search(script) else "plain",
                False, None, [], frozenset(), None)

    return ("unparsed" if searches else "plain", False, None, [], frozenset(), None)


def classify_line(line: str):
    """`(kind, is_negative, pattern, targets, mode)` for one helper invocation;
    `classify_search` without the reduced command."""
    got = classify_search(line)
    return None if got is None else got[:5]


def logical_lines(text: str):
    """Yield `(first_line_no, joined)` with backslash continuations folded in.

    Six live Tier-3 anchors put the file on the continuation line, and reading
    the physical line stopped at the trailing `\\` — which `\\S+` happily matched,
    so those six were filed under the target `'\\'` and could never collide with
    the anchor they were opposite to.  Bash joins the lines before the helper
    ever sees them; so must this.
    """
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        start = i + 1
        buf = lines[i]
        while buf.rstrip().endswith("\\") and i + 1 < len(lines):
            buf = buf.rstrip()[:-1] + " " + lines[i + 1]
            i += 1
        yield start, buf
        i += 1


def parse_anchors(text: str):
    """Yield `(line_no, kind, is_negative, pattern, target)` per anchor/target.

    One record per *target*: `rg -q 'X' a.rs b.rs` pins `X` absent in both files,
    and reading only the first left the second uncompared.
    """
    for line_no, raw in logical_lines(text):
        line = raw.strip()
        if line.startswith("#"):
            continue
        got = classify_line(line)
        if got is None:
            continue
        kind, is_neg, pattern, targets, mode = got
        if kind != "anchor":
            yield line_no, kind, False, None, None, frozenset()
            continue
        # `^` is an anchoring detail of the regex, not part of the symbol the
        # two helpers are talking about, so normalise it away before comparing.
        # Under `-F` there is no regex, so `^` is a literal character and stays.
        if "F" not in mode:
            pattern = pattern.lstrip("^")
        for target in targets:
            yield line_no, "anchor", is_neg, pattern, target, mode


def _literal_runs(pattern: str, fixed: bool = False) -> list[str] | None:
    """The maximal literal runs of `pattern`, or `None` if it is not decomposable.

    The soundness primitive.  **Every** string matching `pattern` contains each
    returned run as a substring, which is what lets the containment test below
    conclude something about the whole match language from one run.

    An unescaped `.` is a wildcard — `rg` documents `PATTERN` as a regular
    expression and `-F` as what makes metacharacters literal — so it *ends* a run
    rather than contributing a dot to it.  A quantifier, class, group or
    alternation makes even run-decomposition unsound (`a*` does not require an
    `a` at all), so those refuse outright.

    Under `-F` (`fixed`) there is no regex at all: `rg` documents it as what
    makes metacharacters literal, so the pattern is one run of its own text.
    """
    if fixed:
        return [pattern] if pattern else []
    runs, cur, i = [], [], 0
    while i < len(pattern):
        c = pattern[i]
        if c == "\\" and i + 1 < len(pattern):
            nxt = pattern[i + 1]
            # `\.`, `\(`, … are escaped literals; `\s`, `\b`, `\d` are classes.
            if nxt.isalnum():
                return None
            cur.append(nxt)
            i += 2
            continue
        if c == ".":
            if cur:
                runs.append("".join(cur))
                cur = []
            i += 1
            continue
        if c in "*+?[]()|{}^$":
            return None
        cur.append(c)
        i += 1
    if cur:
        runs.append("".join(cur))
    return runs


def _literal_core(pattern: str, fixed: bool = False) -> str | None:
    """The single literal string `pattern` pins, or `None` if it pins a set.

    A pattern with no wildcard at all decomposes into exactly one run, and that
    run *is* the pattern's text.  Anything else — an unescaped `.` included —
    pins a set, and the honest answer is "no verdict" rather than a guess.

    PR #873 round 8 made the unescaped dot a wildcard here.  It used to be folded
    to a literal dot on the grounds that the suites overwhelmingly write module
    separators unescaped, which is true but not a licence to *decide* on: a
    positive `foo.bar` and a negative `foo\\.bar` are both satisfied by a tree
    containing only `fooXbar`, and the gate was reporting that satisfiable pair
    as a contradiction — failing CI over a suite that is fine.  A gate that
    invents failures is as bad as one that misses them.  What the fold was
    really catching is preserved, honestly, as `_dot_ambiguous` below.
    """
    runs = _literal_runs(pattern, fixed=fixed)
    if runs is None or len(runs) != 1:
        return None
    return runs[0]


def _regex_matches_literal(pattern: str, literal: str, mode: frozenset) -> bool:
    """Does `pattern`, read as a regex, match the text `literal` anywhere?

    Used only in the one direction where it is sound: a fixed-string positive
    obliges an exact substring, so the negative's regex can be run against that
    exact text.  An uncompilable pattern answers `False` -- this is a
    contradiction detector, and reporting one from a pattern `rg` itself would
    reject would fail CI on an anchor that never runs.
    """
    flags = re.IGNORECASE if "i" in mode else 0
    body = pattern
    if "w" in mode:
        body = r"\b(?:" + body + r")\b"
    if "x" in mode:
        body = r"\A(?:" + body + r")\Z"
    try:
        return re.search(body, literal, flags) is not None
    except re.error:
        return False


def _dot_literal(pattern: str) -> str | None:
    """`pattern` with every unescaped `.` read as a literal dot, or `None`.

    Not a claim about the regex — the *other* reading, the one the suites
    actually intend when they write `SeLe4n.ObjId` for a module separator.  Used
    only to tell an author that two anchors disagree about escaping, never to
    conclude that a tree cannot exist.
    """
    if _literal_runs(pattern) is None:
        # A quantifier, class, group or alternation is a wildcard under *both*
        # readings, so there is no "intended literal" to compare.
        return None
    out, i = [], 0
    while i < len(pattern):
        c = pattern[i]
        if c == "\\" and i + 1 < len(pattern):
            out.append(pattern[i + 1])
            i += 2
            continue
        out.append(c)
        i += 1
    return "".join(out)


def find_contradictions(paths):
    positive: dict[tuple[str, str], list[str]] = {}
    negative: dict[tuple[str, str], list[str]] = {}
    # PR #873 round 10: the dicts above key on `(pattern, target)` for *reporting*
    # only.  Comparison runs over these records, because two anchors sharing a key
    # can still have different search modes — and two with different targets can
    # still overlap when one names a directory.
    pos_records: list[tuple[str, str, frozenset, str]] = []
    neg_records: list[tuple[str, str, frozenset, str]] = []
    filtered: list[str] = []
    unparsed: list[str] = []
    total_pos = total_neg = 0
    for path in paths:
        p = pathlib.Path(path)
        if not p.is_absolute():
            p = REPO_ROOT / p
        if not p.exists():
            # Never silently.  A path that cannot be read is a tier whose
            # anchors are unchecked, and reporting PASS over it is the failure
            # this gate is for.
            raise SystemExit(
                f"FAIL: anchor-set satisfiability — {path} does not exist, so "
                f"its anchors would go unchecked while the gate reported PASS."
            )
        rel = p.relative_to(REPO_ROOT) if p.is_relative_to(REPO_ROOT) else p
        for line_no, kind, is_neg, pattern, target, mode in parse_anchors(p.read_text()):
            where = f"{rel}:{line_no}"
            if kind == "plain":
                continue
            if kind == "filtered":
                filtered.append(where)
                continue
            if kind == "unparsed":
                unparsed.append(where)
                continue
            key = (pattern, target)
            if is_neg:
                negative.setdefault(key, []).append(where)
                neg_records.append((pattern, target, mode, where))
                total_neg += 1
            else:
                positive.setdefault(key, []).append(where)
                pos_records.append((pattern, target, mode, where))
                total_pos += 1
    if unparsed:
        # The reviewer's second half, and the one that keeps this honest: a form
        # the parser cannot read is not evidence of consistency.  Better to fail
        # on a shape nobody anticipated than to report PASS over it.
        raise SystemExit(
            "FAIL: anchor-set satisfiability — "
            f"{len(unparsed)} helper invocation(s) run a search this gate cannot "
            "read, so what they pin is uncompared:\n  "
            + "\n  ".join(unparsed)
            + "\n\nWrite the anchor as `run_check`/`run_negative_check` with a "
              "direct `rg PATTERN FILE`, or as `bash -c \"! rg PATTERN FILE\"`, "
              "so the gate can compare it."
        )
    both: list[tuple[str, str]] = []

    # …and the contradictions that are not textually identical.
    #
    # Exact-key matching sees `^theorem foo` against `theorem foo` (the `^` is
    # normalised away) but not a negative anchor whose regex matches a *part* of
    # what a positive anchor requires.  That is the shape that actually shipped:
    # `run_check` required `^abbrev TaintTable := SeLe4n.ObjId → Declassification…`
    # while `run_negative_check` forbade `abbrev TaintTable := SeLe4n\.ObjId`.
    # Different strings, same file, and unsatisfiable together — Tier 3 was red
    # for four commits before anyone read the two lines side by side.
    #
    # A positive anchor asserts that some line matching P exists.  When the text
    # a negative anchor forbids is *literally contained* in the text P requires,
    # that line necessarily contains the forbidden text too, so the two cannot
    # both hold — no regex reasoning needed, just string containment over the
    # literal cores.  Restricting to literal cores is what keeps this free of
    # false positives: a pattern with a real wildcard yields no core and is
    # skipped rather than guessed at.
    #
    # PR #873 round 8: the containment is over the positive's literal **runs**,
    # not over a dot-literalised core.  An unescaped `.` is a wildcard, so the
    # only text every match is guaranteed to contain is each run — and a
    # negative whose forbidden literal sits inside one run is forbidden by every
    # match, which is a real contradiction.  A negative that spans a wildcard is
    # not implied at all, and reporting it was the round-8 finding: `foo.bar`
    # positive against `foo\.bar` negative is satisfied by `fooXbar`.
    #
    # That reading is not simply dropped.  When the two contradict under the
    # *module-separator* reading the suites use everywhere — the pair that kept
    # Tier 3 red — the disagreement is about **escaping**, and the gate says so
    # separately instead of claiming unsatisfiability it cannot show.
    #
    # PR #873 round 10, two more soundness corrections in the same comparison:
    #
    # * **Scope.** `rg`'s positional arguments are files *or directories*, and the
    #   suites use both, so `n_target == p_target` skipped a negative over
    #   `SeLe4n/` against a positive over `SeLe4n/Foo.lean` — a real
    #   contradiction, since the positive requires a match in a file the negative
    #   forbids it in.  `_scope_contains` is directional: the reverse pair is
    #   satisfiable by a different file and must not be reported.
    # * **Match language.**  `-i`, `-F`, `-w`, `-x` were parsed and discarded, so
    #   `rg -i foo F` and `rg foo F` collapsed to one key and a file holding only
    #   `FOO` — which satisfies both — was reported contradictory.
    #   `_mode_allows` compares only languages where the negative is no stricter
    #   than the positive; an identical search asserted both ways is a
    #   contradiction whatever its flags, which is the rule stated first.
    ambiguous: list[tuple[str, str]] = []
    for p_pat, p_target, p_mode, p_where in pos_records:
        p_runs = _literal_runs(p_pat, fixed="F" in p_mode)
        p_dotted = _dot_literal(p_pat)
        for n_pat, n_target, n_mode, n_where in neg_records:
            key = (p_pat, p_target)
            if key in both or not _scope_contains(n_target, p_target):
                continue
            # The same search asserted both ways: no language reasoning needed.
            if p_pat == n_pat and p_mode == n_mode:
                both.append(key)
                negative[key] = [n_where]
                break
            if not _mode_allows(p_mode, n_mode):
                continue
            # PR #873 round 14: **a fixed-string positive against a regex
            # negative.**  `-F` makes the positive require a LITERAL in the
            # file; the negative is then a regex forbidding whatever matches it.
            # `rg -F 'foo.bar'` and `rg 'foo.bar'` over one file are
            # unsatisfiable -- the literal the positive demands is itself
            # matched by the negative's wildcard -- but `_literal_core` answers
            # `None` for a regex carrying a metacharacter, and a `None` core was
            # read as "no contradiction".  The asymmetry is the point: the
            # positive's obligation is a concrete string, so it can be tested
            # against the negative's pattern directly rather than by comparing
            # two literal cores.
            if "F" in p_mode and "F" not in n_mode:
                if _regex_matches_literal(n_pat, p_pat, n_mode):
                    both.append(key)
                    negative[key] = [n_where]
                    positive.setdefault(key, [p_where])
                    break
            if p_runs is None:
                continue
            n_core = _literal_core(n_pat, fixed="F" in n_mode)
            if n_core and any(n_core in run for run in p_runs):
                both.append(key)
                # Report against the negative anchor that actually fires.
                negative[key] = [n_where]
                positive.setdefault(key, [p_where])
                break
            # Same text under the reading the suites intend, different under the
            # regex one — an authoring ambiguity, not a proven contradiction.
            n_dotted = _dot_literal(n_pat)
            if (n_core and p_dotted and n_dotted and n_dotted in p_dotted
                    and key not in ambiguous):
                ambiguous.append(key)
                negative[key] = [n_where]
                positive.setdefault(key, [p_where])
    both = sorted(set(both))
    ambiguous = sorted({a for a in ambiguous if a not in set(both)})
    return both, positive, negative, total_pos, total_neg, filtered, ambiguous


def report(both, positive, negative, total_pos, total_neg, filtered, ambiguous=()) -> int:
    # Say what was NOT compared as plainly as what was.  A filtered invocation
    # pins something about a composition rather than about a pattern, so it has
    # no counterpart to contradict — but a PASS line that omits it would read as
    # coverage the gate does not have.
    note = (f"; {len(filtered)} filtered invocation(s) pin a composed result "
            f"and are not compared (--list names them)" if filtered else "")
    if not both and not ambiguous:
        print(
            f"PASS: anchor-set satisfiability — {total_pos} positive and "
            f"{total_neg} negative anchors, no pattern pinned both ways{note}."
        )
        return 0
    if not both:
        # Not a proven contradiction — an ambiguity the gate refuses to guess at.
        print(
            f"FAIL: anchor escaping is ambiguous — {len(ambiguous)} pattern(s) "
            f"contradict a negative anchor under the module-separator reading "
            f"these suites use, but not under the regex one, because an "
            f"unescaped `.` is a wildcard:",
            file=sys.stderr,
        )
        for key in ambiguous:
            pattern, target = key
            print(f"\n  pattern: {pattern!r}", file=sys.stderr)
            print(f"  target:  {target}", file=sys.stderr)
            print(f"    asserted PRESENT at: {', '.join(positive[key])}", file=sys.stderr)
            print(f"    asserted ABSENT  at: {', '.join(negative[key])}", file=sys.stderr)
        print(
            "\nEscape the dot in BOTH anchors (`SeLe4n\\.ObjId`) so the pair is "
            "comparable — then a real contradiction is reported as one, and a "
            "deliberate wildcard is spelled as a wildcard and left alone.",
            file=sys.stderr,
        )
        return 1
    print(
        f"FAIL: anchor-set satisfiability — {len(both)} pattern(s) are pinned "
        f"BOTH present and absent, so no tree can satisfy the suite:",
        file=sys.stderr,
    )
    for key in both:
        pattern, target = key
        print(f"\n  pattern: {pattern!r}", file=sys.stderr)
        print(f"  target:  {target}", file=sys.stderr)
        print(f"    asserted PRESENT at: {', '.join(positive[key])}", file=sys.stderr)
        print(f"    asserted ABSENT  at: {', '.join(negative[key])}", file=sys.stderr)
    print(
        "\nA symbol that was deleted keeps only its negative pin; a symbol that "
        "was kept keeps only its positive anchor.  Delete whichever no longer "
        "describes the tree.",
        file=sys.stderr,
    )
    return 1


# ---------------------------------------------------------------------------
# WS-RR RR8.16 (`v0.35.197b`) — a bare-name positive anchor pins nothing
# ---------------------------------------------------------------------------
#
# `rg '^theorem foo'` matches `theorem fooX`, so an anchor over a declaration
# with no other consumer -- which is exactly what these anchors exist for --
# goes on reporting PASS after the name it watches is renamed.  That is
# `v0.35.29`'s tautological pin reached by a *rename* rather than by a deletion,
# and it is a rule `CLAUDE.md` has stated since Cut C3b-iv (`v0.35.170`) and
# swept at one site.  Restating it a third time is the move that had already
# failed twice, so it is a check.
#
# NEGATIVES are deliberately out of scope: bounding a negative can stop it
# firing on a name it was catching, which is fail-open, so each of the tree's
# 27 negative bare-name anchors is a judgement rather than a sweep.
#
# The check is a FLOOR over the exact shape the sweep retired -- a pattern that
# is a declaration keyword, a name, and nothing else.  A pattern whose remainder
# begins with something that could still admit an identifier character is not
# reported, and this docstring says so rather than implying the check is
# complete.
_DECL_KEYWORDS = (
    "theorem", "def", "private def", "protected def", "abbrev", "structure",
    "inductive", "instance", "macro", "opaque", "axiom", "noncomputable def",
)
_BARE_DECL_ANCHOR = re.compile(
    r"^(?:" + "|".join(k.replace(" ", r"\s+") for k in _DECL_KEYWORDS) + r")"
    r"\s+[A-Za-z0-9_'?!.]+$"
)

# Positive anchors whose pattern is deliberately a FAMILY prefix: the anchor
# counts the members of a family against a threshold, so the prefix IS the
# question and bounding it to one declaration would ask something else.
# Reconciled in both directions -- an entry the tree no longer carries is a
# stale exemption reading as coverage.
FAMILY_PREFIX_ANCHORS = frozenset({
    "theorem queueOwnership_respected_by_",
})


def unbounded_declaration_anchors(paths) -> tuple[list[str], list[str]]:
    """Positive anchors that name a declaration and stop, and stale exemptions.

    Returns `(violations, stale)`.  A violation is a positive anchor whose
    pattern is `^<declaration keyword> <name>` with nothing after the name, so a
    suffix rename of that declaration leaves the anchor green.
    """
    violations: list[str] = []
    seen_family: set[str] = set()
    for path in paths:
        text = pathlib.Path(path).read_text(encoding="utf-8", errors="surrogateescape")
        for line_no, kind, is_neg, pattern, target, mode in parse_anchors(text):
            if kind != "anchor" or is_neg or pattern is None:
                continue
            if "F" in mode:
                # A fixed-string anchor has no regex to bound; it is a literal
                # substring search and its own shape is the question.
                continue
            if pattern in FAMILY_PREFIX_ANCHORS:
                seen_family.add(pattern)
                continue
            if _BARE_DECL_ANCHOR.match(pattern):
                violations.append(f"{path}:{line_no}: {pattern!r} (target {target})")
    stale = sorted(FAMILY_PREFIX_ANCHORS - seen_family)
    return violations, stale


def report_unbounded(violations: list[str], stale: list[str]) -> int:
    if not violations and not stale:
        return 0
    if violations:
        print(
            f"FAIL: {len(violations)} positive anchor(s) name a declaration and "
            f"stop, so a SUFFIX rename leaves them green:",
            file=sys.stderr,
        )
        for v in violations[:40]:
            print(f"  {v}", file=sys.stderr)
        if len(violations) > 40:
            print(f"  ... and {len(violations) - 40} more", file=sys.stderr)
        print(
            "\nBound the name with `($|[ ({:\\[\\]])` -- the delimiters a Lean "
            "declaration name can be followed by, which both `rg` and the PCRE "
            "`grep` shim accept and which contains no alphanumeric, so the "
            "identifier-naming gate does not read a workstream code in it.  A "
            "deliberate FAMILY count belongs in `FAMILY_PREFIX_ANCHORS` with "
            "its reason.",
            file=sys.stderr,
        )
    for pat in stale:
        print(
            f"FAIL: stale exemption — `FAMILY_PREFIX_ANCHORS` names {pat!r}, "
            f"which no anchor carries any more.",
            file=sys.stderr,
        )
    return 1


def self_test() -> int:
    """Pin the mechanism: a gate that stops detecting fails silently.

    Drives the real entry point over two synthetic scripts — one clean, one
    carrying a planted contradiction — and asserts the verdict flips.  The
    planted pair uses the exact shape the live suites use, including the `^`
    the two helpers spell differently, since normalising that is the step a
    naive implementation omits.
    """
    clean = (
        "run_check \"INVARIANT\" rg -n '^theorem alpha_present' Some/File.lean\n"
        "run_negative_check \"INVARIANT\" rg -n 'theorem beta_removed' Some/File.lean\n"
    )
    planted = clean + (
        "run_check \"INVARIANT\" rg -n '^theorem beta_removed' Some/File.lean\n"
    )
    # A contradiction that differs only by the leading `^` — the live failure.
    with tempfile.TemporaryDirectory() as td:
        d = pathlib.Path(td)
        clean_p = d / "clean.sh"
        planted_p = d / "planted.sh"
        clean_p.write_text(clean)
        planted_p.write_text(planted)

        both, *_ = find_contradictions([str(clean_p)])
        if both:
            print(
                f"FAIL: --self-test — the clean anchor set was reported as "
                f"contradictory ({both}).",
                file=sys.stderr,
            )
            return 1

        both, *_ = find_contradictions([str(planted_p)])
        if not both:
            print(
                "FAIL: --self-test — the planted contradiction was NOT detected; "
                "the gate no longer protects the suites.",
                file=sys.stderr,
            )
            return 1
        if both != [("theorem beta_removed", "Some/File.lean")]:
            print(
                f"FAIL: --self-test — detected the wrong pattern: {both}.",
                file=sys.stderr,
            )
            return 1

        # THE HISTORICAL PAIR.  Exact-key matching could not see this: the
        # positive spells the module separator `.` and the negative spells it
        # `\.`, and the negative names only a prefix of what the positive
        # requires.  Different strings, same file, unsatisfiable together —
        # this is the contradiction that kept Tier 3 red for four commits, and
        # it is planted verbatim so a future simplification of the containment
        # test cannot quietly stop catching it.
        historical = (
            "run_check \"INVARIANT\" rg -n "
            "'^abbrev TaintTable := SeLe4n.ObjId → DeclassificationTaint' "
            "SeLe4n/Kernel/InformationFlow/Taint.lean\n"
            "run_negative_check \"INVARIANT\" rg -n "
            "'abbrev TaintTable := SeLe4n\\.ObjId' "
            "SeLe4n/Kernel/InformationFlow/Taint.lean\n"
        )
        historical_p = d / "historical.sh"
        historical_p.write_text(historical)
        both, _, _, _, _, _, ambiguous = find_contradictions([str(historical_p)])
        # PR #873 round 8: still caught, and now correctly *labelled*.  The two
        # spell the module separator differently, so under the regex reading a
        # tree containing `SeLe4nXObjId` satisfies both — the pair is not
        # provably unsatisfiable, and saying it was is what the round-8 finding
        # objected to.  It IS an escaping ambiguity, which the gate reports as
        # such and still fails on, because an anchor set it cannot compare is
        # one it cannot protect.
        if both:
            print(
                f"FAIL: --self-test — the escape-spelling pair was reported as "
                f"a proven contradiction ({both}); it is satisfiable under the "
                f"regex reading and must be reported as ambiguous instead.",
                file=sys.stderr,
            )
            return 1
        if not ambiguous:
            print(
                "FAIL: --self-test — the substring/escape-spelling pair was "
                "NOT detected at all; a positive anchor whose required text "
                "contains a negative anchor's forbidden text is the shape that "
                "shipped, and it would ship again.",
                file=sys.stderr,
            )
            return 1

        # A wildcard the author MEANT is satisfiable, and must not be reported
        # as a contradiction: `foo.bar` present and `foo\.bar` absent are both
        # true of a tree containing only `fooXbar`.  The old dot-literalising
        # core failed CI on exactly this.
        wildcard_p = d / "wildcard.sh"
        wildcard_p.write_text(
            "run_check \"INVARIANT\" rg -n 'zeta.omega' Some/File.lean\n"
            "run_negative_check \"INVARIANT\" rg -n 'zeta\\.omega' Some/File.lean\n")
        both, *_ = find_contradictions([str(wildcard_p)])
        if both:
            print(
                f"FAIL: --self-test — a satisfiable wildcard/escaped pair was "
                f"reported as a contradiction ({both}).",
                file=sys.stderr,
            )
            return 1

        # …while a contradiction whose overlap lies INSIDE one literal run is
        # still proven, wildcard elsewhere in the pattern or not.  This is what
        # keeps the run decomposition from being a way to stop checking.
        run_p = d / "run.sh"
        run_p.write_text(
            "run_check \"INVARIANT\" rg -n 'alpha.theorem gamma_kept' Some/File.lean\n"
            "run_negative_check \"INVARIANT\" rg -n 'theorem gamma_kept' Some/File.lean\n")
        both, *_ = find_contradictions([str(run_p)])
        if both != [("alpha.theorem gamma_kept", "Some/File.lean")]:
            print(
                f"FAIL: --self-test — a contradiction contained in one literal "
                f"run of a wildcard-carrying positive anchor was missed "
                f"(got {both}).",
                file=sys.stderr,
            )
            return 1

        # PR #873 round 10: a negative anchor over a DIRECTORY contradicts a
        # positive over a file beneath it.  Exact target-string comparison
        # skipped the pair, and the suites really do search directories.
        scope_p = d / "scope.sh"
        scope_p.write_text(
            "run_check \"INVARIANT\" rg -n 'theorem overlap_kept' SeLe4n/Foo.lean\n"
            "run_negative_check \"INVARIANT\" rg -n 'theorem overlap_kept' SeLe4n\n")
        both, *_ = find_contradictions([str(scope_p)])
        if both != [("theorem overlap_kept", "SeLe4n/Foo.lean")]:
            print(
                f"FAIL: --self-test — a negative anchor over a directory did not "
                f"contradict a positive anchor over a file inside it (got {both}).",
                file=sys.stderr,
            )
            return 1

        # …and the reverse is SATISFIABLE: a positive over a directory can be met
        # by a different file than the one the negative forbids.  Reporting it
        # would be the round-8 mistake in a new place.
        scope_rev_p = d / "scope_rev.sh"
        scope_rev_p.write_text(
            "run_check \"INVARIANT\" rg -n 'theorem elsewhere_ok' SeLe4n\n"
            "run_negative_check \"INVARIANT\" rg -n 'theorem elsewhere_ok' SeLe4n/Foo.lean\n")
        both, *_ = find_contradictions([str(scope_rev_p)])
        if both:
            print(
                f"FAIL: --self-test — a positive anchor over a directory was "
                f"reported as contradicted by a negative over one file in it "
                f"({both}); that pair is satisfiable elsewhere in the tree.",
                file=sys.stderr,
            )
            return 1

        # PR #873 round 10: the search MODE is part of what an anchor pins.  A
        # case-insensitive positive and a case-sensitive negative are satisfied
        # together by a file holding only `FOO`, and flagging that failed CI over
        # a fine suite.
        mode_p = d / "mode.sh"
        mode_p.write_text(
            "run_check \"INVARIANT\" rg -n -i 'theorem case_free' Some/File.lean\n"
            "run_negative_check \"INVARIANT\" rg -n 'theorem case_free' Some/File.lean\n")
        both, *_ = find_contradictions([str(mode_p)])
        if both:
            print(
                f"FAIL: --self-test — a case-insensitive positive and a "
                f"case-sensitive negative were reported as contradictory "
                f"({both}); a differently-cased line satisfies both.",
                file=sys.stderr,
            )
            return 1

        # …and the OTHER direction is a real contradiction: a case-insensitive
        # negative forbids every spelling the case-sensitive positive requires.
        # Without this the mode check would just be a way to stop checking.
        mode_rev_p = d / "mode_rev.sh"
        mode_rev_p.write_text(
            "run_check \"INVARIANT\" rg -n 'theorem case_pinned' Some/File.lean\n"
            "run_negative_check \"INVARIANT\" rg -n -i 'theorem case_pinned' Some/File.lean\n")
        both, *_ = find_contradictions([str(mode_rev_p)])
        if both != [("theorem case_pinned", "Some/File.lean")]:
            print(
                f"FAIL: --self-test — a case-INsensitive negative did not "
                f"contradict a case-sensitive positive (got {both}); it forbids "
                f"every spelling the positive requires.",
                file=sys.stderr,
            )
            return 1

        # A path that cannot be read must FAIL rather than be skipped: a
        # silently-skipped tier is one the PASS line covers without checking.
        try:
            find_contradictions([str(d / "does_not_exist.sh")])
        except SystemExit:
            pass
        else:
            print(
                "FAIL: --self-test — a missing anchor script was skipped "
                "silently instead of failing the gate.",
                file=sys.stderr,
            )
            return 1

        # Discovery must actually find the tiered suites.  A glob that stops
        # matching would check nothing and report PASS over everything.
        discovered = discover_anchor_scripts()
        if len(discovered) < 5 or not any("tier3" in s for s in discovered):
            print(
                f"FAIL: --self-test — discovery returned {discovered}, which "
                f"does not look like the tiered suites.",
                file=sys.stderr,
            )
            return 1

        # The parser must not be fooled by a commented-out anchor.
        commented = clean + "# run_check \"INVARIANT\" rg -n '^theorem beta_removed' Some/File.lean\n"
        commented_p = d / "commented.sh"
        commented_p.write_text(commented)
        both, *_ = find_contradictions([str(commented_p)])
        if both:
            print(
                "FAIL: --self-test — a commented-out anchor was counted as live.",
                file=sys.stderr,
            )
            return 1

        # ... nor by the other quoting style.  The suites use double quotes
        # wherever the pattern itself contains a single quote or an escaped
        # dot, so a single-quote-only parser silently drops those anchors and
        # reports PASS on a tier that cannot be satisfied.  Both halves of this
        # pair are double-quoted, and the escape spellings differ between them
        # (`"\\."` vs `"\."`) — bash reduces both to `\.`, so the two must
        # collide.
        quoted = (
            'run_negative_check "INVARIANT" rg -n "^theorem gamma\\\\.removed" Some/File.lean\n'
            'run_check "INVARIANT" rg -n "theorem gamma\\.removed" Some/File.lean\n'
        )
        quoted_p = d / "quoted.sh"
        quoted_p.write_text(quoted)
        both, *_ = find_contradictions([str(quoted_p)])
        if both != [("theorem gamma\\.removed", "Some/File.lean")]:
            print(
                f"FAIL: --self-test — a double-quoted contradiction was not "
                f"detected (got {both}); double-quoted anchors are invisible "
                f"to the parser.",
                file=sys.stderr,
            )
            return 1

        # THE SHELL-WRAPPED NEGATIVE.  Tier 3 spells roughly a dozen of its
        # absence pins as `run_check "…" bash -c "! rg …"` rather than through
        # `run_negative_check`, and a parser that required `rg` immediately after
        # the label filed none of them — so an opposing positive anchor could
        # make the tier unsatisfiable while this gate reported PASS.  Both live
        # spellings are planted: the bare negation and the `if …; then exit 1`
        # form.
        for name, wrapped in (
            ("bang", "run_check \"INVARIANT\" bash -c "
                     "\"! rg -q 'theorem delta_removed' Some/File.lean\"\n"),
            ("if-exit", "run_check \"INVARIANT\" bash -lc "
                        "\"if rg -n 'theorem delta_removed' Some/File.lean; "
                        "then echo 'back' >&2; exit 1; fi\"\n"),
        ):
            wrapped_p = d / f"wrapped_{name}.sh"
            wrapped_p.write_text(
                "run_check \"INVARIANT\" rg -n '^theorem delta_removed' "
                "Some/File.lean\n" + wrapped)
            both, *_ = find_contradictions([str(wrapped_p)])
            if both != [("theorem delta_removed", "Some/File.lean")]:
                print(
                    f"FAIL: --self-test — the shell-wrapped negative anchor "
                    f"({name} form) was not compared (got {both}).  Those pins "
                    f"are live in Tier 3, and a gate blind to them reports PASS "
                    f"over an unsatisfiable suite.",
                    file=sys.stderr,
                )
                return 1

        # THE ELSE-BRANCH FORM.  `if rg P F; then echo ok; else exit 1; fi`
        # asserts that P is PRESENT — the failing exit is in the else branch.
        # Reading any `exit 1` after `then` as an absence claim turned this into a
        # negative anchor, so pairing it with an ordinary positive anchor for the
        # same pattern produced a FALSE contradiction and would have blocked CI on
        # a perfectly satisfiable suite.  A gate that invents failures is as bad as
        # one that misses them, so both directions are planted.
        else_form_p = d / "else_form.sh"
        else_form_p.write_text(
            "run_check \"INVARIANT\" rg -n '^theorem eta_present' Some/File.lean\n"
            "run_check \"INVARIANT\" bash -lc "
            "\"if rg -n 'theorem eta_present' Some/File.lean; then echo ok; "
            "else exit 1; fi\"\n")
        both, *_ = find_contradictions([str(else_form_p)])
        if both:
            print(
                f"FAIL: --self-test — an `else exit 1` check (which asserts the "
                f"pattern is PRESENT) was read as an absence claim and reported "
                f"as contradicting a positive anchor ({both}).",
                file=sys.stderr,
            )
            return 1
        # …and it really is compared, as a POSITIVE anchor: a negative anchor for
        # the same pattern must contradict it.  Without this the check above would
        # pass just as well if the form were dropped on the floor.
        else_form_neg_p = d / "else_form_neg.sh"
        else_form_neg_p.write_text(
            "run_negative_check \"INVARIANT\" rg -n 'theorem eta_present' Some/File.lean\n"
            "run_check \"INVARIANT\" bash -lc "
            "\"if rg -n 'theorem eta_present' Some/File.lean; then echo ok; "
            "else exit 1; fi\"\n")
        both, *_ = find_contradictions([str(else_form_neg_p)])
        if both != [("theorem eta_present", "Some/File.lean")]:
            print(
                f"FAIL: --self-test — an `else exit 1` check was not compared as a "
                f"POSITIVE anchor (got {both}); tolerating the form is not the "
                f"same as reading it.",
                file=sys.stderr,
            )
            return 1

        # A VALUE-TAKING OPTION.  `rg -g '*.lean' P dir` puts the option's value
        # where a bare-switch parser expects the pattern, so the anchor was filed
        # under `*.lean` — a key nothing could ever contradict.  Planted with an
        # opposing negative anchor, which must now collide.
        glob_p = d / "glob_option.sh"
        glob_p.write_text(
            "run_check \"INVARIANT\" rg -n -g '*.lean' 'theorem theta_kept' SeLe4n\n"
            "run_negative_check \"INVARIANT\" rg -n 'theorem theta_kept' SeLe4n\n")
        both, *_ = find_contradictions([str(glob_p)])
        if both != [("theorem theta_kept", "SeLe4n")]:
            print(
                f"FAIL: --self-test — a value-taking search option was not "
                f"consumed (got {both}); its value was taken as the pattern, so "
                f"the anchor could never collide with anything.",
                file=sys.stderr,
            )
            return 1
        # An option whose arity this parser does not know must FAIL rather than be
        # parsed on a guess — the same fail-closed rule as an unreadable command.
        unknown_opt_p = d / "unknown_option.sh"
        unknown_opt_p.write_text(
            "run_check \"INVARIANT\" rg --frobnicate xyz 'theorem iota' F.lean\n")
        try:
            find_contradictions([str(unknown_opt_p)])
        except SystemExit:
            pass
        else:
            print(
                "FAIL: --self-test — a search with an unknown option was parsed "
                "on a guess instead of failing the gate; an unknown flag has "
                "unknown arity, so the pattern's position is unknown too.",
                file=sys.stderr,
            )
            return 1
        # `grep -nwE` is a cluster of BARE switches even though rg spells `-E`
        # with a value.  Per-tool tables are what keep both readable.
        grep_cluster_p = d / "grep_cluster.sh"
        grep_cluster_p.write_text(
            "run_check \"INVARIANT\" grep -nwE 'theorem kappa' F.lean\n"
            "run_negative_check \"INVARIANT\" grep -n 'theorem kappa' F.lean\n")
        both, *_ = find_contradictions([str(grep_cluster_p)])
        if both != [("theorem kappa", "F.lean")]:
            print(
                f"FAIL: --self-test — `grep -nwE` was not read as a cluster of "
                f"bare switches (got {both}); `-E` is valued in rg and bare in "
                f"grep, which is why the tables are per-tool.",
                file=sys.stderr,
            )
            return 1

        # A composed search pins the composition, not the pattern — comparing it
        # as an absence claim would be a false contradiction.  It must be
        # tolerated and counted, never treated as an anchor.
        composed_p = d / "composed.sh"
        composed_p.write_text(
            "run_check \"INVARIANT\" rg -n '^theorem eps_kept' Some/File.lean\n"
            "run_check \"HYGIENE\" bash -lc "
            "\"if rg -n 'theorem eps_kept' Some/File.lean | grep -v OK; "
            "then exit 1; fi\"\n")
        both, _, _, _, _, filtered, _ = find_contradictions([str(composed_p)])
        if both:
            print(
                f"FAIL: --self-test — a filtered search was compared as a plain "
                f"absence claim ({both}); `rg … | grep -v …` pins that nothing "
                f"survives the filter, which a positive anchor does not "
                f"contradict.",
                file=sys.stderr,
            )
            return 1
        if len(filtered) != 1:
            print(
                f"FAIL: --self-test — the filtered search was not counted "
                f"(got {filtered}); an uncompared invocation that goes "
                f"unreported is the silent skip this gate exists to remove.",
                file=sys.stderr,
            )
            return 1

        # …and a search shape the parser cannot read at all must FAIL, not be
        # skipped.  This is what stops the blind spot from reopening the next
        # time someone writes an anchor in a form nobody anticipated.
        opaque_p = d / "opaque.sh"
        opaque_p.write_text(
            "run_check \"INVARIANT\" xargs rg -q 'theorem zeta' Some/File.lean\n")
        try:
            find_contradictions([str(opaque_p)])
        except SystemExit:
            pass
        else:
            print(
                "FAIL: --self-test — a helper invocation running an unreadable "
                "search was skipped instead of failing the gate; an anchor the "
                "gate cannot read is one it cannot compare.",
                file=sys.stderr,
            )
            return 1

        # PR #873 round 14: a helper line whose CATEGORY LABEL the parser does
        # not recognise must fail, not vanish.  `test_lib.sh` accepts any
        # category string, so a label outside `[A-Z-]+` used to make `HELPER_RE`
        # miss the line entirely and the anchor drop out of the comparison
        # while the gate reported PASS.
        label_p = d / "label.sh"
        label_p.write_text(
            "run_check \"SM9_D\" rg -n 'theorem eta' Some/File.lean\n")
        try:
            find_contradictions([str(label_p)])
        except SystemExit:
            pass
        else:
            print(
                "FAIL: --self-test — an anchor with an unrecognised category "
                "label was skipped instead of failing the gate; a label "
                "spelling must not decide whether a pin is compared.",
                file=sys.stderr,
            )
            return 1

        # …and a fixed-string positive is unsatisfiable against a regex negative
        # whose wildcard matches the literal the positive demands.
        fixed_p = d / "fixed.sh"
        fixed_p.write_text(
            "run_check \"INVARIANT\" rg -F 'foo.bar' F.lean\n"
            "run_negative_check \"INVARIANT\" rg -n 'foo.bar' F.lean\n")
        both, *_ = find_contradictions([str(fixed_p)])
        if both != [("foo.bar", "F.lean")]:
            print(
                f"FAIL: --self-test — a fixed-string positive was not compared "
                f"against a regex negative that matches its literal (got "
                f"{both}); `-F` makes the positive demand an exact string, which "
                f"the negative's wildcard forbids.",
                file=sys.stderr,
            )
            return 1

        # The reverse pairing stays satisfiable: a regex positive can be met by
        # `fooXbar`, which the fixed-string negative does not forbid.
        fixed_rev_p = d / "fixed_rev.sh"
        fixed_rev_p.write_text(
            "run_check \"INVARIANT\" rg -n 'foo.bar' G.lean\n"
            "run_negative_check \"INVARIANT\" rg -F 'foo.bar' G.lean\n")
        both, _, _, _, _, _, amb = find_contradictions([str(fixed_rev_p)])
        if both:
            print(
                f"FAIL: --self-test — a regex positive against a fixed-string "
                f"negative was reported contradictory (got {both}), but "
                f"`fooXbar` satisfies both.",
                file=sys.stderr,
            )
            return 1

        # PR #873 round 16: two anchors carrying DIFFERENT file filters search
        # disjoint files and cannot contradict; the options used to be consumed
        # and dropped, so both collapsed to one key and CI failed on a sound
        # suite.
        glob_p = d / "globs.sh"
        glob_p.write_text(
            "run_check \"INVARIANT\" rg -g '*.md' 'theta' D\n"
            "run_negative_check \"INVARIANT\" rg -g '*.lean' 'theta' D\n")
        both, *_ = find_contradictions([str(glob_p)])
        if both:
            print(
                f"FAIL: --self-test — anchors with disjoint file filters were "
                f"reported contradictory (got {both}); `-g '*.md'` and "
                f"`-g '*.lean'` search different files.",
                file=sys.stderr,
            )
            return 1

        # …but an UNFILTERED negative searches everything, so it does cover a
        # filtered positive and the contradiction stands.
        glob_cover_p = d / "globs_cover.sh"
        glob_cover_p.write_text(
            "run_check \"INVARIANT\" rg -g '*.md' 'theta' E\n"
            "run_negative_check \"INVARIANT\" rg 'theta' E\n")
        both, *_ = find_contradictions([str(glob_cover_p)])
        if both != [("theta", "E")]:
            print(
                f"FAIL: --self-test — an unfiltered negative failed to "
                f"contradict a filtered positive (got {both}); searching every "
                f"file covers searching some of them.",
                file=sys.stderr,
            )
            return 1

        # Every target of a multi-file search is pinned, not just the first.
        multi_p = d / "multi.sh"
        multi_p.write_text(
            "run_negative_check \"INVARIANT\" rg -q 'Sym' a.rs b.rs\n"
            "run_check \"INVARIANT\" rg -n 'Sym' b.rs\n")
        both, *_ = find_contradictions([str(multi_p)])
        if both != [("Sym", "b.rs")]:
            print(
                f"FAIL: --self-test — a contradiction on the SECOND target of a "
                f"multi-file search was missed (got {both}).",
                file=sys.stderr,
            )
            return 1

        # `v0.35.120`: A PLAIN SEARCH QUOTED THROUGH A SHELL IS COMPARED.
        #
        # The decisive case, and the one that was silent for the whole of this
        # gate's life: both anchors are the form 976 live anchors take, so before
        # the reduction each was filed `filtered` and the pair was never
        # compared.  The pair is `v0.35.118`'s own shape — a positive anchored at
        # `^` against a negative that is not — which is exactly what the `^`
        # normalisation exists for and which the wrapper hid.
        #
        # It is spelled without a bounded gap deliberately.  `_literal_runs`
        # refuses a quantifier or a class, so a gap pattern
        # (`[^\n]*(\n([ \t][^\n]*)?)*`) is undecomposable and only the
        # exact-key comparison can reach it — which is the reduction's whole
        # benefit for that family, and a limitation this gate states rather than
        # implies.
        wrapped_p = d / "wrapped_plain.sh"
        wrapped_p.write_text(
            "run_check \"INVARIANT\" bash -lc 'rg -n \"^def gamma_present\" F.py'\n"
            "run_negative_check \"INVARIANT\" bash -lc 'rg -n \"def gamma_present\" F.py'\n")
        both, *_ = find_contradictions([str(wrapped_p)])
        if both != [("def gamma_present", "F.py")]:
            print(
                f"FAIL: --self-test — a contradiction between two plain searches "
                f"quoted through `bash -lc` was missed (got {both}); that is the "
                f"form 976 of this tree's anchors take.",
                file=sys.stderr,
            )
            return 1

        # …and a GENUINELY composed one keeps its honest exclusion.  The two
        # cases together are what make the widening a narrowing of `filtered`
        # rather than its deletion: keeping the row a fix does not change is
        # what distinguishes a fix that generalises from one that merely moves.
        composed_p = d / "wrapped_composed.sh"
        composed_p.write_text(
            "run_check \"INVARIANT\" bash -lc 'rg -n \"delta\" F.py | wc -l'\n"
            "run_negative_check \"INVARIANT\" rg -n 'delta' F.py\n")
        both, _, _, _, _, filtered_c, _ = find_contradictions([str(composed_p)])
        if both or len(filtered_c) != 1:
            print(
                f"FAIL: --self-test — a piped search was compared rather than "
                f"counted (contradictions {both}, filtered {filtered_c}); "
                f"`filtered` must still mean composed.",
                file=sys.stderr,
            )
            return 1

        # …and an uncomposed search inside a wrapper that this parser cannot
        # reduce is `unparsed`, which FAILS — the same direction a bare argv
        # gets, because "could not read" must not answer like "read and clean".
        unreadable_p = d / "wrapped_unreadable.sh"
        unreadable_p.write_text(
            "run_check \"INVARIANT\" bash -lc 'rg --colors=never'\n")
        try:
            find_contradictions([str(unreadable_p)])
        except SystemExit:
            pass
        else:
            print(
                "FAIL: --self-test — an unreducible search inside a shell "
                "wrapper did not fail the gate.",
                file=sys.stderr,
            )
            return 1

        # `v0.35.147`: AN ENV PREFIX IS PART OF THE COMMAND.
        #
        # The reported case.  `LC_ALL=C` heads no option table, so
        # `_search_invocation` could not reduce it; it is not a `SEARCH_TOOLS`
        # head either, so the wrapper branch fell through to `filtered` — the
        # EXCLUDED bucket, on a stated ground ("it composes the result") that is
        # false of a single env-prefixed search.  The pair below is a genuine
        # contradiction that was never compared.
        envpre_p = d / "wrapped_env_prefix.sh"
        envpre_p.write_text(
            "run_check \"INVARIANT\" bash -lc 'LC_ALL=C rg -n \"zeta_present\" F.py'\n"
            "run_negative_check \"INVARIANT\" rg -n 'zeta_present' F.py\n")
        both, *_ = find_contradictions([str(envpre_p)])
        if both != [("zeta_present", "F.py")]:
            print(
                f"FAIL: --self-test — an `LC_ALL=C` prefixed search inside a "
                f"shell wrapper was not reduced (got {both}); a collation "
                f"assignment cannot change what pattern is pinned in what file.",
                file=sys.stderr,
            )
            return 1

        # …and the BARE argv spelling reduces identically.  Keeping the two
        # tables symmetric is the rule this gate has paid for before: a fix
        # applied to one branch and not its sibling leaves the class open.
        envbare_p = d / "bare_env_prefix.sh"
        envbare_p.write_text(
            "run_check \"INVARIANT\" LC_ALL=C rg -n 'eta_present' F.py\n"
            "run_negative_check \"INVARIANT\" rg -n 'eta_present' F.py\n")
        both, *_ = find_contradictions([str(envbare_p)])
        if both != [("eta_present", "F.py")]:
            print(
                f"FAIL: --self-test — an `LC_ALL=C` prefixed BARE argv was not "
                f"reduced (got {both}); the two spellings must reduce alike.",
                file=sys.stderr,
            )
            return 1

        # `v0.35.152`: …and a LOCALE prefix ahead of a locale-SENSITIVE tool is
        # refused, because there the same two claims are two different searches.
        # Measured on this runner: GNU `grep -c '^[[:alpha:]]*$'` over a
        # U+00E9 answers 0 under `LC_ALL=C` and 1 under `LC_ALL=C.UTF-8`, so
        # reducing both to `(pattern, target)` makes a C-locale negative and a
        # UTF-8 positive share a key and reports a contradiction that is not one
        # — a gate refusing valid input.  Token-preserving against the two cases
        # above: the same prefix, the same pattern, the same file, `grep` for
        # `rg`.
        envgrep_p = d / "wrapped_env_prefix_grep.sh"
        envgrep_p.write_text(
            "run_check \"INVARIANT\" bash -lc 'LC_ALL=C grep -n \"iota_present\" F.py'\n")
        try:
            find_contradictions([str(envgrep_p)])
        except SystemExit:
            pass
        else:
            print(
                "FAIL: --self-test — a locale prefix ahead of `grep` was "
                "reduced; `LC_CTYPE` decides what a character class matches "
                "there, so two locales are two searches.",
                file=sys.stderr,
            )
            return 1

        # …and an assignment OUTSIDE the closed set is refused rather than
        # reduced as though it were absent.  `RIPGREP_CONFIG_PATH` injects
        # flags, so it can change what MATCHES — the one thing a reduction may
        # not get wrong.
        envbad_p = d / "wrapped_env_unmodelled.sh"
        envbad_p.write_text(
            "run_check \"INVARIANT\" bash -lc 'RIPGREP_CONFIG_PATH=x rg -n \"theta\" F.py'\n")
        try:
            find_contradictions([str(envbad_p)])
        except SystemExit:
            pass
        else:
            print(
                "FAIL: --self-test — an unmodelled environment assignment was "
                "reduced rather than refused; only a collation-only variable "
                "leaves what a search pins unchanged.",
                file=sys.stderr,
            )
            return 1

        # …and THE RESTRUCTURE ITSELF: an uncomposed search this parser cannot
        # reduce, whose head is NOT a search tool, is `unparsed` and FAILS.
        # Before `v0.35.147` that arm fell through to `filtered` — which is how
        # the env prefix escaped.
        #
        # The prefix here is a MODELLED one deliberately, and the two fixtures
        # are decided by different conditions — which is the only thing that
        # keeps either of them from being inert.  Measured on both mutants:
        # restoring the fall-through flips BOTH this case and the unmodelled one
        # from `unparsed` to `filtered`, but opening
        # `COLLATION_ONLY_ASSIGNMENTS` flips only the unmodelled one (it then
        # reduces to an anchor) and leaves this one `unparsed`.  So this case is
        # the one that survives a widening of the assignment set, and the
        # unmodelled one is the only one that can see that widening at all.  A
        # guard whose conjuncts rescue each other hides a dead half.
        #
        # With `LC_ALL=C` the strip succeeds and the reduction then fails on its
        # own merits (no pattern), so the only thing left to decide the outcome
        # is whether the unreducible remainder falls into `filtered` or into
        # `unparsed`.  The mutation that decides it keeps every token and
        # restores the `inner[0] in SEARCH_TOOLS` fall-through, under which
        # `inner[0]` is the assignment rather than `rg`.
        fellthrough_p = d / "wrapped_unreducible_head.sh"
        fellthrough_p.write_text(
            "run_check \"INVARIANT\" bash -lc 'LC_ALL=C rg --colors=never'\n")
        try:
            find_contradictions([str(fellthrough_p)])
        except SystemExit:
            pass
        else:
            print(
                "FAIL: --self-test — an uncomposed, unreducible search whose "
                "head is not a search tool was tolerated; `filtered` must mean "
                "COMPOSED and nothing else may fall into it.",
                file=sys.stderr,
            )
            return 1

        # …and the absence-wrapper path is unchanged: `! rg` inside the same
        # wrapper is still read as a NEGATIVE, so the reduction did not capture
        # a form the older branch already owned.
        negwrap_p = d / "wrapped_negation.sh"
        negwrap_p.write_text(
            "run_check \"INVARIANT\" bash -lc '! rg -n \"eps\" F.py'\n"
            "run_check \"INVARIANT\" bash -lc 'rg -n \"eps\" F.py'\n")
        both, *_ = find_contradictions([str(negwrap_p)])
        if both != [("eps", "F.py")]:
            print(
                f"FAIL: --self-test — the `! rg` wrapper stopped being read as "
                f"an absence pin (got {both}); the reduction must not shadow it.",
                file=sys.stderr,
            )
            return 1

        # ------------------------------------------------------------------
        # WS-RR RR8.16 (`v0.35.198`): the bare-name check, in BOTH directions.
        #
        # The mutation that decides is NOT a deletion -- every presence check
        # survives one -- but a SUFFIX rename that keeps the token: `theorem
        # foo` becomes `theorem fooX` and a bare `^theorem foo` anchor stays
        # green.  So the witnesses are a bare anchor (must be reported), the
        # same anchor bounded (must not), a negative bare anchor (must not,
        # since bounding a negative is not the safe direction), and a script
        # carrying none of the family-prefix exemptions (must report them
        # stale, because an exemption nobody reconciles reads as coverage).
        # ------------------------------------------------------------------
        bare_p = d / "bare.sh"
        bare_p.write_text(
            "run_check \"INVARIANT\" rg -n '^theorem gamma_pinned' Some/File.lean\n"
        )
        v, _stale = unbounded_declaration_anchors([str(bare_p)])
        if len(v) != 1:
            print(
                f"FAIL: --self-test — a bare-name positive anchor was not "
                f"reported ({v}); a suffix rename of the declaration it names "
                f"would leave it green.",
                file=sys.stderr,
            )
            return 1

        bounded_p = d / "bounded.sh"
        bounded_p.write_text(
            "run_check \"INVARIANT\" rg -n "
            "'^theorem gamma_pinned($|[ ({:\\[\\]])' Some/File.lean\n"
        )
        v, _stale = unbounded_declaration_anchors([str(bounded_p)])
        if v:
            print(
                f"FAIL: --self-test — a BOUNDED anchor was reported as bare "
                f"({v}); the check would refuse the fix it demands.",
                file=sys.stderr,
            )
            return 1

        neg_p = d / "negbare.sh"
        neg_p.write_text(
            "run_negative_check \"INVARIANT\" rg -n '^theorem delta_gone' Some/File.lean\n"
        )
        v, _stale = unbounded_declaration_anchors([str(neg_p)])
        if v:
            print(
                f"FAIL: --self-test — a NEGATIVE bare-name anchor was reported "
                f"({v}); bounding a negative can stop it firing on a name it "
                f"was catching, so negatives are a judgement rather than a "
                f"sweep.",
                file=sys.stderr,
            )
            return 1

        _v, stale = unbounded_declaration_anchors([str(bounded_p)])
        if sorted(FAMILY_PREFIX_ANCHORS) != stale:
            print(
                f"FAIL: --self-test — a script carrying none of the "
                f"family-prefix exemptions did not report them stale "
                f"({stale}); a stale exemption reads exactly like coverage.",
                file=sys.stderr,
            )
            return 1

    print(
        "PASS: --self-test — planted contradictions were detected in both "
        "quoting styles, in both shell-wrapped spellings, on a second search "
        "target, through an `else exit 1` presence check and past a "
        "value-taking option; a filtered search was counted rather than "
        "compared, an unreadable command and an unknown option each failed the "
        "gate, disjoint file filters were not compared while an unfiltered "
        "negative still contradicted a filtered positive, an unrecognised "
        "category label failed rather than vanishing, a "
        "fixed-string positive was compared against a regex negative that "
        "matches its literal while the reverse pairing stayed satisfiable, "
        "`grep -nwE` was read as bare switches, an unescaped `.` was read "
        "as the wildcard it is (satisfiable pair not flagged, escape-spelling "
        "pair reported as ambiguous, in-run overlap still proven), a negative "
        "over a directory contradicted a positive over a file inside it while "
        "the reverse did not, case-insensitivity was compared in the direction "
        "that implies and skipped in the one that does not, a plain search "
        "quoted through `bash -lc` was compared while a piped one stayed "
        "counted, an unreducible wrapped search failed the gate, a collation "
        "env prefix was reduced in both the wrapped and the bare spelling "
        "while the same prefix ahead of locale-sensitive `grep` was refused, "
        "an unmodelled assignment and an unreducible non-search head "
        "each failed rather than falling into `filtered`, the `! rg` "
        "absence wrapper was not shadowed, a bare-name positive anchor was "
        "reported while its bounded form and a bare NEGATIVE were not, a "
        "family-prefix exemption no script carries was reported stale, the "
        "clean set passed, and a commented-out anchor was not counted."
    )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--self-test",
        action="store_true",
        help="drive the checker over a planted contradiction and assert detection",
    )
    ap.add_argument(
        "--list",
        action="store_true",
        help="name the invocations whose composed result is not compared",
    )
    ap.add_argument(
        "scripts",
        nargs="*",
        help="anchor-declaring scripts to check (default: the tiered suites)",
    )
    args = ap.parse_args()

    if args.self_test:
        return self_test()

    paths = args.scripts or discover_anchor_scripts()
    result = find_contradictions(paths)
    if args.list:
        for where in result[5]:
            print(f"  filtered (not compared): {where}")
    rc = report(*result)
    violations, stale = unbounded_declaration_anchors(paths)
    rc |= report_unbounded(violations, stale)
    if not violations and not stale:
        print(
            "PASS: no positive anchor names a declaration and stops "
            f"({len(FAMILY_PREFIX_ANCHORS)} family-prefix exemption(s), "
            "reconciled)."
        )
    return rc


if __name__ == "__main__":
    sys.exit(main())
