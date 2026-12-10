#!/usr/bin/env bash
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
#
# AN7-A (H-14/PLT-M04): enforce that no Lean source references the removed
# legacy DeviceTree entry points (`findMemoryRegProperty`,
# `classifyMemoryRegion`) without the `Checked` suffix.
#
# Callers must use:
#   - `findMemoryRegPropertyChecked`  (Except DeviceTreeParseError)
#   - `classifyMemoryRegionChecked`   (Option MemoryKind)
#
# `classifyMemoryRegion`, which defaulted an unmapped region to `.ram`, was
# removed at `v0.37.78` with its bridge theorems, once nothing but its own
# compatibility theorems used it; like `findMemoryRegProperty` it may now be
# named nowhere.
#
# PR #892 review round 7 **removed** `findMemoryRegProperty` outright: it was a
# second, unbounded walk of the structure block with no consumers, and this gate
# is what proved there were none.  The pattern is kept — a reintroduction, here
# or elsewhere, is still a finding.
#
# Exits 0 when clean, 1 when a forbidden reference is found.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

unauthorized=""

# Word-boundary patterns: the bare name followed by a NOT-Checked character.
# The -w option in ripgrep/grep gives us "classifyMemoryRegion" distinct from
# "classifyMemoryRegionChecked".
# **PR #892 review round 9** made the host-file exemption per symbol, because
# it existed for one reason only — the symbol was still *declared* there — and
# an exemption for a removed symbol lets it be reintroduced at exactly the
# place it was deleted from.  Neither symbol is declared any more
# (`findMemoryRegProperty` removed at `v0.34.117`, `classifyMemoryRegion` at
# `v0.37.78`), so the exemption is gone and both are scanned everywhere.  The
# rule, stated so the next legacy symbol inherits it: exempt the host file for
# a symbol the host file still declares, and for no other.
# The scan reads each file's **code view**, not its raw text.  A symbol named in
# a docstring is not a consumer, and — the direction that bit here — the comment
# recording a symbol's *removal* is not a reintroduction of it.  This is the
# same correction round 8 made at `check_physical_address_width.sh` and
# a since-retired documentation gate; the sweep did not reach here because the
# gate's own `filter_comments` asserted the names were "distinctive enough that
# every match is a real consumer", which stopped being true the moment one of
# them appeared in prose.
#
# The view is the shared overlay (`lean_code_view.py --overlay`), refreshed once
# and read in place, rather than one `python3` invocation per Lean file per
# scan: that was two interpreter start-ups for each of ~400 files, thirty
# seconds of a gate whose scan takes a fraction of one (test-performance
# audit, v0.35.159).  The overlay's `.lean` entries are exactly
# `lean_code_view.strip` of the source -- the same function the per-file call
# ran -- byte-aligned with it, so every path and line number below means what
# it did.
scan() {
  local pattern="$1"
  (
    cd "${CODE_VIEW}"
    while IFS= read -r src; do
      grep -nwE "${pattern}" "${src}" 2>/dev/null | sed "s|^|${src}:|" || true
    done < <(find . -name '*.lean' -not -path './.lake/*' 2>/dev/null)
  )
}

# Comment awareness is `scan`'s job now: it reads the Lean code view, so a
# reference surviving only in a docstring never reaches here.  Kept as the
# pipeline's shape so a future filter has a place to live.
filter_comments() {
  cat
}

CODE_VIEW="$(python3 "${SCRIPT_DIR}/lean_code_view.py" --overlay "${REPO_ROOT}/.lake/build/leancodeview")"

# Neither symbol is declared anywhere, so neither may be named anywhere.
hits_classify=$(scan 'classifyMemoryRegion' | filter_comments || true)
hits_find=$(scan 'findMemoryRegProperty' | filter_comments || true)

if [[ -n "${hits_classify}" ]]; then
  unauthorized="${unauthorized}${hits_classify}
"
fi
if [[ -n "${hits_find}" ]]; then
  unauthorized="${unauthorized}${hits_find}
"
fi

if [[ -n "${unauthorized}" ]]; then
  echo "AN7-A (H-14/PLT-M04) FAIL: a legacy Option-returning DeviceTree entry"
  echo "point is referenced. classifyMemoryRegion and findMemoryRegProperty were"
  echo "removed and may be named nowhere. Migrate to"
  echo "the Checked variants (findMemoryRegPropertyChecked /"
  echo "classifyMemoryRegionChecked)." >&2
  echo "" >&2
  printf '%s' "${unauthorized}" >&2
  exit 1
fi

echo "AN7-A: no legacy DeviceTree consumers (classifyMemoryRegion and findMemoryRegProperty named nowhere)."
exit 0
