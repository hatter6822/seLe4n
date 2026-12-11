#!/usr/bin/env bash
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
# test_aarch64_cross_build.sh — WS-RR RR1: aarch64 compile coverage gate.
#
# Builds `sele4n-hal` for `aarch64-unknown-none-softfloat`, the bare-metal target
# the kernel is actually deployed on.  Before RR1 no aarch64 target was
# compiled anywhere in the tree or in CI, so every `#[cfg(target_arch =
# "aarch64")]` block, every `asm!` site and all three `.S` files had zero
# compile coverage — SM10.1 would have been the first thing to compile
# them, while also being the first thing to link and boot them.
#
# ## Why a build and not a check
#
# `cargo check` stops before code generation.  It never hands an `asm!`
# template to the assembler, so it cannot see an invalid operand, an
# unencodable immediate, or an instruction the target's feature set does
# not admit — which is exactly the class of defect this gate exists to
# catch.  RR1 found four of them (`TLBI *OS` requires FEAT_TLBIOS) that
# `cargo check` reported as clean.
#
# ## Why `--features hw_target`
#
# The feature is empty by default and guards the hardware-only paths —
# the Lean calls in `timer.rs`, `trap.rs` and `smp.rs`.  A build without
# it compiles none of the code this gate exists to cover, and a later
# regression in exactly those blocks would merge with the gate green.
#
# ## Why `cd rust/`
#
# `rust/rust-toolchain.toml` pins the toolchain AND lists the cross
# target, and rustup's directory override applies it only to commands
# run from `rust/` or below.  A `--manifest-path` invocation from the
# repository root silently selects the *default* toolchain, which has
# neither — the build then fails with "can't find crate for `core`",
# which reads as a source problem and is a working-directory one.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
RUST_DIR="$PROJECT_ROOT/rust"

CROSS_TARGET="aarch64-unknown-none-softfloat"
CROSS_PKG="sele4n-hal"
CROSS_FEATURES="hw_target"
# WS-BP BP5.1: the kernel image, the one final bare-metal binary in the tree.
IMAGE_BIN="sele4n-kernel"
IMAGE_FEATURES="kernel_image"
# WS-BP BP8.1: the board feature that builds the image for QEMU's `virt`.
VIRT_FEATURE="board_qemu_virt"
# WS-BP BP8.4: the Tier-4 in-image exercisers, built into the `virt` TEST image
# only.  Never a member of IMAGE_FEATURES: the Raspberry Pi 5 image the archive
# lane uploads must not carry them, and `scripts/check_aarch64_cross_target.py`
# refuses an image build that names the feature without the board selector.
EXERCISER_FEATURE="smp_exercisers"

echo "=== aarch64 cross-compile coverage (WS-RR RR1) ==="
echo ""

if ! command -v cargo > /dev/null 2>&1; then
    echo "::warning::aarch64 cross build SKIPPED — cargo not found in PATH"
    echo "[SKIP] cargo not found — aarch64 cross build SKIPPED"
    echo "       Install Rust via ./scripts/setup_lean_env.sh"
    exit 0
fi

cd "$RUST_DIR"

# --------------------------------------------------------------------------
# [1/7] Target availability.
#
# `rust-toolchain.toml` lists the target, so rustup installs it on first
# use.  A pre-seeded CI image or an offline environment can still be
# missing it, so try once explicitly and fail with a usable message
# rather than letting rustc report a missing `core`.
# --------------------------------------------------------------------------
echo "[1/7] Ensuring the ${CROSS_TARGET} target is installed..."
if ! rustup target list --installed 2> /dev/null | grep -qx "${CROSS_TARGET}"; then
    echo "      target not installed; adding it"
    if ! rustup target add "${CROSS_TARGET}"; then
        echo "      ✗ FAILED — could not install the ${CROSS_TARGET} target."
        echo "        It is listed in rust/rust-toolchain.toml; if this is an"
        echo "        offline runner, pre-seed the target in the image."
        exit 1
    fi
fi
echo "      ✓ ${CROSS_TARGET} available"
echo ""

# --------------------------------------------------------------------------
# [2/7] The gate itself: a real build, debug and release.
#
# Both profiles are built because inline-asm register allocation and
# constraint checking depend on the optimisation level: an `asm!` block
# that satisfies the register allocator at `-O0` can fail to at `-O2`,
# and the deployed kernel is a release build.
# --------------------------------------------------------------------------
echo "[2/7] Building ${CROSS_PKG} for ${CROSS_TARGET} (debug + release)..."
# Discard any previous run's build-script output first.  Step [3/7] below
# asserts that `boot.S`, `vectors.S` and `trap.S` reached an archive; if a
# stale archive from an earlier run survived, that assertion would pass over
# a build that assembled nothing — the exact "green gate over zero coverage"
# shape this workstream exists to eliminate, reintroduced inside the check
# meant to prevent it.  Deleting the directory also re-runs `build.rs`, so
# its source scanners fire on every invocation rather than only on a cache
# miss.  The cost is seconds: the crate has no dependencies for this target.
for profile in debug release; do
    rm -rf "target/${CROSS_TARGET}/${profile}/build/${CROSS_PKG}-"*
    rm -f "target/${CROSS_TARGET}/${profile}/deps/libsele4n_hal-"*
done
cargo build --target "${CROSS_TARGET}" -p "${CROSS_PKG}" --features "${CROSS_FEATURES}"
cargo build --release --target "${CROSS_TARGET}" -p "${CROSS_PKG}" --features "${CROSS_FEATURES}"
echo "      ✓ debug and release cross builds succeeded"
echo ""

# --------------------------------------------------------------------------
# [3/7] The four .S files really assembled (WS-BP BP7.9 added fp_context.S).
#
# `build.rs` only assembles when `CARGO_CFG_TARGET_ARCH == "aarch64"`.
# If that gate ever regressed, the build above would still pass while
# assembling nothing at all — a green gate over zero coverage, which is
# the failure shape this whole workstream exists to eliminate.  So the
# archive is inspected rather than assumed.
# --------------------------------------------------------------------------
echo "[3/7] Verifying boot.S / vectors.S / trap.S / fp_context.S assembled..."
# Exactly one archive can exist now, since the directory was cleared above;
# `head -1` is defensive rather than a choice between candidates.
asm_archive="$(find "target/${CROSS_TARGET}/release/build" \
    -name 'libsele4n_hal_asm.a' -print 2> /dev/null | head -1)"
if [ -z "${asm_archive}" ]; then
    echo "      ✗ FAILED — no libsele4n_hal_asm.a produced for ${CROSS_TARGET}."
    echo "        build.rs assembles src/boot.S, src/vectors.S, src/trap.S and"
    echo "        src/fp_context.S"
    echo "        only when CARGO_CFG_TARGET_ARCH == aarch64.  A missing"
    echo "        archive means the assembly step was skipped and the .S"
    echo "        files have no compile coverage."
    exit 1
fi
# `ar t` is in binutils and llvm-tools alike; fall back to a byte scan of
# the archive's member headers if neither is present, so the check
# degrades to "the members are named" rather than to "skipped".
if command -v ar > /dev/null 2>&1; then
    members="$(ar t "${asm_archive}")"
else
    members="$(strings "${asm_archive}" 2> /dev/null || true)"
fi
for obj in boot vectors trap fp_context; do
    if ! printf '%s\n' "${members}" | grep -q -- "${obj}\.o"; then
        echo "      ✗ FAILED — ${obj}.o missing from ${asm_archive}"
        echo "        Members found:"
        printf '%s\n' "${members}" | sed 's/^/          /'
        exit 1
    fi
done
echo "      ✓ all four .S sources assembled into ${asm_archive##*/}"
echo ""

# --------------------------------------------------------------------------
# [4/7] Lints, on the cross target, denied.
#
# `scripts/test_rust.sh` runs clippy on the host, where every
# `#[cfg(target_arch = "aarch64")]` block is removed before the linter
# sees it.  The project's zero-warning claim therefore excluded the
# entire hardware surface until this step existed: RR1 found two rustc
# warnings and one clippy finding living in blocks the host lane cannot
# reach.
# --------------------------------------------------------------------------
echo "[4/7] Linting ${CROSS_PKG} on ${CROSS_TARGET} (clippy -D warnings)..."
if ! rustup component list --installed 2> /dev/null | grep -q '^clippy'; then
    echo "      ✗ FAILED — clippy component not installed."
    echo "        rust-toolchain.toml lists it; install with"
    echo "        'rustup component add clippy'."
    exit 1
fi
# WS-BP BP5.1: `--lib --bins` with the image's feature lints the kernel image
# binary too -- its `#[panic_handler]` exists only on the bare-metal target, so
# the host lane never sees it.  `rw_lock_oracle` needs `host_tools` and stays
# out.
cargo clippy --target "${CROSS_TARGET}" -p "${CROSS_PKG}" \
    --features "${CROSS_FEATURES},${IMAGE_FEATURES}" --lib --bins -- -D warnings
echo "      ✓ clippy is clean on ${CROSS_TARGET}"
echo ""

# --------------------------------------------------------------------------
# [5/7] The objects use no FP/SIMD register.
#
# `boot.S` traps FP/SIMD at EL0 and EL1 and the trap frame saves
# general-purpose registers only, so kernel code must never touch a
# vector register.  The softfloat target makes that a property of code
# generation; this step checks it on what was actually generated, over
# the release rlib (the Rust code) and the assembly archive (the three
# `.S` files).  The globs name the RELEASE objects of THIS target: step
# [2/7] cleared both directories, so each matches the one object this run
# built, and a glob matching nothing reaches the checker as a missing file,
# which it refuses.  `scripts/check_aarch64_cross_target.py` requires this
# command, over exactly these two paths, and refuses an `&&` / `||` after
# it that would exempt it from `set -e`.
# --------------------------------------------------------------------------
echo "[5/7] Disassembling the release objects for FP/SIMD register use..."
python3 "${PROJECT_ROOT}/scripts/check_fp_simd_free_objects.py" \
    target/"${CROSS_TARGET}"/release/deps/libsele4n_hal-*.rlib \
    target/"${CROSS_TARGET}"/release/build/sele4n-hal-*/out/libsele4n_hal_asm.a
echo "      ✓ no FP/SIMD register operand in the HAL's object code"
echo ""

# --------------------------------------------------------------------------
# [6/7] The linker script links, the Lean heap arena is where it must be, and
# the boot map's section boundaries are ones it can describe.
#
# `link.ld` places the Lean heap arena (WS-BP BP2.1) and asserts that it is a
# whole number of pages, page-aligned, and inside the smallest Raspberry Pi
# 5's 1 GiB of RAM; and (WS-BP BP2.6) it bounds the kernel text and read-only
# data on pages, adjacent, which the boot map's W^X permissions are built from
# — and nothing else links the script until the kernel image
# exists (BP5).  The probe links this run's RELEASE assembly archive, the real
# `.text.boot`, under the script, checks the arena's relations on the ELF's
# symbol table, and proves each ASSERT live by mutating the script until it
# fires.  `scripts/check_aarch64_cross_target.py` requires this command over
# exactly this archive.
# --------------------------------------------------------------------------
echo "[6/7] Linking a probe under link.ld and checking the arena and the boot map's section boundaries..."
python3 "${PROJECT_ROOT}/scripts/check_link_script.py" \
    target/"${CROSS_TARGET}"/release/build/sele4n-hal-*/out/libsele4n_hal_asm.a
echo "      ✓ link.ld links; the arena, the section boundaries and every ASSERT hold"
echo ""

# --------------------------------------------------------------------------
# [7/7] The kernel image links, and is the program link.ld describes.
#
# WS-BP BP5.1: `sele4n-kernel` is `no_std` / `no_main`, entered at `_start`
# from `boot.S` and laid out by `link.ld`, which the HAL's build script passes
# to this binary's link alone.  Both profiles, for the reason step [2/7] builds
# both.  It is built WITHOUT `hw_target`: with the feature `build.rs` links
# `libsele4n.a`, which this lane does not build, so this is the image of the
# HAL half; `scripts/test_lean_aarch64_archive.sh` links and checks the image
# that carries the Lean kernel (WS-BP BP5.2).  A stale image is removed first so the checks below read
# this run's link.  `scripts/check_kernel_image.py` then asks the release image
# the questions only a real link answers -- entered at `_start` at link.ld's
# load address, nothing undefined, every section one link.ld names and in its
# order, the loaded bytes inside the extent the boot cleans -- and the FP/SIMD
# gate reads the image, which is where the members of `compiler_builtins` the
# link pulled in first appear.  `scripts/check_aarch64_cross_target.py`
# requires the release image build and both checks over exactly this path.
# --------------------------------------------------------------------------
echo "[7/7] Linking the kernel image (${IMAGE_BIN}, debug + release) and checking it..."
rm -f "target/${CROSS_TARGET}/debug/${IMAGE_BIN}" "target/${CROSS_TARGET}/release/${IMAGE_BIN}"
cargo build --target "${CROSS_TARGET}" -p "${CROSS_PKG}" --features "${IMAGE_FEATURES}" --bin "${IMAGE_BIN}"
cargo build --release --target "${CROSS_TARGET}" -p "${CROSS_PKG}" --features "${IMAGE_FEATURES}" --bin "${IMAGE_BIN}"
python3 "${PROJECT_ROOT}/scripts/check_kernel_image.py" \
    target/"${CROSS_TARGET}"/release/"${IMAGE_BIN}"
python3 "${PROJECT_ROOT}/scripts/check_fp_simd_free_objects.py" \
    target/"${CROSS_TARGET}"/release/"${IMAGE_BIN}"
echo "      ✓ the kernel image links under link.ld and is FP/SIMD-free"
# WS-BP BP8.1: the same image built for QEMU's `virt` (`board_qemu_virt`) --
# `virt`'s device map, and a link script `build.rs` derives from `link.ld` at
# `virt`'s RAM base -- is linted, linked and read for FP/SIMD too, so the board
# the QEMU lanes boot cannot rot behind a feature no per-PR lane enables.  It
# comes last because it links to the same path as the image checked above.
cargo clippy --target "${CROSS_TARGET}" -p "${CROSS_PKG}" \
    --features "${CROSS_FEATURES},${IMAGE_FEATURES},${VIRT_FEATURE}" --lib --bins -- -D warnings
cargo build --release --target "${CROSS_TARGET}" -p "${CROSS_PKG}" \
    --features "${IMAGE_FEATURES},${VIRT_FEATURE}" --bin "${IMAGE_BIN}"
python3 "${PROJECT_ROOT}/scripts/check_fp_simd_free_objects.py" \
    target/"${CROSS_TARGET}"/release/"${IMAGE_BIN}"
echo "      ✓ the QEMU virt image lints clean, links and is FP/SIMD-free"
# WS-BP BP8.4: and the `virt` TEST image the Tier-4 exerciser gates boot -- the
# same board with the in-image drivers (`smp_exercisers`) -- is linted, linked
# and read for FP/SIMD too.  The drivers run at EL1 with FP/SIMD trapped, so a
# driver that touched a vector register would halt the gate rather than fail
# it; the gate reads the image, where that is decided.  It links to the same
# path, so it comes after both images above and their checks.
cargo clippy --target "${CROSS_TARGET}" -p "${CROSS_PKG}" \
    --features "${CROSS_FEATURES},${IMAGE_FEATURES},${VIRT_FEATURE},${EXERCISER_FEATURE}" --lib --bins -- -D warnings
cargo build --release --target "${CROSS_TARGET}" -p "${CROSS_PKG}" \
    --features "${IMAGE_FEATURES},${VIRT_FEATURE},${EXERCISER_FEATURE}" --bin "${IMAGE_BIN}"
python3 "${PROJECT_ROOT}/scripts/check_fp_simd_free_objects.py" \
    target/"${CROSS_TARGET}"/release/"${IMAGE_BIN}"
echo "      ✓ the QEMU virt test image (the Tier-4 exercisers) lints clean, links and is FP/SIMD-free"
# WS-RB RB3: and the Raspberry Pi 5 TEST image the exerciser gates boot first,
# on rpi5_machine's `raspi5b` -- the shipped board with the in-image drivers --
# the same way.  It links to the same path, so it comes last.
cargo clippy --target "${CROSS_TARGET}" -p "${CROSS_PKG}" \
    --features "${CROSS_FEATURES},${IMAGE_FEATURES},${EXERCISER_FEATURE}" --lib --bins -- -D warnings
cargo build --release --target "${CROSS_TARGET}" -p "${CROSS_PKG}" \
    --features "${IMAGE_FEATURES},${EXERCISER_FEATURE}" --bin "${IMAGE_BIN}"
python3 "${PROJECT_ROOT}/scripts/check_fp_simd_free_objects.py" \
    target/"${CROSS_TARGET}"/release/"${IMAGE_BIN}"
echo "      ✓ the Raspberry Pi 5 test image (the Tier-4 exercisers) lints clean, links and is FP/SIMD-free"
echo ""

echo "=== aarch64 cross-compile coverage: PASS ==="
