#!/usr/bin/env bash
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/sele4n/blob/main/LICENSE
# test_lean_aarch64_archive.sh — WS-BP BP1: the kernel's Lean object code for
# the hardware target.
#
# Builds `libsele4n.a` — the C Lean emits for `SeLe4n.lean`'s import closure,
# compiled freestanding for `aarch64-unknown-none` with the soft-float ABI —
# and then decides the kernel-entry reconciliation on it as well as on the
# host archive, so a HAL `extern "C"` the image's archive does not define is a
# failure here rather than at BP5's first link.
#
# The builder does its own checking (the closure against Lake and the staged
# allowlist, the allocator configuration, one initializer per module, the
# stdlib against the toolchain's own objects, and no FP/SIMD register
# operand); see its module docs.  `--require-cross` makes an absent cross
# archive a failure instead of a narrower check.
#
# WS-BP BP5.2: then the kernel image itself.  `sele4n-kernel` built with
# `hw_target` links this archive and the roots script the builder writes
# beside it (`rust/sele4n-hal/build.rs`), with `--gc-sections` rooted at the
# library initializer and every production `@[export]` -- the link the
# builder's step [7/8] proved needs nothing the runtime does not define.
# `check_kernel_image.py --lean-kernel` checks the image and that every root
# is its text, `--excludes` that it defines no symbol of the allocation
# exerciser's archive (WS-ZA ZA5.13: the board's image carries neither the
# exerciser's boot entry nor its labeling), and the FP/SIMD gate disassembles it: the target's
# `compiler_builtins` is not FP-free, so only the linked image decides which
# of its members the kernel carries.  The stale image is removed first, so
# the checks read this run's link.
#
# WS-BP BP5.3: and last, the Raspberry Pi 5 boot files cut from that image --
# `kernel8.img` and `config.txt`, written to .lake/build/rpi5-image and checked
# against the image by `scripts/build_rpi5_image.sh`, which (WS-BP BP5.4) ends
# by publishing the image's size and section map (`scripts/kernel_image_report.py`)
# to the CI step summary and `kernel-image-report.json`.
#
# WS-BP BP8.1: and then the kernel runs.  `scripts/test_qemu.sh --lean-kernel`
# links the same archive into the image built for QEMU's `virt` machine (in a
# target directory of its own, so the Raspberry Pi 5 image above is what CI
# uploads) and boots it on four PEs at EL1 and at EL2, to every core's first
# idle dispatch.  `REQUIRE_QEMU=1` makes an absent QEMU a failure here.
#
# WS-BP BP8.2: and the four-PE bring-up gate, `scripts/test_qemu_smp_bringup.sh`,
# on the HAL-only `virt` image and on the Lean-linked one: every secondary's
# per-core init in order, every banner a whole line, at both entry levels.  Both
# images build into target directories of their own (`scripts/qemu_boot_lib.sh`).
#
# WS-BP BP8.4: and the Tier-4 in-image exercisers,
# `scripts/test_qemu_smp_exercisers.sh`, HAL-only and Lean-linked, on a
# Raspberry Pi 5 test image booted on rpi5_machine's `raspi5b` and on a `virt`
# one (WS-RB RB3): the cross-core SGI round trip, the per-core console
# stress, the TLB shootdown round trip and the shootdown stress, driven by the
# boot core through the HAL's own shootdown round protocol, each banner held as
# a whole line.  A test image carries the `smp_exercisers` feature and builds
# into a target directory of its own; the released Raspberry Pi 5 image above
# never carries it, which `scripts/check_aarch64_cross_target.py` refuses.
#
# v0.36.31: and the Lean initialization refusal probe,
# `scripts/test_qemu_lean_init_refusal.sh`: a Lean-linked test image (the
# Raspberry Pi 5's on `raspi5b`, then `virt`'s) whose library initialization refuses as its command line names -- an `IO`
# error, a malformed result, a second run -- booted on four PEs at the board's
# EL2 entry, each run held to ending on the refusal with nothing after it
# (WS-BP BP2.4, on the target).  The probe feature is fenced exactly as the
# exercisers are.
#
# Needs the Lean toolchain (`setup_lean_env.sh`) and rustup's `llvm-tools`
# component (listed in `rust/rust-toolchain.toml`), which supplies the
# `llvm-nm` and `llvm-objdump` the builder reads object code with.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
cd "${PROJECT_ROOT}"

if [[ -f "${HOME}/.elan/env" ]]; then
  # shellcheck disable=SC1091
  source "${HOME}/.elan/env"
fi

CROSS_TARGET="aarch64-unknown-none-softfloat"
IMAGE_BIN="sele4n-kernel"
ARCHIVE_DIR="${PROJECT_ROOT}/.lake/build/${CROSS_TARGET}"

echo "[1/6] Host static archive (the reconciliation's other half)"
lake build SeLe4n:static SeLe4nExerciser:static

echo "[2/6] Cross archive"
python3 "${SCRIPT_DIR}/build_lean_aarch64_archive.py"

echo "[3/6] Kernel-entry reconciliation over both archives"
python3 "${SCRIPT_DIR}/check_kernel_entry_exports.py" --require-cross

echo "[4/6] The kernel image, linked with the Lean kernel, and checked"
cd "${PROJECT_ROOT}/rust"
rm -f "target/${CROSS_TARGET}/release/${IMAGE_BIN}"
cargo build --release --target "${CROSS_TARGET}" -p sele4n-hal \
    --features hw_target,kernel_image --bin "${IMAGE_BIN}"
python3 "${PROJECT_ROOT}/scripts/check_kernel_image.py" \
    --lean-kernel "${ARCHIVE_DIR}/libsele4n.roots.ld" \
    --excludes "${ARCHIVE_DIR}/libsele4n_exerciser.a" \
    target/"${CROSS_TARGET}"/release/"${IMAGE_BIN}"
python3 "${PROJECT_ROOT}/scripts/check_fp_simd_free_objects.py" \
    target/"${CROSS_TARGET}"/release/"${IMAGE_BIN}"
python3 "${PROJECT_ROOT}/scripts/check_kernel_image_survivors.py" --platform rpi5 \
    target/"${CROSS_TARGET}"/release/"${IMAGE_BIN}"

echo "[5/6] The Raspberry Pi 5 boot files, cut from that image and checked"
"${PROJECT_ROOT}/scripts/build_rpi5_image.sh" \
    target/"${CROSS_TARGET}"/release/"${IMAGE_BIN}" "${PROJECT_ROOT}/.lake/build/rpi5-image"

echo "[6/6] The Lean-linked kernel booted on four PEs (the Raspberry Pi 5 image on rpi5_machine raspi5b at EL2, the virt image on QEMU virt at EL1 and EL2), the four-PE bring-up, the Tier-4 exercisers, and the initialization refusal probe"
REQUIRE_QEMU=1 "${PROJECT_ROOT}/scripts/test_qemu.sh" --lean-kernel
REQUIRE_QEMU=1 "${PROJECT_ROOT}/scripts/test_qemu_smp_bringup.sh"
REQUIRE_QEMU=1 "${PROJECT_ROOT}/scripts/test_qemu_smp_bringup.sh" --lean-kernel
REQUIRE_QEMU=1 "${PROJECT_ROOT}/scripts/test_qemu_smp_exercisers.sh"
REQUIRE_QEMU=1 "${PROJECT_ROOT}/scripts/test_qemu_smp_exercisers.sh" --lean-kernel
REQUIRE_QEMU=1 "${PROJECT_ROOT}/scripts/test_qemu_lean_init_refusal.sh"

echo "Lean aarch64 archive: built, checked and reconciled; the kernel image links it, is packaged, boots, its Tier-4 exercisers pass, and a refused initialization halts."
