// SPDX-License-Identifier: GPL-3.0-or-later
/// Build script for sele4n-hal: assembles ARM64 .S files via the `cc` crate.
///
/// Assembly sources:
/// - src/boot.S    — Boot entry point (_start, BSS zeroing, stack setup)
/// - src/vectors.S — ARM64 exception vector table (16 entries, 2048-byte aligned)
/// - src/trap.S    — Context save/restore macros and exception entry points
///
/// AN8-B.5 (H-18) regression guard: every build re-reads `src/boot.S` and
/// rejects the two-instruction literal encoding of `MPIDR_CORE_ID_MASK`
/// that AN8-B replaced. This prevents a future developer from "cleaning
/// up" the `adrp`+`ldr` pair back to `mov`/`movk` literals and losing the
/// single-source-of-truth property.
///
/// WS-BP BP5.2: where the kernel image finds its Lean half — the directory
/// under the repository root `scripts/build_lean_aarch64_archive.py` writes,
/// the archive, and the linker script naming the link's roots.  That builder's
/// self-test holds its own `OUT_DIR`, `ARCHIVE` and `ROOTS_SCRIPT` equal to
/// these three, so the two sides cannot name different files.
const LEAN_ARCHIVE_DIR: &str = ".lake/build/aarch64-unknown-none-softfloat";
const LEAN_ARCHIVE: &str = "libsele4n.a";
const LEAN_ARCHIVE_ROOTS: &str = "libsele4n.roots.ld";
/// WS-ZA ZA5.13: the allocation exerciser's Lean half, which the same builder
/// writes into the same directory — its own library
/// (`SeLe4n.Platform.Exerciser`, outside the kernel's import closure)
/// and the linker script rooting the link at that library's initializer and
/// boot entries.  Only an exerciser image links them; the builder's
/// self-test holds its `EXERCISER_ARCHIVE` and `EXERCISER_ROOTS_SCRIPT` equal
/// to these two.
const LEAN_EXERCISER_ARCHIVE: &str = "libsele4n_exerciser.a";
const LEAN_EXERCISER_ARCHIVE_ROOTS: &str = "libsele4n_exerciser.roots.ld";

/// WS-SM SM1.B regression guard: every build re-reads `src/boot.S` and
/// verifies the `secondary_entry` block continues to reach the per-CPU
/// data block via the symbol-based `adrp`+`add` / `adrp`+`ldr` pattern
/// (against `PER_CPU_DATA` and `PER_CPU_DATA_SLOT_SIZE_SYM`).  If
/// either symbol reference disappears from `boot.S` while the
/// `msr tpidr_el1` write remains, the per-CPU base register would be
/// set to a stale or literal value at runtime — silently breaking
/// every secondary core's per-CPU lookup.  Catching this at
/// elaboration time (vs. link time) means the contributor sees the
/// diagnostic during `cargo build`, not during a downstream binary
/// link or QEMU boot.
fn main() {
    // WS-RR RR6.20: declare the `loom` cfg so `--check-cfg` (on by
    // default since Rust 1.80) does not warn on the atomics alias in
    // `queued_rw_lock.rs`.  Nothing sets it except
    // `scripts/test_loom_queued_rw_lock.sh`.
    println!("cargo::rustc-check-cfg=cfg(loom)");

    // AN8-B.5: scan boot.S for the legacy literal pattern on every target
    // (not gated on aarch64) so the regression check fires even in host
    // test builds. The scanner is a simple whitespace-tolerant substring
    // match to avoid pulling `regex` into the workspace build graph.
    scan_boot_s_for_legacy_mpidr_literal();

    // WS-RR RR7.37 (register finding 84, swept): no library unit test may drive
    // an `extern "C"` seam that halts a not-ready core — such a halt aborts the
    // whole test binary rather than failing one test, and the library binary's
    // readiness bit is owned by a single timer test, so those tests passed only
    // on a favourable schedule.
    verify_library_test_halt_scanner();
    scan_library_tests_avoid_halting_seams();

    // WS-SM SM1.B: verify the symbol-based PER_CPU_DATA setup is intact
    // in boot.S::secondary_entry. Runs on every target so the regression
    // check fires even in host test builds (the asm file is read, not
    // assembled, on non-aarch64).
    scan_boot_s_for_per_cpu_data_setup();

    // WS-SM SM1.C.2 (closes SMP-C2 VBAR step): verify `boot.rs` and
    // `smp.rs` both route through the shared `install_exception_vectors`
    // helper instead of inlining a `write_vbar_el1` call.  A regression
    // that bypasses the helper would create a primary/secondary boot
    // asymmetry — the helper is the single source of truth for VBAR_EL1
    // initialisation order (write + dsb_sy + isb).
    scan_boot_rs_uses_install_exception_vectors();
    scan_smp_rs_uses_install_exception_vectors();

    // WS-SM SM1.C.5 (closes SMP-C2 full sequence): verify that the
    // secondary boot path in `smp.rs::rust_secondary_main` invokes
    // every required per-core init helper.  A future refactor that
    // accidentally drops one of MMU/VBAR/GIC/timer init would create
    // a partial-init secondary that silently violates the SMP-C2
    // contract.
    scan_smp_rs_invokes_secondary_init_helpers();

    // WS-SM SM1.C audit-pass-2: verify the asm-level context_id
    // defense in `boot.S::secondary_entry` is intact.  The asm
    // rejects out-of-range PSCI context_ids BEFORE the SP and
    // TPIDR_EL1 arithmetic uses them, preventing boot-core stack
    // corruption that the Rust-level validator alone cannot
    // prevent (the Rust validator runs after the function prologue).
    scan_boot_s_for_secondary_entry_context_id_validation();

    // WS-SM SM1.D (closes the DTB-cmdline / Phase-5 contract): verify
    // `boot.rs::rust_boot_main` actually invokes the SM1.D Phase-6
    // helpers (`cmdline::parse_cmdline_from_dtb` +
    // `cmdline::apply_cmdline_and_start_smp`).  A regression that
    // dropped Phase 6 would silently default to "no secondary cores"
    // because `smp::SMP_ENABLED` stays `false` at module load — the
    // production-vs-stub behaviour would diverge without any compile
    // error.  Pinning the call sites at build time forces the contract.
    scan_boot_rs_calls_cmdline_smp_startup();

    // WS-SM SM1.F.8 (closes the SGI ordering contract): verify that
    // every send_sgi* function in `gic.rs` emits `dsb_ish` BEFORE the
    // GICD_SGIR write.  Without the DSB, prior kernel-state writes by
    // the sender are not guaranteed to be observable on the receiving
    // PE before the SGI fires — a hard-to-debug race that would only
    // manifest under heavy SMP load.  ARM ARM B2.7.5 mandates the
    // DSB; this scanner ensures the source still honours it.
    scan_gic_rs_send_sgi_emits_dsb_ish();

    // WS-SM SM1.I.1 / SM5 (per-core IRQ handler contract): verify
    // `trap.rs::handle_irq_per_core` exists and routes through the
    // per-core stats record path and the per-core CNTP ISR seam.  It is
    // the live IRQ path (`trap.S`'s IRQ vectors branch to it); if a
    // future refactor removed or renamed the function, the assembly
    // branch would fail at link time.  This scanner forces the contract
    // earlier (at elaboration) with an actionable diagnostic.
    scan_trap_rs_handle_irq_per_core_intact();

    // WS-SM SM5 (IRQ vector redirect contract): verify `trap.S`'s IRQ
    // vectors branch to `handle_irq_per_core` and that no vector still
    // branches to a bare `handle_irq` (the removed single-core legacy
    // entry).  A regression that re-pointed a vector at a handler
    // without the per-core scheduler seam would silently disconnect
    // the verified per-core timer tick and the `.reschedule` receiver
    // from the hardware IRQ path.
    scan_trap_s_irq_vector_redirect();
    scan_trap_s_user_exit_gate();

    // WS-SM SM5.C.5 (reschedule receiver contract): verify the
    // `.reschedule` SGI seam is intact end to end on the Rust side —
    // `trap.rs` defines the handler + its kernel-entry bracket, and
    // `boot.rs` registers it at boot.  A regression that dropped the
    // registration would silently demote every cross-core wake to
    // wake-on-next-tick (the SGI would land on the no-op table arm).
    scan_reschedule_sgi_seam_intact();

    // WS-SM (Lean-runtime readiness contract): verify every Rust seam
    // that calls into Lean consults the per-core readiness gate
    // (`lean_ready`) — the structural form of the constraint
    // shootdown.rs states in prose ("a reentrant per-core Lean runtime
    // … does not exist").  A regression that dropped a gate would let a
    // hand-built image enter the Lean runtime from a PE that never
    // initialized it — undefined behaviour at that PE's first
    // interrupt.
    scan_lean_ready_gates_intact();
    scan_lean_upcalls_readiness_gated();

    // The kernel-entry site table the allocation exerciser attributes each
    // measured reading's entries to, derived from the code.
    verify_kernel_entry_bracket_sites();
    emit_kernel_entry_sites();

    // WS-RR RR5.18: the two safety tripwires whose documented behaviour is a
    // clean halt were `debug_assert!`s, which a `--release` build — the way a
    // `kernel8.img` is built — compiles out.  Each is now a real branch to
    // `cpu::fatal_halt()`, and this scanner holds them to that.
    scan_release_surviving_tripwires();

    // WS-RR RR4.25 (single classification path): verify `trap.rs` routes
    // synchronous exceptions on the class the **Lean model** returns, and
    // does not re-derive one from a local `esr_ec` match.  Two
    // classifications that can drift is the defect this scanner exists to
    // keep closed: a drift on the abort arms would route a fault to the
    // wrong handler, or to none.
    scan_trap_rs_classifies_via_lean();
    scan_trap_rs_abort_fallback_halts();
    scan_trap_rs_faulted_outcome_halts();

    // WS-SM SM2.D.5 (verified-lock FFI bridge contract): verify the
    // SM2.D lock-bridge module is present and every required FFI
    // export in `ffi.rs` resolves to a helper in `lock_bridge.rs`.
    // A refactor that dropped one of the SM2.D FFI exports would
    // silently break the Lean ↔ Rust bridge — the Lean side would
    // emit `@[extern]` declarations that resolve to nothing at link
    // time when the verified kernel hardware build pulls in the
    // HAL library.  Pinning the call sites at build time forces the
    // contract earlier (at elaboration) than the link-time failure
    // would surface it.
    scan_lock_bridge_rs_intact();
    scan_ffi_rs_exposes_lock_ffi_exports();
    scan_ffi_rs_exposes_switch_to_thread_exports();

    // WS-SM SM5.I (commit-coupled shadow-clock contract): verify `ffi.rs`
    // still exposes the shadow-advance export the Lean tick entry's
    // committed clock advance resolves against, and that the timer ISR
    // has not regrown an invocation-time incrementer beside it (the
    // drift the commit-coupling exists to make impossible).
    scan_ffi_rs_exposes_timer_shadow_advance_export();

    // WS-SM SM2.E (closes the queued_rw_lock protocol contract):
    // verify the ticket hand-off primitives are intact in
    // `queued_rw_lock.rs` — `now_serving` advanced by a monotone
    // `fetch_add`, tickets issued by a monotone `fetch_add`, and writer
    // admission by CAS from exactly `0` rather than `fetch_or`.  Those
    // three are the whole deadlock-freedom and mutual-exclusion
    // argument; the MCS queue this protocol replaced deadlocked with
    // the lock free because the duty to admit the next waiter could be
    // dropped.  (The comment here described that retired MCS machine —
    // a four-state parked flag and a stale-self tail check — until
    // WS-RR RR6.10; the scanner below has checked the ticket protocol
    // since v0.32.148.)
    scan_queued_rw_lock_protocol_intact();

    // WS-RR RR1.4 (closes the FEAT_TLBIOS contract): verify every
    // outer-shareable TLBI wrapper in `tlb.rs` still fails closed on a
    // PE that does not implement FEAT_TLBIOS, and that each `*OS`
    // mnemonic is still bracketed by a balanced `.arch_extension`
    // pair.  Both properties are invisible to the host build — the
    // `asm!` blocks are `#[cfg(target_arch = "aarch64")]` — and a
    // dropped guard would turn a mis-declared `SharingDomain::Outer`
    // into an undefined-instruction trap on Cortex-A76 instead of a
    // diagnosed halt.  Runs on every target so the check fires in host
    // builds too.
    // The views come first: every scanner below reads them, so a
    // stripper defect would otherwise be reported as a clean tree.
    verify_rust_code_views();
    verify_fn_body_open_brace();
    verify_lean_upcall_scanner();
    verify_handler_routing_scanner();
    verify_classifier_scanner();
    verify_abort_fallback_scanner();
    verify_faulted_outcome_scanner();
    scan_tlb_rs_outer_shareable_guards_intact();

    // FP/SIMD is trapped at EL0 and EL1 from each boot entry's first
    // instruction, and nothing else writes CPACR_EL1.  The kernel is built
    // FP-free; this makes a stray FP instruction a trap rather than a silent
    // clobber of the interrupted thread's vector registers.
    scan_fp_trap_prologue();
    scan_el1_entry();
    // WS-BP BP6.2/BP6.3: each PE marks itself Lean-ready before it unmasks
    // IRQs, nothing else marks a core, and the boot core refuses a topology in
    // which a declared PE does not serve the kernel.
    scan_readiness_publication();

    // WS-BP BP8.1: the board's link script — `link.ld` checked against
    // `src/board.rs`'s RPI5, and on `board_qemu_virt` the `virt` script
    // derived from it — is produced on every build, host ones included, so the
    // host tests that hold the Lean table to the linker read the script the
    // `virt` image actually links under (`mmu::BOARD_LINK_SCRIPT`).
    let manifest_dir = std::env::var("CARGO_MANIFEST_DIR")
        .expect("cargo sets CARGO_MANIFEST_DIR for every build script");
    let board_script = board_link_script(&manifest_dir);
    println!("cargo:rerun-if-changed=src/board.rs");
    println!("cargo:rustc-env=SELE4N_BOARD_LINK_SCRIPT={board_script}");

    // Only build assembly for aarch64 targets
    let target_arch = std::env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
    if target_arch != "aarch64" {
        return;
    }

    // WS-BP BP5.1: the kernel image binary is laid out by `link.ld`.  The
    // argument reaches that binary's link alone (`rustc-link-arg-bin`), and
    // only on a bare-metal target, where `link.ld` is the image's layout; a
    // hosted build of the library, its tests and its host tools never sees it.
    // The path is absolute, because the link runs in a directory cargo
    // chooses.
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("none") {
        // WS-BP BP8.1: the image for QEMU's `virt` links under a script
        // derived from `link.ld` for `virt`'s RAM base (`board_link_script`).
        println!("cargo:rustc-link-arg-bin=sele4n-kernel=-T{board_script}");
        // WS-BP BP5.2: with `hw_target` the HAL names the Lean kernel's
        // symbols, so the image links the kernel's Lean archive — the one
        // `scripts/build_lean_aarch64_archive.py` builds — together with the
        // linker script that same builder writes beside it, which roots the
        // link at the library initializer and every production `@[export]`
        // (`EXTERN`).  The archive lane proves on exactly that root set that
        // the runtime defines everything the link reaches, and
        // `--gc-sections` is what makes the image the link that proof is
        // about: the archive references upstream runtime functions no root
        // reaches.  Both inputs are named by path, so a missing archive stops
        // the link with the path it could not open rather than linking a
        // kernel without its Lean half; a check-only build (the cross clippy
        // lane) never links and never needs them.
        //
        // WS-ZA ZA5.13, WS-RB RB3: an exerciser image (either board, with
        // `smp_exercisers`) also links the exerciser's archive and roots, ahead
        // of the kernel's because it references the kernel's symbols.  No
        // other image names them, so the shipped RPi5 and `virt` images carry
        // neither the exerciser's boot entries nor its labeling.
        if std::env::var_os("CARGO_FEATURE_HW_TARGET").is_some() {
            let archive_dir = format!("{manifest_dir}/../../{LEAN_ARCHIVE_DIR}");
            let exerciser_image = std::env::var_os("CARGO_FEATURE_SMP_EXERCISERS").is_some();
            let exerciser_inputs: &[&str] = if exerciser_image {
                &[LEAN_EXERCISER_ARCHIVE, LEAN_EXERCISER_ARCHIVE_ROOTS]
            } else {
                &[]
            };
            for &input in exerciser_inputs
                .iter()
                .chain([LEAN_ARCHIVE, LEAN_ARCHIVE_ROOTS].iter())
            {
                println!("cargo:rustc-link-arg-bin=sele4n-kernel={archive_dir}/{input}");
                println!("cargo:rerun-if-changed={archive_dir}/{input}");
            }
            println!("cargo:rustc-link-arg-bin=sele4n-kernel=--gc-sections");
        }
    }

    let mut asm = cc::Build::new();
    // WS-RR RR1.6: pick an assembler that can actually target aarch64.
    // Left to its defaults, `cc` falls back to the host `cc` for
    // `aarch64-unknown-none-softfloat` and hands three ARM64 sources to an x86
    // assembler — 54 "no such instruction" errors from `boot.S` alone,
    // before the build even reaches `vectors.S`, all of them describing
    // the toolchain rather than the code.
    select_cross_assembler(&mut asm);
    asm.file("src/boot.S")
        .file("src/vectors.S")
        .file("src/trap.S")
        .file("src/fp_context.S")
        .compile("sele4n_hal_asm");

    // Re-run build script if assembly files change
    println!("cargo:rerun-if-changed=src/boot.S");
    println!("cargo:rerun-if-changed=src/vectors.S");
    println!("cargo:rerun-if-changed=src/trap.S");
    println!("cargo:rerun-if-changed=src/fp_context.S");
    println!("cargo:rerun-if-changed=link.ld");
    println!("cargo:rerun-if-changed=build.rs");
}

/// **WS-BP BP8.1**: one board's RAM base and reserved-extent end, read off
/// `src/board.rs`'s `BoardMap` constant named `board` — the one place the HAL
/// states them, so the link script cannot disagree with the boot map.
fn board_ram_extent(board_rs: &str, board: &str) -> (u64, u64) {
    let header = format!("pub const {board}: BoardMap = BoardMap {{");
    let start = board_rs
        .find(&header)
        .unwrap_or_else(|| panic!("src/board.rs defines no `{board}` BoardMap"));
    let body = &board_rs[start + header.len()..];
    let body = &body[..body.find("};").expect("an unterminated BoardMap")];
    let field = |name: &str| -> u64 {
        let key = format!("{name}:");
        let hits: Vec<&str> = body
            .lines()
            .map(str::trim)
            .filter(|l| l.starts_with(&key))
            .collect();
        let [line] = hits[..] else {
            panic!(
                "`{board}` sets `{name}` {} times; expected once",
                hits.len()
            );
        };
        let value = line[key.len()..]
            .trim()
            .trim_end_matches(',')
            .replace('_', "");
        let hex = value
            .strip_prefix("0x")
            .unwrap_or_else(|| panic!("`{board}.{name}` is not a hex literal: {value}"));
        u64::from_str_radix(hex, 16).unwrap_or_else(|e| panic!("`{board}.{name}`: {e}"))
    };
    (field("ram_base"), field("kernel_reserved_end"))
}

/// **WS-BP BP8.1**: the three `link.ld` lines that state a board's RAM base,
/// in the spelling `link.ld` writes them, for a board whose RAM starts at
/// `ram_base` and whose reserved extent ends at `end`.  The image loads
/// 512 KiB above the RAM base and its region ends at the extent's end, as
/// `link.ld`'s `ASSERT`s require.
fn board_link_lines(ram_base: u64, end: u64) -> [String; 3] {
    let origin = ram_base + 0x8_0000;
    [
        format!("RAM_BASE = 0x{ram_base:X};"),
        format!("KERNEL_RESERVED_END = 0x{end:X};"),
        format!(
            "    RAM (rwx) : ORIGIN = 0x{origin:X}, LENGTH = 0x{:X}",
            end - origin
        ),
    ]
}

/// **WS-BP BP8.1**: the linker script the kernel image links under.
///
/// `link.ld` is the Raspberry Pi 5's, and it must state `src/board.rs`'s
/// `RPI5` numbers in its three board lines — the build stops otherwise, for
/// either board.  For QEMU's `virt` (`board_qemu_virt`) the script is
/// `link.ld` with exactly those three lines rewritten to `QEMU_VIRT`'s,
/// written to `OUT_DIR`; every section, symbol and `ASSERT` is `link.ld`'s,
/// so the two images cannot be laid out by two scripts that drift.  A board
/// line that does not occur exactly once is a script this derivation cannot
/// read, and stops the build rather than linking an image at the wrong base.
fn board_link_script(manifest_dir: &str) -> String {
    let link_ld = format!("{manifest_dir}/link.ld");
    let text =
        std::fs::read_to_string(&link_ld).unwrap_or_else(|e| panic!("cannot read {link_ld}: {e}"));
    let board_rs = std::fs::read_to_string(format!("{manifest_dir}/src/board.rs"))
        .unwrap_or_else(|e| panic!("cannot read src/board.rs: {e}"));
    let (rpi5_base, rpi5_end) = board_ram_extent(&board_rs, "RPI5");
    let rpi5 = board_link_lines(rpi5_base, rpi5_end);
    for line in &rpi5 {
        let count = text
            .lines()
            .filter(|l| l.trim_end() == line.as_str())
            .count();
        assert!(
            count == 1,
            "link.ld must state `{line}` exactly once (src/board.rs's RPI5); it does {count} times"
        );
    }
    if std::env::var_os("CARGO_FEATURE_BOARD_QEMU_VIRT").is_none() {
        return link_ld;
    }
    let (base, end) = board_ram_extent(&board_rs, "QEMU_VIRT");
    let virt = board_link_lines(base, end);
    let derived: Vec<String> = text
        .lines()
        .map(
            |l| match rpi5.iter().position(|r| l.trim_end() == r.as_str()) {
                Some(i) => virt[i].clone(),
                None => l.to_string(),
            },
        )
        .collect();
    let out_dir = std::env::var("OUT_DIR").expect("cargo sets OUT_DIR for every build script");
    let path = format!("{out_dir}/link_qemu_virt.ld");
    std::fs::write(&path, derived.join("\n") + "\n")
        .unwrap_or_else(|e| panic!("cannot write {path}: {e}"));
    path
}

/// AN8-B.5 (H-18): Reject the legacy `mov x2, #0xFFFF ; movk x2, #0xFF, lsl #16`
/// pattern in `boot.S`.
///
/// We accept any whitespace (including newlines) between tokens, so formatting
/// changes still trigger the rejection. The match is case-insensitive on the
/// mnemonic to tolerate stylistic differences.
fn scan_boot_s_for_legacy_mpidr_literal() {
    let path = "src/boot.S";
    println!("cargo:rerun-if-changed={path}");
    let contents = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            // Fail loudly if boot.S is missing — the rest of the build
            // would fail anyway.
            panic!("AN8-B.5 scanner: failed to read {path}: {e}");
        }
    };

    // Strip `//` line comments before scanning. Assembly comments must
    // not trigger the regression guard — we only care about live
    // instructions. Block comments `/* ... */` are not used in `boot.S`
    // and are therefore not stripped here; if the codebase ever adopts
    // them for assembly, extend this stripper.
    // Assembly grammar: `//` AND `/* */`, since the `.S` sources go
    // through the C preprocessor. See `asm_code_view`.
    let stripped = asm_code_view(&contents);

    // Normalise whitespace: collapse ASCII whitespace to single spaces and
    // lowercase. This makes the match resilient to formatting changes.
    let normalised: String = stripped
        .chars()
        .map(|c| {
            if c.is_ascii_whitespace() {
                ' '
            } else {
                c.to_ascii_lowercase()
            }
        })
        .collect();
    let mut deduped = String::with_capacity(normalised.len());
    let mut prev_space = false;
    for c in normalised.chars() {
        if c == ' ' {
            if !prev_space {
                deduped.push(c);
            }
            prev_space = true;
        } else {
            deduped.push(c);
            prev_space = false;
        }
    }

    // Legacy pattern (whitespace-normalised, lowercased):
    //   "mov x2, #0xffff" adjacent to "movk x2, #0xff, lsl #16".
    // We scan for the two literals as separate substrings to stay robust
    // against interleaving comments or labels. Both must be present to
    // flag a regression; matching either alone would false-positive on
    // benign uses of `#0xffff` elsewhere.
    let mov_lit = "mov x2, #0xffff";
    let movk_lit = "movk x2, #0xff, lsl #16";
    let has_mov = deduped.contains(mov_lit);
    let has_movk = deduped.contains(movk_lit);

    if has_mov && has_movk {
        // Emit a clear, actionable error. Cargo's build-script protocol
        // treats any panic as a build failure with the panic message
        // surfaced to the user.
        panic!(
            "AN8-B.5 (H-18) regression: `{path}` contains the legacy \
             literal encoding of MPIDR_CORE_ID_MASK. \
             Use `adrp`+`ldr` via `MPIDR_CORE_ID_MASK_SYM` instead \
             (cpu.rs).  See WS-AN AN8-B (historical record in \
             docs/REGISTERED_DEBT.md)."
        );
    }
}

/// **WS-SM SM1.B** regression guard: verify `boot.S::secondary_entry`
/// continues to reach the per-CPU data block through the symbol-based
/// `adrp`/`add`/`ldr` pattern.
///
/// The SM0.N+SM1.B contract is:
///   1. `adrp` against `PER_CPU_DATA`   (load slot-zero page address)
///   2. `add` `:lo12:PER_CPU_DATA`      (resolve full address)
///   3. `adrp` against `PER_CPU_DATA_SLOT_SIZE_SYM` (load stride symbol)
///   4. `ldr [:lo12:PER_CPU_DATA_SLOT_SIZE_SYM]`   (resolve stride value)
///   5. `madd` to compute `slot_addr = PER_CPU_DATA + context_id * stride`
///   6. `msr tpidr_el1, ...`            (commit per-core base register)
///
/// If any of (1)..(4) disappear from `boot.S` while `tpidr_el1` is
/// still written, the per-CPU base would point at a stale / wrong
/// slot — every secondary core would dereference the same slot or
/// fault on a non-existent address.
///
/// The scanner is positive-existence: it verifies the symbol-based
/// pattern is present, not that no literal pattern exists.  This is
/// the strongest check that doesn't false-positive on benign asm
/// (e.g., `mov x5, #64` could appear in unrelated code).
fn scan_boot_s_for_per_cpu_data_setup() {
    let path = "src/boot.S";
    // Re-run hook already emitted by the AN8-B.5 scanner above; do
    // not double-emit (cargo allows it, but keeping the directives in
    // one place is cleaner).
    let contents = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            panic!("WS-SM SM1.B scanner: failed to read {path}: {e}");
        }
    };

    // Strip `//` line comments before scanning so docstring mentions of
    // the symbol names do not satisfy the check spuriously.
    // Assembly grammar: `//` AND `/* */`, since the `.S` sources go
    // through the C preprocessor. See `asm_code_view`.
    let stripped = asm_code_view(&contents);

    // Whitespace-tolerant lowercase substring match.  We do NOT collapse
    // adjacent spaces here (unlike the MPIDR scanner) because the
    // patterns we match are single tokens (`PER_CPU_DATA`,
    // `PER_CPU_DATA_SLOT_SIZE_SYM`) that are not whitespace-sensitive.
    let normalised = stripped.to_ascii_lowercase();

    // The two symbol references we require in boot.S.  Lowercase form
    // because asm files are case-insensitive on symbol names by GAS
    // convention (Rust links against the mangled-case form; `adrp`
    // matches case-sensitively, but the scanner is forgiving).
    let per_cpu_data_ref = "per_cpu_data";
    let slot_size_sym_ref = "per_cpu_data_slot_size_sym";
    let tpidr_write = "tpidr_el1, x"; // `msr tpidr_el1, xN` form

    let has_per_cpu_data = normalised.contains(per_cpu_data_ref);
    let has_slot_size_sym = normalised.contains(slot_size_sym_ref);
    let has_tpidr_write = normalised.contains(tpidr_write);

    // If `tpidr_el1` is written somewhere in boot.S but the symbol-based
    // setup is missing, that's a regression: the write would set
    // TPIDR_EL1 to whatever stale value happens to be in the source
    // register, silently breaking per-CPU lookups.
    if has_tpidr_write && (!has_per_cpu_data || !has_slot_size_sym) {
        panic!(
            "WS-SM SM1.B regression: `{path}` writes `tpidr_el1` but is \
             missing the symbol-based per-CPU data setup. \
             Expected `adrp`+`add` against `PER_CPU_DATA` (found: {pcd}) \
             and `adrp`+`ldr` against `PER_CPU_DATA_SLOT_SIZE_SYM` \
             (found: {sym}).  These references are required so the asm \
             reads the slot stride from `.rodata` (Rust constant) rather \
             than a hardcoded literal.  See WS-SM SM1.B (per_cpu.rs \
             module docstring; closes SMP-M4).",
            pcd = if has_per_cpu_data { "yes" } else { "MISSING" },
            sym = if has_slot_size_sym { "yes" } else { "MISSING" },
        );
    }
}

/// **WS-SM SM1.C.2** regression guard: verify `boot.rs::rust_boot_main`
/// routes through `install_exception_vectors()` instead of inlining a
/// `write_vbar_el1` call.
///
/// The SM1.C.2 contract is that the **same** code path installs the
/// EL1 exception vector table on every core (primary in `boot.rs`,
/// secondaries in `smp.rs::rust_secondary_main`).  A regression that
/// reintroduces an inline `crate::registers::write_vbar_el1(...)` call
/// in `boot.rs` would bypass the shared helper and could (intentionally
/// or otherwise) diverge the primary's barrier ordering from the
/// secondary's — silently creating a security asymmetry.
///
/// This scanner fails the build at the earliest point if `boot.rs`
/// either (a) writes `vbar_el1` without going through the helper, or
/// (b) loses the `install_exception_vectors()` call entirely.
fn scan_boot_rs_uses_install_exception_vectors() {
    let path = "src/boot.rs";
    println!("cargo:rerun-if-changed={path}");
    let contents = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => panic!("WS-SM SM1.C.2 scanner: failed to read {path}: {e}"),
    };

    // Strip `//` line comments before scanning so docstring mentions of
    // the helper / register don't satisfy the check spuriously.
    // Identifier questions read the STRING-BLANKED view: a name inside
    // a literal is a mention, not a call. See `rust_code_views`.
    let (_, stripped) = rust_code_views(&contents);
    let normalised = stripped.to_ascii_lowercase();

    // We require the helper call to exist in boot.rs (in non-comment
    // code).  Absence is a regression.
    let has_helper_call = normalised.contains("install_exception_vectors(");
    if !has_helper_call {
        panic!(
            "WS-SM SM1.C.2 regression: `{path}` no longer calls \
             `install_exception_vectors()`.  The primary boot path must \
             use the same VBAR_EL1 installation helper as \
             `smp.rs::rust_secondary_main` to keep boot-time exception \
             vector ordering symmetric between primary and secondary.  \
             See WS-SM SM1.C.2 (closes SMP-C2 VBAR step)."
        );
    }

    // Defense-in-depth: also reject a direct `write_vbar_el1` call in
    // `boot.rs` (allowing only the helper to make that call from
    // `install_exception_vectors`).  The helper itself lives in the
    // same file, so we count occurrences: exactly one
    // `write_vbar_el1(` is the helper body; more would indicate an
    // inlined-bypass.
    let write_count = normalised.matches("write_vbar_el1(").count();
    if write_count > 1 {
        panic!(
            "WS-SM SM1.C.2 regression: `{path}` has {} non-comment \
             references to `write_vbar_el1(` — only the body of \
             `install_exception_vectors` should call it directly.  \
             Other VBAR_EL1 writes must route through that helper to \
             preserve the primary/secondary symmetry.  See WS-SM SM1.C.2.",
            write_count
        );
    }
}

/// **WS-SM SM1.C.2** regression guard: verify `smp.rs::rust_secondary_main`
/// invokes `install_exception_vectors()` so secondaries install the
/// EL1 exception vectors via the shared helper.
fn scan_smp_rs_uses_install_exception_vectors() {
    let path = "src/smp.rs";
    println!("cargo:rerun-if-changed={path}");
    let contents = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => panic!("WS-SM SM1.C.2 scanner: failed to read {path}: {e}"),
    };

    // Identifier questions read the STRING-BLANKED view: a name inside
    // a literal is a mention, not a call. See `rust_code_views`.
    let (_, stripped) = rust_code_views(&contents);
    let normalised = stripped.to_ascii_lowercase();

    let has_helper_call = normalised.contains("install_exception_vectors(");
    if !has_helper_call {
        panic!(
            "WS-SM SM1.C.2 regression: `{path}` no longer calls \
             `install_exception_vectors()`.  Every secondary core must \
             install its EL1 exception vectors via the shared helper \
             so primary and secondary VBAR_EL1 setup stay symmetric.  \
             See WS-SM SM1.C.2 (closes SMP-C2 VBAR step)."
        );
    }
}

/// **WS-SM SM1.C.5** regression guard: verify
/// `smp.rs::rust_secondary_main` invokes every per-core init helper.
///
/// The SM1.C.5 contract is that the full secondary boot path must
/// initialise (in order):
///   1. MMU       — `mmu::init_mmu_secondary`
///   2. VBAR      — `boot::install_exception_vectors` (covered above)
///   3. GIC       — `gic::init_cpu_interface_secondary`
///   4. Timer     — `timer::init_timer_secondary`
///   5. IRQ unmask — `interrupts::enable_irq`
///   6. Lean kernel entry — `lean_secondary_kernel_main`
///
/// A regression that silently drops one of these steps would result
/// in a secondary core entering Lean without (e.g.) the MMU enabled
/// or the timer armed.  The build-script fires before any such
/// regression can be linked.
fn scan_smp_rs_invokes_secondary_init_helpers() {
    let path = "src/smp.rs";
    // Re-run hook already emitted above; not redoing here.
    let contents = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => panic!("WS-SM SM1.C.5 scanner: failed to read {path}: {e}"),
    };

    // Identifier questions read the STRING-BLANKED view: a name inside
    // a literal is a mention, not a call. See `rust_code_views`.
    let (_, stripped) = rust_code_views(&contents);
    let normalised = stripped.to_ascii_lowercase();

    // Required per-core init helpers.  Each entry is a (call site,
    // human-readable step name) pair so the diagnostic message names
    // exactly what's missing.
    //
    // Step 0 (`validate_secondary_context_id`) is the audit-pass-1
    // defense-in-depth gate that rejects out-of-range PSCI
    // context_ids before any per-core init runs.  A regression that
    // dropped this validator (e.g., refactor that reintroduces the
    // pre-audit raw `core_idx as usize` indexing) would bypass the
    // defense.  Pinning the call site here forces the contract.
    let required: &[(&str, &str)] = &[
        (
            "validate_secondary_context_id(",
            "Step 0: PSCI context_id defense-in-depth validation",
        ),
        ("init_mmu_secondary(", "Step 1: MMU enable"),
        ("init_cpu_interface_secondary(", "Step 3: GIC CPU interface"),
        ("init_timer_secondary(", "Step 4: Timer arm"),
        (
            "lean_secondary_kernel_main",
            "Step 5: Lean kernel bring-up entry",
        ),
        (
            "with_kernel_entry(",
            "Step 5: kernel-entry bracket around the bring-up entry",
        ),
        ("enable_irq(", "Step 6: IRQ unmask"),
    ];

    let mut missing: Vec<&str> = Vec::new();
    for (call, step) in required {
        if !normalised.contains(call) {
            missing.push(step);
        }
    }

    if !missing.is_empty() {
        panic!(
            "WS-SM SM1.C.5 regression: `{path}::rust_secondary_main` is \
             missing one or more required per-core init steps.  Missing: \
             {missing:?}.  Each step must be invoked by name so a \
             refactor cannot accidentally short-circuit the boot path.  \
             See WS-SM SM1.C.5 (closes SMP-C2 full sequence)."
        );
    }
}

/// **WS-SM SM1.C audit-pass-2** regression guard: verify the
/// `boot.S::secondary_entry` asm rejects out-of-range PSCI context_ids
/// BEFORE the SP / TPIDR_EL1 setup uses them.
///
/// The audit-pass-2 contract is that every code path in
/// `secondary_entry` that uses `context_id` (x0) arithmetically must
/// be guarded by a prior bounds check.  Two textual checks codify
/// this:
///
///   1. The asm must reference `MAX_CORE_COUNT_SYM` (the upper-bound
///      symbol exposed from `smp.rs`).  Without this, the asm would
///      use a hardcoded literal `4` that could drift from
///      `MAX_SECONDARY_CORES + 1`.
///   2. The asm must contain a `.L_secondary_invalid` halt label
///      (the target of the rejection branches `cbz` and `b.hs`).
///
/// Without these, a malicious PSCI implementation passing
/// `context_id == 0` or `context_id >= 4` could:
///   * Alias a secondary's per-core state with the boot core's
///     `PerCpuData` slot (TPIDR_EL1 = PER_CPU_DATA + 0 = boot slot).
///   * Corrupt the boot core's stack (SP = stack_top - 3 * 64K =
///     `__smp_secondary_stacks_bottom`, adjacent to `.stack`).
///
/// The Rust-side `validate_secondary_context_id` provides a second
/// defense layer, but only catches the issue AFTER the function
/// prologue has run — too late to prevent the SP corruption.
fn scan_boot_s_for_secondary_entry_context_id_validation() {
    let path = "src/boot.S";
    let contents = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            panic!("WS-SM SM1.C audit-pass-2 scanner: failed to read {path}: {e}");
        }
    };

    // Assembly grammar: `//` AND `/* */`, since the `.S` sources go
    // through the C preprocessor. See `asm_code_view`.
    let stripped = asm_code_view(&contents);

    let normalised = stripped.to_ascii_lowercase();

    // We require the symbol reference (case-insensitive per GAS
    // convention) and the invalid-halt label.  The actual branch
    // instructions (`cbz`, `b.hs`) are not pinned by name because
    // alternative encodings (`cmp` + `b.eq` or `tbz`) are also valid;
    // the SYMBOL reference is the load-bearing structural pin.
    let max_core_count_ref = "max_core_count_sym";
    let invalid_label = ".l_secondary_invalid";

    let has_symbol = normalised.contains(max_core_count_ref);
    let has_label = normalised.contains(invalid_label);

    if !has_symbol || !has_label {
        panic!(
            "WS-SM SM1.C audit-pass-2 regression: `{path}::secondary_entry` \
             is missing the asm-level PSCI context_id defense.\n\
             Expected:\n\
             - reference to `MAX_CORE_COUNT_SYM` (Rust-side bound symbol; \
             found: {sym})\n\
             - `.L_secondary_invalid` halt label (target of the \
             rejection branches; found: {lbl})\n\
             Without these, a malformed `context_id` from PSCI could \
             corrupt the boot core's stack (the SP arithmetic in Step 2 \
             produces a SP inside `.stack` for `context_id == 4`).  See \
             WS-SM SM1.C audit-pass-2 in CHANGELOG.md.",
            sym = if has_symbol { "yes" } else { "MISSING" },
            lbl = if has_label { "yes" } else { "MISSING" },
        );
    }
}

/// **WS-SM SM1.D** regression guard: verify `boot.rs::rust_boot_main`
/// invokes the SM1.D Phase-6 cmdline-parse + SMP-bring-up entry points.
///
/// The SM1.D contract is that Phase 6 of `rust_boot_main`:
///   1. Parses the DTB-supplied bootargs via
///      `cmdline::parse_cmdline_from_dtb(dtb_ptr)`.
///   2. Applies the parsed config + brings up secondaries via
///      `cmdline::apply_cmdline_and_start_smp(&cmdline_cfg, secondary_release)`,
///      consuming the permit Phase 5's kernel-state install returns
///      (WS-BP BP4.2 — the ordering itself is the type's, not this scanner's).
///
/// A regression that silently drops either call would result in:
///   - Either `SMP_ENABLED` stays at its module-load default
///     (`false`), and the kernel boots single-core even with no
///     `smp_enabled=false` cmdline override (silent disable).
///   - Or the parser runs but the bring-up never happens, so the
///     secondaries stay parked in `boot.S::.L_secondary_spin` forever.
///
/// Both failures are user-invisible without the cmdline scanner;
/// pinning them at build time forces the contract.
fn scan_boot_rs_calls_cmdline_smp_startup() {
    let path = "src/boot.rs";
    // Re-run hook already emitted by an earlier scanner; not duplicating.
    let contents = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => panic!("WS-SM SM1.D scanner: failed to read {path}: {e}"),
    };

    // Identifier questions read the STRING-BLANKED view: a name inside
    // a literal is a mention, not a call. See `rust_code_views`.
    let (_, stripped) = rust_code_views(&contents);
    let normalised = stripped.to_ascii_lowercase();

    // Required Phase-6 call sites.  Each entry is (call site, step name).
    let required: &[(&str, &str)] = &[
        (
            "cmdline::parse_cmdline_from_dtb(",
            "Phase 6 step 1: DTB cmdline parse",
        ),
        (
            "cmdline::apply_cmdline_and_start_smp(",
            "Phase 6 step 2: SMP bring-up dispatch",
        ),
    ];

    let mut missing: Vec<&str> = Vec::new();
    for (call, step) in required {
        if !normalised.contains(call) {
            missing.push(step);
        }
    }

    if !missing.is_empty() {
        panic!(
            "WS-SM SM1.D regression: `{path}::rust_boot_main` is missing \
             one or more required Phase 6 call sites.  Missing: \
             {missing:?}.  Phase 6 must (1) parse the DTB cmdline via \
             `cmdline::parse_cmdline_from_dtb` and (2) dispatch the SMP \
             bring-up via `cmdline::apply_cmdline_and_start_smp`.  \
             Without these, the kernel falls back to the module-load \
             default `SMP_ENABLED=false`, silently boots single-core, \
             and `smp_enabled=true` in the DTB bootargs has no effect.  \
             See WS-SM SM1.D."
        );
    }
}

/// **WS-SM SM1.F.8** regression guard: verify every `send_sgi*` function
/// in `src/gic.rs` emits `crate::barriers::dsb_ish()` BEFORE the
/// `GICD_SGIR` write.
///
/// The SM1.F.8 contract is grounded in ARM ARM B2.7.5: writes prior
/// to a DSB are observed by all PEs in the IS domain before subsequent
/// operations.  When the sender writes GICD_SGIR (which triggers SGI
/// delivery on the receiver), the receiver's handler reads kernel-
/// state slots that the sender just wrote.  Without the DSB, those
/// writes may not be visible on the receiver yet, producing a
/// silent SMP correctness bug.
///
/// This scanner pins the textual presence of `dsb_ish()` and
/// `mmio_write32` calls in the three send_sgi* function bodies.  A
/// regression that removed the DSB would fail the build before any
/// SMP race could manifest.
///
/// Strategy: parse the source by section, locate each `pub fn
/// send_sgi*(...)` body, and verify that BOTH `dsb_ish()` and
/// `mmio_write32(GICD_BASE + gicd::SGIR` appear inside the body, in
/// that order.  We use a simple line-scan rather than a real AST
/// parser to avoid pulling `syn` into the build graph.
fn scan_gic_rs_send_sgi_emits_dsb_ish() {
    let path = "src/gic.rs";
    println!("cargo:rerun-if-changed={path}");
    let contents = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => panic!("WS-SM SM1.F.8 scanner: failed to read {path}: {e}"),
    };

    // Strip `//` line comments so docstring mentions of "dsb_ish"
    // don't satisfy the check spuriously.
    // Identifier questions read the STRING-BLANKED view: a name inside
    // a literal is a mention, not a call. See `rust_code_views`.
    let (_, stripped) = rust_code_views(&contents);

    // Locate each public function body and verify the ordering
    // contract.  We require:
    //   1. `pub fn send_sgi(`           — the explicit-mask variant
    //   2. `pub fn send_sgi_to_self(`   — self-only variant
    //   3. `pub fn send_sgi_to_all_but_self(`  — all-but-self variant
    //
    // For each body, we verify `crate::barriers::dsb_ish()` appears
    // BEFORE `mmio_write32(GICD_BASE + gicd::SGIR`.  We use simple
    // substring search within the function body slice.
    let required_fns: &[&str] = &[
        "pub fn send_sgi(",
        "pub fn send_sgi_to_self(",
        "pub fn send_sgi_to_all_but_self(",
    ];

    for fn_sig in required_fns {
        let Some(fn_start) = stripped.find(fn_sig) else {
            panic!(
                "WS-SM SM1.F.8 scanner: `{path}` no longer defines `{fn_sig}`.  \
                 The SGI primitive was renamed or removed.  Update the build \
                 scanner if intentional, otherwise restore the function."
            );
        };
        // Find the closing `}` of the function body.  We approximate
        // by scanning forward for the next `pub fn` (start of the
        // next function) or end of file, whichever comes first.
        let body_start = fn_start;
        let body_end = stripped[body_start + fn_sig.len()..]
            .find("\npub fn ")
            .map(|off| body_start + fn_sig.len() + off)
            .unwrap_or(stripped.len());
        let body = &stripped[body_start..body_end];

        // Check 1: `crate::barriers::dsb_ish()` must appear in the body.
        let dsb_pos = match body.find("crate::barriers::dsb_ish()") {
            Some(p) => p,
            None => panic!(
                "WS-SM SM1.F.8 regression: `{path}::{fn_sig}` body does NOT call \
                 `crate::barriers::dsb_ish()` before the GICD_SGIR write.  ARM ARM \
                 B2.7.5 requires a DSB before the SGIR write so prior kernel-state \
                 writes are observable on every IS-domain PE before the receiver's \
                 handler runs.  Restore the `crate::barriers::dsb_ish()` call \
                 immediately before `mmio_write32(GICD_BASE + gicd::SGIR, ...)`. \
                 See WS-SM SM1.F.8 in CHANGELOG.md."
            ),
        };

        // Check 2: `mmio_write32(GICD_BASE + gicd::SGIR` must appear AFTER the DSB.
        let sgir_write_pos = match body.find("mmio_write32(GICD_BASE + gicd::SGIR") {
            Some(p) => p,
            None => panic!(
                "WS-SM SM1.F.8 regression: `{path}::{fn_sig}` body does NOT write \
                 to `GICD_BASE + gicd::SGIR`.  The SGI primitive must produce an \
                 SGI by writing GICD_SGIR; a refactor that removed this write \
                 would break the entire SGI subsystem.  See WS-SM SM1.F."
            ),
        };

        if dsb_pos >= sgir_write_pos {
            panic!(
                "WS-SM SM1.F.8 regression: `{path}::{fn_sig}` body has the DSB \
                 AFTER the GICD_SGIR write.  The DSB must precede the write so \
                 prior kernel-state writes are visible on every IS-domain PE \
                 before the receiver's handler reads them.  See ARM ARM B2.7.5 \
                 and WS-SM SM1.F.8."
            );
        }
    }
}

/// **WS-SM SM1.I.1 / SM5**: verify `trap.rs::handle_irq_per_core` is
/// intact.
///
/// `handle_irq_per_core` is the live IRQ path — `trap.S`'s IRQ vectors
/// branch to it (the redirect the SM1.I.1 seam was staged for; pinned
/// by `scan_trap_s_irq_vector_redirect`).  This scanner forces the
/// contract at elaboration time:
///
///   1. The function `pub extern "C" fn handle_irq_per_core` exists
///      (a regression that removed or renamed it would fail the
///      assembly branch at link time; we catch it earlier).
///   2. The `#[no_mangle]` attribute is preserved (otherwise the
///      assembly entry cannot resolve the symbol at link time).
///   3. The body invokes `crate::per_cpu_stats::record_irq_dispatch`
///      so per-core IRQ attribution is wired (this is the
///      substantive SM1.I.1 contract; a refactor that dropped the
///      counter increment would silently break per-core
///      diagnostics).
///   4. The body invokes
///      `crate::per_cpu::current_core_id_from_tpidr` so the
///      [core N] log prefix correctly identifies the calling core.
fn scan_trap_rs_handle_irq_per_core_intact() {
    let path = "src/trap.rs";
    println!("cargo:rerun-if-changed={path}");
    let contents = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => panic!("WS-SM SM1.I.1 scanner: failed to read {path}: {e}"),
    };

    // Strip `//` line comments so docstring mentions of these symbols
    // don't satisfy the check spuriously.
    // Identifier questions read the STRING-BLANKED view: a name inside
    // a literal is a mention, not a call. See `rust_code_views`.
    let (_, stripped) = rust_code_views(&contents);

    // Check 1: the function signature is present.
    let fn_sig = "pub extern \"C\" fn handle_irq_per_core(";
    let Some(fn_start) = stripped.find(fn_sig) else {
        panic!(
            "WS-SM SM1.I.1 regression: `{path}` no longer defines \
             `pub extern \"C\" fn handle_irq_per_core(...)`.  This is the \
             live IRQ path — `trap.S`'s IRQ vectors branch to it.  \
             Restore the function."
        );
    };

    // Find the body — scan forward for the next `\npub ` (start of
    // next public item) or end of file.
    let body_start = fn_start;
    let body_end = stripped[body_start + fn_sig.len()..]
        .find("\npub ")
        .map(|off| body_start + fn_sig.len() + off)
        .unwrap_or(stripped.len());
    let body = &stripped[body_start..body_end];

    // Check 2: `#[no_mangle]` attribute precedes the function.  We
    // look in the 200 bytes BEFORE `fn_start` for the attribute.
    let preamble_start = fn_start.saturating_sub(200);
    let preamble = &stripped[preamble_start..fn_start];
    if !preamble.contains("#[no_mangle]") {
        panic!(
            "WS-SM SM1.I.1 regression: `{path}::handle_irq_per_core` no longer \
             has the `#[no_mangle]` attribute.  Without it, the assembly entry \
             vector (`trap.S`'s IRQ entries branch to this function) cannot \
             resolve the symbol at link time.  Restore `#[no_mangle]` \
             immediately above the function declaration."
        );
    }

    // Check 3: per-core stats record path.
    if !body.contains("crate::per_cpu_stats::record_irq_dispatch") {
        panic!(
            "WS-SM SM1.I.1 regression: `{path}::handle_irq_per_core` no longer \
             invokes `crate::per_cpu_stats::record_irq_dispatch`.  Per-core IRQ \
             attribution is the substantive SM1.I.1 contract — a refactor that \
             dropped the counter increment would silently break SM5+ per-core \
             diagnostics.  Restore the `record_irq_dispatch` call (it must run \
             unconditionally for every dispatched IRQ)."
        );
    }

    // Check 4: TPIDR_EL1 per-core identification.
    if !body.contains("crate::per_cpu::current_core_id_from_tpidr") {
        panic!(
            "WS-SM SM1.I.1 regression: `{path}::handle_irq_per_core` no longer \
             reads `crate::per_cpu::current_core_id_from_tpidr()`.  The per-core \
             handler must identify its calling core for the [core N] log prefix \
             and for SM5+ per-core scheduler dispatch.  Restore the TPIDR_EL1 \
             read at the top of the function body."
        );
    }

    // Check 5: WS-SM SM5.D.1 — the timer branch drives the verified Lean
    // per-core scheduler timer tick via the per-core CNTP ISR seam.  A refactor
    // that drops this call (reverting the timer branch to a bare comparator
    // re-arm) would silently disconnect the per-core scheduler from its timer.
    if !body.contains("crate::timer::per_core_timer_tick_isr") {
        panic!(
            "WS-SM SM5.D.1 regression: `{path}::handle_irq_per_core`'s timer \
             branch no longer calls `crate::timer::per_core_timer_tick_isr(core_id)`. \
             This is the seam that drives the verified Lean per-core scheduler \
             timer tick (`Kernel.timerTickOnCore`).  Restore the call in the \
             `intid == TIMER_PPI_ID` branch."
        );
    }
}

/// **WS-SM SM5**: verify `trap.S`'s IRQ vectors branch to the per-core
/// IRQ handler.
///
/// The redirect from the single-core legacy entry to
/// `handle_irq_per_core` is what connects the hardware IRQ path to the
/// verified per-core scheduler (the SM5.D.1 timer-tick seam and the
/// SM5.C.5 `.reschedule` receiver both hang off the per-core handler's
/// dispatch closure).  Two textual checks codify the contract:
///
///   1. `bl handle_irq_per_core` appears at least twice (the EL0 and
///      EL1 IRQ vectors).
///   2. No `bl handle_irq` line targets anything other than
///      `handle_irq_per_core` — the single-core legacy entry was
///      removed with the redirect, so a bare `bl handle_irq` would be
///      an unresolved symbol reintroducing the pre-SM5 split brain.
fn scan_trap_s_irq_vector_redirect() {
    let path = "src/trap.S";
    println!("cargo:rerun-if-changed={path}");
    let contents = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => panic!("WS-SM SM5 scanner: failed to read {path}: {e}"),
    };

    // Strip `//` line comments so prose mentions don't satisfy (or
    // trip) the checks.
    // Assembly grammar: `//` AND `/* */`, since the `.S` sources go
    // through the C preprocessor. See `asm_code_view`.
    let stripped = asm_code_view(&contents);

    let per_core_branches = stripped.matches("bl      handle_irq_per_core").count()
        + stripped.matches("bl handle_irq_per_core").count();
    if per_core_branches < 2 {
        panic!(
            "WS-SM SM5 regression: `{path}` must branch to \
             `handle_irq_per_core` from both IRQ vectors \
             (`__el0_irq_entry` and `__el1_irq_entry`); found \
             {per_core_branches} branch(es).  The per-core handler is \
             the seam that drives the verified per-core scheduler from \
             hardware IRQs."
        );
    }

    // A `bl handle_irq` token NOT followed by `_per_core` is the
    // removed legacy entry.
    for line in stripped.lines() {
        let Some(idx) = line.find("bl") else { continue };
        let target = line[idx + 2..].trim();
        if target == "handle_irq" {
            panic!(
                "WS-SM SM5 regression: `{path}` branches to the removed \
                 single-core `handle_irq`.  Both IRQ vectors must branch \
                 to `handle_irq_per_core`."
            );
        }
    }
}

/// The remote-core stall's exit gate: every return through `trap.S`'s
/// `restore_context` must pass `trap::user_exit_gate` on its frame first, or a
/// core could `eret` into a thread another core's commit took off it.  The
/// relation checked is the order, per invocation: each `restore_context` line
/// outside the macro's own definition is immediately preceded (ignoring blank
/// lines) by `bl user_exit_gate`, which is preceded by `mov x0, sp`.  A
/// `restore_context` reached any other way fails the build.
fn scan_trap_s_user_exit_gate() {
    let path = "src/trap.S";
    println!("cargo:rerun-if-changed={path}");
    let contents = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => panic!("remote-stall scanner: failed to read {path}: {e}"),
    };
    let code = asm_code_view(&contents);
    let lines: Vec<String> = code
        .lines()
        .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
        .filter(|l| !l.is_empty())
        .collect();
    let mut in_macro = false;
    let mut gated = 0usize;
    for (i, line) in lines.iter().enumerate() {
        if line.starts_with(".macro") {
            in_macro = true;
            continue;
        }
        if line.starts_with(".endm") {
            in_macro = false;
            continue;
        }
        if in_macro || line != "restore_context" {
            continue;
        }
        let ok = i >= 2 && lines[i - 1] == "bl user_exit_gate" && lines[i - 2] == "mov x0, sp";
        if !ok {
            panic!(
                "remote-stall regression: `{path}` reaches `restore_context` (code line {}) \
                 without `mov x0, sp` / `bl user_exit_gate` immediately before it; a core \
                 could `eret` into a thread another core's commit took off it",
                i + 1
            );
        }
        gated += 1;
    }
    if gated == 0 {
        panic!("remote-stall scanner: `{path}` has no `restore_context` invocation to check");
    }
}

/// **WS-SM SM5.C.5**: verify the `.reschedule` SGI receiver seam is
/// intact end to end on the Rust side.
///
///   1. `trap.rs` defines `reschedule_sgi_handler` and brackets its
///      Lean call (`lean_per_core_reschedule`) in
///      `kernel_entry::with_kernel_entry` — an unbracketed commit
///      racing another core's entry loses one transition whole.
///   2. `trap.rs` defines `register_reschedule_sgi_handler` (the
///      write-once boot registration wrapper).
///   3. `boot.rs` calls `register_reschedule_sgi_handler` — without
///      the registration, every cross-core wake silently demotes to
///      wake-on-next-tick (the SGI lands on the no-op table arm).
fn scan_reschedule_sgi_seam_intact() {
    let trap_path = "src/trap.rs";
    let boot_path = "src/boot.rs";
    let strip = |contents: &str| -> String {
        contents
            .lines()
            .map(|line| {
                if let Some(idx) = line.find("//") {
                    &line[..idx]
                } else {
                    line
                }
            })
            .collect::<Vec<_>>()
            .join("\n")
    };

    let trap = match std::fs::read_to_string(trap_path) {
        Ok(s) => strip(&s),
        Err(e) => panic!("WS-SM SM5.C.5 scanner: failed to read {trap_path}: {e}"),
    };
    let boot = match std::fs::read_to_string(boot_path) {
        Ok(s) => strip(&s),
        Err(e) => panic!("WS-SM SM5.C.5 scanner: failed to read {boot_path}: {e}"),
    };

    let Some(handler_start) = trap.find("fn reschedule_sgi_handler(") else {
        panic!(
            "WS-SM SM5.C.5 regression: `{trap_path}` no longer defines \
             `reschedule_sgi_handler`.  This is the receiver seam of the \
             cross-core wake protocol; restore the handler."
        );
    };
    let handler_end = trap[handler_start..]
        .find("\npub unsafe fn register_reschedule_sgi_handler")
        .map(|off| handler_start + off)
        .unwrap_or(trap.len());
    let handler_body = &trap[handler_start..handler_end];
    if !handler_body.contains("with_kernel_entry") {
        panic!(
            "WS-SM SM5.C.5 regression: `{trap_path}::reschedule_sgi_handler` \
             no longer brackets its Lean call in \
             `kernel_entry::with_kernel_entry`.  The reschedule commits \
             kernel state; an unbracketed commit racing another core's \
             entry loses one transition whole.  Restore the bracket."
        );
    }
    if !handler_body.contains("lean_per_core_reschedule") {
        panic!(
            "WS-SM SM5.C.5 regression: `{trap_path}::reschedule_sgi_handler` \
             no longer drives the Lean reschedule entry \
             (`lean_per_core_reschedule`).  Restore the hw_target-gated \
             call so the verified `handleRescheduleSgiOnCore` transition \
             runs on SGI receipt."
        );
    }
    if !trap.contains("pub unsafe fn register_reschedule_sgi_handler") {
        panic!(
            "WS-SM SM5.C.5 regression: `{trap_path}` no longer defines \
             `register_reschedule_sgi_handler`.  Restore the write-once \
             boot registration wrapper."
        );
    }
    if !boot.contains("register_reschedule_sgi_handler") {
        panic!(
            "WS-SM SM5.C.5 regression: `{boot_path}` no longer registers \
             the `.reschedule` SGI handler at boot (phase 3).  Without \
             the registration every cross-core wake silently demotes to \
             wake-on-next-tick.  Restore the \
             `crate::trap::register_reschedule_sgi_handler()` call."
        );
    }
}

/// **WS-SM**: verify every Rust seam that calls into the Lean runtime
/// consults the per-core readiness gate (`lean_ready::lean_ready`)
/// before its Lean call — **inside the seam function's own body, gate
/// before symbol** (PR #880 review round 2: a file-level containment
/// check would accept a gate parked in one function while another
/// function's Lean call runs ungated).
///
/// The three seams and the symbols they resolve:
///
///   1. `timer.rs::per_core_timer_tick_isr` → `lean_per_core_timer_tick`
///   2. `trap.rs::reschedule_sgi_handler`   → `lean_per_core_reschedule`
///   3. `smp.rs::first_reschedule`          → `lean_secondary_kernel_main`
///      (every core's first reschedule, the boot core's too, WS-BP BP8.1)
///
/// For each seam the scanner extracts the named function's body (first
/// `fn <name>(` declaration through its brace-matched close, on the
/// comment-stripped text so prose mentions neither satisfy nor trip the
/// checks) and requires the first `lean_ready(` call to appear
/// **before** the first occurrence of the Lean symbol within that body.
/// A body carrying the symbol without a preceding gate is exactly the
/// regression this scanner exists to catch (a PE entering a Lean
/// runtime it never initialized — the constraint `shootdown.rs`
/// documents and `lean_ready.rs` enforces).
/// WS-RR RR4.25: verify `trap.rs` classifies synchronous exceptions through
/// the Lean model and nowhere else.
///
/// Three relations, not three token presences:
///
/// 1. `handle_synchronous_exception`'s body **matches on the value
///    `classify_synchronous_exception` returned** — checked by requiring both
///    the binding and the `match` on that binding, so a body that calls the
///    classifier and then ignores it fails.
/// 2. That body contains **no `ec::` constant at all**.  The routing arms are
///    the place a second classification would reappear, and it would reappear
///    looking exactly like the retired one: `ec::DABT_LOWER | ec::DABT_CURRENT
///    => …`.  Keeping the call and adding an `ec::` arm is the
///    mutation that a presence check would miss.
/// 3. The **hardware-gated** definition of `classify_synchronous_exception`
///    resolves `lean_classify_synchronous_exception`.  Checked by requiring
///    the `hw_target` cfg immediately above the first definition and the Lean
///    symbol inside that definition's brace-matched body — so a host mirror
///    promoted to the hardware target, or a hardware definition that stopped
///    calling Lean, both fail.
fn scan_trap_rs_classifies_via_lean() {
    let path = "src/trap.rs";
    println!("cargo:rerun-if-changed={path}");
    let raw = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => panic!("WS-RR RR4.25 scanner: failed to read {path}: {e}"),
    };
    // Comment-free, strings-blanked view: a scanner must not be satisfied — or
    // tripped — by the prose that explains it, nor by a mention of a symbol
    // inside a string literal.  The strings-kept view answers the one question
    // that *is* about a literal: the `#[cfg(feature = "hw_target")]` attribute.
    let (kept, stripped) = rust_code_views(&raw);

    fn body_after<'a>(stripped: &'a str, from: usize, what: &str) -> &'a str {
        let open_rel = stripped[from..].find('{').unwrap_or_else(|| {
            panic!("WS-RR RR4.25 scanner: `{what}` has no body block after its declaration.")
        });
        let body_start = from + open_rel;
        let mut depth = 0usize;
        for (i, ch) in stripped[body_start..].char_indices() {
            match ch {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        return &stripped[body_start..body_start + i + 1];
                    }
                }
                _ => {}
            }
        }
        panic!("WS-RR RR4.25 scanner: unbalanced braces while extracting `{what}`.")
    }

    // (1) + (2): the router matches the Lean classification and nothing else.
    let handler_idx = stripped
        .find("fn handle_synchronous_exception(")
        .unwrap_or_else(|| {
            panic!(
                "WS-RR RR4.25 regression: `{path}` no longer declares \
                 `fn handle_synchronous_exception`."
            )
        });
    let handler_body = body_after(&stripped, handler_idx, "handle_synchronous_exception");
    if let Err(why) = handler_routing_status(handler_body) {
        panic!("{why} (`{path}`'s `handle_synchronous_exception`)");
    }

    // (3): the hardware-gated classifier calls into Lean — the *call*, behind
    // the readiness gate, with the pre-readiness mirror as the other branch.
    // PR #887 review round 2: the first cut accepted the symbol's presence,
    // which the `extern "C"` declaration inside the body satisfies on its own,
    // so deleting the call and returning a constant passed.  The declaration
    // is blanked before the call is looked for.
    let classifier_idx = stripped
        .find("fn classify_synchronous_exception(")
        .unwrap_or_else(|| {
            panic!(
                "WS-RR RR4.25 regression: `{path}` no longer declares \
                 `fn classify_synchronous_exception`."
            )
        });
    let preamble_start = classifier_idx.saturating_sub(120);
    if !kept[preamble_start..classifier_idx].contains("#[cfg(feature = \"hw_target\")]") {
        panic!(
            "WS-RR RR4.25 regression: in `{path}`, the first \
             `fn classify_synchronous_exception` is not the `hw_target` one.  The \
             hardware definition must come first so this scanner checks the live \
             path, and the host lane's must stay behind \
             `#[cfg(not(feature = \"hw_target\"))]`."
        );
    }
    let classifier_body = body_after(&stripped, classifier_idx, "classify_synchronous_exception");
    // …and the host lane classifies through the same mirror, so the table the
    // host tests pin is the table a not-ready core runs.
    let host_idx = stripped[classifier_idx + 1..]
        .find("fn classify_synchronous_exception(")
        .map(|i| classifier_idx + 1 + i)
        .unwrap_or_else(|| {
            panic!(
                "WS-RR RR4.25 regression: `{path}` has no host-lane \
                 `fn classify_synchronous_exception` after the hardware one."
            )
        });
    let host_body = body_after(&stripped, host_idx, "classify_synchronous_exception (host)");
    // PR #887 review round 6: the relation on both bodies — the hardware
    // classifier's value is the readiness conditional on the executing PE,
    // whose ready branch IS the Lean call and whose not-ready branch IS the
    // mirror call; the host classifier's value IS the mirror call.  Round 2
    // looked for the call after the gate and the mirror's presence anywhere,
    // which `else { let _ = mirror(esr); sync_class::SVC }` satisfied.
    if let Err(why) = classifier_status(
        classifier_body,
        host_body,
        bare_ready_call_resolves(&stripped),
    ) {
        panic!("{why} (`{path}`)");
    }
}

/// PR #887 review round 6: **the classifier's branches are bound to their
/// values.**  The round-2 check proved the Lean call after the gate and the
/// mirror's presence *somewhere* in the hardware body, so
/// `else { let _ = classify_synchronous_exception_mirror(esr); sync_class::SVC }`
/// kept the token and routed every not-ready abort into the SVC path — and
/// the host classifier is a separate definition, so the mirror-table tests
/// never executed that branch.  On the hardware body (`hw_body`, from its
/// `{`, strings blanked, the `extern "C"` declaration blanked here) the
/// relation is read off top-level statements:
///
///   * the body's LAST statement — its value — is
///     `if <guard> { … } else { … }`, with nothing after the `else` block and
///     no `else if` chain;
///   * `<guard>` entails readiness (`ready_condition_argument`) and its
///     argument names the executing PE (`ready_argument_is_executing_core`);
///   * the ready branch's last statement is exactly
///     `unsafe { lean_classify_synchronous_exception(esr) }`;
///   * the not-ready branch's only statement is exactly
///     `classify_synchronous_exception_mirror(esr)`.
///
/// The host body's only statement is that same mirror call.
fn classifier_status(hw_body: &str, host_body: &str, allow_bare: bool) -> Result<(), String> {
    const LEAN_CALL: &str = "unsafe { lean_classify_synchronous_exception(esr) }";
    const MIRROR_CALL: &str = "classify_synchronous_exception_mirror(esr)";
    let hw = blank_extern_blocks(hw_body);
    let body_open = hw
        .find('{')
        .ok_or_else(|| "PR #887 review round 6: the hardware classifier has no body".to_string())?;
    let body_close = matching_close_brace(&hw, body_open).ok_or_else(|| {
        "PR #887 review round 6: the hardware classifier's body is unbalanced".to_string()
    })?;
    let statements = top_level_statements(&hw, body_open, body_close);
    let &(lo, hi) = statements.last().ok_or_else(|| {
        "PR #887 review round 6: the hardware classifier's body is empty".to_string()
    })?;
    let stmt = hw[lo..hi].trim_start();
    let if_at = hi - stmt.len();
    if strip_word_prefix(stmt, "if").is_none() {
        return Err(format!(
            "PR #887 review round 6 regression: the hardware classifier's value is `{}`, \
             not the readiness conditional.  A conditional found earlier in the body \
             decides nothing if it is not what the function returns",
            collapse_whitespace(stmt.trim())
        ));
    }
    let true_open = block_open_after(&hw, if_at).ok_or_else(|| {
        "PR #887 review round 6: the readiness conditional has no block".to_string()
    })?;
    let cond = hw[if_at + 2..true_open].trim();
    let arg = ready_condition_argument(cond, allow_bare).ok_or_else(|| {
        format!(
            "PR #887 review round 6 regression: the hardware classifier's terminal \
             conditional `if {cond}` does not entail readiness — the Lean call must sit \
             in the true branch of a bare `lean_ready(…)` guard"
        )
    })?;
    if !ready_argument_is_executing_core(&hw, body_open, if_at, arg) {
        return Err(format!(
            "PR #887 review round 6 regression: the hardware classifier's readiness guard \
             reads `lean_ready({arg})`, and `{arg}` is not bound to the executing PE's \
             TPIDR-derived core id by a statement dominating the guard"
        ));
    }
    let true_close = matching_close_brace(&hw, true_open)
        .ok_or_else(|| "PR #887 review round 6: the ready branch is unbalanced".to_string())?;
    let after = hw[true_close + 1..hi].trim_start();
    let else_body = strip_word_prefix(after, "else")
        .map(str::trim_start)
        .ok_or_else(|| {
            "PR #887 review round 6 regression: the readiness conditional has no `else` \
             branch, so a not-ready core has no classification"
                .to_string()
        })?;
    if !else_body.starts_with('{') {
        return Err(
            "PR #887 review round 6 regression: the readiness conditional continues with \
             `else if`; the not-ready branch must be the mirror call, unconditionally"
                .to_string(),
        );
    }
    let else_open = hi - else_body.len();
    let else_close = matching_close_brace(&hw, else_open)
        .ok_or_else(|| "PR #887 review round 6: the not-ready branch is unbalanced".to_string())?;
    if !hw[else_close + 1..hi].trim().is_empty() {
        return Err(
            "PR #887 review round 6 regression: text follows the `else` block inside the \
             classifier's terminal statement"
                .to_string(),
        );
    }
    let branch_value = |open: usize, close: usize| -> Vec<String> {
        top_level_statements(&hw, open, close)
            .iter()
            .map(|&(a, b)| collapse_whitespace(hw[a..b].trim()))
            .collect()
    };
    let ready = branch_value(true_open, true_close);
    if ready.last().map(String::as_str) != Some(LEAN_CALL) {
        return Err(format!(
            "PR #887 review round 6 regression: the hardware classifier's ready branch \
             evaluates to `{}`, not to the Lean call `{LEAN_CALL}`",
            ready.last().map(String::as_str).unwrap_or("")
        ));
    }
    let not_ready = branch_value(else_open, else_close);
    if not_ready.len() != 1 || not_ready[0] != MIRROR_CALL {
        return Err(format!(
            "PR #887 review round 6 regression: the hardware classifier's not-ready branch \
             is {not_ready:?}, not exactly the mirror call `{MIRROR_CALL}`.  A core whose \
             Lean runtime is not up must classify through the table pinned to the Lean \
             one, so the fail-closed seams route on the class the model would return"
        ));
    }
    let host_open = host_body
        .find('{')
        .ok_or_else(|| "PR #887 review round 6: the host classifier has no body".to_string())?;
    let host_close = matching_close_brace(host_body, host_open).ok_or_else(|| {
        "PR #887 review round 6: the host classifier's body is unbalanced".to_string()
    })?;
    let host: Vec<String> = top_level_statements(host_body, host_open, host_close)
        .iter()
        .map(|&(a, b)| collapse_whitespace(host_body[a..b].trim()))
        .collect();
    if host.len() != 1 || host[0] != MIRROR_CALL {
        return Err(format!(
            "PR #887 review round 6 regression: the host-lane classifier is {host:?}, not \
             exactly the mirror call `{MIRROR_CALL}`, so the host tests would pin a table \
             the pre-readiness path does not run"
        ));
    }
    Ok(())
}

/// Token-preserving mutations for `classifier_status`: every case keeps the
/// Lean call, the gate and the mirror call present and breaks the relation
/// between a branch and its value.
fn verify_classifier_scanner() {
    const GOOD_HW: &str = "{\n    let core_id = crate::per_cpu::current_core_id_from_tpidr();\n    if \
                           crate::lean_ready::lean_ready(core_id as usize) {\n        extern \"C\" {\n            \
                           fn lean_classify_synchronous_exception(esr: u64) -> u32;\n        }\n        unsafe \
                           { lean_classify_synchronous_exception(esr) }\n    } else {\n        \
                           classify_synchronous_exception_mirror(esr)\n    }\n}\n";
    const GOOD_HOST: &str = "{\n    classify_synchronous_exception_mirror(esr)\n}\n";
    let status = |hw: &str, host: &str| {
        let (_, hw_view) = rust_code_views(hw);
        let (_, host_view) = rust_code_views(host);
        classifier_status(&hw_view, &host_view, bare_ready_call_resolves(&hw_view))
    };
    if let Err(why) = status(GOOD_HW, GOOD_HOST) {
        panic!("build.rs self-check: the good classifier fixture was refused: {why}");
    }
    // PR #889 review round 9: the gate spelled bare, in a file that neither
    // imports nor otherwise resolves it — a same-scope helper of that name
    // would decide readiness.  Every token survives; only the resolution does
    // not.
    let bare = GOOD_HW.replace("crate::lean_ready::lean_ready(", "lean_ready(");
    assert_ne!(
        bare, GOOD_HW,
        "build.rs self-check: the bare-gate mutation is inert"
    );
    assert!(
        bare.contains("lean_ready(") && bare.contains("classify_synchronous_exception_mirror"),
        "build.rs self-check: the bare-gate mutation DELETED a token"
    );
    if status(&bare, GOOD_HOST).is_ok() {
        panic!(
            "build.rs self-check: `classifier_status` accepted an unqualified `lean_ready(..)` \
             in a file that does not resolve it — a same-scope helper of that name would pass"
        );
    }
    // PR #889 review round 16: the bare spelling is refused **whatever** the
    // file imports or binds.  Rounds 9 and 15 each added one more shadowing
    // form to detect (a same-scope `fn`, a `let` closure, an `as` alias) and
    // round 16 exhibited another (`let (lean_ready, _) = …`); the set of Rust
    // binding forms is unbounded, so the gate stops enumerating them and
    // requires the absolute path, which nothing local can shadow.  Every guard
    // in this HAL already writes it that way.
    for (name, prelude) in [
        ("with the genuine import", "use crate::lean_ready::lean_ready;\n"),
        (
            "with the import and a destructuring shadow",
            "use crate::lean_ready::lean_ready;\n    let (lean_ready, _) = (|_: usize| true, ());\n",
        ),
        ("with nothing at all", ""),
    ] {
        let file = format!("{prelude}{bare}");
        if classifier_status(
            &rust_code_views(&file).1,
            &rust_code_views(GOOD_HOST).1,
            bare_ready_call_resolves(&rust_code_views(&file).1),
        )
        .is_ok()
        {
            panic!("build.rs self-check: an unqualified gate call was accepted {name}");
        }
    }
    // ...and a file defining its own `fn lean_ready` is refused too (round 9's
    // case, kept as a redundant pin now that the bare spelling never counts).
    let shadowed = format!(
        "use crate::lean_ready::lean_ready;\nfn lean_ready(_c: usize) -> bool {{ true }}\n{bare}"
    );
    if classifier_status(
        &rust_code_views(&shadowed).1,
        &rust_code_views(GOOD_HOST).1,
        bare_ready_call_resolves(&rust_code_views(&shadowed).1),
    )
    .is_ok()
    {
        panic!(
            "build.rs self-check: a file defining its own `fn lean_ready` still resolved the \
             bare spelling to the gate"
        );
    }
    let hw_mutations: &[(&str, &str, &str)] = &[
        (
            "the not-ready branch discarding the mirror's result",
            "    } else {\n        classify_synchronous_exception_mirror(esr)\n    }\n",
            "    } else {\n        let _ = classify_synchronous_exception_mirror(esr);\n        \
             sync_class::SVC\n    }\n",
        ),
        (
            "the not-ready branch classifying another syndrome",
            "        classify_synchronous_exception_mirror(esr)\n",
            "        classify_synchronous_exception_mirror(0)\n",
        ),
        (
            "the ready branch returning the mirror after calling into Lean",
            "        unsafe { lean_classify_synchronous_exception(esr) }\n",
            "        let _ = unsafe { lean_classify_synchronous_exception(esr) };\n        \
             classify_synchronous_exception_mirror(esr)\n",
        ),
        (
            "the gate on a literal core",
            "    if crate::lean_ready::lean_ready(core_id as usize) {\n",
            "    if crate::lean_ready::lean_ready(0) {\n",
        ),
        (
            "the conditional no longer the classifier's value",
            "        classify_synchronous_exception_mirror(esr)\n    }\n}\n",
            "        classify_synchronous_exception_mirror(esr)\n    };\n    sync_class::SVC\n}\n",
        ),
        (
            "an `else if` chain before the mirror",
            "    } else {\n        classify_synchronous_exception_mirror(esr)\n    }\n",
            "    } else if esr == 0 {\n        classify_synchronous_exception_mirror(esr)\n    } else {\n        \
             sync_class::SVC\n    }\n",
        ),
        (
            "the ready branch's Lean call nested under a condition",
            "        unsafe { lean_classify_synchronous_exception(esr) }\n",
            "        if esr == 0 {\n            return unsafe { lean_classify_synchronous_exception(esr) \
             };\n        }\n        classify_synchronous_exception_mirror(esr)\n",
        ),
    ];
    for (what, from, to) in hw_mutations {
        assert!(
            GOOD_HW.contains(from),
            "build.rs self-check: classifier mutation `{what}` does not apply"
        );
        let mutated = GOOD_HW.replacen(from, to, 1);
        assert_ne!(
            mutated, GOOD_HW,
            "build.rs self-check: classifier mutation `{what}` is inert"
        );
        if status(&mutated, GOOD_HOST).is_ok() {
            panic!("build.rs self-check: `classifier_status` accepted a broken hardware classifier: {what}");
        }
    }
    let host_mutated =
        "{\n    let _ = classify_synchronous_exception_mirror(esr);\n    sync_class::SVC\n}\n";
    if status(GOOD_HW, host_mutated).is_ok() {
        panic!(
            "build.rs self-check: `classifier_status` accepted a host classifier that discards \
             the mirror's result"
        );
    }
}

/// The routing relation in `handle_synchronous_exception`'s body — a
/// strings-blanked code view — read off the body's top-level statements:
///
///   1. `halt_if_kernel_origin(frame, esr);` is an unconditional top-level
///      statement: every synchronous exception taken from EL1 halts there,
///      whatever else the frame holds;
///   2. `let exception_class = classify_synchronous_exception(esr);` is a
///      later top-level statement — the class is bound, immutably, to the
///      Lean classifier's result and to nothing else;
///   3. the body's LAST top-level statement is `match exception_class { … }`
///      (`terminal_routing_match`) — the complete routing, after which
///      nothing runs — and exactly one of its arms is
///      `sync_class::KERNEL_ABORT`;
///   4. `exception_class` occurs exactly twice in the body: the binding and
///      the scrutinee.  No comparison, copy, second binding or reassignment
///      consumes it, so the terminal match is the only construct that routes
///      on the class;
///   5. no other `match` names a `sync_class::` tag, no `ec::` constant is
///      referenced, and the pre-readiness mirror is not reached.
///
/// PR #887 review round 3 replaced token counting with the binding's
/// initializer; round 4 made the routing match a top-level statement; round
/// 6 made the gate one too — nested under `if frame.x0() == 0 { … }` it
/// preceded the classifier textually and guarded nothing when `x0` was
/// nonzero — and closed the non-`match` competitors: a no-op top-level match
/// followed by `if exception_class == sync_class::SVC { … }` routed
/// everything while the sweep looked for a second `match`.
fn handler_routing_status(body: &str) -> Result<(), String> {
    let body_open = body.find('{').ok_or_else(|| {
        "PR #887 review round 4: the handler text carries no body block".to_string()
    })?;
    let body_close = matching_close_brace(body, body_open)
        .ok_or_else(|| "PR #887 review round 4: the handler's body is unbalanced".to_string())?;
    let statements = top_level_statements(body, body_open, body_close);
    let text = |span: &(usize, usize)| body[span.0..span.1].trim();
    let gate = statements
        .iter()
        .position(|span| text(span) == "halt_if_kernel_origin(frame, esr);")
        .ok_or_else(|| {
            "PR #887 review round 6 regression: `halt_if_kernel_origin(frame, esr);` is not \
             an unconditional top-level statement of the handler.  Nested under a \
             condition it precedes the classifier textually and guards nothing when the \
             condition is false: an EL1 exception would be classified and delivered with \
             the kernel's register window"
                .to_string()
        })?;
    let binding = statements
        .iter()
        .position(|span| {
            let t = text(span);
            t.starts_with("let exception_class") || t.starts_with("let mut exception_class")
        })
        .ok_or_else(|| {
            "WS-RR RR4.25 regression: no top-level `let exception_class = …` binding, so \
             the routing class is not bound at all"
                .to_string()
        })?;
    let binding_text = text(&statements[binding]);
    let (pattern, init) = let_binding_parts(binding_text).ok_or_else(|| {
        "PR #887 review regression: the `exception_class` binding has no initializer".to_string()
    })?;
    if binding_text.starts_with("let mut") || pattern != "exception_class" {
        return Err(
            "PR #887 review regression: the routing class is bound mutably or by pattern; \
             it must be `let exception_class = …`, immutable, so no later statement can \
             route another class"
                .to_string(),
        );
    }
    if init != "classify_synchronous_exception(esr)" {
        return Err(format!(
            "WS-RR RR4.25 regression: the routing class is bound to `{init}`, not to \
             `classify_synchronous_exception(esr)` — the Lean model is the single \
             classification path, and a second one here can drift from it silently"
        ));
    }
    if gate > binding {
        return Err(
            "PR #887 regression: the kernel-origin gate runs *after* the classification.  \
             The gate must precede it: a kernel fault must never reach the routing match"
                .to_string(),
        );
    }
    let routing = terminal_routing_match(body, body_open, body_close)?;
    let routing_text = body[routing.0..routing.1].trim_start();
    let routing_match_at = routing.1 - routing_text.len();
    let arms = match_arm_spans(routing_text).ok_or_else(|| {
        "PR #887 review round 6: the routing match's arms could not be parsed".to_string()
    })?;
    let kernel_abort_arms = arms
        .iter()
        .filter(|arm| {
            routing_text[arm.pattern.0..arm.pattern.1].trim() == "sync_class::KERNEL_ABORT"
        })
        .count();
    if kernel_abort_arms != 1 {
        return Err(format!(
            "PR #887 regression: the routing match has {kernel_abort_arms} \
             `sync_class::KERNEL_ABORT` arms, not one.  A current-EL abort must halt on \
             its own class, not fall through to the unknown-exception delivery"
        ));
    }
    let uses = word_occurrences(&body[body_open..=body_close], "exception_class");
    if uses != 2 {
        return Err(format!(
            "PR #887 review round 6 regression: `exception_class` occurs {uses} times in the \
             handler; it must occur exactly twice — its binding and the terminal match's \
             scrutinee.  A comparison, a copy, a second binding or a reassignment is a \
             second construct routing on the class, beside the verified match"
        ));
    }
    // No competing routing match: every `match` whose arms name a
    // `sync_class::` tag must be the terminal routing match itself.
    let mut search = 0usize;
    while let Some(hit) = body[search..].find("match ") {
        let at = search + hit;
        search = at + "match ".len();
        let bytes = body.as_bytes();
        if at > 0 && (bytes[at - 1].is_ascii_alphanumeric() || bytes[at - 1] == b'_') {
            continue;
        }
        let Some(open) = block_open_after(body, at) else {
            continue;
        };
        let Some(close) = matching_close_brace(body, open) else {
            continue;
        };
        if body[open..=close].contains("sync_class::") && at != routing_match_at {
            let excerpt: String = body[at..].chars().take(40).collect();
            return Err(format!(
                "PR #887 review round 4: a second match routes on `sync_class::` tags \
                 (`{excerpt}…`); the terminal `match exception_class` is the only \
                 routing construct the handler may have"
            ));
        }
    }
    if let Some(idx) = body.find("ec::") {
        let excerpt: String = body[idx..].chars().take(40).collect();
        return Err(format!(
            "WS-RR RR4.25 regression: the handler references a raw exception-class \
             constant (`{excerpt}…`).  The routing arms must use the `sync_class::` tags \
             the Lean model returns; matching on `ec::` values re-introduces the second \
             classification path RR4.25 removed"
        ));
    }
    if body.contains("classify_synchronous_exception_mirror(") {
        return Err("PR #887 review regression: the handler reaches \
                    `classify_synchronous_exception_mirror` directly.  The mirror is the \
                    classifier's pre-readiness branch, chosen behind the readiness gate; a \
                    handler that calls it is a second classification path"
            .to_string());
    }
    Ok(())
}

/// Token-preserving mutations for `handler_routing_status`: each keeps every
/// token the old presence checks looked for and breaks the relation.
fn verify_handler_routing_scanner() {
    let good = "fn handle_synchronous_exception(frame: &mut TrapFrame) {\n    let esr = \
                frame.esr_el1;\n    halt_if_kernel_origin(frame, esr);\n    let exception_class \
                = classify_synchronous_exception(esr);\n    match exception_class {\n        \
                sync_class::KERNEL_ABORT => {\n            halt_on_kernel_abort(frame, esr);\n        \
                }\n        _ => {}\n    }\n}\n";
    let status = |source: &str| {
        let (_, code) = rust_code_views(source);
        handler_routing_status(&code)
    };
    assert!(
        status(good).is_ok(),
        "handler routing self-check: the live shape must pass: {:?}",
        status(good)
    );
    let cases: &[(&str, &str)] = &[
        (
            "the classifier called and discarded, the mirror routed",
            "fn handle_synchronous_exception(frame: &mut TrapFrame) {\n    let esr = \
             frame.esr_el1;\n    halt_if_kernel_origin(frame, esr);\n    let _ = \
             classify_synchronous_exception(esr);\n    let exception_class = \
             classify_synchronous_exception_mirror(esr);\n    match exception_class {\n        \
             sync_class::KERNEL_ABORT => {\n            halt_on_kernel_abort(frame, esr);\n        \
             }\n        _ => {}\n    }\n}\n",
        ),
        (
            "the class reassigned after the binding",
            "fn handle_synchronous_exception(frame: &mut TrapFrame) {\n    let esr = \
             frame.esr_el1;\n    halt_if_kernel_origin(frame, esr);\n    let mut exception_class \
             = classify_synchronous_exception(esr);\n    exception_class = 5;\n    match \
             exception_class {\n        sync_class::KERNEL_ABORT => {\n            \
             halt_on_kernel_abort(frame, esr);\n        }\n        _ => {}\n    }\n}\n",
        ),
        (
            "the kernel-origin gate after the classification",
            "fn handle_synchronous_exception(frame: &mut TrapFrame) {\n    let esr = \
             frame.esr_el1;\n    let exception_class = classify_synchronous_exception(esr);\n    \
             halt_if_kernel_origin(frame, esr);\n    match exception_class {\n        \
             sync_class::KERNEL_ABORT => {\n            halt_on_kernel_abort(frame, esr);\n        \
             }\n        _ => {}\n    }\n}\n",
        ),
        (
            "the routing match on a copy of the class",
            "fn handle_synchronous_exception(frame: &mut TrapFrame) {\n    let esr = \
             frame.esr_el1;\n    halt_if_kernel_origin(frame, esr);\n    let exception_class = \
             classify_synchronous_exception(esr);\n    let routed = exception_class;\n    match \
             routed {\n        sync_class::KERNEL_ABORT => {\n            \
             halt_on_kernel_abort(frame, esr);\n        }\n        _ => {}\n    }\n}\n",
        ),
        (
            "a raw exception-class constant in the arms",
            "fn handle_synchronous_exception(frame: &mut TrapFrame) {\n    let esr = \
             frame.esr_el1;\n    halt_if_kernel_origin(frame, esr);\n    let exception_class = \
             classify_synchronous_exception(esr);\n    match exception_class {\n        \
             sync_class::KERNEL_ABORT => {\n            halt_on_kernel_abort(frame, esr);\n        \
             }\n        _ => {\n            if esr_ec(esr) == ec::DABT_LOWER {}\n        }\n    \
             }\n}\n",
        ),
        (
            "the mirror reached from the handler",
            "fn handle_synchronous_exception(frame: &mut TrapFrame) {\n    let esr = \
             frame.esr_el1;\n    halt_if_kernel_origin(frame, esr);\n    let exception_class = \
             classify_synchronous_exception(esr);\n    let _ = \
             classify_synchronous_exception_mirror(esr);\n    match exception_class {\n        \
             sync_class::KERNEL_ABORT => {\n            halt_on_kernel_abort(frame, esr);\n        \
             }\n        _ => {}\n    }\n}\n",
        ),
        // PR #887 review round 4: the routing match found after the binding
        // but nested under a condition, and a competing routing match.
        (
            "the routing match nested under a condition",
            "fn handle_synchronous_exception(frame: &mut TrapFrame) {\n    let esr = \
             frame.esr_el1;\n    halt_if_kernel_origin(frame, esr);\n    let exception_class = \
             classify_synchronous_exception(esr);\n    if frame.x0() == 0 {\n        match \
             exception_class {\n            sync_class::KERNEL_ABORT => {\n                \
             halt_on_kernel_abort(frame, esr);\n            }\n            _ => {}\n        }\n    \
             }\n}\n",
        ),
        (
            "a competing routing match on another scrutinee",
            "fn handle_synchronous_exception(frame: &mut TrapFrame) {\n    let esr = \
             frame.esr_el1;\n    halt_if_kernel_origin(frame, esr);\n    let exception_class = \
             classify_synchronous_exception(esr);\n    let other = esr_ec(esr) as u32;\n    match \
             other {\n        sync_class::SVC => {}\n        _ => {}\n    }\n    match \
             exception_class {\n        sync_class::KERNEL_ABORT => {\n            \
             halt_on_kernel_abort(frame, esr);\n        }\n        _ => {}\n    }\n}\n",
        ),
        (
            "the KERNEL_ABORT arm outside the routing match",
            "fn handle_synchronous_exception(frame: &mut TrapFrame) {\n    let esr = \
             frame.esr_el1;\n    halt_if_kernel_origin(frame, esr);\n    let exception_class = \
             classify_synchronous_exception(esr);\n    match exception_class {\n        _ => {}\n    \
             }\n    let _arm = \"sync_class::KERNEL_ABORT => {\";\n}\n",
        ),
        // PR #887 review round 6: the gate nested under a condition still
        // precedes the classifier textually; a no-op top-level match followed
        // by an `if` router on the class is not a second `match`; a statement
        // after the routing match runs on every routed class; a copy of the
        // class taken before the match is a second consumer.
        (
            "the kernel-origin gate nested under a condition",
            "fn handle_synchronous_exception(frame: &mut TrapFrame) {\n    let esr = \
             frame.esr_el1;\n    if frame.x0() == 0 {\n        halt_if_kernel_origin(frame, esr);\n    \
             }\n    let exception_class = classify_synchronous_exception(esr);\n    match \
             exception_class {\n        sync_class::KERNEL_ABORT => {\n            \
             halt_on_kernel_abort(frame, esr);\n        }\n        _ => {}\n    }\n}\n",
        ),
        (
            "a no-op routing match followed by an `if` router on the class",
            "fn handle_synchronous_exception(frame: &mut TrapFrame) {\n    let esr = \
             frame.esr_el1;\n    halt_if_kernel_origin(frame, esr);\n    let exception_class = \
             classify_synchronous_exception(esr);\n    match exception_class {\n        \
             sync_class::KERNEL_ABORT => {\n            halt_on_kernel_abort(frame, esr);\n        \
             }\n        _ => {}\n    }\n    if exception_class == sync_class::SVC {\n        \
             deliver_fault(frame, error_code::USER_EXCEPTION);\n    } else {\n        \
             halt_on_kernel_abort(frame, esr);\n    }\n}\n",
        ),
        (
            "a statement after the terminal routing match",
            "fn handle_synchronous_exception(frame: &mut TrapFrame) {\n    let esr = \
             frame.esr_el1;\n    halt_if_kernel_origin(frame, esr);\n    let exception_class = \
             classify_synchronous_exception(esr);\n    match exception_class {\n        \
             sync_class::KERNEL_ABORT => {\n            halt_on_kernel_abort(frame, esr);\n        \
             }\n        _ => {}\n    }\n    deliver_fault(frame, error_code::USER_EXCEPTION);\n}\n",
        ),
        (
            "a copy of the class taken before the routing match",
            "fn handle_synchronous_exception(frame: &mut TrapFrame) {\n    let esr = \
             frame.esr_el1;\n    halt_if_kernel_origin(frame, esr);\n    let exception_class = \
             classify_synchronous_exception(esr);\n    let _probe = exception_class;\n    match \
             exception_class {\n        sync_class::KERNEL_ABORT => {\n            \
             halt_on_kernel_abort(frame, esr);\n        }\n        _ => {}\n    }\n}\n",
        ),
    ];
    for (what, source) in cases {
        assert!(
            status(source).is_err(),
            "handler routing self-check: {what} passed the routing relation"
        );
    }
}

/// PR #887 review round 6: the handler's terminal routing statement — the
/// LAST top-level statement of the body `code[body_open..=body_close]`,
/// which must be `match exception_class { … }`.  Terminal, because a
/// statement after the match would run on every class the match routed, and
/// the match would no longer be the complete routing; last rather than
/// first-found, because a match found anywhere after the binding is what a
/// decoy nested under a condition satisfies.
fn terminal_routing_match(
    code: &str,
    body_open: usize,
    body_close: usize,
) -> Result<(usize, usize), String> {
    let statements = top_level_statements(code, body_open, body_close);
    let &(lo, hi) = statements
        .last()
        .ok_or_else(|| "PR #887 review round 6: the handler body is empty".to_string())?;
    if !code[lo..hi]
        .trim_start()
        .starts_with("match exception_class {")
    {
        return Err(
            "WS-RR RR4.25 regression: the handler's last top-level statement is not \
             `match exception_class { … }`.  The routing match must be the terminal \
             statement: routing under a condition, after the match, or on a copy of the \
             class is a second routing construct beside the verified one"
                .to_string(),
        );
    }
    Ok((lo, hi))
}

/// One arm of a `match`, as byte spans into the text `match_arm_spans` read:
/// the pattern (everything before `=>`, guard included) and the body (a
/// brace block including its braces, or the expression up to its `,`).
struct MatchArm {
    pattern: (usize, usize),
    body: (usize, usize),
}

/// The arms of the `match` expression that `text` starts with — a
/// strings-blanked view, so no `=>` or brace inside a literal can split an
/// arm — or `None` if the text is not a balanced match.  Round 6 (PR #887):
/// an arm is located by its pattern among the arms of a located match, never
/// by the first textual occurrence of the pattern in a file or a function.
fn match_arm_spans(text: &str) -> Option<Vec<MatchArm>> {
    strip_word_prefix(text.trim_start(), "match")?;
    let open = block_open_after(text, 0)?;
    let close = matching_close_brace(text, open)?;
    let bytes = text.as_bytes();
    let mut arms = Vec::new();
    let mut i = open + 1;
    loop {
        while i < close && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= close {
            break;
        }
        let pattern_start = i;
        let mut depth = 0i32;
        let mut arrow = None;
        let mut j = i;
        while j < close {
            match bytes[j] {
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => depth -= 1,
                b'=' if depth == 0 && bytes.get(j + 1) == Some(&b'>') => {
                    arrow = Some(j);
                    break;
                }
                _ => {}
            }
            j += 1;
        }
        let arrow = arrow?;
        let mut k = arrow + 2;
        while k < close && bytes[k].is_ascii_whitespace() {
            k += 1;
        }
        if k >= close {
            return None;
        }
        let body_start = k;
        let body_end;
        if bytes[k] == b'{' {
            let block_close = matching_close_brace(text, k)?;
            if block_close >= close {
                return None;
            }
            body_end = block_close + 1;
            k = body_end;
            while k < close && bytes[k].is_ascii_whitespace() {
                k += 1;
            }
            if k < close && bytes[k] == b',' {
                k += 1;
            }
        } else {
            let mut depth = 0i32;
            let mut m = k;
            while m < close {
                match bytes[m] {
                    b'(' | b'[' | b'{' => depth += 1,
                    b')' | b']' | b'}' => depth -= 1,
                    b',' if depth == 0 => break,
                    _ => {}
                }
                m += 1;
            }
            body_end = m;
            k = if m < close { m + 1 } else { m };
        }
        arms.push(MatchArm {
            pattern: (pattern_start, arrow),
            body: (body_start, body_end),
        });
        i = k;
    }
    Some(arms)
}

/// Blank every `extern <abi>? { … }` block in `body` (byte-aligned), so a
/// declaration inside it cannot stand in for a call.
///
/// PR #889 review round 17: the block is located by `extern_block_openings`,
/// which resolves the ABI literal, rather than by searching for the eleven
/// characters `extern "C" {`.  A declaration inside an `extern r"C" { … }` or
/// an `extern { … }` block survived the blanking and read as a call.
fn blank_extern_blocks(body: &str) -> String {
    let mut out = body.as_bytes().to_vec();
    for (keyword, brace) in extern_block_openings(body) {
        // An unbalanced block blanks to the end of the text: what this
        // function protects is the *absence* of a declaration, so the
        // fail-closed direction is to blank more, never less.
        let end = matching_close_brace(body, brace).map_or(body.len(), |close| close + 1);
        for byte in out.iter_mut().take(end).skip(keyword) {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
    }
    String::from_utf8(out).expect("blanking ASCII bytes keeps the text UTF-8")
}

/// Every `extern <abi>? { … }` block of `code`, as `(keyword, brace)` byte
/// offsets.
///
/// Rust's grammar after `extern` is closed: `crate`, an optional ABI **string
/// literal** then `fn`, or an optional ABI literal then `{`.  Only the last
/// opens a block, and the ABI is a literal in any of its forms — `"C"`,
/// `r"C"`, `r#"C"#` — naming any convention.  Every such block asks the linker
/// for its items whatever the convention is, so resolving the literal is what
/// makes the answer independent of how it is spelled (PR #889 review round
/// 17); the two callers each searched for `extern "C" {` as a substring.
fn extern_block_openings(code: &str) -> Vec<(usize, usize)> {
    let bytes = code.as_bytes();
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut openings = Vec::new();
    let mut search = 0usize;
    while let Some(hit) = code[search..].find("extern") {
        let at = search + hit;
        let end = at + "extern".len();
        search = end;
        if (at > 0 && is_ident(bytes[at - 1])) || (end < bytes.len() && is_ident(bytes[end])) {
            continue;
        }
        let mut index = skip_ascii_space(bytes, end);
        if let Some(past) = string_literal_end(code, index) {
            index = skip_ascii_space(bytes, past);
        }
        if index < bytes.len() && bytes[index] == b'{' {
            openings.push((at, index));
        }
    }
    openings
}

fn skip_ascii_space(bytes: &[u8], at: usize) -> usize {
    let mut index = at;
    while index < bytes.len() && bytes[index].is_ascii_whitespace() {
        index += 1;
    }
    index
}

/// Just past the string literal starting at `at`, or `None` when there is none
/// there.  Handles the raw forms `r"…"`, `r#"…"#`, `r##"…"##`: the closer is
/// the first `"` followed by the opener's own run of `#`.
fn string_literal_end(code: &str, at: usize) -> Option<usize> {
    let bytes = code.as_bytes();
    let mut index = at;
    let mut hashes = 0usize;
    if index < bytes.len() && bytes[index] == b'r' {
        index += 1;
        while index < bytes.len() && bytes[index] == b'#' {
            hashes += 1;
            index += 1;
        }
    }
    if index >= bytes.len() || bytes[index] != b'"' {
        return None;
    }
    index += 1;
    let mut closer = String::from('"');
    for _ in 0..hashes {
        closer.push('#');
    }
    code[index..]
        .find(&closer)
        .map(|offset| index + offset + closer.len())
}

fn scan_lean_ready_gates_intact() {
    let strip = |contents: &str| -> String {
        contents
            .lines()
            .map(|line| {
                if let Some(idx) = line.find("//") {
                    &line[..idx]
                } else {
                    line
                }
            })
            .collect::<Vec<_>>()
            .join("\n")
    };
    // The named function's body: from its `fn <name>(` declaration through
    // the brace-matched close of its outermost block.
    fn function_body<'a>(stripped: &'a str, path: &str, fn_name: &str) -> &'a str {
        let decl = format!("fn {fn_name}(");
        let decl_idx = stripped.find(&decl).unwrap_or_else(|| {
            panic!(
                "WS-SM regression: `{path}` no longer declares `fn {fn_name}`. \
                 The Lean seam moved or was renamed; update the lean-ready \
                 scanner's site table in the same change so the readiness-gate \
                 contract keeps tracking the real call sites."
            )
        });
        let open_rel = stripped[decl_idx..].find('{').unwrap_or_else(|| {
            panic!(
                "WS-SM lean-ready scanner: `{path}`'s `fn {fn_name}` has no \
                 body block after its declaration."
            )
        });
        let body_start = decl_idx + open_rel;
        let mut depth = 0usize;
        for (i, ch) in stripped[body_start..].char_indices() {
            match ch {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        return &stripped[body_start..body_start + i + 1];
                    }
                }
                _ => {}
            }
        }
        panic!(
            "WS-SM lean-ready scanner: unbalanced braces while extracting \
             `{path}`'s `fn {fn_name}` body."
        );
    }
    let sites = LEAN_READY_GATED_SEAMS;
    for (path, fn_name, lean_symbol) in sites {
        println!("cargo:rerun-if-changed={path}");
        let stripped = match std::fs::read_to_string(path) {
            Ok(s) => strip(&s),
            Err(e) => panic!("WS-SM lean-ready scanner: failed to read {path}: {e}"),
        };
        let body = function_body(&stripped, path, fn_name);
        let sym_idx = body.find(lean_symbol).unwrap_or_else(|| {
            panic!(
                "WS-SM regression: `{path}`'s `fn {fn_name}` no longer resolves \
                 `{lean_symbol}` in its body.  The Lean seam moved or was \
                 dropped; update this scanner's site table in the same change \
                 so the readiness-gate contract keeps tracking the real call \
                 sites."
            )
        });
        // PR #889 review round 9: the gate is the REAL one.  A bare
        // `lean_ready(` counts only where this file resolves it to
        // `crate::lean_ready::lean_ready` (`bare_ready_call_resolves`); a
        // same-scope `fn lean_ready(_: usize) -> bool { true }` is a
        // predicate of that name, not the gate.
        let gate_idx =
            gate_call_offset(body, bare_ready_call_resolves(&stripped)).unwrap_or_else(|| {
                panic!(
                    "WS-SM regression: `{path}`'s `fn {fn_name}` calls into the \
                     Lean runtime (`{lean_symbol}`) without consulting the per-core \
                     readiness gate (`crate::lean_ready::lean_ready(core)`) in its \
                     body.  A PE must never enter a Lean runtime it has not \
                     initialized; restore the gate around the Lean call.  An \
                     unqualified `lean_ready(..)` counts only where the file \
                     imports the gate and defines no function of that name."
                )
            });
        if gate_idx >= sym_idx {
            panic!(
                "WS-SM regression: in `{path}`'s `fn {fn_name}`, the readiness \
                 gate (`lean_ready(`) appears only after `{lean_symbol}` — the \
                 Lean call is reachable before the gate is consulted.  Move the \
                 `crate::lean_ready::lean_ready(core)` check so it guards the \
                 Lean call."
            );
        }
    }
}

/// **The Lean seams that consult the per-core readiness gate**, as
/// `(source, enclosing fn, Lean symbol)`.
///
/// This table is a **pin, not the source of truth**:
/// `scan_lean_upcalls_readiness_gated` derives the set of Lean upcalls from
/// the Lean tree's `@[export]` attributes and the HAL's own `extern "C"`
/// declarations, attributes every call to its enclosing function, and fails
/// the build when a gated call is missing here or an entry here has no call
/// behind it.  A hand-written list cannot see the seam that does not exist
/// yet — the PR #887 review found the classifier upcall outside the gate
/// precisely because nothing derived the set — so the derivation decides and
/// this table records.
const LEAN_READY_GATED_SEAMS: &[(&str, &str, &str)] = &[
    (
        "src/timer.rs",
        "per_core_timer_tick_isr",
        "lean_per_core_timer_tick",
    ),
    (
        "src/trap.rs",
        "reschedule_sgi_handler",
        "lean_per_core_reschedule",
    ),
    (
        "src/smp.rs",
        "first_reschedule",
        "lean_secondary_kernel_main",
    ),
    // The fault-delivery seam: `deliver_fault` enters the Lean runtime to run
    // `faultDeliverOnCore` against the live kernel state.
    ("src/trap.rs", "deliver_fault", "lean_handle_fault"),
    // PR #887 review: the unknown-syscall seam enters the runtime the same way.
    (
        "src/trap.rs",
        "deliver_unknown_syscall",
        "lean_handle_unknown_syscall",
    ),
    // WS-BP BP7.9: the lazy FP/SIMD switch — `deliver_fp_access` enters the
    // runtime to commit `fpAccessOnCore` (a TCB's saved FP context and the
    // core's `fpOwner` slot) and load the faulting thread's context.
    ("src/trap.rs", "deliver_fp_access", "lean_handle_fp_access"),
    // WS-ZA ZA6.32: the device-interrupt seam — `device_interrupt` enters the
    // runtime to commit `interruptEntry`, seL4's `handleInterrupt`.
    ("src/trap.rs", "device_interrupt", "lean_handle_interrupt"),
    // PR #887 review round 2: the classifier is a Lean-emitted symbol like
    // any other, so it consults the gate too; a not-ready core classifies
    // through the pinned Rust mirror instead.
    (
        "src/trap.rs",
        "classify_synchronous_exception",
        "lean_classify_synchronous_exception",
    ),
    // WS-BP BP8.5: the Tier-4 driver reads `perCoreStats` on the booted
    // machine through the Lean seam, one word per call, from the boot core; a
    // not-ready core is answered the refusal instead.
    (
        "src/smp_exercisers.rs",
        "lean_stats_component",
        "lean_per_core_stats_component",
    ),
    // WS-SX SX53.1 (D87): the heap exerciser reads the id the kernel gave a
    // carved object through the Lean seam, from the boot core; a not-ready
    // core is answered the refusal instead.
    (
        "src/smp_exercisers.rs",
        "lean_retyped_object_id_word",
        "lean_retyped_object_id",
    ),
    // WS-RR RR5.6: the SVC dispatch seam — the highest-traffic route into the
    // Lean runtime, and one of the two `kernel_entry.rs`'s entry table claimed
    // consulted the gate while neither did.  (The other, the raw cross-core
    // suspend seam, was retired at WS-ZA ZA6.10.)
    (
        "src/svc_dispatch.rs",
        "dispatch_svc",
        "lean_syscall_dispatch_cross_core",
    ),
];

/// **Lean upcalls that run outside the readiness gate, by design or as
/// registered debt** — `(source, enclosing fn, Lean symbol, occurrences, why)`.
///
/// Every entry is a call `scan_lean_upcalls_readiness_gated` would otherwise
/// reject, so adding one is a decision with a reason a reader can check, and
/// an entry whose call no longer exists fails the build rather than
/// lingering.
///
/// **PR #887 review round 6: an entry exempts exactly `occurrences` calls**
/// of the symbol in that function, reconciled in both directions by
/// `reconcile_upcall_exemptions`.  The round-3 table was keyed by
/// `(source, fn, symbol)` and recorded one boolean per entry, so a second
/// `lean_syscall_dispatch_cross_core(…)` written into `dispatch_svc` — a
/// second commit of the same syscall, with no reason of its own — matched
/// the existing debt entry and passed.  Now it is a count mismatch, and the
/// entry's count has to change in the same diff as the call.
const LEAN_UPCALLS_OUTSIDE_THE_GATE: &[(&str, &str, &str, usize, &str)] = &[
    (
        "src/lean_entry.rs",
        "enter_lean_kernel",
        "lean_kernel_main",
        1,
        "the primary core's boot install: it writes the kernel state every gated \
         seam reads, so it precedes every core's readiness and cannot sit behind \
         the gate; it is reachable only with the token a successful library \
         initialization returns, and it precedes every secondary's release \
         because the bring-up consumes the permit it returns (WS-BP BP4.2)",
    ),
    // WS-BP BP8.1: the same install on the QEMU `virt` board.  The image calls
    // exactly one of the two, by `cfg`, so each is one occurrence.
    (
        "src/lean_entry.rs",
        "enter_lean_kernel",
        "lean_kernel_main_qemu_virt",
        1,
        "the QEMU `virt` board's boot install, `lean_kernel_main` on that board: \
         it runs in its place, under the same token and before the same permit, \
         on an image built with `board_qemu_virt`",
    ),
    // WS-ZA ZA5.13: the `virt` exerciser image's install (`board_qemu_virt`
    // with `smp_exercisers`), in place of the shipped `virt` one.
    (
        "src/lean_entry.rs",
        "enter_lean_kernel",
        "lean_kernel_main_qemu_virt_exerciser",
        1,
        "the QEMU `virt` exerciser image's boot install, `lean_kernel_main_qemu_virt` \
         on that image: it runs in its place, under the same token and before the \
         same permit, on an image built with `board_qemu_virt` and `smp_exercisers`",
    ),
    // WS-RB RB3: the Raspberry Pi 5 exerciser image's install (`smp_exercisers`
    // without `board_qemu_virt`), in place of the shipped one.
    (
        "src/lean_entry.rs",
        "enter_lean_kernel",
        "lean_kernel_main_rpi5_exerciser",
        1,
        "the Raspberry Pi 5 exerciser image's boot install, `lean_kernel_main` on \
         that image: it runs in its place, under the same token and before the \
         same permit, on an image built with `smp_exercisers` and not `board_qemu_virt`",
    ),
    // WS-BP BP2.3: the library initializer runs before any Lean code, on the
    // primary, so it precedes every readiness decision there is.  Its caller
    // refuses a second run and halts the system on a failed one.
    (
        "src/lean_entry.rs",
        "initialise_lean_library",
        "initialize_seLe4n_SeLe4n",
        1,
        "the Lean library initializer: it must run before any Lean definition \
         is used, which is before the boot core can be marked ready",
    ),
    // WS-ZA ZA5.13: an exerciser image's library initializer, in place of
    // the root's — the image calls exactly one of the two, by `cfg`.
    (
        "src/lean_entry.rs",
        "initialise_lean_library",
        "initialize_seLe4n_SeLe4n_Platform_Exerciser",
        1,
        "an exerciser image's library initializer, `initialize_seLe4n_SeLe4n` \
         on that image: it initializes the kernel and then the exerciser, under \
         the same guard, before any Lean definition is used",
    ),
    // WS-RR RR5.6/RR5.7 shrank this table from three entries to one: the SVC
    // dispatch seam and the cross-core suspend seam (retired since) consulted
    // the gate and moved to `LEAN_READY_GATED_SEAMS`.  What remained was the boot
    // install; WS-BP BP2.3 split the library initializer out of it, so the
    // table holds the two calls that precede the boot core being ready.
];

/// **Lean upcalls that run outside the kernel-entry lock**, as
/// `(source, enclosing fn, Lean symbol, occurrences, why)` — reconciled by
/// occurrence in both directions, like `LEAN_UPCALLS_OUTSIDE_THE_GATE`.
///
/// The kernel's Lean runtime runs one core at a time: its reference counts
/// are not atomic and its heap sits behind a leaf lock that does not mask
/// IRQs.  `crate::kernel_entry::with_kernel_entry` is what makes that true, so
/// every other upcall sits inside one (`kernel_entry_bracket_encloses`).
/// Lean Action CI run 36499869963 is why this is checked rather than stated:
/// the Tier-4 per-core-stats driver called Lean on the boot core in thread
/// context, IRQs unmasked, outside the bracket, and a tick preempting it
/// inside the heap lock wedged the kernel-entry lock on every core.
const LEAN_UPCALLS_OUTSIDE_THE_ENTRY_LOCK: &[(&str, &str, &str, usize, &str)] = &[
    (
        "src/lean_entry.rs",
        "enter_lean_kernel",
        "lean_kernel_main",
        1,
        "the boot install: it runs on the boot core alone, before any secondary \
         is released (WS-BP BP4.2) and before the boot core unmasks IRQs, so no \
         other Lean code can run while it does",
    ),
    (
        "src/lean_entry.rs",
        "enter_lean_kernel",
        "lean_kernel_main_qemu_virt",
        1,
        "the QEMU `virt` board's boot install, under the same ordering",
    ),
    (
        "src/lean_entry.rs",
        "enter_lean_kernel",
        "lean_kernel_main_qemu_virt_exerciser",
        1,
        "the QEMU `virt` exerciser image's boot install, under the same ordering",
    ),
    (
        "src/lean_entry.rs",
        "enter_lean_kernel",
        "lean_kernel_main_rpi5_exerciser",
        1,
        "the Raspberry Pi 5 exerciser image's boot install, under the same ordering",
    ),
    (
        "src/lean_entry.rs",
        "initialise_lean_library",
        "initialize_seLe4n_SeLe4n",
        1,
        "the library initializer: it runs before the install, on the boot core \
         alone, with IRQs masked",
    ),
    (
        "src/lean_entry.rs",
        "initialise_lean_library",
        "initialize_seLe4n_SeLe4n_Platform_Exerciser",
        1,
        "an exerciser image's library initializer, under the same ordering",
    ),
    (
        "src/trap.rs",
        "classify_synchronous_exception",
        "lean_classify_synchronous_exception",
        1,
        "the exception classifier: it runs in exception context, so IRQs are \
         masked; it reads no kernel state and touches no shared object — it \
         classifies the `ESR_EL1` word (`classifySynchronousExceptionOfEsr`), \
         so its compiled body allocates nothing and writes no reference count; \
         and it is taken before the entry lock so an `SVC` can be routed \
         without entering the kernel twice",
    ),
];

/// **Upcall seams that run in thread context**, as `(source, enclosing fn)`:
/// the caller is not an exception handler, so IRQs are not masked by the
/// exception entry, and the bracket must be taken with them masked — a tick
/// taken inside the bracket re-enters the kernel on a core that already holds
/// the non-reentrant entry lock.  Each must mask with
/// `crate::interrupts::disable_interrupts()` before the bracket and restore
/// after it (`irq_mask_encloses_bracket`).  A pin, not a derivation: whether a
/// function is reached from an exception vector is not a question this
/// scanner can answer.
const LEAN_UPCALLS_IN_THREAD_CONTEXT: &[(&str, &str)] =
    &[("src/smp_exercisers.rs", "lean_stats_component")];

/// **WS-RR RR5.18**: the two safety tripwires that must survive a release
/// build, as `(source, enclosing fn, a token the condition must name)`.
///
/// This list is a *pin*, and deliberately short: both entries are checks whose
/// documented purpose is to convert a latent hardware-level failure into a
/// clean halt, and both were written as `debug_assert!`, which a `--release`
/// build compiles out.  A `kernel8.img` is built `--release`
/// (`scripts/test_qemu.sh`), so each existed only in the configuration that did
/// not need it.
///
/// Every other `debug_assert!` in the crate is a genuine debug aid — an
/// internal consistency claim about a data structure — and is deliberately not
/// held to this.  What distinguishes these two is that the *documented*
/// behaviour on failure is a halt, so the check has to be able to produce one.
const RELEASE_SURVIVING_TRIPWIRES: &[ReleaseSurvivingTripwire] = &[
    ReleaseSurvivingTripwire {
        path: "src/kernel_entry.rs",
        branch_fn: "assert_not_holding_round_lock",
        condition: "crate::shootdown::round_lock_held_by(core_id)",
        protected_fn: "acquire_kernel_entry",
        tripwire_statement: "assert_not_holding_round_lock(core_id);",
        protected_operation: "acquire_kernel_entry_in(",
    },
    ReleaseSurvivingTripwire {
        path: "src/boot.rs",
        branch_fn: "install_exception_vectors",
        condition: "!vbar.is_multiple_of(2048)",
        protected_fn: "install_exception_vectors",
        tripwire_statement: "if !vbar.is_multiple_of(2048)",
        protected_operation: "crate::registers::write_vbar_el1(",
    },
];

/// **WS-RR RR5.18 / PR #889 review round 6**: one release-surviving tripwire,
/// pinned together with the operation it protects.
///
/// The first three fields pin the *branch* (`release_surviving_tripwire_status`):
/// in `branch_fn`, an `if` whose condition is exactly `condition` ends in a
/// diverging statement.  The last three pin the *dominance*
/// (`tripwire_dominates_protected_operation`): in `protected_fn`, every
/// occurrence of `protected_operation` is dominated by a statement that **is**
/// `tripwire_statement` — a top-level statement of the function body, or of a
/// block enclosing the operation, ending before it.  A branch alone is a
/// presence: the helper can stay intact while its call is deleted from the
/// function it guards, nested under `if false`, or moved below the operation,
/// and every token survives.
struct ReleaseSurvivingTripwire {
    /// The HAL source, relative to the crate root.
    path: &'static str,
    /// The function holding the `if … { …; fatal_halt() }` branch.
    branch_fn: &'static str,
    /// The branch's exact condition, compared as a predicate.
    condition: &'static str,
    /// The function whose operation the tripwire must precede.
    protected_fn: &'static str,
    /// The tripwire as a statement of `protected_fn`: a call to `branch_fn`
    /// (`name(args);`, compared whole) or the branch itself (`if cond`,
    /// compared by condition).
    tripwire_statement: &'static str,
    /// The head of the protected operation, as it appears in `protected_fn`.
    protected_operation: &'static str,
}

/// **WS-RR RR5.18**: each pinned tripwire is a real branch to a fail-closed
/// halt, in every profile.
///
/// Two relations per entry, both asked of the function's own brace-matched
/// body over the comment-blanked view:
///
///   * the body contains no `debug_assert` — a check that compiles out cannot
///     halt anything; and
///   * some `if` in the body whose condition **is** the tripwire's declared
///     failure condition — the whole predicate, whitespace aside, not a token
///     it contains (PR #889 review round 2) — has a block whose **last
///     top-level statement diverges**, which is the statement-level form of
///     "this branch stops the core" rather than "this branch mentions
///     `fatal_halt` somewhere".
///
/// The condition is compared as a predicate because a token is not a
/// relation: `if vbar.is_multiple_of(2048) { fatal_halt() }` keeps `2048` and
/// a terminal halt while halting every *aligned* boot and letting a misaligned
/// VBAR through, and `if !round_lock_held_by(core_id)` keeps the call while
/// halting exactly the cores that respected the lock order.  The second
/// relation is also why a mutation that keeps `fatal_halt()` but nests it
/// under a further condition, or moves it above the branch, is refused.
///
/// The branch must be a **top-level statement of the helper** (PR #889
/// review round 8).  An `if` found anywhere inside the body accepted
/// `if disabled { if round_lock_held_by(core_id) { fatal_halt(); } }`, whose
/// exact-condition branch halts while the helper as a whole does not: when
/// the outer condition is false the caller proceeds into the acquire with
/// the round lock held, and the dominance check — which asks only whether
/// the *helper* is called before the acquire — sees nothing wrong.  So the
/// question is asked of the helper's statements, on the same statement view
/// the halt question uses: the branch is one of them, or there is no
/// tripwire.
fn release_surviving_tripwire_status(
    code: &str,
    fn_name: &str,
    condition: &str,
) -> Result<(), String> {
    let (body_open, body_close) = named_fn_body_span(code, fn_name)?;
    let body = &code[body_open..=body_close];
    if body.contains("debug_assert") {
        return Err(format!(
            "`{fn_name}` uses `debug_assert`, which a `--release` build compiles out — the \
             halt it documents would not exist in the image that ships"
        ));
    }
    let wanted = condition_key(condition);
    let mut saw_condition = false;
    let mut early_exit: Option<String> = None;
    if tripwire_branch_halts(
        body,
        1,
        body.len() - 1,
        &wanted,
        &mut saw_condition,
        &mut early_exit,
    ) {
        return Ok(());
    }
    if let Some(statement) = early_exit {
        return Err(format!(
            "`{fn_name}` can leave the helper before its tripwire branch — the statement \
             `{statement}` exits, so the branch decides nothing on that path and the caller \
             proceeds into the operation the tripwire exists to stop.  An `if {condition} \
             {{ return; }}` above the fail-closed branch returns EXACTLY when the failure \
             condition holds (PR #889 review round 9)"
        ));
    }
    if saw_condition {
        Err(format!(
            "`{fn_name}` has an `if {condition}` but its block does not end in the fail-closed \
             halt — a `return` or a `panic!` diverges from the helper, not from the core, and \
             the caller then proceeds into the operation the tripwire exists to stop \
             (PR #889 review round 7)"
        ))
    } else {
        Err(format!(
            "`{fn_name}` has no top-level `if` whose condition is exactly `{condition}` — a \
             reversed, widened or rewritten predicate keeps the tripwire's tokens and halts on \
             the wrong case, and a branch nested under a further condition (PR #889 review \
             round 8) halts only when that condition holds"
        ))
    }
}

/// The brace-matched body span `(open, close)` of the function `fn_name(`
/// defines in `code`.
fn named_fn_body_span(code: &str, fn_name: &str) -> Result<(usize, usize), String> {
    let signature = format!("fn {fn_name}(");
    let at = code
        .find(&signature)
        .ok_or_else(|| format!("`{fn_name}` is not defined here"))?;
    // **The v0.36.2 audit**: one definition, or the answer is a choice.  A
    // second `fn <name>(` — a `#[cfg(any())]` stub, or the `cfg`-split shape
    // `smp.rs` uses for `secondary_entry` — would leave the first definition
    // as the one every readiness relation is decided over while the second is
    // the one the image runs; refuse the pair rather than pick.
    if code[at + signature.len()..].contains(&signature) {
        return Err(format!(
            "`{fn_name}` is defined more than once here; the scanner cannot tell which \
             definition the image runs"
        ));
    }
    // An offset *inside* the body: `enclosing_fn_span` resolves the innermost
    // `fn` whose brace-matched body contains it, and the signature itself sits
    // outside that span.
    let brace = at
        + code[at..]
            .find('{')
            .ok_or_else(|| format!("`{fn_name}` has no body"))?;
    let (_, body_open, body_close) = enclosing_fn_span(code, brace + 1)
        .ok_or_else(|| format!("`{fn_name}`'s body could not be resolved"))?;
    Ok((body_open, body_close))
}

/// **PR #889 review round 6**: the tripwire **dominates** the operation it
/// protects.
///
/// In `protected_fn`'s body, every occurrence of `protected_operation` (a
/// whole-word match of its head) must have, among the statements that
/// execute before it on every path — `dominating_statements`: the top-level
/// statements of the body and of each block enclosing the occurrence, ending
/// before it — one that *is* the tripwire: a call statement equal, whitespace
/// aside, to `tripwire_statement`, or an `if` whose condition is exactly the
/// pinned one (`condition_key`).  A call bound in a closure, nested under a
/// condition, or placed after the operation is not a dominating statement, so
/// the pinned branch — which `release_surviving_tripwire_status` has already
/// checked halts — is provably reached first.  The operation must occur at
/// least once: a pin protecting an operation the function no longer performs
/// would pass vacuously.
fn tripwire_dominates_protected_operation(
    code: &str,
    tripwire: &ReleaseSurvivingTripwire,
) -> Result<(), String> {
    let (body_open, body_close) = named_fn_body_span(code, tripwire.protected_fn)?;
    let bytes = code.as_bytes();
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut occurrences = Vec::new();
    let mut search = body_open;
    while let Some(hit) = code[search..body_close].find(tripwire.protected_operation) {
        let at = search + hit;
        search = at + tripwire.protected_operation.len();
        if at > 0 && is_ident(bytes[at - 1]) {
            continue;
        }
        occurrences.push(at);
    }
    if occurrences.is_empty() {
        return Err(format!(
            "`{}` no longer performs `{}` — the operation the tripwire protects is gone or \
             renamed, so update the pin rather than let it pass vacuously",
            tripwire.protected_fn, tripwire.protected_operation
        ));
    }
    let wanted = if tripwire.tripwire_statement.starts_with("if") {
        condition_key(tripwire.condition)
    } else {
        condition_key(tripwire.tripwire_statement)
    };
    for at in occurrences {
        let dominated = dominating_statements(code, body_open, body_close, at)
            .into_iter()
            .any(|(lo, hi)| {
                let statement = code[lo..hi].trim();
                if tripwire.tripwire_statement.starts_with("if") {
                    statement.starts_with("if")
                        && block_open_after(statement, 2)
                            .map(|open| condition_key(&statement[2..open]) == wanted)
                            .unwrap_or(false)
                } else {
                    condition_key(statement) == wanted
                }
            });
        if !dominated {
            return Err(format!(
                "`{}` reaches `{}` without `{}` as a dominating statement — the tripwire is \
                 deleted from the function it guards, nested under a condition, bound without \
                 being run, or placed after the operation it exists to precede",
                tripwire.protected_fn, tripwire.protected_operation, tripwire.tripwire_statement
            ));
        }
    }
    Ok(())
}

/// The whitespace-free spelling of a condition, for comparing predicates
/// rather than tokens.
fn condition_key(condition: &str) -> String {
    condition.chars().filter(|c| !c.is_whitespace()).collect()
}

/// **PR #889 review round 8**: does one of the top-level statements of the
/// block interior `[start, end)` — or of a block inside it that executes
/// unconditionally — begin with `if <wanted>` and end in the fail-closed
/// halt?  `saw_condition` records whether such an `if` was found at all, so
/// the caller can name the right failure.
///
/// The walk descends through `unconditional_block_interior` only: a bare
/// block, an `unsafe` block, or either under the image's own
/// `#[cfg(target_arch = "aarch64")]` — the form `install_exception_vectors`
/// uses.  A branch under an `if`, a `match` arm, a loop or a closure is not
/// the helper's own, and neither is one under any other attribute.
/// **PR #889 review round 9**: nothing may LEAVE the helper before the
/// branch.  Finding a qualifying branch says the helper halts *if control
/// reaches it*; `if crate::shootdown::round_lock_held_by(core_id) { return; }`
/// placed above the fail-closed branch returns precisely when the failure
/// condition holds, and the dominance check — which asks whether the helper
/// is *called* before the acquire — still sees an intact call.  So a
/// statement examined before the branch that can exit (`statement_may_exit`)
/// stops the walk and is reported: the halt must dominate every exit of the
/// helper, not merely exist somewhere in it.
fn tripwire_branch_halts(
    code: &str,
    start: usize,
    end: usize,
    wanted: &str,
    saw_condition: &mut bool,
    early_exit: &mut Option<String>,
) -> bool {
    for (lo, hi) in top_level_statements_in(code, start, end) {
        let statement = &code[lo..hi];
        if let Some((if_at, block_open)) = top_level_if_statement(statement) {
            if condition_key(&statement[if_at + 2..block_open]) == wanted {
                *saw_condition = true;
                if let Some(block_close) = matching_close_brace(statement, block_open) {
                    let statements = top_level_statements(statement, block_open, block_close);
                    // **PR #889 review round 15**: nothing may leave the branch
                    // *before* its halt either.  `if held { if bypass { return; }
                    // fatal_halt(); }` ends in the halt and still returns to the
                    // caller when `bypass` holds — the helper's dominance check
                    // cannot see it, because the helper is still called.  The
                    // rule that guards the statements before the branch guards
                    // the statements inside it, for the same reason.
                    let leaves = statements
                        .split_last()
                        .map(|(_, before)| {
                            before
                                .iter()
                                .any(|&(a, b)| statement_may_exit(&statement[a..b]))
                        })
                        .unwrap_or(false);
                    if leaves {
                        *early_exit = Some(collapse_whitespace(
                            statements
                                .iter()
                                .find(|&&(a, b)| statement_may_exit(&statement[a..b]))
                                .map(|&(a, b)| statement[a..b].trim())
                                .unwrap_or(""),
                        ));
                        return false;
                    }
                    if statements
                        .last()
                        .map(|&(a, b)| statement_halts(&statement[a..b]))
                        .unwrap_or(false)
                    {
                        return true;
                    }
                }
            }
        } else if let Some((open, close)) = unconditional_block_interior(statement) {
            if tripwire_branch_halts(
                statement,
                open + 1,
                close,
                wanted,
                saw_condition,
                early_exit,
            ) {
                return true;
            }
            if early_exit.is_some() {
                return false;
            }
        }
        if statement_may_exit(statement) {
            *early_exit = Some(collapse_whitespace(statement.trim()));
            return false;
        }
    }
    false
}

/// **PR #889 review round 9**: can this statement leave its function without
/// halting the core?  A `return` (whole word, at any nesting — a conditional
/// return is exactly the case this exists to catch), or one of the panicking
/// macros, which unwind or abort the host process rather than parking the PE.
///
/// `fatal_halt` is deliberately NOT an exit: a halt above the branch stops
/// the core, which is fail-closed, and moving the tripwire's own halt there
/// is already refused by the branch-must-end-in-halt rule.  The predicate
/// over-approximates — any `return` token in the statement disqualifies it —
/// because a scanner cannot decide reachability, and over-approximating fails
/// closed.
fn statement_may_exit(statement: &str) -> bool {
    word_occurrences(statement, "return") > 0
        || statement.contains("panic!(")
        || statement.contains("unreachable!(")
        || statement.contains("todo!(")
        || statement.contains("unimplemented!(")
        || statement.contains("process::exit(")
}

/// **PR #889 review round 8**: the `(open, close)` brace span of a statement
/// that executes its block **unconditionally** on the image: `{ … }`,
/// `unsafe { … }`, or either under exactly `#[cfg(target_arch = "aarch64")]`.
/// Any other attribute — a feature gate, a `not(…)`, `debug_assertions` — is
/// a condition the shipped image may not satisfy, so the statement is not
/// transparent and a tripwire under it is not found (fail closed).
fn unconditional_block_interior(statement: &str) -> Option<(usize, usize)> {
    let image_cfg = condition_key(&rust_code_views("#[cfg(target_arch = \"aarch64\")]").1);
    let mut rest = statement.trim_start();
    while let Some(after_hash) = rest.strip_prefix("#[") {
        let close = after_hash.find(']')?;
        let attribute = &rest[..close + 3];
        if condition_key(attribute) != image_cfg {
            return None;
        }
        rest = rest[close + 3..].trim_start();
    }
    if let Some(after_unsafe) = rest.strip_prefix("unsafe") {
        if after_unsafe.starts_with(char::is_whitespace) || after_unsafe.starts_with('{') {
            rest = after_unsafe.trim_start();
        }
    }
    if !rest.starts_with('{') {
        return None;
    }
    let open = statement.len() - rest.len();
    let close = matching_close_brace(statement, open)?;
    Some((open, close))
}

/// **PR #889 review round 8**: is this top-level statement an `if`?  The
/// offset of its `if` keyword and of the `{` opening its block, when the
/// statement *starts* with the keyword (a word, so `elif`-like identifiers
/// and field names do not count) — an `if` that appears later in the
/// statement, nested under another construct, is not the statement's.
fn top_level_if_statement(statement: &str) -> Option<(usize, usize)> {
    let bytes = statement.as_bytes();
    let if_at = statement.len() - statement.trim_start().len();
    if !statement[if_at..].starts_with("if") {
        return None;
    }
    let after_ok = if_at + 2 < bytes.len()
        && (bytes[if_at + 2].is_ascii_whitespace() || matches!(bytes[if_at + 2], b'(' | b'!'));
    if !after_ok {
        return None;
    }
    block_open_after(statement, if_at + 2).map(|block_open| (if_at, block_open))
}

/// **WS-RR RR5.18**: run `release_surviving_tripwire_status` over the pin.
fn scan_release_surviving_tripwires() {
    verify_release_surviving_tripwire_scanner();
    for tripwire in RELEASE_SURVIVING_TRIPWIRES {
        let path = tripwire.path;
        println!("cargo:rerun-if-changed={path}");
        let contents = std::fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("WS-RR RR5.18 scanner: cannot read `{path}`: {e}"));
        let (_, code) = rust_code_views(&contents);
        if let Err(why) =
            release_surviving_tripwire_status(&code, tripwire.branch_fn, tripwire.condition)
        {
            panic!("WS-RR RR5.18 regression: `{path}`: {why}");
        }
        if let Err(why) = tripwire_dominates_protected_operation(&code, tripwire) {
            panic!("WS-RR RR5.18 regression (PR #889 review round 6): `{path}`: {why}");
        }
    }
}

/// Token-preserving self-check for `release_surviving_tripwire_status`.
fn verify_release_surviving_tripwire_scanner() {
    const GOOD: &str = r#"
#[inline]
pub fn assert_not_holding_round_lock(core_id: usize) {
    if crate::shootdown::round_lock_held_by(core_id) {
        crate::kprintln!("[kernel-entry] FATAL: lock order violated");
        crate::cpu::fatal_halt();
    }
}

pub fn acquire_kernel_entry(core_id: usize) -> u64 {
    assert_not_holding_round_lock(core_id);
    if !acquire_kernel_entry_in(&KERNEL_ENTRY_LOCK, core_id, FUEL, service) {
        crate::gic::halt_all()
    }
    KERNEL_ENTRY_LOCK.peek_serving()
}
"#;
    let check = |source: &str| -> Result<(), String> {
        let (_, code) = rust_code_views(source);
        release_surviving_tripwire_status(
            &code,
            "assert_not_holding_round_lock",
            "crate::shootdown::round_lock_held_by(core_id)",
        )?;
        tripwire_dominates_protected_operation(&code, &RELEASE_SURVIVING_TRIPWIRES[0])
    };
    if let Err(why) = check(GOOD) {
        panic!("build.rs self-check: the good tripwire fixture was refused: {why}");
    }
    verify_release_surviving_tripwire_polarity();
    // PR #889 review round 6: the branch stays intact in every one of these;
    // what breaks is its relation to the operation it protects.
    let dominance_mutations: [(&str, &str, &str); 5] = [
        (
            "the call is deleted from the function it guards; the helper stays intact",
            "    assert_not_holding_round_lock(core_id);\n    if !acquire_kernel_entry_in(",
            "    if !acquire_kernel_entry_in(",
        ),
        (
            "the call is nested under a dead condition",
            "    assert_not_holding_round_lock(core_id);\n",
            "    if false {\n        assert_not_holding_round_lock(core_id);\n    }\n",
        ),
        (
            "the call is bound in a closure and never run",
            "    assert_not_holding_round_lock(core_id);\n",
            "    let _check = || assert_not_holding_round_lock(core_id);\n",
        ),
        (
            "the call moves below the acquire it exists to precede",
            "    assert_not_holding_round_lock(core_id);\n    if !acquire_kernel_entry_in(&KERNEL_ENTRY_LOCK, core_id, FUEL, service) {\n        crate::gic::halt_all()\n    }\n",
            "    if !acquire_kernel_entry_in(&KERNEL_ENTRY_LOCK, core_id, FUEL, service) {\n        crate::gic::halt_all()\n    }\n    assert_not_holding_round_lock(core_id);\n",
        ),
        (
            "the acquire is gone, so the pin would protect nothing",
            "    if !acquire_kernel_entry_in(&KERNEL_ENTRY_LOCK, core_id, FUEL, service) {\n        crate::gic::halt_all()\n    }\n",
            "    if !acquire_kernel_entry_raw(&KERNEL_ENTRY_LOCK, core_id, FUEL, service) {\n        crate::gic::halt_all()\n    }\n",
        ),
    ];
    for (what, from, to) in dominance_mutations {
        assert!(
            GOOD.contains(from),
            "build.rs self-check: tripwire dominance mutation `{what}` does not apply"
        );
        let mutated = GOOD.replacen(from, to, 1);
        assert_ne!(
            mutated, GOOD,
            "build.rs self-check: tripwire dominance mutation `{what}` is inert"
        );
        // The helper — the branch and its halt — survives every mutation; what
        // moves, nests, or disappears is its *use* in the function it guards.
        assert!(
            mutated.contains("fn assert_not_holding_round_lock(")
                && mutated.contains("fatal_halt("),
            "build.rs self-check: tripwire dominance mutation `{what}` DELETED the tripwire; the \
             mutation must keep the branch and break its reach"
        );
        if check(&mutated).is_ok() {
            panic!(
                "build.rs self-check: `tripwire_dominates_protected_operation` accepted a \
                 tripwire that does not dominate its operation: {what}"
            );
        }
    }
    let mutations: [(&str, &str, &str); 13] = [
        (
            "an exit sits INSIDE the branch, above its halt (round 15)",
            "        crate::kprintln!(\"[kernel-entry] FATAL: lock order violated\");\n        crate::cpu::fatal_halt();",
            "        if bypass {\n            return;\n        }\n        crate::cpu::fatal_halt();",
        ),
        (
            "the exit inside the branch is a panicking macro (round 15)",
            "        crate::kprintln!(\"[kernel-entry] FATAL: lock order violated\");\n        crate::cpu::fatal_halt();",
            "        if bypass {\n            unreachable!();\n        }\n        crate::cpu::fatal_halt();",
        ),
        (
            "the predicate is reversed, keeping its call",
            "    if crate::shootdown::round_lock_held_by(core_id) {",
            "    if !crate::shootdown::round_lock_held_by(core_id) {",
        ),
        (
            "the branch is kept whole but wrapped under a further condition (round 8)",
            "    if crate::shootdown::round_lock_held_by(core_id) {\n        crate::kprintln!(\"[kernel-entry] FATAL: lock order violated\");\n        crate::cpu::fatal_halt();\n    }",
            "    if crate::shootdown::tripwires_enabled() {\n        if crate::shootdown::round_lock_held_by(core_id) {\n            crate::kprintln!(\"[kernel-entry] FATAL: lock order violated\");\n            crate::cpu::fatal_halt();\n        }\n    }",
        ),
        (
            "an earlier statement returns on exactly the failure condition (round 9)",
            "    if crate::shootdown::round_lock_held_by(core_id) {\n        crate::kprintln!",
            "    if crate::shootdown::round_lock_held_by(core_id) {\n        return;\n    }\n    if crate::shootdown::round_lock_held_by(core_id) {\n        crate::kprintln!",
        ),
        (
            "an earlier statement returns on an unrelated condition (round 9)",
            "    if crate::shootdown::round_lock_held_by(core_id) {\n        crate::kprintln!",
            "    if crate::shootdown::retry_pending() {\n        return;\n    }\n    if crate::shootdown::round_lock_held_by(core_id) {\n        crate::kprintln!",
        ),
        (
            "the branch returns from the helper instead of halting the core (round 7)",
            "        crate::cpu::fatal_halt();\n    }",
            "        if false {\n            crate::cpu::fatal_halt();\n        }\n        return;\n    }",
        ),
        (
            "the branch panics — the host lane's abort, no halt on the image (round 7)",
            "        crate::cpu::fatal_halt();\n    }",
            "        let _keep = || crate::cpu::fatal_halt();\n        panic!(\"lock order\");\n    }",
        ),
        (
            "the predicate is widened, keeping its call",
            "    if crate::shootdown::round_lock_held_by(core_id) {",
            "    if crate::shootdown::round_lock_held_by(core_id) && crate::shootdown::retry_pending() {",
        ),
        (
            "the halt survives but the branch becomes a debug_assert",
            "    if crate::shootdown::round_lock_held_by(core_id) {\n        crate::kprintln!(\"[kernel-entry] FATAL: lock order violated\");\n        crate::cpu::fatal_halt();\n    }",
            "    debug_assert!(!crate::shootdown::round_lock_held_by(core_id));\n    if false {\n        crate::cpu::fatal_halt();\n    }",
        ),
        (
            "the halt is kept but nested under an unrelated condition",
            "        crate::cpu::fatal_halt();\n    }",
            "        if crate::shootdown::retry_pending() {\n            crate::cpu::fatal_halt();\n        }\n    }",
        ),
        (
            "the halt is kept but is no longer the branch's last statement",
            "        crate::cpu::fatal_halt();\n    }",
            "        crate::cpu::fatal_halt();\n        crate::kprintln!(\"unreached\");\n    }",
        ),
        (
            "the halt is kept but moves above the branch, so the branch decides nothing",
            "    if crate::shootdown::round_lock_held_by(core_id) {\n        crate::kprintln!(\"[kernel-entry] FATAL: lock order violated\");\n        crate::cpu::fatal_halt();\n    }",
            "    let held = crate::shootdown::round_lock_held_by(core_id);\n    crate::cpu::fatal_halt();\n    if held {\n        crate::kprintln!(\"[kernel-entry] FATAL: lock order violated\");\n    }",
        ),
    ];
    for (what, from, to) in mutations {
        assert!(
            GOOD.contains(from),
            "build.rs self-check: tripwire mutation `{what}` does not apply"
        );
        let mutated = GOOD.replacen(from, to, 1);
        assert_ne!(
            mutated, GOOD,
            "build.rs self-check: tripwire mutation `{what}` is inert"
        );
        assert!(
            mutated.contains("fatal_halt("),
            "build.rs self-check: tripwire mutation `{what}` DELETED the halt; the mutation \
             must keep the token and break the relation"
        );
        if check(&mutated).is_ok() {
            panic!(
                "build.rs self-check: `release_surviving_tripwire_status` accepted a broken \
                 fixture: {what}"
            );
        }
    }
}

/// **PR #889 review round 2**: the VBAR tripwire's negated predicate, and the
/// polarity mutations that keep every token of it.  `2048` and a terminal halt
/// survive each of them; what changes is which boots halt.
fn verify_release_surviving_tripwire_polarity() {
    const GOOD: &str = r#"
pub fn install_exception_vectors() {
    let vbar = vector_base();
    if !vbar.is_multiple_of(2048) {
        crate::kprintln!("[boot] FATAL: exception vector table is not 2048-byte aligned");
        crate::cpu::fatal_halt();
    }
    crate::registers::write_vbar_el1(vbar);
}
"#;
    let check = |source: &str| -> Result<(), String> {
        let (_, code) = rust_code_views(source);
        release_surviving_tripwire_status(
            &code,
            "install_exception_vectors",
            "!vbar.is_multiple_of(2048)",
        )?;
        tripwire_dominates_protected_operation(&code, &RELEASE_SURVIVING_TRIPWIRES[1])
    };
    if let Err(why) = check(GOOD) {
        panic!("build.rs self-check: the good VBAR tripwire fixture was refused: {why}");
    }
    // PR #889 review round 8: the shape `install_exception_vectors` actually
    // has — the branch and the write under the image's own `#[cfg]` block,
    // beside an `extern` block — is accepted, and the same branch under any
    // other attribute, or under a runtime `cfg!` condition, is not: a
    // fixture thinner than the file it stands for would have accepted the
    // top-level rule without ever exercising the block descent.
    const GOOD_UNDER_IMAGE_CFG: &str = r#"
pub fn install_exception_vectors() {
    #[cfg(target_arch = "aarch64")]
    {
        extern "C" {
            static __exception_vectors: u8;
        }
        let vbar = &raw const __exception_vectors as u64;
        if !vbar.is_multiple_of(2048) {
            crate::kprintln!("[boot] FATAL: exception vector table is not 2048-byte aligned");
            crate::cpu::fatal_halt();
        }
        crate::registers::write_vbar_el1(vbar);
    }
}
"#;
    if let Err(why) = check(GOOD_UNDER_IMAGE_CFG) {
        panic!(
            "build.rs self-check: the VBAR tripwire under the image's `#[cfg]` block was \
             refused: {why}"
        );
    }
    let block_mutations: [(&str, &str, &str); 3] = [
        (
            "the block's attribute gains a feature gate the image may not carry",
            "    #[cfg(target_arch = \"aarch64\")]\n    {",
            "    #[cfg(all(target_arch = \"aarch64\", feature = \"strict_vectors\"))]\n    {",
        ),
        (
            "the block's attribute is negated",
            "    #[cfg(target_arch = \"aarch64\")]\n    {",
            "    #[cfg(not(target_arch = \"aarch64\"))]\n    {",
        ),
        (
            "the block becomes a runtime condition",
            "    #[cfg(target_arch = \"aarch64\")]\n    {",
            "    if cfg!(target_arch = \"aarch64\") {",
        ),
    ];
    for (what, from, to) in block_mutations {
        assert!(
            GOOD_UNDER_IMAGE_CFG.contains(from),
            "build.rs self-check: VBAR block mutation `{what}` does not apply"
        );
        let mutated = GOOD_UNDER_IMAGE_CFG.replacen(from, to, 1);
        assert_ne!(
            mutated, GOOD_UNDER_IMAGE_CFG,
            "build.rs self-check: VBAR block mutation `{what}` is inert"
        );
        assert!(
            mutated.contains("2048")
                && mutated.contains("fatal_halt(")
                && mutated.contains("aarch64"),
            "build.rs self-check: VBAR block mutation `{what}` DELETED a token; the mutation \
             must keep the tokens and break the relation"
        );
        if check(&mutated).is_ok() {
            panic!(
                "build.rs self-check: `release_surviving_tripwire_status` accepted a VBAR \
                 tripwire under a block that may not execute: {what}"
            );
        }
    }
    // PR #889 review round 6: the branch is intact and halts; it no longer
    // dominates the VBAR write.
    let dominance_mutations: [(&str, &str, &str); 3] = [
        (
            "the branch is nested under a dead condition",
            "    if !vbar.is_multiple_of(2048) {\n        crate::kprintln!(\"[boot] FATAL: exception vector table is not 2048-byte aligned\");\n        crate::cpu::fatal_halt();\n    }\n",
            "    if false {\n        if !vbar.is_multiple_of(2048) {\n            crate::kprintln!(\"[boot] FATAL: exception vector table is not 2048-byte aligned\");\n            crate::cpu::fatal_halt();\n        }\n    }\n",
        ),
        (
            "the branch moves below the VBAR write it exists to precede",
            "    if !vbar.is_multiple_of(2048) {\n        crate::kprintln!(\"[boot] FATAL: exception vector table is not 2048-byte aligned\");\n        crate::cpu::fatal_halt();\n    }\n    crate::registers::write_vbar_el1(vbar);\n",
            "    crate::registers::write_vbar_el1(vbar);\n    if !vbar.is_multiple_of(2048) {\n        crate::kprintln!(\"[boot] FATAL: exception vector table is not 2048-byte aligned\");\n        crate::cpu::fatal_halt();\n    }\n",
        ),
        (
            "a second, unguarded VBAR write is added after the guarded one",
            "    crate::registers::write_vbar_el1(vbar);\n}",
            "    crate::registers::write_vbar_el1(vbar);\n}\n\npub fn install_exception_vectors_again(vbar: u64) {\n    crate::registers::write_vbar_el1(vbar);\n}",
        ),
    ];
    for (what, from, to) in dominance_mutations {
        assert!(
            GOOD.contains(from),
            "build.rs self-check: VBAR dominance mutation `{what}` does not apply"
        );
        let mutated = GOOD.replacen(from, to, 1);
        assert_ne!(
            mutated, GOOD,
            "build.rs self-check: VBAR dominance mutation `{what}` is inert"
        );
        assert!(
            mutated.contains("2048") && mutated.contains("fatal_halt("),
            "build.rs self-check: VBAR dominance mutation `{what}` DELETED a token; the \
             mutation must keep the tokens and break the relation"
        );
        let verdict = check(&mutated);
        if what.starts_with("a second") {
            // A write in ANOTHER function is outside the pin's function and is
            // not this pin's to refuse; the pinned function still passes.  The
            // case documents the scanner's scope rather than a refusal.
            assert!(
                verdict.is_ok(),
                "build.rs self-check: a write outside the pinned function was refused"
            );
        } else if verdict.is_ok() {
            panic!(
                "build.rs self-check: `tripwire_dominates_protected_operation` accepted a VBAR \
                 tripwire that does not dominate the write: {what}"
            );
        }
    }
    let mutations: [(&str, &str, &str); 6] = [
        (
            "the alignment predicate is reversed: aligned boots halt, misaligned ones proceed",
            "    if !vbar.is_multiple_of(2048) {",
            "    if vbar.is_multiple_of(2048) {",
        ),
        (
            "the branch is kept whole but wrapped under a further condition (round 8)",
            "    if !vbar.is_multiple_of(2048) {\n        crate::kprintln!(\"[boot] FATAL: exception vector table is not 2048-byte aligned\");\n        crate::cpu::fatal_halt();\n    }\n",
            "    if crate::boot::strict_vectors() {\n        if !vbar.is_multiple_of(2048) {\n            crate::kprintln!(\"[boot] FATAL: exception vector table is not 2048-byte aligned\");\n            crate::cpu::fatal_halt();\n        }\n    }\n",
        ),
        (
            "an earlier statement returns on exactly the failure condition (round 9)",
            "    if !vbar.is_multiple_of(2048) {\n        crate::kprintln!",
            "    if !vbar.is_multiple_of(2048) {\n        return;\n    }\n    if !vbar.is_multiple_of(2048) {\n        crate::kprintln!",
        ),
        (
            "the branch returns instead of halting, so the misaligned VBAR is written (round 7)",
            "        crate::cpu::fatal_halt();\n    }",
            "        if false {\n            crate::cpu::fatal_halt();\n        }\n        return;\n    }",
        ),
        (
            "the predicate is rewritten around the same constant with the wrong polarity",
            "    if !vbar.is_multiple_of(2048) {",
            "    if vbar % 2048 == 0 {",
        ),
        (
            "the halt is kept but the condition is a stored, later-negated flag",
            "    if !vbar.is_multiple_of(2048) {",
            "    let aligned = vbar.is_multiple_of(2048);\n    if aligned {",
        ),
    ];
    for (what, from, to) in mutations {
        assert!(
            GOOD.contains(from),
            "build.rs self-check: VBAR tripwire mutation `{what}` does not apply"
        );
        let mutated = GOOD.replacen(from, to, 1);
        assert_ne!(
            mutated, GOOD,
            "build.rs self-check: VBAR tripwire mutation `{what}` is inert"
        );
        assert!(
            mutated.contains("2048") && mutated.contains("fatal_halt("),
            "build.rs self-check: VBAR tripwire mutation `{what}` DELETED a token; the \
             mutation must keep the tokens and break the relation"
        );
        if check(&mutated).is_ok() {
            panic!(
                "build.rs self-check: `release_surviving_tripwire_status` accepted a VBAR \
                 tripwire with the wrong polarity: {what}"
            );
        }
    }
}

/// **WS-RR RR5.9**: where a Lean symbol's declaration or definition sits, as
/// the scanner classifies it.
#[derive(Debug, PartialEq, Eq)]
struct LeanSymbolDeclaration {
    /// The Lean symbol declared or defined.
    symbol: String,
    /// Is this an `extern "C"` declaration or definition, or does it carry
    /// `#[no_mangle]`?  Either way it puts the Lean name in the linker's hands.
    linker_visible: bool,
    /// The verdict of the innermost decisive `cfg` region enclosing it:
    /// `Some(true)` when the enclosing `#[cfg(..)]` attributes **entail**
    /// `feature = "hw_target"` (the item is compiled only with the feature on),
    /// `Some(false)` when they entail its negation, `None` when the scanner can
    /// establish neither (`hw_target_region`).
    hw_target: Option<bool>,
}

/// **WS-RR RR5.9**: what one `cfg` predicate entails about `feature =
/// "hw_target"`.
///
/// Four entailments, every one **under-approximated**: `true` is an entailment
/// the evaluator established, `false` says only that it established none.  A
/// verdict built from them can therefore refuse a gate that is in fact sound —
/// `any(feature = "hw_target", feature = "hw_target")`, say — and can never
/// accept one that is not, which is the direction that fails closed.  The
/// combinators follow the `cfg` grammar (`not`, `all`, `any`); an atom other
/// than the feature itself entails nothing in either direction.
///
/// This replaced two substring tests (`contains("not(feature = \"hw_target\")")`
/// first, then `contains("feature = \"hw_target\"")`), which read the *token*
/// off the header and not the *predicate*: a `cfg_attr(feature = "hw_target",
/// ..)` — which gates nothing — and an `any(feature = "hw_target", ..)` — which
/// compiles the item without the feature — both carried the token and both
/// passed as a positive gate.  Presence is not a relation; the relation here is
/// entailment, and it is computed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct HwTargetEntailment {
    /// `P → hw_target`: the item exists only with the feature on.
    needs_hw: bool,
    /// `P → ¬hw_target`: the item exists only with the feature off.
    needs_not_hw: bool,
    /// `hw_target → P`: the feature on suffices for the item to exist.
    given_hw: bool,
    /// `¬hw_target → P`: the feature off suffices for the item to exist.
    given_not_hw: bool,
}

impl HwTargetEntailment {
    /// `true` (the empty conjunction): entailed by everything, entails nothing.
    const TRIVIAL: Self = Self {
        needs_hw: false,
        needs_not_hw: false,
        given_hw: true,
        given_not_hw: true,
    };

    /// The conjunction `all(self, other)`.
    fn and(self, other: Self) -> Self {
        Self {
            needs_hw: self.needs_hw || other.needs_hw,
            needs_not_hw: self.needs_not_hw || other.needs_not_hw,
            given_hw: self.given_hw && other.given_hw,
            given_not_hw: self.given_not_hw && other.given_not_hw,
        }
    }
}

/// **WS-RR RR5.9**: split `args` at the commas outside parentheses and string
/// literals — the arguments of one `cfg` combinator.
fn split_top_level_commas(args: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut in_string = false;
    let mut escaped = false;
    let mut start = 0usize;
    for (i, b) in args.bytes().enumerate() {
        if in_string {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_string = false;
            }
            continue;
        }
        match b {
            b'"' => in_string = true,
            b'(' => depth += 1,
            b')' => depth = depth.saturating_sub(1),
            b',' if depth == 0 => {
                out.push(&args[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(&args[start..]);
    out.into_iter()
        .map(str::trim)
        .filter(|a| !a.is_empty())
        .collect()
}

/// **WS-RR RR5.9**: the entailment of one `cfg` predicate (`hw_target_region`).
fn cfg_predicate_entailment(pred: &str) -> HwTargetEntailment {
    let pred = pred.trim();
    // `feature = "hw_target"`, whitespace-insensitively: the atom.
    let squeezed: String = pred.split_whitespace().collect();
    if squeezed == "feature=\"hw_target\"" {
        return HwTargetEntailment {
            needs_hw: true,
            needs_not_hw: false,
            given_hw: true,
            given_not_hw: false,
        };
    }
    let Some(open) = pred.find('(') else {
        return HwTargetEntailment::default();
    };
    if !pred.ends_with(')') {
        return HwTargetEntailment::default();
    }
    let head = pred[..open].trim();
    let args: Vec<HwTargetEntailment> = split_top_level_commas(&pred[open + 1..pred.len() - 1])
        .into_iter()
        .map(cfg_predicate_entailment)
        .collect();
    match head {
        // `¬P → hw` iff `¬hw → P`, and so on: the four entailments of a
        // negation are the four of its operand, read across the diagonal.
        "not" if args.len() == 1 => {
            let p = args[0];
            HwTargetEntailment {
                needs_hw: p.given_not_hw,
                needs_not_hw: p.given_hw,
                given_hw: p.needs_not_hw,
                given_not_hw: p.needs_hw,
            }
        }
        "all" => args
            .iter()
            .fold(HwTargetEntailment::TRIVIAL, |acc, p| acc.and(*p)),
        // A disjunction needs the feature only when every disjunct does, and
        // is given by the feature when any disjunct is.
        "any" => HwTargetEntailment {
            needs_hw: !args.is_empty() && args.iter().all(|p| p.needs_hw),
            needs_not_hw: !args.is_empty() && args.iter().all(|p| p.needs_not_hw),
            given_hw: args.iter().any(|p| p.given_hw),
            given_not_hw: args.iter().any(|p| p.given_not_hw),
        },
        _ => HwTargetEntailment::default(),
    }
}

/// **WS-RR RR5.9**: the predicates of the `#[cfg(..)]` attributes in one item
/// header, in order.  Only `cfg` — `cfg_attr` and every other attribute are
/// skipped, whatever they mention.
fn cfg_attribute_predicates(header: &str) -> Vec<&str> {
    let bytes = header.as_bytes();
    let mut out = Vec::new();
    let mut search = 0usize;
    while let Some(hit) = header[search..].find("#[") {
        let mut i = search + hit + 2;
        search = i;
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        let name_start = i;
        while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
            i += 1;
        }
        if &header[name_start..i] != "cfg" {
            continue;
        }
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() || bytes[i] != b'(' {
            continue;
        }
        let pred_start = i + 1;
        let mut depth = 0usize;
        let mut in_string = false;
        let mut escaped = false;
        let mut pred_end = None;
        let mut j = i;
        while j < bytes.len() {
            let b = bytes[j];
            if in_string {
                if escaped {
                    escaped = false;
                } else if b == b'\\' {
                    escaped = true;
                } else if b == b'"' {
                    in_string = false;
                }
            } else {
                match b {
                    b'"' => in_string = true,
                    b'(' => depth += 1,
                    b')' => {
                        depth -= 1;
                        if depth == 0 {
                            pred_end = Some(j);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            j += 1;
        }
        let Some(pred_end) = pred_end else { break };
        let mut k = pred_end + 1;
        while k < bytes.len() && bytes[k].is_ascii_whitespace() {
            k += 1;
        }
        if k < bytes.len() && bytes[k] == b']' {
            out.push(&header[pred_start..pred_end]);
        }
        search = pred_end + 1;
    }
    out
}

/// **WS-RR RR5.9**: the verdict of one item header — `Some(true)` when its
/// `cfg` attributes, conjoined, entail `feature = "hw_target"`, `Some(false)`
/// when they entail its negation, `None` when the evaluator can establish
/// neither (no `cfg`, a `cfg` that does not mention the feature, or one that
/// mentions it without deciding it).  A header entailing both is contradictory
/// — the item is never compiled — and is `None` too, so it satisfies nothing.
fn header_verdict(header: &str) -> Option<bool> {
    let preds = cfg_attribute_predicates(header);
    if preds.is_empty() {
        return None;
    }
    let e = preds
        .iter()
        .map(|p| cfg_predicate_entailment(p))
        .fold(HwTargetEntailment::TRIVIAL, HwTargetEntailment::and);
    match (e.needs_hw, e.needs_not_hw) {
        (true, false) => Some(true),
        (false, true) => Some(false),
        _ => None,
    }
}

/// **WS-RR RR5.9**: the `hw_target` cfg region enclosing byte `at`, or `None`.
///
/// Walks outward from `at`: first the *item header* ending at `at` (the text
/// back to the previous statement boundary, which carries the attributes of a
/// module-level item), then each enclosing block's own header, innermost first.
/// The first header with a decisive verdict (`header_verdict`) decides: a
/// `cfg` on an enclosing module or block gates everything inside it, and an
/// inner header whose `cfg` does not mention the feature leaves the decision
/// to the next one out.
///
/// `code` must be a comment-blanked view: a comment naming the feature would
/// otherwise gate an item that no attribute gates — the presence-versus-relation
/// mistake, in the direction that fails *open*.
fn hw_target_region(code: &str, strings_kept: &str, at: usize) -> Option<bool> {
    // **PR #889 review round 14**: the nesting is read from the **string-free**
    // view and the predicate's text from the aligned strings-kept one.  Walking
    // the kept view let a string literal supply both halves of the answer: a
    // `const DECOY: &str = r#"#[cfg(feature = "hw_target")] {"#;` above an
    // `extern "C"` block contributed a `{` the walk read as an enclosing block
    // and a `#[cfg]` the verdict read as that block's header, so an extern
    // compiled with no feature gate at all classified as `hw_target`-only.
    // Braces and attributes are structure; only the feature name is text.
    debug_assert_eq!(code.len(), strings_kept.len());
    // The span of the header of the construct whose body/text contains `pos`:
    // back to the previous statement boundary, located on the string-free view.
    fn header_span(code: &str, pos: usize) -> (usize, usize) {
        let bytes = code.as_bytes();
        let mut i = pos;
        while i > 0 {
            match bytes[i - 1] {
                b';' | b'{' | b'}' => break,
                _ => i -= 1,
            }
        }
        (i, pos)
    }
    // Sliced as bytes and read lossily: an offset that is a char boundary in
    // the blanked view can fall inside a multi-byte character preserved in the
    // kept one, and a panic in `build.rs` is a hard build failure.
    let verdict = |span: (usize, usize)| {
        let text = String::from_utf8_lossy(&strings_kept.as_bytes()[span.0..span.1]);
        header_verdict(&text)
    };
    if let Some(v) = verdict(header_span(code, at)) {
        return Some(v);
    }
    let bytes = code.as_bytes();
    let mut pos = at;
    loop {
        // The innermost unmatched `{` before `pos`.
        let mut depth = 0usize;
        let mut open = None;
        let mut i = pos;
        while i > 0 {
            i -= 1;
            match bytes[i] {
                b'}' => depth += 1,
                b'{' => {
                    if depth == 0 {
                        open = Some(i);
                        break;
                    }
                    depth -= 1;
                }
                _ => {}
            }
        }
        let open = open?;
        if let Some(v) = verdict(header_span(code, open)) {
            return Some(v);
        }
        pos = open;
    }
}

/// **WS-RR RR5.9**: does an item header put the item's name in the symbol
/// table?  The `extern` keyword (an `extern "C" fn`, or the header of the
/// `extern "C" { .. }` block a declaration sits in), or a `no_mangle` attribute
/// in either spelling — `#[no_mangle]` and the edition-2024 `#[unsafe(no_mangle)]`,
/// which the 2021 edition this crate builds under accepts as well.  Read as
/// whole words on the blanked view, not as substrings: an attribute *string*
/// is blanked before this sees it, and an identifier that merely contains the
/// letters is not the keyword.
fn header_is_linker_visible(header: &str) -> bool {
    contains_word(header, "extern") || contains_word(header, "no_mangle")
}

/// **WS-RR RR5.9**: `word` occurs in `text` as a whole identifier.
fn contains_word(text: &str, word: &str) -> bool {
    let bytes = text.as_bytes();
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut search = 0usize;
    while let Some(hit) = text[search..].find(word) {
        let at = search + hit;
        let end = at + word.len();
        search = end;
        if (at == 0 || !is_ident(bytes[at - 1])) && (end == bytes.len() || !is_ident(bytes[end])) {
            return true;
        }
    }
    false
}

/// **WS-RR RR5.9**: every declaration or definition of a Lean symbol in one
/// comment- and string-blanked source view, with where it sits.
///
/// A declaration is the symbol preceded by the `fn` keyword — the same
/// classification `lean_upcall_sites` uses to tell a declaration from a call,
/// so the two scanners cannot disagree about what a site is.  `linker_visible`
/// is true when the item is `extern` (an `extern "C" { … }` block's contents, or
/// an `extern "C" fn` definition) or carries `#[no_mangle]`: those are the forms
/// that put the Lean name in the symbol table, which is what RR5.8 confines to
/// `hw_target`.
fn lean_symbol_declarations(
    code: &str,
    strings_kept: &str,
    exports: &[&str],
) -> Vec<LeanSymbolDeclaration> {
    let bytes = code.as_bytes();
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut out = Vec::new();
    for symbol in exports {
        // `#[export_name = "<symbol>"]` (or `#[unsafe(export_name = ..)]`) puts
        // the *string* in the symbol table, whatever the item is called, so it
        // is a linker-visible declaration of the Lean symbol wherever it sits.
        // Read off the strings-kept view, where the name still exists.
        let needle = format!("\"{symbol}\"");
        let mut search = 0usize;
        while let Some(hit) = strings_kept[search..].find(&needle) {
            let at = search + hit;
            search = at + needle.len();
            let lead: String = strings_kept[..at]
                .chars()
                .rev()
                .take_while(|c| *c != '#')
                .collect::<String>()
                .chars()
                .rev()
                .filter(|c| !c.is_whitespace())
                .collect();
            if lead == "[export_name=" || lead == "[unsafe(export_name=" {
                out.push(LeanSymbolDeclaration {
                    symbol: (*symbol).to_string(),
                    linker_visible: true,
                    hw_target: hw_target_region(code, strings_kept, at),
                });
            }
        }
        let mut search = 0usize;
        while let Some(hit) = code[search..].find(*symbol) {
            let at = search + hit;
            let end = at + symbol.len();
            search = end;
            if (at > 0 && is_ident(bytes[at - 1])) || (end < bytes.len() && is_ident(bytes[end])) {
                continue;
            }
            let mut before = at;
            while before > 0 && matches!(bytes[before - 1], b' ' | b'\t' | b'\n' | b'\r') {
                before -= 1;
            }
            let declared = before >= 2
                && &code[before - 2..before] == "fn"
                && (before == 2 || !is_ident(bytes[before - 3]));
            if !declared {
                continue;
            }
            // The item's own header, plus — for a declaration inside an
            // `extern "C" { … }` block — that block's header.
            //
            // WS-BP BP8.1: the enclosing block is the innermost `{` still open
            // at the item, found by brace depth — not the character before the
            // item's own header, which is the *previous item's* `;` for every
            // item but a block's first.  Read that way, a second declaration in
            // one `extern` block had no enclosing header, classified as a plain
            // Rust function, and the gate refused a correctly gated extern.
            let header = {
                let mut i = before - 2;
                while i > 0 && !matches!(bytes[i - 1], b';' | b'{' | b'}') {
                    i -= 1;
                }
                let own = &code[i..before];
                let mut enclosing = String::new();
                let mut depth = 0usize;
                let mut open = None;
                let mut k = i;
                while k > 0 {
                    k -= 1;
                    match bytes[k] {
                        b'}' => depth += 1,
                        b'{' if depth == 0 => {
                            open = Some(k);
                            break;
                        }
                        b'{' => depth -= 1,
                        _ => {}
                    }
                }
                if let Some(block_open) = open {
                    let mut j = block_open;
                    while j > 0 && !matches!(bytes[j - 1], b';' | b'{' | b'}') {
                        j -= 1;
                    }
                    enclosing.push_str(&code[j..block_open]);
                }
                format!("{enclosing}\n{own}")
            };
            out.push(LeanSymbolDeclaration {
                symbol: (*symbol).to_string(),
                linker_visible: header_is_linker_visible(&header),
                // The cfg attributes' *text* is read from the strings-kept
                // view, byte-aligned with this one — `feature = "hw_target"`
                // is a string literal the blanked view has erased — while the
                // brace nesting that decides which attribute governs this
                // declaration is read from the blanked one (round 14).
                hw_target: hw_target_region(code, strings_kept, at),
            });
        }
    }
    out
}

/// **PR #889 review round 12**: a Lean symbol may not be declared under an
/// *alias*.  `#[link_name = "lean_x"] fn upcall();` makes the linker demand
/// `lean_x` while every scanner here reads the Rust name: the readiness
/// derivation collects HAL externs by their `lean_` prefix (`upcall` has
/// none), and `lean_upcall_sites` resolves calls by the symbol's own
/// identifier (the call goes through `upcall`).  The seam would be invisible
/// to both — no gate attributed, no table entry demanded — which is the same
/// unattributable-reference class the scanner already refuses for a Lean
/// symbol taken as a value.  A `link_name` for a *non*-Lean symbol is
/// untouched; the rule is that a Lean entry is declared under its own name.
///
/// Returned as `(path, symbol)` pairs; read over the comment-blanked view for
/// the attribute and the strings-kept view for its value, which are
/// byte-aligned.
fn lean_link_name_aliases(
    views: &[(String, String, String)],
    exports: &[&str],
) -> Vec<(String, String)> {
    let mut found = Vec::new();
    for (path, code, strings_kept) in views {
        let bytes = code.as_bytes();
        let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
        let mut search = 0usize;
        while let Some(hit) = code[search..].find("link_name") {
            let at = search + hit;
            let end = at + "link_name".len();
            search = end;
            if (at > 0 && is_ident(bytes[at - 1])) || (end < bytes.len() && is_ident(bytes[end])) {
                continue;
            }
            // The attribute's value is the first string literal before the
            // attribute list closes.  Bounded by that `]` so a `link_name`
            // outside an attribute cannot borrow a later string.
            let limit = match code[end..].find(']') {
                Some(offset) => end + offset,
                None => continue,
            };
            let Some(open) = strings_kept[end..limit].find('"') else {
                continue;
            };
            let start = end + open + 1;
            let Some(close) = strings_kept[start..limit].find('"') else {
                continue;
            };
            let value = &strings_kept[start..start + close];
            if is_hal_declared_lean_symbol(value) || exports.contains(&value) {
                found.push((path.clone(), value.to_string()));
            }
        }
    }
    found
}

/// Token-preserving self-check for `lean_link_name_aliases`: every rejected
/// case keeps a plain `extern "C"` declaration and adds the alias; every
/// accepted case keeps the `link_name` attribute and points it elsewhere.
/// Token-preserving self-check for `extern_block_openings`: every case keeps
/// the `extern` keyword and the declaration and varies only the **spelling of
/// the ABI**, which is the relation the substring search got wrong (PR #889
/// review round 17).  The two rejected cases keep the keyword and put it in a
/// position that opens no block.
fn verify_extern_block_resolver() {
    let cases: [(&str, &str, bool); 8] = [
        (
            "the canonical spelling opens a block",
            "extern \"C\" {\n    fn lean_ghost();\n}\n",
            true,
        ),
        (
            "a raw ABI literal is the same block",
            "extern r\"C\" {\n    fn lean_ghost();\n}\n",
            true,
        ),
        (
            "a hashed raw ABI literal is the same block",
            "extern r#\"C\"# {\n    fn lean_ghost();\n}\n",
            true,
        ),
        (
            "an omitted ABI defaults to `\"C\"` and still declares symbols",
            "extern {\n    fn lean_ghost();\n}\n",
            true,
        ),
        (
            "another ABI declares symbols the linker must resolve just the same",
            "extern \"C-unwind\" {\n    fn lean_ghost();\n}\n",
            true,
        ),
        (
            "`unsafe extern` is the 2024 spelling of the same block",
            "unsafe extern \"C\" {\n    fn lean_ghost();\n}\n",
            true,
        ),
        (
            "an `extern \"C\" fn` definition is not a block",
            "pub extern \"C\" fn lean_ghost() {\n    let x = 1;\n}\n",
            false,
        ),
        (
            "`extern crate` opens no block",
            "extern crate alloc;\nfn lean_ghost() {}\n",
            false,
        ),
    ];
    for (name, source, opens) in cases {
        let (_, code) = rust_code_views(source);
        assert_eq!(
            !extern_block_openings(&code).is_empty(),
            opens,
            "build.rs self-check: `extern_block_openings` read the case wrongly: {name}"
        );
        // The two consumers must agree with it: a block's declaration is
        // collected and blanked, a non-block's is neither.
        assert_eq!(
            extern_block_declarations(&code).contains(&"lean_ghost".to_string()),
            opens,
            "build.rs self-check: `extern_block_declarations` read the case wrongly: {name}"
        );
        assert_eq!(
            !blank_extern_blocks(&code).contains("lean_ghost"),
            opens,
            "build.rs self-check: `blank_extern_blocks` read the case wrongly: {name}"
        );
    }
    // PR #889 review round 25: a raw-identifier declaration names the same
    // linker symbol as the bare spelling, so it is the same seam and must join
    // the readiness set.  The mutation KEEPS the block, the `fn` and the name
    // and only escapes it — which collected `r`, a name no `lean_` test can
    // match, so the seam left the set and its call needed no guard.
    {
        let (_, raw_code) = rust_code_views("extern \"C\" {\n    fn r#lean_raw(x: u64);\n}\n");
        assert!(
            extern_block_declarations(&raw_code).contains(&"lean_raw".to_string()),
            "build.rs self-check: a raw-identifier `extern` declaration left the \
             readiness seam set"
        );
        // ...and a function-pointer *type* in a parameter list declares no
        // symbol, so the refusal above is a bound rather than a rejection of
        // every `fn ` the scan meets.
        let (_, ptr_code) =
            rust_code_views("extern \"C\" {\n    fn lean_takes(cb: extern \"C\" fn (u64));\n}\n");
        assert_eq!(
            extern_block_declarations(&ptr_code),
            vec!["lean_takes"],
            "build.rs self-check: a function-pointer parameter type was read as a \
             declaration"
        );
        // ...and `enclosing_fn_span`, the sibling that asks the same question
        // of a *definition*, reads the escape too: the body span was always
        // right, but the name it is reported under keys every allowlist entry,
        // exemption and gate attribution.
        let raw_def = "fn r#lean_raw() {\n    let token = 1;\n}\n";
        assert_eq!(
            enclosing_fn_name(raw_def, raw_def.find("let token").unwrap()).as_deref(),
            Some("lean_raw"),
            "build.rs self-check: a raw-identifier `fn` definition was named with its \
             escape"
        );
    }
}

fn verify_lean_link_name_scanner() {
    let exports = ["lean_alpha"];
    let cases: [(&str, &str, bool); 6] = [
        (
            "an alias of a Lean export is refused",
            "extern \"C\" {\n    #[link_name = \"lean_alpha\"]\n    fn upcall(a: u64) -> u32;\n}\n",
            true,
        ),
        (
            "the `unsafe(..)` spelling is the same attribute",
            "extern \"C\" {\n    #[unsafe(link_name = \"lean_alpha\")]\n    fn upcall(a: u64) -> u32;\n}\n",
            true,
        ),
        (
            "an alias of a `lean_`-prefixed symbol the Lean tree has not exported yet",
            "extern \"C\" {\n    #[link_name = \"lean_kernel_main\"]\n    fn boot();\n}\n",
            true,
        ),
        (
            "an alias of a symbol that is not a Lean entry is allowed",
            "extern \"C\" {\n    #[link_name = \"memcpy\"]\n    fn my_memcpy(a: u64);\n}\n",
            false,
        ),
        (
            "a commented-out alias aliases nothing",
            "extern \"C\" {\n    // #[link_name = \"lean_alpha\"]\n    fn lean_alpha(a: u64) -> u32;\n}\n",
            false,
        ),
        (
            "the attribute quoted in a string literal is text",
            "const DOC: &str = \"#[link_name = \\\"lean_alpha\\\"]\";\n",
            false,
        ),
    ];
    for (name, source, refused) in cases {
        let (strings_kept, code) = rust_code_views(source);
        let views = vec![("fixture.rs".to_string(), code, strings_kept)];
        let found = !lean_link_name_aliases(&views, &exports).is_empty();
        assert_eq!(
            found, refused,
            "build.rs self-check: `lean_link_name_aliases` read the case wrongly: {name}"
        );
    }
}

/// **WS-RR RR5.9**: no Lean symbol is declared, defined or exported outside a
/// `hw_target` region.
///
/// The second half of the finding RR5.6/RR5.7 close.  The readiness gate decides
/// whether a Lean call *executes*; it says nothing about whether the call path is
/// *compiled*, and both seams declared their Lean `extern` under
/// `#[cfg(not(test))]` — so `cargo build -p sele4n-hal`, the default host
/// profile, compiled a call to a bare-metal symbol nothing on the host provides,
/// and `cargo test` linked one into every test binary through a `#[no_mangle]`
/// stub.  Two rules, both structural:
///
///   * a **linker-visible** form (an `extern "C"` declaration or definition, or
///     any `#[no_mangle]` item) may exist only under
///     `#[cfg(feature = "hw_target")]`; and
///   * a plain Rust definition of the same name — a host-lane stand-in — may
///     exist only under `#[cfg(not(feature = "hw_target"))]`, so it cannot
///     shadow the real entry point on hardware.
///
/// Calls are not this scanner's business: `scan_lean_upcalls_readiness_gated`
/// owns them, and a call to a symbol declared only under `hw_target` is a
/// compile error on any other configuration.
fn lean_extern_gating_status(
    views: &[(String, String, String)],
    exports: &[&str],
) -> Result<usize, String> {
    let mut checked = 0usize;
    for (path, code, strings_kept) in views {
        for decl in lean_symbol_declarations(code, strings_kept, exports) {
            checked += 1;
            let LeanSymbolDeclaration {
                symbol,
                linker_visible,
                hw_target,
            } = decl;
            match (linker_visible, hw_target) {
                (true, Some(true)) => {}
                (false, Some(false)) => {}
                (true, _) => {
                    return Err(format!(
                        "`{path}` declares or exports the Lean symbol `{symbol}` outside \
                         `#[cfg(feature = \"hw_target\")]`.  An `extern \"C\"` declaration or a \
                         `#[no_mangle]` definition puts a bare-metal kernel entry point in the \
                         linker's hands on every configuration that compiles it — including the \
                         default host profile, which has nothing to resolve it against.  Gate the \
                         item on `feature = \"hw_target\"`; a host lane needs a plain Rust \
                         stand-in under `cfg(not(feature = \"hw_target\"))`, not an `extern`"
                    ));
                }
                (false, _) => {
                    return Err(format!(
                        "`{path}` defines a plain Rust function named after the Lean symbol \
                         `{symbol}` outside `#[cfg(not(feature = \"hw_target\"))]`.  A host-lane \
                         stand-in must be confined to the host lane, or it shadows the real \
                         entry point in a build that links the kernel"
                    ));
                }
            }
        }
    }
    Ok(checked)
}

/// **WS-RR RR5.9**: token-preserving self-check for `lean_extern_gating_status`.
///
/// Every mutation **keeps** the tokens a presence check would look for — the
/// `extern "C"`, the symbol name, and the literal `hw_target` — and breaks only
/// the *relation* the scanner is about: which cfg region the item sits in, and
/// whether the item is linker-visible there.  A fixture that mutated by deleting
/// the gate would be survived by any scanner that merely greps for it, which is
/// the failure mode CLAUDE.md's "test a gate by breaking the relation" rule
/// names.
///
/// The fixture is no thinner than the real sources: it carries a gated `extern`
/// block, a gated `extern` nested two blocks deep (the `timer.rs` shape), a
/// negation-gated host stand-in, and a comment naming the feature — so a
/// scanner reading the raw text rather than the comment-blanked view fails the
/// last case.
fn verify_lean_extern_gating_scanner() {
    const GOOD: &str = r#"
#[cfg(feature = "hw_target")]
extern "C" {
    fn lean_alpha(x: u64) -> u64;
}

#[cfg(not(feature = "hw_target"))]
unsafe fn lean_alpha(_x: u64) -> u64 {
    0
}

fn beta_seam(core: usize) {
    #[cfg(feature = "hw_target")]
    {
        if crate::lean_ready::lean_ready(core) {
            extern "C" {
                fn lean_beta(core_id: u64);
            }
            unsafe { lean_beta(core as u64) };
        }
    }
}

#[cfg(all(feature = "hw_target", target_arch = "aarch64"))]
extern "C" {
    fn lean_gamma() -> u64;
}

#[cfg(not(feature = "hw_target"))]
fn lean_gamma() -> u64 {
    0
}
"#;
    let exports = ["lean_alpha", "lean_beta", "lean_gamma"];
    let check = |source: &str| -> Result<usize, String> {
        let (kept, blanked) = rust_code_views(source);
        lean_extern_gating_status(&[("fixture.rs".to_string(), blanked, kept)], &exports)
    };
    match check(GOOD) {
        Ok(5) => {}
        Ok(n) => panic!(
            "build.rs self-check: the good extern-gating fixture classified {n} declarations, \
             expected 5 (the gated extern, the host stand-in, the nested extern, the \
             `all`-gated extern and its stand-in)"
        ),
        Err(why) => {
            panic!("build.rs self-check: the good extern-gating fixture was refused: {why}")
        }
    }
    // PR #889 review round 14: a *string literal* may not supply the nesting
    // or the attribute.  The decoy keeps a real, ungated `extern "C"` block and
    // adds text above it that looks like a gate; on the strings-kept view the
    // walk read the decoy's `{` as an enclosing block and its `#[cfg]` as that
    // block's header, and the ungated extern classified as `hw_target`-only.
    const DECOY: &str = "const D: &str = r#\"#[cfg(feature = \"hw_target\")] {\"#;\n\
                         extern \"C\" {\n    fn lean_alpha(x: u64) -> u64;\n}\n";
    match check(DECOY) {
        Err(_) => {}
        Ok(n) => panic!(
            "build.rs self-check: a string literal supplied the cfg nesting — an ungated \
             `extern \"C\"` block classified as gated ({n} declarations checked)"
        ),
    }
    // WS-BP BP8.1: a declaration that is not its block's first item is still
    // inside the block — two cfg-selected entries in one gated `extern` block
    // both classify as linker-visible under `hw_target`, and the same block
    // ungated refuses both.
    const MULTI: &str = "#[cfg(feature = \"hw_target\")]\n\
                         extern \"C\" {\n    #[cfg(not(feature = \"x\"))]\n    \
                         fn lean_alpha(x: u64) -> u64;\n    #[cfg(feature = \"x\")]\n    \
                         fn lean_beta(x: u64) -> u64;\n}\n";
    match check(MULTI) {
        Ok(2) => {}
        Ok(n) => panic!(
            "build.rs self-check: a two-item gated extern block classified {n} \
             declarations, expected 2"
        ),
        Err(why) => panic!(
            "build.rs self-check: the second item of a gated extern block was refused: {why}"
        ),
    }
    match check(&MULTI.replacen("#[cfg(feature = \"hw_target\")]\n", "", 1)) {
        Err(_) => {}
        Ok(n) => panic!(
            "build.rs self-check: an ungated two-item extern block was accepted ({n} \
             declarations checked)"
        ),
    }
    // ...and the same text as *code* still gates the block, so the fix did not
    // simply stop reading attributes.
    const REAL: &str = "#[cfg(feature = \"hw_target\")]\n\
                        extern \"C\" {\n    fn lean_alpha(x: u64) -> u64;\n}\n";
    match check(REAL) {
        Ok(1) => {}
        Ok(n) => panic!(
            "build.rs self-check: a genuinely gated extern classified {n} declarations, \
             expected 1"
        ),
        Err(why) => panic!(
            "build.rs self-check: a genuinely gated extern was refused after the round-14 \
             view change: {why}"
        ),
    }
    let mutations: [(&str, &str, &str); 12] = [
        (
            "the extern keeps its cfg but the gate becomes a different feature",
            "#[cfg(feature = \"hw_target\")]\nextern \"C\" {\n    fn lean_alpha",
            "#[cfg(feature = \"host_tools\")]\nextern \"C\" {\n    fn lean_alpha",
        ),
        (
            "the extern keeps the literal `hw_target` but under its negation",
            "#[cfg(feature = \"hw_target\")]\nextern \"C\" {\n    fn lean_alpha",
            "#[cfg(not(feature = \"hw_target\"))]\nextern \"C\" {\n    fn lean_alpha",
        ),
        (
            "the host stand-in keeps its body but loses the negated gate",
            "#[cfg(not(feature = \"hw_target\"))]\nunsafe fn lean_alpha",
            "unsafe fn lean_alpha",
        ),
        (
            "the host stand-in stays negation-gated but becomes linker-visible",
            "#[cfg(not(feature = \"hw_target\"))]\nunsafe fn lean_alpha",
            "#[cfg(not(feature = \"hw_target\"))]\n#[no_mangle]\nunsafe fn lean_alpha",
        ),
        (
            "the nested extern keeps every enclosing block but the outer gate moves off it",
            "    #[cfg(feature = \"hw_target\")]\n    {\n        if crate::lean_ready",
            "    {\n        if crate::lean_ready",
        ),
        (
            "the gate is present only as a comment",
            "#[cfg(feature = \"hw_target\")]\nextern \"C\" {\n    fn lean_alpha",
            "// #[cfg(feature = \"hw_target\")]\nextern \"C\" {\n    fn lean_alpha",
        ),
        (
            "the extern keeps the literal in a `cfg_attr`, which gates nothing",
            "#[cfg(feature = \"hw_target\")]\nextern \"C\" {\n    fn lean_alpha",
            "#[cfg_attr(feature = \"hw_target\", allow(dead_code))]\nextern \"C\" {\n    fn lean_alpha",
        ),
        (
            "the extern's gate becomes an `any` the feature does not decide",
            "#[cfg(feature = \"hw_target\")]\nextern \"C\" {\n    fn lean_alpha",
            "#[cfg(any(feature = \"hw_target\", feature = \"host_tools\"))]\nextern \"C\" {\n    \
             fn lean_alpha",
        ),
        (
            "the host stand-in's negation wraps an `all` the feature does not decide",
            "#[cfg(not(feature = \"hw_target\"))]\nunsafe fn lean_alpha",
            "#[cfg(not(all(feature = \"hw_target\", feature = \"host_tools\")))]\nunsafe fn lean_alpha",
        ),
        (
            "the `all`-gated extern keeps every conjunct but under `any`",
            "#[cfg(all(feature = \"hw_target\", target_arch = \"aarch64\"))]\nextern \"C\" {\n    \
             fn lean_gamma",
            "#[cfg(any(feature = \"hw_target\", target_arch = \"aarch64\"))]\nextern \"C\" {\n    \
             fn lean_gamma",
        ),
        (
            "the host stand-in stays negation-gated but becomes linker-visible through the \
             edition-2024 attribute spelling",
            "#[cfg(not(feature = \"hw_target\"))]\nunsafe fn lean_alpha",
            "#[cfg(not(feature = \"hw_target\"))]\n#[unsafe(no_mangle)]\nunsafe fn lean_alpha",
        ),
        (
            "a host item of another name is exported under the Lean symbol's name",
            "#[cfg(not(feature = \"hw_target\"))]\nfn lean_gamma() -> u64 {",
            "#[cfg(not(feature = \"hw_target\"))]\n#[export_name = \"lean_gamma\"]\nfn \
             host_gamma() -> u64 {",
        ),
    ];
    for (what, from, to) in mutations {
        assert!(
            GOOD.contains(from),
            "build.rs self-check: extern-gating mutation `{what}` does not apply"
        );
        let mutated = GOOD.replacen(from, to, 1);
        assert_ne!(
            mutated, GOOD,
            "build.rs self-check: extern-gating mutation `{what}` is inert"
        );
        assert!(
            mutated.contains("hw_target"),
            "build.rs self-check: extern-gating mutation `{what}` DELETED the token; the \
             mutation must keep it and break the relation"
        );
        if check(&mutated).is_ok() {
            panic!(
                "build.rs self-check: `lean_extern_gating_status` accepted a broken fixture: \
                 {what}"
            );
        }
    }
}

/// One call from HAL Rust into a Lean-emitted symbol, as the scanner found it.
#[derive(Debug, PartialEq, Eq)]
struct LeanUpcallSite {
    /// The `fn` whose brace-matched body holds the call.
    enclosing_fn: String,
    /// The Lean symbol called.
    symbol: String,
    /// Whether a readiness guard on the executing PE dominates the call
    /// (`readiness_guard_dominates`).
    gated: bool,
    /// Whether the call sits inside the argument of a
    /// `crate::kernel_entry::with_kernel_entry(` call in the same body
    /// (`kernel_entry_bracket_encloses`) — the kernel's Lean runtime runs one
    /// core at a time, and that bracket is what makes it so.
    entry_locked: bool,
}

/// Every reference to a Lean-emitted symbol in `code` — a strings-blanked
/// code view — for `symbol` in `exports`, resolved to the call it stands for
/// and attributed to its enclosing function.
///
/// A declaration (`fn symbol(` inside an `extern "C"` block) or a definition
/// (a host-lane stub, `extern "C" fn symbol(`) is not a call: the token is
/// present but nothing is invoked, which is the presence-versus-relation
/// mistake the PR #887 review found in the classifier scanner.  A call at
/// module scope cannot be attributed and is an error, so it fails closed.
///
/// **PR #887 review round 6: a reference that is not a call is an error
/// too.**  The round-3 scanner looked for the spelling `symbol(`, so
/// `let invoke = lean_x; unsafe { invoke(1) }` produced no site at all — the
/// aliased upcall was in neither inventory and the build passed.  Every
/// whole-identifier occurrence of an exported symbol is now classified: a
/// declaration or definition is skipped, a call (the name followed by `(`)
/// is attributed, and anything else — a `let` alias, a function-pointer
/// argument, a cast, a `use` re-export — is refused, because a readiness
/// gate cannot be attributed to a value that escapes.  Call the symbol
/// directly, under the gate.
fn lean_upcall_sites(code: &str, exports: &[&str]) -> Result<Vec<LeanUpcallSite>, String> {
    let bytes = code.as_bytes();
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut sites = Vec::new();
    for symbol in exports {
        let mut search = 0usize;
        while let Some(hit) = code[search..].find(*symbol) {
            let at = search + hit;
            let end = at + symbol.len();
            search = end;
            // Whole identifier: neither `not_lean_x` nor `lean_x2` is `lean_x`.
            if (at > 0 && is_ident(bytes[at - 1])) || (end < bytes.len() && is_ident(bytes[end])) {
                continue;
            }
            // A declaration or definition is `fn` followed by the name.
            let mut before = at;
            while before > 0 && matches!(bytes[before - 1], b' ' | b'\t' | b'\n' | b'\r') {
                before -= 1;
            }
            let declared = before >= 2
                && &code[before - 2..before] == "fn"
                && (before == 2 || !is_ident(bytes[before - 3]));
            if declared {
                continue;
            }
            // A call is the name followed by `(`; any other reference escapes.
            let mut after = end;
            while after < bytes.len() && matches!(bytes[after], b' ' | b'\t' | b'\n' | b'\r') {
                after += 1;
            }
            if after >= bytes.len() || bytes[after] != b'(' {
                let excerpt: String = code[at..].chars().take(48).collect();
                return Err(format!(
                    "the Lean symbol `{symbol}` is referenced at byte {at} without being \
                     called (`{excerpt}…`).  An alias, a function pointer, a cast or a \
                     re-export cannot be attributed to a readiness gate; call the symbol \
                     directly, under the gate"
                ));
            }
            let Some((enclosing_fn, open, _)) = enclosing_fn_span(code, at) else {
                return Err(format!(
                    "call to the Lean symbol `{symbol}` at byte {at} is not inside any \
                     function, so its readiness gate cannot be attributed"
                ));
            };
            let gated = readiness_guard_dominates(code, open, at);
            let entry_locked = kernel_entry_bracket_encloses(code, open, at);
            sites.push(LeanUpcallSite {
                enclosing_fn,
                symbol: (*symbol).to_string(),
                gated,
                entry_locked,
            });
        }
    }
    Ok(sites)
}

/// The canonical spelling of the kernel-entry bracket a Lean upcall runs in.
/// A contract on code this crate writes, not a parser: an alias, a `use`, or
/// the bare `with_kernel_entry(` spelling does not count, so a new seam writes
/// the bracket this way or fails the build.
const KERNEL_ENTRY_BRACKET: &str = "crate::kernel_entry::with_kernel_entry(";

/// Does the argument list of a [`KERNEL_ENTRY_BRACKET`] call in the body that
/// opens at `body_open` contain the call at `call`?  The span is the
/// bracket's own parenthesised argument list, so a call after the bracket
/// closes — or in a bracket closed before it — is not enclosed.
fn kernel_entry_bracket_encloses(code: &str, body_open: usize, call: usize) -> bool {
    let Some(body_close) = matching_close_brace(code, body_open) else {
        return false;
    };
    let body = &code[body_open..body_close];
    let mut search = 0usize;
    while let Some(hit) = body[search..].find(KERNEL_ENTRY_BRACKET) {
        let at = body_open + search + hit;
        search += hit + KERNEL_ENTRY_BRACKET.len();
        let paren = at + KERNEL_ENTRY_BRACKET.len() - 1;
        if let Some(close) = matching_close_paren(code, paren) {
            if paren < call && call < close {
                return true;
            }
        }
    }
    false
}

/// The slots of the exerciser's per-core kernel-entry tally
/// (`kernel_entry::entered_sites`): one per bracket site, and the last for an
/// entry from a site the table does not list.
const KERNEL_ENTRY_SITE_SLOTS: usize = 16;

/// The line of every [`KERNEL_ENTRY_BRACKET`] call in `code`, a strings-blanked
/// code view of the file at `path`, in order.  Every other whole-identifier
/// reference to `with_kernel_entry` is refused: an alias, a `use` or a bare
/// call is an entry the table would not name, so it fails closed.  The one
/// file excepted is the bracket's own (`src/kernel_entry.rs`), whose
/// definition and unit tests (everything from its `mod tests`) are not entry
/// sites; a reference there before its tests is refused too.
fn kernel_entry_bracket_sites(path: &str, code: &str) -> Result<Vec<u32>, String> {
    const NAME: &str = "with_kernel_entry";
    let prefix = &KERNEL_ENTRY_BRACKET[..KERNEL_ENTRY_BRACKET.len() - NAME.len() - 1];
    let own = path == "src/kernel_entry.rs";
    let tests_from = if own { code.find("mod tests {") } else { None };
    let mut lines = Vec::new();
    for at in whole_word_offsets(code, NAME) {
        let end = at + NAME.len();
        if code
            .as_bytes()
            .get(end)
            .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
        {
            continue;
        }
        if own && code[..at].trim_end().ends_with("pub fn") {
            continue;
        }
        if own && tests_from.is_some_and(|t| at > t) {
            continue;
        }
        let start = at.checked_sub(prefix.len());
        let bracket = start.filter(|s| code[*s..].starts_with(KERNEL_ENTRY_BRACKET));
        let Some(start) = bracket else {
            let excerpt: String = code[at.saturating_sub(24)..].chars().take(64).collect();
            return Err(format!(
                "`{NAME}` is referenced at byte {at} other than as `{KERNEL_ENTRY_BRACKET}` \
                 (`{excerpt}…`); the kernel-entry site table names only the canonical \
                 bracket, so write the entry that way"
            ));
        };
        lines.push(1 + code[..start].matches('\n').count() as u32);
    }
    Ok(lines)
}

/// **The kernel-entry site table**, derived from the code: every
/// [`KERNEL_ENTRY_BRACKET`] call under `src/`, as `(path, line)`, written to
/// `OUT_DIR/kernel_entry_sites.rs` for the allocation exerciser, which tallies
/// each entry by its bracket's caller location and prints the sites each
/// measured reading entered; the host-side heap gate requires every
/// production site to be entered by a measured reading.
fn emit_kernel_entry_sites() {
    let mut sources: Vec<std::path::PathBuf> = Vec::new();
    collect_rust_sources(std::path::Path::new("src"), &mut sources);
    sources.sort();
    let mut sites: Vec<(String, u32)> = Vec::new();
    for source in &sources {
        let path = source.to_string_lossy().replace('\\', "/");
        let contents = std::fs::read_to_string(source)
            .unwrap_or_else(|e| panic!("kernel-entry site table: failed to read {path}: {e}"));
        let (_, code) = rust_code_views(&contents);
        match kernel_entry_bracket_sites(&path, &code) {
            Ok(lines) => sites.extend(lines.into_iter().map(|line| (path.clone(), line))),
            Err(e) => panic!("kernel-entry site table: `{path}`: {e}"),
        }
    }
    assert!(
        !sites.is_empty(),
        "kernel-entry site table: no `{KERNEL_ENTRY_BRACKET}` call under src/; an empty \
         table would leave every entry unattributed"
    );
    assert!(
        sites.len() < KERNEL_ENTRY_SITE_SLOTS,
        "kernel-entry site table: {} sites, the exerciser's tally holds {}; raise \
         KERNEL_ENTRY_SITE_SLOTS",
        sites.len(),
        KERNEL_ENTRY_SITE_SLOTS - 1
    );
    let mut table = format!(
        "pub const KERNEL_ENTRY_SITE_SLOTS: usize = {KERNEL_ENTRY_SITE_SLOTS};\n\
         pub const KERNEL_ENTRY_SITES: [(&str, u32); {}] = [\n",
        sites.len()
    );
    for (path, line) in &sites {
        table.push_str(&format!("    ({path:?}, {line}),\n"));
    }
    table.push_str("];\n");
    let out_dir = std::env::var("OUT_DIR").expect("cargo sets OUT_DIR for every build script");
    let out = std::path::Path::new(&out_dir).join("kernel_entry_sites.rs");
    std::fs::write(&out, table).unwrap_or_else(|e| {
        panic!(
            "kernel-entry site table: cannot write {}: {e}",
            out.display()
        )
    });
    // The table's whole path, so the include names it in one literal-free
    // `env!` rather than a `concat!` (which the TLBI gate cannot read).
    println!(
        "cargo:rustc-env=SELE4N_KERNEL_ENTRY_SITES={}",
        out.display()
    );
}

/// The site table's scanner, held to its relation: a canonical bracket is a
/// site at its line, a bare call or an alias is refused, and the bracket's own
/// definition and tests are not sites.
fn verify_kernel_entry_bracket_sites() {
    let (_, good) = rust_code_views(
        "fn a() {\n    let r = crate::kernel_entry::with_kernel_entry(0, || 1);\n}\n",
    );
    assert_eq!(kernel_entry_bracket_sites("src/a.rs", &good), Ok(vec![2]));
    let (_, mention) = rust_code_views(
        "fn a() {\n    // with_kernel_entry\n    let s = \"crate::kernel_entry::with_kernel_entry(\";\n}\n",
    );
    assert_eq!(kernel_entry_bracket_sites("src/a.rs", &mention), Ok(vec![]));
    for bad in [
        "fn a() { with_kernel_entry(0, || 1); }\n",
        "use crate::kernel_entry::with_kernel_entry;\n",
        "fn a() { let f = crate::kernel_entry::with_kernel_entry; }\n",
    ] {
        let (_, code) = rust_code_views(bad);
        assert!(
            kernel_entry_bracket_sites("src/a.rs", &code).is_err(),
            "kernel-entry site table: accepted {bad:?}"
        );
    }
    let (_, own) = rust_code_views(
        "pub fn with_kernel_entry<F>(c: usize, f: F) {}\nmod tests {\n    fn t() { with_kernel_entry(0, || ()); }\n}\n",
    );
    assert_eq!(
        kernel_entry_bracket_sites("src/kernel_entry.rs", &own),
        Ok(vec![])
    );
    let (_, own_bare) = rust_code_views(
        "pub fn with_kernel_entry<F>(c: usize, f: F) {}\nfn x() { with_kernel_entry(0, || ()); }\n",
    );
    assert!(kernel_entry_bracket_sites("src/kernel_entry.rs", &own_bare).is_err());
}

const IRQ_MASK_CALL: &str = "crate::interrupts::disable_interrupts()";
const IRQ_RESTORE_CALL: &str = "crate::interrupts::restore_interrupts(";

/// Every whole-identifier occurrence of `needle` in `hay`, as byte offsets.
fn whole_word_offsets(hay: &str, needle: &str) -> Vec<usize> {
    let bytes = hay.as_bytes();
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut out = Vec::new();
    let mut search = 0usize;
    while let Some(hit) = hay[search..].find(needle) {
        let at = search + hit;
        search = at + needle.len();
        if at > 0 && is_ident(bytes[at - 1]) {
            continue;
        }
        out.push(at);
    }
    out
}

/// A thread-context upcall seam's body masks IRQs, takes the kernel-entry
/// bracket, and restores the mask it saved — in that order, as a relation:
/// `let <saved> = crate::interrupts::disable_interrupts();` exactly once,
/// before the one [`KERNEL_ENTRY_BRACKET`] opens, and
/// `crate::interrupts::restore_interrupts(<saved>)` exactly once, after that
/// bracket's argument list closes.  A restore of another value, a mask taken
/// after the bracket opens, or a restore inside it, keeps every token and
/// breaks the relation, and each is refused.
fn irq_mask_encloses_bracket(code: &str, fn_name: &str) -> Result<(), String> {
    let heads = whole_word_offsets(code, &format!("fn {fn_name}("));
    let [head] = heads.as_slice() else {
        return Err(format!(
            "expected one `fn {fn_name}`, found {}",
            heads.len()
        ));
    };
    let open =
        fn_body_open_brace(code, *head).ok_or_else(|| format!("`fn {fn_name}` has no body"))?;
    let close = matching_close_brace(code, open)
        .ok_or_else(|| format!("`fn {fn_name}`'s body does not close"))?;
    let body = &code[open..close];
    let one = |needle: &str| -> Result<usize, String> {
        let hits = whole_word_offsets(body, needle);
        match hits.as_slice() {
            [at] => Ok(*at),
            _ => Err(format!(
                "`fn {fn_name}` must contain `{needle}` exactly once, found {}",
                hits.len()
            )),
        }
    };
    let mask = one(IRQ_MASK_CALL)?;
    let bracket = one(KERNEL_ENTRY_BRACKET)?;
    let restore = one(IRQ_RESTORE_CALL)?;
    let bracket_paren = bracket + KERNEL_ENTRY_BRACKET.len() - 1;
    let bracket_close = matching_close_paren(body, bracket_paren)
        .ok_or_else(|| format!("`fn {fn_name}`'s kernel-entry bracket does not close"))?;
    if mask >= bracket {
        return Err(format!(
            "`fn {fn_name}` masks IRQs after the kernel-entry bracket opens; the bracket \
             must be taken with IRQs masked"
        ));
    }
    if restore <= bracket_close {
        return Err(format!(
            "`fn {fn_name}` restores the IRQ mask before the kernel-entry bracket closes"
        ));
    }
    // The saved value: the `let` binding whose initializer is the mask call.
    let line_start = body[..mask].rfind([';', '{', '}']).map_or(0, |i| i + 1);
    let binding = body[line_start..mask].trim();
    let saved = binding
        .strip_prefix("let ")
        .and_then(|rest| rest.strip_suffix('='))
        .map(str::trim)
        .filter(|name| {
            !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
        .ok_or_else(|| {
            format!(
                "`fn {fn_name}`'s IRQ mask is not bound by `let <saved> = {IRQ_MASK_CALL};`, \
                 so the restore cannot be tied to it"
            )
        })?;
    let arg_open = restore + IRQ_RESTORE_CALL.len() - 1;
    let arg_close = matching_close_paren(body, arg_open)
        .ok_or_else(|| format!("`fn {fn_name}`'s IRQ restore does not close"))?;
    let arg = body[arg_open + 1..arg_close].trim();
    if arg != saved {
        return Err(format!(
            "`fn {fn_name}` restores `{arg}`, not the `{saved}` its mask saved"
        ));
    }
    Ok(())
}

/// The kernel-entry bracket check and the thread-context IRQ-mask check,
/// each held to token-preserving mutations before the tree is scanned.
fn verify_kernel_entry_bracket_scanner() {
    let (_, good) = rust_code_views(
        "fn seam(c: usize) -> u64 {\n    extern \"C\" {\n        fn lean_x(a: u64) -> u64;\n    }\n    \
         let saved = crate::interrupts::disable_interrupts();\n    \
         let w = crate::kernel_entry::with_kernel_entry(c, || unsafe { lean_x(1) });\n    \
         crate::interrupts::restore_interrupts(saved);\n    w\n}\n",
    );
    assert!(
        irq_mask_encloses_bracket(&good, "seam").is_ok(),
        "kernel-entry bracket self-check: a masked, bracketed, restored seam was refused"
    );
    let open = fn_body_open_brace(&good, good.find("fn seam").unwrap()).unwrap();
    let call = good.find("lean_x(1)").unwrap();
    assert!(
        kernel_entry_bracket_encloses(&good, open, call),
        "kernel-entry bracket self-check: a call inside the bracket read as outside it"
    );
    let cases: &[(&str, &str)] = &[
        (
            "the mask taken after the bracket opens",
            "fn seam(c: usize) -> u64 {\n    let w = crate::kernel_entry::with_kernel_entry(c, || \
             {\n        let saved = crate::interrupts::disable_interrupts();\n        \
             crate::interrupts::restore_interrupts(saved);\n        unsafe { lean_x(1) }\n    });\n    \
             w\n}\n",
        ),
        (
            "the restore inside the bracket",
            "fn seam(c: usize) -> u64 {\n    let saved = crate::interrupts::disable_interrupts();\n    \
             let w = crate::kernel_entry::with_kernel_entry(c, || {\n        \
             crate::interrupts::restore_interrupts(saved);\n        unsafe { lean_x(1) }\n    });\n    \
             w\n}\n",
        ),
        (
            "a restore of another value",
            "fn seam(c: usize) -> u64 {\n    let saved = crate::interrupts::disable_interrupts();\n    \
             let w = crate::kernel_entry::with_kernel_entry(c, || unsafe { lean_x(1) });\n    \
             crate::interrupts::restore_interrupts(0);\n    let _ = saved;\n    w\n}\n",
        ),
        (
            "the mask discarded rather than bound",
            "fn seam(c: usize) -> u64 {\n    let _ = 0;\n    crate::interrupts::disable_interrupts();\n    \
             let w = crate::kernel_entry::with_kernel_entry(c, || unsafe { lean_x(1) });\n    \
             crate::interrupts::restore_interrupts(saved);\n    w\n}\n",
        ),
    ];
    for (what, source) in cases {
        let (_, code) = rust_code_views(source);
        assert!(
            irq_mask_encloses_bracket(&code, "seam").is_err(),
            "kernel-entry bracket self-check: {what} was accepted"
        );
    }
    let (_, after) = rust_code_views(
        "fn seam(c: usize) -> u64 {\n    crate::kernel_entry::with_kernel_entry(c, || 0);\n    \
         unsafe { lean_x(1) }\n}\n",
    );
    let open = fn_body_open_brace(&after, after.find("fn seam").unwrap()).unwrap();
    assert!(
        !kernel_entry_bracket_encloses(&after, open, after.find("lean_x").unwrap()),
        "kernel-entry bracket self-check: a call after the bracket closed read as inside it"
    );
    let (_, bare) = rust_code_views(
        "fn seam(c: usize) -> u64 {\n    with_kernel_entry(c, || unsafe { lean_x(1) })\n}\n",
    );
    let open = fn_body_open_brace(&bare, bare.find("fn seam").unwrap()).unwrap();
    assert!(
        !kernel_entry_bracket_encloses(&bare, open, bare.find("lean_x").unwrap()),
        "kernel-entry bracket self-check: the non-canonical bare spelling was accepted"
    );
}

/// Does a readiness check **control** the call at `call`?  Textual precedence
/// is not control: `let _ = lean_ready(c);` precedes a call it does not guard,
/// and an `if lean_ready(c) { … }` block closed before the call guards nothing
/// after it (PR #887 review round 3).  Two shapes count, both read off the
/// brace structure of the strings-blanked view:
///
///   * `if <cond> {` where `<cond>` contains `lean_ready(`, is not negated and
///     joins nothing with `||`, and the call sits inside that block — the
///     true branch dominates the call;
///   * `if !lean_ready(…) { … }` whose block diverges (`return`, `panic!`,
///     `fatal_halt(`, `unreachable!`) and closes before the call — the
///     fail-closed early exit dominates everything after it.
///
/// Anything else — a `match`, a `while`, a stored boolean, a disjunction — is
/// not recognised and reads as ungated, which is the fail-closed direction.
///
/// **Round 4 (PR #887): the relation is on statements, not on a region.**
/// The first cut of this function resolved the guard's block and then looked
/// for a divergence *token* inside it, and accepted any condition without
/// `||` as entailing readiness — a region-scoped presence check, which
/// `if !lean_ready(c) { if retry { return; } }` and
/// `if lean_ready(c) == false { … }` both passed.  Now the negated guard's
/// block must END in a diverging top-level statement
/// (`top_level_statements` + `statement_diverges`), and the positive guard's
/// condition must be a conjunction one of whose conjuncts is exactly the
/// `lean_ready(…)` call (`ready_condition_argument`): no comparison, no `!`,
/// no `||` anywhere.
///
/// **Round 6 (PR #887): the guard is the executing PE's.**  Both shapes
/// require the call's argument to name the executing core
/// (`ready_argument_is_executing_core`): `lean_ready(0)` on core 1 gates the
/// wrong core, and a parameter is whatever the caller sent.
fn readiness_guard_dominates(code: &str, body_open: usize, call: usize) -> bool {
    let bytes = code.as_bytes();
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    // PR #889 review round 9: an unqualified `lean_ready(…)` is the gate only
    // where this file resolves it to `crate::lean_ready::lean_ready`.
    let allow_bare = bare_ready_call_resolves(code);
    let mut search = body_open;
    while let Some(hit) = code[search..call].find("lean_ready(") {
        let gate = search + hit;
        search = gate + "lean_ready(".len();
        // Whole identifier: `mark_lean_ready(` is not the check.
        if gate > 0 && is_ident(bytes[gate - 1]) {
            continue;
        }
        let Some(if_at) = enclosing_if_keyword(code, body_open, gate) else {
            continue;
        };
        let Some(block_open) = block_open_after(code, gate) else {
            continue;
        };
        let Some(block_close) = matching_close_brace(code, block_open) else {
            continue;
        };
        let cond = code[if_at + 2..block_open].trim();
        // PR #887 review round 6: the guard must be the EXECUTING PE's — its
        // argument resolves to `current_core_id_from_tpidr()` inline, through
        // a `let` bound from it, or through an `assert_eq!` against it, in a
        // statement that dominates the guard.  `lean_ready(0)` on core 1 is a
        // gate on the wrong core, and a parameter is whatever the caller sent.
        let names_executing_core =
            |arg: &str| ready_argument_is_executing_core(code, body_open, if_at, arg);
        if let Some(arg) = negated_ready_call_argument(cond, allow_bare) {
            if !names_executing_core(arg) {
                continue;
            }
            let statements = top_level_statements(code, block_open, block_close);
            let last_diverges = statements
                .last()
                .map(|&(lo, hi)| statement_diverges(&code[lo..hi]))
                .unwrap_or(false);
            if last_diverges && block_close < call {
                return true;
            }
        } else if let Some(arg) = ready_condition_argument(cond, allow_bare) {
            if names_executing_core(arg) && block_open < call && call < block_close {
                return true;
            }
        }
    }
    false
}

/// PR #887 review round 6: does `arg` — the argument of a `lean_ready(…)`
/// guard whose `if` sits at `guard_at` inside the function body opening at
/// `body_open` — name the **executing PE**?  Three structural forms are
/// accepted, and nothing else:
///
///   * the call `crate::per_cpu::current_core_id_from_tpidr()` itself
///     (optionally path-shortened, cast with `as`, parenthesised);
///   * an identifier bound by a `let` whose initializer is that call, in a
///     statement that **dominates** the guard — a top-level statement of the
///     function body or of a block enclosing the guard, ending before it;
///   * an identifier compared to that call by an `assert_eq!` in such a
///     dominating statement (`debug_assert_eq!` is not accepted: a check that
///     release builds compile out guarantees nothing on hardware).
///
/// A parameter, a literal, a value from another module, or a binding in a
/// sibling block reads as *not* the executing core — the fail-closed
/// direction.  So does an identifier whose TPIDR binding a later dominating
/// statement shadows or reassigns: the last verdict wins
/// (`executing_core_verdict`).
fn ready_argument_is_executing_core(
    code: &str,
    body_open: usize,
    guard_at: usize,
    arg: &str,
) -> bool {
    if is_tpidr_core_expression(arg) {
        return true;
    }
    let ident = strip_cast_and_parens(arg);
    if ident.is_empty()
        || !ident
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return false;
    }
    let Some(body_close) = matching_close_brace(code, body_open) else {
        return false;
    };
    let mut verdict = false;
    for (lo, hi) in dominating_statements(code, body_open, body_close, guard_at) {
        if let Some(latest) = executing_core_verdict(&code[lo..hi], ident) {
            verdict = latest;
        }
    }
    verdict
}

/// Is `expr`, after parentheses and a trailing `as <type>` are stripped, a
/// call of `current_core_id_from_tpidr()`?
fn is_tpidr_core_expression(expr: &str) -> bool {
    matches!(
        strip_cast_and_parens(expr),
        "crate::per_cpu::current_core_id_from_tpidr()"
            | "per_cpu::current_core_id_from_tpidr()"
            | "current_core_id_from_tpidr()"
    )
}

/// `expr` without enclosing parentheses and without trailing `as <type>`
/// casts.
fn strip_cast_and_parens(expr: &str) -> &str {
    let mut e = expr.trim();
    loop {
        if e.starts_with('(') && e.ends_with(')') && matching_close_paren(e, 0) == Some(e.len() - 1)
        {
            e = e[1..e.len() - 1].trim();
            continue;
        }
        if let Some(at) = e.rfind(" as ") {
            let cast = e[at + 4..].trim();
            if !cast.is_empty() && cast.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                e = e[..at].trim();
                continue;
            }
        }
        return e;
    }
}

/// What the top-level statement `statement` says about `ident` as the
/// executing core.  `Some(true)`: it binds `ident` to
/// `current_core_id_from_tpidr()` (`let ident = …;`, typed or not, `mut` or
/// not) or validates it against that call (`assert_eq!(ident, …)` in either
/// order; `debug_assert_eq!` is not accepted, since a check release builds
/// compile out guarantees nothing on hardware).  `Some(false)`: it binds or
/// assigns `ident` to anything else — a shadowing `let`, a destructuring
/// pattern naming it, a plain or compound assignment.  `None`: it does not
/// touch `ident`.  Leading attribute lines (`#[cfg(…)]`) are skipped.  The
/// verdict that counts is the LAST one among the statements dominating the
/// guard (`ready_argument_is_executing_core`), so a shadow or a reassignment
/// after the TPIDR binding reads as not the executing core.
fn executing_core_verdict(statement: &str, ident: &str) -> Option<bool> {
    let text = strip_leading_attributes(statement.trim());
    let text = text.trim().trim_end_matches(';').trim();
    if let Some((pattern, init)) = let_binding_parts(text) {
        if word_occurrences(pattern, ident) == 0 {
            return None;
        }
        return Some(pattern == ident && is_tpidr_core_expression(init));
    }
    if let Some(rest) = strip_word_prefix(text, ident) {
        let rest = rest.trim_start();
        let assigns = (rest.starts_with('=') && !rest.starts_with("=="))
            || ["+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="]
                .iter()
                .any(|op| rest.starts_with(op));
        if assigns {
            return Some(false);
        }
    }
    if let Some(rest) = text.strip_prefix("assert_eq!") {
        if rest.starts_with('(') {
            let close = matching_close_paren(text, "assert_eq!".len())?;
            let inner = &text["assert_eq!(".len()..close];
            let parts = split_top_level(inner, ",");
            if parts.len() >= 2 {
                let a = strip_cast_and_parens(parts[0]);
                let b = strip_cast_and_parens(parts[1]);
                if (a == ident && is_tpidr_core_expression(b))
                    || (b == ident && is_tpidr_core_expression(a))
                {
                    return Some(true);
                }
            }
        }
    }
    None
}

/// `text` without its leading attribute lines (`#[…]`, one or more).
fn strip_leading_attributes(text: &str) -> &str {
    let mut t = text.trim_start();
    while t.starts_with("#[") {
        match t.find(']') {
            Some(end) => t = t[end + 1..].trim_start(),
            None => return t,
        }
    }
    t
}

/// `text` after a leading whole-word `word`, if it starts with one.
fn strip_word_prefix<'a>(text: &'a str, word: &str) -> Option<&'a str> {
    let rest = text.strip_prefix(word)?;
    match rest.bytes().next() {
        Some(b) if b.is_ascii_alphanumeric() || b == b'_' => None,
        _ => Some(rest),
    }
}

/// `let <pattern>[: <type>] = <init>` split into the pattern (without `mut`
/// and without its type annotation) and the initializer (without a trailing
/// `;`).  `None` when `text` is not a `let` binding with an initializer.
fn let_binding_parts(text: &str) -> Option<(&str, &str)> {
    let rest = strip_word_prefix(text.trim(), "let")?.trim_start();
    let bytes = rest.as_bytes();
    let mut depth = 0i32;
    let mut eq = None;
    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b'=' if depth == 0
                && bytes.get(i + 1) != Some(&b'=')
                && bytes.get(i + 1) != Some(&b'>')
                && (i == 0 || !matches!(bytes[i - 1], b'!' | b'<' | b'>' | b'=')) =>
            {
                eq = Some(i);
                break;
            }
            _ => {}
        }
    }
    let eq = eq?;
    let lhs = rest[..eq].trim();
    let lhs = strip_word_prefix(lhs, "mut")
        .map(str::trim_start)
        .unwrap_or(lhs);
    let lb = lhs.as_bytes();
    let mut cut = lhs.len();
    let mut depth = 0i32;
    for i in 0..lb.len() {
        match lb[i] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b':' if depth == 0 && lb.get(i + 1) != Some(&b':') && (i == 0 || lb[i - 1] != b':') => {
                cut = i;
                break;
            }
            _ => {}
        }
    }
    let pattern = lhs[..cut].trim();
    let init = rest[eq + 1..].trim().trim_end_matches(';').trim();
    Some((pattern, init))
}

/// The position of `word` among the elements of the tuple `text` — `Some(0)`
/// when `text` is `word` itself — or `None` when it is neither.
fn tuple_index_of(text: &str, word: &str) -> Option<usize> {
    let t = text.trim();
    if t == word {
        return Some(0);
    }
    if !t.starts_with('(') || matching_close_paren(t, 0) != Some(t.len() - 1) {
        return None;
    }
    split_top_level(&t[1..t.len() - 1], ",")
        .iter()
        .position(|element| element.trim() == word)
}

/// Whole-word occurrences of `word` in `text`: an occurrence bounded on both
/// sides by non-identifier bytes.  Round 6 (PR #887): the count is how a
/// scanner asks "is this the ONLY consumer" — a binding plus one scrutinee is
/// two, and a comparison, a copy or a shadow is a third.
fn word_occurrences(text: &str, word: &str) -> usize {
    let bytes = text.as_bytes();
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut count = 0usize;
    let mut search = 0usize;
    while let Some(hit) = text[search..].find(word) {
        let at = search + hit;
        let end = at + word.len();
        search = end;
        let bounded =
            (at == 0 || !is_ident(bytes[at - 1])) && (end >= bytes.len() || !is_ident(bytes[end]));
        if bounded {
            count += 1;
        }
    }
    count
}

/// `text` with every run of whitespace collapsed to one space.
fn collapse_whitespace(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The statements that **dominate** position `at` inside the block
/// `code[body_open..=body_close]`: at every nesting level from the body
/// inward, the top-level statements that end before `at`, descending only
/// into the block statement that contains `at`.  A statement in a sibling
/// block is not returned — it need not have run.
fn dominating_statements(
    code: &str,
    body_open: usize,
    body_close: usize,
    at: usize,
) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut open = body_open;
    let mut close = body_close;
    loop {
        let statements = top_level_statements(code, open, close);
        let mut container: Option<(usize, usize)> = None;
        for &(lo, hi) in &statements {
            if hi <= at {
                out.push((lo, hi));
            } else if lo <= at && at < hi {
                container = Some((lo, hi));
                break;
            }
        }
        let Some((lo, hi)) = container else {
            break;
        };
        let Some(inner_open) = block_open_after(code, lo) else {
            break;
        };
        if inner_open >= at || inner_open >= hi {
            break;
        }
        let Some(inner_close) = matching_close_brace(code, inner_open) else {
            break;
        };
        if !(inner_open < at && at < inner_close) {
            break;
        }
        open = inner_open;
        close = inner_close;
    }
    out
}

/// **PR #889 review round 9**: the offset of the first readiness-gate call in
/// `body` — the qualified path always, the bare spelling only where the file
/// resolves it (`allow_bare`).
fn gate_call_offset(body: &str, allow_bare: bool) -> Option<usize> {
    let qualified = body.find("lean_ready::lean_ready(");
    if !allow_bare {
        return qualified;
    }
    let bare = {
        let bytes = body.as_bytes();
        let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b':';
        let mut search = 0usize;
        loop {
            match body[search..].find("lean_ready(") {
                Some(hit) => {
                    let at = search + hit;
                    search = at + "lean_ready(".len();
                    if at == 0 || !is_ident(bytes[at - 1]) {
                        break Some(at);
                    }
                }
                None => break None,
            }
        }
    };
    match (qualified, bare) {
        (Some(q), Some(b)) => Some(q.min(b)),
        (q, b) => q.or(b),
    }
}

/// **PR #889 review round 9**: does an UNQUALIFIED `lean_ready(…)` in this
/// file resolve to the real gate?
///
/// The scanners matched the bare spelling, so a same-scope
/// `fn lean_ready(_: usize) -> bool { true }` satisfied every readiness
/// question — the argument-provenance check still found TPIDR, the seam
/// stayed in `LEAN_READY_GATED_SEAMS`, and a not-ready PE entered Lean
/// through a predicate that is not the gate.  A name is not a resolution.
///
/// A bare call counts only when the file *imports* the gate
/// (`use crate::lean_ready::lean_ready`, alone or in a braced group) and
/// defines no `fn lean_ready` of its own.  Every live call site in this crate
/// writes the path in full, so the strict reading costs nothing; the import
/// form is admitted because refusing a legitimate Rust idiom would push a
/// future author to the bare spelling this refuses.
/// **PR #889 review round 16**: the readiness gate must be called by its
/// **qualified path**, `crate::lean_ready::lean_ready(..)`.  Bare-name support
/// is gone, so this is now a constant `false`.
///
/// Rounds 9, 15 and 16 each taught this predicate one more way a bare name can
/// denote something other than the gate — a same-scope `fn`, a `let` closure,
/// an `as` alias, a destructuring `let (lean_ready, _) = …` — and the space of
/// Rust binding forms that shadow an imported name is unbounded, so the
/// enumeration could never be finished.  The contract removes the question
/// instead: an absolute path cannot be shadowed by any local binding, and
/// **every** guard in this HAL already writes it that way, so the rule costs
/// the tree nothing and costs a future author one `use` line they no longer
/// need.  The parameter stays plumbed through the scanners so the shape of the
/// question — "may a bare call count here?" — remains visible at each site.
fn bare_ready_call_resolves(_file: &str) -> bool {
    false
}

/// The argument of the bare readiness call a positive guard's condition
/// carries, when the condition entails readiness: no `||`, and a conjunction
/// (`&&` at depth zero) one of whose conjuncts is exactly the call.
///
/// `allow_bare` says whether an unqualified spelling resolves to the gate in
/// the file the condition came from (`bare_ready_call_resolves`).
fn ready_condition_argument(cond: &str, allow_bare: bool) -> Option<&str> {
    if cond.contains("||") {
        return None;
    }
    split_top_level(cond, "&&")
        .into_iter()
        .find_map(|part| bare_ready_call_argument(part, allow_bare))
}

/// The argument of `!lean_ready(…)` when `cond` is exactly that.
fn negated_ready_call_argument(cond: &str, allow_bare: bool) -> Option<&str> {
    cond.trim()
        .strip_prefix('!')
        .and_then(|rest| bare_ready_call_argument(rest, allow_bare))
}

/// If `expr` is exactly a `lean_ready(<arg>)` call (path-qualified, or
/// unqualified where the file resolves it — `allow_bare`; optionally
/// parenthesised, balanced, nothing after the closing parenthesis), its
/// argument text.
fn bare_ready_call_argument(expr: &str, allow_bare: bool) -> Option<&str> {
    let mut e = expr.trim();
    while e.starts_with('(') && e.ends_with(')') && matching_close_paren(e, 0) == Some(e.len() - 1)
    {
        e = e[1..e.len() - 1].trim();
    }
    let rest = e
        .strip_prefix("crate::lean_ready::lean_ready(")
        .or_else(|| e.strip_prefix("lean_ready::lean_ready("))
        .or_else(|| allow_bare.then(|| e.strip_prefix("lean_ready(")).flatten())?;
    let mut depth = 1i32;
    for (index, ch) in rest.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return rest[index + 1..]
                        .trim()
                        .is_empty()
                        .then_some(rest[..index].trim());
                }
            }
            _ => {}
        }
    }
    None
}

/// The `)` matching the `(` at `open` in `text`, if balanced.
fn matching_close_paren(text: &str, open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (index, ch) in text[open..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(open + index);
                }
            }
            _ => {}
        }
    }
    None
}

/// Split `text` on `sep` at parenthesis/bracket/brace depth zero.
fn split_top_level<'a>(text: &'a str, sep: &str) -> Vec<&'a str> {
    let bytes = text.as_bytes();
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            _ if depth == 0 && text[i..].starts_with(sep) => {
                parts.push(&text[start..i]);
                i += sep.len();
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    parts.push(&text[start..]);
    parts
}

/// The top-level statements of the block whose `{` is at `open` and whose
/// matching `}` is at `close`, as byte spans of the block's interior.  A
/// statement ends at a `;` at depth zero, or where a depth-zero brace block
/// closes and is not continued by `else`; a trailing `;` after such a block
/// belongs to that statement; a final expression without `;` is the last
/// statement.  Parentheses, brackets and braces are tracked, and the views
/// this runs on have strings and comments blanked, so no brace inside a
/// literal can unbalance the count.
///
/// This is the view every divergence and routing question is asked on: what
/// a block does *unconditionally* is what its top-level statements say, and a
/// token nested under a conditional inside it says nothing about that.
fn top_level_statements(code: &str, open: usize, close: usize) -> Vec<(usize, usize)> {
    top_level_statements_in(code, open + 1, close)
}

/// `top_level_statements` over an arbitrary interior `[start, end)`.
fn top_level_statements_in(code: &str, start: usize, end: usize) -> Vec<(usize, usize)> {
    let bytes = code.as_bytes();
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut paren = 0i32;
    let mut stmt_start = start;
    let mut i = start;
    while i < end {
        match bytes[i] {
            b'(' | b'[' => paren += 1,
            b')' | b']' => paren -= 1,
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 && paren == 0 {
                    let mut next = i + 1;
                    while next < end && bytes[next].is_ascii_whitespace() {
                        next += 1;
                    }
                    if !code[next.min(end)..end].starts_with("else") {
                        let stmt_end = if next < end && bytes[next] == b';' {
                            next + 1
                        } else {
                            i + 1
                        };
                        out.push((stmt_start, stmt_end));
                        stmt_start = stmt_end;
                        i = stmt_end;
                        continue;
                    }
                }
            }
            b';' if depth == 0 && paren == 0 => {
                out.push((stmt_start, i + 1));
                stmt_start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    if !code[stmt_start..end].trim().is_empty() {
        out.push((stmt_start, end));
    }
    out
}

/// **PR #889 review round 7**: does a top-level statement **halt the core**?
/// Only a call to `fatal_halt` — the release-surviving tripwires must end in
/// it, not in any divergence: a `return` from `assert_not_holding_round_lock`
/// hands control back to `acquire_kernel_entry`, which proceeds into the
/// acquire while the same core holds the round lock, recreating the deadlock
/// the tripwire exists to prevent; a `panic!` is the host lane's abort and no
/// halt at all on the image.  `statement_diverges` stays the right question
/// for the readiness guard, whose not-ready arm legitimately returns.
fn statement_halts(statement: &str) -> bool {
    let s = statement.trim().trim_end_matches(';').trim();
    s.starts_with("crate::cpu::fatal_halt(")
        || s.starts_with("cpu::fatal_halt(")
        || s.starts_with("fatal_halt(")
}

/// Does a top-level statement diverge unconditionally?  A `return`, a
/// `panic!`, an `unreachable!`, or a call to `fatal_halt` — the four forms the
/// HAL's fail-closed paths use.  A conditional that *contains* one does not:
/// `if retry { return; }` reaches the next statement when `retry` is false.
fn statement_diverges(statement: &str) -> bool {
    let s = statement.trim().trim_end_matches(';').trim();
    s == "return"
        || s.starts_with("return ")
        || s.starts_with("return(")
        || s.starts_with("panic!(")
        || s.starts_with("unreachable!(")
        || s.starts_with("crate::cpu::fatal_halt(")
        || s.starts_with("cpu::fatal_halt(")
        || s.starts_with("fatal_halt(")
}

/// The `if` whose condition contains `at`: the nearest preceding `if` token
/// with no statement boundary (`;`, `{`, `}`) between it and `at`.
fn enclosing_if_keyword(code: &str, lo: usize, at: usize) -> Option<usize> {
    let bytes = code.as_bytes();
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut i = at;
    while i > lo {
        i -= 1;
        match bytes[i] {
            b';' | b'{' | b'}' => return None,
            b'i' if code[i..].starts_with("if")
                && (i == 0 || !is_ident(bytes[i - 1]))
                && matches!(bytes.get(i + 2), Some(b' ' | b'(' | b'!' | b'\n' | b'\t')) =>
            {
                return Some(i);
            }
            _ => {}
        }
    }
    None
}

/// The `{` that opens the block of the condition containing `from`: the first
/// brace at parenthesis depth zero, with no `;` before it.
fn block_open_after(code: &str, from: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (index, ch) in code[from..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            ';' if depth == 0 => return None,
            '{' if depth == 0 => return Some(from + index),
            _ => {}
        }
    }
    None
}

/// The `}` matching the `{` at `open`.
fn matching_close_brace(code: &str, open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (index, ch) in code[open..].char_indices() {
        match ch {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(open + index);
                }
            }
            _ => {}
        }
    }
    None
}

/// The names declared as functions inside the `extern <abi>? { … }` blocks of
/// `code`.
///
/// PR #889 review round 17: the blocks come from `extern_block_openings`, so a
/// declaration in an `extern r"C" { … }` or `extern { … }` block is collected
/// too — before, such a block declared nothing as far as the readiness
/// derivation could see, and an upcall inside it needed no gate.
fn extern_block_declarations(code: &str) -> Vec<String> {
    let mut names = Vec::new();
    for (_, open) in extern_block_openings(code) {
        let end = matching_close_brace(code, open).unwrap_or(code.len());
        let block = &code[open..end];
        let mut inner = 0usize;
        while let Some(f) = block[inner..].find("fn ") {
            let at = inner + f;
            inner = at + 3;
            if at > 0
                && (block.as_bytes()[at - 1].is_ascii_alphanumeric()
                    || block.as_bytes()[at - 1] == b'_')
            {
                continue;
            }
            // PR #889 review round 25: `r#` is Rust's raw-identifier escape
            // and names the *same* linker symbol as the bare spelling, so
            // `fn r#lean_real();` declares `lean_real`.  Without it the scan
            // collected `r` — which does not start with `lean_`, so the seam
            // dropped out of the readiness set and its call needed no guard.
            // The sibling of the finding filed against the Python collector;
            // fixing one and not the other is the mistake round 14 named.
            let rest = block[at + 3..].trim_start();
            let ident = rest.strip_prefix("r#").unwrap_or(rest);
            let name: String = ident
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if name.is_empty() {
                // A `fn ` that names nothing is a function-pointer *type* in a
                // parameter list (`cb: extern "C" fn (u64)`), which declares no
                // symbol.  Anything else is a spelling this scan cannot read,
                // and a declaration it cannot read is a seam no readiness gate
                // is required for — so it stops the build rather than being
                // skipped.
                assert!(
                    rest.starts_with('('),
                    "build.rs: an `fn` inside an `extern` block whose name this scanner \
                     cannot read ({:?}) would declare a seam subject to no readiness \
                     gate.  Teach it that form, or write the declaration out.",
                    rest.chars().take(40).collect::<String>()
                );
            } else if !names.contains(&name) {
                names.push(name);
            }
        }
    }
    names
}

/// Every `@[export name]` under `dir`, recursively — the Lean-emitted symbol
/// set the HAL can call.
/// **PR #889 review round 9**: the exports of one Lean file, appended to
/// `out`.  Split out of `collect_lean_exports` so the library root
/// `SeLe4n.lean` — a file, not a directory entry under the tree — is read by
/// the same view and the same attribute parser.  A missing root is a hard
/// failure: it is the module the library is built from, and silently reading
/// no exports from it is the fail-open direction.
fn collect_lean_exports_from_file(path: &std::path::Path, out: &mut Vec<String>) {
    let contents = std::fs::read_to_string(path).unwrap_or_else(|e| {
        panic!(
            "Lean upcall scanner: cannot read the Lean library root at {}: {e} — it compiles \
             into the static library like any module, so an `@[export]` there must be subject \
             to the readiness gate",
            path.display()
        )
    });
    for name in lean_exports_in(&lean_code_view(&contents)) {
        if !out.contains(&name) {
            out.push(name);
        }
    }
}

fn collect_lean_exports(dir: &std::path::Path, out: &mut Vec<String>) {
    let entries = match std::fs::read_dir(dir) {
        Ok(e) => e,
        Err(e) => panic!(
            "Lean upcall scanner: cannot read the Lean tree at {}: {e}",
            dir.display()
        ),
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_lean_exports(&path, out);
            continue;
        }
        if path.extension().and_then(|e| e.to_str()) != Some("lean") {
            continue;
        }
        let Ok(contents) = std::fs::read_to_string(&path) else {
            continue;
        };
        for name in lean_exports_in(&lean_code_view(&contents)) {
            if !out.contains(&name) {
                out.push(name);
            }
        }
    }
}

/// **PR #889 review round 2**: the comment-free, string-free view of a Lean
/// source, byte-aligned with it — `--` line comments, nested `/- … -/` block
/// comments (docstrings and module docs included), string literals and the
/// `'"'` character literal blanked to spaces, newlines kept.  The same rules
/// `scripts/lean_code_view.py` applies for the Python-side gates.
///
/// `collect_lean_exports` read raw text, so the commented
/// `@[export lean_endpoint_call_cross_core]` that records a *retired* seam
/// counted as a live export, and a docstring could add a symbol to the gated
/// inventory that drives the readiness and declaration classification.  A gate
/// reads code; prose is not in the inventory.
/// **PR #889 review round 15**: the body and end of a Lean raw string literal
/// opened at `at` (`r"…"`, `r#"…"#`, `r##"…"##`), or `None` when `at` does not
/// open one.  The body ends at a `"` followed by exactly the opening run of
/// `#`s; an unterminated literal runs to the end of the source, which is the
/// fail-closed reading (everything after it is text, not code).
fn lean_raw_string_body(b: &[u8], at: usize) -> Option<(usize, usize, usize)> {
    if b.get(at) != Some(&b'r') {
        return None;
    }
    let mut hashes = 0usize;
    let mut j = at + 1;
    while b.get(j) == Some(&b'#') {
        hashes += 1;
        j += 1;
    }
    if b.get(j) != Some(&b'"') {
        return None;
    }
    let body_start = j + 1;
    let mut k = body_start;
    while k < b.len() {
        if b[k] == b'"'
            && b[k + 1..]
                .iter()
                .take(hashes)
                .filter(|c| **c == b'#')
                .count()
                == hashes
        {
            return Some((body_start, k, k + 1 + hashes));
        }
        k += 1;
    }
    Some((body_start, b.len(), b.len()))
}

fn lean_code_view(src: &str) -> String {
    let b = src.as_bytes();
    let mut out = b.to_vec();
    let is_ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b'\'' || c == b'.';
    let mut i = 0usize;
    while i < b.len() {
        if b[i] == b'-' && i + 1 < b.len() && b[i + 1] == b'-' {
            while i < b.len() && b[i] != b'\n' {
                out[i] = b' ';
                i += 1;
            }
        } else if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'-' {
            let mut depth = 0usize;
            while i < b.len() {
                if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'-' {
                    depth += 1;
                    out[i] = b' ';
                    out[i + 1] = b' ';
                    i += 2;
                    continue;
                }
                if b[i] == b'-' && i + 1 < b.len() && b[i + 1] == b'/' {
                    depth -= 1;
                    out[i] = b' ';
                    out[i + 1] = b' ';
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                    continue;
                }
                if b[i] != b'\n' {
                    out[i] = b' ';
                }
                i += 1;
            }
        } else if b[i] == b'r'
            && (i == 0 || !is_ident(b[i - 1]))
            && lean_raw_string_body(b, i).is_some()
        {
            // A **raw** string literal: `r"…"`, `r#"…"#`, `r##"…"##` (PR #889
            // review round 15).  An ordinary `"` inside one is text, so the
            // quote-delimited arm below closes it early, reads the real
            // terminator as an opening quote, and blanks the live code that
            // follows — including an `@[export …]`, which would drop a Lean
            // symbol out of the readiness gating set entirely.
            let (body_start, body_end, end) = lean_raw_string_body(b, i).unwrap();
            for slot in out.iter_mut().take(body_end).skip(body_start) {
                if *slot != b'\n' {
                    *slot = b' ';
                }
            }
            i = end;
        } else if b[i] == b'"' {
            out[i] = b' ';
            i += 1;
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' && i + 1 < b.len() {
                    out[i] = b' ';
                    i += 1;
                }
                if b[i] != b'\n' {
                    out[i] = b' ';
                }
                i += 1;
            }
            if i < b.len() {
                out[i] = b' ';
                i += 1;
            }
        } else if b[i] == b'\''
            && i + 2 < b.len()
            && b[i + 1] == b'"'
            && b[i + 2] == b'\''
            && (i == 0 || !is_ident(b[i - 1]))
        {
            out[i] = b' ';
            out[i + 1] = b' ';
            out[i + 2] = b' ';
            i += 3;
        } else {
            i += 1;
        }
    }
    // Every byte the scan rewrote became an ASCII space, so the view is valid
    // UTF-8 exactly when the source was.
    String::from_utf8(out).expect("lean_code_view: the source was not UTF-8")
}

/// **PR #889 review round 2**: every `export <name>` attribute in `code` — a
/// Lean code view — in order of first occurrence.  The attribute list
/// `@[ … ]` is split on commas, so `@[inline, export name]` counts, and the
/// separator after `export` is any whitespace, so a line break before the
/// name counts; the old `find("@[export ")` saw neither.
///
/// **PR #889 review round 25**: the argument is an *identifier*, and Lean
/// spells identifiers two ways — bare, and between guillemets, where any
/// character may appear.  Both are read here, and an argument in neither form
/// **panics** rather than being skipped: this inventory drives the readiness
/// derivation and the archive requirement, so an export it silently drops is
/// an ungated Lean upcall and an unrequired symbol at once.  Kept in step with
/// `scripts/lean_code_view.attribute_arguments`, which answers the same
/// question for the Python-side gates.
fn lean_exports_in(code: &str) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let mut search = 0usize;
    while let Some(hit) = code[search..].find("@[") {
        let open = search + hit + 2;
        let mut depth = 1usize;
        let mut close = None;
        for (index, ch) in code[open..].char_indices() {
            match ch {
                '[' => depth += 1,
                ']' => {
                    depth -= 1;
                    if depth == 0 {
                        close = Some(open + index);
                        break;
                    }
                }
                _ => {}
            }
        }
        let Some(close) = close else {
            break;
        };
        for attr in code[open..close].split(',') {
            let attr = attr.trim();
            if let Some(rest) = attr.strip_prefix("export") {
                if rest.starts_with(|c: char| c.is_whitespace()) {
                    let argument = rest.trim_start();
                    // PR #889 review round 25: Lean accepts a *guillemet*
                    // identifier, `@[export «suspend_generated»]`, and emits
                    // the text between the brackets as the C symbol.  The
                    // ASCII scan below stops at the opening `«` and collects
                    // nothing, so the export dropped out of this inventory —
                    // fail-open, since a symbol nobody requires is a symbol
                    // nobody notices going missing.
                    let name: String = if let Some(body) = argument.strip_prefix('\u{ab}') {
                        match body.find('\u{bb}') {
                            Some(end) => body[..end].to_string(),
                            None => String::new(),
                        }
                    } else {
                        argument
                            .chars()
                            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                            .collect()
                    };
                    // An argument this parser cannot read is **refused**, not
                    // skipped: skipping leaves every inventory derived from it
                    // silently short, which is exactly the failure the round
                    // found.  Panicking fails the build that depends on it.
                    assert!(
                        !name.is_empty(),
                        "build.rs: `@[export {}]` is a spelling this parser \
                         cannot read.  Teach it that form, or write the \
                         attribute as a plain or guillemet identifier.",
                        argument.chars().take(40).collect::<String>()
                    );
                    if !names.contains(&name) {
                        names.push(name);
                    }
                }
            }
        }
        search = close + 1;
    }
    names
}

/// Token-preserving self-check for the export collector: every mutation keeps
/// the `@[export name]` text and breaks the relation that it is *code*.
fn verify_lean_export_collector() {
    const GOOD: &str = "/-- doc -/\n@[export lean_alpha]\ndef alpha : Nat := 0\n\n\
                        @[inline, export lean_beta]\ndef beta : Nat := 1\n\n\
                        @[export\n  lean_gamma]\ndef gamma : Nat := 2\n";
    // PR #889 review round 15: a raw string whose body contains an ordinary
    // quote.  Treating every `"` as a delimiter closes it early and blanks the
    // live export below it — the token is present and the symbol vanishes.
    const RAW: &str = "def s := r#\"hello \" raw\"#\n@[export lean_alpha]\n\
                       def alpha : Nat := 0\n";
    assert_eq!(
        lean_exports_in(&lean_code_view(RAW)),
        vec!["lean_alpha"],
        "build.rs self-check: a raw string literal swallowed the export below it"
    );
    const RAW_QUOTED_EXPORT: &str = "def s := r#\"@[export lean_beta]\"#\n\
                                     @[export lean_alpha]\ndef alpha : Nat := 0\n";
    assert_eq!(
        lean_exports_in(&lean_code_view(RAW_QUOTED_EXPORT)),
        vec!["lean_alpha"],
        "build.rs self-check: an attribute quoted inside a raw string counted as a symbol"
    );
    // PR #889 review round 25: a guillemet identifier.  Lean accepts it and
    // emits the bracketed text as the C symbol, so the inventory must carry it
    // — the ASCII scan stopped at the opening bracket and collected nothing.
    const GUILLEMET: &str = "@[export \u{ab}lean_guillemet\u{bb}]\ndef g : Nat := 0\n";
    assert_eq!(
        lean_exports_in(&lean_code_view(GUILLEMET)),
        vec!["lean_guillemet"],
        "build.rs self-check: a guillemet-spelled export was dropped from the inventory"
    );
    let got = lean_exports_in(&lean_code_view(GOOD));
    assert_eq!(
        got,
        vec!["lean_alpha", "lean_beta", "lean_gamma"],
        "build.rs self-check: the export collector missed a live attribute form"
    );
    assert_eq!(
        lean_code_view(GOOD).len(),
        GOOD.len(),
        "build.rs self-check: the Lean code view is not byte-aligned"
    );
    let mutations: [(&str, &str, &str, &str); 6] = [
        (
            "the attribute is commented out with `--`",
            "@[export lean_alpha]\n",
            "-- @[export lean_alpha]\n",
            "lean_alpha",
        ),
        (
            "the attribute sits inside a block comment",
            "@[export lean_alpha]\n",
            "/- @[export lean_alpha] -/\n",
            "lean_alpha",
        ),
        (
            "the attribute sits inside a nested block comment",
            "@[export lean_alpha]\n",
            "/- outer /- @[export lean_alpha] -/ still a comment -/\n",
            "lean_alpha",
        ),
        (
            "the attribute is quoted in a docstring",
            "/-- doc -/",
            "/-- doc: the former @[export lean_delta] seam -/",
            "lean_delta",
        ),
        (
            "the attribute is a string literal",
            "def alpha : Nat := 0\n",
            "def alpha : Nat := 0\ndef s : String := \"@[export lean_epsilon]\"\n",
            "lean_epsilon",
        ),
        (
            "the attribute is a trailing line comment after code",
            "def beta : Nat := 1\n",
            "def beta : Nat := 1 -- was @[export lean_zeta]\n",
            "lean_zeta",
        ),
    ];
    for (what, from, to, must_vanish) in mutations {
        assert!(
            GOOD.contains(from),
            "build.rs self-check: export-collector mutation `{what}` does not apply"
        );
        let mutated = GOOD.replacen(from, to, 1);
        assert_ne!(
            mutated, GOOD,
            "build.rs self-check: export-collector mutation `{what}` is inert"
        );
        assert!(
            mutated.contains(&format!("export {must_vanish}")),
            "build.rs self-check: export-collector mutation `{what}` DELETED the attribute; \
             the mutation must keep the token and break the relation"
        );
        let names = lean_exports_in(&lean_code_view(&mutated));
        if names.iter().any(|n| n == must_vanish) {
            panic!("build.rs self-check: the export collector read prose as code: {what}");
        }
    }
}

/// **WS-RR RR7.37 (register finding 84, swept)**: no unit test in the library
/// binary may drive a seam that halts a not-ready core.
///
/// `fatal_halt` panics on the host lane.  Reached through a plain Rust helper
/// that unwinds, a `#[should_panic]` test observes it and passes; reached
/// through an `extern "C"` entry, Rust's abort-on-unwind guard turns it into a
/// process abort that takes **every other test in the binary down with it**.
///
/// The readiness mask is process-global and monotone, and in the library binary
/// its bit is *owned* by
/// `timer::tests::per_core_timer_tick_isr_never_advances_global_tick_count`,
/// which asserts the bit is unset when it starts and sets it partway through.
/// So a library test that drives such a seam passes only when cargo happens to
/// schedule that one first — three did, and each was one scheduling decision
/// away from failing the whole `test_rust.sh` gate for reasons unrelated to the
/// change under test.  They now live in `tests/readiness_gate_after_mark.rs`,
/// which marks the core itself.
///
/// **Derived, not listed.**  The halting set is computed by fixpoint over the
/// crate's own call graph: seed it with the functions that call a
/// `halt_*_before_lean_ready` helper, close it under "calls a member", and keep
/// the members that are `extern "C"` — those are the ones whose halt aborts
/// rather than unwinds.  A new halting seam is covered the day it is written,
/// and a test calling one is refused rather than left to a scheduler.
///
/// The scan **over-approximates on purpose**: a call is a whole-word mention of
/// the callee's name in a function's brace-matched body over the
/// comment-and-string-blanked view, so an aliased or indirect call is missed
/// (stated here rather than assumed away) while a mention that is not a call is
/// refused.  Erring towards refusal is right for a *requirement* scanner —
/// dropping one is a check nobody runs.
fn scan_library_tests_avoid_halting_seams() {
    let mut paths: Vec<std::path::PathBuf> = Vec::new();
    collect_rust_sources(std::path::Path::new("src"), &mut paths);
    paths.sort();
    let sources: Vec<(String, String)> = paths
        .iter()
        .map(|p| {
            let text = std::fs::read_to_string(p)
                .unwrap_or_else(|e| panic!("build.rs: cannot read {}: {e}", p.display()));
            (p.display().to_string(), text)
        })
        .collect();
    let offenders = library_test_halt_offenders(&sources, true);
    if !offenders.is_empty() {
        panic!(
            "build.rs: library unit test(s) drive an `extern \"C\"` seam that \
             halts a not-ready core:\n  {}\n\
             A halt inside an `extern \"C\"` entry aborts the whole test binary \
             instead of failing one test, and the library binary's readiness bit \
             is owned by one timer test — so these pass only on a favourable \
             schedule.  Move them to `tests/readiness_gate_after_mark.rs`, which \
             marks the executing core itself (WS-RR RR7.37).",
            offenders.join("\n  ")
        );
    }
}

/// **PR #895 review round 18**: the signature walk decides on depth, not on
/// the first delimiter it meets.
///
/// Every rejecting case here **keeps the tokens and moves the delimiter into
/// a type**, which is the mutation that finds this class: a case that deletes
/// the return type is satisfied by the superseded scan.
fn verify_fn_body_open_brace() {
    // `want` is the text the resolved brace must open, or `None` for a
    // bodyless declaration.  Naming the body's own opening text is what
    // distinguishes "found the body" from "found *a* brace": the
    // const-generic case has a brace before the body's, and a check that
    // merely asked for `Some` would pass on either.
    let case = |label: &str, source: &str, want: Option<&str>| {
        let at = source.find("fn ").expect("fixture has no `fn`");
        let got = fn_body_open_brace(source, at);
        match (got, want) {
            (Some(open), Some(prefix)) => assert!(
                source[open..].starts_with(prefix),
                "PR #895 review round 18: `{label}` -- resolved a brace opening \
                 {:?}, not the body's {prefix:?}\nsource: {source:?}",
                &source[open..(open + prefix.len()).min(source.len())]
            ),
            (None, None) => {}
            _ => panic!(
                "PR #895 review round 18: `{label}` -- expected {want:?}, got \
                 {got:?}\nsource: {source:?}"
            ),
        }
    };

    // The two shapes the superseded scan got wrong, each KEEPING the delimiter
    // and moving it inside a type -- the mutation that finds this class.  A
    // case that deleted the return type would pass under the old scan too.
    case(
        "array return type carries a semicolon",
        "fn f() -> [u8; 1] { [0] }\n",
        Some("{ [0] }"),
    );
    case(
        "const-generic argument carries a brace",
        "fn g() -> A<{ N }> { h() }\n",
        Some("{ h() }"),
    );
    // ...and the controls, which must keep their pre-fix verdicts.
    case("plain return type", "fn p() -> u8 { 0 }\n", Some("{ 0 }"));
    case("no return type", "fn q() { }\n", Some("{ }"));
    case("extern declaration is bodyless", "fn r() -> u64;\n", None);
    case(
        "trait method signature is bodyless",
        "fn s(&self) -> [u8; 2];\n",
        None,
    );
    case(
        "where clause before the body",
        "fn t<T>() -> [T; 3] where T: Copy { u() }\n",
        Some("{ u() }"),
    );
    case(
        "nested generic over an array",
        "fn v() -> R<Vec<[u8; 4]>, E> { w() }\n",
        Some("{ w() }"),
    );
    case(
        "function-pointer return type",
        "fn x() -> fn(u8) -> u8 { y }\n",
        Some("{ y }"),
    );
    case(
        "unterminated signature is refused",
        "fn z() -> [u8; 1]\n",
        None,
    );
}

/// The offset of the `{` opening the body of the `fn` whose keyword sits at
/// `at`, or `None` when that `fn` has no body.
///
/// **PR #895 review round 18**, swept from the sibling finding against
/// `scripts/rust_code_view.py`'s `_body_open_brace`.  Both this file's callers
/// took the first `{` after the keyword and treated any `;` before it as the
/// mark of a bodyless declaration.  A return type breaks both halves:
/// `fn f() -> [u8; 1] { .. }` carries a `;` inside an array type, so the
/// function was dropped from the map entirely, and `fn g() -> Foo<{ N }> { .. }`
/// carries a `{` inside a const-generic argument, which was taken for the
/// body's and recorded a span that is not the body.
///
/// So the signature is walked with a depth counter over `(`, `[` and `<`, and
/// only a depth-zero `{` or `;` decides.  `->` is consumed as a unit so its
/// `>` closes no group.  An unterminated signature yields `None`, which drops
/// the function from the map — the fail-closed direction, since an offset the
/// map cannot place is attributed to no function and inherits no exemption.
fn fn_body_open_brace(code: &str, at: usize) -> Option<usize> {
    let mut chars = code[at..].char_indices().peekable();
    // Skip to the end of the parameter list.
    let mut depth = 0usize;
    let mut seen_paren = false;
    for (index, ch) in chars.by_ref() {
        if ch == '(' {
            depth += 1;
            seen_paren = true;
        } else if ch == ')' {
            depth -= 1;
            if depth == 0 {
                let _ = index;
                break;
            }
        }
    }
    if !seen_paren {
        return None;
    }
    let mut depth = 0usize;
    let mut skip_next = false;
    while let Some((index, ch)) = chars.next() {
        if skip_next {
            skip_next = false;
            continue;
        }
        match ch {
            '-' if chars.peek().is_some_and(|(_, c)| *c == '>') => skip_next = true,
            '(' | '[' | '<' => depth += 1,
            ')' | ']' => depth = depth.saturating_sub(1),
            // `>` only ever closes a generic in a return type or a `where`
            // clause; a comparison or a shift cannot appear there.
            '>' => depth = depth.saturating_sub(1),
            '{' if depth == 0 => return Some(at + index),
            '{' => depth += 1,
            '}' => depth = depth.saturating_sub(1),
            ';' if depth == 0 => return None,
            _ => {}
        }
    }
    None
}

/// Every `fn` definition in `code`: its name, the byte offset the line holding
/// its signature starts at, and its brace-matched body span.
///
/// `enclosing_fn_span` answers the dual question — which body *contains* an
/// offset — and cannot be used to enumerate definitions, because a top-level
/// function's own `fn` keyword is not inside its own body.
fn fn_definitions(code: &str) -> Vec<(String, usize, usize, usize)> {
    let bytes = code.as_bytes();
    let mut out = Vec::new();
    let mut search = 0usize;
    while let Some(hit) = code[search..].find("fn ") {
        let at = search + hit;
        search = at + 3;
        if at > 0 && (bytes[at - 1].is_ascii_alphanumeric() || bytes[at - 1] == b'_') {
            continue;
        }
        let after = code[at + 3..].trim_start();
        let ident = after.strip_prefix("r#").unwrap_or(after);
        let name: String = ident
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        if name.is_empty() {
            continue;
        }
        // One answer for "where does this `fn`'s body start", shared with the
        // dual scanner below (PR #895 review round 18).
        let Some(open) = fn_body_open_brace(code, at) else {
            continue;
        };
        let mut depth = 0usize;
        let mut close = open;
        for (index, ch) in code[open..].char_indices() {
            if ch == '{' {
                depth += 1;
            } else if ch == '}' {
                depth -= 1;
                if depth == 0 {
                    close = open + index;
                    break;
                }
            }
        }
        if close <= open {
            continue;
        }
        let header_start = code[..at].rfind('\n').map_or(0, |i| i + 1);
        out.push((name, header_start, open, close));
        search = at + 3;
    }
    out
}

/// Witnesses for `library_test_halt_offenders`.
///
/// Every mutation is token preserving: each fixture keeps the seam call, the
/// syndrome constant and the test attribute, and moves the *relation* — out of
/// the test module, onto a different exception class, into a mention that is
/// not a call, behind the `hw_target` cfg that decides whether the halt is
/// compiled at all.  Deleting the call would be caught by any presence check;
/// these are the shapes that survive one.
fn verify_library_test_halt_scanner() {
    const HALT: &str = r#"
pub(crate) fn halt_syscall_before_lean_ready(core: usize, w: u64) -> ! { loop {} }
pub extern "C" fn handle_synchronous_exception(frame: &mut TrapFrame) {
    if !lean_ready(0) { halt_syscall_before_lean_ready(0, frame.x7()); }
}
"#;
    // The halt is compiled only on the hardware target, so the seam cannot
    // abort the host test binary and no test driving it is an offender.
    const HALT_HW_ONLY: &str = r#"
pub(crate) fn halt_syscall_before_lean_ready(core: usize, w: u64) -> ! { loop {} }
pub extern "C" fn handle_synchronous_exception(frame: &mut TrapFrame) {
    #[cfg(feature = "hw_target")]
    {
        if !lean_ready(0) { halt_syscall_before_lean_ready(0, frame.x7()); }
    }
}
"#;
    let case = |name: &str, extra: &str, halt: &str, expect_offender: bool| {
        let sources = vec![(
            "src/fixture.rs".to_string(),
            format!("{halt}\n#[cfg(test)]\nmod tests {{\n{extra}\n}}\n"),
        )];
        let offenders = library_test_halt_offenders(&sources, false);
        let got = !offenders.is_empty();
        if got != expect_offender {
            panic!(
                "build.rs self-check ({name}): expected offender={expect_offender}, \
                 got {offenders:?}"
            );
        }
    };

    // The shape the gate exists to catch.
    case(
        "an SVC-driving library test is refused",
        r#"
    #[test]
    fn drives_svc() {
        let mut frame = zero_frame();
        frame.esr_el1 = ec::SVC_AARCH64 << 26;
        handle_synchronous_exception(&mut frame);
    }
"#,
        HALT,
        true,
    );
    // Preserving: same body, same call, same constant — but the halt is not
    // compiled on the host, so nothing can abort.
    case(
        "the same test is fine when the halt is hw_target-only",
        r#"
    #[test]
    fn drives_svc() {
        let mut frame = zero_frame();
        frame.esr_el1 = ec::SVC_AARCH64 << 26;
        handle_synchronous_exception(&mut frame);
    }
"#,
        HALT_HW_ONLY,
        false,
    );
    // Preserving: keeps the call, changes the arm it selects.
    case(
        "an abort-driving library test is not an offender",
        r#"
    #[test]
    fn drives_abort() {
        let mut frame = zero_frame();
        frame.esr_el1 = ec::DABT_LOWER << 26;
        handle_synchronous_exception(&mut frame);
    }
"#,
        HALT,
        false,
    );
    // Preserving: keeps the constant, drops the call to a mention.
    case(
        "naming the syndrome without driving the seam is not an offender",
        r#"
    #[test]
    fn reads_the_class() {
        assert_eq!(esr_ec(0x15 << 26), ec::SVC_AARCH64);
        let _ = handle_synchronous_exception;
    }
"#,
        HALT,
        false,
    );
    // Preserving: keeps everything, moves the function out of the test module.
    let sources = vec![(
        "src/fixture.rs".to_string(),
        format!(
            "{HALT}\npub fn production_driver(frame: &mut TrapFrame) {{\n    \
             frame.esr_el1 = ec::SVC_AARCH64 << 26;\n    \
             handle_synchronous_exception(frame);\n}}\n"
        ),
    )];
    if !library_test_halt_offenders(&sources, false).is_empty() {
        panic!(
            "build.rs self-check: production code driving the seam is not a \
             library *test* and must not be reported"
        );
    }
}

/// The offender list `scan_library_tests_avoid_halting_seams` reports, split
/// out so `verify_library_test_halt_scanner` can drive it over fixtures.
fn library_test_halt_offenders(
    sources: &[(String, String)],
    require_halt_helper: bool,
) -> Vec<String> {
    // name -> (body, is_extern_c) over every `fn` the crate defines.
    let mut bodies: Vec<(String, String, bool)> = Vec::new();
    // Function bodies that sit inside a `#[cfg(test)]` module, with the file
    // they came from, and whether the test expects a panic.
    let mut library_tests: Vec<(String, String, String, bool)> = Vec::new();

    for (path, contents) in sources.iter() {
        let (kept, raw) = rust_code_views(contents);
        // The binary this gate protects is the **host** test binary, so read
        // the host build's code: a call inside a `hw_target`-only block is not
        // compiled there and cannot halt anything.  `deliver_fault`'s halt is
        // exactly that shape, which is why the abort-driving tests below the
        // handler are not offenders while the SVC-driving ones are.
        let stripped = blank_hw_target_blocks(&kept, &raw);
        let test_mods = cfg_test_module_spans(&stripped);
        for (name, header_start, open, close) in fn_definitions(&stripped) {
            let body = stripped[open..close].to_string();
            let header = &stripped[header_start..open];
            let is_extern_c = header.contains("extern \"C\"");
            let in_test_mod = test_mods.iter().any(|(s, e)| open > *s && close <= *e);
            if in_test_mod {
                // `#[should_panic]` is the deliberate observation of a halt
                // reached through an *unwinding* helper.  It does not exempt an
                // `extern "C"` seam, which aborts whatever the test expects —
                // recorded here so the distinction is visible rather than
                // assumed.
                let attrs_start = stripped[..header_start].rfind("\n\n").map_or(0, |i| i + 1);
                let expects_panic = kept[attrs_start..header_start].contains("should_panic");
                library_tests.push((path.clone(), name.clone(), body.clone(), expects_panic));
            }
            if !bodies.iter().any(|(existing, _, _)| existing == &name) {
                bodies.push((name, body, is_extern_c));
            }
        }
    }

    // Seed: functions that call a `halt_*_before_lean_ready` helper.
    let halt_helpers: Vec<String> = bodies
        .iter()
        .map(|(n, _, _)| n.clone())
        .filter(|n| n.starts_with("halt_") && n.ends_with("_before_lean_ready"))
        .collect();
    if require_halt_helper && halt_helpers.is_empty() {
        panic!(
            "build.rs: no `halt_*_before_lean_ready` helper found in sele4n-hal.\n\
             The readiness-halt discipline this gate enforces has either been \
             renamed or removed; a scanner that finds nothing must say so \
             rather than pass."
        );
    }
    let mut halting: Vec<String> = halt_helpers.clone();
    loop {
        let before = halting.len();
        for (name, body, _) in &bodies {
            if halting.iter().any(|h| h == name) {
                continue;
            }
            if halting.iter().any(|h| calls_function(body, h)) {
                halting.push(name.clone());
            }
        }
        if halting.len() == before {
            break;
        }
    }
    let aborting: Vec<&String> = bodies
        .iter()
        .filter(|(n, _, is_extern_c)| *is_extern_c && halting.iter().any(|h| h == n))
        .map(|(n, _, _)| n)
        .collect();

    // The halting *arm* is the one an `SVC` syndrome selects; the abort arms'
    // halt is `hw_target`-only and blanked above.  A scanner cannot decide which
    // arm a call takes, so the relation checked is the canonical spelling this
    // project writes to select it: the test puts an `SVC` EC in the frame.  A
    // new halting arm for another exception class would need this conjunct
    // widened — stated here rather than assumed away, and the direction is
    // safe, since the seam set above is derived and only the arm selector is
    // named.
    let mut offenders: Vec<String> = Vec::new();
    for (path, test_name, body, _expects_panic) in &library_tests {
        if !mentions_word(body, "SVC_AARCH64") {
            continue;
        }
        for seam in &aborting {
            if calls_function(body, seam) {
                offenders.push(format!("{path}: {test_name} calls {seam}"));
            }
        }
    }
    offenders
}

/// `code` with the interior of every `#[cfg(feature = "hw_target")]` block
/// blanked, byte-for-byte, so offsets still line up with the input.
///
/// **The two views are both needed, and which one answers which question is
/// the point** (the rule CLAUDE.md states as *the view you read depends on the
/// question, and one walk can need both*).  The attribute's predicate is a
/// string literal, so it survives only in the strings-*kept* view — searching
/// the stripped one finds `#[cfg(feature = "         ")]` and matches nothing,
/// which is how this silently blanked no block at all until its own witness
/// said so.  The blanking is applied to the stripped view, which is what the
/// call scan reads.  The two are byte-aligned by construction.
///
/// Only the exact single-predicate spelling is recognised.  A `cfg` this does
/// not understand is left *visible*, which is the fail-closed direction for a
/// scanner building a set of things to refuse: an unrecognised gate makes the
/// call look compiled, so the gate reports rather than skips.
fn blank_hw_target_blocks(kept: &str, code: &str) -> String {
    let marker = "#[cfg(feature = \"hw_target\")]";
    let mut out = code.as_bytes().to_vec();
    let mut search = 0usize;
    while let Some(hit) = kept[search..].find(marker) {
        let at = search + hit;
        search = at + marker.len();
        let Some(open) = kept[search..].find('{').map(|i| search + i) else {
            continue;
        };
        // Only an attribute directly on a block (or an item whose body follows)
        // is handled; anything else between the attribute and the brace means
        // the shape is not the one this understands, so leave it visible.
        if kept[search..open].contains(';') {
            continue;
        }
        let mut depth = 0usize;
        let mut close = open;
        for (index, ch) in kept[open..].char_indices() {
            if ch == '{' {
                depth += 1;
            } else if ch == '}' {
                depth -= 1;
                if depth == 0 {
                    close = open + index;
                    break;
                }
            }
        }
        if close <= open {
            continue;
        }
        for byte in out[open + 1..close].iter_mut() {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
        search = close;
    }
    String::from_utf8(out).unwrap_or_else(|_| code.to_string())
}

/// Byte spans of every `#[cfg(test)]` module body in `code`.
///
/// **The v0.36.2 audit**: the attribute is tied to the item it decorates.
/// It used to attach to the next `mod ` *anywhere* after it, so a
/// `#[cfg(test)] fn` (which `smp.rs` carries for its host `secondary_entry`)
/// made the next live module read as a test span, and a live marker placed
/// there was filtered out of the readiness derivation — fail-open on the
/// scanner whose whole claim is "nothing else marks a core ready".  Now the
/// item after the attribute — past further attributes and a visibility — must
/// *be* `mod`; a decorated `fn`, `use`, `struct` or anything else is not a
/// module span, and its body stays live, which is the direction that refuses.
fn cfg_test_module_spans(code: &str) -> Vec<(usize, usize)> {
    let mut spans = Vec::new();
    let mut search = 0usize;
    while let Some(hit) = code[search..].find("#[cfg(test)]") {
        let at = search + hit;
        search = at + 1;
        // The decorated item: skip the attribute itself, any further
        // attributes, and a visibility qualifier (`pub`, `pub(crate)`, …).
        let mut item = &code[at + "#[cfg(test)]".len()..];
        loop {
            item = item.trim_start();
            if let Some(rest) = item.strip_prefix("#[") {
                match rest.find(']') {
                    Some(end) => item = &rest[end + 1..],
                    None => break,
                }
            } else if let Some(rest) = strip_word_prefix(item, "pub") {
                let rest = rest.trim_start();
                item = match rest.strip_prefix('(') {
                    Some(inner) => match inner.find(')') {
                        Some(end) => &inner[end + 1..],
                        None => break,
                    },
                    None => rest,
                };
            } else {
                break;
            }
        }
        if strip_word_prefix(item, "mod").is_none() {
            // The attribute decorates something other than a module: its body
            // is not a test span (an item a test-only `fn` reaches is still
            // read as live, which is the fail-closed direction).
            continue;
        }
        let mod_at = code.len() - item.len();
        let Some(open) = code[mod_at..].find('{').map(|i| mod_at + i) else {
            continue;
        };
        let mut depth = 0usize;
        let mut end = open;
        for (index, ch) in code[open..].char_indices() {
            if ch == '{' {
                depth += 1;
            } else if ch == '}' {
                depth -= 1;
                if depth == 0 {
                    end = open + index;
                    break;
                }
            }
        }
        if end > open {
            spans.push((open, end));
        }
    }
    spans
}

/// Does `body` contain `word` as a whole identifier?  Used for the arm
/// selector, which is a constant read rather than a call.
fn mentions_word(body: &str, word: &str) -> bool {
    let bytes = body.as_bytes();
    let mut search = 0usize;
    while let Some(hit) = body[search..].find(word) {
        let at = search + hit;
        search = at + word.len();
        let before_ok =
            at == 0 || !(bytes[at - 1].is_ascii_alphanumeric() || bytes[at - 1] == b'_');
        let after = at + word.len();
        let after_ok =
            after >= bytes.len() || !(bytes[after].is_ascii_alphanumeric() || bytes[after] == b'_');
        if before_ok && after_ok {
            return true;
        }
    }
    false
}

/// Does `body` call `name`?  A whole-word occurrence followed by `(`, so a
/// substring of a longer identifier and a bare mention both fail to match.
fn calls_function(body: &str, name: &str) -> bool {
    let bytes = body.as_bytes();
    let mut search = 0usize;
    while let Some(hit) = body[search..].find(name) {
        let at = search + hit;
        search = at + name.len();
        let before_ok =
            at == 0 || !(bytes[at - 1].is_ascii_alphanumeric() || bytes[at - 1] == b'_');
        let rest = body[at + name.len()..].trim_start();
        if before_ok && rest.starts_with('(') {
            return true;
        }
    }
    false
}

/// Every `.rs` file under `dir`, recursively.
fn collect_rust_sources(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
    let entries = match std::fs::read_dir(dir) {
        Ok(e) => e,
        Err(e) => panic!("Lean upcall scanner: cannot read {}: {e}", dir.display()),
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_rust_sources(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

/// **PR #887 review round 2 — derived, not enumerated**: every call from the
/// HAL into a Lean-emitted symbol consults the per-core readiness gate, or is
/// registered in `LEAN_UPCALLS_OUTSIDE_THE_GATE` with its reason.
///
/// `scan_lean_ready_gates_intact` checks the seams it is told about; this
/// scanner finds them.  The Lean symbol set is derived from the Lean tree —
/// every `@[export name]` attribute under `../../SeLe4n` — plus the
/// functions the HAL itself declares in `extern "C"` blocks under a Lean naming
/// convention (`is_hal_declared_lean_symbol`: the image's `lean_kernel_main`
/// entry and the `initialize_…` module initializers, which Lean emits without
/// an attribute).  Every `.rs` file under `src/` is read through
/// the strings-blanked code view, each call is attributed to its enclosing
/// function, and the gate must precede the call in that body.  The set of
/// gated seams found must then equal `LEAN_READY_GATED_SEAMS`, so a new seam
/// forces a table entry with its docstring and a stale entry fails the build.
/// `verify_lean_upcall_scanner` runs the token-preserving mutations first.
/// Whether a name the HAL declares in an `extern` block is a symbol Lean
/// emits.  Two conventions: the toolchain-emitted entry points (`lean_…`) and
/// the module initializers (`initialize_…`, WS-BP BP2.3).  The Lean tree's
/// `@[export]`s are the third source and are collected separately.
fn is_hal_declared_lean_symbol(name: &str) -> bool {
    name.starts_with("lean_") || name.starts_with("initialize_")
}

fn scan_lean_upcalls_readiness_gated() {
    verify_kernel_entry_bracket_scanner();
    verify_lean_extern_gating_scanner();
    verify_lean_export_collector();
    verify_lean_link_name_scanner();
    verify_extern_block_resolver();
    let lean_root = std::path::Path::new("../../SeLe4n");
    println!("cargo:rerun-if-changed=../../SeLe4n");
    let mut exports: Vec<String> = Vec::new();
    collect_lean_exports(lean_root, &mut exports);
    // PR #889 review round 9: the library ROOT module.  `SeLe4n.lean` sits
    // beside the `SeLe4n/` directory, compiles into the static library like
    // any module, and an `@[export]` there is emitted like any other — but a
    // walk of the directory never sees it, so a non-`lean_`-prefixed export
    // defined in the root escaped readiness gating entirely (the extern
    // fallback below adds only `lean_*` names).  The Python inventory took
    // the root in round 7; this independent scanner had not.
    let lean_library_root = std::path::Path::new("../../SeLe4n.lean");
    println!("cargo:rerun-if-changed=../../SeLe4n.lean");
    collect_lean_exports_from_file(lean_library_root, &mut exports);
    if exports.is_empty() {
        panic!(
            "Lean upcall scanner: found no `@[export …]` attribute under {} — the Lean \
             tree is the source of the symbol set, and an empty set would pass every \
             upcall unchecked.",
            lean_root.display()
        );
    }
    let mut sources: Vec<std::path::PathBuf> = Vec::new();
    collect_rust_sources(std::path::Path::new("src"), &mut sources);
    sources.sort();
    let mut views: Vec<(String, String, String)> = Vec::new();
    for path in &sources {
        let contents = match std::fs::read_to_string(path) {
            Ok(s) => s,
            Err(e) => panic!(
                "Lean upcall scanner: failed to read {}: {e}",
                path.display()
            ),
        };
        let (strings_kept, code) = rust_code_views(&contents);
        // HAL-declared `lean_*` externs join the set: the toolchain-emitted
        // entry is declared here and nowhere in the Lean sources.
        // WS-BP BP2.3: so does a Lean module initializer.  Lean names every
        // module's initializer `initialize_<package>_<module>`; one declared
        // here is a call into Lean-generated code like any other upcall.
        for name in extern_block_declarations(&code) {
            if is_hal_declared_lean_symbol(&name) && !exports.contains(&name) {
                exports.push(name);
            }
        }
        views.push((
            path.to_string_lossy().replace('\\', "/"),
            code,
            strings_kept,
        ));
    }
    exports.sort();
    let export_refs: Vec<&str> = exports.iter().map(String::as_str).collect();

    let mut gated_found: Vec<(String, String, String)> = Vec::new();
    let mut ungated_found: Vec<(String, String, String)> = Vec::new();
    let mut unlocked_found: Vec<(String, String, String)> = Vec::new();
    for (path, code, _) in &views {
        let sites = match lean_upcall_sites(code, &export_refs) {
            Ok(s) => s,
            Err(e) => panic!("Lean upcall scanner: `{path}`: {e}"),
        };
        for site in sites {
            let gated = site.gated;
            if !site.entry_locked {
                unlocked_found.push((path.clone(), site.enclosing_fn.clone(), site.symbol.clone()));
            }
            let found = (path.clone(), site.enclosing_fn, site.symbol);
            if gated {
                gated_found.push(found);
            } else {
                ungated_found.push(found);
            }
        }
    }
    // WS-RR RR5.9: the other half of the finding — a Lean symbol may be
    // declared or exported only under `hw_target`, and a host-lane stand-in of
    // the same name only under its negation.  Shares this scan's derived export
    // set and code views, so the two checks can never disagree about which
    // names are Lean symbols.
    // PR #889 review round 12: no Lean symbol is declared under an alias, so
    // every scanner below may keep reading the Rust name as the symbol.
    let aliases = lean_link_name_aliases(&views, &export_refs);
    if !aliases.is_empty() {
        let listed: Vec<String> = aliases
            .iter()
            .map(|(path, symbol)| format!("{path}: `{symbol}`"))
            .collect();
        panic!(
            "PR #889 review round 12: a Lean symbol is declared under a `#[link_name]` \
             alias ({}).  The readiness derivation collects HAL externs by their `lean_` \
             prefix and resolves calls by the symbol's own identifier, so an aliased seam \
             is attributed to no readiness gate and demands no `LEAN_READY_GATED_SEAMS` \
             entry.  Declare the entry under its own name.",
            listed.join(", ")
        );
    }
    match lean_extern_gating_status(&views, &export_refs) {
        Ok(0) => panic!(
            "WS-RR RR5.9: the extern-gating scanner found no Lean symbol declaration in \
             `src/` at all.  Every seam declares its Lean entry point somewhere; a zero \
             here means the classification stopped matching and the check passes \
             vacuously."
        ),
        Ok(_) => {}
        Err(why) => panic!("WS-RR RR5.9 regression: {why}"),
    }

    // PR #887 review round 6: the ungated calls are reconciled against the
    // exemption table by OCCURRENCE — every ungated call is covered by an
    // entry, and every entry covers exactly the calls that exist.
    let ungated_refs: Vec<(&str, &str, &str)> = ungated_found
        .iter()
        .map(|(p, f, s)| (p.as_str(), f.as_str(), s.as_str()))
        .collect();
    if let Err(why) = reconcile_upcall_exemptions(&ungated_refs, LEAN_UPCALLS_OUTSIDE_THE_GATE) {
        panic!("Lean upcall scanner: {why}");
    }
    // Lean Action CI run 36499869963: the kernel's Lean runtime runs one core at
    // a time, and the kernel-entry bracket is what makes it so.  Every upcall is
    // inside one, or registered with its reason, by occurrence.
    let unlocked_refs: Vec<(&str, &str, &str)> = unlocked_found
        .iter()
        .map(|(p, f, s)| (p.as_str(), f.as_str(), s.as_str()))
        .collect();
    if let Err(why) = reconcile_upcall_table(
        &unlocked_refs,
        LEAN_UPCALLS_OUTSIDE_THE_ENTRY_LOCK,
        "LEAN_UPCALLS_OUTSIDE_THE_ENTRY_LOCK",
        "the kernel-entry lock (`crate::kernel_entry::with_kernel_entry(core, || …)` \
         around the call).  The kernel's Lean runtime runs one core at a time, and a \
         call outside the bracket can race another core's kernel entry — or, with \
         IRQs unmasked, be preempted inside the heap lock by its own core's tick.  \
         Bracket the call, or add it",
    ) {
        panic!("Lean upcall scanner: {why}");
    }
    for (tp, tf) in LEAN_UPCALLS_IN_THREAD_CONTEXT {
        let Some((_, code, _)) = views.iter().find(|(p, _, _)| p == tp) else {
            panic!("Lean upcall scanner: `LEAN_UPCALLS_IN_THREAD_CONTEXT` names `{tp}`, which is not a source");
        };
        if !gated_found.iter().any(|(p, f, _)| p == tp && f == tf) {
            panic!(
                "Lean upcall scanner: `LEAN_UPCALLS_IN_THREAD_CONTEXT` names `{tp}`'s `fn {tf}`, \
                 which makes no gated Lean upcall; a stale entry reads as coverage"
            );
        }
        if let Err(why) = irq_mask_encloses_bracket(code, tf) {
            panic!("Lean upcall scanner: thread-context seam: {why}");
        }
    }
    for (p, f, sym) in &gated_found {
        let pinned = LEAN_READY_GATED_SEAMS
            .iter()
            .any(|(tp, tf, ts)| tp == p && tf == f && ts == sym);
        if !pinned {
            panic!(
                "Lean upcall scanner: `{p}`'s `fn {f}` calls `{sym}` behind the \
                 readiness gate, but the seam is not recorded in \
                 `LEAN_READY_GATED_SEAMS`.  Add it there with a comment saying what the \
                 seam commits, so the readiness contract's table keeps tracking the \
                 real call sites."
            );
        }
    }
    for (tp, tf, ts) in LEAN_READY_GATED_SEAMS {
        if !gated_found
            .iter()
            .any(|(p, f, sym)| p == tp && f == tf && sym == ts)
        {
            panic!(
                "Lean upcall scanner: `LEAN_READY_GATED_SEAMS` records `{tp}`'s `fn {tf}` \
                 calling `{ts}` behind the gate, but no such gated call was found.  The \
                 seam moved, lost its gate, or was renamed; update the table in the \
                 same change."
            );
        }
    }
}

/// PR #887 review round 6: reconcile the ungated Lean upcalls the scanner
/// found against `LEAN_UPCALLS_OUTSIDE_THE_GATE`, occurrence by occurrence.
/// `Ok(())` exactly when every `(source, fn, symbol)` group of ungated calls
/// has an entry whose count equals the group's size, and every entry's group
/// exists with exactly that size — a table row and the tree's calls have to
/// change together.
fn reconcile_upcall_exemptions(
    ungated: &[(&str, &str, &str)],
    table: &[(&str, &str, &str, usize, &str)],
) -> Result<(), String> {
    reconcile_upcall_table(
        ungated,
        table,
        "LEAN_UPCALLS_OUTSIDE_THE_GATE",
        "a readiness guard on the executing PE dominating the call \
         (`if crate::lean_ready::lean_ready(<this core's TPIDR-derived id>) { … }`).  \
         A PE must never enter a Lean runtime it has not initialized.  Either gate \
         the call — and add the seam to `LEAN_READY_GATED_SEAMS` — or, if it is the \
         call that establishes readiness or a registered gap, add it",
    )
}

/// The occurrence reconciliation both upcall exemption tables share: every
/// call the scan found lacking the relation is covered by an entry of `table`
/// (named `table_name`), and every entry covers exactly the calls that exist.
/// `missing` says what relation the unregistered call lacks and what to do.
fn reconcile_upcall_table(
    ungated: &[(&str, &str, &str)],
    table: &[(&str, &str, &str, usize, &str)],
    table_name: &str,
    missing: &str,
) -> Result<(), String> {
    let mut groups: Vec<((&str, &str, &str), usize)> = Vec::new();
    for &(p, f, s) in ungated {
        match groups.iter_mut().find(|(key, _)| *key == (p, f, s)) {
            Some((_, n)) => *n += 1,
            None => groups.push(((p, f, s), 1)),
        }
    }
    for &(p, f, s, expected, _) in table {
        if expected == 0 {
            return Err(format!(
                "`{table_name}` exempts zero calls of `{s}` in `{p}`'s \
                 `fn {f}`; an entry that covers nothing is a stale entry — remove it"
            ));
        }
        let found = groups
            .iter()
            .find(|(key, _)| *key == (p, f, s))
            .map(|(_, n)| *n)
            .unwrap_or(0);
        if found != expected {
            return Err(format!(
                "`{table_name}` exempts {expected} call(s) of `{s}` \
                 in `{p}`'s `fn {f}`, but {found} exist there.  A call was added without a \
                 reviewed reason of its own, or removed without retiring its entry; the \
                 count changes in the same change as the call"
            ));
        }
    }
    for ((p, f, s), n) in &groups {
        let registered = table
            .iter()
            .any(|(tp, tf, ts, _, _)| tp == p && tf == f && ts == s);
        if !registered {
            return Err(format!(
                "`{p}`'s `fn {f}` calls the Lean-emitted symbol `{s}` ({n} call(s)) without \
                 {missing} to `{table_name}` with its occurrence count and reason"
            ));
        }
    }
    Ok(())
}

/// PR #887 review round 6: the reconciliation is by occurrence, both ways.
fn verify_upcall_exemption_reconciliation() {
    let one_entry: &[(&str, &str, &str, usize, &str)] = &[("src/a.rs", "f", "lean_x", 1, "why")];
    let one_call: &[(&str, &str, &str)] = &[("src/a.rs", "f", "lean_x")];
    let two_calls: &[(&str, &str, &str)] =
        &[("src/a.rs", "f", "lean_x"), ("src/a.rs", "f", "lean_x")];
    let none: &[(&str, &str, &str)] = &[];
    assert!(
        reconcile_upcall_exemptions(one_call, one_entry).is_ok(),
        "exemption self-check: one registered call must reconcile: {:?}",
        reconcile_upcall_exemptions(one_call, one_entry)
    );
    assert!(
        reconcile_upcall_exemptions(two_calls, one_entry).is_err(),
        "exemption self-check: a second call in an exempt function passed on the first call's entry"
    );
    assert!(
        reconcile_upcall_exemptions(none, one_entry).is_err(),
        "exemption self-check: a stale entry passed"
    );
    let elsewhere: &[(&str, &str, &str)] = &[("src/a.rs", "g", "lean_x")];
    assert!(
        reconcile_upcall_exemptions(elsewhere, one_entry).is_err(),
        "exemption self-check: an ungated call in an unregistered function passed"
    );
    let two_entry: &[(&str, &str, &str, usize, &str)] = &[("src/a.rs", "f", "lean_x", 2, "why")];
    assert!(
        reconcile_upcall_exemptions(one_call, two_entry).is_err(),
        "exemption self-check: an entry exempting two calls passed on one"
    );
    assert!(
        reconcile_upcall_exemptions(two_calls, two_entry).is_ok(),
        "exemption self-check: two registered calls must reconcile"
    );
    let zero_entry: &[(&str, &str, &str, usize, &str)] = &[("src/a.rs", "f", "lean_x", 0, "why")];
    assert!(
        reconcile_upcall_exemptions(none, zero_entry).is_err(),
        "exemption self-check: a zero-count entry passed"
    );
}

/// Token-preserving mutations for `lean_upcall_sites`: every case keeps the
/// symbol present in the text and breaks the relation the scanner is meant to
/// see, so a scanner that had degraded to a presence check fails here before
/// it is trusted with the tree.
///
/// PR #887 review round 6: the executing-core provenance of the guard is part
/// of the relation, so every fixture that expects a gated verdict binds the
/// guard's argument from `current_core_id_from_tpidr()` the way the seams do
/// (`BIND`), and the round-3 shape — a parameter as the guard's argument —
/// is now one of the refused fixtures.
fn verify_lean_upcall_scanner() {
    let exports = ["lean_x"];
    let sites = |source: &str| {
        let (_, code) = rust_code_views(source);
        lean_upcall_sites(&code, &exports)
    };
    const BIND: &str = "    let c = crate::per_cpu::current_core_id_from_tpidr() as usize;\n";
    let seam =
        |body: &str| format!("fn seam(other: bool, retry: bool) -> u32 {{\n{BIND}{body}}}\n");
    let gated = sites(&seam(
        "    if crate::lean_ready::lean_ready(c) {\n        extern \"C\" {\n            fn lean_x(a: \
         u64) -> u32;\n        }\n        unsafe { lean_x(1) }\n    } else {\n        0\n    }\n",
    ))
    .expect("gated fixture attributes");
    assert_eq!(
        gated,
        vec![LeanUpcallSite {
            enclosing_fn: "seam".to_string(),
            symbol: "lean_x".to_string(),
            gated: true,
            entry_locked: false,
        }],
        "Lean upcall scanner self-check: a gated call must be found once, gated"
    );
    let declaration_only = sites(
        "fn seam() -> u32 {\n    extern \"C\" {\n        fn lean_x(a: u64) -> u32;\n    }\n    7\n}\n",
    )
    .expect("declaration fixture attributes");
    assert!(
        declaration_only.is_empty(),
        "Lean upcall scanner self-check: an `extern` declaration stood in for a call"
    );
    let stub = sites("#[no_mangle]\nextern \"C\" fn lean_x(_a: u64) -> u32 {\n    17\n}\n")
        .expect("stub fixture attributes");
    assert!(
        stub.is_empty(),
        "Lean upcall scanner self-check: a host-lane stub definition counted as a call"
    );
    let gate_after = sites(&seam(
        "    extern \"C\" {\n        fn lean_x(a: u64) -> u32;\n    }\n    let r = unsafe { lean_x(1) \
         };\n    if crate::lean_ready::lean_ready(c) {\n        r\n    } else {\n        0\n    }\n",
    ))
    .expect("late-gate fixture attributes");
    assert!(
        gate_after.len() == 1 && !gate_after[0].gated,
        "Lean upcall scanner self-check: a gate *after* the call passed as gating it"
    );
    let mention = sites("fn seam() -> u32 {\n    let _note = \"lean_x(1)\";\n    0\n}\n")
        .expect("mention fixture attributes");
    assert!(
        mention.is_empty(),
        "Lean upcall scanner self-check: a string-literal mention counted as a call"
    );
    let suffix = sites(
        "fn seam() -> u32 {\n    not_lean_x(1)\n}\nfn not_lean_x(_a: u64) -> u32 {\n    0\n}\n",
    )
    .expect("suffix fixture attributes");
    assert!(
        suffix.is_empty(),
        "Lean upcall scanner self-check: a longer identifier matched the symbol"
    );
    let prefix =
        sites("fn seam() -> u32 {\n    lean_x2(1)\n}\nfn lean_x2(_a: u64) -> u32 {\n    0\n}\n")
            .expect("prefix fixture attributes");
    assert!(
        prefix.is_empty(),
        "Lean upcall scanner self-check: a longer identifier starting with the symbol matched it"
    );
    let orphan = sites("static Y: u32 = lean_x(1);\n");
    assert!(
        orphan.is_err(),
        "Lean upcall scanner self-check: a call outside any function must fail closed"
    );
    let ungated = |source: &str, what: &str| {
        let found = sites(source).expect("fixture attributes");
        assert!(
            found.len() == 1 && !found[0].gated,
            "Lean upcall scanner self-check: {what} passed as gating the call"
        );
    };
    let gated_by = |source: &str, what: &str| {
        let found = sites(source).expect("fixture attributes");
        assert!(
            found.len() == 1 && found[0].gated,
            "Lean upcall scanner self-check: {what} was not recognised as the guard"
        );
    };
    // PR #887 review round 3: a readiness token that does not CONTROL the call.
    ungated(
        &seam("    let _ = crate::lean_ready::lean_ready(c);\n    unsafe { lean_x(1) }\n"),
        "a stored readiness value",
    );
    ungated(
        &seam(
            "    if crate::lean_ready::lean_ready(c) {\n        0\n    } else {\n        0\n    };\n    \
             unsafe { lean_x(1) }\n",
        ),
        "a readiness block closed before the call",
    );
    ungated(
        &seam(
            "    if other || crate::lean_ready::lean_ready(c) {\n        unsafe { lean_x(1) }\n    } \
             else {\n        0\n    }\n",
        ),
        "a disjunction with the readiness check",
    );
    ungated(
        &seam("    if !crate::lean_ready::lean_ready(c) {\n    }\n    unsafe { lean_x(1) }\n"),
        "a negated check whose block does not diverge",
    );
    gated_by(
        &seam(
            "    if !crate::lean_ready::lean_ready(c) {\n        return 0;\n    }\n    unsafe { \
             lean_x(1) }\n",
        ),
        "the fail-closed early return",
    );
    gated_by(
        &seam(
            "    if other && crate::lean_ready::lean_ready(c) {\n        unsafe { lean_x(1) }\n    } \
             else {\n        0\n    }\n",
        ),
        "a conjunction with the readiness check",
    );
    // PR #887 review round 4: a region-scoped presence check is still a
    // presence check.  The divergence must be the negated block's LAST
    // top-level statement, and the positive guard's condition must be the
    // readiness call itself, not any comparison on it.
    ungated(
        &seam(
            "    if !crate::lean_ready::lean_ready(c) {\n        if retry {\n            return 0;\n        \
             }\n    }\n    unsafe { lean_x(1) }\n",
        ),
        "a negated check whose divergence is nested under a condition",
    );
    ungated(
        &seam(
            "    if crate::lean_ready::lean_ready(c) == false {\n        unsafe { lean_x(1) }\n    } \
             else {\n        0\n    }\n",
        ),
        "an inverted comparison on the readiness check",
    );
    ungated(
        &seam(
            "    if crate::lean_ready::lean_ready(c) != true {\n        unsafe { lean_x(1) }\n    } \
             else {\n        0\n    }\n",
        ),
        "an inverted inequality on the readiness check",
    );
    ungated(
        &seam(
            "    let ready = crate::lean_ready::lean_ready(c);\n    if ready {\n        unsafe { \
             lean_x(1) }\n    } else {\n        0\n    }\n",
        ),
        "a readiness value consulted through a binding",
    );
    gated_by(
        &seam(
            "    if !crate::lean_ready::lean_ready(c) {\n        crate::kprintln!(\"not ready\");\n        \
             crate::cpu::fatal_halt();\n    }\n    unsafe { lean_x(1) }\n",
        ),
        "a fail-closed halt as the negated block's last statement",
    );
    gated_by(
        &seam(
            "    if (crate::lean_ready::lean_ready(c)) {\n        unsafe { lean_x(1) }\n    } else {\n        \
             0\n    }\n",
        ),
        "a parenthesised readiness check",
    );
    // PR #887 review round 6: the guard must be the EXECUTING PE's.  A
    // literal, a parameter, a `debug_assert_eq!`, an assertion after the
    // guard, a binding in a sibling block, a shadow and a reassignment all
    // keep the readiness token and break the provenance; the inline TPIDR
    // call, an `assert_eq!` before the guard, and a top-level TPIDR binding
    // dominating a guard inside a `#[cfg]` block are the accepted shapes.
    ungated(
        "fn seam() -> u32 {\n    if crate::lean_ready::lean_ready(0) {\n        unsafe { lean_x(1) }\n    \
         } else {\n        0\n    }\n}\n",
        "a readiness check on a literal core",
    );
    ungated(
        "fn seam(c: usize) -> u32 {\n    if crate::lean_ready::lean_ready(c) {\n        unsafe { lean_x(1) \
         }\n    } else {\n        0\n    }\n}\n",
        "a readiness check on a parameter",
    );
    gated_by(
        "fn seam() -> u32 {\n    if \
         crate::lean_ready::lean_ready(crate::per_cpu::current_core_id_from_tpidr() as usize) {\n        \
         unsafe { lean_x(1) }\n    } else {\n        0\n    }\n}\n",
        "an inline TPIDR-derived core",
    );
    gated_by(
        "fn seam(c: u64) -> u32 {\n    assert_eq!(c, crate::per_cpu::current_core_id_from_tpidr(), \
         \"wrong core\");\n    if crate::lean_ready::lean_ready(c as usize) {\n        unsafe { lean_x(1) \
         }\n    } else {\n        0\n    }\n}\n",
        "a parameter validated against TPIDR by `assert_eq!`",
    );
    ungated(
        "fn seam(c: u64) -> u32 {\n    debug_assert_eq!(c, crate::per_cpu::current_core_id_from_tpidr(), \
         \"wrong core\");\n    if crate::lean_ready::lean_ready(c as usize) {\n        unsafe { lean_x(1) \
         }\n    } else {\n        0\n    }\n}\n",
        "a parameter validated only by `debug_assert_eq!`",
    );
    ungated(
        "fn seam(c: u64) -> u32 {\n    let r = if crate::lean_ready::lean_ready(c as usize) {\n        \
         unsafe { lean_x(1) }\n    } else {\n        0\n    };\n    assert_eq!(c, \
         crate::per_cpu::current_core_id_from_tpidr(), \"wrong core\");\n    r\n}\n",
        "an assertion after the guard it should precede",
    );
    ungated(
        "fn seam(flag: bool) -> u32 {\n    if flag {\n        let c = \
         crate::per_cpu::current_core_id_from_tpidr() as usize;\n        let _ = c;\n    }\n    let c = \
         0usize;\n    if crate::lean_ready::lean_ready(c) {\n        unsafe { lean_x(1) }\n    } else {\n        \
         0\n    }\n}\n",
        "a TPIDR binding in a sibling block",
    );
    ungated(
        "fn seam() -> u32 {\n    let c = crate::per_cpu::current_core_id_from_tpidr() as usize;\n    let c \
         = 0usize;\n    if crate::lean_ready::lean_ready(c) {\n        unsafe { lean_x(1) }\n    } else {\n        \
         0\n    }\n}\n",
        "the executing core shadowed before the guard",
    );
    ungated(
        "fn seam() -> u32 {\n    let mut c = crate::per_cpu::current_core_id_from_tpidr() as usize;\n    c \
         = 0;\n    if crate::lean_ready::lean_ready(c) {\n        unsafe { lean_x(1) }\n    } else {\n        \
         0\n    }\n}\n",
        "the executing core reassigned before the guard",
    );
    gated_by(
        "fn seam() -> u32 {\n    let c = crate::per_cpu::current_core_id_from_tpidr() as usize;\n    \
         #[cfg(feature = \"hw_target\")]\n    {\n        if crate::lean_ready::lean_ready(c) {\n            \
         extern \"C\" {\n                fn lean_x(a: u64) -> u32;\n            }\n            return unsafe \
         { lean_x(1) };\n        }\n    }\n    0\n}\n",
        "a top-level TPIDR binding dominating a guard inside a `#[cfg]` block",
    );
    gated_by(
        "fn seam(c: u64) -> u32 {\n    #[cfg(feature = \"hw_target\")]\n    assert_eq!(\n        c,\n        \
         crate::per_cpu::current_core_id_from_tpidr(),\n        \"wrong core\"\n    );\n    #[cfg(feature = \
         \"hw_target\")]\n    {\n        if crate::lean_ready::lean_ready(c as usize) {\n            return \
         unsafe { lean_x(1) };\n        }\n    }\n    0\n}\n",
        "an attribute-prefixed `assert_eq!` dominating a guard inside a `#[cfg]` block",
    );
    // PR #887 review round 6: a reference that is not a call fails closed.
    let alias = |source: &str, what: &str| {
        assert!(
            sites(source).is_err(),
            "Lean upcall scanner self-check: {what} produced no site and passed"
        );
    };
    alias(
        "fn seam() -> u32 {\n    let invoke = lean_x;\n    unsafe { invoke(1) }\n}\n",
        "a `let` alias of the symbol",
    );
    alias(
        "fn seam() -> u32 {\n    call_through(lean_x)\n}\n",
        "the symbol passed as a function pointer",
    );
    alias(
        "fn seam() -> usize {\n    lean_x as usize\n}\n",
        "the symbol cast to an address",
    );
    alias("pub use crate::ffi::lean_x;\n", "a re-export of the symbol");
    verify_upcall_exemption_reconciliation();
}

/// WS-SM SM2.D.5: Verify `lock_bridge.rs` defines every required
/// helper function with its expected `pub fn` declaration.
///
/// A regression that drops or renames any helper would silently break
/// the Lean ↔ Rust bridge: the corresponding `ffi.rs` export would
/// fail to resolve at compile time (caught), but if the export is
/// also dropped concurrently the breakage would only surface at the
/// verified kernel hardware build's link step.  This scanner forces
/// the contract at elaboration time so contributors see the failure
/// immediately during `cargo build`.
fn scan_lock_bridge_rs_intact() {
    let path = "src/lock_bridge.rs";
    println!("cargo:rerun-if-changed={path}");
    let contents = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => panic!("WS-SM SM2.D.5 scanner: failed to read {path}: {e}"),
    };

    // Strip line comments so docstring mentions don't satisfy checks.
    // Identifier questions read the STRING-BLANKED view: a name inside
    // a literal is a mention, not a call. See `rust_code_views`.
    let (_, stripped) = rust_code_views(&contents);

    // Every public helper in `lock_bridge.rs` that an `ffi.rs` export
    // forwards to, plus the pool statics, the trace counters and the
    // build anchor constant.  The set is *reconciled* against the two
    // other surfaces by `scripts/check_lock_ffi_symmetry.sh`, which
    // derives it from the exports rather than restating it; this list
    // is the pin that fails when the two diverge.
    let required = [
        "pub const STATIC_TICKET_LOCK_POOL_SIZE: usize",
        "pub const STATIC_RW_LOCK_POOL_SIZE: usize",
        "pub static STATIC_TICKET_LOCK_POOL:",
        // WS-RR RR6.10: the reader-writer pool holds the **ticket FIFO**
        // lock, not the CAS-retry one.  The element type is named here
        // rather than just the static, because "a pool exists" is not
        // the property that matters — the property is *which lock the
        // kernel deploys*, and it is the ticket lock precisely because
        // that is the one `QueuedRwLockRefinement.lean` proves refines
        // the FIFO specification this bridge is claimed to satisfy.
        // A revert to `[RwLock; …]` would leave every other check here
        // passing.
        "pub static STATIC_RW_LOCK_POOL: [QueuedRwLock;",
        // SM2.D.4 trace counters: per-pool-slot atomic counters used
        // by the cross-core test (SM2.D.8) to verify FFI serialisation.
        // Each is `pub static` so a removal would fail the build (the
        // helper functions reference them).  Pinning the textual
        // presence here catches a refactor that drops them entirely.
        "pub static TICKET_LOCK_ACQUIRE_COUNT:",
        "pub static TICKET_LOCK_RELEASE_COUNT:",
        "pub static RW_LOCK_ACQUIRE_READ_COUNT:",
        "pub static RW_LOCK_RELEASE_READ_COUNT:",
        "pub static RW_LOCK_ACQUIRE_WRITE_COUNT:",
        "pub static RW_LOCK_RELEASE_WRITE_COUNT:",
        // WS-LC LC3.7: the withdrawal's trace counter.
        "pub static RW_LOCK_CANCEL_COUNT:",
        // SM2.D handle decoders.
        "pub const fn decode_ticket_lock_handle(",
        "pub const fn decode_rw_lock_handle(",
        // SM2.D.1 / SM2.D.2 / SM2.D.4 FFI helpers.
        "pub fn ticket_lock_static_handle(",
        "pub fn ticket_lock_acquire(",
        "pub fn ticket_lock_release(",
        "pub fn ticket_lock_peek_holder(",
        "pub fn ticket_lock_acquire_count(",
        "pub fn ticket_lock_release_count(",
        "pub fn rw_lock_static_handle(",
        "pub fn rw_lock_acquire_read(",
        "pub fn rw_lock_release_read(",
        "pub fn rw_lock_acquire_write(",
        "pub fn rw_lock_release_write(",
        "pub fn rw_lock_snapshot(",
        "pub fn rw_lock_acquire_read_count(",
        "pub fn rw_lock_release_read_count(",
        "pub fn rw_lock_acquire_write_count(",
        "pub fn rw_lock_release_write_count(",
        // WS-LC LC3.7: the cancellable acquisition.  `acquire_read` /
        // `acquire_write` are the fused spellings; a caller that may
        // have to withdraw takes its ticket with `rw_lock_enqueue`,
        // spins on `rw_lock_is_served`, and then either completes the
        // acquisition or withdraws the request.
        "pub fn rw_lock_enqueue(",
        "pub fn rw_lock_is_served(",
        "pub fn rw_lock_complete_read(",
        "pub fn rw_lock_complete_write(",
        "pub fn rw_lock_cancel(",
        "pub fn rw_lock_cancel_count(",
        // SM2.D.7 theorem-count constant + build anchor.
        "pub const LOCK_THEOREM_COUNT: usize = 25",
        "pub const LOCK_BRIDGE_BUILD_ANCHOR:",
    ];
    for needle in required {
        if !stripped.contains(needle) {
            panic!(
                "WS-SM SM2.D.5 regression: `{path}` no longer declares `{needle}`.  \
                 The SM2.D FFI bridge expects every lock-bridge helper to remain \
                 publicly available.  Restore the declaration or, if SM5+ has \
                 landed an architectural shift, update this scanner in lockstep \
                 with the `ffi.rs` exports and the Lean `@[extern]` declarations \
                 in `SeLe4n/Platform/FFI.lean`."
            );
        }
    }
}

/// WS-SM SM2.D.5: Verify `ffi.rs` exposes every required SM2.D FFI
/// `#[no_mangle] pub extern "C" fn` export.
///
/// Symmetric to `scan_lock_bridge_rs_intact`: catches a regression
/// where the helper exists in `lock_bridge.rs` but the FFI export
/// got dropped from `ffi.rs`.
fn scan_ffi_rs_exposes_lock_ffi_exports() {
    let path = "src/ffi.rs";
    println!("cargo:rerun-if-changed={path}");
    let contents = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => panic!("WS-SM SM2.D.5 scanner: failed to read {path}: {e}"),
    };

    // Strip line comments.
    // Identifier questions read the STRING-BLANKED view: a name inside
    // a literal is a mention, not a call. See `rust_code_views`.
    let (_, stripped) = rust_code_views(&contents);

    // Every SM2.D FFI export.  Lean's `@[extern "<symbol>"]` declarations
    // in `SeLe4n/Platform/FFI.lean` resolve against these exports at the
    // verified kernel hardware build's link step.
    let required_ffi_symbols = [
        "pub extern \"C\" fn ffi_ticket_lock_static_handle(",
        "pub extern \"C\" fn ffi_ticket_lock_acquire(",
        "pub extern \"C\" fn ffi_ticket_lock_release(",
        "pub extern \"C\" fn ffi_ticket_lock_peek_holder(",
        "pub extern \"C\" fn ffi_ticket_lock_acquire_count(",
        "pub extern \"C\" fn ffi_ticket_lock_release_count(",
        "pub extern \"C\" fn ffi_rw_lock_static_handle(",
        "pub extern \"C\" fn ffi_rw_lock_acquire_read(",
        "pub extern \"C\" fn ffi_rw_lock_release_read(",
        "pub extern \"C\" fn ffi_rw_lock_acquire_write(",
        "pub extern \"C\" fn ffi_rw_lock_release_write(",
        "pub extern \"C\" fn ffi_rw_lock_snapshot(",
        "pub extern \"C\" fn ffi_rw_lock_acquire_read_count(",
        "pub extern \"C\" fn ffi_rw_lock_release_read_count(",
        "pub extern \"C\" fn ffi_rw_lock_acquire_write_count(",
        "pub extern \"C\" fn ffi_rw_lock_release_write_count(",
        // WS-LC LC3.7 — the cancellable acquisition.
        "pub extern \"C\" fn ffi_rw_lock_enqueue(",
        "pub extern \"C\" fn ffi_rw_lock_is_served(",
        "pub extern \"C\" fn ffi_rw_lock_complete_read(",
        "pub extern \"C\" fn ffi_rw_lock_complete_write(",
        "pub extern \"C\" fn ffi_rw_lock_cancel(",
        "pub extern \"C\" fn ffi_rw_lock_cancel_count(",
    ];
    for needle in required_ffi_symbols {
        if !stripped.contains(needle) {
            panic!(
                "WS-SM SM2.D.5 regression: `{path}` no longer declares `{needle}`.  \
                 The verified-kernel hardware build expects every SM2.D FFI \
                 export to remain reachable via `#[no_mangle] pub extern \"C\"`.  \
                 If you removed the export deliberately, also remove the \
                 corresponding `@[extern]` declaration in \
                 `SeLe4n/Platform/FFI.lean`, the helper in \
                 `src/lock_bridge.rs`, and the scanner entry above (in lockstep)."
            );
        }
    }
}

/// **WS-SM SM5.B.7**: verify `src/ffi.rs` still declares the per-core
/// context-switch FFI seam (`ffi_switch_to_thread` + `ffi_per_core_current_thread`).
/// The Lean `@[extern]` declarations in `SeLe4n/Platform/FFI.lean` resolve
/// against these exports at the verified-kernel hardware build's link step;
/// pinning them at elaboration time forces the contract earlier than the
/// link-time failure would.
fn scan_ffi_rs_exposes_switch_to_thread_exports() {
    let path = "src/ffi.rs";
    println!("cargo:rerun-if-changed={path}");
    let contents = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => panic!("WS-SM SM5.B.7 scanner: failed to read {path}: {e}"),
    };

    // Strip line comments so the needles match only real declarations.
    // Identifier questions read the STRING-BLANKED view: a name inside
    // a literal is a mention, not a call. See `rust_code_views`.
    let (_, stripped) = rust_code_views(&contents);

    let required_ffi_symbols = [
        "pub extern \"C\" fn ffi_switch_to_thread(",
        "pub extern \"C\" fn ffi_per_core_current_thread(",
    ];
    for needle in required_ffi_symbols {
        if !stripped.contains(needle) {
            panic!(
                "WS-SM SM5.B.7 regression: `{path}` no longer declares `{needle}`.  \
                 The verified-kernel hardware build expects the per-core \
                 context-switch FFI seam to remain reachable via \
                 `#[no_mangle] pub extern \"C\"`.  If you removed the export \
                 deliberately, also remove the corresponding `@[extern]` \
                 declaration in `SeLe4n/Platform/FFI.lean` and the Lean typed \
                 wrapper in `SeLe4n/Kernel/Concurrency/Runtime.lean` (in lockstep)."
            );
        }
    }
}

/// **WS-SM SM5.I** (commit-coupled shadow clock — PR #880 follow-up): verify
/// the shadow-advance seam holds on both sides of the crate.
///
/// 1. `ffi.rs` must declare `ffi_timer_advance_tick_count` — the export the
///    Lean tick entry (`perCoreTimerTickEntry`, whose `@[extern]` declaration
///    resolves against it at the verified-kernel hardware build's link step)
///    calls iff the committed step advanced the model clock.  Dropping it
///    would only surface at that future link step; pin it at elaboration.
/// 2. `timer.rs::per_core_timer_tick_isr` must NOT have regrown an
///    invocation-time `increment_tick_count` call — an ISR-side increment
///    counts invocations rather than commits, which is exactly the drift
///    (pre-readiness offsets, failed entries counted) the commit-coupled
///    design exists to make impossible.  Checked on the ISR's brace-matched
///    body over comment-stripped text, like the lean-ready gate scanner.
fn scan_ffi_rs_exposes_timer_shadow_advance_export() {
    let strip = |contents: &str| -> String {
        contents
            .lines()
            .map(|line| {
                if let Some(idx) = line.find("//") {
                    &line[..idx]
                } else {
                    line
                }
            })
            .collect::<Vec<_>>()
            .join("\n")
    };

    let ffi_path = "src/ffi.rs";
    println!("cargo:rerun-if-changed={ffi_path}");
    let ffi_stripped = match std::fs::read_to_string(ffi_path) {
        Ok(s) => strip(&s),
        Err(e) => panic!("WS-SM SM5.I shadow-clock scanner: failed to read {ffi_path}: {e}"),
    };
    let needle = "pub extern \"C\" fn ffi_timer_advance_tick_count(";
    if !ffi_stripped.contains(needle) {
        panic!(
            "WS-SM SM5.I regression: `{ffi_path}` no longer declares `{needle}`.  \
             The Lean tick entry's commit-coupled shadow advance \
             (`ffiTimerAdvanceTickCount`) resolves against this export at the \
             verified-kernel hardware build's link step; without it the \
             `TICK_COUNT` shadow can never advance.  If you removed the export \
             deliberately, also remove the `@[extern]` declaration in \
             `SeLe4n/Platform/FFI.lean` and rework `perCoreTimerTickEntry` \
             (in lockstep)."
        );
    }

    let timer_path = "src/timer.rs";
    println!("cargo:rerun-if-changed={timer_path}");
    let timer_stripped = match std::fs::read_to_string(timer_path) {
        Ok(s) => strip(&s),
        Err(e) => panic!("WS-SM SM5.I shadow-clock scanner: failed to read {timer_path}: {e}"),
    };
    let decl = "fn per_core_timer_tick_isr(";
    let decl_idx = timer_stripped.find(decl).unwrap_or_else(|| {
        panic!(
            "WS-SM SM5.I shadow-clock scanner: `{timer_path}` no longer declares \
             `fn per_core_timer_tick_isr` — update this scanner in lockstep with \
             the seam move."
        )
    });
    let open_rel = timer_stripped[decl_idx..].find('{').unwrap_or_else(|| {
        panic!(
            "WS-SM SM5.I shadow-clock scanner: `{timer_path}`'s \
             `fn per_core_timer_tick_isr` has no body block after its declaration."
        )
    });
    let body_start = decl_idx + open_rel;
    let mut depth = 0usize;
    let mut body_end = None;
    for (i, ch) in timer_stripped[body_start..].char_indices() {
        match ch {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    body_end = Some(body_start + i + 1);
                    break;
                }
            }
            _ => {}
        }
    }
    let body = &timer_stripped[body_start..body_end.unwrap_or_else(|| {
        panic!(
            "WS-SM SM5.I shadow-clock scanner: unbalanced braces while extracting \
             `{timer_path}`'s `fn per_core_timer_tick_isr` body."
        )
    })];
    if body.contains("increment_tick_count") {
        panic!(
            "WS-SM SM5.I regression: `{timer_path}`'s `per_core_timer_tick_isr` \
             calls `increment_tick_count` again.  The `TICK_COUNT` shadow is \
             commit-coupled: its sole incrementer is \
             `ffi::ffi_timer_advance_tick_count`, driven by the Lean entry iff \
             the committed step advanced the model clock.  An ISR-side \
             increment counts invocations rather than commits and reintroduces \
             the pre-readiness / failed-entry drift; remove it."
        );
    }
}

/// **PR #890 review round 4**: one guard by which a per-core entry point of
/// `queued_rw_lock.rs` decides the executing core's case, in the form the
/// entry point spells it.
///
/// A canonical spelling is required and every other refused (CLAUDE.md,
/// "when the enumeration cannot be finished, state a contract instead"):
/// the subject is code this project writes, so the scanner does not parse
/// arbitrary Rust — it asks whether the pinned statement is there, at top
/// level, in the pinned position.
#[derive(Clone, Copy)]
enum CoreGuard {
    /// A top-level `if <cond> { … }` whose condition is exactly this text
    /// (whitespace aside) and whose block's last top-level statement
    /// diverges — the refusal branch.
    Refuses(&'static str),
    /// A top-level `let <name> = <rhs>;` — the load a later guard reads,
    /// which nothing may rebind before that guard.
    Binds(&'static str, &'static str),
    /// A top-level statement beginning with this text — a call to a helper
    /// that refuses inside (`own_request`).
    CallsPrefix(&'static str),
    /// A top-level `if <cond> { <call>; }` that is the ONLY occurrence of
    /// `<call>` in the body — the operation performed inside the branch and
    /// nowhere else (the RAII guards).
    Encloses(&'static str, &'static str),
}

/// A per-core entry point of `queued_rw_lock.rs`: its signature, the guards
/// in the order they decide, and the first write another core reads —
/// `None` where the operation is the `Encloses` guard's own call.
struct CoreEntryPoint {
    signature: &'static str,
    guards: &'static [CoreGuard],
    shared_write: Option<&'static str>,
}

const REQUEST_LOAD_EXPR: &str = "self.request[core_id as usize].load(Ordering::Acquire)";

/// The twelve per-core entry points and how each decides.  Check (4) of
/// `scan_queued_rw_lock_protocol_intact` holds the set of `pub fn`s taking
/// `core_id` to the lock's `per_core_state_matrix` list; this table is held
/// to the same set by the scan, so an entry point added to the lock is
/// classified here or the build fails.
const CORE_ENTRY_POINTS: &[CoreEntryPoint] = &[
    CoreEntryPoint {
        signature: "pub fn release_read(&self, core_id: u8) {",
        guards: &[CoreGuard::Refuses(
            "self.held[core_id as usize].load(Ordering::Acquire) != HELD_READ",
        )],
        shared_write: Some("self.state.fetch_sub(1"),
    },
    CoreEntryPoint {
        signature: "pub fn release_write(&self, core_id: u8) {",
        guards: &[CoreGuard::Refuses(
            "self.held[core_id as usize].load(Ordering::Acquire) != HELD_WRITE",
        )],
        shared_write: Some("self.state.fetch_and(READER_MASK"),
    },
    CoreEntryPoint {
        signature: "pub fn cancel(&self, core_id: u8, ticket: u64) -> CancelOutcome {",
        guards: &[
            CoreGuard::Refuses("self.held[core_id as usize].load(Ordering::Acquire) != HELD_NONE"),
            CoreGuard::Binds("own", REQUEST_LOAD_EXPR),
            CoreGuard::Refuses("own == NO_REQUEST"),
        ],
        shared_write: Some("self.cancelled[core_id as usize].store("),
    },
    CoreEntryPoint {
        signature: "pub fn complete_read(&self, core_id: u8, ticket: u64) {",
        guards: &[
            CoreGuard::Refuses("self.held[core_id as usize].load(Ordering::Acquire) != HELD_NONE"),
            CoreGuard::CallsPrefix("let (ticket, mode) = self.own_request(core_id, ticket,"),
        ],
        shared_write: Some("self.enter_as_reader(core_id)"),
    },
    CoreEntryPoint {
        signature: "pub fn complete_write(&self, core_id: u8, ticket: u64) {",
        guards: &[
            CoreGuard::Refuses("self.held[core_id as usize].load(Ordering::Acquire) != HELD_NONE"),
            CoreGuard::CallsPrefix("let (ticket, mode) = self.own_request(core_id, ticket,"),
        ],
        shared_write: Some("compare_exchange(0, WRITER_BIT"),
    },
    CoreEntryPoint {
        signature: "pub fn enqueue(&self, core_id: u8, mode: HeldMode) -> u64 {",
        guards: &[
            CoreGuard::Binds("own", REQUEST_LOAD_EXPR),
            CoreGuard::Refuses("own != NO_REQUEST"),
            CoreGuard::Refuses("self.held[core_id as usize].load(Ordering::Acquire) != HELD_NONE"),
        ],
        shared_write: Some("self.take_ticket(core_id, mode)"),
    },
    CoreEntryPoint {
        signature: "pub fn acquire_read(&self, core_id: u8) {",
        guards: &[CoreGuard::Refuses("self.involved(core_id)")],
        shared_write: Some("self.enqueue(core_id, HeldMode::Read)"),
    },
    CoreEntryPoint {
        signature: "pub fn acquire_write(&self, core_id: u8) {",
        guards: &[CoreGuard::Refuses("self.involved(core_id)")],
        shared_write: Some("self.enqueue(core_id, HeldMode::Write)"),
    },
    CoreEntryPoint {
        signature: "pub fn try_acquire_read(&self, core_id: u8) -> bool {",
        guards: &[CoreGuard::Refuses("self.involved(core_id)")],
        shared_write: Some("self.try_take_served_ticket("),
    },
    CoreEntryPoint {
        signature: "pub fn try_acquire_write(&self, core_id: u8) -> bool {",
        guards: &[CoreGuard::Refuses("self.involved(core_id)")],
        shared_write: Some("self.try_take_served_ticket("),
    },
    CoreEntryPoint {
        signature: "pub fn acquire_read_guard(&self, core_id: u8) -> QueuedRwLockReadGuard<'_> {",
        guards: &[
            CoreGuard::Binds("acquired", "!self.involved(core_id)"),
            CoreGuard::Encloses("acquired", "self.acquire_read(core_id)"),
        ],
        shared_write: None,
    },
    CoreEntryPoint {
        signature: "pub fn acquire_write_guard(&self, core_id: u8) -> QueuedRwLockWriteGuard<'_> {",
        guards: &[
            CoreGuard::Binds("acquired", "!self.involved(core_id)"),
            CoreGuard::Encloses("acquired", "self.acquire_write(core_id)"),
        ],
        shared_write: None,
    },
];

/// The two helpers the guards above go through, held to what they promise:
/// `involved` is exactly the disjunction of the two loads, and
/// `own_request` binds the request load and refuses on it with an
/// `assert!` that survives release builds.
const CORE_HELPERS: &[CoreEntryPoint] = &[
    CoreEntryPoint {
        signature: "fn involved(&self, core_id: u8) -> bool {",
        guards: &[CoreGuard::CallsPrefix(
            "self.held[core_id as usize].load(Ordering::Acquire) != HELD_NONE \
             || self.request[core_id as usize].load(Ordering::Acquire) != NO_REQUEST",
        )],
        shared_write: None,
    },
    CoreEntryPoint {
        signature:
            "fn own_request(&self, core_id: u8, ticket: u64, entry: &str) -> (u64, HeldMode) {",
        guards: &[
            CoreGuard::Binds("own", REQUEST_LOAD_EXPR),
            CoreGuard::CallsPrefix("assert!(own != NO_REQUEST,"),
        ],
        shared_write: None,
    },
];

/// Does this top-level statement rebind `name`?  A `let`, a `let mut`, or
/// an assignment — the last binding wins, so a rebinding between the pinned
/// load and the guard that reads the name changes what the guard decides
/// on while keeping every token.
fn statement_rebinds(key: &str, name: &str) -> bool {
    key.starts_with(&format!("let{name}="))
        || key.starts_with(&format!("letmut{name}="))
        || key.starts_with(&format!("let{name}:"))
        || (key.starts_with(&format!("{name}=")) && !key.starts_with(&format!("{name}==")))
}

/// Is this top-level statement `if <wanted> { …; return … }` — the pinned
/// condition, and a block whose last top-level statement diverges?  The
/// block's own earlier statements may not leave either, for the reason
/// `tripwire_branch_halts` gives: a return before the return decides on
/// something else.
fn refusing_branch(statement: &str, wanted: &str) -> bool {
    let Some((if_at, block_open)) = top_level_if_statement(statement) else {
        return false;
    };
    if condition_key(&statement[if_at + 2..block_open]) != wanted {
        return false;
    }
    let Some(block_close) = matching_close_brace(statement, block_open) else {
        return false;
    };
    let statements = top_level_statements(statement, block_open, block_close);
    let Some((&(a, b), before)) = statements.split_last() else {
        return false;
    };
    statement_diverges(&statement[a..b])
        && !before
            .iter()
            .any(|&(x, y)| statement_may_exit(&statement[x..y]))
}

/// **PR #890 review round 4**: does `body` decide the executing core's case
/// the way `entry` pins?  Each guard must be a top-level statement of the
/// body in the pinned form, placed before the statement that performs the
/// shared write; a bound name a later guard reads must not be rebound in
/// between; and an `Encloses` guard's call must occur nowhere else.
fn core_entry_point_status(body: &str, entry: &CoreEntryPoint) -> Result<(), String> {
    let statements = top_level_statements_in(body, 0, body.len());
    let keys: Vec<String> = statements
        .iter()
        .map(|&(a, b)| condition_key(&body[a..b]))
        .collect();
    let write_index = match entry.shared_write {
        Some(write) => Some(
            statements
                .iter()
                .position(|&(a, b)| body[a..b].contains(write))
                .ok_or_else(|| {
                    format!("no longer performs `{write}`, so the pin on it would pass vacuously")
                })?,
        ),
        None => None,
    };
    let before_write = |index: usize, what: &str| -> Result<(), String> {
        match write_index {
            Some(w) if index >= w => Err(format!(
                "{what} is not a statement before the one performing `{}`: the decision \
                 has to precede the write it controls",
                entry.shared_write.unwrap_or("")
            )),
            _ => Ok(()),
        }
    };
    let mut last_binding: Option<(&str, usize)> = None;
    let not_rebound = |name: &str, from: usize, to: usize| -> Result<(), String> {
        if let Some((k, _)) = keys[from + 1..to]
            .iter()
            .enumerate()
            .find(|(_, key)| statement_rebinds(key, name))
        {
            let (a, b) = statements[from + 1 + k];
            return Err(format!(
                "`{name}` is rebound by `{}` between the pinned load and the guard that reads it",
                collapse_whitespace(body[a..b].trim())
            ));
        }
        Ok(())
    };
    for guard in entry.guards {
        match *guard {
            CoreGuard::Refuses(cond) => {
                let wanted = condition_key(cond);
                let index = statements
                    .iter()
                    .position(|&(a, b)| refusing_branch(&body[a..b], &wanted))
                    .ok_or_else(|| {
                        format!(
                            "no top-level `if {cond} {{ … }}` whose block ends in a diverging \
                             `return` — an inverted, widened or rewritten condition keeps the \
                             tokens and decides the wrong case, a `return` moved out of the \
                             block decides nothing, and a branch nested under a further \
                             condition or attribute decides only when that holds"
                        )
                    })?;
                before_write(index, &format!("the branch `if {cond}`"))?;
                if let Some((name, at)) = last_binding {
                    if word_occurrences(cond, name) > 0 {
                        not_rebound(name, at, index)?;
                    }
                }
            }
            CoreGuard::Binds(name, rhs) => {
                let wanted = condition_key(&format!("let {name} = {rhs};"));
                let index = keys.iter().position(|k| *k == wanted).ok_or_else(|| {
                    format!("no top-level `let {name} = {rhs};` — the load the guard reads")
                })?;
                before_write(index, &format!("the load `let {name} = …`"))?;
                last_binding = Some((name, index));
            }
            CoreGuard::CallsPrefix(prefix) => {
                let wanted = condition_key(prefix);
                let index = keys
                    .iter()
                    .position(|k| k.starts_with(&wanted))
                    .ok_or_else(|| format!("no top-level statement `{prefix} …`"))?;
                before_write(index, &format!("the statement `{prefix} …`"))?;
                if let Some((name, at)) = last_binding {
                    if word_occurrences(prefix, name) > 0 {
                        not_rebound(name, at, index)?;
                    }
                }
            }
            CoreGuard::Encloses(cond, call) => {
                let occurrences = body.matches(call).count();
                if occurrences != 1 {
                    return Err(format!(
                        "`{call}` occurs {occurrences} times; the acquisition must be performed \
                         inside `if {cond}` and nowhere else"
                    ));
                }
                let wanted = condition_key(cond);
                let call_key = condition_key(&format!("{call};"));
                let index = statements
                    .iter()
                    .position(|&(a, b)| {
                        let statement = &body[a..b];
                        let Some((if_at, block_open)) = top_level_if_statement(statement) else {
                            return false;
                        };
                        if condition_key(&statement[if_at + 2..block_open]) != wanted {
                            return false;
                        }
                        let Some(block_close) = matching_close_brace(statement, block_open) else {
                            return false;
                        };
                        let inner = top_level_statements(statement, block_open, block_close);
                        inner.len() == 1
                            && condition_key(&statement[inner[0].0..inner[0].1]) == call_key
                    })
                    .ok_or_else(|| {
                        format!(
                            "no top-level `if {cond} {{ {call}; }}` — the acquisition must be \
                             the branch's only statement"
                        )
                    })?;
                if let Some((name, at)) = last_binding {
                    if word_occurrences(cond, name) > 0 {
                        not_rebound(name, at, index)?;
                    }
                }
            }
        }
    }
    Ok(())
}

/// Token-preserving self-check for `core_entry_point_status`.  Every
/// mutation keeps the tokens a presence check would look for and breaks
/// the relation; each must be refused, the good body accepted, and no
/// mutation may leave its fixture unchanged.
/// **PR #890 review round 5**: every name in `entry_points` is called on
/// the lock — `lock.<name>(` — inside the brace-matched body of
/// `run_unit`, the one function whose arms are the loom enumeration's
/// units.  The body is resolved with `enclosing_fn_span`, so a call
/// anywhere else in the file — a sibling model, a sequential test, a
/// docstring on the kept view — does not satisfy it.
fn run_unit_covers_entry_points(stripped: &str, entry_points: &[String]) -> Result<(), String> {
    let signature = "fn run_unit(";
    let Some(at) = stripped.find(signature) else {
        return Err("`run_unit` is not defined.".to_string());
    };
    let Some(open) = stripped[at..].find('{').map(|i| at + i) else {
        return Err("`run_unit` has no body.".to_string());
    };
    let Some((name, start, end)) = enclosing_fn_span(stripped, open + 1) else {
        return Err("`run_unit`'s body cannot be brace-matched.".to_string());
    };
    if name != "run_unit" {
        return Err(format!("the body at `run_unit` resolves to `{name}`."));
    }
    let body = &stripped[start..=end];
    let missing: Vec<&String> = entry_points
        .iter()
        .filter(|name| !body.contains(&format!("lock.{name}(")))
        .collect();
    if missing.is_empty() {
        Ok(())
    } else {
        Err(format!("No unit calls `lock.{}(`.", missing[0]))
    }
}

/// Holds `run_unit_covers_entry_points` to a relation-breaking mutation:
/// the fixture keeps every `lock.<name>(` token and moves one call out of
/// `run_unit` into a sibling function, which a whole-file search accepts
/// and the brace-matched body must refuse.
fn verify_run_unit_scanner() {
    const GOOD: &str = "
    fn run_unit(lock: &QueuedRwLock, core: u8, unit: Unit) {
        let in_read = || {
            assert_eq!(lock.peek_held(core), Some(HeldMode::Read));
        };
        match unit {
            Unit::A => {
                lock.acquire_read(core);
                in_read();
                lock.release_read(core);
            }
            Unit::B => {
                let t = lock.enqueue(core, HeldMode::Write);
                lock.cancel(core, t);
            }
        }
    }

    fn sibling(lock: &QueuedRwLock) {
        lock.complete_write(0, 0);
    }
";
    let all = ["acquire_read", "release_read", "enqueue", "cancel"].map(str::to_string);
    if let Err(why) = run_unit_covers_entry_points(GOOD, &all) {
        panic!("run_unit_covers_entry_points self-check: the good fixture is refused: {why}");
    }
    // Preserving mutation: the token stays in the file, outside the body.
    let with_sibling = ["acquire_read", "complete_write"].map(str::to_string);
    if run_unit_covers_entry_points(GOOD, &with_sibling).is_ok() {
        panic!(
            "run_unit_covers_entry_points self-check: a call in a sibling function \
             satisfied the unit coverage; the body is not being brace-matched."
        );
    }
    // Deleting mutation, for completeness: the name is nowhere.
    let absent = ["try_acquire_read".to_string()];
    if run_unit_covers_entry_points(GOOD, &absent).is_ok() {
        panic!("run_unit_covers_entry_points self-check: an uncalled entry point passed.");
    }
}

fn verify_core_entry_point_scanner() {
    const RELEASE: &str = "
        assert!((core_id as usize) < MAX_WAITERS, \"\");
        if self.held[core_id as usize].load(Ordering::Acquire) != HELD_READ {
            return;
        }
        self.held[core_id as usize].store(HELD_NONE, Ordering::Release);
        let prev = self.state.fetch_sub(1, Ordering::AcqRel);
        crate::cpu::sev();
";
    const CANCEL: &str = "
        if self.held[core_id as usize].load(Ordering::Acquire) != HELD_NONE {
            return CancelOutcome::Holding;
        }
        let own = self.request[core_id as usize].load(Ordering::Acquire);
        if own == NO_REQUEST {
            return CancelOutcome::Withdrawn;
        }
        let ticket = own - 1;
        self.request[core_id as usize].store(NO_REQUEST, Ordering::Release);
        self.cancelled[core_id as usize].store(own, Ordering::SeqCst);
";
    const GUARD: &str = "
        let acquired = !self.involved(core_id);
        if acquired {
            self.acquire_read(core_id);
        }
        QueuedRwLockReadGuard {
            lock: self,
            core_id,
            acquired,
        }
";
    let release = &CORE_ENTRY_POINTS[0];
    let cancel = &CORE_ENTRY_POINTS[2];
    let guard = &CORE_ENTRY_POINTS[10];
    for (fixture, entry) in [(RELEASE, release), (CANCEL, cancel), (GUARD, guard)] {
        if let Err(why) = core_entry_point_status(fixture, entry) {
            panic!(
                "core_entry_point_status self-check: the good `{}` is refused: {why}",
                entry.signature
            );
        }
    }
    // (fixture, entry, from, to, what the mutation keeps and breaks)
    let mutations: [(&str, &CoreEntryPoint, &str, &str, &str); 9] = [
        (
            RELEASE,
            release,
            "!= HELD_READ {",
            "== HELD_READ {",
            "the load and the branch, with the comparison inverted",
        ),
        (
            RELEASE,
            release,
            "!= HELD_READ {\n            return;\n        }",
            "!= HELD_READ {\n        }",
            "the branch, with its return removed",
        ),
        (
            RELEASE,
            release,
            "        if self.held[core_id as usize].load(Ordering::Acquire) != HELD_READ {\n            return;\n        }\n        self.held[core_id as usize].store(HELD_NONE, Ordering::Release);\n        let prev = self.state.fetch_sub(1, Ordering::AcqRel);\n",
            "        let _seen = self.held[core_id as usize].load(Ordering::Acquire);\n        self.held[core_id as usize].store(HELD_NONE, Ordering::Release);\n        let prev = self.state.fetch_sub(1, Ordering::AcqRel);\n        if self.held[core_id as usize].load(Ordering::Acquire) != HELD_READ {\n            return;\n        }\n",
            "a harmless earlier read, with the real branch moved below the write",
        ),
        (
            RELEASE,
            release,
            "        if self.held[core_id as usize].load(Ordering::Acquire) != HELD_READ {\n            return;\n        }\n",
            "        if prev_ok() {\n            if self.held[core_id as usize].load(Ordering::Acquire) != HELD_READ {\n                return;\n            }\n        }\n",
            "the branch, nested under a further condition",
        ),
        (
            RELEASE,
            release,
            "        if self.held[core_id as usize].load(Ordering::Acquire) != HELD_READ {\n",
            "        #[cfg(debug_assertions)]\n        if self.held[core_id as usize].load(Ordering::Acquire) != HELD_READ {\n",
            "the branch, under a debug-only attribute",
        ),
        (
            CANCEL,
            cancel,
            "        if own == NO_REQUEST {\n",
            "        let own = NO_REQUEST + 1;\n        if own == NO_REQUEST {\n",
            "the load and the branch, with the name rebound in between",
        ),
        (
            CANCEL,
            cancel,
            "        if own == NO_REQUEST {\n            return CancelOutcome::Withdrawn;\n        }\n        let ticket = own - 1;\n        self.request[core_id as usize].store(NO_REQUEST, Ordering::Release);\n        self.cancelled[core_id as usize].store(own, Ordering::SeqCst);\n",
            "        let ticket = own - 1;\n        self.request[core_id as usize].store(NO_REQUEST, Ordering::Release);\n        self.cancelled[core_id as usize].store(own, Ordering::SeqCst);\n        if own == NO_REQUEST {\n            return CancelOutcome::Withdrawn;\n        }\n",
            "the request branch, moved below the publish",
        ),
        (
            GUARD,
            guard,
            "        if acquired {\n            self.acquire_read(core_id);\n        }\n",
            "        self.acquire_read(core_id);\n        if acquired {\n        }\n",
            "the recorded decision, with the acquisition moved outside its branch",
        ),
        (
            GUARD,
            guard,
            "        let acquired = !self.involved(core_id);\n",
            "        let acquired = !self.involved(core_id);\n        let acquired = true;\n",
            "the recorded decision, rebound before the branch reads it",
        ),
    ];
    for (fixture, entry, from, to, what) in mutations {
        assert_eq!(
            fixture.matches(from).count(),
            1,
            "core_entry_point_status self-check: mutation `{what}` does not apply once"
        );
        let mutated = fixture.replacen(from, to, 1);
        assert_ne!(
            mutated, fixture,
            "core_entry_point_status self-check: `{what}` is inert"
        );
        if core_entry_point_status(&mutated, entry).is_ok() {
            panic!(
                "core_entry_point_status self-check: `{}` keeps {what} and is still accepted",
                entry.signature
            );
        }
    }
}

/// **WS-SM SM2** (closes the queued_rw_lock protocol contract): verify
/// that `queued_rw_lock.rs` retains the invariants that make the ticket
/// protocol deadlock-free.
///
/// This scanner previously pinned the MCS queue's guards — the
/// mode-encoded four-state `parked` machine and the stale-self tail
/// detection. That queue **deadlocked** (v0.32.147: the lock free,
/// `state == 0`, every core parked) and was replaced at v0.32.148 by a
/// ticket protocol with no linked structure at all, so those patterns no
/// longer exist to pin. Their scanner entries are gone rather than
/// weakened: they described machinery that is not there.
///
/// What replaces them is the property the whole deadlock-freedom
/// argument rests on, plus the exclusion invariant that outlived the
/// rewrite:
///
/// 1. **The ticket is passed on exactly once per issued ticket.** Both
///    `now_serving.fetch_add` (in `pass_turn`) and `next_ticket.fetch_add`
///    (in `take_ticket`) must be present. A regression that advances
///    `now_serving` by a store of some computed value can regress it and
///    admit two cores at once; one that drops the advance entirely
///    strands every later ticket — which is precisely how the MCS
///    version failed, with the duty to admit the next waiter resting on a
///    chain reference that could be stale or destroyed.
///
/// 2. **Writer admission is a CAS from exactly zero, never `fetch_or`.**
///    Carried over unchanged: `fetch_or` sets the writer bit even when
///    reader bits are set, producing the `WRITER_BIT | reader_bits` state
///    that directly violates writer-readers exclusion.
///
/// 3. **Every per-core entry point decides the executing core's case on
///    its own words, in a branch that controls the first shared write**
///    (PR #890 review rounds 2 and 3, the class behind them, and review
///    round 4).  `release_read` returns unless its held word reads
///    `HELD_READ`, before `self.state.fetch_sub(1`; `cancel` returns for a
///    holder and for a core with no request before it publishes its slot;
///    `complete_*` return for a holder and verify the request through
///    `own_request` before the state word moves; `enqueue` returns the
///    recorded ticket, or the holder's sentinel, before it takes one; the
///    fused and single-attempt acquisitions return on `involved` before
///    they enqueue; and the guards acquire only inside `if acquired`.
///    That is what makes a release by a non-holder, a withdrawal or
///    re-acquisition by a holder, and a second acquisition by a queued
///    core the spec's no-ops.  Round 2 checked the ORDER of the first
///    textual word read against the first write, and round 4 found the
///    gap that leaves: a harmless earlier read satisfies the order while
///    the real branch is inverted, or its `return` moved below the write.
///    So the check asks the question of **statements**
///    (`core_entry_point_status`): the controlling branch must be a
///    top-level `if` of the body whose condition is exactly the pinned
///    comparison and whose block ends in a diverging `return`, placed
///    before the statement that performs the write; a name the condition
///    reads must be bound by the pinned load and not rebound in between;
///    a helper that refuses inside is a pinned top-level call; and a
///    guard's acquisition must be the only occurrence of the call, inside
///    the pinned branch.  `verify_core_entry_point_scanner` holds the
///    checker itself to token-preserving mutations of each shape.
///
/// 4. **The per-core state matrix covers every entry point.**  The set of
///    `pub fn`s taking the executing core's id is derived from the code
///    and must equal the list the lock's `per_core_state_matrix` test
///    iterates, so an entry point added without a classification in
///    every per-core state fails the build rather than going untested.
///
/// 5. **The loom enumeration's units cover every entry point** (PR #890
///    review round 5).  `every_pair_of_units_is_safe` pairs the units
///    `run_unit` defines, and nothing held that function to the lock: a
///    new spelling of an acquisition need not have become a unit.  The
///    same derived set as check (4), less the observation-only `peek_*`
///    accessors, must each be called on the lock inside `run_unit`'s
///    brace-matched body (`run_unit_covers_entry_points`); a call in a
///    sibling test does not count, which `verify_run_unit_scanner` pins.
fn scan_queued_rw_lock_protocol_intact() {
    let path = "src/queued_rw_lock.rs";
    println!("cargo:rerun-if-changed={path}");
    let contents = match std::fs::read_to_string(path) {
        Ok(c) => c,
        Err(_) => return,
    };

    // WS-RR RR6.10: read the shared code view rather than a local
    // line-leading-comment filter.  The local one missed a trailing
    // `//` comment and every block comment that did not start its own
    // line, so a `self.now_serving.fetch_add(1` *mentioned* in either
    // would have satisfied check (1) with the call deleted — the
    // presence-versus-relation shape CLAUDE.md's key conventions
    // describe.  One question, one implementation.
    let (kept, stripped) = rust_code_views(&contents);

    // Check (1): the ticket hand-off primitives.
    let required = [
        (
            "self.now_serving.fetch_add(1",
            "the ticket is passed on by a monotone fetch_add",
        ),
        (
            "self.next_ticket.fetch_add(1",
            "tickets are issued by a monotone fetch_add",
        ),
    ];
    for (needle, why) in required {
        if !stripped.contains(needle) {
            panic!(
                "WS-SM SM2 protocol regression: `{path}` no longer contains \
                 `{needle}` ({why}).  `now_serving` must be advanced exactly \
                 once per issued ticket, unconditionally, by whoever that \
                 ticket admits — a reader on entry, a writer on exit.  That \
                 single property is the whole deadlock-freedom argument: it \
                 is what guarantees every issued ticket is eventually \
                 served.  The MCS queue this replaced had no such guarantee \
                 and deadlocked with the lock free.  If you intend to \
                 restructure the hand-off, update this scanner in lockstep \
                 and re-run the contention harness (400 attempts, 4 cores) \
                 plus the full suite 100x."
            );
        }
    }

    // Check (3): every entry point that takes the executing core's id
    // decides that core's case on its own words, in a branch that controls
    // the first write another core reads.  This is the class behind PR
    // #890 review rounds 2 and 3 — the held word first missing, then unread
    // by the withdrawal — closed by completing the lock's per-core
    // knowledge with the request word and pinning the decision at every
    // entry point rather than at the three the reviews named.  Round 2
    // pinned the ORDER of the first textual word read against the first
    // write; round 4 found the gap that leaves — a harmless earlier read
    // satisfies the order while the real `if` is inverted or its `return`
    // moved below the write — so the question is asked of statements
    // (`core_entry_point_status`, self-tested by
    // `verify_core_entry_point_scanner` on token-preserving mutations).
    // Located within the function's own brace-matched body: round 2 used
    // `enclosing_fn_body`, which ends a body at the first column-zero `}` —
    // for a method, the end of the `impl` block — so the "body" of
    // `release_read` ran to the lock's last method.
    //
    // What this pins is the CONTROL; that each entry point then does what
    // the words say — a no-op where the spec no-ops, a refusal where the
    // core has nothing to terminate, the operation otherwise — is decided
    // behaviourally by the lock's `per_core_state_matrix` test, whose
    // coverage check (4) holds to the code.
    verify_core_entry_point_scanner();
    for entry in CORE_ENTRY_POINTS {
        let definitions = stripped.matches(entry.signature).count();
        if definitions != 1 {
            panic!(
                "PR #890 protocol regression: `{path}` defines `{}` {definitions} \
                 times; the per-core entry points are part of the deployed lock's \
                 contract and each body is scanned here, which needs exactly one.",
                entry.signature
            );
        }
        let body = braced_block_after(&stripped, entry.signature).unwrap_or_else(|| {
            panic!(
                "PR #890 protocol regression: `{path}`'s `{}` has no brace-matched \
                 body to scan.",
                entry.signature
            )
        });
        if let Err(why) = core_entry_point_status(body, entry) {
            panic!(
                "PR #890 protocol regression (review round 4): in `{path}`, `{}`: {why}.  \
                 Every entry point decides the executing core's case — holding, queued, \
                 withdrawn, or none of these — on that core's own words, in a branch \
                 that returns before anything another core reads is written; that is \
                 what makes a release by a non-holder, a withdrawal or re-acquisition \
                 by a holder, and a second acquisition by a queued core the spec's \
                 no-ops, which the two-phase-locking unwind and the fused acquisitions \
                 rely on.",
                entry.signature
            );
        }
    }

    // The two helpers the guards go through.  A helper that stopped reading
    // a word, or refused only in debug builds, would let every entry point
    // above keep its call and lose its decision.
    for helper in CORE_HELPERS {
        let body = braced_block_after(&stripped, helper.signature).unwrap_or_else(|| {
            panic!(
                "PR #890 protocol regression: `{path}` no longer defines `{}`; the entry \
                 points decide the executing core's case through it.",
                helper.signature
            )
        });
        if let Err(why) = core_entry_point_status(body, helper) {
            panic!(
                "PR #890 protocol regression (review round 4): in `{path}`, `{}`: {why}.  \
                 Every entry point that calls it would keep the call and lose the decision \
                 it stands for.",
                helper.signature
            );
        }
    }

    // Check (4): the per-core state matrix covers every entry point.  The
    // set of `pub fn`s taking the executing core's id is DERIVED from the
    // code view; the list the lock's `per_core_state_matrix` test iterates
    // (`PER_CORE_ENTRY_POINTS`) is read from the string-keeping view; the
    // two must be the same set, so an entry point added to the lock
    // without a classification in every per-core state fails the build
    // rather than going untested.  An enumeration standing in for a
    // derivation is silent exactly when something new is added — the
    // shape CLAUDE.md's key conventions describe.
    let per_core_signature = "(&self, core_id: u8";
    let mut derived: Vec<String> = Vec::new();
    let mut search = 0usize;
    while let Some(hit) = stripped[search..].find("pub fn ") {
        let at = search + hit + "pub fn ".len();
        search = at;
        let name: String = stripped[at..]
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        if name.is_empty() {
            continue;
        }
        if stripped[at + name.len()..].starts_with(per_core_signature) && !derived.contains(&name) {
            derived.push(name);
        }
    }
    derived.sort();
    let list_header = "const PER_CORE_ENTRY_POINTS: &[&str] = &[";
    let list_definitions = kept.matches(list_header).count();
    if list_definitions != 1 {
        panic!(
            "PR #890 protocol regression: `{path}` defines `{list_header}` \
             {list_definitions} times; the per-core state matrix test iterates that \
             list and this check holds it to the lock's `pub fn`s taking `core_id`, \
             which needs exactly one."
        );
    }
    let list_start = kept
        .find(list_header)
        .map(|i| i + list_header.len())
        .unwrap();
    let list_end = list_start
        + kept[list_start..].find("];").unwrap_or_else(|| {
            panic!(
                "PR #890 protocol regression: `{path}`'s `PER_CORE_ENTRY_POINTS` is unterminated."
            )
        });
    let mut listed: Vec<String> = kept[list_start..list_end]
        .split('"')
        .skip(1)
        .step_by(2)
        .map(str::to_string)
        .collect();
    listed.sort();
    if derived != listed {
        panic!(
            "PR #890 protocol regression: `{path}`'s `PER_CORE_ENTRY_POINTS` \
             ({listed:?}) is not the set of its `pub fn`s that take the executing \
             core's id ({derived:?}).  Every such entry point is classified in every \
             per-core state by `per_core_state_matrix`; add the entry point to the \
             list and classify it, or remove the classification of one that no \
             longer exists."
        );
    }

    // Check (5): every per-core entry point but the accessors is exercised
    // by some loom unit.  `derived` is the set check (4) computed from the
    // code view; `run_unit` is read on the string-free view, brace-matched,
    // so a call quoted in a docstring or placed in a sibling test is not a
    // unit.
    verify_run_unit_scanner();
    let acting: Vec<String> = derived
        .iter()
        .filter(|name| !name.starts_with("peek_"))
        .cloned()
        .collect();
    if let Err(why) = run_unit_covers_entry_points(&stripped, &acting) {
        panic!(
            "PR #890 protocol regression: `{path}`'s loom enumeration does not cover \
             every entry point.  {why}  Add a unit to `run_unit` that calls it (it is \
             then paired with every other unit automatically), or move the call into \
             `run_unit` if a sibling model has it."
        );
    }

    // Check (2): forbidden fetch_or for writer admission.
    let forbidden_pattern = "self.state.fetch_or(WRITER_BIT";
    if stripped.contains(forbidden_pattern) {
        panic!(
            "WS-SM SM2 protocol regression: `{path}` contains the forbidden \
             pattern `{forbidden_pattern}`.  Writer admission MUST use \
             `state.compare_exchange(0, WRITER_BIT)` — never `fetch_or` — \
             because `fetch_or` unconditionally sets the writer bit even when \
             reader bits are set, producing the `WRITER_BIT | reader_bits` \
             state that directly violates writer-readers exclusion.  If you \
             intend to use a different admission mechanism, ensure it preserves \
             the SM2.A invariant: every reachable state is in \
             {{0}} ∪ {{1..=READER_MASK}} ∪ {{WRITER_BIT}} — never the union with \
             `WRITER_BIT | non-zero-reader-bits`."
        );
    }
}

/// **WS-RR RR1.4** regression guard: verify the outer-shareable TLBI
/// wrappers in `tlb.rs` keep their fail-closed FEAT_TLBIOS guard and
/// their balanced `.arch_extension` bracket.
///
/// `TLBI VMALLE1OS / VAE1OS / ASIDE1OS / VALE1OS` are FEAT_TLBIOS
/// (ARMv8.4-A).  Cortex-A76 — the core in the RPi5's BCM2712 — is
/// ARMv8.2-A and does not implement them, so on the project's first
/// hardware target the encodings are UNDEFINED.  Two properties keep
/// that from becoming a runtime trap, and neither is visible to any
/// compiler on the host:
///
///  1. Each wrapper calls `require_feat_tlbios()` before its `asm!`,
///     diverging into `cpu::fatal_halt()` when the PE cannot execute
///     the instruction.  Dropping the call would substitute an
///     undefined-instruction exception for a diagnosed halt.
///  2. Each `*OS` mnemonic sits inside a `.arch_extension tlb-rmi` …
///     `.arch_extension notlb-rmi` pair.  Dropping the *enable* breaks
///     the aarch64 build (loudly); dropping the *restore* leaves the
///     extension enabled for every later inline-asm block in the same
///     object, so a v8.4-only instruction elsewhere would silently
///     assemble.  That one fails open, which is why the balance is
///     pinned here rather than left to the aarch64 build to notice.
///
/// The scan runs over the comment-stripped source, so a docstring
/// mentioning `require_feat_tlbios` cannot satisfy it.  Both properties are
/// checked as ORDER, not presence: a guard below the `asm!` and a reversed
/// `.arch_extension` pair each leave every token in place while breaking
/// what the check means.  See CLAUDE.md's "A presence check is not a
/// relation check".
fn scan_tlb_rs_outer_shareable_guards_intact() {
    let path = "src/tlb.rs";
    println!("cargo:rerun-if-changed={path}");

    let contents = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            panic!("WS-RR RR1.4 scanner: failed to read {path}: {e}");
        }
    };

    // TWO views, byte-aligned with each other and with the file (see
    // `rust_code_views`).  `templates` keeps string contents, because the
    // assembly this scanner checks -- the `tlbi` mnemonics and the
    // `.arch_extension` bracket -- lives inside `asm!` template strings.
    // `code` blanks them, because an identifier inside a string is a
    // mention and must not satisfy a check that the wrapper CALLS its
    // guard: with one view for both, `let _note = "require_feat_tlbios()";`
    // stood in for the call and the scanner passed (PR #883 review round 3).
    let (templates, code) = rust_code_views(&contents);
    let stripped = &code;

    // The fail-closed helper itself must exist and must diverge.
    if !stripped.contains("fn require_feat_tlbios()") {
        panic!(
            "WS-RR RR1.4 regression: `{path}` no longer defines \
             `require_feat_tlbios()`.  It is the fail-closed guard that \
             keeps a `SharingDomain::Outer` binding from executing an \
             UNDEFINED instruction on a PE without FEAT_TLBIOS \
             (Cortex-A76 / RPi5).  See the `tlb.rs` module docstring, \
             section \"FEAT_TLBIOS is not baseline\"."
        );
    }
    // The guard must DIVERGE on the negative branch, and that is checked
    // inside the helper's own body rather than as a file-wide token.
    // `stripped.contains("fatal_halt()")` was satisfied by any occurrence
    // anywhere in `tlb.rs`, so neutering the helper to `return;` while a
    // `fatal_halt()` remained elsewhere in the file passed cleanly -- the
    // per-wrapper ordering checks then proved only that an ineffective
    // helper was called before the `asm!` (PR #883 review, round 2).
    let guard_body = enclosing_fn_body(stripped, "fn require_feat_tlbios()").unwrap_or_else(|| {
        panic!(
            "WS-RR RR1.4 scanner: could not delimit the body of \
                 `{path}::require_feat_tlbios`.  If the helper was \
                 restructured, update this scanner so the fail-closed \
                 contract stays pinned."
        )
    });
    let negative_branch =
        braced_block_after(guard_body, "if !has_feat_tlbios()").unwrap_or_else(|| {
            panic!(
                "WS-RR RR1.4 regression: `{path}::require_feat_tlbios` no \
                 longer branches on `if !has_feat_tlbios()`.  The guard's \
                 whole purpose is to act when the probe says the feature \
                 is ABSENT; a differently-shaped condition is not \
                 something this scanner can verify, so it must be \
                 re-pinned deliberately."
            )
        });
    // The call must be UNCONDITIONAL within that branch, which means it has
    // to sit at the branch's own statement level.  `contains` cannot see
    // that: it is satisfied by a `fatal_halt()` nested inside any construct,
    // including one whose condition is the negation of the branch's own --
    //
    //     if !has_feat_tlbios() { if has_feat_tlbios() { fatal_halt(); } }
    //
    // -- which keeps every token the check searched for and diverges on
    // exactly the PEs that do not need it (PR #883 review round 3).  So
    // nested blocks are removed and the remaining top-level statements are
    // what must reach the call.
    let top_level = statements_at_block_level(negative_branch);
    let halt_at = top_level.find("fatal_halt()");
    let escapes_first = halt_at.is_some_and(|at| top_level[..at].contains("return"));
    if halt_at.is_none() || escapes_first {
        panic!(
            "WS-RR RR1.4 regression: the `if !has_feat_tlbios()` branch of \
             `{path}::require_feat_tlbios` does not unconditionally diverge \
             into `cpu::fatal_halt()`.\n\
             Branch body: {negative_branch:?}\n\
             At the branch's own statement level (nested blocks removed): \
             {top_level:?}\n\
             The guard must DIVERGE when FEAT_TLBIOS is absent.  Returning \
             normally leaves the caller to execute the UNDEFINED `TLBI \
             *OS` encoding, and falling back to the inner-shareable \
             variant would service only the inner domain while the caller \
             asked for the outer one -- leaving live stale translations on \
             the PEs outside it.\n\
             A `fatal_halt()` reached only from inside a nested `if`, \
             `match` or loop is not something this scanner can prove \
             executes, so it is rejected rather than accepted: the guard \
             must be re-pinned deliberately if it is ever restructured."
        );
    }

    // Every `*OS` wrapper must call the guard before its `asm!`.
    //
    // The list below is a FLOOR, not the source of truth: the wrappers that
    // actually need the guard are derived from the mnemonics `tlb.rs`
    // emits, so a fifth `*OS` wrapper added later is guarded from the day
    // it is written.  A hand-written list cannot see a wrapper that does
    // not exist yet -- the hole the TLBI gate had for its own local-wrapper
    // enumeration (PR #883 review round 4).
    let derived_os_wrappers = outer_shareable_emitters(&templates, &code);
    for name in &derived_os_wrappers {
        if !OS_WRAPPERS.contains(&name.as_str()) {
            panic!(
                "WS-RR RR1.4 regression: `{path}::{name}` emits a `TLBI \
                 *OS` mnemonic but is not in this scanner's OS_WRAPPERS \
                 list, so its FEAT_TLBIOS guard is never checked.\n\
                 Every outer-shareable wrapper must call \
                 `require_feat_tlbios()` before its `asm!`; add the name \
                 here so the ordering and `.arch_extension` bracket are \
                 pinned for it too."
            );
        }
    }

    const OS_WRAPPERS: [&str; 4] = [
        "tlbi_vmalle1os",
        "tlbi_vae1os",
        "tlbi_aside1os",
        "tlbi_vale1os",
    ];
    for name in OS_WRAPPERS {
        let signature = format!("pub fn {name}(");
        let Some(start) = stripped.find(&signature) else {
            panic!(
                "WS-RR RR1.4 regression: `{path}` no longer defines \
                 `pub fn {name}`.  The four outer-shareable wrappers are \
                 the only production route to the FEAT_TLBIOS \
                 instructions; if one was renamed, rename it in this \
                 scanner too so the guard stays pinned."
            );
        };
        // Top-level function bodies in this file end at a `}` in column
        // zero, so the next such line bounds the body.
        let body_start = start + signature.len();
        let body_end = stripped[body_start..]
            .find("\n}\n")
            .map(|i| body_start + i)
            .unwrap_or(stripped.len());
        let body = &stripped[body_start..body_end];

        let upper = name.trim_start_matches("tlbi_").to_ascii_uppercase();

        // POSITION, not mere presence.  A refactor that moved the guard
        // below the `asm!` would leave the call in the body and satisfy a
        // `contains` check, while the PE executed the UNDEFINED encoding
        // before ever reaching the fail-closed halt (PR #883 review).
        let guard_at = body.find("require_feat_tlbios()");
        let asm_at = body.find("asm!");
        match (guard_at, asm_at) {
            (None, _) => panic!(
                "WS-RR RR1.4 regression: `{path}::{name}` no longer calls \
                 `require_feat_tlbios()` before its `asm!`.\n\
                 `TLBI {upper}` is FEAT_TLBIOS (ARMv8.4-A) and is NOT \
                 implemented by Cortex-A76, the core in the RPi5's \
                 BCM2712.  Without the guard, a platform binding whose \
                 `sharingDomain` is `.outer` executes an UNDEFINED \
                 encoding instead of halting with a diagnosis."
            ),
            (Some(_), None) => panic!(
                "WS-RR RR1.4 scanner: `{path}::{name}` no longer contains \
                 an `asm!` block.  If the wrapper was rewritten, update \
                 this scanner so the FEAT_TLBIOS contract stays pinned."
            ),
            (Some(guard), Some(asm)) if guard > asm => panic!(
                "WS-RR RR1.4 regression: `{path}::{name}` calls \
                 `require_feat_tlbios()` AFTER its `asm!`, so the \
                 fail-closed guard runs only once the UNDEFINED `TLBI \
                 {upper}` has already executed.  The guard must precede \
                 the instruction it protects."
            ),
            _ => {}
        }

        // The `.arch_extension` bracket is checked PER WRAPPER and in
        // order.  File-wide counts cannot see a pair that is mismatched
        // across two wrappers, or a restore that precedes its own enable.
        // Read from the STRING-KEEPING view at the same byte offsets: the
        // assembler directives and the mnemonic are template contents, and
        // the identifier view has blanked them.
        let template_body = &templates[body_start..body_end];
        let enable_at = template_body.find(".arch_extension tlb-rmi");
        let restore_at = template_body.find(".arch_extension notlb-rmi");
        let mnemonic = format!("tlbi {}", upper.to_ascii_lowercase());
        let mnemonic_at = template_body.find(&mnemonic);
        match (enable_at, mnemonic_at, restore_at) {
            (Some(enable), Some(instr), Some(restore)) if enable < instr && instr < restore => {}
            (enable, instr, restore) => panic!(
                "WS-RR RR1.4 regression: `{path}::{name}` no longer wraps \
                 `{mnemonic}` in an ordered `.arch_extension tlb-rmi` … \
                 `notlb-rmi` pair (enable: {enable:?}, mnemonic: \
                 {instr:?}, restore: {restore:?}, as byte offsets in the \
                 function body).\n\
                 Without the enable the aarch64 build fails loudly; \
                 without the restore the extension stays live for every \
                 later inline-asm block in the same object, so a v8.4-only \
                 instruction added elsewhere would assemble silently and \
                 trap on the ARMv8.2-A target.  That direction fails OPEN, \
                 which is why the order is pinned rather than the count."
            ),
        }
    }

    // File-wide totals as well, so a stray enable outside any wrapper --
    // which the per-wrapper checks above cannot see -- is still caught.
    // Counted over the template view: the directives are string contents.
    let enables = templates.matches(".arch_extension tlb-rmi").count();
    let restores = templates.matches(".arch_extension notlb-rmi").count();
    if enables != OS_WRAPPERS.len() || restores != OS_WRAPPERS.len() {
        panic!(
            "WS-RR RR1.4 regression: `{path}` has {enables} \
             `.arch_extension tlb-rmi` enable(s) and {restores} \
             `notlb-rmi` restore(s); expected {expected} of each — one \
             pair per outer-shareable wrapper.\n\
             A pair outside the four wrappers leaves FEAT_TLBIOS \
             mnemonics assemblable for inline asm this scanner does not \
             inspect.",
            expected = OS_WRAPPERS.len(),
        );
    }
}

/// **WS-RR RR1.6**: choose an assembler that can build the three `.S`
/// sources for the *target* architecture, not the host's.
///
/// `cc`'s default search finds no cross compiler for
/// `aarch64-unknown-none-softfloat` on a typical x86 host and falls back to the
/// bare `cc` on `PATH`.  That silently hands `boot.S`, `vectors.S` and
/// `trap.S` to an x86 assembler, which reports every ARM64 mnemonic as
/// "no such instruction" — 54 errors from `boot.S` alone, all of which
/// look like broken assembly and are entirely an artefact of the
/// toolchain choice.  Diagnosing that once is cheap; diagnosing it on
/// every fresh clone is not, so the choice is made here.
///
/// ## Order of precedence
///
/// 1. **An explicit compiler wins.**  If the environment already names a
///    compiler for this target in a variable `cc` itself consults
///    (`CC_<target>`, `TARGET_CC`, `CC`), this function does nothing and
///    leaves `cc` to honour it.  A developer who has pointed the build at
///    a specific toolchain must not have it silently replaced.
/// 2. **`CROSS_COMPILE` is applied, not merely detected.**  It is the
///    conventional toolchain *prefix* and `cc` does **not** read it, so
///    returning early on it left `cc` to fall back to the host compiler
///    -- the failure this function exists to prevent.  The prefix is
///    expanded (`<prefix>gcc`, then `cc`, then `clang`), probed, and
///    installed via `build.compiler`.  A prefix that cannot assemble for
///    the target warns and falls through rather than being honoured
///    blindly or ignored.
/// 3. **Otherwise, probe candidates in order** and take the first that
///    actually assembles a trivial aarch64 translation unit:
///    the bare `cc` (only when the host is already aarch64, where it is
///    the native compiler), then the conventional bare-metal and
///    Linux cross prefixes, then `clang`, which is multi-target by
///    construction and needs only the `--target` flag `cc` already
///    passes it.
///
/// The probe compiles rather than merely checking for the binary on
/// `PATH`: a name being present says nothing about whether that build
/// of it has an AArch64 backend, and an assembler chosen on presence
/// alone reproduces exactly the failure this function exists to avoid.
///
/// If no candidate works, the panic names the target and lists what to
/// install, because "error occurred in cc-rs" with a wall of x86
/// assembler diagnostics is not an actionable message.
fn select_cross_assembler(build: &mut cc::Build) {
    let target = std::env::var("TARGET").unwrap_or_default();
    let host = std::env::var("HOST").unwrap_or_default();

    // 1a. Respect an explicit override.  These are the variables `cc`
    // ITSELF consults, so if any is set it has already decided and this
    // function must not second-guess it.
    let target_underscores = target.replace('-', "_");
    let cc_consulted = [
        format!("CC_{target}"),
        format!("CC_{target_underscores}"),
        "TARGET_CC".to_string(),
        "CC".to_string(),
    ];
    let mut overridden = false;
    for var in &cc_consulted {
        println!("cargo:rerun-if-env-changed={var}");
        if std::env::var_os(var).is_some() {
            overridden = true;
        }
    }
    if overridden {
        println!(
            "sele4n-hal: assembler selection deferred to the environment \
             (one of {cc_consulted:?} is set)"
        );
        return;
    }

    // 1b. `CROSS_COMPILE` is the conventional toolchain PREFIX, and `cc`
    // does NOT consult it.  Treating it as an override -- returning and
    // leaving `cc` to honour it -- was wrong in the one direction that
    // matters: `cc` resumed its default lookup, which on an x86 host is
    // the bare `cc`, which is exactly the host-assembler fallback this
    // whole function exists to prevent.  A developer who sets
    // `CROSS_COMPILE=aarch64-linux-gnu-` got the host assembler and 54
    // errors that look like broken ARM64 assembly (PR #883 review round
    // 5).
    //
    // So the prefix is APPLIED rather than merely detected: expanded to a
    // concrete compiler and probed like any other candidate.  If it does
    // not assemble for the target the probe falls through with a warning
    // rather than silently using it -- the developer named a toolchain,
    // and being told it cannot build this target is more useful than
    // either honouring it blindly or ignoring them.
    println!("cargo:rerun-if-env-changed=CROSS_COMPILE");
    if let Some(prefix) = std::env::var_os("CROSS_COMPILE") {
        let prefix = prefix.to_string_lossy().into_owned();
        for suffix in ["gcc", "cc", "clang"] {
            let candidate = format!("{prefix}{suffix}");
            if probe_assembles_aarch64(&candidate, &target) {
                println!(
                    "sele4n-hal: assembling .S sources for {target} with \
                     `{candidate}` (from CROSS_COMPILE={prefix})"
                );
                build.compiler(&candidate);
                return;
            }
        }
        println!(
            "cargo:warning=sele4n-hal: CROSS_COMPILE={prefix} names a \
             toolchain whose gcc/cc/clang cannot assemble for {target}; \
             falling through to the standard probe."
        );
    }

    // 2. Probe candidates.  `cc` is only a candidate when the host is
    // itself aarch64 — there it is the native compiler and the right
    // first choice; on an x86 host it is precisely the wrong answer.
    let host_is_aarch64 = host.starts_with("aarch64");
    let mut candidates: Vec<&str> = Vec::new();
    if host_is_aarch64 {
        candidates.push("cc");
    }
    candidates.extend([
        // Bare-metal (newlib / no-OS) cross toolchains.
        "aarch64-none-elf-gcc",
        "aarch64-elf-gcc",
        // Linux cross toolchains: their assembler is the same GNU as,
        // and these sources never link against a libc.
        "aarch64-linux-gnu-gcc",
        "aarch64-none-linux-gnu-gcc",
        // Multi-target by construction; `cc` passes it `--target`.
        "clang",
    ]);

    for candidate in &candidates {
        if probe_assembles_aarch64(candidate, &target) {
            println!("sele4n-hal: assembling .S sources for {target} with `{candidate}`");
            build.compiler(candidate);
            return;
        }
    }

    panic!(
        "WS-RR RR1.6: no assembler on PATH can build the AArch64 sources \
         for target `{target}`.\n\
         Tried, in order: {candidates:?}.\n\
         \n\
         Install one of:\n\
         - `clang` (any recent build; it is multi-target and needs no \
         extra packages)\n\
         - the `gcc-aarch64-linux-gnu` package (Debian/Ubuntu)\n\
         - a bare-metal `aarch64-none-elf` toolchain\n\
         \n\
         Or point the build at a specific one by exporting \
         `CC_{target_underscores}=<compiler>`.\n\
         \n\
         Without this, `cc` would fall back to the host `cc` and hand \
         ARM64 assembly to an x86 assembler."
    );
}

/// **WS-RR RR1.6**: can `candidate` assemble an AArch64 translation unit
/// for `target`?
///
/// Compiles a one-instruction `.S` file rather than checking `PATH` or
/// parsing `--version`: the question is whether this build of the tool
/// has an AArch64 backend, and only asking it to produce an object file
/// answers that.  A missing binary surfaces as a spawn error and is
/// reported as "cannot assemble", which is the correct answer for the
/// caller.
///
/// The probe writes into `OUT_DIR`, so it leaves nothing behind in the
/// source tree and is discarded with the rest of the build directory.
fn probe_assembles_aarch64(candidate: &str, target: &str) -> bool {
    use std::path::PathBuf;

    let Ok(out_dir) = std::env::var("OUT_DIR") else {
        // No OUT_DIR means we are not running under cargo; refuse to
        // guess rather than probing into the source tree.
        return false;
    };
    let out_dir = PathBuf::from(out_dir);

    let src = out_dir.join("rr1_assembler_probe.S");
    // `nop` is valid AArch64 and invalid on x86-family assemblers only
    // in combination with the `.arch` directive, so pin the ISA
    // explicitly: `.arch armv8-a` is rejected outright by an assembler
    // without an AArch64 backend, which is exactly the discrimination
    // this probe needs.  `msr daifset` additionally requires the A64
    // system-register parser, so a probe that passes really can handle
    // the sources.
    let probe_source = ".arch armv8-a\n.text\n.globl rr1_assembler_probe\nrr1_assembler_probe:\n    msr daifset, #0xf\n    nop\n    ret\n";
    if std::fs::write(&src, probe_source).is_err() {
        return false;
    }

    let obj = out_dir.join(format!(
        "rr1_assembler_probe_{}.o",
        candidate.replace(['/', '\\', '.'], "_")
    ));

    let mut cmd = std::process::Command::new(candidate);
    // `cc` passes clang an explicit `--target`; mirror that here so the
    // probe exercises the same configuration the real build will use.
    // GCC cross compilers encode their target in the binary name and
    // reject the flag, so it is added only for clang-like names.
    if candidate.contains("clang") && !target.is_empty() {
        cmd.arg(format!("--target={target}"));
    }
    cmd.arg("-c")
        .arg(&src)
        .arg("-o")
        .arg(&obj)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null());

    let ok = matches!(cmd.status(), Ok(status) if status.success());
    let _ = std::fs::remove_file(&obj);
    ok
}

/// **WS-RR RR1.4**: the body of a top-level `fn` in a scanned source.
///
/// Returns the text between the signature and the closing `}` that sits in
/// column zero.  Scanners in this file need to ask questions *about a
/// function* -- "does this branch diverge", "does the guard precede the
/// `asm!`" -- and a file-wide `contains` cannot answer either: it is
/// satisfied by any occurrence anywhere, including one in a different
/// function entirely.  See CLAUDE.md's "A presence check is not a relation
/// check".
fn enclosing_fn_body<'a>(source: &'a str, signature: &str) -> Option<&'a str> {
    let start = source.find(signature)? + signature.len();
    let end = source[start..].find("\n}\n").map(|i| start + i)?;
    Some(&source[start..end])
}

/// **WS-RR RR1.12**: functions in `tlb.rs` that emit a `TLBI *OS` mnemonic.
///
/// Derived from the template view (the mnemonic is `asm!` template
/// content) and attributed through the identifier view's brace-matched
/// function bodies, which are byte-aligned with it.  A wrapper emitting an
/// outer-shareable invalidation from outside any function cannot be
/// attributed, so it panics rather than passing unchecked.
fn outer_shareable_emitters(templates: &str, code: &str) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    let bytes = templates.as_bytes();
    let mut at = 0usize;
    while let Some(hit) = templates[at..].find("tlbi ") {
        let start = at + hit;
        // Must begin an assembly statement, not sit inside an identifier.
        let preceded_ok =
            start == 0 || matches!(bytes[start - 1], b' ' | b'\t' | b'\n' | b';' | b'"');
        at = start + 5;
        if !preceded_ok {
            continue;
        }
        let operation: String = templates[at..]
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric())
            .collect();
        if !operation.to_ascii_lowercase().ends_with("os") {
            continue;
        }
        let name = enclosing_fn_name(code, start);
        match name {
            Some(owner) => {
                if !found.contains(&owner) {
                    found.push(owner);
                }
            }
            None => panic!(
                "WS-RR RR1.4 scanner: `src/tlb.rs` emits `tlbi {operation}` \
                 outside any function, so the FEAT_TLBIOS guard cannot be \
                 attributed to a wrapper. Move the emission into a named \
                 wrapper."
            ),
        }
    }
    found
}

/// **WS-RR RR1.12**: the innermost `fn` whose brace-matched body contains
/// `offset`, or `None` at module scope.
fn enclosing_fn_name(code: &str, offset: usize) -> Option<String> {
    enclosing_fn_span(code, offset).map(|(name, _, _)| name)
}

/// The innermost `fn` whose brace-matched body contains `offset`, with the
/// byte offsets of that body's opening and closing braces — the span a
/// scanner needs to ask whether a guard precedes a call *in the same body*.
fn enclosing_fn_span(code: &str, offset: usize) -> Option<(String, usize, usize)> {
    let bytes = code.as_bytes();
    let mut best: Option<(String, usize, usize)> = None;
    let mut search = 0usize;
    while let Some(hit) = code[search..].find("fn ") {
        let at = search + hit;
        search = at + 3;
        if at > 0 && (bytes[at - 1].is_ascii_alphanumeric() || bytes[at - 1] == b'_') {
            continue;
        }
        // PR #889 review round 25: `r#` is part of the *spelling*, not the
        // name — `fn r#lean_real()` is `lean_real` — so a raw-identifier
        // definition read as `r`, and every allowlist entry, exemption and
        // gate attribution keyed on the enclosing function looked at the
        // wrong one.  Swept from the sibling finding against the Python
        // declaration collector; the body span below is unchanged.
        let after = code[at + 3..].trim_start();
        let ident = after.strip_prefix("r#").unwrap_or(after);
        let name: String = ident
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        if name.is_empty() {
            continue;
        }
        // One answer for "where does this `fn`'s body start", shared with the
        // dual scanner below (PR #895 review round 18).
        let Some(open) = fn_body_open_brace(code, at) else {
            continue;
        };
        let mut depth = 0usize;
        let mut end = open;
        for (index, ch) in code[open..].char_indices() {
            match ch {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        end = open + index;
                        break;
                    }
                }
                _ => {}
            }
        }
        if open < offset && offset < end && best.as_ref().is_none_or(|(_, s, _)| open > *s) {
            best = Some((name, open, end));
        }
    }
    best
}

/// **WS-RR RR1.12**: the assembly code view for the `.S` sources.
///
/// The `.S` files are preprocessed by a C compiler, so BOTH `//` and
/// `/* */` open comments there.  Thirteen scanners in this file carried a
/// line-based `//`-only stripper; a `/* */` splitting a token left it
/// invisible to them, exactly as it did to the TLBI containment gate.
/// Byte-aligned by blanking to spaces, which also splices a token that a
/// comment interrupts back together, as `cpp` does for the assembler.
///
/// C block comments do not nest, unlike Rust's.
fn asm_code_view(contents: &str) -> String {
    let bytes = contents.as_bytes();
    let mut out = bytes.to_vec();
    let mut index = 0usize;
    while index < bytes.len() {
        let end = if bytes[index..].starts_with(b"//") {
            bytes[index..]
                .iter()
                .position(|&b| b == b'\n')
                .map_or(bytes.len(), |p| index + p)
        } else if bytes[index..].starts_with(b"/*") {
            match contents[index + 2..].find("*/") {
                Some(offset) => index + 2 + offset + 2,
                None => bytes.len(),
            }
        } else {
            index += 1;
            continue;
        };
        for byte in out.iter_mut().take(end).skip(index) {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
        index = end;
    }
    String::from_utf8(out).expect("blanking preserves UTF-8")
}

/// **WS-RR RR1.12**: pin `rust_code_views`, because a stripper that stops
/// stripping fails SILENTLY -- every scanner reading it keeps reporting a
/// clean tree.
///
/// Each witness KEEPS the token it is about and changes only the relation:
/// the `//` moves inside a string, the identifier moves inside a string,
/// the brace moves inside a literal.  A witness that deletes the token is
/// passed by the line-based stripper this replaced, and so certifies
/// nothing (CLAUDE.md, "Test a gate by breaking the relation, not by
/// deleting the token").
fn verify_rust_code_views() {
    let case = |label: &str, source: &str, in_templates: &[&str], not_in_code: &[&str]| {
        let (templates, code) = rust_code_views(source);
        assert_eq!(
            templates.len(),
            source.len(),
            "WS-RR RR1.12: `{label}` -- template view is not byte-aligned"
        );
        assert_eq!(
            code.len(),
            source.len(),
            "WS-RR RR1.12: `{label}` -- code view is not byte-aligned"
        );
        for needle in in_templates {
            assert!(
                templates.contains(needle),
                "WS-RR RR1.12: `{label}` -- template view lost {needle:?}\n\
                 view: {templates:?}"
            );
        }
        for needle in not_in_code {
            assert!(
                !code.contains(needle),
                "WS-RR RR1.12: `{label}` -- code view kept {needle:?}, which \
                 is inside a string literal and is a mention, not a call\n\
                 view: {code:?}"
            );
        }
    };

    // An assembler comment and an instruction as sibling template lines on
    // ONE source line: the shape a line-based stripper deletes.
    case(
        "asm template comment does not hide the next template line",
        "asm!(\"// note\", \"tlbi vae1os, {0}\");\n",
        &["tlbi vae1os"],
        &["tlbi vae1os"],
    );
    // An identifier inside a string is a mention: it must not satisfy a
    // check that the code CALLS it.
    case(
        "an identifier in a string is not a call",
        "let _note = \"require_feat_tlbios()\";\nfoo();\n",
        &["require_feat_tlbios()"],
        &["require_feat_tlbios()"],
    );
    // An `extern "C"` ABI string is syntax and must survive the blanked
    // view, or every scanner asserting that an export still exists breaks.
    let (_, code) = rust_code_views("pub extern \"C\" fn handle_irq() { let s = \"data\"; }\n");
    assert!(
        code.contains("extern \"C\" fn handle_irq"),
        "WS-RR RR1.12: an `extern` ABI string was blanked: {code:?}"
    );
    assert!(
        !code.contains("data"),
        "WS-RR RR1.12: an ordinary string survived the blanked view: {code:?}"
    );

    // A real comment is blanked in BOTH views.
    let (templates, code) = rust_code_views("let a = 1; // secret\n");
    assert!(
        !templates.contains("secret") && !code.contains("secret"),
        "WS-RR RR1.12: a real `//` comment survived the views"
    );
    // Raw strings, escapes and nested block comments.
    let (templates, _) = rust_code_views("let s = r#\"a \" b // c\"#;\n");
    assert!(
        templates.contains("a \" b // c"),
        "WS-RR RR1.12: raw string body did not survive the template view"
    );
    let (_, code) = rust_code_views("let s = \"a\\\" // still string\"; let t = 1;\n");
    assert!(
        code.contains("let t = 1;"),
        "WS-RR RR1.12: an escaped quote ended the string early"
    );
    let (_, code) = rust_code_views("/* outer /* inner */ still */ let a = 1;\n");
    assert!(
        code.contains("let a = 1;") && !code.contains("still"),
        "WS-RR RR1.12: nested block comment mishandled"
    );
    // A lifetime is code, not a char literal; mistaking it swallows the
    // rest of the file.
    let (_, code) = rust_code_views("fn f<'a>(x: &'a str) -> &'a str { x }\n");
    assert!(
        code.contains("-> &'a str { x }"),
        "WS-RR RR1.12: a lifetime was lexed as a char literal: {code:?}"
    );
    // A brace inside a literal must not desynchronise block nesting.
    let (_, code) = rust_code_views("fn a() { let s = \"}\"; done(); }\n");
    assert_eq!(
        statements_at_block_level(&code).trim(),
        "fn a()",
        "WS-RR RR1.12: a brace inside a string literal closed the block"
    );
}

/// **WS-RR RR1.12**: the two Rust code views this build script scans.
///
/// Returns `(strings_kept, strings_blanked)`.  Both blank every comment;
/// they differ in whether a string literal's contents survive.  Both are
/// BYTE-ALIGNED with `contents` -- comment and string bytes are replaced by
/// spaces rather than removed, newlines preserved -- so an offset found in
/// one view names the same position in the other and in the original file,
/// and the two can be compared directly.
///
/// The distinction is load-bearing in both directions, and the line-based
/// stripper this replaces got both wrong:
///
///   * an `asm!` template is DATA the assembler consumes, so `tlbi vae1os`
///     and `.arch_extension tlb-rmi` must survive.  Truncating a line at
///     its first `//` deletes them whenever a sibling template line carries
///     an assembler comment.
///   * an identifier inside a string is a MENTION, not a call, so
///     `let _note = "require_feat_tlbios()";` must not satisfy the check
///     that the wrapper calls its guard.  It did: the scanner accepted a
///     `tlbi_vae1os` whose guard call had been replaced by that string,
///     which is the fail-open direction on the check that keeps an
///     UNDEFINED instruction off a Cortex-A76.
///
/// This mirrors `scripts/rust_code_view.py`, which serves the Python-side
/// gates; the two exist separately only because a build script cannot
/// import Python.  `verify_rust_code_views()` pins the semantics here.
fn rust_code_views(contents: &str) -> (String, String) {
    let src = contents.as_bytes();
    let mut kept = src.to_vec();
    let mut blanked = src.to_vec();
    let blank = |buffer: &mut [u8], from: usize, to: usize| {
        for byte in buffer.iter_mut().take(to).skip(from) {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
    };

    let mut i = 0usize;
    while i < src.len() {
        // Line comment.
        if src[i] == b'/' && i + 1 < src.len() && src[i + 1] == b'/' {
            let end = src[i..]
                .iter()
                .position(|&b| b == b'\n')
                .map_or(src.len(), |p| i + p);
            blank(&mut kept, i, end);
            blank(&mut blanked, i, end);
            i = end;
            continue;
        }
        // Block comment, nested.
        if src[i] == b'/' && i + 1 < src.len() && src[i + 1] == b'*' {
            let start = i;
            let mut depth = 0usize;
            while i < src.len() {
                if src[i..].starts_with(b"/*") {
                    depth += 1;
                    i += 2;
                } else if src[i..].starts_with(b"*/") {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
            blank(&mut kept, start, i);
            blank(&mut blanked, start, i);
            continue;
        }
        // Raw string: r"…", r#"…"#, br#"…"#, cr#"…"#.
        if let Some((body_start, body_end, end)) = raw_string_at(src, i) {
            blank(&mut blanked, body_start, body_end);
            i = end;
            continue;
        }
        // Ordinary, byte and C strings.
        if let Some((body_start, body_end, end)) = quoted_string_at(src, i) {
            // An `extern "C"` ABI string is SYNTAX, not data. Blanking it
            // turns `pub extern "C" fn f` into `pub extern " " fn f`, and
            // a scanner asserting that a required export still exists then
            // reports it missing -- or, worse, a differently-shaped check
            // reports it present when it is gone. ABI strings stay in both
            // views.
            if !preceded_by_keyword(src, i, b"extern") {
                blank(&mut blanked, body_start, body_end);
            }
            i = end;
            continue;
        }
        // Char literal (a lifetime such as `'a` is code and is left alone).
        if src[i] == b'\'' {
            if let Some(end) = char_literal_end(src, i) {
                blank(&mut blanked, i + 1, end - 1);
                i = end;
                continue;
            }
        }
        i += 1;
    }
    (
        String::from_utf8(kept).expect("blanking preserves UTF-8"),
        String::from_utf8(blanked).expect("blanking preserves UTF-8"),
    )
}

/// Is the token immediately before `at` exactly `keyword`?
fn preceded_by_keyword(src: &[u8], at: usize, keyword: &[u8]) -> bool {
    let mut end = at;
    while end > 0 && src[end - 1].is_ascii_whitespace() {
        end -= 1;
    }
    if end < keyword.len() || &src[end - keyword.len()..end] != keyword {
        return false;
    }
    let before = end - keyword.len();
    before == 0 || !(src[before - 1].is_ascii_alphanumeric() || src[before - 1] == b'_')
}

/// Start of body, end of body, and end of literal for a raw string at `at`.
fn raw_string_at(src: &[u8], at: usize) -> Option<(usize, usize, usize)> {
    let mut cursor = at;
    if matches!(src.get(cursor), Some(b'b' | b'c')) {
        cursor += 1;
    }
    if src.get(cursor) != Some(&b'r') {
        return None;
    }
    // A preceding identifier byte means this is part of a longer name.
    if at > 0 && (src[at - 1].is_ascii_alphanumeric() || src[at - 1] == b'_') {
        return None;
    }
    cursor += 1;
    let hash_start = cursor;
    while src.get(cursor) == Some(&b'#') {
        cursor += 1;
    }
    if src.get(cursor) != Some(&b'"') {
        return None;
    }
    let hashes = cursor - hash_start;
    let body_start = cursor + 1;
    let mut scan = body_start;
    while scan < src.len() {
        // The length bound is part of the terminator test, not an
        // afterthought: `take(hashes)` over a short tail yields fewer
        // elements and `all` is vacuously true, so without it a `"` near
        // end-of-file would close a raw string whose hashes are not there.
        if src[scan] == b'"'
            && scan + 1 + hashes <= src.len()
            && src[scan + 1..scan + 1 + hashes].iter().all(|&b| b == b'#')
        {
            return Some((body_start, scan, scan + 1 + hashes));
        }
        scan += 1;
    }
    panic!("WS-RR RR1.12: unterminated raw string at byte {at}");
}

/// Start of body, end of body, and end of literal for a `"`-string at `at`.
fn quoted_string_at(src: &[u8], at: usize) -> Option<(usize, usize, usize)> {
    let quote = if src[at] == b'"' {
        at
    } else if matches!(src[at], b'b' | b'c')
        && src.get(at + 1) == Some(&b'"')
        && !(at > 0 && (src[at - 1].is_ascii_alphanumeric() || src[at - 1] == b'_'))
    {
        at + 1
    } else {
        return None;
    };
    let body_start = quote + 1;
    let mut scan = body_start;
    while scan < src.len() {
        match src[scan] {
            b'\\' => scan += 2,
            b'"' => return Some((body_start, scan, scan + 1)),
            _ => scan += 1,
        }
    }
    panic!("WS-RR RR1.12: unterminated string at byte {at}");
}

/// End offset of the char literal at `at`, or `None` for a lifetime.
///
/// `'a'` closes after one character or one escape; `'a` in `&'a str` or
/// `'outer: loop` never does.
fn char_literal_end(src: &[u8], at: usize) -> Option<usize> {
    let mut scan = at + 1;
    if src.get(scan) == Some(&b'\\') {
        scan += 2;
        while scan < src.len() && src[scan] != b'\'' {
            scan += 1;
        }
        return (src.get(scan) == Some(&b'\'')).then_some(scan + 1);
    }
    // Step over one whole UTF-8 scalar.
    scan += 1;
    while scan < src.len() && (src[scan] & 0xC0) == 0x80 {
        scan += 1;
    }
    (src.get(scan) == Some(&b'\'')).then_some(scan + 1)
}

/// **WS-RR RR1.4**: `block` with every nested `{...}` removed.
///
/// What remains is the block's OWN statement level -- the statements that
/// run unconditionally when the block is entered.  The distinction is the
/// whole content of a divergence check: a `fatal_halt()` anywhere inside
/// the block satisfies `contains`, but only one at this level is reached
/// on every path through it.
///
/// Removal, not extraction: an unbalanced block (which cannot occur in
/// source the compiler has already accepted, since this scanner runs on
/// `tlb.rs` at build time) leaves the tail dropped, which makes the result
/// *shorter* and so fails the caller's check rather than passing it.
fn statements_at_block_level(block: &str) -> String {
    let mut depth = 0usize;
    let mut out = String::with_capacity(block.len());
    for ch in block.chars() {
        match ch {
            '{' => depth += 1,
            '}' => depth = depth.saturating_sub(1),
            _ if depth == 0 => out.push(ch),
            _ => {}
        }
    }
    out
}

/// **WS-RR RR1.4**: the brace-delimited block introduced by `header`.
///
/// Brace-matched rather than delimited by the next `}`, so a nested block
/// inside the branch does not truncate it.  String and char literals are
/// not tracked: the scanned bodies are guard clauses, not parsers, and a
/// stray brace in a literal would make the block *shorter*, which fails
/// the caller's check rather than passing it -- the safe direction.
fn braced_block_after<'a>(source: &'a str, header: &str) -> Option<&'a str> {
    let header_at = source.find(header)?;
    let open = header_at + source[header_at..].find('{')?;
    let mut depth = 0usize;
    for (offset, ch) in source[open..].char_indices() {
        match ch {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(&source[open + 1..open + offset]);
                }
            }
            _ => {}
        }
    }
    None
}

/// PR #887 review round 3: **the not-ready abort path halts on hardware, and
/// the fallback frame is host-only.**
///
/// An EL0 abort leaves `ELR_EL1` on the faulting instruction, so a status
/// frame published by a not-ready core would be `eret`ed straight back into
/// the same abort — the wedge RR4 removed, reintroduced on the fallback.  The
/// relation this pins, on `deliver_fault`'s body: inside its
/// `#[cfg(feature = "hw_target")]` block the readiness guard's true branch
/// halts (the delivered arm), the text *after* that branch — the not-ready
/// path — calls `halt_abort_before_lean_ready(` and publishes no frame, and
/// every `set_return_frame(` outside the block sits under
/// `#[cfg(not(feature = "hw_target"))]`.  Presence is not enough on any of
/// the three: the helper called from the ready branch, a frame written before
/// the halt, or the host attribute dropped all keep every token, and
/// `verify_abort_fallback_scanner` runs exactly those mutations.
fn scan_trap_rs_abort_fallback_halts() {
    let path = "src/trap.rs";
    let raw = std::fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("build.rs: cannot read `{path}`: {e}"));
    if let Err(why) = abort_fallback_status(&raw) {
        panic!("PR #887 review round 3 regression: in `{path}`, {why}");
    }
}

/// The relation behind `scan_trap_rs_abort_fallback_halts`, on a source
/// text: `Ok(())` or the first reason it does not hold.  Reads the
/// strings-blanked view for structure and the strings-kept view for the two
/// `cfg` attributes, which are literals.
fn abort_fallback_status(raw: &str) -> Result<(), String> {
    let (kept, stripped) = rust_code_views(raw);
    let sig = stripped
        .find("fn deliver_fault(")
        .ok_or_else(|| "no `fn deliver_fault(`".to_string())?;
    let open = block_open_after(&stripped, sig)
        .ok_or_else(|| "`deliver_fault` has no body".to_string())?;
    let close = matching_close_brace(&stripped, open)
        .ok_or_else(|| "`deliver_fault`'s body is unbalanced".to_string())?;
    let hw_attr = "#[cfg(feature = \"hw_target\")]";
    let host_attr = "#[cfg(not(feature = \"hw_target\"))]";
    let attr_at = open
        + kept[open..=close]
            .find(hw_attr)
            .ok_or_else(|| "`deliver_fault` has no `hw_target` block".to_string())?;
    let hw_open = block_open_after(&stripped, attr_at)
        .ok_or_else(|| "the `hw_target` attribute is not followed by a block".to_string())?;
    let hw_close = matching_close_brace(&stripped, hw_open)
        .ok_or_else(|| "the `hw_target` block is unbalanced".to_string())?;
    let guard_at = hw_open
        + stripped[hw_open..hw_close]
            .find("if crate::lean_ready::lean_ready(")
            .ok_or_else(|| "the `hw_target` block has no readiness guard".to_string())?;
    let ready_open = block_open_after(&stripped, guard_at)
        .ok_or_else(|| "the readiness guard has no block".to_string())?;
    let ready_close = matching_close_brace(&stripped, ready_open)
        .ok_or_else(|| "the readiness guard's block is unbalanced".to_string())?;
    let ready_branch = &stripped[ready_open..=ready_close];
    // Round 4 (PR #887): both halts are UNCONDITIONAL TERMINAL statements —
    // the last top-level statement of the delivered arm is the SM10.1 halt,
    // and the not-ready tail is exactly one statement, the helper call.  A
    // halt nested under `if frame.x0() == 0 { … }` keeps the token and lets
    // the function return on hardware, which is the wedge this pins against.
    let ready_statements = top_level_statements(&stripped, ready_open, ready_close);
    let ready_last = ready_statements
        .last()
        .map(|&(lo, hi)| stripped[lo..hi].trim())
        .unwrap_or("");
    if !(statement_diverges(ready_last) && ready_last.contains("fatal_halt(")) {
        return Err(
            "the delivered arm (the readiness guard's true branch) does not END in the \
                    unconditional `fatal_halt()` that is its fallback when no context was \
                    restored"
                .to_string(),
        );
    }
    // WS-BP BP7.6: the delivered arm returns through the restored frame
    // before it falls back to the halt — a top-level statement, not the last.
    let restored_returns = ready_statements.len() >= 2
        && ready_statements[..ready_statements.len() - 1]
            .iter()
            .any(|&(lo, hi)| is_restored_frame_return(stripped[lo..hi].trim()));
    if !restored_returns {
        return Err(
            "the delivered arm has no top-level `if crate::trap::take_restored() { return; }` \
                    ahead of its halt: a core whose successor the kernel installed would halt \
                    instead of running it"
                .to_string(),
        );
    }
    if ready_branch.contains("halt_abort_before_lean_ready(") {
        return Err(
            "`halt_abort_before_lean_ready(` sits inside the readiness guard's true \
                    branch; it is the NOT-ready path's halt and must follow that branch"
                .to_string(),
        );
    }
    let tail = &stripped[ready_close + 1..hw_close];
    let tail_statements = top_level_statements_in(&stripped, ready_close + 1, hw_close);
    let tail_is_the_halt = tail_statements.len() == 1
        && stripped[tail_statements[0].0..tail_statements[0].1]
            .trim()
            .starts_with("halt_abort_before_lean_ready(");
    if !tail_is_the_halt {
        return Err(
            "the not-ready path of the `hw_target` block (after the readiness guard's \
                    branch) is not exactly one unconditional `halt_abort_before_lean_ready(…)` \
                    statement — a not-ready core would return through the faulting instruction"
                .to_string(),
        );
    }
    if tail.contains("set_return_frame(") {
        return Err(
            "the not-ready path of the `hw_target` block publishes a return frame; an \
                    abort's frame is `eret`ed back into the abort"
                .to_string(),
        );
    }
    let body_kept = &kept[open..=close];
    let mut from = 0usize;
    while let Some(rel) = body_kept[from..].find("set_return_frame(") {
        let at = open + from + rel;
        from += rel + "set_return_frame(".len();
        if at > hw_open && at < hw_close {
            return Err("the `hw_target` block publishes a return frame".to_string());
        }
        let line_start = kept[..at].rfind('\n').map(|i| i + 1).unwrap_or(0);
        let before = kept[open..line_start].trim_end();
        if !before.ends_with(host_attr) {
            return Err(format!(
                "a `set_return_frame(` in `deliver_fault` is not immediately under \
                 `{host_attr}`; the fallback frame is the host lane's observable and must \
                 never be compiled for hardware"
            ));
        }
    }
    let helper = stripped
        .find("fn halt_abort_before_lean_ready(")
        .ok_or_else(|| "no `fn halt_abort_before_lean_ready(`".to_string())?;
    let helper_open = block_open_after(&stripped, helper)
        .ok_or_else(|| "`halt_abort_before_lean_ready` has no body".to_string())?;
    let helper_close = matching_close_brace(&stripped, helper_open)
        .ok_or_else(|| "`halt_abort_before_lean_ready`'s body is unbalanced".to_string())?;
    if !stripped[helper..helper_open].contains("-> !") {
        return Err("`halt_abort_before_lean_ready` does not diverge (`-> !`)".to_string());
    }
    if !stripped[helper_open..=helper_close].contains("fatal_halt(") {
        return Err("`halt_abort_before_lean_ready` does not call `fatal_halt(`".to_string());
    }
    Ok(())
}

/// WS-BP BP7.6: is `statement` exactly the restored-frame return — the
/// unconditional `if crate::trap::take_restored() { return; }` that sends a
/// handler back through the context the Lean kernel installed?  Compared with
/// whitespace removed, so a negation, a different flag or a nested body is not
/// it.
fn is_restored_frame_return(statement: &str) -> bool {
    let squashed: String = statement.chars().filter(|c| !c.is_whitespace()).collect();
    squashed == "ifcrate::trap::take_restored(){return;}"
}

/// Token-preserving self-check for `abort_fallback_status`: the fixture is
/// no thinner than `deliver_fault` itself, and every mutation keeps the tokens
/// a presence check would look for.
fn verify_abort_fallback_scanner() {
    const GOOD: &str = r#"
#[allow(unused_variables)]
fn deliver_fault(frame: &mut TrapFrame, fallback_discriminant: u32) {
    #[cfg(feature = "hw_target")]
    {
        let core_id = crate::per_cpu::current_core_id_from_tpidr();
        if crate::lean_ready::lean_ready(core_id as usize) {
            extern "C" {
                fn lean_handle_fault(core_id: u64, esr: u64);
            }
            let (esr, elr) = (frame.esr_el1, frame.elr_el1);
            // SAFETY: the gate just checked; the entry lock serialises the commit.
            crate::kernel_entry::with_kernel_entry(core_id as usize, || unsafe {
                lean_handle_fault(core_id, esr);
            });
            if crate::trap::take_restored() {
                return;
            }
            crate::kprintln!("[core {}] fault delivered; halting (ESR=0x{:016x})", core_id, esr);
            crate::cpu::fatal_halt();
        }
        // A frame cannot fail-close an abort: halt.
        halt_abort_before_lean_ready(core_id, frame.esr_el1, frame.elr_el1);
    }
    #[cfg(not(feature = "hw_target"))]
    frame.set_return_frame(crate::svc_dispatch::error_frame_regs(fallback_discriminant));
}

#[cfg_attr(not(feature = "hw_target"), allow(dead_code))]
fn halt_abort_before_lean_ready(core_id: u64, esr: u64, elr: u64) -> ! {
    crate::kprintln!("[core {}] EL0 abort before ready (ESR=0x{:016x} ELR=0x{:016x})", core_id, esr, elr);
    crate::cpu::fatal_halt()
}
"#;
    if let Err(why) = abort_fallback_status(GOOD) {
        panic!("build.rs self-check: the good abort-fallback fixture was refused: {why}");
    }
    let mutations: [(&str, &str, &str); 11] = [
        (
            "the restored-frame return negated (token kept, relation inverted)",
            "            if crate::trap::take_restored() {\n",
            "            if !crate::trap::take_restored() {\n",
        ),
        (
            "the restored-frame return nested under a condition (token kept)",
            "            if crate::trap::take_restored() {\n                return;\n            }\n",
            "            if core_id == 0 {\n                if crate::trap::take_restored() {\n                    return;\n                }\n            }\n",
        ),
        (
            "the not-ready halt moved into the ready branch (token kept, path broken)",
            "            crate::cpu::fatal_halt();\n        }\n        // A frame cannot fail-close an abort: halt.\n        halt_abort_before_lean_ready(core_id, frame.esr_el1, frame.elr_el1);\n",
            "            halt_abort_before_lean_ready(core_id, frame.esr_el1, frame.elr_el1);\n            crate::cpu::fatal_halt();\n        }\n",
        ),
        (
            "a frame published on the not-ready path before the halt (both tokens kept)",
            "        halt_abort_before_lean_ready(core_id, frame.esr_el1, frame.elr_el1);\n",
            "        frame.set_return_frame(crate::svc_dispatch::error_frame_regs(fallback_discriminant));\n        halt_abort_before_lean_ready(core_id, frame.esr_el1, frame.elr_el1);\n",
        ),
        (
            "the host-only attribute dropped from the fallback frame (token kept, compiled for hardware)",
            "    #[cfg(not(feature = \"hw_target\"))]\n    frame.set_return_frame(",
            "    frame.set_return_frame(",
        ),
        (
            "the not-ready halt reduced to a string literal",
            "        halt_abort_before_lean_ready(core_id, frame.esr_el1, frame.elr_el1);\n",
            "        let _why = \"halt_abort_before_lean_ready(core_id, esr, elr)\";\n",
        ),
        (
            "the not-ready halt reduced to a comment",
            "        halt_abort_before_lean_ready(core_id, frame.esr_el1, frame.elr_el1);\n",
            "        // halt_abort_before_lean_ready(core_id, frame.esr_el1, frame.elr_el1);\n",
        ),
        (
            "the delivered arm returning instead of halting (helper token kept)",
            "            crate::cpu::fatal_halt();\n        }\n",
            "            return;\n        }\n",
        ),
        // PR #887 review round 4: the halts must be unconditional terminal
        // statements, not tokens somewhere in their region.
        (
            "the not-ready halt nested under a condition",
            "        halt_abort_before_lean_ready(core_id, frame.esr_el1, frame.elr_el1);\n",
            "        if frame.x0() == 0 {\n            halt_abort_before_lean_ready(core_id, frame.esr_el1, frame.elr_el1);\n        }\n",
        ),
        (
            "the delivered arm's halt nested under a condition",
            "            crate::cpu::fatal_halt();\n        }\n",
            "            if core_id == 0 {\n                crate::cpu::fatal_halt();\n            }\n        }\n",
        ),
        (
            "a statement after the not-ready halt",
            "        halt_abort_before_lean_ready(core_id, frame.esr_el1, frame.elr_el1);\n    }\n",
            "        halt_abort_before_lean_ready(core_id, frame.esr_el1, frame.elr_el1);\n        let _ = frame.x0();\n    }\n",
        ),
    ];
    for (what, from, to) in mutations {
        assert!(
            GOOD.contains(from),
            "build.rs self-check: abort-fallback mutation `{what}` does not apply"
        );
        let mutated = GOOD.replacen(from, to, 1);
        assert_ne!(
            mutated, GOOD,
            "build.rs self-check: abort-fallback mutation `{what}` is inert"
        );
        if abort_fallback_status(&mutated).is_ok() {
            panic!(
                "build.rs self-check: `abort_fallback_status` accepted a broken fixture: {what}"
            );
        }
    }
}

/// PR #887 review round 5: **a delivered syscall fault halts the core.**
///
/// The Lean dispatch answers a capability fault it delivered with outcome
/// tag 2 (`SyscallOutcome.faulted`), distinct from a block (tag 1): the
/// model restarts that caller *at* the `SVC` on its handler's reply, so
/// resuming it past the `SVC` would run a thread the model has waiting on a
/// fault.  Two relations, on the statement-level view: `dispatch_svc` decodes
/// tag 2 to `SvcOutcome::Faulted`, and the handler's `Faulted` arm is exactly
/// one unconditional statement, the diverging
/// `halt_after_delivered_syscall_fault(`.  PR #1092 review: the `Blocked` arm
/// is held the same way to the diverging `halt_after_unrestored_block(` — a
/// caller left blocked is resumed only by the delivery that unblocks it, so
/// no frame, and no reserved `x1` label, is written for it.
fn scan_trap_rs_faulted_outcome_halts() {
    let trap = std::fs::read_to_string("src/trap.rs")
        .unwrap_or_else(|e| panic!("build.rs: cannot read `src/trap.rs`: {e}"));
    let dispatch = std::fs::read_to_string("src/svc_dispatch.rs")
        .unwrap_or_else(|e| panic!("build.rs: cannot read `src/svc_dispatch.rs`: {e}"));
    if let Err(why) = faulted_outcome_status(&trap, &dispatch) {
        panic!("PR #887 review round 5 regression: {why}");
    }
}

/// The relation behind `scan_trap_rs_faulted_outcome_halts`, on the two
/// source texts: `Ok(())` or the first reason it does not hold.
///
/// **PR #887 review round 7: the decode and the arm are located, not found.**
/// The round-5 cut asked whether `svc_dispatch.rs` *contained*
/// `2 => Ok(SvcOutcome::Faulted),` — a whole-file presence check a helper or
/// a `#[cfg(test)]` block satisfies while `dispatch_svc`'s own match maps
/// tag 2 to `Blocked` — and took the *first textual* `SvcOutcome::Faulted) =>`
/// arm in the handler, which a decoy match nested under a condition supplies
/// while the live arm publishes a frame.  Both questions are now asked of the
/// statement that answers them (`dispatch_decodes_faulted`,
/// `handler_faulted_arm_halts`).
fn faulted_outcome_status(trap_raw: &str, dispatch_raw: &str) -> Result<(), String> {
    let (_, dispatch) = rust_code_views(dispatch_raw);
    dispatch_decodes_faulted(&dispatch)?;
    let (_, trap) = rust_code_views(trap_raw);
    handler_faulted_arm_halts(&trap)?;
    svc_arm_readiness_gate_status(&trap, &dispatch)
}

/// The `sync_class::SVC` arm of `handle_synchronous_exception`'s terminal
/// routing match, as `(block_open, block_close, handler_body_open)`.
fn svc_arm_block(trap: &str) -> Result<(usize, usize, usize), String> {
    let needle = "fn handle_synchronous_exception(";
    if trap.matches(needle).count() != 1 {
        return Err(format!(
            "`trap.rs` declares `fn handle_synchronous_exception(` {} times",
            trap.matches(needle).count()
        ));
    }
    let handler = trap.find(needle).unwrap_or(0);
    let body_open = block_open_after(trap, handler)
        .ok_or_else(|| "`handle_synchronous_exception` has no body".to_string())?;
    let body_close = matching_close_brace(trap, body_open)
        .ok_or_else(|| "`handle_synchronous_exception`'s body is unbalanced".to_string())?;
    let routing = terminal_routing_match(trap, body_open, body_close)?;
    let routing_text = trap[routing.0..routing.1].trim_start();
    let routing_at = routing.1 - routing_text.len();
    let arms = match_arm_spans(routing_text)
        .ok_or_else(|| "the terminal routing match could not be parsed".to_string())?;
    let svc: Vec<&MatchArm> = arms
        .iter()
        .filter(|arm| routing_text[arm.pattern.0..arm.pattern.1].trim() == "sync_class::SVC")
        .collect();
    if svc.len() != 1 {
        return Err(format!(
            "the terminal routing match has {} `sync_class::SVC` arms",
            svc.len()
        ));
    }
    let (svc_open, svc_end) = (routing_at + svc[0].body.0, routing_at + svc[0].body.1);
    if trap.as_bytes().get(svc_open) != Some(&b'{') {
        return Err("the `sync_class::SVC` arm is not a block".to_string());
    }
    Ok((svc_open, svc_end - 1, body_open))
}

/// **PR #889 review**: in the SVC arm, the readiness gate precedes **every**
/// outcome.  The relation, on the statement-level view of the arm:
///
///   * exactly one top-level statement is `if !crate::lean_ready::lean_ready(<core>) { … }`,
///     with no `||` or `&&` in the condition, and `<core>` names the executing
///     PE (`ready_argument_is_executing_core`: `current_core_id_from_tpidr()`
///     inline, or a binding a dominating statement makes from it);
///   * that statement comes **before** the `let dispatched = …` binding — so
///     before the full-width narrowing of `x7`, the prefilters inside
///     `dispatch_svc`, and the unknown-syscall delivery;
///   * its block's last top-level statement is a call to
///     `crate::svc_dispatch::halt_syscall_before_lean_ready(…)`; and
///   * that helper (in `svc_dispatch.rs`) is declared `-> !` and ends in
///     `fatal_halt(`.
///
/// A behavioural test cannot pin this: `handle_synchronous_exception` is
/// `extern "C"`, so the host lane's halt (a panic) aborts the test process
/// rather than unwinding into a `catch_unwind`.  Presence of the guard
/// somewhere in the arm is not the relation — after the binding, nested under a
/// condition, on a literal core, or ending in a frame write, the token is there
/// and the thread still resumes on a not-ready core.
fn svc_arm_readiness_gate_status(trap: &str, dispatch: &str) -> Result<(), String> {
    let allow_bare = bare_ready_call_resolves(trap) && bare_ready_call_resolves(dispatch);
    let (svc_open, svc_close, body_open) = svc_arm_block(trap)?;
    let statements = top_level_statements(trap, svc_open, svc_close);
    let text = |span: &(usize, usize)| trap[span.0..span.1].trim();
    let gates: Vec<usize> = (0..statements.len())
        .filter(|&i| {
            let t = text(&statements[i]);
            // PR #889 review round 9: the qualified path, or the bare
            // spelling where this file resolves it to the real gate.
            t.starts_with("if !crate::lean_ready::lean_ready(")
                || (allow_bare && t.starts_with("if !lean_ready("))
        })
        .collect();
    if gates.len() != 1 {
        return Err(format!(
            "the SVC arm has {} top-level `if !lean_ready(..)` statements; the readiness gate \
             must be exactly one, at the arm's top level",
            gates.len()
        ));
    }
    let gate = gates[0];
    let dispatched = (0..statements.len()).find(|&i| {
        let_binding_parts(strip_leading_attributes(text(&statements[i])))
            .is_some_and(|(pattern, _)| word_occurrences(pattern, "dispatched") > 0)
    });
    match dispatched {
        Some(d) if gate < d => {}
        Some(_) => {
            return Err(
                "the SVC arm's readiness gate comes AFTER the `dispatched` binding — the \
                 full-width narrowing, the prefilters and the unknown-syscall delivery run \
                 on a not-ready core before the gate is consulted"
                    .to_string(),
            )
        }
        None => return Err("the SVC arm binds no `dispatched`".to_string()),
    }
    let (gate_lo, gate_hi) = statements[gate];
    let gate_text = &trap[gate_lo..gate_hi];
    let cond_open = gate_text
        .find("lean_ready(")
        .map(|i| i + "lean_ready(".len())
        .ok_or_else(|| "the readiness gate has no `lean_ready(`".to_string())?;
    let cond_close = matching_close_paren(gate_text, cond_open - 1)
        .ok_or_else(|| "the readiness gate's `lean_ready(` is unbalanced".to_string())?;
    let condition_end = block_open_after(gate_text, cond_close)
        .ok_or_else(|| "the readiness gate has no block".to_string())?;
    let condition = &gate_text[..condition_end];
    if condition.contains("||") || condition.contains("&&") {
        return Err(
            "the SVC arm's readiness gate has a compound condition; the gate must be the \
             bare readiness test"
                .to_string(),
        );
    }
    let arg = gate_text[cond_open..cond_close].trim();
    if !ready_argument_is_executing_core(trap, body_open, gate_lo + cond_open, arg) {
        return Err(format!(
            "the SVC arm's readiness gate tests `lean_ready({arg})`, which does not name the \
             executing core"
        ));
    }
    let block_open = gate_lo + condition_end;
    let block_close = matching_close_brace(trap, block_open)
        .ok_or_else(|| "the readiness gate's block is unbalanced".to_string())?;
    let inner = top_level_statements(trap, block_open, block_close);
    let last = inner
        .last()
        .map(|&(lo, hi)| trap[lo..hi].trim())
        .unwrap_or("");
    let calls_halt = last.starts_with("crate::svc_dispatch::halt_syscall_before_lean_ready(")
        || last.starts_with("halt_syscall_before_lean_ready(");
    if !calls_halt {
        return Err(
            "the SVC arm's readiness gate does not END in `halt_syscall_before_lean_ready(..)` \
             — a not-ready core would fall through to the dispatch"
                .to_string(),
        );
    }
    let helper = "fn halt_syscall_before_lean_ready(";
    if dispatch.matches(helper).count() != 1 {
        return Err(format!(
            "`svc_dispatch.rs` declares `{helper}` {} times",
            dispatch.matches(helper).count()
        ));
    }
    let helper_at = dispatch.find(helper).unwrap_or(0);
    let helper_open = block_open_after(dispatch, helper_at)
        .ok_or_else(|| "`halt_syscall_before_lean_ready` has no body".to_string())?;
    let helper_close = matching_close_brace(dispatch, helper_open)
        .ok_or_else(|| "`halt_syscall_before_lean_ready`'s body is unbalanced".to_string())?;
    if !dispatch[helper_at..helper_open].contains("-> !") {
        return Err("`halt_syscall_before_lean_ready` does not diverge (`-> !`)".to_string());
    }
    let helper_last = top_level_statements(dispatch, helper_open, helper_close)
        .last()
        .map(|&(lo, hi)| dispatch[lo..hi].trim())
        .unwrap_or("");
    if !(statement_diverges(helper_last) && helper_last.contains("fatal_halt(")) {
        return Err("`halt_syscall_before_lean_ready` does not END in `fatal_halt(`".to_string());
    }
    Ok(())
}

/// In `dispatch_svc` (the strings-blanked `svc_dispatch.rs`): `tag` is bound
/// by exactly one top-level `let`, and that binding makes it the Lean
/// dispatch's outcome (`outcome_tag_binding_status`); no other top-level
/// statement but the terminal one mentions `tag`; the function's LAST
/// top-level statement — its value — is `match tag { … }`; that match has
/// exactly one `2 =>` arm, whose expression is `Ok(SvcOutcome::Faulted)`;
/// and `Faulted` occurs nowhere else in the body.
fn dispatch_decodes_faulted(dispatch: &str) -> Result<(), String> {
    let needle = "fn dispatch_svc(";
    let definitions = dispatch.matches(needle).count();
    if definitions != 1 {
        return Err(format!(
            "`svc_dispatch.rs` declares `fn dispatch_svc(` {definitions} times; the decode \
             is read off exactly one definition"
        ));
    }
    let at = dispatch.find(needle).unwrap_or(0);
    let open =
        block_open_after(dispatch, at).ok_or_else(|| "`dispatch_svc` has no body".to_string())?;
    let close = matching_close_brace(dispatch, open)
        .ok_or_else(|| "`dispatch_svc`'s body is unbalanced".to_string())?;
    let statements = top_level_statements(dispatch, open, close);
    let text = |span: &(usize, usize)| dispatch[span.0..span.1].trim();
    let &(last_lo, last_hi) = statements
        .last()
        .ok_or_else(|| "`dispatch_svc`'s body is empty".to_string())?;
    let bindings: Vec<&(usize, usize)> = statements
        .iter()
        .filter(|span| {
            let_binding_parts(strip_leading_attributes(text(span)))
                .is_some_and(|(pattern, _)| word_occurrences(pattern, "tag") > 0)
        })
        .collect();
    if bindings.len() != 1 {
        return Err(format!(
            "`dispatch_svc` binds `tag` {} times at its top level; the outcome tag must be \
             bound exactly once, from the Lean dispatch",
            bindings.len()
        ));
    }
    outcome_tag_binding_status(text(bindings[0]))?;
    for span in &statements {
        if span != bindings[0]
            && *span != (last_lo, last_hi)
            && word_occurrences(text(span), "tag") > 0
        {
            return Err(
                "`tag` is consumed by a top-level statement of `dispatch_svc` other than its \
                 binding and the terminal decode, so the decoded value need not be the Lean \
                 dispatch's"
                    .to_string(),
            );
        }
    }
    let last = dispatch[last_lo..last_hi].trim_start();
    if !last.starts_with("match tag {") {
        return Err(
            "`dispatch_svc`'s value is not `match tag { … }` — the decode of the Lean \
             outcome tag must be the function's terminal statement, not a match found \
             elsewhere in the file"
                .to_string(),
        );
    }
    let arms = match_arm_spans(last)
        .ok_or_else(|| "`dispatch_svc`'s terminal match could not be parsed".to_string())?;
    let two: Vec<&MatchArm> = arms
        .iter()
        .filter(|arm| last[arm.pattern.0..arm.pattern.1].trim() == "2")
        .collect();
    if two.len() != 1 {
        return Err(format!(
            "`dispatch_svc`'s terminal `match tag` has {} `2 =>` arms; outcome tag 2 must \
             be decoded by exactly one",
            two.len()
        ));
    }
    let expr = last[two[0].body.0..two[0].body.1]
        .trim()
        .trim_end_matches(',')
        .trim();
    if expr != "Ok(SvcOutcome::Faulted)" {
        return Err(format!(
            "`dispatch_svc` decodes outcome tag 2 to `{expr}`, not to \
             `Ok(SvcOutcome::Faulted)` — a delivered syscall fault would be read as a block \
             and resumed"
        ));
    }
    let mentions = word_occurrences(&dispatch[open..=close], "Faulted");
    if mentions != 1 {
        return Err(format!(
            "`Faulted` occurs {mentions} times in `dispatch_svc`; only the tag-2 arm may \
             name it"
        ));
    }
    Ok(())
}

/// PR #887 review round 7: is the top-level `let` statement `statement` of
/// `dispatch_svc` the binding that makes `tag` the Lean dispatch's outcome?
/// Two shapes are accepted:
/// `let tag = unsafe { lean_syscall_dispatch_cross_core(…) };` directly, or
/// the live one — `let (tag, …) = <bracket>(…, || { … })`, a closure that
/// binds `tag` that way exactly once and returns it in the tuple position the
/// pattern reads it from.  Anything else — a constant in that position with
/// the Lean call discarded, the call kept only inside a statement whose value
/// is not bound — is refused.
fn outcome_tag_binding_status(statement: &str) -> Result<(), String> {
    let (pattern, init) = let_binding_parts(strip_leading_attributes(statement))
        .ok_or_else(|| "`dispatch_svc`'s `tag` statement is not a `let` binding".to_string())?;
    let pattern_index = tuple_index_of(pattern, "tag").ok_or_else(|| {
        format!(
            "`dispatch_svc` binds `tag` through the pattern `{pattern}`, which the scanner \
             cannot resolve"
        )
    })?;
    if is_lean_outcome_call(init) {
        return if pattern == "tag" {
            Ok(())
        } else {
            Err(format!(
                "`dispatch_svc` binds the Lean call's value to `{pattern}`, not to `tag`"
            ))
        };
    }
    let closure_at = init.find("||").ok_or_else(|| {
        format!(
            "`dispatch_svc` binds `tag` from `{}`, which is neither the Lean call \
             `unsafe {{ lean_syscall_dispatch_cross_core(…) }}` nor a closure returning it",
            collapse_whitespace(init)
        )
    })?;
    let block_open = block_open_after(init, closure_at + 2)
        .ok_or_else(|| "`dispatch_svc`'s outcome closure has no block".to_string())?;
    if !init[closure_at + 2..block_open].trim().is_empty() {
        return Err("`dispatch_svc`'s outcome closure is not `|| { … }`".to_string());
    }
    let block_close = matching_close_brace(init, block_open)
        .ok_or_else(|| "`dispatch_svc`'s outcome closure is unbalanced".to_string())?;
    let statements = top_level_statements(init, block_open, block_close);
    let &(lo, hi) = statements
        .last()
        .ok_or_else(|| "`dispatch_svc`'s outcome closure is empty".to_string())?;
    let tail = init[lo..hi].trim();
    let value_index = tuple_index_of(tail, "tag").ok_or_else(|| {
        format!(
            "`dispatch_svc`'s outcome closure evaluates to `{}`, which does not return `tag`",
            collapse_whitespace(tail)
        )
    })?;
    if value_index != pattern_index {
        return Err(format!(
            "`dispatch_svc` reads `tag` from tuple position {pattern_index} but the closure \
             returns it in position {value_index}"
        ));
    }
    let inner: Vec<&str> = statements[..statements.len() - 1]
        .iter()
        .map(|&(a, b)| strip_leading_attributes(init[a..b].trim()).trim())
        .collect();
    let tag_bindings: Vec<(&str, &str)> = inner
        .iter()
        .filter_map(|s| let_binding_parts(s))
        .filter(|(p, _)| word_occurrences(p, "tag") > 0)
        .collect();
    if tag_bindings.len() != 1 {
        return Err(format!(
            "`dispatch_svc`'s outcome closure binds `tag` {} times; exactly once, from the \
             Lean call",
            tag_bindings.len()
        ));
    }
    let (p, i) = tag_bindings[0];
    if p != "tag" || !is_lean_outcome_call(i) {
        return Err(format!(
            "inside `dispatch_svc`'s outcome closure `tag` is bound from `{}`, not from \
             `unsafe {{ lean_syscall_dispatch_cross_core(…) }}`",
            collapse_whitespace(i)
        ));
    }
    for s in &inner {
        if strip_word_prefix(s, "tag").is_some_and(|rest| {
            let rest = rest.trim_start();
            rest.starts_with('=') && !rest.starts_with("==")
        }) {
            return Err("`tag` is assigned inside `dispatch_svc`'s outcome closure".to_string());
        }
    }
    Ok(())
}

/// Is `init` exactly `unsafe { lean_syscall_dispatch_cross_core(<args>) }`,
/// whitespace collapsed, arguments balanced, nothing after the call?
fn is_lean_outcome_call(init: &str) -> bool {
    let collapsed = collapse_whitespace(init);
    let prefix = "unsafe { lean_syscall_dispatch_cross_core";
    if !collapsed.starts_with(prefix) || collapsed.as_bytes().get(prefix.len()) != Some(&b'(') {
        return false;
    }
    match matching_close_paren(&collapsed, prefix.len()) {
        Some(close) => collapsed[close + 1..].trim() == "}",
        None => false,
    }
}

/// In `handle_synchronous_exception` (the strings-blanked `trap.rs`): the
/// terminal routing match (`terminal_routing_match`) has exactly one
/// `sync_class::SVC` arm; in that arm's block `dispatched` is bound by
/// exactly one top-level `let` whose initializer is the dispatch itself
/// (`dispatched_binding_status`), occurs exactly twice, and is the scrutinee
/// of the block's LAST top-level statement `match dispatched { … }`; that
/// match has exactly one `Ok(crate::svc_dispatch::SvcOutcome::Faulted)` arm,
/// whose block is the single unconditional statement
/// `halt_after_delivered_syscall_fault(frame);`; `Faulted` occurs nowhere
/// else in the handler; and the helper diverges into `fatal_halt`.
fn handler_faulted_arm_halts(trap: &str) -> Result<(), String> {
    let needle = "fn handle_synchronous_exception(";
    let definitions = trap.matches(needle).count();
    if definitions != 1 {
        return Err(format!(
            "`trap.rs` declares `fn handle_synchronous_exception(` {definitions} times"
        ));
    }
    let handler = trap.find(needle).unwrap_or(0);
    let body_open = block_open_after(trap, handler)
        .ok_or_else(|| "`handle_synchronous_exception` has no body".to_string())?;
    let body_close = matching_close_brace(trap, body_open)
        .ok_or_else(|| "`handle_synchronous_exception`'s body is unbalanced".to_string())?;
    let routing = terminal_routing_match(trap, body_open, body_close)?;
    let routing_text = trap[routing.0..routing.1].trim_start();
    let routing_at = routing.1 - routing_text.len();
    let arms = match_arm_spans(routing_text)
        .ok_or_else(|| "the terminal routing match could not be parsed".to_string())?;
    let svc: Vec<&MatchArm> = arms
        .iter()
        .filter(|arm| routing_text[arm.pattern.0..arm.pattern.1].trim() == "sync_class::SVC")
        .collect();
    if svc.len() != 1 {
        return Err(format!(
            "the terminal routing match has {} `sync_class::SVC` arms; the syscall path must \
             be exactly one arm, on exactly that class",
            svc.len()
        ));
    }
    let (svc_open, svc_end) = (routing_at + svc[0].body.0, routing_at + svc[0].body.1);
    if trap.as_bytes().get(svc_open) != Some(&b'{') {
        return Err("the `sync_class::SVC` arm is not a block".to_string());
    }
    let svc_close = svc_end - 1;
    let svc_statements = top_level_statements(trap, svc_open, svc_close);
    let text = |span: &(usize, usize)| trap[span.0..span.1].trim();
    let bindings: Vec<&(usize, usize)> = svc_statements
        .iter()
        .filter(|span| {
            let_binding_parts(strip_leading_attributes(text(span)))
                .is_some_and(|(pattern, _)| word_occurrences(pattern, "dispatched") > 0)
        })
        .collect();
    if bindings.len() != 1 {
        return Err(format!(
            "the SVC arm binds `dispatched` {} times; the dispatch result must be bound \
             exactly once",
            bindings.len()
        ));
    }
    dispatched_binding_status(text(bindings[0]))?;
    let uses = word_occurrences(&trap[svc_open..=svc_close], "dispatched");
    if uses != 2 {
        return Err(format!(
            "`dispatched` occurs {uses} times in the SVC arm; it must occur exactly twice — \
             its binding and the routing match's scrutinee — so nothing but that match \
             consumes the dispatch result"
        ));
    }
    let &(last_lo, last_hi) = svc_statements
        .last()
        .ok_or_else(|| "the SVC arm is empty".to_string())?;
    let last = trap[last_lo..last_hi].trim_start();
    let last_at = last_hi - last.len();
    let restored_first = svc_statements.len() >= 2
        && is_restored_frame_return(text(&svc_statements[svc_statements.len() - 2]));
    if !restored_first {
        return Err(
            "the statement before the SVC arm's `match dispatched` is not the unconditional \
             `if crate::trap::take_restored() { return; }` (WS-BP BP7.6): a return frame, \
             or a fallback halt would preempt the context the \
             Lean dispatch installed"
                .to_string(),
        );
    }
    if !last.starts_with("match dispatched {") {
        return Err(
            "the SVC arm's terminal statement is not `match dispatched { … }` — the dispatch \
             result is routed where the scanner cannot bind it, or something runs after \
             the routing"
                .to_string(),
        );
    }
    let dispatched_arms = match_arm_spans(last)
        .ok_or_else(|| "the `match dispatched` arms could not be parsed".to_string())?;
    // A delivered fault (tag 2) and a caller left blocked or not runnable
    // (tag 1) both have no frame, and the restore returned above, so both
    // arms halt: neither may `eret` into a thread the committed state does
    // not run, and the blocked one writes no frame a receive could mistake
    // for data (PR #1092 review).
    for (variant, helper, why) in [
        (
            "Faulted",
            "halt_after_delivered_syscall_fault",
            "the caller would be resumed past the `SVC` its handler restarts it at",
        ),
        (
            "Blocked",
            "halt_after_unrestored_block",
            "a caller the committed state does not run would be resumed",
        ),
    ] {
        let pattern = format!("Ok(crate::svc_dispatch::SvcOutcome::{variant})");
        let routed: Vec<&MatchArm> = dispatched_arms
            .iter()
            .filter(|arm| last[arm.pattern.0..arm.pattern.1].trim() == pattern)
            .collect();
        if routed.len() != 1 {
            return Err(format!(
                "`match dispatched` has {} `{pattern}` arms; the outcome must be routed by \
                 exactly one",
                routed.len()
            ));
        }
        let (arm_open, arm_end) = (last_at + routed[0].body.0, last_at + routed[0].body.1);
        if trap.as_bytes().get(arm_open) != Some(&b'{') {
            return Err(format!(
                "the `{variant}` arm is an expression, not a block ending in the halt"
            ));
        }
        let arm_statements = top_level_statements(trap, arm_open, arm_end - 1);
        let call = format!("{helper}(frame);");
        let sole_halt = arm_statements.len() == 1 && text(&arm_statements[0]) == call;
        if !sole_halt {
            return Err(format!(
                "the `{variant}` arm of `handle_synchronous_exception` is not exactly one \
                 unconditional `{call}` statement — {why}"
            ));
        }
        let mentions = word_occurrences(&trap[body_open..=body_close], variant);
        if mentions != 1 {
            return Err(format!(
                "`{variant}` occurs {mentions} times in `handle_synchronous_exception`; a \
                 second arm — a decoy under a condition, or a second routing — is a second \
                 answer to the outcome"
            ));
        }
        let needle = format!("fn {helper}(");
        let at = trap.find(&needle).ok_or_else(|| format!("no `{needle}`"))?;
        let helper_open =
            block_open_after(trap, at).ok_or_else(|| format!("`{helper}` has no body"))?;
        let helper_close = matching_close_brace(trap, helper_open)
            .ok_or_else(|| format!("`{helper}`'s body is unbalanced"))?;
        if !trap[at..helper_open].contains("-> !") {
            return Err(format!("`{helper}` does not diverge (`-> !`)"));
        }
        let helper_statements = top_level_statements(trap, helper_open, helper_close);
        let helper_last = helper_statements
            .last()
            .map(|&(lo, hi)| trap[lo..hi].trim())
            .unwrap_or("");
        if !(statement_diverges(helper_last) && helper_last.contains("fatal_halt(")) {
            return Err(format!("`{helper}` does not END in `fatal_halt(`"));
        }
    }
    Ok(())
}

/// PR #887 review round 7: is the SVC arm's `let dispatched = …` statement
/// the dispatch itself?  Its initializer must be exactly
/// `crate::svc_dispatch::dispatch_svc(frame.x7())`: the full-width syscall
/// word of review round 3, handed whole to the dispatch, whose prefilter
/// (WS-SX SX7.2, `Syscall::from_word`) names the syscall or answers the
/// unknown-syscall error.  A narrowed word, a wrapped or substituted result,
/// or a dispatch kept in a string is refused.
fn dispatched_binding_status(statement: &str) -> Result<(), String> {
    let (pattern, init) = let_binding_parts(strip_leading_attributes(statement))
        .ok_or_else(|| "the `dispatched` statement is not a `let` binding".to_string())?;
    if pattern != "dispatched" {
        return Err(format!(
            "the dispatch result is bound through `{pattern}`, not `dispatched`"
        ));
    }
    let init = collapse_whitespace(init.trim().trim_end_matches(';').trim());
    if init != "crate::svc_dispatch::dispatch_svc(frame.x7())" {
        return Err(format!(
            "`dispatched` is bound from `{init}`, not from the dispatch of the full-width \
             syscall word `crate::svc_dispatch::dispatch_svc(frame.x7())`"
        ));
    }
    Ok(())
}

/// Token-preserving self-check for `faulted_outcome_status`.  The fixtures
/// carry the live shapes — the SVC arm's dispatch binding, the
/// unknown-syscall and abort arms, the kernel-entry bracket and the host
/// stub — so a check the real file would fail cannot pass on a thinner toy.
fn verify_faulted_outcome_scanner() {
    const GOOD_TRAP: &str = r#"
pub extern "C" fn handle_synchronous_exception(frame: &mut TrapFrame) {
    let esr = frame.esr_el1;
    halt_if_kernel_origin(frame, esr);
    let exception_class = classify_synchronous_exception(esr);
    crate::barriers::csdb();
    match exception_class {
        sync_class::SVC => {
            let _ = crate::per_cpu_stats::record_syscall();
            if !crate::lean_ready::lean_ready(crate::per_cpu::current_core_id_from_tpidr() as usize) {
                crate::svc_dispatch::halt_syscall_before_lean_ready(
                    crate::per_cpu::current_core_id_from_tpidr() as usize,
                    frame.x7(),
                );
            }
            let dispatched = crate::svc_dispatch::dispatch_svc(frame.x7());
            if crate::trap::take_restored() {
                return;
            }
            match dispatched {
                Ok(crate::svc_dispatch::SvcOutcome::Frame(regs)) => frame.set_return_frame(regs),
                // The caller took a fault at the seam: halt pending the successor install.
                Ok(crate::svc_dispatch::SvcOutcome::Faulted) => {
                    halt_after_delivered_syscall_fault(frame);
                }
                Ok(crate::svc_dispatch::SvcOutcome::Blocked) => {
                    halt_after_unrestored_block(frame);
                }
                Err(crate::svc_dispatch::DispatchError::InvalidSyscallId) => {
                    deliver_unknown_syscall(frame);
                }
            }
        }
        sync_class::KERNEL_ABORT => {
            halt_on_kernel_abort(frame, esr);
        }
        sync_class::DATA_ABORT | sync_class::INSTR_ABORT => {
            let _ = crate::per_cpu_stats::record_vm_fault();
            deliver_fault(frame, error_code::VM_FAULT);
        }
        _ => {
            deliver_fault(frame, error_code::USER_EXCEPTION);
        }
    }
}

fn halt_after_delivered_syscall_fault(frame: &TrapFrame) -> ! {
    crate::kprintln!("syscall fault delivered; halting (x7=0x{:x})", frame.x7());
    crate::cpu::fatal_halt()
}

fn halt_after_unrestored_block(frame: &TrapFrame) -> ! {
    crate::kprintln!("caller left blocked; halting (x7=0x{:x})", frame.x7());
    crate::cpu::fatal_halt()
}
"#;
    const GOOD_DISPATCH: &str = r#"
pub enum SvcOutcome {
    Frame([u64; 6]),
    Blocked,
    Faulted,
}
pub fn dispatch_svc(syscall_id: u32) -> Result<SvcOutcome, DispatchError> {
    let sid = match SyscallId::from_u32(syscall_id) {
        Some(sid) => sid,
        None => return Err(DispatchError::InvalidSyscallId),
    };
    let core = crate::per_cpu::current_core_id_from_tpidr() as usize;
    let (tag, regs) = crate::kernel_entry::with_kernel_entry(core, || {
        #[allow(unused_unsafe)]
        let tag = unsafe { lean_syscall_dispatch_cross_core(sid.to_u32(), args.msg_info) };
        (tag, return_frame_read_in(&RETURN_FRAMES, core))
    });
    match tag {
        0 => Ok(SvcOutcome::Frame(regs)),
        1 => Ok(SvcOutcome::Blocked),
        2 => Ok(SvcOutcome::Faulted),
        other => panic!("unknown outcome tag {other}"),
    }
}
#[cfg(feature = "hw_target")]
extern "C" {
    fn lean_syscall_dispatch_cross_core(syscall_id: u32, msg_info: u64) -> u32;
}
#[cfg(not(feature = "hw_target"))]
extern "C" fn lean_syscall_dispatch_cross_core(_syscall_id: u32, _msg_info: u64) -> u32 {
    1
}
pub(crate) fn halt_syscall_before_lean_ready(core: usize, syscall_word: u64) -> ! {
    crate::kprintln!("[core {}] SVC before ready (x7=0x{:x})", core, syscall_word);
    crate::cpu::fatal_halt()
}
"#;
    if let Err(why) = faulted_outcome_status(GOOD_TRAP, GOOD_DISPATCH) {
        panic!("build.rs self-check: the good faulted-outcome fixture was refused: {why}");
    }
    let trap_mutations: &[(&str, &str, &str)] = &[
        (
            "the restored-frame return negated before the routing (token kept)",
            "            if crate::trap::take_restored() {\n                return;\n            }\n            match dispatched {\n",
            "            if !crate::trap::take_restored() {\n                return;\n            }\n            match dispatched {\n",
        ),
        (
            "the restored-frame return dropped from before the routing",
            "            if crate::trap::take_restored() {\n                return;\n            }\n            match dispatched {\n",
            "            match dispatched {\n",
        ),
        (
            "the Faulted arm resuming with a frame (helper token kept in a comment)",
            "                Ok(crate::svc_dispatch::SvcOutcome::Faulted) => {\n                    halt_after_delivered_syscall_fault(frame);\n                }\n",
            "                Ok(crate::svc_dispatch::SvcOutcome::Faulted) => {\n                    // halt_after_delivered_syscall_fault(frame);\n                    frame.set_return_frame([0; 6]);\n                }\n",
        ),
        (
            "the Blocked arm resuming with a frame (helper token kept in a comment)",
            "                Ok(crate::svc_dispatch::SvcOutcome::Blocked) => {\n                    halt_after_unrestored_block(frame);\n                }\n",
            "                Ok(crate::svc_dispatch::SvcOutcome::Blocked) => {\n                    // halt_after_unrestored_block(frame);\n                    frame.set_return_frame([0, u64::MAX << 12, 0, 0, 0, 0]);\n                }\n",
        ),
        (
            "the Blocked arm resuming with nothing written",
            "                Ok(crate::svc_dispatch::SvcOutcome::Blocked) => {\n                    halt_after_unrestored_block(frame);\n                }\n",
            "                Ok(crate::svc_dispatch::SvcOutcome::Blocked) => {}\n",
        ),
        (
            "the Blocked halt nested under a condition",
            "                    halt_after_unrestored_block(frame);\n",
            "                    if frame.x0() == 0 {\n                        halt_after_unrestored_block(frame);\n                    }\n",
        ),
        (
            "the Blocked helper no longer ending in the halt",
            "    crate::kprintln!(\"caller left blocked; halting (x7=0x{:x})\", frame.x7());\n    crate::cpu::fatal_halt()\n",
            "    crate::cpu::fatal_halt();\n    crate::kprintln!(\"caller left blocked; halting (x7=0x{:x})\", frame.x7());\n    loop {}\n",
        ),
        (
            "the halt nested under a condition",
            "                    halt_after_delivered_syscall_fault(frame);\n",
            "                    if frame.x0() == 0 {\n                        halt_after_delivered_syscall_fault(frame);\n                    }\n",
        ),
        (
            "a statement after the halt",
            "                    halt_after_delivered_syscall_fault(frame);\n                }\n                Ok(crate::svc_dispatch::SvcOutcome::Blocked)",
            "                    halt_after_delivered_syscall_fault(frame);\n                    let _ = frame.x0();\n                }\n                Ok(crate::svc_dispatch::SvcOutcome::Blocked)",
        ),
        (
            "the helper mentioned in a string only",
            "                    halt_after_delivered_syscall_fault(frame);\n",
            "                    let _why = \"halt_after_delivered_syscall_fault(frame)\";\n",
        ),
        (
            "the helper no longer ending in the halt",
            "    crate::kprintln!(\"syscall fault delivered; halting (x7=0x{:x})\", frame.x7());\n    crate::cpu::fatal_halt()\n",
            "    crate::cpu::fatal_halt();\n    crate::kprintln!(\"syscall fault delivered; halting (x7=0x{:x})\", frame.x7());\n    loop {}\n",
        ),
        // PR #887 review round 7: the arm is located in the live routing, not
        // found first in the text.
        (
            "a decoy Faulted arm under a condition, the live arm resuming with a frame",
            "            match dispatched {\n                Ok(crate::svc_dispatch::SvcOutcome::Frame(regs)) => frame.set_return_frame(regs),\n                // The caller took a fault at the seam: halt pending the successor install.\n                Ok(crate::svc_dispatch::SvcOutcome::Faulted) => {\n                    halt_after_delivered_syscall_fault(frame);\n                }\n",
            "            if frame.x0() == 0 {\n                match dispatched {\n                    Ok(crate::svc_dispatch::SvcOutcome::Faulted) => {\n                        halt_after_delivered_syscall_fault(frame);\n                    }\n                    _ => {}\n                }\n            }\n            match dispatched {\n                Ok(crate::svc_dispatch::SvcOutcome::Frame(regs)) => frame.set_return_frame(regs),\n                Ok(crate::svc_dispatch::SvcOutcome::Faulted) => {\n                    frame.set_return_frame([0; 6]);\n                }\n",
        ),
        (
            "the SVC arm widened to another class",
            "        sync_class::SVC => {\n",
            "        sync_class::SVC | sync_class::PC_ALIGNMENT => {\n",
        ),
        (
            "a frame written after the dispatch routing",
            "                    deliver_unknown_syscall(frame);\n                }\n            }\n        }\n        sync_class::KERNEL_ABORT => {\n",
            "                    deliver_unknown_syscall(frame);\n                }\n            }\n            frame.set_return_frame([0; 6]);\n        }\n        sync_class::KERNEL_ABORT => {\n",
        ),
        (
            "the dispatch result shadowed before the routing",
            "            match dispatched {\n                Ok(crate::svc_dispatch::SvcOutcome::Frame(regs))",
            "            let dispatched = Ok::<_, crate::svc_dispatch::DispatchError>(crate::svc_dispatch::SvcOutcome::Blocked);\n            match dispatched {\n                Ok(crate::svc_dispatch::SvcOutcome::Frame(regs))",
        ),
        (
            "the routed value not the dispatch's result (the dispatch kept in a string)",
            "            let dispatched = crate::svc_dispatch::dispatch_svc(frame.x7());\n",
            "            let dispatched = {\n                let _ = \"crate::svc_dispatch::dispatch_svc(frame.x7())\";\n                Ok(crate::svc_dispatch::SvcOutcome::Blocked)\n            };\n",
        ),
        (
            "the syscall word narrowed before the dispatch (the call kept)",
            "            let dispatched = crate::svc_dispatch::dispatch_svc(frame.x7());\n",
            "            let dispatched = crate::svc_dispatch::dispatch_svc(frame.x7() as u32 as u64);\n",
        ),
        (
            "a statement after the terminal routing match",
            "        _ => {\n            deliver_fault(frame, error_code::USER_EXCEPTION);\n        }\n    }\n}\n",
            "        _ => {\n            deliver_fault(frame, error_code::USER_EXCEPTION);\n        }\n    }\n    let _ = frame.x0();\n}\n",
        ),
        // PR #889 review: the readiness gate precedes every SVC outcome.  Each
        // mutation keeps the gate's tokens and breaks the relation.
        (
            "the readiness gate after the dispatched binding (the narrowing runs ungated)",
            "            if !crate::lean_ready::lean_ready(crate::per_cpu::current_core_id_from_tpidr() as usize) {\n                crate::svc_dispatch::halt_syscall_before_lean_ready(\n                    crate::per_cpu::current_core_id_from_tpidr() as usize,\n                    frame.x7(),\n                );\n            }\n            let dispatched = crate::svc_dispatch::dispatch_svc(frame.x7());\n",
            "            let dispatched = crate::svc_dispatch::dispatch_svc(frame.x7());\n            if !crate::lean_ready::lean_ready(crate::per_cpu::current_core_id_from_tpidr() as usize) {\n                crate::svc_dispatch::halt_syscall_before_lean_ready(\n                    crate::per_cpu::current_core_id_from_tpidr() as usize,\n                    frame.x7(),\n                );\n            }\n",
        ),
        (
            "the readiness gate nested under an unrelated condition",
            "            if !crate::lean_ready::lean_ready(crate::per_cpu::current_core_id_from_tpidr() as usize) {\n                crate::svc_dispatch::halt_syscall_before_lean_ready(\n                    crate::per_cpu::current_core_id_from_tpidr() as usize,\n                    frame.x7(),\n                );\n            }\n",
            "            if frame.x0() == 0 {\n                if !crate::lean_ready::lean_ready(crate::per_cpu::current_core_id_from_tpidr() as usize) {\n                    crate::svc_dispatch::halt_syscall_before_lean_ready(\n                        crate::per_cpu::current_core_id_from_tpidr() as usize,\n                        frame.x7(),\n                    );\n                }\n            }\n",
        ),
        (
            "the readiness gate on a literal core",
            "            if !crate::lean_ready::lean_ready(crate::per_cpu::current_core_id_from_tpidr() as usize) {\n",
            "            if !crate::lean_ready::lean_ready(0) {\n",
        ),
        (
            "the readiness gate with a compound condition",
            "            if !crate::lean_ready::lean_ready(crate::per_cpu::current_core_id_from_tpidr() as usize) {\n",
            "            if !crate::lean_ready::lean_ready(crate::per_cpu::current_core_id_from_tpidr() as usize) || frame.x0() == 0 {\n",
        ),
        (
            "the readiness gate ending in a frame write instead of the halt",
            "                crate::svc_dispatch::halt_syscall_before_lean_ready(\n                    crate::per_cpu::current_core_id_from_tpidr() as usize,\n                    frame.x7(),\n                );\n            }\n            let dispatched",
            "                let _ = \"crate::svc_dispatch::halt_syscall_before_lean_ready\";\n                frame.set_return_frame([0; 6]);\n            }\n            let dispatched",
        ),
    ];
    for (what, from, to) in trap_mutations {
        assert!(
            GOOD_TRAP.contains(from),
            "build.rs self-check: faulted-outcome mutation `{what}` does not apply"
        );
        let mutated = GOOD_TRAP.replacen(from, to, 1);
        assert_ne!(
            mutated, GOOD_TRAP,
            "build.rs self-check: faulted-outcome mutation `{what}` is inert"
        );
        if faulted_outcome_status(&mutated, GOOD_DISPATCH).is_ok() {
            panic!("build.rs self-check: `faulted_outcome_status` accepted a broken trap fixture: {what}");
        }
    }
    // PR #887 review round 7: the decode is read off `dispatch_svc`'s own
    // terminal match, and the tag it decodes is the Lean call's value.
    let dispatch_mutations: &[(&str, &str, &str)] = &[
        (
            "tag 2 decoded as a block (the Faulted variant still declared)",
            "        2 => Ok(SvcOutcome::Faulted),\n",
            "        2 => Ok(SvcOutcome::Blocked),\n",
        ),
        (
            "the tag-2 decode in a test helper, the live match decoding a block",
            "        2 => Ok(SvcOutcome::Faulted),\n        other => panic!(\"unknown outcome tag {other}\"),\n    }\n}\n",
            "        2 => Ok(SvcOutcome::Blocked),\n        other => panic!(\"unknown outcome tag {other}\"),\n    }\n}\n#[cfg(test)]\nfn decode_outcome(tag: u32) -> Result<SvcOutcome, DispatchError> {\n    match tag {\n        0 => Ok(SvcOutcome::Frame([0; 6])),\n        1 => Ok(SvcOutcome::Blocked),\n        2 => Ok(SvcOutcome::Faulted),\n        other => panic!(\"unknown outcome tag {other}\"),\n    }\n}\n",
        ),
        (
            "the terminal match decoding a shadowed tag",
            "    match tag {\n        0 => Ok(SvcOutcome::Frame(regs)),\n",
            "    let tag = 1;\n    match tag {\n        0 => Ok(SvcOutcome::Frame(regs)),\n",
        ),
        (
            "the tag-2 decode delegated to a helper the terminal match does not name",
            "        2 => Ok(SvcOutcome::Faulted),\n        other => panic!(\"unknown outcome tag {other}\"),\n    }\n}\n",
            "        other => decode_rest(other),\n    }\n}\nfn decode_rest(tag: u32) -> Result<SvcOutcome, DispatchError> {\n    match tag {\n        2 => Ok(SvcOutcome::Faulted),\n        other => panic!(\"unknown outcome tag {other}\"),\n    }\n}\n",
        ),
        (
            "the tag bound to a constant, the Lean call discarded",
            "        let tag = unsafe { lean_syscall_dispatch_cross_core(sid.to_u32(), args.msg_info) };\n        (tag, return_frame_read_in(&RETURN_FRAMES, core))\n",
            "        let _ = unsafe { lean_syscall_dispatch_cross_core(sid.to_u32(), args.msg_info) };\n        (1, return_frame_read_in(&RETURN_FRAMES, core))\n",
        ),
        (
            "a second decode of the tag before the terminal one",
            "    match tag {\n        0 => Ok(SvcOutcome::Frame(regs)),\n",
            "    if tag == 2 {\n        return Ok(SvcOutcome::Blocked);\n    }\n    match tag {\n        0 => Ok(SvcOutcome::Frame(regs)),\n",
        ),
    ];
    for (what, from, to) in dispatch_mutations {
        assert!(
            GOOD_DISPATCH.contains(from),
            "build.rs self-check: dispatch mutation `{what}` does not apply"
        );
        let mutated = GOOD_DISPATCH.replacen(from, to, 1);
        assert_ne!(
            mutated, GOOD_DISPATCH,
            "build.rs self-check: dispatch mutation `{what}` is inert"
        );
        if faulted_outcome_status(GOOD_TRAP, &mutated).is_ok() {
            panic!("build.rs self-check: `faulted_outcome_status` accepted a broken dispatch fixture: {what}");
        }
    }
}

// ============================================================================
// FP/SIMD is trapped at EL0 and EL1 from each boot entry's first instruction
// ============================================================================

/// The boot entry points.  Each one is where a PE first executes kernel code,
/// so each must turn FP/SIMD off before anything else runs on that PE.
const FP_TRAPPING_ENTRIES: [&str; 2] = ["_start", "secondary_entry"];

/// The canonical FP-trap prologue every entry in `FP_TRAPPING_ENTRIES`
/// writes immediately after its `.L_enter_el1` call (`EL1_ENTRY_CALL`), as
/// normalised statements (`asm_statement_items`).
///
/// **After the call, never before it** (the v0.36.2 audit).  At EL2 with
/// `HCR_EL2.E2H = 1` the spelling `cpacr_el1` denotes CPTR_EL2 (the VHE
/// register redirection), and E2H resets to an UNKNOWN value; a write made
/// before the drop can therefore land in the register `.L_enter_el1` then
/// overwrites, leaving CPACR_EL1 at its UNKNOWN reset value with FP untrapped
/// at EL1.  At EL1 the name is unconditional, so the prologue follows the
/// drop, and both this scanner and `el1_entry_status` pin that order.
///
/// `CPACR_EL1 := 0` sets `FPEN = 0b00` — trap every FP/SIMD access at EL0
/// **and** EL1 (ARM ARM D19.2.30) — and `ZEN = SMEN = 0b00` besides, so SVE
/// and SME are refused too.  The architecture has no encoding that traps EL1
/// alone, so user FP traps as well until BP7 gives threads an FP context;
/// until then an EL0 FP access is EC `0x07`, which the classifier delivers as
/// a `userException` fault and which `halt_if_kernel_origin` halts on at EL1.
/// The `isb` is what makes the write take effect before the next instruction
/// (ARM ARM D19.2: writes to system registers are not guaranteed visible
/// until a context synchronisation event).
///
/// The kernel is built FP-free (`aarch64-unknown-none-softfloat`,
/// `scripts/check_fp_simd_free_objects.py`), so the trap costs the kernel
/// nothing and turns a stray FP instruction into a halt rather than a silent
/// clobber of the interrupted thread's `q0`–`q31`.
const FP_TRAP_PROLOGUE: [&str; 2] = ["msr cpacr_el1, xzr", "isb"];

/// The two spellings of `CPACR_EL1` an assembler accepts: the name, and its
/// encoding `S3_0_C1_C0_2` (op0 = 3, op1 = 0, CRn = 1, CRm = 0, op2 = 2).
/// Recognising only the name would let an FP-enabling write through under
/// the other spelling.
const CPACR_EL1_SPELLINGS: [&str; 2] = ["cpacr_el1", "s3_0_c1_c0_2"];

/// One assembler item in source order: a label definition, or a statement
/// (instruction or directive), whitespace-collapsed and lowercased.
#[derive(Debug, PartialEq)]
enum AsmItem {
    Label(String),
    Statement(String),
}

/// The items of an assembly code view, in order.  Preprocessor lines are
/// skipped; AArch64 GAS separates statements with `;` as well as newlines;
/// a line may open with any number of `name:` label definitions.
fn asm_statement_items(view: &str) -> Vec<AsmItem> {
    let mut items = Vec::new();
    for line in view.lines() {
        // A preprocessor line is not a statement.  Every scanner that reads
        // these items refuses a source holding one first
        // (`asm_unreadable_directive`), because a `#define` can alias the
        // very register a negative below looks for.
        if line.trim_start().starts_with('#') {
            continue;
        }
        for piece in line.split(';') {
            let mut rest = piece.trim();
            while let Some(colon) = rest.find(':') {
                let head = &rest[..colon];
                if head.is_empty()
                    || !head
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '$')
                {
                    break;
                }
                items.push(AsmItem::Label(head.to_string()));
                rest = rest[colon + 1..].trim_start();
            }
            if rest.is_empty() {
                continue;
            }
            let lowered = rest.to_ascii_lowercase();
            let normalised = lowered
                .split(',')
                .map(|part| part.split_whitespace().collect::<Vec<_>>().join(" "))
                .collect::<Vec<_>>()
                .join(", ");
            items.push(AsmItem::Statement(normalised));
        }
    }
    items
}

/// **The v0.36.2 audit**: a line of an assembly code view that
/// `asm_statement_items` cannot read as statements — a preprocessor line
/// (`#define`, `#include`, `#if …`) or an inclusion directive (`.include`,
/// `.incbin`).  Neither contributes an item, and each is a way to keep the
/// token a negative looks for out of the items it counts: `#define CP
/// cpacr_el1` followed by `msr CP, x9` re-enables FP with no statement naming
/// `CPACR_EL1`, and an included file is text no scanner reads.  A provider
/// scanner may treat such a line as contributing nothing; a negative must
/// refuse it (CLAUDE.md, *a scanner's default branch is a decision*).  No
/// `.S` in the tree carries one, so the refusal costs nothing.
fn asm_unreadable_directive(view: &str) -> Option<String> {
    for (index, line) in view.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.starts_with('#') {
            return Some(format!(
                "line {}: preprocessor line `{trimmed}`; the assembly scanners read \
                 statements and cannot see what the preprocessor would substitute",
                index + 1
            ));
        }
        let lowered = trimmed.to_ascii_lowercase();
        if lowered.starts_with(".include") || lowered.starts_with(".incbin") {
            return Some(format!(
                "line {}: `{trimmed}` brings in text the assembly scanners do not read",
                index + 1
            ));
        }
    }
    None
}

/// Whether a normalised assembly statement names `word` as a whole word —
/// a register, a label or a symbol — with the same word boundary
/// `names_el2_register` uses.
fn asm_names_word(text: &str, word: &str) -> bool {
    text.to_ascii_lowercase()
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(|w| w == word)
}

/// Whether `text` names `CPACR_EL1` in either spelling, as a whole word.
fn names_cpacr_el1(text: &str) -> bool {
    let lowered = text.to_ascii_lowercase();
    CPACR_EL1_SPELLINGS.iter().any(|spelling| {
        let bytes = lowered.as_bytes();
        let mut search = 0usize;
        while let Some(hit) = lowered[search..].find(spelling) {
            let at = search + hit;
            let end = at + spelling.len();
            let word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
            if (at == 0 || !word(bytes[at - 1])) && (end == bytes.len() || !word(bytes[end])) {
                return true;
            }
            search = end;
        }
        false
    })
}

/// The decision, over source text: every entry in `FP_TRAPPING_ENTRIES` is
/// defined exactly once in `boot` and its first two items are
/// `FP_TRAP_PROLOGUE`; no other assembly statement anywhere names
/// `CPACR_EL1`; and no Rust source's code or `asm!` template names it.
///
/// "The first two items" is a canonical-spelling contract, not an analysis:
/// the HAL writes these entries, so the prologue is required at the one
/// position where nothing can run before it, and a label, a directive (an
/// `.inst` emits code) or any instruction ahead of it is refused rather than
/// reasoned about.  Every other mention is refused because a second write is
/// the only way FP could be re-enabled after the prologue — and reads have no
/// use in a kernel that never enables FP.
fn fp_trap_prologue_status(
    boot: &str,
    other_asm: &[(&str, &str)],
    rust: &[(&str, &str)],
) -> Result<(), String> {
    if let Some(why) = asm_unreadable_directive(&asm_code_view(boot)) {
        return Err(format!("boot.S: {why}"));
    }
    for (path, source) in other_asm {
        if let Some(why) = asm_unreadable_directive(&asm_code_view(source)) {
            return Err(format!("{path}: {why}"));
        }
    }
    let items = asm_statement_items(&asm_code_view(boot));
    let mut prologue_writes = 0usize;
    for entry in FP_TRAPPING_ENTRIES {
        let defs: Vec<usize> = items
            .iter()
            .enumerate()
            .filter(|(_, item)| **item == AsmItem::Label(entry.to_string()))
            .map(|(i, _)| i)
            .collect();
        let [at] = defs[..] else {
            return Err(format!(
                "`{entry}` is defined {} times in boot.S; expected exactly once",
                defs.len()
            ));
        };
        // The v0.36.2 audit: the entry's first item is the drop to EL1, and
        // the prologue follows it (see `FP_TRAP_PROLOGUE`'s docs for why the
        // other order is unsound at EL2).
        let first = entry_body_index(&items, entry, at)?;
        if items.get(first) != Some(&AsmItem::Statement(EL1_ENTRY_CALL.to_string())) {
            return Err(format!(
                "`{entry}` does not begin with `{EL1_ENTRY_CALL}`; its first item is {:?}",
                items.get(first)
            ));
        }
        let opening: Vec<&AsmItem> = items[first + 1..]
            .iter()
            .take(FP_TRAP_PROLOGUE.len())
            .collect();
        let expected: Vec<AsmItem> = FP_TRAP_PROLOGUE
            .iter()
            .map(|s| AsmItem::Statement((*s).to_string()))
            .collect();
        if opening.len() != expected.len() || opening.iter().zip(&expected).any(|(a, b)| *a != b) {
            return Err(format!(
                "`{entry}` does not follow `{EL1_ENTRY_CALL}` with `{}` then `{}`; the items \
                 after the call are {opening:?}",
                FP_TRAP_PROLOGUE[0], FP_TRAP_PROLOGUE[1]
            ));
        }
        prologue_writes += 1;
    }
    let boot_mentions = items
        .iter()
        .filter(|item| matches!(item, AsmItem::Statement(s) if names_cpacr_el1(s)))
        .count();
    if boot_mentions != prologue_writes {
        return Err(format!(
            "boot.S names CPACR_EL1 in {boot_mentions} statements; only the \
             {prologue_writes} entry prologues may"
        ));
    }
    for (path, source) in other_asm {
        if path.ends_with(FP_CONTEXT_SOURCE) {
            fp_context_cpacr_status(source).map_err(|e| format!("{path}: {e}"))?;
            continue;
        }
        if names_cpacr_el1(&asm_code_view(source)) {
            return Err(format!(
                "{path} names CPACR_EL1; only boot.S's entry prologues and \
                 {FP_CONTEXT_SOURCE}'s pinned routines may"
            ));
        }
    }
    for (path, source) in rust {
        if names_cpacr_el1(&rust_code_views(source).0) {
            return Err(format!(
                "{path} names CPACR_EL1 in code or an `asm!` template; the \
                 boot prologues are its only writers"
            ));
        }
    }
    Ok(())
}

/// **WS-BP BP7.9**: the lazy FP switch's source, the one `.S` file outside
/// `boot.S` that may write `CPACR_EL1`.
const FP_CONTEXT_SOURCE: &str = "fp_context.S";

/// **WS-BP BP7.9**: the section its routines live in — the one the disassembly
/// gate's by-symbol exemption is reconciled against.
const FP_CONTEXT_SECTION: &str = ".section .text.sele4n_fp_context";

/// **WS-BP BP7.9**: the value that lifts the FP/SIMD trap — `FPEN = 0b11`
/// (bits [21:20]) and nothing else, so SVE (`ZEN`) and SME (`SMEN`) stay
/// trapped.  Every non-zero `CPACR_EL1` write must be the register this
/// statement set, immediately before it.
const FP_CONTEXT_LIFT_VALUE: &str = "mov x9, #0x300000";

/// **WS-BP BP7.9**: each routine of `fp_context.S` and its `CPACR_EL1` writes,
/// in order.  The lift writes `x9` (set by `FP_CONTEXT_LIFT_VALUE`), the arm
/// writes `xzr`; the save routine does both, so a capture always leaves the
/// trap armed.  A write in any other routine, or a routine with a different
/// sequence, fails the build.
const FP_CONTEXT_CPACR_WRITERS: [(&str, &[&str]); 4] = [
    (
        "sele4n_fp_save_context",
        &["msr cpacr_el1, x9", "msr cpacr_el1, xzr"],
    ),
    ("sele4n_fp_load_context", &["msr cpacr_el1, x9"]),
    ("sele4n_fp_trap_lift", &["msr cpacr_el1, x9"]),
    ("sele4n_fp_trap_arm", &["msr cpacr_el1, xzr"]),
];

/// **WS-BP BP7.9**: `fp_context.S` writes `CPACR_EL1` exactly as
/// `FP_CONTEXT_CPACR_WRITERS` says — per routine, in order, each lift preceded
/// by `FP_CONTEXT_LIFT_VALUE`, each write followed by `isb` — and its routines
/// sit in `FP_CONTEXT_SECTION`.  The routine a statement belongs to is the
/// last global label above it.
fn fp_context_cpacr_status(source: &str) -> Result<(), String> {
    let view = asm_code_view(source);
    if let Some(why) = asm_unreadable_directive(&view) {
        return Err(why);
    }
    let items = asm_statement_items(&view);
    if !items.contains(&AsmItem::Statement(FP_CONTEXT_SECTION.to_string())) {
        return Err(format!("the routines are not in `{FP_CONTEXT_SECTION}`"));
    }
    let routines: Vec<&str> = FP_CONTEXT_CPACR_WRITERS.iter().map(|(r, _)| *r).collect();
    let mut current: Option<&str> = None;
    let mut seen: Vec<(String, Vec<String>)> = Vec::new();
    for (i, item) in items.iter().enumerate() {
        match item {
            AsmItem::Label(label) => {
                if let Some(r) = routines.iter().find(|r| **r == label.as_str()) {
                    current = Some(r);
                    seen.push((label.clone(), Vec::new()));
                }
            }
            AsmItem::Statement(stmt) if names_cpacr_el1(stmt) => {
                let Some(routine) = current else {
                    return Err(format!("`{stmt}` is outside every pinned routine"));
                };
                if stmt == "msr cpacr_el1, x9"
                    && items.get(i.wrapping_sub(1))
                        != Some(&AsmItem::Statement(FP_CONTEXT_LIFT_VALUE.to_string()))
                {
                    return Err(format!(
                        "`{routine}` writes `x9` to CPACR_EL1 without `{FP_CONTEXT_LIFT_VALUE}` \
                         immediately before it"
                    ));
                }
                if items.get(i + 1) != Some(&AsmItem::Statement("isb".to_string())) {
                    return Err(format!("`{routine}`'s `{stmt}` is not followed by `isb`"));
                }
                if let Some(entry) = seen.last_mut() {
                    entry.1.push(stmt.clone());
                }
            }
            _ => {}
        }
    }
    for (routine, writes) in FP_CONTEXT_CPACR_WRITERS {
        let found: Vec<&Vec<String>> = seen
            .iter()
            .filter(|(r, _)| r == routine)
            .map(|(_, w)| w)
            .collect();
        let [got] = found[..] else {
            return Err(format!(
                "`{routine}` is defined {} times; expected once",
                found.len()
            ));
        };
        let expected: Vec<String> = writes.iter().map(|w| (*w).to_string()).collect();
        if *got != expected {
            return Err(format!(
                "`{routine}` writes CPACR_EL1 as {got:?}; FP_CONTEXT_CPACR_WRITERS pins {expected:?}"
            ));
        }
    }
    Ok(())
}

/// **WS-BP BP8.1**: `_start`'s arm64 Image header as a scanner fixture writes
/// it — `IMAGE_HEADER` in source spelling, then the body label.
macro_rules! image_header_fixture {
    () => {
        "    b .L_image_body\n    .word 0\n    .quad 0x80000\n    .quad __kernel_image_size\n\
         \x20   .quad 0x2\n    .quad 0\n    .quad 0\n    .quad 0\n    .word 0x644d5241\n\
         \x20   .word 0\n.L_image_body:\n"
    };
}

/// Pin `fp_trap_prologue_status` with token-preserving mutations: each
/// refused case keeps the prologue's tokens and breaks the relation — the
/// order, the operand, the position, the spelling of a second write, or the
/// enclosure (a comment, a string).
fn verify_fp_trap_prologue_scanner() {
    const GOOD: &str = concat!(
        "_start:\n",
        image_header_fixture!(),
        "    bl .L_enter_el1\n    msr     cpacr_el1, xzr\n    isb\n\
                        \x20   mrs x1, mpidr_el1\n\
                        secondary_entry:\n    bl .L_enter_el1\n    MSR CPACR_EL1 ,XZR ; isb\n\
                        \x20   msr daifset, #0xf\n"
    );
    let accept = |label: &str, boot: &str, asm: &[(&str, &str)], rust: &[(&str, &str)]| {
        if let Err(e) = fp_trap_prologue_status(boot, asm, rust) {
            panic!("FP-trap scanner self-test: `{label}` must be accepted: {e}");
        }
    };
    let refuse = |label: &str, boot: &str, asm: &[(&str, &str)], rust: &[(&str, &str)]| {
        assert!(
            fp_trap_prologue_status(boot, asm, rust).is_err(),
            "FP-trap scanner self-test: `{label}` must be refused"
        );
    };
    accept("canonical", GOOD, &[], &[]);
    // WS-BP BP7.9: the lazy FP switch's pinned writers, accepted as written and
    // refused under every token-preserving mutation of the relation.
    const FP_CTX: &str = ".section .text.sele4n_fp_context\n\
        sele4n_fp_save_context:\n    mov x9, #0x300000\n    msr cpacr_el1, x9\n    isb\n\
        \x20   stp q0, q1, [x0]\n    msr cpacr_el1, xzr\n    isb\n    ret\n\
        sele4n_fp_load_context:\n    mov x9, #0x300000\n    msr cpacr_el1, x9\n    isb\n\
        \x20   ldp q0, q1, [x0]\n    ret\n\
        sele4n_fp_trap_lift:\n    mov x9, #0x300000\n    msr cpacr_el1, x9\n    isb\n    ret\n\
        sele4n_fp_trap_arm:\n    msr cpacr_el1, xzr\n    isb\n    ret\n";
    accept(
        "the lazy FP switch's routines",
        GOOD,
        &[("src/fp_context.S", FP_CTX)],
        &[],
    );
    refuse(
        "the same routines in any other .S",
        GOOD,
        &[("src/trap.S", FP_CTX)],
        &[],
    );
    refuse(
        "a lift value that also lifts SVE",
        GOOD,
        &[(
            "src/fp_context.S",
            &FP_CTX.replacen("#0x300000", "#0x330000", 1),
        )],
        &[],
    );
    refuse(
        "the save routine leaves the trap lifted",
        GOOD,
        &[(
            "src/fp_context.S",
            &FP_CTX.replacen(
                "    msr cpacr_el1, xzr\n    isb\n    ret\nsele4n_fp_load_context",
                "    isb\n    ret\nsele4n_fp_load_context",
                1,
            ),
        )],
        &[],
    );
    refuse(
        "a write moved to an unpinned routine",
        GOOD,
        &[(
            "src/fp_context.S",
            &FP_CTX.replacen("sele4n_fp_trap_arm:", "sele4n_fp_trap_off:", 1),
        )],
        &[],
    );
    refuse(
        "a write without its isb",
        GOOD,
        &[(
            "src/fp_context.S",
            &FP_CTX
                .replacen(
                    "    msr cpacr_el1, xzr\n    isb\n    ret\n\n",
                    "    msr cpacr_el1, xzr\n    ret\n\n",
                    1,
                )
                .replacen(
                    "sele4n_fp_trap_arm:\n    msr cpacr_el1, xzr\n    isb",
                    "sele4n_fp_trap_arm:\n    msr cpacr_el1, xzr\n    nop",
                    1,
                ),
        )],
        &[],
    );
    refuse(
        "the routines outside their section",
        GOOD,
        &[(
            "src/fp_context.S",
            &FP_CTX.replacen(".section .text.sele4n_fp_context", ".section .text", 1),
        )],
        &[],
    );
    accept(
        "a comment and a Rust comment mention it",
        &format!("// CPACR_EL1 is written below\n{GOOD}"),
        &[("trap.S", "/* msr cpacr_el1, x0 */\n")],
        &[("cpu.rs", "// msr cpacr_el1, x0\nfn f() {}\n")],
    );
    refuse(
        "order swapped",
        &GOOD.replacen(
            "msr     cpacr_el1, xzr\n    isb",
            "isb\n    msr cpacr_el1, xzr",
            1,
        ),
        &[],
        &[],
    );
    refuse(
        "nonzero value",
        &GOOD.replacen("cpacr_el1, xzr", "cpacr_el1, x0", 1),
        &[],
        &[],
    );
    refuse(
        "an instruction ahead of it",
        &GOOD.replacen(
            "secondary_entry:\n",
            "secondary_entry:\n    msr daifset, #0xf\n",
            1,
        ),
        &[],
        &[],
    );
    refuse(
        "an .inst ahead of it",
        &GOOD.replacen(
            ".L_image_body:\n",
            ".L_image_body:\n    .inst 0x1e604000\n",
            1,
        ),
        &[],
        &[],
    );
    refuse(
        "a label ahead of it",
        &GOOD.replacen(".L_image_body:\n", ".L_image_body:\nearly:\n", 1),
        &[],
        &[],
    );
    // WS-BP BP8.1: the Image header is pinned word for word, and an
    // instruction ahead of the header is one more thing that runs before the
    // drop to EL1.
    refuse(
        "an .inst ahead of the Image header",
        &GOOD.replacen("_start:\n", "_start:\n    .inst 0x1e604000\n", 1),
        &[],
        &[],
    );
    refuse(
        "the Image header's text_offset changed",
        &GOOD.replacen(".quad 0x80000\n", ".quad 0x200000\n", 1),
        &[],
        &[],
    );
    refuse(
        "the Image header's branch retargeted",
        &GOOD.replacen("    b .L_image_body\n", "    b secondary_entry\n", 1),
        &[],
        &[],
    );
    refuse(
        "the Image header ending at another label",
        &GOOD.replacen(".L_image_body:\n", ".L_other:\n", 1),
        &[],
        &[],
    );
    refuse(
        "the prologue only in a comment",
        &GOOD.replacen(
            "    msr     cpacr_el1, xzr\n",
            "    // msr cpacr_el1, xzr\n",
            1,
        ),
        &[],
        &[],
    );
    refuse(
        "entry missing",
        &GOOD.replacen("secondary_entry:", "secondary:", 1),
        &[],
        &[],
    );
    refuse("entry defined twice", &format!("{GOOD}_start:\n"), &[], &[]);
    refuse(
        "re-enabled later",
        &format!("{GOOD}    mov x0, #0x300000\n    msr cpacr_el1, x0\n"),
        &[],
        &[],
    );
    refuse(
        "re-enabled through the encoding",
        &format!("{GOOD}    msr S3_0_C1_C0_2, x0\n"),
        &[],
        &[],
    );
    refuse(
        "written in another .S",
        GOOD,
        &[("trap.S", "    msr cpacr_el1, x0\n")],
        &[],
    );
    refuse(
        "written from an asm! template",
        GOOD,
        &[],
        &[(
            "cpu.rs",
            "fn f() { unsafe { core::arch::asm!(\"msr cpacr_el1, {}\", in(reg) 3u64 << 20) } }\n",
        )],
    );
    // The v0.36.2 audit: the token kept out of the items.  A preprocessor
    // alias writes the register with no statement naming it, and an included
    // file is text the scanner never sees.
    refuse(
        "re-enabled through a preprocessor alias",
        &format!("#define CP cpacr_el1\n{GOOD}    mov x0, #0x300000\n    msr CP, x0\n"),
        &[],
        &[],
    );
    refuse(
        "an included file in another .S",
        GOOD,
        &[("trap.S", "    .include \"fp.inc\"\n")],
        &[],
    );
    refuse(
        "a preprocessor conditional in boot.S",
        &format!("#if 1\n{GOOD}#endif\n"),
        &[],
        &[],
    );
    // The v0.36.2 audit: every token kept, the prologue written BEFORE the
    // drop to EL1 (the order this tree shipped until the audit), and the
    // drop absent altogether.
    refuse(
        "the FP trap written before the drop to EL1",
        &GOOD.replacen(
            ".L_image_body:\n    bl .L_enter_el1\n    msr     cpacr_el1, xzr\n    isb\n",
            ".L_image_body:\n    msr     cpacr_el1, xzr\n    isb\n    bl .L_enter_el1\n",
            1,
        ),
        &[],
        &[],
    );
    refuse(
        "no drop to EL1 ahead of the prologue",
        &GOOD.replacen(
            "secondary_entry:\n    bl .L_enter_el1\n",
            "secondary_entry:\n",
            1,
        ),
        &[],
        &[],
    );
    assert!(
        !names_cpacr_el1("cpacr_el1_fpen"),
        "FP-trap scanner self-test: a longer word is not the register"
    );
}

// ============================================================================
// Every boot entry reaches EL1 from whichever level the firmware chose
// ============================================================================

/// The first item of each boot entry, ahead of `FP_TRAP_PROLOGUE` (whose docs
/// say why the drop to EL1 must precede the `CPACR_EL1` write).
const EL1_ENTRY_CALL: &str = "bl .l_enter_el1";

/// **WS-BP BP8.1**: the arm64 Image header `_start` begins with, statement by
/// statement as `asm_statement_items` normalises it — a branch past the header
/// (`code0`), `code1`, `text_offset` (the image loads 512 KiB above the base of
/// RAM on every board, which `link.ld` asserts), `image_size` (the linker's
/// `__kernel_image_size`), `flags` (little-endian, 4 KiB pages), three
/// reserved words, the `ARM\x64` magic and a reserved word.  It is what a
/// Linux-protocol loader reads to place the image and to pass the device tree
/// in `x0` — QEMU's `-kernel` does so only for an image carrying it, and the
/// Raspberry Pi firmware reads it too.  The branch is the only instruction that
/// runs before the drop to EL1, and it writes no register.  A canonical-spelling
/// contract like `FP_TRAP_PROLOGUE`: a header differing in any word is refused.
const IMAGE_HEADER: [&str; 10] = [
    "b .l_image_body",
    ".word 0",
    ".quad 0x80000",
    ".quad __kernel_image_size",
    ".quad 0x2",
    ".quad 0",
    ".quad 0",
    ".quad 0",
    ".word 0x644d5241",
    ".word 0",
];

/// **WS-BP BP8.1**: the label that ends `_start`'s Image header — the branch
/// target of its first word, and where `_start`'s executable prologue begins.
const IMAGE_BODY_LABEL: &str = ".L_image_body";

/// **WS-BP BP8.1**: the index of the first item `entry` executes after its
/// header.  `_start` is the image's first byte and so carries the arm64 Image
/// header (`IMAGE_HEADER`) then `IMAGE_BODY_LABEL`; every other boot entry
/// begins at its label.  A `_start` whose header differs in any word, or that
/// does not end it at the body label, is refused.
fn entry_body_index(items: &[AsmItem], entry: &str, at: usize) -> Result<usize, String> {
    if entry != "_start" {
        return Ok(at + 1);
    }
    let body = at + 1 + IMAGE_HEADER.len();
    let header = items.get(at + 1..body).unwrap_or(&[]);
    let expected: Vec<AsmItem> = IMAGE_HEADER
        .iter()
        .map(|s| AsmItem::Statement((*s).to_string()))
        .collect();
    if header != expected.as_slice() {
        return Err(format!(
            "`_start` does not begin with the arm64 Image header {IMAGE_HEADER:?}; its first \
             items are {header:?}"
        ));
    }
    if items.get(body) != Some(&AsmItem::Label(IMAGE_BODY_LABEL.to_string())) {
        return Err(format!(
            "`_start`'s Image header is not followed by `{IMAGE_BODY_LABEL}:`; the item there \
             is {:?}",
            items.get(body)
        ));
    }
    Ok(body + 1)
}

/// What `_start` does with the entry level `.L_enter_el1` reports in `x9`:
/// keep it in a callee-saved register through BSS zeroing and hand it to
/// `rust_boot_main` as its second argument, where it selects the PSCI
/// conduit (`psci::select_conduit`).
const START_KEEPS_ENTRY_EL: &str = "mov x20, x9";
const START_PASSES_ENTRY_EL: [&str; 2] = ["mov x1, x20", "bl rust_boot_main"];

/// The routine both entries call, item for item, as `asm_statement_items`
/// normalises it (a trailing `:` marks a label).  The canonical-spelling
/// contract, not an analysis: the HAL writes this code, so the sequence is
/// required exactly and any deviation is refused rather than reasoned
/// about.  The per-register reasons are in `boot.S` beside the routine.
///
/// The load-bearing values: `HCR_EL2 = RW` (EL1 is AArch64, no stage 2,
/// interrupts and `smc` not routed to EL2); `CPTR_EL2 = 0x33FF` (TFP = 0:
/// FP/SIMD is not trapped to EL2, so `CPACR_EL1`'s EL1 trap is the one
/// that fires); `CNTHCTL_EL2 = 0x3` (EL1 owns the physical counter and
/// timer); `CNTVOFF_EL2 = 0`; `VPIDR_EL2` / `VMPIDR_EL2` = the real
/// `MIDR_EL1` / `MPIDR_EL1` (an EL1 read returns these, and every core-id
/// computation reads MPIDR); `MDCR_EL2` traps nothing; `SCTLR_EL1` a known
/// MMU-off, little-endian value; `SPSR_EL2 = 0x3C5` (EL1h, DAIF masked);
/// `ELR_EL2 = x30`; and any level but EL1 or EL2 halts.
const EL1_ENTRY_ROUTINE: [&str; 43] = [
    ".l_enter_el1:",
    "msr daifset, #0xf",
    "mrs x9, currentel",
    "cmp x9, #0x4",
    "b.ne .l_enter_el1_from_el2",
    "ret",
    ".l_enter_el1_from_el2:",
    "cmp x9, #0x8",
    "b.ne .l_unsupported_el",
    "mov x9, #0x80000000",
    "msr hcr_el2, x9",
    "isb",
    "mov x9, #0x33ff",
    "msr cptr_el2, x9",
    "mov x9, #0x3",
    "msr cnthctl_el2, x9",
    "msr cntvoff_el2, xzr",
    "mrs x9, midr_el1",
    "msr vpidr_el2, x9",
    "mrs x9, mpidr_el1",
    "msr vmpidr_el2, x9",
    "mov x10, xzr",
    // ID_AA64DFR0_EL1, by its encoding: `boot.S` is scanned by the
    // identifier-naming gate, whose phase-code pattern reads `aa64` as one.
    "mrs x9, s3_0_c0_c5_0",
    "ubfx x9, x9, #8, #4",
    "cbz x9, .l_enter_el1_mdcr",
    "cmp x9, #0xf",
    "b.eq .l_enter_el1_mdcr",
    "mrs x10, pmcr_el0",
    "ubfx x10, x10, #11, #5",
    ".l_enter_el1_mdcr:",
    "msr mdcr_el2, x10",
    "mov x9, #0x0800",
    "movk x9, #0x30d0, lsl #16",
    "msr sctlr_el1, x9",
    "mov x9, #0x3c5",
    "msr spsr_el2, x9",
    "msr elr_el2, x30",
    "mov x9, #0x8",
    "eret",
    ".l_unsupported_el:",
    "wfe",
    "b .l_unsupported_el",
    // Sentinel: the routine ends here, so a statement appended to the halt
    // loop is a deviation rather than a continuation.
    "<end>",
];

/// The EL2 system registers the routine writes.  Only the routine may name
/// them, in any assembly source or Rust code: a second writer is the only
/// way the EL2 configuration could change after the drop.  An encoded
/// spelling with `op1 = 4` (`S3_4_C…`) is EL2's system-register space and
/// is refused too, so a register the list does not name cannot be written
/// through its encoding.
const EL2_REGISTERS: [&str; 9] = [
    "hcr_el2",
    "cptr_el2",
    "cnthctl_el2",
    "cntvoff_el2",
    "vpidr_el2",
    "vmpidr_el2",
    "mdcr_el2",
    "spsr_el2",
    "elr_el2",
];

/// Whether `text` names an EL2 register, by name or by an `op1 = 4`
/// encoding, as a whole word.
///
/// **The v0.36.2 audit**: by *name* means any word ending in `_el2` — the
/// architecture's own spelling of every EL2 system register — not membership
/// in `EL2_REGISTERS`, which is the pin the routine must match rather than a
/// derivation of what a second writer could name.  A list-membership test
/// accepted `msr vbar_el2, x9` / `msr sctlr_el2, x9` outside the routine
/// while the contract said no other statement writes an EL2 register.  The
/// routine's own `.L_enter_el1_from_el2` label ends the same way and counts
/// on both sides of the comparison equally.
///
/// This is the question for **assembly** text — a `.S` source or an `asm!`
/// template — where a word ending in `_el2` can only be a register.  Rust
/// *code* is asked the narrower [`names_el2_register_by_name`]: a Rust
/// identifier may end the same way (`CURRENT_EL_EL2`, the `CurrentEL` value
/// `psci.rs` decides the conduit by) without naming a register, and a Rust
/// statement writes an EL2 register only through a template or a system-
/// register macro whose argument is the register's own name.
fn names_el2_register(text: &str) -> bool {
    let lowered = text.to_ascii_lowercase();
    lowered
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(|word| word.ends_with("_el2") || word.starts_with("s3_4_c"))
}

/// Whether `text` names one of `EL2_REGISTERS`, or an `op1 = 4` encoding, as
/// a whole word — the question for Rust code outside its string literals.
fn names_el2_register_by_name(text: &str) -> bool {
    let lowered = text.to_ascii_lowercase();
    lowered
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(|word| EL2_REGISTERS.contains(&word) || word.starts_with("s3_4_c"))
}

/// The contents of every string literal in a Rust source: the bytes the
/// strings-kept view carries where the strings-blanked view is blank.  Both
/// views are byte-aligned (`rust_code_views`), so this is a byte-wise
/// difference rather than a second lexer.  Each literal is followed by a
/// space so two adjacent literals do not fuse into one word.
fn rust_string_contents(kept: &str, code: &str) -> String {
    let mut out = String::with_capacity(kept.len());
    let mut inside = false;
    for (k, c) in kept.bytes().zip(code.bytes()) {
        if k != c && c == b' ' {
            out.push(k as char);
            inside = true;
        } else if inside {
            out.push(' ');
            inside = false;
        }
    }
    out
}

/// One item as the canonical tables spell it.
fn asm_item_text(item: &AsmItem) -> String {
    match item {
        AsmItem::Label(l) => format!("{}:", l.to_ascii_lowercase()),
        AsmItem::Statement(s) => s.clone(),
    }
}

/// The decision, over source text: each entry in `FP_TRAPPING_ENTRIES`
/// calls `.L_enter_el1` as the item after its FP prologue; `_start` keeps
/// the reported level and passes it to `rust_boot_main`; `.L_enter_el1` is
/// defined once and its body is `EL1_ENTRY_ROUTINE` to the end of the file;
/// and no other statement anywhere names an EL2 register.
fn el1_entry_status(
    boot: &str,
    other_asm: &[(&str, &str)],
    rust: &[(&str, &str)],
) -> Result<(), String> {
    if let Some(why) = asm_unreadable_directive(&asm_code_view(boot)) {
        return Err(format!("boot.S: {why}"));
    }
    for (path, source) in other_asm {
        if let Some(why) = asm_unreadable_directive(&asm_code_view(source)) {
            return Err(format!("{path}: {why}"));
        }
    }
    // The nine-name list is the pin the routine must match: a register the
    // routine writes and the list does not name, or the reverse, is a table
    // that has drifted from the code it describes.
    for register in EL2_REGISTERS {
        if !EL1_ENTRY_ROUTINE
            .iter()
            .any(|t| asm_names_word(t, register))
        {
            return Err(format!(
                "EL2_REGISTERS names `{register}`, which EL1_ENTRY_ROUTINE never writes"
            ));
        }
    }
    let items = asm_statement_items(&asm_code_view(boot));
    let texts: Vec<String> = items.iter().map(asm_item_text).collect();
    for entry in FP_TRAPPING_ENTRIES {
        let label = format!("{}:", entry.to_ascii_lowercase());
        let defs: Vec<usize> = texts
            .iter()
            .enumerate()
            .filter(|(_, t)| **t == label)
            .map(|(i, _)| i)
            .collect();
        let [at] = defs[..] else {
            return Err(format!(
                "`{entry}` is defined {} times in boot.S; expected exactly once",
                defs.len()
            ));
        };
        // The v0.36.2 audit: the call is the entry's FIRST item, and the FP
        // prologue follows it — see `FP_TRAP_PROLOGUE`.
        let call = entry_body_index(&items, entry, at)?;
        if texts.get(call).map(String::as_str) != Some(EL1_ENTRY_CALL) {
            return Err(format!(
                "`{entry}` does not call `.L_enter_el1` as its first item; the item there \
                 is {:?}",
                texts.get(call)
            ));
        }
        let keep = call + 1 + FP_TRAP_PROLOGUE.len();
        if entry == "_start" && texts.get(keep).map(String::as_str) != Some(START_KEEPS_ENTRY_EL) {
            return Err(format!(
                "`_start` does not keep the reported entry level with `{START_KEEPS_ENTRY_EL}` \
                 right after its FP prologue; the item there is {:?}",
                texts.get(keep)
            ));
        }
    }
    let calls = texts
        .iter()
        .filter(|t| t.as_str() == EL1_ENTRY_CALL)
        .count();
    if calls != FP_TRAPPING_ENTRIES.len() {
        return Err(format!(
            "boot.S calls `.L_enter_el1` {calls} times; only the {} entries may",
            FP_TRAPPING_ENTRIES.len()
        ));
    }
    let hands_over = texts
        .windows(START_PASSES_ENTRY_EL.len())
        .filter(|w| w.iter().zip(START_PASSES_ENTRY_EL).all(|(a, b)| a == b))
        .count();
    let boot_main_calls = texts
        .iter()
        .filter(|t| t.as_str() == START_PASSES_ENTRY_EL[1])
        .count();
    if hands_over != 1 || boot_main_calls != 1 {
        return Err(format!(
            "`rust_boot_main` must be called exactly once, immediately after \
             `{}` (found {boot_main_calls} calls, {hands_over} preceded by it)",
            START_PASSES_ENTRY_EL[0]
        ));
    }
    // **The v0.36.2 audit**: the level is *kept*, not merely stored and later
    // read.  Two positions were pinned — `mov x20, x9` after the call and
    // `mov x1, x20` before `rust_boot_main` — and nothing read the hundred
    // statements between them, so a `mov x20, #0x4` there kept every token
    // and handed `rust_boot_main` an EL1 entry level on the board's EL2 entry:
    // `psci::select_conduit` then picks `hvc` with EL2 vacated, the hang BP5.5
    // exists to close.  Nothing in `_start` legitimately names x20 between the
    // keep and the pass, so any mention is refused.
    let start_label = format!("{}:", FP_TRAPPING_ENTRIES[0].to_ascii_lowercase());
    let start_at = texts
        .iter()
        .position(|t| *t == start_label)
        .ok_or("`_start` is not defined")?;
    let keep_at = texts[start_at..]
        .iter()
        .position(|t| t.as_str() == START_KEEPS_ENTRY_EL)
        .map(|i| start_at + i)
        .ok_or("`_start` does not keep the entry level")?;
    let pass_at = texts
        .windows(START_PASSES_ENTRY_EL.len())
        .position(|w| w.iter().zip(START_PASSES_ENTRY_EL).all(|(a, b)| a == b))
        .ok_or("`_start` does not pass the entry level")?;
    if pass_at <= keep_at {
        return Err("`_start` passes the entry level before it keeps it".into());
    }
    for (offset, text) in texts[keep_at + 1..pass_at].iter().enumerate() {
        if asm_names_word(text, "x20") || asm_names_word(text, "w20") {
            return Err(format!(
                "`_start` names x20 between keeping the entry level and passing it \
                 (item {} after the keep: `{text}`); the level must reach \
                 `rust_boot_main` unchanged",
                offset + 1
            ));
        }
    }
    let routine_defs: Vec<usize> = texts
        .iter()
        .enumerate()
        .filter(|(_, t)| t.as_str() == EL1_ENTRY_ROUTINE[0])
        .map(|(i, _)| i)
        .collect();
    let [start] = routine_defs[..] else {
        return Err(format!(
            "`.L_enter_el1` is defined {} times in boot.S; expected exactly once",
            routine_defs.len()
        ));
    };
    let mut body: Vec<&str> = texts[start..].iter().map(String::as_str).collect();
    body.push("<end>");
    if body != EL1_ENTRY_ROUTINE {
        let diverges = body
            .iter()
            .zip(EL1_ENTRY_ROUTINE)
            .position(|(a, b)| *a != b)
            .unwrap_or(body.len().min(EL1_ENTRY_ROUTINE.len()));
        return Err(format!(
            "`.L_enter_el1` is not the canonical routine (EL1_ENTRY_ROUTINE); \
             item {diverges} is {:?} where {:?} is required",
            body.get(diverges),
            EL1_ENTRY_ROUTINE.get(diverges)
        ));
    }
    let routine_el2 = EL1_ENTRY_ROUTINE
        .iter()
        .filter(|t| names_el2_register(t))
        .count();
    let boot_el2 = texts.iter().filter(|t| names_el2_register(t)).count();
    if boot_el2 != routine_el2 {
        return Err(format!(
            "boot.S names an EL2 register in {boot_el2} statements; only the \
             {routine_el2} in `.L_enter_el1` may"
        ));
    }
    for (path, source) in other_asm {
        if names_el2_register(&asm_code_view(source)) {
            return Err(format!(
                "{path} names an EL2 register; only `.L_enter_el1` may"
            ));
        }
    }
    for (path, source) in rust {
        let (kept, code) = rust_code_views(source);
        if names_el2_register_by_name(&code)
            || names_el2_register(&rust_string_contents(&kept, &code))
        {
            return Err(format!(
                "{path} names an EL2 register in code or an `asm!` template; \
                 `.L_enter_el1` is the only writer"
            ));
        }
    }
    Ok(())
}

/// The canonical `boot.S` shape `el1_entry_status` accepts, built from its
/// own tables so the fixture cannot drift from the contract it pins.
fn el1_entry_fixture() -> String {
    let routine: String = EL1_ENTRY_ROUTINE[..EL1_ENTRY_ROUTINE.len() - 1]
        .iter()
        .map(|t| {
            if t.ends_with(':') {
                format!("{}\n", t.replace(".l_", ".L_"))
            } else {
                format!("    {}\n", t.replace(".l_", ".L_"))
            }
        })
        .collect();
    format!(
        "_start:\n{header}    bl .L_enter_el1\n    msr cpacr_el1, xzr\n    isb\n    mov x20, x9\n\
         \x20   mov x19, x0\n    mov x0, x19\n    mov x1, x20\n    bl rust_boot_main\n\
         secondary_entry:\n    bl .L_enter_el1\n    msr cpacr_el1, xzr\n    isb\n    msr daifset, #0xf\n\
         {routine}",
        header = image_header_fixture!()
    )
}

/// Pin `el1_entry_status` with token-preserving mutations: each refused
/// case keeps the routine's tokens and breaks a relation — an order, a
/// value, a position, an extra writer, or the halt.
fn verify_el1_entry_scanner() {
    let good = el1_entry_fixture();
    let accept = |label: &str, boot: &str, asm: &[(&str, &str)], rust: &[(&str, &str)]| {
        if let Err(e) = el1_entry_status(boot, asm, rust) {
            panic!("EL1-entry scanner self-test: `{label}` must be accepted: {e}");
        }
    };
    let refuse = |label: &str, boot: &str, asm: &[(&str, &str)], rust: &[(&str, &str)]| {
        assert!(
            el1_entry_status(boot, asm, rust).is_err(),
            "EL1-entry scanner self-test: `{label}` must be refused"
        );
    };
    let mutate = |from: &str, to: &str| {
        assert_eq!(
            good.matches(from).count(),
            1,
            "EL1-entry self-test: `{from}` must occur once"
        );
        good.replacen(from, to, 1)
    };
    accept("canonical", &good, &[], &[]);
    accept(
        "comments mention EL2 registers",
        &format!("// HCR_EL2 is written below\n{good}"),
        &[("trap.S", "/* msr elr_el2, x0 */\n")],
        &[("cpu.rs", "// msr spsr_el2, x0\nfn f() {}\n")],
    );
    refuse(
        "the call moved after an instruction",
        &mutate(
            "secondary_entry:\n    bl .L_enter_el1\n",
            "secondary_entry:\n    msr daifset, #0xf\n    bl .L_enter_el1\n",
        ),
        &[],
        &[],
    );
    // The v0.36.2 audit: the FP prologue written before the drop, the order
    // this tree shipped until the audit.
    refuse(
        "the FP trap written before the drop to EL1",
        &mutate(
            ".L_image_body:\n    bl .L_enter_el1\n    msr cpacr_el1, xzr\n    isb\n",
            ".L_image_body:\n    msr cpacr_el1, xzr\n    isb\n    bl .L_enter_el1\n",
        ),
        &[],
        &[],
    );
    refuse(
        "the entry level not kept",
        &mutate("    mov x20, x9\n", "    mov x21, x9\n"),
        &[],
        &[],
    );
    refuse(
        "the entry level not passed",
        &mutate("    mov x1, x20\n", "    mov x1, xzr\n"),
        &[],
        &[],
    );
    // The v0.36.2 audit: every token kept, the level overwritten between the
    // keep and the pass.
    refuse(
        "the entry level clobbered before it is passed",
        &mutate("    mov x19, x0\n", "    mov x19, x0\n    mov x20, #0x4\n"),
        &[],
        &[],
    );
    refuse(
        "the entry level read into a scratch register between keep and pass",
        &mutate("    mov x19, x0\n", "    mov x19, x0\n    mov x21, x20\n"),
        &[],
        &[],
    );
    // An EL2 register the list does not name, written by name; and the
    // routine's own writes hidden behind a preprocessor alias.
    refuse(
        "another EL2 register written by name in boot.S",
        &mutate(
            "    mov x19, x0\n",
            "    mov x19, x0\n    msr vbar_el2, x9\n",
        ),
        &[],
        &[],
    );
    refuse(
        "an EL2 register aliased by the preprocessor",
        &format!("#define H hcr_el2\n{good}"),
        &[],
        &[],
    );
    refuse(
        "an included file in another .S",
        &good,
        &[("trap.S", "    .include \"el2.inc\"\n")],
        &[],
    );
    refuse(
        "rust_boot_main called a second time",
        &mutate(
            "secondary_entry:\n",
            "    bl rust_boot_main\nsecondary_entry:\n",
        ),
        &[],
        &[],
    );
    refuse("FP trapped at EL2", &mutate("#0x33ff", "#0x37ff"), &[], &[]);
    refuse(
        "SPSR returns to EL1t",
        &mutate("#0x3c5", "#0x3c4"),
        &[],
        &[],
    );
    refuse(
        "SPSR returns with interrupts unmasked",
        &mutate("#0x3c5", "#0x005"),
        &[],
        &[],
    );
    refuse(
        "HCR written before its value (order)",
        &mutate(
            "    mov x9, #0x80000000\n    msr hcr_el2, x9\n",
            "    msr hcr_el2, x9\n    mov x9, #0x80000000\n",
        ),
        &[],
        &[],
    );
    refuse(
        "no isb after HCR_EL2",
        &mutate("    msr hcr_el2, x9\n    isb\n", "    msr hcr_el2, x9\n"),
        &[],
        &[],
    );
    refuse(
        "VMPIDR_EL2 not written",
        &mutate("    msr vmpidr_el2, x9\n", ""),
        &[],
        &[],
    );
    refuse(
        "an EL3 entry falls into the EL2 path",
        &mutate("    b.ne .L_unsupported_el\n", "    nop\n"),
        &[],
        &[],
    );
    refuse(
        "the halt returns",
        &mutate("    b .L_unsupported_el\n", "    ret\n"),
        &[],
        &[],
    );
    refuse(
        "a statement after the halt loop",
        &format!("{good}    nop\n"),
        &[],
        &[],
    );
    refuse(
        "a third caller",
        &format!("helper:\n    bl .L_enter_el1\n{good}"),
        &[],
        &[],
    );
    refuse(
        "an EL2 register written elsewhere in boot.S",
        &mutate(
            "    mov x19, x0\n",
            "    mov x19, x0\n    msr elr_el2, x0\n",
        ),
        &[],
        &[],
    );
    refuse(
        "an EL2 register written from another .S",
        &good,
        &[("trap.S", "    msr hcr_el2, x0\n")],
        &[],
    );
    refuse(
        "an EL2 register written through its encoding",
        &good,
        &[("trap.S", "    msr S3_4_C1_C1_0, x0\n")],
        &[],
    );
    refuse(
        "an EL2 register written from an asm! template",
        &good,
        &[],
        &[(
            "cpu.rs",
            "fn f() { unsafe { core::arch::asm!(\"msr cptr_el2, {}\", in(reg) 0u64) } }\n",
        )],
    );
    refuse(
        "the routine missing",
        &good.replacen(".L_enter_el1:\n", "", 1),
        &[],
        &[],
    );
    assert!(
        !names_el2_register("hcr_el2x spsr_el1"),
        "EL1-entry self-test: a longer word, or an EL1 register, is not an EL2 register"
    );
}

/// Enforce `el1_entry_status` on the real sources.
fn scan_el1_entry() {
    verify_el1_entry_scanner();
    let read = |path: &std::path::Path| {
        println!("cargo:rerun-if-changed={}", path.display());
        std::fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("EL1-entry scanner: cannot read {}: {e}", path.display()))
    };
    let boot = read(std::path::Path::new("src/boot.S"));
    let mut rust_paths = Vec::new();
    collect_rust_sources(std::path::Path::new("src"), &mut rust_paths);
    let mut asm_paths = Vec::new();
    for entry in std::fs::read_dir("src")
        .expect("EL1-entry scanner: cannot read src/")
        .flatten()
    {
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) == Some("S") && !path.ends_with("boot.S") {
            asm_paths.push(path);
        }
    }
    let asm: Vec<(String, String)> = asm_paths
        .iter()
        .map(|p| (p.display().to_string(), read(p)))
        .collect();
    let rust: Vec<(String, String)> = rust_paths
        .iter()
        .map(|p| (p.display().to_string(), read(p)))
        .collect();
    let asm_refs: Vec<(&str, &str)> = asm.iter().map(|(p, s)| (p.as_str(), s.as_str())).collect();
    let rust_refs: Vec<(&str, &str)> = rust.iter().map(|(p, s)| (p.as_str(), s.as_str())).collect();
    if let Err(e) = el1_entry_status(&boot, &asm_refs, &rust_refs) {
        panic!(
            "EL1 entry regression: {e}.\n\
             Both boot entries must call `.L_enter_el1` as their first item and \
             write the FP-trap prologue right after it, `.L_enter_el1` must be \
             EL1_ENTRY_ROUTINE exactly, and nothing else may write an EL2 \
             register (see EL1_ENTRY_ROUTINE)."
        );
    }
}

/// Enforce `fp_trap_prologue_status` on the real sources.
fn scan_fp_trap_prologue() {
    verify_fp_trap_prologue_scanner();
    let read = |path: &std::path::Path| {
        println!("cargo:rerun-if-changed={}", path.display());
        std::fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("FP-trap scanner: cannot read {}: {e}", path.display()))
    };
    let boot = read(std::path::Path::new("src/boot.S"));
    let mut asm_paths = Vec::new();
    let mut rust_paths = Vec::new();
    collect_rust_sources(std::path::Path::new("src"), &mut rust_paths);
    for entry in std::fs::read_dir("src")
        .expect("FP-trap scanner: cannot read src/")
        .flatten()
    {
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) == Some("S") && !path.ends_with("boot.S") {
            asm_paths.push(path);
        }
    }
    let asm: Vec<(String, String)> = asm_paths
        .iter()
        .map(|p| (p.display().to_string(), read(p)))
        .collect();
    let rust: Vec<(String, String)> = rust_paths
        .iter()
        .map(|p| (p.display().to_string(), read(p)))
        .collect();
    let asm_refs: Vec<(&str, &str)> = asm.iter().map(|(p, s)| (p.as_str(), s.as_str())).collect();
    let rust_refs: Vec<(&str, &str)> = rust.iter().map(|(p, s)| (p.as_str(), s.as_str())).collect();
    if let Err(e) = fp_trap_prologue_status(&boot, &asm_refs, &rust_refs) {
        panic!(
            "FP/SIMD trap regression: {e}.\n\
             Every boot entry must call `.L_enter_el1` first and then write \
             `msr cpacr_el1, xzr` then `isb`, so FP/SIMD is trapped at EL0 and \
             EL1 — at EL1, where the register's name is unconditional — before \
             any other code runs on the PE, and nothing else may write \
             CPACR_EL1 (see FP_TRAP_PROLOGUE)."
        );
    }
}

// ============================================================================
// WS-BP BP6.2/BP6.3 — every PE marks itself ready before it unmasks IRQs, and
// the boot refuses a topology in which a declared PE does not serve the kernel
// ============================================================================

/// **WS-BP BP6.2**: where a PE marks itself Lean-ready.
///
/// `lean_ready::become_ready_or_halt` is the one function that marks a core
/// ready (it consumes the per-PE handshake's token), and these are its two
/// call sites.  Each must be a top-level statement of the PE's boot function,
/// spelled exactly `#[cfg(feature = "hw_target")] <call>(<core>, <halt>);`,
/// after the statement(s) whose initialization it depends on and before the
/// function's one `crate::interrupts::enable_irq();`.  The halt is part of the
/// pin: the boot core has released nothing and halts the system, a secondary
/// parks itself and the boot core's readiness wait halts the system.
struct ReadinessPublicationSite {
    path: &'static str,
    function: &'static str,
    core: &'static str,
    halt: &'static str,
    /// The call the mark depends on: exactly one top-level statement of the
    /// function must contain it, and the mark must come after that
    /// statement.  **The v0.36.2 audit**: it was the leading text of a
    /// *binding* (`let secondary_release`), which a decoy binding of that
    /// name satisfied while the real install — renamed and moved after the
    /// unmask — went unread; the call is the fact the mark waits for, so the
    /// call is what is pinned.
    after_call: &'static str,
}

const READINESS_PUBLICATION_SITES: [ReadinessPublicationSite; 2] = [
    ReadinessPublicationSite {
        path: "src/boot.rs",
        function: "rust_boot_main",
        core: "0",
        halt: "crate::gic::halt_all",
        after_call: "crate::lean_entry::enter_lean_kernel(",
    },
    ReadinessPublicationSite {
        path: "src/smp.rs",
        function: "rust_secondary_main",
        core: "core_idx",
        halt: "crate::cpu::fatal_halt",
        after_call: "crate::timer::init_timer_secondary(",
    },
];

const READINESS_PUBLICATION_CALL: &str = "crate::lean_ready::become_ready_or_halt";
const READINESS_PUBLICATION_FN: &str = "become_ready_or_halt";
const READINESS_MARK_FN: &str = "mark_lean_ready";
const READINESS_HW_CFG: &str = "#[cfg(feature = \"hw_target\")]";
const READINESS_IRQ_UNMASK: &str = "crate::interrupts::enable_irq();";

/// **WS-BP BP6.3**: the boot core's refusal, as two adjacent top-level
/// statements of a `#[cfg(feature = "hw_target")] { … }` block of
/// `rust_boot_main` that follows the bring-up.  Compared with all whitespace
/// removed and a trailing comma before `)` dropped.
const READINESS_WAIT: &str = "let running_cores = crate::smp::serving_core_count_within(\
                              LEAN_DECLARED_CORE_COUNT, SECONDARY_READY_TIMEOUT_TICKS);";
const READINESS_REFUSAL_CONDITION: &str = "running_cores != LEAN_DECLARED_CORE_COUNT";
const READINESS_REFUSAL_HALT: &str = "crate::gic::halt_all();";
const READINESS_BRING_UP: &str = "apply_cmdline_and_start_smp";

/// Whitespace removed, `,)` read as `)`.
fn squash(text: &str) -> String {
    let joined: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    joined.replace(",)", ")")
}

/// Offsets of every whole-word `name` in `code` that is followed by `(` and
/// is not the name in its own `fn` definition.
fn call_offsets(code: &str, name: &str) -> Vec<usize> {
    let bytes = code.as_bytes();
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut out = Vec::new();
    let mut search = 0usize;
    while let Some(hit) = code[search..].find(name) {
        let at = search + hit;
        let end = at + name.len();
        search = end;
        if (at > 0 && is_ident(bytes[at - 1])) || (end < bytes.len() && is_ident(bytes[end])) {
            continue;
        }
        if !code[end..].trim_start().starts_with('(') {
            continue;
        }
        if code[..at].trim_end().ends_with("fn") {
            continue;
        }
        out.push(at);
    }
    out
}

/// Offsets of every whole-word `name` in `code` that is not the name in its
/// own `fn` definition — a call or any other reference.
fn word_offsets(code: &str, name: &str) -> Vec<usize> {
    let bytes = code.as_bytes();
    let is_ident = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut out = Vec::new();
    let mut search = 0usize;
    while let Some(hit) = code[search..].find(name) {
        let at = search + hit;
        let end = at + name.len();
        search = end;
        if (at > 0 && is_ident(bytes[at - 1])) || (end < bytes.len() && is_ident(bytes[end])) {
            continue;
        }
        if code[..at].trim_end().ends_with("fn") {
            continue;
        }
        out.push(at);
    }
    out
}

/// Is the reference ending at `end` a call — followed by `(`, or by the
/// turbofish / generic spelling a call can carry?
fn is_call_at(code: &str, end: usize) -> bool {
    code[end..].trim_start().starts_with('(')
}

/// One site's relation: the mark is a top-level statement, exactly spelled,
/// after its dependencies and before the one IRQ unmask.
fn readiness_site_status(
    kept: &str,
    code: &str,
    site: &ReadinessPublicationSite,
) -> Result<(), String> {
    let (open, close) =
        named_fn_body_span(code, site.function).map_err(|e| format!("{}: {e}", site.path))?;
    let body = &code[open..=close];
    let stmts = top_level_statements(code, open, close);
    let text = |(a, b): (usize, usize)| &kept[a..b];
    let wanted = squash(&format!(
        "{READINESS_HW_CFG} {READINESS_PUBLICATION_CALL}({}, {});",
        site.core, site.halt
    ));
    let publish: Vec<usize> = (0..stmts.len())
        .filter(|&i| squash(text(stmts[i])) == wanted)
        .collect();
    let [publish] = publish[..] else {
        return Err(format!(
            "{}::{}: expected exactly one top-level statement `{READINESS_HW_CFG} \
             {READINESS_PUBLICATION_CALL}({}, {});`, found {}",
            site.path,
            site.function,
            site.core,
            site.halt,
            publish.len()
        ));
    };
    if word_occurrences(body, READINESS_PUBLICATION_FN) != 1 {
        return Err(format!(
            "{}::{}: `{READINESS_PUBLICATION_FN}` must occur once in the body, as the \
             top-level statement",
            site.path, site.function
        ));
    }
    let unmask: Vec<usize> = (0..stmts.len())
        .filter(|&i| squash(text(stmts[i])) == squash(READINESS_IRQ_UNMASK))
        .collect();
    let [unmask] = unmask[..] else {
        return Err(format!(
            "{}::{}: expected exactly one top-level `{READINESS_IRQ_UNMASK}`",
            site.path, site.function
        ));
    };
    if word_occurrences(body, "enable_irq") != 1 {
        return Err(format!(
            "{}::{}: `enable_irq` must occur once in the body, as the top-level statement",
            site.path, site.function
        ));
    }
    if publish > unmask {
        return Err(format!(
            "{}::{}: the core marks itself ready after it unmasks IRQs",
            site.path, site.function
        ));
    }
    // The dependency is the statement that *calls* `after_call`, located in
    // the string-blanked view so a call spelled inside a literal is not one.
    let after: Vec<usize> = (0..stmts.len())
        .filter(|&i| code[stmts[i].0..stmts[i].1].contains(site.after_call))
        .collect();
    let [after] = after[..] else {
        return Err(format!(
            "{}::{}: expected exactly one top-level statement calling `{}`, found {}",
            site.path,
            site.function,
            site.after_call,
            after.len()
        ));
    };
    if word_occurrences(body, site.after_call.trim_end_matches('(')) != 1 {
        return Err(format!(
            "{}::{}: `{}` must occur once in the body, in the top-level statement the \
             mark follows",
            site.path, site.function, site.after_call
        ));
    }
    if after > publish {
        return Err(format!(
            "{}::{}: the core marks itself ready before `{}` has run",
            site.path, site.function, site.after_call
        ));
    }
    Ok(())
}

/// The boot core's refusal: after the bring-up, a hardware-only block whose
/// top-level statements include the serving-core wait immediately followed by
/// an `if` on its shortfall whose last top-level statement halts the system.
fn readiness_refusal_status(kept: &str, code: &str) -> Result<(), String> {
    let (open, close) = named_fn_body_span(code, "rust_boot_main")?;
    let stmts = top_level_statements(code, open, close);
    let bring_up = call_offsets(&code[open..=close], READINESS_BRING_UP)
        .first()
        .map(|o| open + o)
        .ok_or("rust_boot_main does not bring up the secondaries")?;
    let mut found = 0usize;
    for (a, b) in stmts {
        let stmt = &kept[a..b];
        let rest = stmt.trim_start();
        let Some(after_cfg) = rest.strip_prefix(READINESS_HW_CFG) else {
            continue;
        };
        if !after_cfg.trim_start().starts_with('{') {
            continue;
        }
        let block_open = a + (stmt.len() - after_cfg.trim_start().len());
        let Some(block_close) = matching_close_brace(code, block_open) else {
            continue;
        };
        let inner = top_level_statements(code, block_open, block_close);
        let Some(wait) = inner
            .iter()
            .position(|&(x, y)| squash(&kept[x..y]) == squash(READINESS_WAIT))
        else {
            continue;
        };
        found += 1;
        if a < bring_up {
            return Err("the serving-core wait runs before the secondaries are released".into());
        }
        let Some(&(ia, ib)) = inner.get(wait + 1) else {
            return Err("the serving-core wait is not followed by its refusal".into());
        };
        let refusal = &code[ia..ib];
        let (if_at, if_open) = top_level_if_statement(refusal)
            .ok_or("the statement after the serving-core wait is not an `if`")?;
        let condition = &kept[ia + if_at + 2..ia + if_open];
        if squash(condition) != squash(READINESS_REFUSAL_CONDITION) {
            return Err(format!(
                "the refusal's condition is `{}`, not `{READINESS_REFUSAL_CONDITION}`",
                condition.trim()
            ));
        }
        let if_close = matching_close_brace(refusal, if_open).ok_or("unbalanced refusal block")?;
        if !refusal[if_close + 1..].trim().is_empty() {
            return Err(
                "the refusal has an `else`; the halt must be unconditional in its block".into(),
            );
        }
        let arms = top_level_statements(code, ia + if_open, ia + if_close);
        let last = arms.last().ok_or("the refusal's block is empty")?;
        if squash(&kept[last.0..last.1]) != squash(READINESS_REFUSAL_HALT) {
            return Err("the refusal's block does not end by halting the system".into());
        }
    }
    match found {
        1 => Ok(()),
        n => Err(format!(
            "expected one hardware-only block holding `{READINESS_WAIT}`, found {n}"
        )),
    }
}

/// The whole relation over the HAL's sources: both sites, the refusal, and —
/// derived rather than listed — that nothing else marks a core ready.
fn readiness_publication_status(sources: &[(&str, &str)]) -> Result<(), String> {
    let mut seen_sites = 0usize;
    for (path, raw) in sources {
        let (kept, code) = rust_code_views(raw);
        let tests = cfg_test_module_spans(&code);
        let live = |at: usize| !tests.iter().any(|&(a, b)| a <= at && at <= b);
        for site in &READINESS_PUBLICATION_SITES {
            if *path == site.path {
                readiness_site_status(&kept, &code, site)?;
                seen_sites += 1;
            }
        }
        if *path == READINESS_PUBLICATION_SITES[0].path {
            readiness_refusal_status(&kept, &code).map_err(|e| format!("{path}: {e}"))?;
        }
        // **The v0.36.2 audit**: every whole-word *reference*, not every
        // `name(` call.  `let m = mark_lean_ready; m(t)` and
        // `(become_ready_or_halt)(c, halt)` reach the function without the
        // call spelling, so a derivation over calls alone read them as
        // absent — the rule the Lean-upcall scanner already applies (a
        // reference that is not a call is refused outright, since no owner
        // can be attributed to a value that escapes).
        for at in word_offsets(&code, READINESS_MARK_FN)
            .into_iter()
            .filter(|&a| live(a))
        {
            if !is_call_at(&code, at + READINESS_MARK_FN.len()) {
                return Err(format!(
                    "{path}: `{READINESS_MARK_FN}` is referenced without being called; a \
                     value that escapes has no owner the derivation can attribute"
                ));
            }
            if enclosing_fn_name(&code, at).as_deref() != Some(READINESS_PUBLICATION_FN) {
                return Err(format!(
                    "{path}: `{READINESS_MARK_FN}` is called outside `{READINESS_PUBLICATION_FN}`"
                ));
            }
        }
        for at in word_offsets(&code, READINESS_PUBLICATION_FN)
            .into_iter()
            .filter(|&a| live(a))
        {
            if !is_call_at(&code, at + READINESS_PUBLICATION_FN.len()) {
                return Err(format!(
                    "{path}: `{READINESS_PUBLICATION_FN}` is referenced without being called; \
                     a value that escapes has no owner the derivation can attribute"
                ));
            }
            let owner = enclosing_fn_name(&code, at);
            let pinned = READINESS_PUBLICATION_SITES
                .iter()
                .any(|s| *path == s.path && owner.as_deref() == Some(s.function));
            if !pinned {
                return Err(format!(
                    "{path}: `{READINESS_PUBLICATION_FN}` is called from {owner:?}, which is not a \
                     pinned readiness site"
                ));
            }
        }
    }
    if seen_sites != READINESS_PUBLICATION_SITES.len() {
        return Err(format!(
            "found {seen_sites} of {} readiness sites",
            READINESS_PUBLICATION_SITES.len()
        ));
    }
    Ok(())
}

const READINESS_FIXTURE_BOOT: &str = r#"pub extern "C" fn rust_boot_main(dtb_ptr: u64, entry_el: u64) -> ! {
    init();
    #[cfg(feature = "hw_target")]
    let secondary_release = { crate::lean_entry::enter_lean_kernel(x, dtb_ptr) };
    #[cfg(not(feature = "hw_target"))]
    let secondary_release = crate::lean_entry::SecondaryReleasePermit::no_lean_kernel();
    #[cfg(feature = "hw_target")]
    crate::lean_ready::become_ready_or_halt(0, crate::gic::halt_all);
    crate::interrupts::enable_irq();
    let online = crate::cmdline::apply_cmdline_and_start_smp(&cfg, secondary_release);
    #[cfg(feature = "hw_target")]
    {
        let running_cores = crate::smp::serving_core_count_within(
            LEAN_DECLARED_CORE_COUNT,
            SECONDARY_READY_TIMEOUT_TICKS,
        );
        if running_cores != LEAN_DECLARED_CORE_COUNT {
            crate::kprintln!("[boot] FATAL: {}", running_cores);
            crate::gic::halt_all();
        }
    }
    idle_loop()
}
"#;

const READINESS_FIXTURE_SMP: &str = r#"pub extern "C" fn rust_secondary_main(context_id: u64) -> ! {
    let core_idx = validate(context_id);
    if let Err(e) = crate::timer::init_timer_secondary(HZ) {
        loop { crate::cpu::wfe(); }
    }
    #[cfg(feature = "hw_target")]
    crate::lean_ready::become_ready_or_halt(core_idx, crate::cpu::fatal_halt);
    #[cfg(feature = "hw_target")]
    {
        if crate::lean_ready::lean_ready(core_idx) { enter(); }
    }
    crate::interrupts::enable_irq();
    loop { crate::cpu::wfe(); }
}
"#;

const READINESS_FIXTURE_READY: &str = r#"pub fn become_ready_or_halt(core_id: usize, halt: fn() -> !) {
    match initialise_core_runtime(core_id) {
        Ok(ready) => mark_lean_ready(ready),
        Err(_) => halt(),
    }
}
pub fn mark_lean_ready(ready: LeanRuntimeReadyOnCore) { set(ready) }
#[cfg(test)]
mod tests {
    fn t() { mark_lean_ready(x); }
}
"#;

/// Pin `readiness_publication_status` with token-preserving mutations: each
/// refused case keeps the call, the unmask, the wait and the halt, and breaks
/// a relation — an order, a nesting, a condition, a halt, or who calls.
fn verify_readiness_publication_scanner() {
    let run = |boot: &str, smp: &str, ready: &str| {
        readiness_publication_status(&[
            ("src/boot.rs", boot),
            ("src/smp.rs", smp),
            ("src/lean_ready.rs", ready),
        ])
    };
    let (b, s, r) = (
        READINESS_FIXTURE_BOOT,
        READINESS_FIXTURE_SMP,
        READINESS_FIXTURE_READY,
    );
    let once = |text: &str, from: &str, to: &str| {
        assert_eq!(
            text.matches(from).count(),
            1,
            "readiness self-test: `{from}` must occur once"
        );
        text.replacen(from, to, 1)
    };
    if let Err(e) = run(b, s, r) {
        panic!("readiness self-test: the canonical fixture must be accepted: {e}");
    }
    let commented = once(
        s,
        "    crate::interrupts::enable_irq();",
        "    // enable_irq() and become_ready_or_halt(1, x) are named here\n    crate::interrupts::enable_irq();",
    );
    if let Err(e) = run(b, &commented, r) {
        panic!("readiness self-test: comments naming the calls must be accepted: {e}");
    }
    let mark = "    #[cfg(feature = \"hw_target\")]\n    crate::lean_ready::become_ready_or_halt(0, crate::gic::halt_all);\n";
    let unmask = "    crate::interrupts::enable_irq();\n";
    let refused: Vec<(&str, String, String, String)> = vec![
        (
            "boot: the mark after the unmask",
            once(b, &format!("{mark}{unmask}"), &format!("{unmask}{mark}")),
            s.into(),
            r.into(),
        ),
        (
            "boot: the mark nested under a condition",
            once(
                b,
                mark,
                "    if dtb_ptr != 0 {\n        #[cfg(feature = \"hw_target\")]\n        crate::lean_ready::become_ready_or_halt(0, crate::gic::halt_all);\n    }\n",
            ),
            s.into(),
            r.into(),
        ),
        (
            "boot: the mark before the install",
            once(&once(b, mark, ""), "    init();\n", &format!("    init();\n{mark}")),
            s.into(),
            r.into(),
        ),
        (
            "boot: the mark under the negated feature",
            once(
                b,
                mark,
                "    #[cfg(not(feature = \"hw_target\"))]\n    crate::lean_ready::become_ready_or_halt(0, crate::gic::halt_all);\n",
            ),
            s.into(),
            r.into(),
        ),
        (
            "boot: the boot core parks instead of halting the system",
            once(b, "become_ready_or_halt(0, crate::gic::halt_all)", "become_ready_or_halt(0, crate::cpu::fatal_halt)"),
            s.into(),
            r.into(),
        ),
        (
            "smp: a conditional unmask ahead of the mark",
            b.into(),
            once(
                s,
                "    #[cfg(feature = \"hw_target\")]\n    crate::lean_ready::become_ready_or_halt(core_idx",
                "    if core_idx == 1 { crate::interrupts::enable_irq(); }\n    #[cfg(feature = \"hw_target\")]\n    crate::lean_ready::become_ready_or_halt(core_idx",
            ),
            r.into(),
        ),
        (
            "smp: the mark before the timer arm",
            b.into(),
            once(
                &once(
                    s,
                    "    #[cfg(feature = \"hw_target\")]\n    crate::lean_ready::become_ready_or_halt(core_idx, crate::cpu::fatal_halt);\n",
                    "",
                ),
                "    let core_idx = validate(context_id);\n",
                "    let core_idx = validate(context_id);\n    #[cfg(feature = \"hw_target\")]\n    crate::lean_ready::become_ready_or_halt(core_idx, crate::cpu::fatal_halt);\n",
            ),
            r.into(),
        ),
        (
            "refusal: the condition inverted",
            once(b, "if running_cores != LEAN", "if running_cores == LEAN"),
            s.into(),
            r.into(),
        ),
        (
            "refusal: the halt nested under a condition",
            once(
                b,
                "            crate::gic::halt_all();\n",
                "            if running_cores == 0 { crate::gic::halt_all(); }\n",
            ),
            s.into(),
            r.into(),
        ),
        (
            "refusal: the wait counts IRQ-readiness alone",
            once(b, "crate::smp::serving_core_count_within(", "crate::smp::irq_ready_core_count_within("),
            s.into(),
            r.into(),
        ),
        (
            "refusal: the check before the bring-up",
            {
                let start = b.find("    #[cfg(feature = \"hw_target\")]\n    {").unwrap();
                let end = b.find("    idle_loop()").unwrap();
                let block = &b[start..end];
                once(
                    &once(b, block, ""),
                    "    let online = ",
                    &format!("{block}    let online = "),
                )
            },
            s.into(),
            r.into(),
        ),
        (
            "refusal: an else arm",
            once(b, "            crate::gic::halt_all();\n        }\n", "            crate::gic::halt_all();\n        } else { idle_loop() }\n"),
            s.into(),
            r.into(),
        ),
        (
            "derived: a second marker outside the handshake",
            b.into(),
            format!("{s}fn helper(t: T) {{ crate::lean_ready::mark_lean_ready(t); }}\n"),
            r.into(),
        ),
        (
            "derived: the publication called from an unpinned function",
            b.into(),
            format!("{s}fn helper() {{ crate::lean_ready::become_ready_or_halt(2, crate::cpu::fatal_halt); }}\n"),
            r.into(),
        ),
        // The v0.36.2 audit: the derivation counts references, not `name(`
        // calls, and ties `#[cfg(test)]` to the item it decorates.
        (
            "derived: a marker taken as a function pointer",
            b.into(),
            format!("{s}fn mark_via_pointer(t: T) {{ let m = crate::lean_ready::mark_lean_ready; m(t); }}\n"),
            r.into(),
        ),
        (
            "derived: the publication referenced without a call",
            b.into(),
            format!(
                "{s}#[cfg(feature = \"hw_target\")]\nfn ready_elsewhere(c: usize) {{ \
                 (crate::lean_ready::become_ready_or_halt)(c, crate::cpu::fatal_halt); }}\n"
            ),
            r.into(),
        ),
        (
            "derived: a live module after a test-only function",
            b.into(),
            format!(
                "{s}#[cfg(test)]\nfn host_entry() {{}}\npub mod live_marker {{ pub fn mark(t: T) {{ \
                 crate::lean_ready::mark_lean_ready(t); }} }}\n"
            ),
            r.into(),
        ),
        (
            "boot: a decoy binding named like the install, the install after the unmask",
            {
                let install = "    #[cfg(feature = \"hw_target\")]\n    let secondary_release = { crate::lean_entry::enter_lean_kernel(x, dtb_ptr) };\n";
                let decoyed = once(
                    b,
                    install,
                    "    #[cfg(feature = \"hw_target\")]\n    let secondary_release_note = ();\n",
                );
                once(&decoyed, unmask, &format!("{unmask}{install}"))
            },
            s.into(),
            r.into(),
        ),
        (
            "smp: a second definition of the entry, the compliant one never compiled",
            b.into(),
            format!(
                "#[cfg(any())]\n{s}{}",
                once(
                    s,
                    "    #[cfg(feature = \"hw_target\")]\n    crate::lean_ready::become_ready_or_halt(core_idx, crate::cpu::fatal_halt);\n",
                    "",
                )
            ),
            r.into(),
        ),
    ];
    for (label, boot, smp, ready) in &refused {
        assert!(
            run(boot, smp, ready).is_err(),
            "readiness self-test: `{label}` must be refused"
        );
    }
}

/// Enforce `readiness_publication_status` over every `.rs` file under `src/`.
fn scan_readiness_publication() {
    verify_readiness_publication_scanner();
    let mut paths = Vec::new();
    collect_rust_sources(std::path::Path::new("src"), &mut paths);
    let sources: Vec<(String, String)> = paths
        .iter()
        .map(|p| {
            println!("cargo:rerun-if-changed={}", p.display());
            let text = std::fs::read_to_string(p)
                .unwrap_or_else(|e| panic!("readiness scanner: cannot read {}: {e}", p.display()));
            (p.display().to_string(), text)
        })
        .collect();
    let refs: Vec<(&str, &str)> = sources
        .iter()
        .map(|(p, s)| (p.as_str(), s.as_str()))
        .collect();
    if let Err(e) = readiness_publication_status(&refs) {
        panic!(
            "WS-BP BP6 readiness regression: {e}.\n\
             Each PE marks itself Lean-ready through `lean_ready::become_ready_or_halt`, \
             as a hardware-only top-level statement of its boot function, after its own \
             initialization and before its one `enable_irq`; the boot core then refuses \
             the topology unless every declared PE serves the kernel \
             (`smp::serving_core_count_within`) — see READINESS_PUBLICATION_SITES."
        );
    }
}
