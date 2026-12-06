// SPDX-License-Identifier: GPL-3.0-or-later
//! Register-by-register ABI conformance tests.
//!
//! RUST-XVAL-001 through RUST-XVAL-019: Validates that Rust encoding matches
//! the Lean decode layer register-by-register.
//!
//! These tests verify the exact register contents produced by each Rust encode
//! function against the expected layout defined in the Lean ABI specification:
//!
//! - `SeLe4n/Kernel/Architecture/RegisterDecode.lean`
//! - `SeLe4n/Kernel/Architecture/SyscallArgDecode.lean`

use sele4n_abi::args::{cspace, lifecycle, service, vspace, PagePerms, TypeTag};
use sele4n_abi::*;
use sele4n_types::*;

/// Helper: encode a syscall request and verify register contents.
fn verify_regs(req: &SyscallRequest, expected: &[(usize, u64, &str)]) {
    let regs = encode_syscall(req).unwrap();
    for &(idx, expected_val, name) in expected {
        assert_eq!(
            regs[idx], expected_val,
            "Register index {} ({}) mismatch: got {}, expected {}",
            idx, name, regs[idx], expected_val
        );
    }
}

// ============================================================================
// IPC syscalls (RUST-XVAL-001 through RUST-XVAL-004)
// ============================================================================

/// RUST-XVAL-001: Endpoint send register layout.
#[test]
fn xval_001_endpoint_send() {
    let req = SyscallRequest {
        cap_addr: CPtr::from(100u64),
        msg_info: MessageInfo::new(2, 0, 0x10).unwrap(),
        msg_regs: [0xAAAA, 0xBBBB, 0, 0],
        syscall_id: SyscallId::Send,
        reply_cap: CPtr::NULL,
    };
    verify_regs(
        &req,
        &[
            (0, 100, "x0=CPtr"),
            (1, 2 | (0x10 << 12), "x1=MessageInfo"),
            (2, 0xAAAA, "x2=msg_reg[0]"),
            (3, 0xBBBB, "x3=msg_reg[1]"),
            (
                7,
                SyscallId::Send.syscall().word(),
                "x7=SyscallId::Send's syscall word",
            ),
        ],
    );
}

/// RUST-XVAL-002: Endpoint receive register layout.
#[test]
fn xval_002_endpoint_receive() {
    let req = SyscallRequest {
        cap_addr: CPtr::from(200u64),
        msg_info: MessageInfo::new(0, 0, 0).unwrap(),
        msg_regs: [0; 4],
        syscall_id: SyscallId::Receive,
        reply_cap: CPtr::NULL,
    };
    verify_regs(
        &req,
        &[
            (0, 200, "x0=CPtr"),
            (1, 0, "x1=MessageInfo(empty)"),
            (
                7,
                SyscallId::Receive.syscall().word(),
                "x7=SyscallId::Receive's syscall word",
            ),
        ],
    );
}

/// RUST-XVAL-003: Endpoint call register layout.
#[test]
fn xval_003_endpoint_call() {
    let req = SyscallRequest {
        cap_addr: CPtr::from(300u64),
        msg_info: MessageInfo::new(1, 0, 42).unwrap(),
        msg_regs: [0xDEAD, 0, 0, 0],
        syscall_id: SyscallId::Call,
        reply_cap: CPtr::NULL,
    };
    verify_regs(
        &req,
        &[
            (0, 300, "x0=CPtr"),
            (1, 1 | (42 << 12), "x1=MessageInfo"),
            (2, 0xDEAD, "x2=msg_reg[0]"),
            (
                7,
                SyscallId::Call.syscall().word(),
                "x7=SyscallId::Call's syscall word",
            ),
        ],
    );
}

/// RUST-XVAL-004: Endpoint reply register layout.
#[test]
fn xval_004_endpoint_reply() {
    let req = SyscallRequest {
        cap_addr: CPtr::from(400u64),
        msg_info: MessageInfo::new(0, 0, 0).unwrap(),
        msg_regs: [0; 4],
        syscall_id: SyscallId::Reply,
        reply_cap: CPtr::NULL,
    };
    verify_regs(
        &req,
        &[
            (0, 400, "x0=CPtr"),
            (
                7,
                SyscallId::Reply.syscall().word(),
                "x7=SyscallId::Reply's syscall word",
            ),
        ],
    );
}

// ============================================================================
// CSpace syscalls (RUST-XVAL-005 through RUST-XVAL-008)
// ============================================================================

/// RUST-XVAL-005: CSpace mint register layout, seL4's `seL4_CNode_Mint`
/// word order: destIndex, destDepth, srcIndex, srcDepth in x2..x5, and the
/// rights and the badge in the IPC buffer's message registers 4 and 5.  The
/// source root is the message's extra capability 0, not a word.  The Lean
/// side's XVAL-003 encodes the same arguments to the same six words.
#[test]
fn xval_005_cspace_mint() {
    let args = cspace::CSpaceMintArgs {
        copy: cspace::CSpaceCopyArgs {
            slots: cspace::CNodeOpArgs {
                dest_index: CPtr::from(10u64),
                dest_depth: 64,
                src_index: CPtr::from(20u64),
                src_depth: 64,
            },
            rights: AccessRights::try_from(0x07u8).unwrap(), // read|write|grant
        },
        badge: Badge::from(999u64),
    };
    let encoded = args.encode();
    assert_eq!(encoded, [10, 64, 20, 64, 7, 999]);
    let req = SyscallRequest {
        cap_addr: CPtr::from(500u64),
        msg_info: MessageInfo::new(6, 1, 0).unwrap(),
        msg_regs: [encoded[0], encoded[1], encoded[2], encoded[3]],
        syscall_id: SyscallId::CSpaceMint,
        reply_cap: CPtr::NULL,
    };
    verify_regs(
        &req,
        &[
            (0, 500, "x0=CPtr"),
            (2, 10, "x2=destIndex"),
            (3, 64, "x3=destDepth"),
            (4, 20, "x4=srcIndex"),
            (5, 64, "x5=srcDepth"),
            (
                7,
                SyscallId::CSpaceMint.syscall().word(),
                "x7=SyscallId::CSpaceMint's syscall word",
            ),
        ],
    );
}

/// RUST-XVAL-006: CSpace copy register layout (seL4's `seL4_CNode_Copy`:
/// the four slot words in x2..x5, the rights in message register 4).
#[test]
fn xval_006_cspace_copy() {
    let args = cspace::CSpaceCopyArgs {
        slots: cspace::CNodeOpArgs {
            dest_index: CPtr::from(15u64),
            dest_depth: 64,
            src_index: CPtr::from(5u64),
            src_depth: 8,
        },
        rights: AccessRights::try_from(0x03u8).unwrap(),
    };
    let encoded = args.encode();
    assert_eq!(encoded, [15, 64, 5, 8, 3]);
    let req = SyscallRequest {
        cap_addr: CPtr::from(600u64),
        msg_info: MessageInfo::new(5, 1, 0).unwrap(),
        msg_regs: [encoded[0], encoded[1], encoded[2], encoded[3]],
        syscall_id: SyscallId::CSpaceCopy,
        reply_cap: CPtr::NULL,
    };
    verify_regs(
        &req,
        &[
            (2, 15, "x2=destIndex"),
            (3, 64, "x3=destDepth"),
            (4, 5, "x4=srcIndex"),
            (5, 8, "x5=srcDepth"),
            (
                7,
                SyscallId::CSpaceCopy.syscall().word(),
                "x7=SyscallId::CSpaceCopy's syscall word",
            ),
        ],
    );
}

/// RUST-XVAL-007: CSpace move register layout (seL4's `seL4_CNode_Move`).
#[test]
fn xval_007_cspace_move() {
    let args = cspace::CSpaceMoveArgs {
        dest_index: CPtr::from(14u64),
        dest_depth: 64,
        src_index: CPtr::from(7u64),
        src_depth: 8,
    };
    let encoded = args.encode();
    let req = SyscallRequest {
        cap_addr: CPtr::from(700u64),
        msg_info: MessageInfo::new(4, 1, 0).unwrap(),
        msg_regs: encoded,
        syscall_id: SyscallId::CSpaceMove,
        reply_cap: CPtr::NULL,
    };
    verify_regs(
        &req,
        &[
            (2, 14, "x2=destIndex"),
            (3, 64, "x3=destDepth"),
            (4, 7, "x4=srcIndex"),
            (5, 8, "x5=srcDepth"),
            (
                7,
                SyscallId::CSpaceMove.syscall().word(),
                "x7=SyscallId::CSpaceMove's syscall word",
            ),
        ],
    );
}

/// RUST-XVAL-008: CSpace delete register layout.
#[test]
fn xval_008_cspace_delete() {
    let args = cspace::CSpaceDeleteArgs {
        target_slot: Slot::from(99u64),
    };
    let encoded = args.encode();
    let req = SyscallRequest {
        cap_addr: CPtr::from(800u64),
        msg_info: MessageInfo::new(1, 0, 0).unwrap(),
        msg_regs: [encoded[0], 0, 0, 0],
        syscall_id: SyscallId::CSpaceDelete,
        reply_cap: CPtr::NULL,
    };
    verify_regs(
        &req,
        &[
            (2, 99, "x2=targetSlot"),
            (
                7,
                SyscallId::CSpaceDelete.syscall().word(),
                "x7=SyscallId::CSpaceDelete's syscall word",
            ),
        ],
    );
}

// ============================================================================
// Lifecycle syscall (RUST-XVAL-009)
// ============================================================================

/// RUST-XVAL-009: the carve's register layout.  WS-ZA ZA5.4 part 14 retired the
/// in-place `lifecycleRetype` (syscall 8) this vector used to pin; every object
/// is now carved from an untyped, so the vector pins the carve of a kernel
/// object with a size — a CNode of radix 4.  WS-SX SX6.3 (D9): seL4's word
/// order, the first four in x2–x5 and the rest in the IPC buffer.
#[test]
fn xval_009_untyped_retype_kernel_object() {
    let args = lifecycle::UntypedRetypeArgs {
        new_type: TypeTag::CNode,
        size_bits: 4,
        node_index: CPtr::from(3u64),
        node_depth: 64,
        node_offset: 7,
        num_objects: 1,
    };
    let e = args.encode();
    assert_eq!(
        &e[4..],
        &[7, 1],
        "MR4..MR5 = offset, count (seL4's six words)"
    );
    let req = SyscallRequest {
        cap_addr: CPtr::from(900u64),
        msg_info: MessageInfo::new(6, 1, 0).unwrap(),
        msg_regs: [e[0], e[1], e[2], e[3]],
        syscall_id: SyscallId::UntypedRetype,
        reply_cap: CPtr::NULL,
    };
    verify_regs(
        &req,
        &[
            (2, 3, "x2=newType(CNode)"),
            (3, 4, "x3=size_bits(radix)"),
            (4, 3, "x4=nodeIndex"),
            (5, 64, "x5=nodeDepth"),
            (
                7,
                SyscallId::UntypedRetype.syscall().word(),
                "x7=SyscallId::UntypedRetype's syscall word",
            ),
        ],
    );
}

// ============================================================================
// VSpace syscalls (RUST-XVAL-010 through RUST-XVAL-011)
// ============================================================================

/// RUST-XVAL-010: VSpace map register layout (WS-SX SX6.3, D6: seL4's
/// `Page_Map` words; the frame is the invoked capability and the address
/// space is extra capability 0).
#[test]
fn xval_010_vspace_map() {
    let args = vspace::VSpaceMapArgs::from_perms(
        VAddr::from(0x1000u64),
        PagePerms::try_from(0x15u64).unwrap(), // read|execute|cacheable
    );
    let encoded = args.encode();
    let req = SyscallRequest {
        cap_addr: CPtr::from(1000u64),
        msg_info: MessageInfo::new(3, 1, 0).unwrap(),
        msg_regs: [encoded[0], encoded[1], encoded[2], 0],
        syscall_id: SyscallId::VSpaceMap,
        reply_cap: CPtr::NULL,
    };
    verify_regs(
        &req,
        &[
            (2, 0x1000, "x2=vaddr"),
            (3, 2, "x3=rights (CanRead)"),
            (4, 1, "x4=attr (PageCacheable)"),
            (
                7,
                SyscallId::VSpaceMap.syscall().word(),
                "x7=SyscallId::VSpaceMap's syscall word",
            ),
        ],
    );
}

/// RUST-XVAL-011: VSpace unmap register layout — seL4's `Page_Unmap` is
/// invoked on the frame capability (x0) and carries no message word.
#[test]
fn xval_011_vspace_unmap() {
    let req = SyscallRequest {
        cap_addr: CPtr::from(1100u64),
        msg_info: MessageInfo::new(0, 0, 0).unwrap(),
        msg_regs: [0, 0, 0, 0],
        syscall_id: SyscallId::VSpaceUnmap,
        reply_cap: CPtr::NULL,
    };
    verify_regs(
        &req,
        &[
            (0, 1100, "x0=frame capability"),
            (2, 0, "x2=no message word"),
            (3, 0, "x3=no message word"),
            (
                7,
                SyscallId::VSpaceUnmap.syscall().word(),
                "x7=SyscallId::VSpaceUnmap's syscall word",
            ),
        ],
    );
}

// ============================================================================
// Service syscalls (RUST-XVAL-012 through RUST-XVAL-014)
// ============================================================================

/// RUST-XVAL-012: Service register register layout with IPC buffer overflow.
#[test]
fn xval_012_service_register() {
    let args = service::ServiceRegisterArgs {
        interface_id: InterfaceId::from(7u64),
        method_count: 5,
        max_message_size: 256,
        max_response_size: 128,
        requires_grant: true,
    };
    let encoded = args.encode();
    // Service register needs 5 msg regs: 4 inline + 1 IPC buffer overflow.
    // WS-SX SX6.7: invoked on the service-registry capability, the endpoint
    // extra capability 0.
    let mut buf = IpcBuffer::new();
    buf.set_mr(4, encoded[4]).unwrap();
    buf.caps_or_badges[0] = 1201;
    let req = SyscallRequest {
        cap_addr: CPtr::from(1200u64),
        msg_info: MessageInfo::new(5, 1, 0).unwrap(),
        msg_regs: [encoded[0], encoded[1], encoded[2], encoded[3]],
        syscall_id: SyscallId::ServiceRegister,
        reply_cap: CPtr::NULL,
    };
    verify_regs(
        &req,
        &[
            (0, 1200, "x0=CPtr(service registry)"),
            (
                1,
                5 | (1 << 7) | (57 << 12),
                "x1=MessageInfo(length 5, one extra cap, label 57)",
            ),
            (2, 7, "x2=interfaceId"),
            (3, 5, "x3=methodCount"),
            (4, 256, "x4=maxMessageSize"),
            (5, 128, "x5=maxResponseSize"),
            (
                7,
                SyscallId::ServiceRegister.syscall().word(),
                "x7=SyscallId::ServiceRegister's syscall word",
            ),
        ],
    );
    // Verify 5th parameter in IPC buffer overflow slot
    assert_eq!(
        buf.get_mr(4).unwrap(),
        1,
        "IPC buffer[4]=requiresGrant(true)"
    );
    assert_eq!(buf.caps_or_badges[0], 1201, "extra cap 0 = the endpoint");
}

/// RUST-XVAL-013: Service revoke register layout.
#[test]
fn xval_013_service_revoke() {
    // The revoke reads no message register: the kernel removes the
    // registration the endpoint, extra capability 0, records.
    let req = SyscallRequest {
        cap_addr: CPtr::from(1300u64),
        msg_info: MessageInfo::new(0, 1, 0).unwrap(),
        msg_regs: [0; 4],
        syscall_id: SyscallId::ServiceRevoke,
        reply_cap: CPtr::NULL,
    };
    verify_regs(
        &req,
        &[
            (0, 1300, "x0=CPtr(service registry)"),
            (
                1,
                (1 << 7) | (58 << 12),
                "x1=MessageInfo(one extra cap, label 58)",
            ),
            (
                7,
                SyscallId::ServiceRevoke.syscall().word(),
                "x7=SyscallId::ServiceRevoke's syscall word",
            ),
        ],
    );
}

/// RUST-XVAL-014: Service query register layout.
#[test]
fn xval_014_service_query() {
    let req = SyscallRequest {
        cap_addr: CPtr::from(1400u64),
        msg_info: MessageInfo::new(0, 1, 0).unwrap(),
        msg_regs: [0; 4],
        syscall_id: SyscallId::ServiceQuery,
        reply_cap: CPtr::NULL,
    };
    verify_regs(
        &req,
        &[
            (0, 1400, "x0=CPtr(service registry)"),
            (
                1,
                (1 << 7) | (59 << 12),
                "x1=MessageInfo(one extra cap, label 59)",
            ),
            (
                7,
                SyscallId::ServiceQuery.syscall().word(),
                "x7=SyscallId::ServiceQuery's syscall word",
            ),
        ],
    );
}

// ============================================================================
// Notification syscalls (RUST-XVAL-015 through RUST-XVAL-016)
// ============================================================================

/// RUST-XVAL-015: Notification signal register layout.
///
/// seL4's `seL4_Signal`: the notification capability in x0 and an empty
/// message.  The badge is not an operand — the kernel ORs in the badge minted
/// into the capability (Lean `Capability.signalBadge`) and reads no message
/// register — so the request carries none.
#[test]
fn xval_015_notification_signal() {
    let req = SyscallRequest {
        cap_addr: CPtr::from(500u64),
        msg_info: MessageInfo::new(0, 0, 0).unwrap(),
        msg_regs: [0, 0, 0, 0],
        syscall_id: SyscallId::NotificationSignal,
        reply_cap: CPtr::NULL,
    };
    let regs = encode_syscall(&req).unwrap();
    assert_eq!(regs[0], 500, "x0=CPtr(notification)");
    assert_eq!(regs[1], 0, "x1=MessageInfo(empty)");
    assert_eq!(regs[2], 0, "x2=msg_regs[0] carries no badge");
    assert_eq!(regs[3], 0, "x3=msg_regs[1] must be zero");
    assert_eq!(regs[4], 0, "x4=msg_regs[2] must be zero");
    assert_eq!(regs[5], 0, "x5=msg_regs[3] must be zero");
    assert_eq!(
        regs[7],
        SyscallId::NotificationSignal.syscall().word(),
        "x7=SyscallId::NotificationSignal's syscall word"
    );
}

/// RUST-XVAL-016: Notification wait register layout.
///
/// WS-RA: the badge is returned in **x0** (the seL4 convention), with the
/// returned MessageInfo — success label 0 — in x1.
/// Lean: `notificationWait` staging via `returnFrameOfBadge` (RA.B.5).
#[test]
fn xval_016_notification_wait() {
    let req = SyscallRequest {
        cap_addr: CPtr::from(600u64),
        msg_info: MessageInfo::new(0, 0, 0).unwrap(),
        msg_regs: [0; 4],
        syscall_id: SyscallId::NotificationWait,
        reply_cap: CPtr::NULL,
    };
    let regs = encode_syscall(&req).unwrap();
    assert_eq!(regs[0], 600, "x0=CPtr(notification)");
    assert_eq!(
        regs[7],
        SyscallId::NotificationWait.syscall().word(),
        "x7=SyscallId::NotificationWait's syscall word"
    );

    // Simulate kernel response (WS-RA): badge = 0xBEEF in x0, success
    // label (0) in x1 — the seL4 convention this workstream adopted.
    let response_regs: [u64; 7] = [0xBEEF, 0, 0, 0, 0, 0, 0];
    let resp = decode_response(response_regs).unwrap();
    assert_eq!(resp.badge(), Badge::from(0xBEEFu64), "Badge from x0");
}

// ============================================================================
// IPC buffer overflow tests (RUST-XVAL-017 through RUST-XVAL-019)
// ============================================================================

/// RUST-XVAL-017: IPC buffer set/get roundtrip for all overflow slots.
#[test]
fn xval_017_ipc_buffer_overflow_roundtrip() {
    let mut buf = IpcBuffer::new();
    // Write to first and last overflow slots
    buf.set_mr(4, 0xAAAA).unwrap();
    buf.set_mr(119, 0xBBBB).unwrap();
    assert_eq!(buf.get_mr(4).unwrap(), 0xAAAA);
    assert_eq!(buf.get_mr(119).unwrap(), 0xBBBB);
    // AK4-F (R-ABI-M04): Inline indices now return `Err(InvalidArgument)`
    // for symmetry with `get_mr`. Legacy `Ok(false)` semantics available
    // via `set_mr_overflow`.
    assert_eq!(
        buf.set_mr(0, 42),
        Err(sele4n_types::KernelError::InvalidArgument)
    );
    assert_eq!(
        buf.set_mr(3, 42),
        Err(sele4n_types::KernelError::InvalidArgument)
    );
    assert_eq!(buf.set_mr_overflow(0, 42), Ok(()));
    assert_eq!(buf.set_mr_overflow(3, 42), Ok(()));
}

/// RUST-XVAL-018: IPC buffer bounds enforcement.
#[test]
fn xval_018_ipc_buffer_bounds() {
    let mut buf = IpcBuffer::new();
    assert!(buf.set_mr(120, 1).is_err());
    assert!(buf.set_mr(usize::MAX, 1).is_err());
    assert!(buf.get_mr(120).is_err());
}

/// RUST-XVAL-019: Service register with IPC buffer overflow verified.
#[test]
fn xval_019_service_register_ipc_buffer() {
    let args = service::ServiceRegisterArgs {
        interface_id: InterfaceId::from(10u64),
        method_count: 8,
        max_message_size: 512,
        max_response_size: 256,
        requires_grant: false,
    };
    let encoded = args.encode();
    let mut buf = IpcBuffer::new();
    // Simulate what service_register does: write 5th param to buffer
    buf.set_mr(4, encoded[4]).unwrap();
    // Verify: requiresGrant=false encodes as 0
    assert_eq!(
        buf.get_mr(4).unwrap(),
        0,
        "requiresGrant=false → 0 in IPC buffer"
    );

    // Now test with requires_grant=true
    let args_grant = service::ServiceRegisterArgs {
        interface_id: InterfaceId::from(10u64),
        method_count: 8,
        max_message_size: 512,
        max_response_size: 256,
        requires_grant: true,
    };
    let encoded_grant = args_grant.encode();
    buf.set_mr(4, encoded_grant[4]).unwrap();
    assert_eq!(
        buf.get_mr(4).unwrap(),
        1,
        "requiresGrant=true → 1 in IPC buffer"
    );
}

// ============================================================================
// Cross-cutting ABI property tests
// ============================================================================

/// Verify MessageInfo encode/decode roundtrip for all valid bound combinations.
/// Label values across seL4's 52-bit field, its widest included.
#[test]
fn message_info_exhaustive_bounds() {
    for len in [0u8, 1, 60, 119, 120] {
        for caps in [0u8, 1, 2, 3] {
            for label in [0u64, 1, 0xFFFF, 0xFFFFF, (1 << 52) - 1] {
                let mi = MessageInfo::new(len, caps, label).unwrap();
                let decoded = MessageInfo::decode(mi.encode().unwrap()).unwrap();
                assert_eq!(
                    decoded, mi,
                    "Roundtrip failed for len={}, caps={}, label={}",
                    len, caps, label
                );
            }
        }
    }
}

/// Verify SyscallId roundtrip for all variants (D6: +D1/D2/D3 TCB ops;
/// WS-SM SM5.H.4: +TcbSetAffinity; SM6.B: +Tcb{Bind,Unbind}Notification;
/// PR #822 Phase H: +MintReplyCap; WS-SM SM7.D: +VSpaceUnifyInstruction;
/// WS-SM SM8.C.9: +Declassify; WS-SM SM9.A.6: +AuditRead/+AuditDrain;
/// PR #887 review: +TcbSetFaultHandler, retired at 34 by WS-SX SX6.5).
#[test]
fn syscall_id_exhaustive_roundtrip() {
    for i in live_syscall_numbers() {
        let sid = SyscallId::from_u64(i).expect("valid syscall id");
        assert_eq!(sid.to_u64(), i);
    }
    // WS-ZA ZA5.4 part 14: a retired number decodes to nothing, and so does
    // the first number past the encoding.
    for &r in SyscallId::RETIRED.iter() {
        assert!(SyscallId::from_u64(r).is_none());
    }
    assert!(SyscallId::from_u64(SyscallId::ENCODING_BOUND).is_none());
    assert_eq!(live_syscall_numbers().count(), SyscallId::COUNT);
}

/// The numbers a live syscall carries: every number below the encoding bound
/// except the retired ones (WS-ZA ZA5.4 part 14 retired 8, the in-place
/// retype, and never reassigns it).
fn live_syscall_numbers() -> impl Iterator<Item = u64> {
    (0..SyscallId::ENCODING_BOUND).filter(|n| !SyscallId::RETIRED.contains(n))
}

/// Verify KernelError roundtrip for every variant (0–60).
/// Discriminant 56 (the former DeclassificationDeniedAtReceiver) is retired.
#[test]
fn kernel_error_exhaustive_roundtrip() {
    // 61 discriminants (0–60), FailedLookup at 60.
    for i in 0..=60u32 {
        if KernelError::RETIRED.contains(&i) {
            assert!(KernelError::from_u32(i).is_none(), "retired {i} decoded");
            continue;
        }
        let err =
            KernelError::from_u32(i).unwrap_or_else(|| panic!("valid error for discriminant {i}"));
        assert_eq!(err as u32, i);
    }
    assert!(KernelError::from_u32(61).is_none());
}

/// Verify TypeTag roundtrip for all 10 variants (0–9, including SchedContext,
/// Reply and — WS-BP BP7.1 — Frame and PageTable).
#[test]
fn type_tag_exhaustive_roundtrip() {
    for i in 0..=9u64 {
        let tag = TypeTag::from_u64(i).expect("valid type tag");
        assert_eq!(tag.to_u64(), i);
    }
    assert!(TypeTag::from_u64(10).is_err());
}

/// Verify all CSpace arg structures roundtrip.
#[test]
fn cspace_args_roundtrip_all() {
    let mint = cspace::CSpaceMintArgs {
        copy: cspace::CSpaceCopyArgs {
            slots: cspace::CNodeOpArgs {
                dest_index: CPtr::from(2u64),
                dest_depth: 64,
                src_index: CPtr::from(1u64),
                src_depth: 64,
            },
            rights: AccessRights::try_from(0x1Fu8).unwrap(),
        },
        badge: Badge::from(0xDEADu64),
    };
    assert_eq!(
        cspace::CSpaceMintArgs::decode(&mint.encode()).unwrap(),
        mint
    );

    let copy = cspace::CSpaceCopyArgs {
        slots: cspace::CNodeOpArgs {
            dest_index: CPtr::from(4u64),
            dest_depth: 64,
            src_index: CPtr::from(3u64),
            src_depth: 64,
        },
        rights: AccessRights::ALL,
    };
    assert_eq!(
        cspace::CSpaceCopyArgs::decode(&copy.encode()).unwrap(),
        copy
    );

    let mv = cspace::CSpaceMoveArgs {
        dest_index: CPtr::from(6u64),
        dest_depth: 1,
        src_index: CPtr::from(5u64),
        src_depth: 2,
    };
    assert_eq!(cspace::CSpaceMoveArgs::decode(&mv.encode()).unwrap(), mv);

    let del = cspace::CSpaceDeleteArgs {
        target_slot: Slot::from(7u64),
    };
    assert_eq!(
        cspace::CSpaceDeleteArgs::decode(&del.encode()).unwrap(),
        del
    );
}

/// Verify W^X enforcement in PagePerms.
#[test]
fn page_perms_wx_enforcement() {
    // Safe combinations
    assert!(PagePerms::try_from(0x01u64).unwrap().is_wx_safe()); // R
    assert!(PagePerms::try_from(0x02u64).unwrap().is_wx_safe()); // W
    assert!(PagePerms::try_from(0x04u64).unwrap().is_wx_safe()); // X
    assert!(PagePerms::try_from(0x03u64).unwrap().is_wx_safe()); // RW
    assert!(PagePerms::try_from(0x05u64).unwrap().is_wx_safe()); // RX

    // Unsafe: W+X
    assert!(!PagePerms::try_from(0x06u64).unwrap().is_wx_safe()); // WX
    assert!(!PagePerms::try_from(0x07u64).unwrap().is_wx_safe()); // RWX
}

// ============================================================================
// T3 — Rust ABI Hardening conformance tests
// ============================================================================

/// V2-H/M-API-3: MessageInfo label 20-bit bound enforcement.
///
/// Verify that encode(decode(x)) == x for boundary values and that
/// encode returns error for labels >= 2^20.
#[test]
fn message_info_label_boundary_roundtrip() {
    use sele4n_abi::message_info::MAX_LABEL;

    // Boundary value: label = 0 (minimum)
    let mi_zero = MessageInfo::new(0, 0, 0).unwrap();
    let encoded = mi_zero.encode().unwrap();
    assert_eq!(MessageInfo::decode(encoded).unwrap(), mi_zero);

    // Boundary value: label = 2^52 - 1 (maximum valid)
    let mi_max = MessageInfo::new(0, 0, MAX_LABEL).unwrap();
    let encoded = mi_max.encode().unwrap();
    assert_eq!(MessageInfo::decode(encoded).unwrap(), mi_max);

    // Boundary value: label = 2^52 (first invalid — new() must reject)
    assert_eq!(
        MessageInfo::new(0, 0, 1u64 << 52),
        Err(KernelError::InvalidMessageInfo)
    );

    // Extreme: label = u64::MAX (new() must reject)
    assert_eq!(
        MessageInfo::new(0, 0, u64::MAX),
        Err(KernelError::InvalidMessageInfo)
    );
}

/// V2-H: MessageInfo::new rejects oversized labels (U3-B: struct literals no longer possible).
#[test]
fn encode_syscall_rejects_oversized_label() {
    // U3-B: With private fields, invalid MessageInfo can no longer be constructed.
    // We verify the rejection happens at new() instead.
    assert_eq!(
        MessageInfo::new(0, 0, 1u64 << 52),
        Err(KernelError::InvalidMessageInfo)
    );
}

/// T3-B: MessageInfo::new rejects oversized labels.
#[test]
fn message_info_new_rejects_oversized_label() {
    use sele4n_abi::message_info::MAX_LABEL;
    assert!(MessageInfo::new(0, 0, MAX_LABEL).is_ok());
    assert_eq!(
        MessageInfo::new(0, 0, MAX_LABEL + 1),
        Err(KernelError::InvalidMessageInfo)
    );
}

/// WS-SX SX6.3 (D6): every permission set reaches seL4's two words and back:
/// read and write are the rights word's `CanRead` and `CanWrite`, execute is
/// `ExecuteNever` clear and cacheable is `PageCacheable`.
#[test]
fn vspace_map_args_perms_words() {
    for perm_val in 0..=0x1Fu64 {
        let perms = PagePerms::try_from(perm_val).unwrap();
        let args = vspace::VSpaceMapArgs::from_perms(VAddr::from(0x1000u64), perms);
        assert_eq!(args.rights & 2 != 0, perms.contains(PagePerms::READ));
        assert_eq!(args.rights & 1 != 0, perms.contains(PagePerms::WRITE));
        assert_eq!(args.attr & 4 == 0, perms.contains(PagePerms::EXECUTE));
        assert_eq!(args.attr & 1 != 0, perms.contains(PagePerms::CACHEABLE));
        assert_eq!(vspace::VSpaceMapArgs::decode(&args.encode()).unwrap(), args);
    }
}

/// WS-SX SX6.3 (D6): the words are total, as seL4's `rightsFromWord` and
/// `vmAttributesFromWord` are; only a short message is refused.
#[test]
fn vspace_map_args_words_total() {
    assert!(vspace::VSpaceMapArgs::decode(&[0x1000, 0xFF, u64::MAX]).is_ok());
    assert_eq!(
        vspace::VSpaceMapArgs::decode(&[0x1000, 2]),
        Err(KernelError::InvalidMessageInfo)
    );
}

/// T3-F/M-NEW-11: ServiceRegisterArgs strict boolean conformance.
///
/// Verify that regs[4] = 0 → false, regs[4] = 1 → true, and values
/// 2, 0xFFFFFFFFFFFFFFFF are rejected.
#[test]
fn service_register_strict_bool() {
    let base = [7u64, 5, 256, 128];

    // regs[4] = 0 → false
    let mut regs = [base[0], base[1], base[2], base[3], 0];
    let args = service::ServiceRegisterArgs::decode(&regs).unwrap();
    assert!(!args.requires_grant, "regs[4]=0 must decode to false");

    // regs[4] = 1 → true
    regs[4] = 1;
    let args = service::ServiceRegisterArgs::decode(&regs).unwrap();
    assert!(args.requires_grant, "regs[4]=1 must decode to true");

    // regs[4] = 2 → rejected
    regs[4] = 2;
    assert_eq!(
        service::ServiceRegisterArgs::decode(&regs),
        Err(KernelError::InvalidMessageInfo),
        "regs[4]=2 must be rejected"
    );

    // regs[4] = 0xFFFFFFFFFFFFFFFF → rejected
    regs[4] = u64::MAX;
    assert_eq!(
        service::ServiceRegisterArgs::decode(&regs),
        Err(KernelError::InvalidMessageInfo),
        "regs[4]=u64::MAX must be rejected"
    );
}

/// T3-F: ServiceRegisterArgs roundtrip with strict bool.
#[test]
fn service_register_roundtrip_strict() {
    let args_true = service::ServiceRegisterArgs {
        interface_id: InterfaceId::from(7u64),
        method_count: 5,
        max_message_size: 256,
        max_response_size: 128,
        requires_grant: true,
    };
    assert_eq!(
        service::ServiceRegisterArgs::decode(&args_true.encode()).unwrap(),
        args_true
    );

    let args_false = service::ServiceRegisterArgs {
        interface_id: InterfaceId::from(7u64),
        method_count: 5,
        max_message_size: 256,
        max_response_size: 128,
        requires_grant: false,
    };
    assert_eq!(
        service::ServiceRegisterArgs::decode(&args_false.encode()).unwrap(),
        args_false
    );
}

// ============================================================================
// U3 — Rust ABI Hardening conformance tests
// ============================================================================

/// U3-B: Verify MessageInfo private fields enforce validated construction.
///
/// After U3-B, the only way to create MessageInfo is through `new()` or
/// `decode()`, both of which validate bounds. This test verifies the
/// accessor methods return the values passed to `new()`.
#[test]
fn message_info_private_fields_accessors() {
    let mi = MessageInfo::new(42, 2, 0x1234).unwrap();
    assert_eq!(mi.length(), 42);
    assert_eq!(mi.extra_caps(), 2);
    assert_eq!(mi.label(), 0x1234);

    // Decoded values also accessible via accessors
    let decoded = MessageInfo::decode(mi.encode().unwrap()).unwrap();
    assert_eq!(decoded.length(), 42);
    assert_eq!(decoded.extra_caps(), 2);
    assert_eq!(decoded.label(), 0x1234);
}

/// U3-D/E: AccessRights TryFrom<u8> roundtrip conformance.
///
/// Valid values (0–31) succeed, invalid values (32–255) are rejected.
#[test]
fn access_rights_try_from_valid() {
    for v in 0..=0x1Fu8 {
        let rights = AccessRights::try_from(v).unwrap();
        assert_eq!(rights.raw(), v);
        // Roundtrip through u8
        let back: u8 = rights.into();
        assert_eq!(back, v);
    }
}

#[test]
fn access_rights_try_from_invalid() {
    for v in 0x20..=0xFFu8 {
        assert!(
            AccessRights::try_from(v).is_err(),
            "AccessRights::try_from({:#04x}) should fail (bits 5-7 set)",
            v
        );
    }
}

/// U3-D/E: AccessRights bitmask operations preserve validity.
#[test]
fn access_rights_ops_preserve_validity() {
    // Union of valid rights stays valid
    let rw = AccessRights::READ | AccessRights::WRITE;
    assert!(rw.raw() <= 0x1F);
    // Intersection stays valid
    let r = rw & AccessRights::READ;
    assert!(r.raw() <= 0x1F);
    assert!(r.contains(AccessRight::Read));
    assert!(!r.contains(AccessRight::Write));
}

/// U3-F: KernelError has #[non_exhaustive] — external matches require wildcard.
///
/// This test validates that `from_u32` still works for all known variants
/// and that unknown discriminants return None (forward-compatible).
#[test]
fn kernel_error_non_exhaustive() {
    // 61 discriminants (0–60) roundtrip, FailedLookup at 60.
    for i in 0..=60u32 {
        if KernelError::RETIRED.contains(&i) {
            assert!(KernelError::from_u32(i).is_none());
            continue;
        }
        let e = KernelError::from_u32(i).unwrap();
        assert_eq!(e as u32, i);
    }
    // Future discriminants return None
    assert!(KernelError::from_u32(61).is_none());
    assert!(KernelError::from_u32(100).is_none());
    assert!(KernelError::from_u32(u32::MAX).is_none());
}

/// U3-G: RegisterFile safe bounds checking.
#[test]
fn register_file_bounds() {
    use sele4n_abi::RegisterFile;

    let mut rf = RegisterFile::new();
    // Valid indices (0-6) succeed
    for i in 0..7 {
        assert!(rf.set(i, i as u64 * 10).is_some());
    }
    for i in 0..7 {
        assert_eq!(rf.get(i), Some(i as u64 * 10));
    }
    // Out of bounds returns None (not panic)
    assert_eq!(rf.get(7), None);
    assert_eq!(rf.get(usize::MAX), None);
    assert_eq!(rf.set(7, 42), None);
}

/// U3-I: IpcBuffer is seL4's 128-word `seL4_IPCBuffer`, 8-byte aligned.
#[test]
fn ipc_buffer_layout() {
    assert_eq!(core::mem::size_of::<IpcBuffer>(), 1024);
    assert_eq!(core::mem::align_of::<IpcBuffer>(), 8);
}

// ============================================================================
// V1 — Rust ABI Hardening conformance tests (Phase V1, WS-V)
// ============================================================================

/// V1-A (H-RS-1), relocated by WS-RA RA.C.7: the fail-closed width guard
/// moved with the status channel.  x0 is a full-width VALUE now (any u64
/// is a success value, never a truncation hazard); the register that must
/// not silently truncate is x1, and `MessageInfo::decode` rejects any
/// word whose length or extraCaps exceed their bounds; the label is the
/// whole word above bit 12 (seL4's 52 bits), so no label bit is dropped.
#[test]
fn decode_response_u64_overflow() {
    use sele4n_abi::decode_response;

    // A huge x0 is a legitimate full-width value under the new convention.
    let regs = [0x1_0000_0000u64, 0, 0, 0, 0, 0, 0];
    assert_eq!(decode_response(regs).unwrap().value(), 0x1_0000_0000u64);

    // A huge x1 is an undecodable MessageInfo — fail-closed, never a
    // truncated wrong error.
    let regs = [0, u64::MAX, 0, 0, 0, 0, 0];
    assert_eq!(decode_response(regs), Err(KernelError::InvalidMessageInfo));

    // The label is the whole word above bit 12 (seL4's 52 bits): bit 32 is
    // a label bit, read as a delivered label, not truncated to label 0.
    let regs = [0, 1u64 << 32, 0, 0, 0, 0, 0];
    assert_eq!(
        decode_response(regs).map(|r| r.msg_info().label()),
        Ok(1u64 << 20)
    );
}

/// AF6-A + WS-SM SM8.C.9: Unrecognized kernel error codes (≥55 after SM8.C.9
/// added AuditLogCapacityExceeded at 54; SM5.B.4 previously added
/// ThreadOnDifferentCore at 53) map to UnknownKernelError.
#[test]
fn unknown_kernel_error_fallback() {
    use sele4n_abi::decode_response;

    // WS-RA / WS-RR RR4 (ABI v3): errors ride the x1 label in the top of
    // the 20-bit range — label ERROR_LABEL_BASE + d names discriminant d.
    // Discriminant 61 — first unrecognized after FailedLookup (60).
    let base = sele4n_types::ERROR_LABEL_BASE;
    let regs = [0, (base + 61) << 12, 0, 0, 0, 0, 0];
    assert_eq!(decode_response(regs), Err(KernelError::UnknownKernelError));

    // Discriminant 100 — arbitrary unrecognized code
    let regs = [0, (base + 100) << 12, 0, 0, 0, 0, 0];
    assert_eq!(decode_response(regs), Err(KernelError::UnknownKernelError));

    // Discriminant 254 — just below the top of the range
    let regs = [0, (base + 254) << 12, 0, 0, 0, 0, 0];
    assert_eq!(decode_response(regs), Err(KernelError::UnknownKernelError));

    // Discriminant 255 — `MAX_LABEL`, the last label of the status range —
    // resolves to UnknownKernelError directly: no error has it.
    let regs = [0, (base + 255) << 12, 0, 0, 0, 0, 0];
    assert_eq!(base + 255, sele4n_abi::message_info::MAX_LABEL);
    assert_eq!(decode_response(regs), Err(KernelError::UnknownKernelError));

    // …while the same discriminant values BELOW the base are deliveries,
    // not errors: under v2's offset scheme labels 58, 101 and 255 were all
    // `UnknownKernelError`, and a fault handler's tag-6 message was
    // discriminant 5.
    for label in [58u64, 101, 255, 6, 1] {
        let resp = decode_response([0, label << 12, 0, 0, 0, 0, 0])
            .unwrap_or_else(|e| panic!("label {label} must be a delivery, got {e:?}"));
        assert_eq!(resp.msg_info().label(), label);
    }
}

/// R5.E (DEEP-SCH-04): Discriminant 52 round-trips to MissingSchedContext
/// (ABI v3: as label ERROR_LABEL_BASE + 52 on x1).
#[test]
fn missing_sched_context_decode() {
    use sele4n_abi::decode_response;

    let regs = [
        0,
        (sele4n_types::ERROR_LABEL_BASE + 52) << 12,
        0,
        0,
        0,
        0,
        0,
    ];
    assert_eq!(decode_response(regs), Err(KernelError::MissingSchedContext));
}

/// WS-SM SM5.B.4: Discriminant 53 round-trips to ThreadOnDifferentCore
/// (ABI v3: as label ERROR_LABEL_BASE + 53 on x1).
#[test]
fn thread_on_different_core_decode() {
    use sele4n_abi::decode_response;

    let regs = [
        0,
        (sele4n_types::ERROR_LABEL_BASE + 53) << 12,
        0,
        0,
        0,
        0,
        0,
    ];
    assert_eq!(
        decode_response(regs),
        Err(KernelError::ThreadOnDifferentCore)
    );
}

/// V1-C (M-RS-1): the carve's arguments reject invalid type tags at decode
/// (WS-ZA ZA5.4 part 14: the in-place retype's arguments are retired).
#[test]
fn untyped_retype_invalid_type_tag() {
    // Type tag 10 (first invalid, after PageTable = 9 — WS-BP BP7.1)
    assert_eq!(
        lifecycle::UntypedRetypeArgs::decode(&[10, 0, 0, 0, 0, 1]),
        Err(KernelError::InvalidTypeTag)
    );
    // A full byte
    assert_eq!(
        lifecycle::UntypedRetypeArgs::decode(&[0xFF, 0, 0, 0, 0, 1]),
        Err(KernelError::InvalidTypeTag)
    );
    // Every valid tag decodes
    for i in 0..=9u64 {
        assert!(lifecycle::UntypedRetypeArgs::decode(&[i, 0, 0, 0, 0, 1]).is_ok());
    }
}

/// V1-E (M-RS-3): IpcBuffer.get_mr returns InvalidArgument for inline indices.
#[test]
fn ipc_buffer_inline_error_variant() {
    let buf = IpcBuffer::new();
    for i in 0..4 {
        assert_eq!(buf.get_mr(i), Err(KernelError::InvalidArgument));
    }
}

/// CSpaceMintArgs decode refuses no rights word: seL4's `rightsFromWord`
/// reads the low bits and ignores the rest, and the kernel masks with them.
/// Only a message shorter than six words is refused.
#[test]
fn cspace_mint_rights_word_never_refused() {
    let wide = cspace::CSpaceMintArgs::decode(&[1, 2, 3, 4, u64::MAX, 42]).unwrap();
    assert_eq!(wide.copy.rights, AccessRights::ALL);
    let high = cspace::CSpaceMintArgs::decode(&[1, 2, 3, 4, 1 << 21, 42]).unwrap();
    assert_eq!(high.copy.rights, AccessRights::EMPTY);
    assert_eq!(
        cspace::CSpaceMintArgs::decode(&[1, 2, 3, 4, 5]),
        Err(KernelError::InvalidMessageInfo)
    );
}

/// V1-G (M-RS-5): PagePerms checked_bitor rejects W^X violations.
#[test]
fn page_perms_checked_bitor_wx() {
    use sele4n_abi::args::PagePerms;

    // Safe combinations
    assert!(PagePerms::READ.checked_bitor(PagePerms::WRITE).is_ok());
    assert!(PagePerms::READ.checked_bitor(PagePerms::EXECUTE).is_ok());
    assert!(PagePerms::READ.checked_bitor(PagePerms::USER).is_ok());

    // W^X violation
    assert_eq!(
        PagePerms::WRITE.checked_bitor(PagePerms::EXECUTE),
        Err(KernelError::PolicyDenied)
    );

    // Transitive W^X violation
    let rw = PagePerms::READ.checked_bitor(PagePerms::WRITE).unwrap();
    assert_eq!(
        rw.checked_bitor(PagePerms::EXECUTE),
        Err(KernelError::PolicyDenied)
    );
}

/// V1-I (L-RS-2): ServiceRegisterArgs rejects out-of-bounds method_count/message_size.
#[test]
fn service_register_bounds() {
    use sele4n_abi::args::service::{MAX_METHOD_COUNT, MAX_SERVICE_MESSAGE_SIZE};

    // method_count too large
    assert_eq!(
        service::ServiceRegisterArgs::decode(&[1, MAX_METHOD_COUNT + 1, 64, 64, 0]),
        Err(KernelError::InvalidArgument)
    );

    // max_message_size too large
    assert_eq!(
        service::ServiceRegisterArgs::decode(&[1, 5, MAX_SERVICE_MESSAGE_SIZE + 1, 64, 0]),
        Err(KernelError::InvalidArgument)
    );

    // Boundary values accepted
    assert!(service::ServiceRegisterArgs::decode(&[
        1,
        MAX_METHOD_COUNT,
        MAX_SERVICE_MESSAGE_SIZE,
        MAX_SERVICE_MESSAGE_SIZE,
        1
    ])
    .is_ok());
}

/// V1-D (M-RS-2): MessageInfo::new_const is infallible for valid constants.
#[test]
fn message_info_new_const() {
    let mi = MessageInfo::new_const(0, 0, 0);
    assert_eq!(mi.length(), 0);
    assert_eq!(mi.extra_caps(), 0);
    assert_eq!(mi.label(), 0);

    let mi = MessageInfo::new_const(120, 3, 0xFFFF);
    assert_eq!(mi.length(), 120);
    assert_eq!(mi.extra_caps(), 3);
    assert_eq!(mi.label(), 0xFFFF);
}

/// V1-H (M-RS-7): Identifier validation methods.
#[test]
fn identifier_validation() {
    use sele4n_types::{DomainId, Priority, Slot};

    assert!(Slot::from(0u64).is_valid());
    assert!(!Slot::from(u32::MAX as u64 + 1).is_valid());

    assert!(DomainId::from(255u64).is_valid());
    assert!(!DomainId::from(256u64).is_valid());

    assert!(Priority::from(255u64).is_valid());
    assert!(!Priority::from(256u64).is_valid());
}

// ============================================================================
// W1 — Critical Rust ABI Fix conformance tests
// ============================================================================

/// W1-H / AA1 / AG3 / AL6 / AL1b / AN7-E / R5.E / WS-SM SM5.B: KernelError
/// variant count matches Lean (discriminants 0-60, FailedLookup the
/// last at 60).  Detects Lean-Rust enum divergence automatically.
#[test]
fn kernel_error_variant_count() {
    // One past the largest discriminant (Lean's `kernelErrorEncodingBound`).
    const KERNEL_ERROR_COUNT: u32 = 61;
    // All expected variants exist, and the retired discriminants (11, 24, 25, 35, 37, 56, 57) have none
    for i in 0..KERNEL_ERROR_COUNT {
        assert_eq!(
            KernelError::from_u32(i).is_some(),
            !KernelError::RETIRED.contains(&i),
            "KernelError variant presence wrong at discriminant {i}"
        );
    }
    // Next discriminant is out of range
    assert!(
        KernelError::from_u32(KERNEL_ERROR_COUNT).is_none(),
        "Unexpected KernelError variant at discriminant {KERNEL_ERROR_COUNT}"
    );
}

/// W1-H / AA1 / D6: SyscallId variant count matches Lean (34 variants, 0-33;
/// PR #822 Phase H added MintReplyCap at 28; WS-SM SM7.D added
/// VSpaceUnifyInstruction at 29; WS-SM SM8.C.9 added Declassify at 30; WS-SM
/// SM9.A.6 added AuditRead at 31 and AuditDrain at 32; WS-SM SM9.C.8 added
/// DeclassifySignal at 33; PR #887's review round added TcbSetFaultHandler at
/// 34; WS-RR RR8.16 added CspaceRevoke at 35; WS-BP BP7.1 added UntypedRetype at
/// 36, UntypedReset at 37 (retired at WS-SX SX7.1), TcbSetSpace at 38, and PageTableMap / PageTableUnmap
/// at 39 and 40; WS-ZA ZA4.3 added Yield at 41; WS-ZA ZA5.4 part 14 retired
/// LifecycleRetype at 8; WS-ZA ZA6.9 added SchedContextConsumed at 42; WS-ZA
/// ZA6.29 added SchedContextYieldTo at 43; WS-ZA ZA6.32 added IrqHandlerAck at
/// 44 and IrqControlGet, IrqHandlerSetNotification and IrqHandlerClear at 45 to
/// 47; WS-SX SX6.5 retired TcbSetFaultHandler at 34 and WS-SX SX7.1 the
/// untyped reset at 37; WS-SX SX8.3 added SchedContextUnbindObject at 48;
/// WS-SX SX53.2 part 3 added AsidPoolAssign at 49 and part 6
/// AsidControlMakePool at 50, leaving 48 variants under an encoding bound of
/// 51).
#[test]
fn syscall_id_variant_count() {
    const SYSCALL_COUNT: u64 = 48;
    assert_eq!(SyscallId::COUNT, SYSCALL_COUNT as usize);
    assert_eq!(SyscallId::ENCODING_BOUND, 51);
    for i in live_syscall_numbers() {
        assert!(
            SyscallId::from_u64(i).is_some(),
            "SyscallId variant missing at discriminant {i}"
        );
    }
    assert!(
        SyscallId::from_u64(SyscallId::ENCODING_BOUND).is_none(),
        "Unexpected SyscallId variant at discriminant {}",
        SyscallId::ENCODING_BOUND
    );
}

/// W1-H: Compile-time ABI constant assertions.
#[test]
fn abi_constants_match_lean() {
    use sele4n_abi::message_info::{MAX_EXTRA_CAPS, MAX_LABEL, MAX_MSG_LENGTH};
    assert_eq!(MAX_LABEL, (1 << 52) - 1, "MAX_LABEL must be 2^52 - 1");
    assert_eq!(MAX_MSG_LENGTH, 120, "MAX_MSG_LENGTH must be 120");
    assert_eq!(MAX_EXTRA_CAPS, 3, "MAX_EXTRA_CAPS must be 3");
}

/// W1-F-1: notification_signal encodes seL4_SysSend (WS-SX SX7)
/// with an empty message: the badge is the capability's, not an operand.
#[test]
fn notification_signal_encoding() {
    let req = SyscallRequest {
        cap_addr: CPtr::from(42u64),
        msg_info: MessageInfo::new(0, 0, 0).unwrap(),
        msg_regs: [0, 0, 0, 0],
        syscall_id: SyscallId::NotificationSignal,
        reply_cap: CPtr::NULL,
    };
    let regs = encode_syscall(&req).unwrap();
    assert_eq!(
        regs[7],
        Syscall::Send.word(),
        "x7=seL4_SysSend: a signal is Send on a notification"
    );
    assert_eq!(regs[1], 0, "x1=MessageInfo(empty)");
    assert_eq!(regs[2], 0, "x2=msg_regs[0] carries no badge");
}

/// W1-F-1: notification_wait encodes seL4_SysWait (WS-SX SX7).
#[test]
fn notification_wait_encoding() {
    let req = SyscallRequest {
        cap_addr: CPtr::from(99u64),
        msg_info: MessageInfo::new(0, 0, 0).unwrap(),
        msg_regs: [0; 4],
        syscall_id: SyscallId::NotificationWait,
        reply_cap: CPtr::NULL,
    };
    let regs = encode_syscall(&req).unwrap();
    assert_eq!(regs[7], Syscall::Wait.word(), "x7=seL4_SysWait");
}

/// W1-F-1: endpoint_reply_recv encodes seL4_SysReplyRecv and places the
/// server-supplied reply capability pointer in the reply register, x6
/// (seL4-MCS `replyRegister`).
#[test]
fn endpoint_reply_recv_encoding() {
    let reply_cap: u64 = 7;
    let req = SyscallRequest {
        cap_addr: CPtr::from(200u64),
        msg_info: MessageInfo::new(0, 0, 0).unwrap(),
        msg_regs: [0; 4],
        syscall_id: SyscallId::ReplyRecv,
        reply_cap: CPtr::from(reply_cap),
    };
    let regs = encode_syscall(&req).unwrap();
    assert_eq!(regs[7], Syscall::ReplyRecv.word(), "x7=seL4_SysReplyRecv");
    assert_eq!(regs[6], reply_cap, "x6 must carry the reply cap pointer");
    assert_eq!(&regs[2..6], &[0u64; 4], "no message word carries it");
}

/// W1-D: MmioUnaligned variant exists at discriminant 40.
#[test]
fn mmio_unaligned_variant() {
    let err = KernelError::from_u32(40).unwrap();
    assert_eq!(err, KernelError::MmioUnaligned);
    assert_eq!(err as u32, 40);
}

/// W1-E audit: endpoint_reply_recv's reply is the whole message: the reply
/// cap pointer rides x6, so MR[0..3] are the caller's data and
/// MessageInfo.length is the data's own length.
#[test]
fn endpoint_reply_recv_register_layout() {
    let reply_cap: u64 = 7;
    let data = [0xAAAAu64, 0xBBBB, 0xCCCC, 0xDDDD];
    let req = SyscallRequest {
        cap_addr: CPtr::from(200u64),
        msg_info: MessageInfo::new(4, 0, 0).unwrap(),
        msg_regs: data,
        syscall_id: SyscallId::ReplyRecv,
        reply_cap: CPtr::from(reply_cap),
    };
    let regs = encode_syscall(&req).unwrap();
    assert_eq!(&regs[2..6], &data, "x2-x5 = MR[0..3], the caller's data");
    assert_eq!(regs[6], reply_cap, "x6 = the reply cap pointer");
    assert_eq!(
        MessageInfo::decode(regs[1]).unwrap().length(),
        4,
        "the length is the data's"
    );
    assert_eq!(regs[7], Syscall::ReplyRecv.word(), "x7=seL4_SysReplyRecv");
}

// ============================================================================
// AA1 — Rust ABI Type Synchronization conformance tests
// ============================================================================

// --- AA1-B: SyscallId SchedContext variant conformance ---

/// AA1-B-1: SchedContextConfigure roundtrip (discriminant 17).
#[test]
fn sched_context_configure_discriminant() {
    let sid = SyscallId::from_u64(17).expect("SchedContextConfigure must exist");
    assert_eq!(sid, SyscallId::SchedContextConfigure);
    assert_eq!(sid.to_u64(), 17);
}

/// AA1-B-2: SchedContextBind roundtrip (discriminant 18).
#[test]
fn sched_context_bind_discriminant() {
    let sid = SyscallId::from_u64(18).expect("SchedContextBind must exist");
    assert_eq!(sid, SyscallId::SchedContextBind);
    assert_eq!(sid.to_u64(), 18);
}

/// AA1-B-3: SchedContextUnbind roundtrip (discriminant 19).
#[test]
fn sched_context_unbind_discriminant() {
    let sid = SyscallId::from_u64(19).expect("SchedContextUnbind must exist");
    assert_eq!(sid, SyscallId::SchedContextUnbind);
    assert_eq!(sid.to_u64(), 19);
}

/// AA1-B-4/D6: Boundary — discriminant 20 is now TcbSuspend (D1), not out of range.
/// SchedContext range ends at 19; D1/D2/D3 TCB ops occupy 20-24.
#[test]
fn sched_context_boundary() {
    // SchedContextUnbind is the last SchedContext variant (19)
    assert_eq!(
        SyscallId::from_u64(19).unwrap(),
        SyscallId::SchedContextUnbind
    );
    // 20 is now TcbSuspend (D1), not out of range
    assert_eq!(SyscallId::from_u64(20).unwrap(), SyscallId::TcbSuspend);
}

/// AA1-B-5: COUNT is 48 (WS-SX SX53.2 part 6 added AsidControlMakePool at 50,
/// after part 3 added AsidPoolAssign at 49,
/// after WS-SX SX8.3 added SchedContextUnbindObject at 48, after WS-ZA ZA6.32 added IrqHandlerAck at 44 and
/// IrqControlGet, IrqHandlerSetNotification and IrqHandlerClear at 45 to 47, after
/// WS-ZA ZA6.29 added SchedContextYieldTo at 43, after
/// WS-ZA ZA6.9 added SchedContextConsumed at 42, after
/// WS-ZA ZA5.4 part 14 retired LifecycleRetype at 8,
/// after WS-ZA ZA4.3 added Yield, on top of
/// WS-BP BP7.1's UntypedRetype,
/// UntypedReset, TcbSetSpace, PageTableMap and PageTableUnmap, on top of
/// WS-RR RR8.16's CspaceRevoke, on top of
/// PR #887's review round's TcbSetFaultHandler (retired by WS-SX SX6.5, whose
/// SetSpace installs the fault endpoint), WS-SM SM9.C.8's
/// DeclassifySignal, WS-SM SM9.A.6's AuditRead/AuditDrain, WS-SM SM8.C.9's
/// Declassify, WS-SM SM7.D's VSpaceUnifyInstruction and PR #822 Phase H's
/// MintReplyCap).
#[test]
fn syscall_count_updated() {
    assert_eq!(SyscallId::COUNT, 48);
}

/// AA1-B-6: SchedContext syscalls require Write access (API.lean:381-383).
#[test]
fn sched_context_required_rights() {
    use sele4n_types::rights::AccessRight;
    assert_eq!(
        SyscallId::SchedContextConfigure.required_right(),
        AccessRight::Write
    );
    assert_eq!(
        SyscallId::SchedContextBind.required_right(),
        AccessRight::Write
    );
    assert_eq!(
        SyscallId::SchedContextUnbind.required_right(),
        AccessRight::Write
    );
}

// --- AA1-F: SchedContext arg decode conformance ---

/// AA1-F-1: SchedContextConfigureArgs encode/decode roundtrip — seL4-MCS's
/// `SchedControl_ConfigureFlags` words (WS-SX SX6.4): budget, period, extra
/// refills, badge, flags; the context is extra capability 0, not a word.
#[test]
fn sched_context_configure_roundtrip() {
    use sele4n_abi::args::sched_context::SchedContextConfigureArgs;
    let args = SchedContextConfigureArgs {
        budget: 1000,
        period: 5000,
        extra_refills: 6,
        badge: (1u64 << 63) | 4,
        flags: 1,
    };
    let encoded = args.encode();
    assert_eq!(encoded, [1000, 5000, 6, (1u64 << 63) | 4, 1]);
    let decoded = SchedContextConfigureArgs::decode(&encoded).unwrap();
    assert_eq!(decoded, args);
}

/// AA1-F-3: SchedContextUnbindArgs encode/decode roundtrip.
#[test]
fn sched_context_unbind_roundtrip() {
    use sele4n_abi::args::sched_context::SchedContextUnbindArgs;
    assert_eq!(
        SchedContextUnbindArgs::decode(&[]).unwrap(),
        SchedContextUnbindArgs
    );
}

/// AA1-F-4: SchedContextConfigureArgs boundary — insufficient registers.
#[test]
fn sched_context_configure_insufficient_regs() {
    use sele4n_abi::args::sched_context::SchedContextConfigureArgs;
    assert_eq!(
        SchedContextConfigureArgs::decode(&[1, 2, 3, 4]),
        Err(KernelError::InvalidMessageInfo)
    );
}

/// AA1-F-5: SchedContextConfigureArgs — every word is carried verbatim: the
/// kernel range-checks the times and extra refills and stores the badge and
/// flags as given, so the ABI neither masks nor refuses a bit.
#[test]
fn sched_context_configure_words_verbatim() {
    use sele4n_abi::args::sched_context::SchedContextConfigureArgs;
    for regs in [[0u64; 5], [u64::MAX; 5], [1, 2, 3, 4, 5]] {
        let args = SchedContextConfigureArgs::decode(&regs).unwrap();
        assert_eq!(args.encode(), regs);
    }
}

// --- AA1-G: SchedContext TypeTag retype conformance ---

/// AA1-G-1: the carve of a TypeTag::SchedContext (discriminant 6), its size the
/// second word.
#[test]
fn untyped_retype_sched_context() {
    let args = lifecycle::UntypedRetypeArgs {
        new_type: TypeTag::SchedContext,
        size_bits: lifecycle::MIN_SCHED_CONTEXT_SIZE_BITS,
        node_index: CPtr::from(0u64),
        node_depth: 0,
        node_offset: 1,
        num_objects: 1,
    };
    let encoded = args.encode();
    assert_eq!(encoded[0], 6, "TypeTag::SchedContext must encode as 6");
    let decoded = lifecycle::UntypedRetypeArgs::decode(&encoded).unwrap();
    assert_eq!(decoded, args);
}

/// AA1-G-2 / WS-SM SM6.D / WS-BP BP7.1: TypeTag boundary — 10 is the first
/// invalid value (PageTable = 9).
#[test]
fn type_tag_boundary() {
    assert_eq!(TypeTag::from_u64(8), Ok(TypeTag::Frame));
    assert_eq!(TypeTag::from_u64(9), Ok(TypeTag::PageTable));
    assert_eq!(TypeTag::from_u64(10), Err(KernelError::InvalidTypeTag));
    assert_eq!(
        TypeTag::from_u64(u64::MAX),
        Err(KernelError::InvalidTypeTag)
    );
}

// --- AA1-H: IpcTimeout error handling conformance ---

/// AA1-H-1: KernelError::IpcTimeout roundtrip (discriminant 42).
#[test]
fn ipc_timeout_roundtrip() {
    let err = KernelError::from_u32(42).expect("IpcTimeout must exist at discriminant 42");
    assert_eq!(err, KernelError::IpcTimeout);
    assert_eq!(err as u32, 42);
}

/// AA1-H-2: KernelError::IpcTimeout is distinct from all other variants.
#[test]
fn ipc_timeout_distinct() {
    let timeout = KernelError::IpcTimeout;
    for i in (0..42u32).filter(|i| !KernelError::RETIRED.contains(i)) {
        let other = KernelError::from_u32(i).unwrap();
        assert_ne!(
            timeout, other,
            "IpcTimeout must be distinct from discriminant {i}"
        );
    }
}

/// AA1-H-3: KernelResult correctly wraps IpcTimeout.
#[test]
fn ipc_timeout_result() {
    let result: KernelResult<()> = Err(KernelError::IpcTimeout);
    assert!(result.is_err());
    // Compare the full Result via PartialEq rather than `.unwrap_err()`
    // — clippy `unnecessary_literal_unwrap` flags the literal-Err
    // unwrap as redundant, and the direct comparison is equally
    // expressive.
    assert_eq!(result, Err(KernelError::IpcTimeout));
}

/// AA1-H-4/AG3 + WS-AL AL1b + AN7-E + R5.E + WS-SM SM5.B + SM8.C.9: Boundary —
/// discriminant 55 is out of range (InvalidIrq at 48, InvalidObjectType at 49,
/// NullCapability at 50, PartialResolution at 51, MissingSchedContext at 52,
/// ThreadOnDifferentCore at 53, AuditLogCapacityExceeded at 54).
#[test]
fn error_boundary_after_invalid_irq() {
    assert!(KernelError::from_u32(48).is_some()); // InvalidIrq
    assert!(KernelError::from_u32(49).is_some()); // InvalidObjectType (AL6)
    assert!(KernelError::from_u32(50).is_some()); // NullCapability (AL1b)
    assert!(KernelError::from_u32(51).is_some()); // PartialResolution (AN7-E)
    assert!(KernelError::from_u32(52).is_some()); // MissingSchedContext (R5.E)
    assert!(KernelError::from_u32(53).is_some()); // ThreadOnDifferentCore (SM5.B)
    assert!(KernelError::from_u32(54).is_some()); // AuditLogCapacityExceeded (SM8.C.9)
    assert!(KernelError::from_u32(55).is_some()); // AuditFieldTooLarge (SM9.A.2)
    assert!(KernelError::from_u32(56).is_none()); // retired (DeclassificationDeniedAtReceiver)
    assert!(KernelError::from_u32(57).is_none()); // retired (WS-SX SX4, IpcCancelled)
    assert!(KernelError::from_u32(58).is_some()); // TruncatedMessage
    assert!(KernelError::from_u32(59).is_some()); // RangeError
    assert!(KernelError::from_u32(60).is_some()); // FailedLookup
    assert!(KernelError::from_u32(61).is_none());
}

// --- D6: TCB operation conformance ---

/// D6-D1: TcbSuspend roundtrip (discriminant 20).
#[test]
fn tcb_suspend_roundtrip() {
    let sid = SyscallId::from_u64(20).expect("TcbSuspend must exist");
    assert_eq!(sid, SyscallId::TcbSuspend);
    assert_eq!(sid.to_u64(), 20);
}

/// D6-D1: TcbResume roundtrip (discriminant 21).
#[test]
fn tcb_resume_roundtrip() {
    let sid = SyscallId::from_u64(21).expect("TcbResume must exist");
    assert_eq!(sid, SyscallId::TcbResume);
    assert_eq!(sid.to_u64(), 21);
}

/// D6-D1: TcbSetPriority roundtrip (discriminant 22).
#[test]
fn tcb_set_priority_roundtrip() {
    let sid = SyscallId::from_u64(22).expect("TcbSetPriority must exist");
    assert_eq!(sid, SyscallId::TcbSetPriority);
    assert_eq!(sid.to_u64(), 22);
}

/// D6-D1: TcbSetMCPriority roundtrip (discriminant 23).
#[test]
fn tcb_set_mcp_roundtrip() {
    let sid = SyscallId::from_u64(23).expect("TcbSetMCPriority must exist");
    assert_eq!(sid, SyscallId::TcbSetMCPriority);
    assert_eq!(sid.to_u64(), 23);
}

/// D6-D1: TcbSetIPCBuffer roundtrip (discriminant 24).
#[test]
fn tcb_set_ipc_buffer_roundtrip() {
    let sid = SyscallId::from_u64(24).expect("TcbSetIPCBuffer must exist");
    assert_eq!(sid, SyscallId::TcbSetIPCBuffer);
    assert_eq!(sid.to_u64(), 24);
}

/// WS-SM SM5.H.4: TcbSetAffinity roundtrip (discriminant 25).
#[test]
fn tcb_set_affinity_roundtrip() {
    let sid = SyscallId::from_u64(25).expect("TcbSetAffinity must exist");
    assert_eq!(sid, SyscallId::TcbSetAffinity);
    assert_eq!(sid.to_u64(), 25);
}

/// WS-SX SX6.5: discriminant 34 (the retired TcbSetFaultHandler) decodes to
/// nothing — seL4-MCS's TCB_SetSpace installs the fault endpoint.
#[test]
fn retired_tcb_set_fault_handler_number_decodes_to_nothing() {
    assert!(SyscallId::RETIRED.contains(&34));
    assert!(SyscallId::from_u64(34).is_none());
}

/// WS-RR RR8.16: CspaceRevoke roundtrip (discriminant 35).
#[test]
fn cspace_revoke_roundtrip() {
    use sele4n_types::rights::AccessRight;
    let sid = SyscallId::from_u64(35).expect("CspaceRevoke must exist");
    assert_eq!(sid, SyscallId::CspaceRevoke);
    assert_eq!(sid.to_u64(), 35);
    assert_eq!(sid.required_right(), AccessRight::Write);
}

/// WS-BP BP7.1: UntypedRetype roundtrip (discriminant 36) — the carve takes the
/// retype right, as `lifecycleRetypeAuthority` checks it kernel-side.
#[test]
fn untyped_retype_roundtrip() {
    use sele4n_types::rights::AccessRight;
    let sid = SyscallId::from_u64(36).expect("UntypedRetype must exist");
    assert_eq!(sid, SyscallId::UntypedRetype);
    assert_eq!(sid.to_u64(), 36);
    assert_eq!(sid.required_right(), AccessRight::Retype);
}

/// WS-BP BP7.1: TcbSetSpace roundtrip (discriminant 38) — setting a thread's
/// roots configures the thread, so it takes the write right on its TCB.
#[test]
fn tcb_set_space_roundtrip() {
    use sele4n_types::rights::AccessRight;
    let sid = SyscallId::from_u64(38).expect("TcbSetSpace must exist");
    assert_eq!(sid, SyscallId::TcbSetSpace);
    assert_eq!(sid.to_u64(), 38);
    assert_eq!(sid.required_right(), AccessRight::Write);
}

/// WS-BP BP7.1: PageTableMap / PageTableUnmap roundtrip (discriminants 39, 40)
/// — installing or removing a table changes the table, so each takes the write
/// right on the page-table capability.
#[test]
fn page_table_roundtrip() {
    use sele4n_types::rights::AccessRight;
    let map = SyscallId::from_u64(39).expect("PageTableMap must exist");
    assert_eq!(map, SyscallId::PageTableMap);
    assert_eq!(map.required_right(), AccessRight::Write);
    let unmap = SyscallId::from_u64(40).expect("PageTableUnmap must exist");
    assert_eq!(unmap, SyscallId::PageTableUnmap);
    assert_eq!(unmap.required_right(), AccessRight::Write);
}

/// WS-SM SM6.B: TcbBindNotification roundtrip (discriminant 26).
#[test]
fn tcb_bind_notification_roundtrip() {
    let sid = SyscallId::from_u64(26).expect("TcbBindNotification must exist");
    assert_eq!(sid, SyscallId::TcbBindNotification);
    assert_eq!(sid.to_u64(), 26);
}

/// WS-SM SM6.B: TcbUnbindNotification roundtrip (discriminant 27).
#[test]
fn tcb_unbind_notification_roundtrip() {
    let sid = SyscallId::from_u64(27).expect("TcbUnbindNotification must exist");
    assert_eq!(sid, SyscallId::TcbUnbindNotification);
    assert_eq!(sid.to_u64(), 27);
}

/// WS-SM SM6.D / PR #822 Phase H: MintReplyCap roundtrip (discriminant 28).
#[test]
fn mint_reply_cap_roundtrip() {
    let sid = SyscallId::from_u64(28).expect("MintReplyCap must exist");
    assert_eq!(sid, SyscallId::MintReplyCap);
    assert_eq!(sid.to_u64(), 28);
    // Deriving a reply cap requires grant authority on the source object cap
    // (matches API.lean `syscallRequiredRight .mintReplyCap = .grant`).
    assert_eq!(sid.required_right(), AccessRight::Grant);
}

/// WS-SM SM7.D: VSpaceUnifyInstruction roundtrip (discriminant 29).
///
/// seLe4n's `Page_Unify_Instruction`: publishes freshly written code by cleaning
/// the page's stores to the Point of Unification and dropping the corresponding
/// instruction lines across the shareability domain.  Requires the **write**
/// right — the least-privilege reading of seL4's frame-cap authority, since the
/// operation exists to publish the caller's *own* stores (matches API.lean
/// `syscallRequiredRight .vspaceUnifyInstruction = .write`).
#[test]
fn vspace_unify_instruction_roundtrip() {
    let sid = SyscallId::from_u64(29).expect("VSpaceUnifyInstruction must exist");
    assert_eq!(sid, SyscallId::VSpaceUnifyInstruction);
    assert_eq!(sid.to_u64(), 29);
    assert_eq!(sid.required_right(), AccessRight::Write);
}

/// WS-SM SM8.C.9: Declassify roundtrip (discriminant 30).
///
/// Authorize and audit a cross-domain downgrade.  Requires the **write** right:
/// recording a downgrade appends to the audit trail, matching API.lean
/// `syscallRequiredRight .declassify = .write` on the invoked audit-trail
/// capability.  It takes no inline argument registers — the target is extra
/// capability 0 (which needs `write` too: the flow runs subject -> object) and
/// both domains are resolved kernel-side.
#[test]
fn declassify_roundtrip() {
    let sid = SyscallId::from_u64(30).expect("Declassify must exist");
    assert_eq!(sid, SyscallId::Declassify);
    assert_eq!(sid.to_u64(), 30);
    assert_eq!(sid.required_right(), AccessRight::Write);
}

/// D6-D5: Boundary — discriminant 50 is out of range for SyscallId
/// (WS-BP BP7.1 added PageTableMap and PageTableUnmap, moving the boundary
/// from 39 to 41; WS-ZA ZA4.3 added Yield, moving it to 42; WS-ZA ZA6.9 added
/// SchedContextConsumed, moving it to 43; WS-ZA ZA6.29 added
/// SchedContextYieldTo, moving it to 44; WS-ZA ZA6.32 added IrqHandlerAck,
/// IrqControlGet, IrqHandlerSetNotification and IrqHandlerClear, moving it to
/// 48; WS-SX SX8.3 added SchedContextUnbindObject, moving it to 49; WS-SX
/// SX53.2 part 3 added AsidPoolAssign, moving it to 50, and part 6
/// AsidControlMakePool, moving it to 51).
#[test]
fn syscall_boundary() {
    assert!(SyscallId::from_u64(50).is_some()); // Last valid
    assert!(SyscallId::from_u64(51).is_none()); // First invalid
    assert!(SyscallId::from_u64(8).is_none()); // Retired (WS-ZA ZA5.4 part 14)
    assert!(SyscallId::from_u64(34).is_none()); // Retired (WS-SX SX6.5)
    assert!(SyscallId::from_u64(37).is_none()); // Retired (WS-SX SX7.1)
    assert_eq!(SyscallId::COUNT, 48);
}

/// WS-ZA ZA6.9: SchedContextConsumed roundtrip (discriminant 42).
/// `seL4_SchedContext_Consumed`: the scheduling-context capability with the
/// write right, no message registers; the consumed time returns in MR0.
#[test]
fn sched_context_consumed_roundtrip() {
    let sid = SyscallId::from_u64(42).expect("SchedContextConsumed must exist");
    assert_eq!(sid, SyscallId::SchedContextConsumed);
    assert_eq!(sid.to_u64(), 42);
    assert_eq!(sid.required_right(), AccessRight::Write);
}

/// WS-ZA ZA6.29: SchedContextYieldTo roundtrip (discriminant 43).
/// `seL4_SchedContext_YieldTo`: the scheduling-context capability with the
/// write right, no message registers; the consumed time returns in MR0.
#[test]
fn sched_context_yield_to_roundtrip() {
    let sid = SyscallId::from_u64(43).expect("SchedContextYieldTo must exist");
    assert_eq!(sid, SyscallId::SchedContextYieldTo);
    assert_eq!(sid.to_u64(), 43);
    assert_eq!(sid.required_right(), AccessRight::Write);
}

/// WS-SX SX8.3: SchedContextUnbindObject roundtrip (discriminant 48).
/// `seL4_SchedContext_UnbindObject`: the scheduling-context capability with
/// the write right, the thread or notification as extra capability 0, label
/// 36; returns nothing.
#[test]
fn sched_context_unbind_object_roundtrip() {
    let sid = SyscallId::from_u64(48).expect("SchedContextUnbindObject must exist");
    assert_eq!(sid, SyscallId::SchedContextUnbindObject);
    assert_eq!(sid.to_u64(), 48);
    assert_eq!(sid.required_right(), AccessRight::Write);
    assert_eq!(sid.label(), Some(36));
}

/// WS-SX SX53.2 part 3: AsidPoolAssign roundtrip (discriminant 49).
/// `seL4_ARM_ASIDPool_Assign`: the ASID-pool capability with the write right,
/// the VSpace root as extra capability 0, label 54; returns nothing.
#[test]
fn asid_pool_assign_roundtrip() {
    let sid = SyscallId::from_u64(49).expect("AsidPoolAssign must exist");
    assert_eq!(sid, SyscallId::AsidPoolAssign);
    assert_eq!(sid.to_u64(), 49);
    assert_eq!(sid.required_right(), AccessRight::Write);
    assert_eq!(sid.label(), Some(54));
}

/// WS-SX SX53.2 part 6: AsidControlMakePool roundtrip (discriminant 50).
/// `seL4_ARM_ASIDControl_MakePool`: the ASID-control capability with the write
/// right, the untyped as extra capability 0 and the CNode root as extra
/// capability 1, label 53; returns nothing.
#[test]
fn asid_control_make_pool_roundtrip() {
    let sid = SyscallId::from_u64(50).expect("AsidControlMakePool must exist");
    assert_eq!(sid, SyscallId::AsidControlMakePool);
    assert_eq!(sid.to_u64(), 50);
    assert_eq!(sid.required_right(), AccessRight::Write);
    assert_eq!(sid.label(), Some(53));
}

/// WS-ZA ZA6.32: IrqHandlerAck roundtrip (discriminant 44).
/// `seL4_IRQHandler_Ack`: the interrupt-handler capability with the write
/// right, no message registers; returns nothing.
#[test]
fn irq_handler_ack_roundtrip() {
    let sid = SyscallId::from_u64(44).expect("IrqHandlerAck must exist");
    assert_eq!(sid, SyscallId::IrqHandlerAck);
    assert_eq!(sid.to_u64(), 44);
    assert_eq!(sid.required_right(), AccessRight::Write);
}

/// WS-ZA ZA6.32: the interrupt-control and interrupt-handler invocations'
/// roundtrips (discriminants 45 to 47): `seL4_IRQControl_Get` on the
/// interrupt-control capability, `seL4_IRQHandler_SetNotification` and
/// `seL4_IRQHandler_Clear` on the handler capability, each with the write
/// right; none returns a value.
#[test]
fn irq_control_and_handler_roundtrips() {
    for (n, expected) in [
        (45, SyscallId::IrqControlGet),
        (46, SyscallId::IrqHandlerSetNotification),
        (47, SyscallId::IrqHandlerClear),
    ] {
        let sid = SyscallId::from_u64(n).expect("interrupt invocation must exist");
        assert_eq!(sid, expected);
        assert_eq!(sid.to_u64(), n);
        assert_eq!(sid.required_right(), AccessRight::Write);
    }
}

/// WS-ZA ZA4.3: Yield roundtrip (discriminant 41).  `seL4_Yield` under MCS:
/// invokes no capability and takes no message registers, so the wrapper
/// sends an empty message info.
#[test]
fn yield_roundtrip() {
    let sid = SyscallId::from_u64(41).expect("Yield must exist");
    assert_eq!(sid, SyscallId::Yield);
    assert_eq!(sid.to_u64(), 41);
}

/// WS-SM SM9.A.6: AuditRead roundtrip (discriminant 31).
///
/// Reads one word of the declassification audit trail through a view filtered
/// by the caller's own clearance.  Requires the **read** right — and, before
/// that, a capability whose *target* is the audit trail, which is the gate that
/// keeps the reader from being reachable by any thread holding any readable
/// capability (the v0.32.97 confused-deputy class).  Three inline argument
/// registers: opcode, view index, chunk index.
#[test]
fn audit_read_roundtrip() {
    let sid = SyscallId::from_u64(31).expect("AuditRead must exist");
    assert_eq!(sid, SyscallId::AuditRead);
    assert_eq!(sid.to_u64(), 31);
    assert_eq!(sid.required_right(), AccessRight::Read);
}

/// WS-SM SM9.A.6: AuditDrain roundtrip (discriminant 32).
///
/// Removes a prefix of the declassification audit trail, which is what makes
/// the fail-closed 256-entry capacity bound survivable.  Requires the **write**
/// right — a different right from the reader's, so a monitoring deployment can
/// mint a read-only audit capability that provably cannot drain — plus the
/// deployment's configured audit-monitor clearance, checked inside the kernel.
/// One inline argument register: the count of entries to remove.
#[test]
fn audit_drain_roundtrip() {
    let sid = SyscallId::from_u64(32).expect("AuditDrain must exist");
    assert_eq!(sid, SyscallId::AuditDrain);
    assert_eq!(sid.to_u64(), 32);
    assert_eq!(sid.required_right(), AccessRight::Write);
}

/// D6-D6: All TCB operations require Write access (API.lean:387-392).
#[test]
fn tcb_ops_require_write() {
    assert_eq!(SyscallId::TcbSuspend.required_right(), AccessRight::Write);
    assert_eq!(SyscallId::TcbResume.required_right(), AccessRight::Write);
    assert_eq!(
        SyscallId::TcbSetPriority.required_right(),
        AccessRight::Write
    );
    assert_eq!(
        SyscallId::TcbSetMCPriority.required_right(),
        AccessRight::Write
    );
    assert_eq!(
        SyscallId::TcbSetIPCBuffer.required_right(),
        AccessRight::Write
    );
    assert_eq!(
        SyscallId::TcbSetAffinity.required_right(),
        AccessRight::Write
    );
    assert_eq!(
        SyscallId::TcbBindNotification.required_right(),
        AccessRight::Write
    );
    assert_eq!(
        SyscallId::TcbUnbindNotification.required_right(),
        AccessRight::Write
    );
}

/// D6-D3: AlignmentError roundtrip (discriminant 43).
#[test]
fn alignment_error_roundtrip() {
    let err = KernelError::from_u32(43).expect("AlignmentError must exist");
    assert_eq!(err, KernelError::AlignmentError);
    assert_eq!(err as u32, 43);
}

/// D6-F: TCB arg decode conformance.
#[test]
fn tcb_args_roundtrip() {
    use sele4n_abi::args::tcb::*;

    // D1: Suspend/Resume — no arguments
    assert_eq!(SuspendArgs::decode(&[]).unwrap(), SuspendArgs);
    assert_eq!(ResumeArgs::decode(&[]).unwrap(), ResumeArgs);

    // D2: SetPriority/SetMCPriority — priority from MR[0]
    let prio = SetPriorityArgs { new_priority: 128 };
    assert_eq!(SetPriorityArgs::decode(&prio.encode()).unwrap(), prio);
    let mcp = SetMCPriorityArgs { new_mcp: 64 };
    assert_eq!(SetMCPriorityArgs::decode(&mcp.encode()).unwrap(), mcp);

    // D3: SetIPCBuffer — buffer address from MR[0]
    let buf = SetIPCBufferArgs { buffer_addr: 1024 };
    assert_eq!(SetIPCBufferArgs::decode(&buf.encode()).unwrap(), buf);
}

/// D6-F: TCB arg decode error paths.
#[test]
fn tcb_args_errors() {
    use sele4n_abi::args::tcb::*;

    // D2: Priority out of range — Lean returns .invalidArgument (discriminant 39)
    assert_eq!(
        SetPriorityArgs::decode(&[256]),
        Err(KernelError::InvalidArgument)
    );
    assert_eq!(
        SetMCPriorityArgs::decode(&[256]),
        Err(KernelError::InvalidArgument)
    );

    // D2: Insufficient registers
    assert_eq!(
        SetPriorityArgs::decode(&[]),
        Err(KernelError::InvalidMessageInfo)
    );
    assert_eq!(
        SetMCPriorityArgs::decode(&[]),
        Err(KernelError::InvalidMessageInfo)
    );

    // D3: an unaligned address decodes; the kernel refuses it with
    // AlignmentError after the frame capability (seL4's checkValidIPCBuffer).
    assert_eq!(SetIPCBufferArgs::decode(&[513]).unwrap().buffer_addr, 513);
    assert_eq!(
        SetIPCBufferArgs::decode(&[]),
        Err(KernelError::InvalidMessageInfo)
    );
}

/// D6-G: sele4n-sys TCB wrapper module exists and exports all 5 operations.
#[test]
fn sys_tcb_module_exports() {
    // Verify that the sele4n-sys crate re-exports the tcb module.
    // We can't invoke the actual syscalls (no kernel), but we verify the
    // function signatures exist by referencing them as fn pointers.
    let _suspend: fn(CPtr) -> KernelResult<SyscallResponse> = sele4n_sys::tcb::tcb_suspend;
    let _resume: fn(CPtr) -> KernelResult<SyscallResponse> = sele4n_sys::tcb::tcb_resume;
    let _set_prio: fn(CPtr, CPtr, u64, &mut IpcBuffer) -> KernelResult<SyscallResponse> =
        sele4n_sys::tcb::tcb_set_priority;
    let _set_mcp: fn(CPtr, CPtr, u64, &mut IpcBuffer) -> KernelResult<SyscallResponse> =
        sele4n_sys::tcb::tcb_set_mcp;
    let _set_buf: fn(CPtr, u64, CPtr, &mut IpcBuffer) -> KernelResult<SyscallResponse> =
        sele4n_sys::tcb::tcb_set_ipc_buffer;
}

// ============================================================================
// AG2 — Pre-Hardware Rust ABI Fixes conformance tests
// ============================================================================

// AG2-A-1..4 (domain range at the configure decode) retired by WS-SX SX6.4:
// seL4-MCS's configure carries no domain (a thread's domain is set by
// `seL4_DomainSet_Set`), so the configure words are carried verbatim
// (`sched_context_configure_words_verbatim`).

/// AG2-B: sele4n-sys SchedContext wrapper module exists and exports all 3 operations.
#[test]
fn sys_sched_context_module_exports() {
    // WS-ZA ZA6.4: the configure invokes a core's scheduling control and names
    // the context by its capability, two `CPtr`s ahead of the parameters.
    type ConfigureFn =
        fn(CPtr, CPtr, u64, u64, u64, u64, u64, &mut IpcBuffer) -> KernelResult<SyscallResponse>;
    let _configure: ConfigureFn = sele4n_sys::sched_context::sched_context_configure;
    // `v0.35.204`: `sched_context_bind` takes the TCB **capability** (`CPtr`),
    // matching the Lean `SchedContextBindArgs.tcbCPtr` operand; the typed
    // `ThreadId` it took until then was the raw operand the kernel no longer
    // binds through.  WS-SX SX6.4: the capability is extra capability 0, so
    // the wrapper takes the caller's IPC buffer.
    let _bind: fn(CPtr, CPtr, &mut IpcBuffer) -> KernelResult<SyscallResponse> =
        sele4n_sys::sched_context::sched_context_bind;
    let _unbind: fn(CPtr) -> KernelResult<SyscallResponse> =
        sele4n_sys::sched_context::sched_context_unbind;
}

// ============================================================================
// WS-RA: syscall return ABI conformance (RA.D.4 / RA.D.5)
// ============================================================================

/// WS-RA (plan §3.6): the ABI version pin — the canonical constant is the
/// frame convention.  Lean pins the same literal
/// (`Architecture.syscallAbiVersion_pinned`), the HAL mirrors it
/// (`svc_dispatch::SYSCALL_ABI_VERSION`, pinned by its own mirror test),
/// and a half-bumped tree fails whichever suite still reads the old value.
#[test]
fn syscall_abi_version_pinned() {
    assert_eq!(sele4n_types::SYSCALL_ABI_VERSION, 5);
}

/// WS-RR RR4 (ABI v3): the status-range base, pinned as a literal on the
/// userspace side — the Lean side pins the same value (`errorLabelBase_eq`)
/// and the HAL's hand-duplicated mirror is `const`-asserted against this
/// constant, so the three cannot drift apart silently.
#[test]
fn error_label_base_pinned() {
    assert_eq!(sele4n_types::ERROR_LABEL_BASE, 0xF_FFFF_FFFF_FF00);
    assert_eq!(
        sele4n_types::ERROR_LABEL_BASE + 255,
        sele4n_abi::message_info::MAX_LABEL
    );
}

/// WS-RA RA.D.4: the return shape of every syscall, mirrored per-variant
/// from Lean's total `Architecture.syscallReturnShape` — the same
/// hand-mirrored-enum idiom `SyscallId` conformance uses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ReturnShape {
    /// `x0 = 0`, no message.
    Unit,
    /// `x0` = full-width badge, no message registers.
    Badge,
    /// `x0` = a queried scalar word.
    Word,
    /// `x0` = badge, `x1` = MessageInfo, `x2`-`x5` = message registers.
    Message,
}

/// The mirror of `Architecture.syscallReturnShape` — total over the same
/// 41 variants (`SyscallId` here is `sele4n-types`', whose count pin is
/// `syscall_id_variant_count`).
///
/// **WS-RR RR7.17: no wildcard.**  This match had a `_ => ReturnShape::Unit`
/// arm, which is exactly the shape §3.4 refuses on the Lean side and for the
/// same reason: a wildcard makes a *new* syscall silently `Unit` here while
/// Lean's exhaustive match rejects the tree until the variant is classified.
/// The two would then disagree with nothing failing — a value-returning
/// syscall whose Rust wrapper is typed for a unit result.  Every variant is
/// listed, so rustc's exhaustiveness check plays the role Lean's totality
/// plays: adding a `SyscallId` variant stops this crate compiling until
/// someone decides what it returns.
///
/// Deliberately grouped by shape rather than by subsystem, so the value
/// surface — the nine arms that are not `Unit` — reads at a glance and a
/// misplacement is visible rather than buried in an alphabetical list.
fn syscall_return_shape(sid: SyscallId) -> ReturnShape {
    match sid {
        // --- Message: badge in x0, MessageInfo in x1, MR0-MR3 in x2-x5. ---
        // `Call` is `Message` because it classifies the frame its *reply*
        // delivers: a successful call leaves the caller `blockedOnReply`, so
        // the frame is staged by the reply and delivered at the context
        // restore, never composed at the call's own boundary.
        // WS-ZA ZA6.9: the Consumed invocation returns its reading in MR0 with
        // a one-register MessageInfo in x1; WS-ZA ZA6.29's yieldTo invocation
        // returns the consumed time the same way.
        SyscallId::Receive
        | SyscallId::Call
        | SyscallId::ReplyRecv
        | SyscallId::SchedContextConsumed
        | SyscallId::SchedContextYieldTo => ReturnShape::Message,

        // --- Badge: a full-width badge the *sender* chose. ---
        SyscallId::NotificationWait => ReturnShape::Badge,

        // --- Word: a scalar the *kernel* computed. ---
        // WS-SM SM9.A.10: the two audit accessors join `ServiceQuery` as
        // `Word` — a scalar the kernel computed, not a badge a sender chose,
        // and the Rust wrapper layer types the two differently.
        SyscallId::ServiceQuery | SyscallId::AuditRead | SyscallId::AuditDrain => ReturnShape::Word,

        // --- Unit: x0 = 0, no message.  Everything else, spelled out. ---
        SyscallId::Send
        | SyscallId::Reply
        | SyscallId::CSpaceMint
        | SyscallId::CSpaceCopy
        | SyscallId::CSpaceMove
        | SyscallId::CSpaceDelete
        // WS-RR RR8.16: revocation returns nothing — like the delete it
        // generalises, its whole result is whether it succeeded.
        | SyscallId::CspaceRevoke
        // WS-BP BP7.1: a carve returns nothing — what it produced is the
        // capability it installed at the slot the caller named.
        | SyscallId::UntypedRetype
        // WS-BP BP7.1: a space change returns nothing.
        | SyscallId::TcbSetSpace
        // WS-BP BP7.1: installing or removing a page table returns nothing.
        | SyscallId::PageTableMap
        | SyscallId::PageTableUnmap
        // WS-ZA ZA4.3: a yield returns nothing.
        | SyscallId::Yield
        | SyscallId::VSpaceMap
        | SyscallId::VSpaceUnmap
        | SyscallId::ServiceRegister
        | SyscallId::ServiceRevoke
        | SyscallId::NotificationSignal
        | SyscallId::SchedContextConfigure
        | SyscallId::SchedContextBind
        | SyscallId::SchedContextUnbind
        | SyscallId::SchedContextUnbindObject
        // WS-SX SX53.2 part 3: an ASID assign returns nothing.
        | SyscallId::AsidPoolAssign
        // WS-SX SX53.2 part 6: a MakePool returns nothing.
        | SyscallId::AsidControlMakePool
        | SyscallId::TcbSuspend
        | SyscallId::TcbResume
        | SyscallId::TcbSetPriority
        | SyscallId::TcbSetMCPriority
        | SyscallId::TcbSetIPCBuffer
        | SyscallId::TcbSetAffinity
        | SyscallId::TcbBindNotification
        | SyscallId::TcbUnbindNotification
        | SyscallId::MintReplyCap
        | SyscallId::VSpaceUnifyInstruction
        | SyscallId::Declassify
        // WS-SM SM9.C.8: a declassifying signal returns nothing, exactly like
        // the ordinary signal it wraps — the badge it moves goes to the
        // *receiver*, not back to the signaller.
        | SyscallId::DeclassifySignal
        // WS-ZA ZA6.32: the acknowledge unmasks a line and returns nothing.
        | SyscallId::IrqHandlerAck
        // WS-ZA ZA6.32: the handler issue, bind and unbind return nothing.
        | SyscallId::IrqControlGet
        | SyscallId::IrqHandlerSetNotification
        | SyscallId::IrqHandlerClear => ReturnShape::Unit,
    }
}

/// **WS-RR RR7.17**: the mirror is total, and its totality is *checked* rather
/// than asserted by the absence of a wildcard.
///
/// A reader cannot tell from the source whether the arm list is exhaustive
/// because rustc accepted it or because a wildcard is hiding somewhere in the
/// 28-member `Unit` group; this drives every id in the count-pinned range
/// through the function, so a variant that reached the wrong arm — or a
/// `from_u64` that stopped resolving one — fails here.  The per-shape
/// partition is checked against the exact expected sets, so a variant that
/// moved between groups is a failure and not a silent reclassification.
#[test]
fn return_shape_mirror_is_total_and_partitions_the_surface() {
    let mut message = std::vec::Vec::new();
    let mut badge = std::vec::Vec::new();
    let mut word = std::vec::Vec::new();
    let mut unit_count = 0usize;
    for raw in live_syscall_numbers() {
        let sid = SyscallId::from_u64(raw).expect("count-pinned range");
        match syscall_return_shape(sid) {
            ReturnShape::Message => message.push(sid),
            ReturnShape::Badge => badge.push(sid),
            ReturnShape::Word => word.push(sid),
            ReturnShape::Unit => unit_count += 1,
        }
    }
    assert_eq!(
        message,
        [
            SyscallId::Receive,
            SyscallId::Call,
            SyscallId::ReplyRecv,
            SyscallId::SchedContextConsumed,
            SyscallId::SchedContextYieldTo
        ],
        "the message-shaped surface is the three rendezvous reads and the Consumed and yieldTo invocations"
    );
    assert_eq!(
        badge,
        [SyscallId::NotificationWait],
        "notification_wait is the only badge-shaped syscall"
    );
    assert_eq!(
        word,
        [
            SyscallId::ServiceQuery,
            SyscallId::AuditRead,
            SyscallId::AuditDrain
        ],
        "the word-shaped surface is the service query plus SM9.A's two audit reads"
    );
    // The complement, so the three sets above plus Unit account for every
    // variant: a new syscall cannot be absorbed without moving this number.
    assert_eq!(
        unit_count,
        SyscallId::COUNT - 9,
        "exactly nine syscalls are value-returning; the rest are Unit"
    );
}

/// **WS-RR RR7.17: the Lean⇄Rust cross-check the mirror lacked.**
///
/// Removing the wildcard above makes this side *total*; it does not make the
/// two sides *agree*.  Two independently maintained total functions can still
/// classify a syscall differently, and nothing would have caught it — which is
/// the actual finding, since a wrapper typed for the wrong shape is an ABI
/// break that compiles on both sides.
///
/// So both sides render the same `id → shape` table and compare against the
/// same bytes.  `tests/SyscallReturnAbiSuite.lean` writes its rendering of
/// `Architecture.syscallReturnShape` against this file; this test writes its
/// rendering of the mirror against it.  A reclassification on either side
/// fails on that side, and the diff names the id.
///
/// Keyed by the numeric id rather than by the constructor name because the two
/// languages spell the names differently (`notificationWait` /
/// `NotificationWait`) and the id is what actually crosses the ABI; the name
/// correspondence is pinned separately by the `xval_*` tests.
#[test]
fn return_shape_mirror_matches_the_lean_table() {
    const LEAN_TABLE: &str = include_str!("../../../tests/fixtures/syscall_return_shape.expected");
    let mut rendered = std::string::String::new();
    rendered.push_str("# syscall return shapes: <id> <shape> (Lean/Rust cross-check)\n");
    rendered.push_str(&std::format!("count {}\n", SyscallId::COUNT));
    for raw in live_syscall_numbers() {
        let sid = SyscallId::from_u64(raw).expect("count-pinned range");
        let shape = match syscall_return_shape(sid) {
            ReturnShape::Unit => "unit",
            ReturnShape::Badge => "badge",
            ReturnShape::Word => "word",
            ReturnShape::Message => "message",
        };
        rendered.push_str(&std::format!("{raw} {shape}\n"));
    }
    assert_eq!(
        rendered, LEAN_TABLE,
        "the Rust return-shape mirror disagrees with Lean's syscallReturnShape; \
         regenerate deliberately — the two are meant to be the same function"
    );
}

/// **WS-BP BP0.3**: the `MessageInfo` layout, the syscall register assignment
/// and the ABI's bounds, rendered
/// from *this* crate's encoder and constants and compared against the table
/// `tests/SyscallReturnAbiSuite.lean` emits from the Lean definitions
/// (`tests/fixtures/abi_layout.expected`).
///
/// The layout is measured rather than restated, on both sides by one rule:
/// decode each bit `2^j` alone; the field that comes back non-zero, holding
/// `2^(j - shift)` and re-encoding to the same word, owns the bit, and a bit
/// the decoder refuses is `reserved`.  So a shift or a width changed in either
/// encoder changes that side's rendering and fails here or in the Lean suite —
/// where the literal assertions this replaces (`MAX_LABEL == 1_048_575` and its
/// siblings) stayed green whatever Lean did.
#[test]
fn abi_layout_matches_the_lean_table() {
    const LEAN_TABLE: &str = include_str!("../../../tests/fixtures/abi_layout.expected");
    fn owner(j: u32) -> &'static str {
        let word = 1u64 << j;
        let Ok(mi) = MessageInfo::decode(word) else {
            return "reserved";
        };
        if mi.encode() != Ok(word) {
            return "inconsistent";
        }
        match (
            mi.length() != 0,
            mi.extra_caps() != 0,
            mi.caps_unwrapped() != 0,
            mi.label() != 0,
        ) {
            (true, false, false, false) => "length",
            (false, true, false, false) => "extraCaps",
            (false, false, true, false) => "capsUnwrapped",
            (false, false, false, true) => "label",
            _ => "inconsistent",
        }
    }
    let mut rendered = std::string::String::new();
    rendered.push_str("# ABI layout: MessageInfo fields and bounds (Lean/Rust cross-check)\n");
    for j in 0..64 {
        rendered.push_str(&std::format!("bit {j} {}\n", owner(j)));
    }
    for field in ["length", "extraCaps", "capsUnwrapped", "label"] {
        let bits: std::vec::Vec<u32> = (0..64).filter(|&j| owner(j) == field).collect();
        let line = match (bits.first(), bits.last()) {
            (Some(&lo), Some(&hi)) if bits.len() as u32 == hi - lo + 1 => {
                std::format!("field {field} shift {lo} width {}", bits.len())
            }
            (Some(_), Some(_)) => std::format!("field {field} noncontiguous"),
            _ => std::format!("field {field} absent"),
        };
        rendered.push_str(&line);
        rendered.push('\n');
    }
    // Which register carries each field, measured from the encoder: a request
    // whose fields are distinct sentinels is encoded, and each sentinel's array
    // position is mapped to the register `trap::raw_syscall` binds it to —
    // `inout("x0") regs[0]` .. `inout("x5") regs[5]`, `in("x6") regs[6]`,
    // `in("x7") regs[7]`.
    const ARRAY_TO_REGISTER: [u64; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
    let msg_info = MessageInfo::new(0, 0, 0x777).expect("a valid label");
    let request = SyscallRequest {
        cap_addr: CPtr::from(0xC0DE_0000u64),
        msg_info,
        msg_regs: [0xA000_0000, 0xA000_0001, 0xA000_0002, 0xA000_0003],
        // A send keeps the caller's label (an invocation's label is its
        // operation's), so every field is a distinct sentinel.
        syscall_id: SyscallId::Send,
        reply_cap: CPtr::from(0xE600_0000u64),
    };
    let regs = encode_syscall(&request).expect("the request encodes");
    let register_of = |value: u64| -> u64 {
        let positions: std::vec::Vec<usize> =
            (0..regs.len()).filter(|&i| regs[i] == value).collect();
        assert_eq!(
            positions.len(),
            1,
            "sentinel {value:#x} must occupy one slot"
        );
        ARRAY_TO_REGISTER[positions[0]]
    };
    rendered.push_str(&std::format!(
        "register capPtr x{}\n",
        register_of(0xC0DE_0000)
    ));
    rendered.push_str(&std::format!(
        "register msgInfo x{}\n",
        register_of(msg_info.encode().expect("encodes"))
    ));
    for (i, sentinel) in request.msg_regs.iter().enumerate() {
        rendered.push_str(&std::format!(
            "register msgReg{i} x{}\n",
            register_of(*sentinel)
        ));
    }
    rendered.push_str(&std::format!(
        "register reply x{}\n",
        register_of(0xE600_0000)
    ));
    rendered.push_str(&std::format!(
        "register syscallNum x{}\n",
        register_of(Syscall::Send.word())
    ));
    rendered.push_str(&std::format!(
        "maxMessageRegisters {}\n",
        message_info::MAX_MSG_LENGTH
    ));
    rendered.push_str(&std::format!(
        "maxExtraCaps {}\n",
        message_info::MAX_EXTRA_CAPS
    ));
    rendered.push_str(&std::format!("maxLabel {}\n", message_info::MAX_LABEL));
    rendered.push_str(&std::format!("errorLabelBase {ERROR_LABEL_BASE}\n"));
    rendered.push_str(&std::format!("syscallAbiVersion {SYSCALL_ABI_VERSION}\n"));
    // The IPC buffer word that holds extra capability 0's address: a CNode
    // operation's source root, seL4's `excaprefs[0]`.
    rendered.push_str(&std::format!(
        "ipcBufferCapsOrBadgesBase {}\n",
        core::mem::offset_of!(IpcBuffer, caps_or_badges) / 8
    ));
    // A mint's six words in seL4's `decodeCNodeInvocation` order, measured
    // as the Lean side measures them: decode `[1, 2, 3, 4, 5, 6]` and name
    // the field each word lands in.
    match cspace::CSpaceMintArgs::decode(&[1, 2, 3, 4, 5, 6]) {
        Err(_) => rendered.push_str("cnodeMintWord refused\n"),
        Ok(a) => {
            for i in 0..6u64 {
                let v = i + 1;
                let owner = if a.copy.slots.dest_index.raw() == v {
                    "destIndex"
                } else if a.copy.slots.dest_depth == v {
                    "destDepth"
                } else if a.copy.slots.src_index.raw() == v {
                    "srcIndex"
                } else if a.copy.slots.src_depth == v {
                    "srcDepth"
                } else if u64::from(a.copy.rights.raw()) == v {
                    "rights"
                } else if a.badge.raw() == v {
                    "badge"
                } else {
                    "unread"
                };
                rendered.push_str(&std::format!("cnodeMintWord {i} {owner}\n"));
            }
        }
    }
    // The ASID operations' words, measured as the Lean side measures them:
    // how many words each call carries, then MakePool's two decoded from
    // `[1, 2]`, each named by the field it lands in.
    rendered.push_str(&std::format!(
        "asidPoolAssignWords {}\n",
        vspace::AsidPoolAssignArgs.encode().len()
    ));
    let make_pool = vspace::AsidControlMakePoolArgs {
        dest_index: CPtr::from(0u64),
        dest_depth: 0,
    };
    rendered.push_str(&std::format!(
        "asidControlMakePoolWords {}\n",
        make_pool.encode().len()
    ));
    match vspace::AsidControlMakePoolArgs::decode(&[1, 2]) {
        Err(_) => rendered.push_str("asidControlMakePoolWord refused\n"),
        Ok(a) => {
            for i in 0..2u64 {
                let v = i + 1;
                let owner = if a.dest_index.raw() == v {
                    "dstIndex"
                } else if a.dest_depth == v {
                    "dstDepth"
                } else {
                    "unread"
                };
                rendered.push_str(&std::format!("asidControlMakePoolWord {i} {owner}\n"));
            }
        }
    }
    // The error payload's message-register layout, measured as the Lean side
    // measures it: each shape is built with the sentinels `0xA1`, `0xA2`,
    // `0xA3` in its numeric fields, and MR `i` is owned by the field whose
    // sentinel it holds, by `wasSource` when it moves with that flag alone, and
    // is otherwise a constant (a lookup fault's type word).
    type Build = fn(bool, u64, u64, u64) -> SyscallError;
    let shapes: [(&str, &[&str], Build); 9] = [
        ("invalidCapability", &["capNumber"], |_, a, _, _| {
            SyscallError::InvalidCapability { cap_number: a }
        }),
        ("invalidArgument", &["argNumber"], |_, a, _, _| {
            SyscallError::InvalidArgument { arg_number: a }
        }),
        ("rangeError", &["rangeMin", "rangeMax"], |_, a, b, _| {
            SyscallError::RangeError { min: a, max: b }
        }),
        ("untypedRegionExhausted", &["memoryLeft"], |_, a, _, _| {
            SyscallError::UntypedRegionExhausted { memory_left: a }
        }),
        ("failedLookup.invalidRoot", &[], |ws, _, _, _| {
            SyscallError::FailedLookup {
                was_source: ws,
                fault: LookupFault::InvalidRoot,
            }
        }),
        (
            "failedLookup.missingCapability",
            &["bitsLeft"],
            |ws, a, _, _| SyscallError::FailedLookup {
                was_source: ws,
                fault: LookupFault::MissingCapability { bits_left: a },
            },
        ),
        (
            "failedLookup.depthMismatch",
            &["bitsLeft", "bitsFound"],
            |ws, a, b, _| SyscallError::FailedLookup {
                was_source: ws,
                fault: LookupFault::DepthMismatch {
                    bits_left: a,
                    bits_found: b,
                },
            },
        ),
        (
            "failedLookup.guardMismatch",
            &["bitsLeft", "guardFound", "bitsFound"],
            |ws, a, b, c| SyscallError::FailedLookup {
                was_source: ws,
                fault: LookupFault::GuardMismatch {
                    bits_left: a,
                    guard_found: b,
                    bits_found: c,
                },
            },
        ),
        ("illegalState", &[], |_, _, _, _| {
            SyscallError::Code(KernelError::IllegalState)
        }),
    ];
    for (name, fields, build) in shapes {
        let (words, len) = build(true, 0xA1, 0xA2, 0xA3).payload();
        let (other, _) = build(false, 0xA1, 0xA2, 0xA3).payload();
        rendered.push_str(&std::format!("errorPayload {name} length {len}"));
        for i in 0..len {
            let w = words[i];
            let owner = match [0xA1u64, 0xA2, 0xA3]
                .iter()
                .zip(fields.iter())
                .find(|(s, _)| **s == w)
            {
                Some((_, n)) => std::string::String::from(*n),
                None if w != other[i] => std::string::String::from("wasSource"),
                None => std::format!("const {w}"),
            };
            rendered.push_str(&std::format!(" mr{i} {owner}"));
        }
        rendered.push('\n');
    }
    assert_eq!(
        rendered, LEAN_TABLE,
        "the Rust MessageInfo layout or ABI bounds disagree with the Lean table; \
         the userspace encoder and the kernel decoder must be the same function"
    );
}

/// WS-RA RA.D.4: exactly nine syscalls are value-returning — the five the
/// plan §1.3 enumerates, WS-SM SM9.A's two audit accessors, WS-ZA ZA6.9's
/// Consumed invocation and WS-ZA ZA6.29's yieldTo invocation — pinned by
/// iteration over every variant, mirroring Lean's
/// `syscallReturnShape_value_returning`.
#[test]
fn return_shape_value_returning_surface() {
    let mut value_returning = std::vec::Vec::new();
    for raw in live_syscall_numbers() {
        let sid = SyscallId::from_u64(raw).expect("count-pinned range");
        if syscall_return_shape(sid) != ReturnShape::Unit {
            value_returning.push(sid);
        }
    }
    assert_eq!(
        value_returning,
        [
            SyscallId::Receive,
            SyscallId::Call,
            SyscallId::ServiceQuery,
            SyscallId::NotificationWait,
            SyscallId::ReplyRecv,
            SyscallId::AuditRead,
            SyscallId::AuditDrain,
            SyscallId::SchedContextConsumed,
            SyscallId::SchedContextYieldTo,
        ]
    );
}

/// WS-RA RA.D.4: the wrapper signatures agree with the shape table —
/// badge-shaped syscalls return `Badge`, the word-shaped query returns
/// the **typed** `ServiceId` its word carries (PR #866 round-2 review),
/// message-shaped wrappers return
/// `(Badge, SyscallResponse)`.  A wrapper whose signature drifts from
/// the table stops compiling here.
#[test]
fn return_shape_matches_wrapper_signatures() {
    let _wait: fn(CPtr) -> KernelResult<Badge> = sele4n_sys::ipc::notification_wait;
    let _query: fn(CPtr, CPtr, &mut IpcBuffer) -> KernelResult<sele4n_types::ServiceId> =
        sele4n_sys::service::service_query;
    let _receive: fn(CPtr) -> KernelResult<(Badge, SyscallResponse)> =
        sele4n_sys::ipc::endpoint_receive;
    // PR #866 round-3 review: the shape table classifies `.call` as
    // `.message`, so `endpoint_call` must carry the badge tuple like its
    // siblings — this pin was missing, and the contract could not reach
    // the one member someone forgot to list.  The receive-with-reply
    // variant joins for the same reason.
    let _call: fn(CPtr, &sele4n_sys::ipc::IpcMessage) -> KernelResult<(Badge, SyscallResponse)> =
        sele4n_sys::ipc::endpoint_call;
    let _receive_with_reply: fn(CPtr, CPtr) -> KernelResult<(Badge, SyscallResponse)> =
        sele4n_sys::ipc::endpoint_receive_with_reply;
    let _reply_recv: fn(
        CPtr,
        CPtr,
        &sele4n_sys::ipc::IpcMessage,
    ) -> KernelResult<(Badge, SyscallResponse)> = sele4n_sys::ipc::endpoint_reply_recv;
}

/// WS-RA RA.D.5: the response-side register layout, round-tripped — a
/// frame encoded under the Lean layout rules (`returnFrameOfMessage`'s
/// synthesis: badge → x0, `MessageInfo {length, extraCaps, 0}` → x1,
/// inline window → x2-x5) decodes through the real `decode_response` to
/// the same values, for each shape.
#[test]
fn return_frame_roundtrip_per_shape() {
    // Unit: the zero frame decodes as success with value 0.
    let unit = decode_response([0, 0, 0, 0, 0, 0, 0]).unwrap();
    assert_eq!(unit.value(), 0);
    assert_eq!(unit.msg_info().length(), 0);

    // Badge: full-width x0, empty MessageInfo.
    let badge_val = 0xFFFF_FFFF_FFFF_FFFFu64;
    let badge = decode_response([badge_val, 0, 0, 0, 0, 0, 0]).unwrap();
    assert_eq!(badge.badge(), Badge::from(badge_val));

    // Word: x0 carries the queried scalar.
    let word = decode_response([12345, 0, 0, 0, 0, 0, 0]).unwrap();
    assert_eq!(word.value(), 12345);

    // Message: badge + MessageInfo{length 3, extraCaps 1, label 0} + MRs.
    let mi = MessageInfo::new(3, 1, 0).unwrap();
    let x1 = mi.encode().unwrap();
    let msg = decode_response([7, x1, 100, 200, 300, 0, 0]).unwrap();
    assert_eq!(msg.badge(), Badge::from(7u64));
    assert_eq!(msg.msg_info().length(), 3);
    assert_eq!(msg.msg_info().extra_caps(), 1);
    assert_eq!(msg.msg_regs[..3], [100, 200, 300]);
}

/// Every `sele4n-sys` wrapper names its own syscall: each REAL wrapper is
/// driven through the host-capture mock trap and its encoded `x7` read back,
/// and the sweep records every syscall id it drove and asserts at the end
/// that all `SyscallId::COUNT` discriminants were hit, so the next syscall
/// cannot skip it silently.
///
/// It was the prefilter conformance sweep (WS-RA RA.D.1, rebuilt by the
/// PR #866 round-3 review), which also held each wrapper's length to the HAL's
/// argument-count table.  That table is retired: the kernel refuses a message
/// shorter than its invocation's arguments with `TruncatedMessage` after the
/// capability lookup, as seL4 does, and the QEMU exerciser drives each
/// truncated route.
///
/// Dynamic-length IPC wrappers (`endpoint_send` / `endpoint_call` /
/// `endpoint_reply` / `endpoint_reply_recv`) are driven at their minimum
/// payload (an empty message).
#[test]
fn wrappers_name_their_syscalls() {
    use core::cell::RefCell;
    use sele4n_abi::trap::host_capture;

    // The completeness tripwire: every discriminant the ABI defines must
    // be driven through a real wrapper at least once in this sweep.
    let covered: RefCell<[bool; SyscallId::ENCODING_BOUND as usize]> =
        RefCell::new([false; SyscallId::ENCODING_BOUND as usize]);

    // Sequential call-then-read pairs on one thread; the capture slots
    // are process-global, and no other test in this binary invokes a
    // wrapper (the xval tests encode requests without invoking).
    let assert_names = |name: &str, sid: SyscallId| {
        let regs = host_capture::last_request();
        assert_eq!(
            regs[7],
            sid.syscall().word(),
            "{name}: captured x7 must be the word of the wrapper's syscall"
        );
        let mi = MessageInfo::decode(regs[1])
            .unwrap_or_else(|_| panic!("{name}: wrapper x1 must decode as MessageInfo"));
        if let Some(label) = sid.label() {
            assert_eq!(
                mi.label(),
                label,
                "{name}: captured x1 must carry the operation's invocation label"
            );
        }
        covered.borrow_mut()[sid.to_u64() as usize] = true;
    };

    // The reply register the wrapper wrote (x6, seL4-MCS `replyRegister`).
    let assert_reply_register = |name: &str, expected: u64| {
        let regs = host_capture::last_request();
        assert_eq!(
            regs[6], expected,
            "{name}: captured x6 is its reply capability"
        );
    };

    // A signal's wrapper sends length 0 and leaves every message register
    // zero: no word of it can stand in for the capability's badge.
    let assert_no_badge_operand = |name: &str| {
        let regs = host_capture::last_request();
        let mi = MessageInfo::decode(regs[1])
            .unwrap_or_else(|_| panic!("{name}: wrapper x1 must decode as MessageInfo"));
        assert_eq!(mi.length(), 0, "{name}: a signal sends an empty message");
        assert_eq!(
            &regs[2..6],
            &[0u64; 4],
            "{name}: a signal carries no badge word"
        );
    };

    let cap = CPtr::from(1u64);
    let empty = sele4n_sys::ipc::IpcMessage::empty(0);
    let mut buf = IpcBuffer::default();

    let _ = sele4n_sys::ipc::endpoint_send(cap, &empty);
    assert_names("endpoint_send", SyscallId::Send);
    // A receive naming no reply capability is seL4's `Wait`, which reads no
    // reply register; one naming a reply capability is `Recv`, with it in x6.
    let _ = sele4n_sys::ipc::endpoint_receive(cap);
    assert_names("endpoint_receive", SyscallId::NotificationWait);
    assert_reply_register("endpoint_receive", 0);
    let reply = CPtr::from(0x5EEDu64);
    let _ = sele4n_sys::ipc::endpoint_receive_with_reply(cap, reply);
    assert_names("endpoint_receive_with_reply", SyscallId::Receive);
    assert_reply_register("endpoint_receive_with_reply", 0x5EED);
    let _ = sele4n_sys::ipc::endpoint_call(cap, &empty);
    assert_names("endpoint_call", SyscallId::Call);
    let _ = sele4n_sys::ipc::endpoint_reply(cap, &empty);
    assert_names("endpoint_reply", SyscallId::Reply);
    let _ = sele4n_sys::ipc::endpoint_reply_recv(cap, reply, &empty);
    assert_names("endpoint_reply_recv", SyscallId::ReplyRecv);
    assert_reply_register("endpoint_reply_recv", 0x5EED);
    let _ = sele4n_sys::ipc::notification_signal(cap);
    assert_names("notification_signal", SyscallId::NotificationSignal);
    // seL4's `seL4_Signal`: the real wrapper sends an empty message and no
    // badge word, since the kernel ORs in the capability's own badge.
    assert_no_badge_operand("notification_signal");
    let _ = sele4n_sys::ipc::notification_wait(cap);
    assert_names("notification_wait", SyscallId::NotificationWait);

    let slots = cspace::CNodeOpArgs {
        dest_index: CPtr::from(1u64),
        dest_depth: 64,
        src_index: CPtr::from(0u64),
        src_depth: 64,
    };
    let _ = sele4n_sys::cspace::cspace_mint(
        cap,
        cap,
        slots,
        AccessRights::ALL,
        Badge::from(1u64),
        &mut buf,
    );
    assert_names("cspace_mint", SyscallId::CSpaceMint);
    let _ = sele4n_sys::cspace::cspace_copy(cap, cap, slots, AccessRights::ALL, &mut buf);
    assert_names("cspace_copy", SyscallId::CSpaceCopy);
    let _ = sele4n_sys::cspace::cspace_move(cap, cap, slots, &mut buf);
    assert_names("cspace_move", SyscallId::CSpaceMove);
    let _ = sele4n_sys::cspace::cspace_delete(cap, Slot::from(0u64));
    assert_names("cspace_delete", SyscallId::CSpaceDelete);
    let _ = sele4n_sys::cspace::cspace_revoke(cap, Slot::from(0u64));
    assert_names("cspace_revoke", SyscallId::CspaceRevoke);

    let dst = sele4n_sys::lifecycle::RetypeDestination {
        root: cap,
        node_index: CPtr::from(0u64),
        node_depth: 0,
        node_offset: 3,
    };
    let _ = sele4n_sys::lifecycle::untyped_retype_tcb(cap, dst, &mut buf);
    assert_names(
        "untyped_retype (untyped_retype_tcb)",
        SyscallId::UntypedRetype,
    );
    let _ = sele4n_sys::lifecycle::untyped_retype_endpoint(cap, dst, &mut buf);
    assert_names(
        "untyped_retype (untyped_retype_endpoint)",
        SyscallId::UntypedRetype,
    );
    let _ = sele4n_sys::lifecycle::untyped_retype_notification(cap, dst, &mut buf);
    assert_names(
        "untyped_retype (untyped_retype_notification)",
        SyscallId::UntypedRetype,
    );
    let _ = sele4n_sys::lifecycle::untyped_retype_cnode(cap, 4, dst, &mut buf);
    assert_names(
        "untyped_retype (untyped_retype_cnode)",
        SyscallId::UntypedRetype,
    );
    let _ = sele4n_sys::lifecycle::untyped_retype_reply(cap, dst, &mut buf);
    assert_names(
        "untyped_retype (untyped_retype_reply)",
        SyscallId::UntypedRetype,
    );
    let _ = sele4n_sys::lifecycle::untyped_retype_sched_context(cap, 8, dst, &mut buf);
    assert_names(
        "untyped_retype (untyped_retype_sched_context)",
        SyscallId::UntypedRetype,
    );
    let _ = sele4n_sys::lifecycle::untyped_retype_frame(cap, dst, &mut buf);
    assert_names(
        "untyped_retype (untyped_retype_frame)",
        SyscallId::UntypedRetype,
    );
    let _ = sele4n_sys::lifecycle::untyped_retype_untyped(cap, 21, dst, &mut buf);
    assert_names(
        "untyped_retype (untyped_retype_untyped)",
        SyscallId::UntypedRetype,
    );
    let _ = sele4n_sys::lifecycle::untyped_retype_vspace_root(cap, dst, &mut buf);
    assert_names(
        "untyped_retype (untyped_retype_vspace_root)",
        SyscallId::UntypedRetype,
    );
    let _ = sele4n_sys::tcb::tcb_set_space(cap, cap, cap, cap, 0, 0, &mut buf);
    assert_names("tcb_set_space", SyscallId::TcbSetSpace);
    let _ = sele4n_sys::vspace::page_table_map(cap, cap, VAddr::from(0x4000_0000u64), &mut buf);
    assert_names("page_table_map", SyscallId::PageTableMap);
    let _ = sele4n_sys::vspace::page_table_unmap(cap);
    assert_names("page_table_unmap", SyscallId::PageTableUnmap);
    let _ = sele4n_sys::vspace::asid_pool_assign(cap, cap, &mut buf);
    assert_names("asid_pool_assign", SyscallId::AsidPoolAssign);
    let _ = sele4n_sys::vspace::asid_control_make_pool(cap, cap, cap, cap, 0, &mut buf);
    assert_names("asid_control_make_pool", SyscallId::AsidControlMakePool);
    let _ = sele4n_sys::sched_context::yield_now();
    assert_names("yield_now", SyscallId::Yield);
    let _ = sele4n_sys::sched_context::sched_context_consumed(cap);
    assert_names("sched_context_consumed", SyscallId::SchedContextConsumed);
    let _ = sele4n_sys::sched_context::sched_context_yield_to(cap);
    assert_names("sched_context_yield_to", SyscallId::SchedContextYieldTo);
    let _ = sele4n_sys::irq::irq_handler_ack(cap);
    assert_names("irq_handler_ack", SyscallId::IrqHandlerAck);
    let _ = sele4n_sys::irq::irq_control_get(cap, 33, cap, cap, 64, &mut buf);
    assert_names("irq_control_get", SyscallId::IrqControlGet);
    let _ = sele4n_sys::irq::irq_handler_set_notification(cap, cap, &mut buf);
    assert_names(
        "irq_handler_set_notification",
        SyscallId::IrqHandlerSetNotification,
    );
    let _ = sele4n_sys::irq::irq_handler_clear(cap);
    assert_names("irq_handler_clear", SyscallId::IrqHandlerClear);

    let _ = sele4n_sys::vspace::vspace_map_read_only(
        cap,
        CPtr::from(2u64),
        VAddr::from(0x1000u64),
        &mut buf,
    );
    assert_names("vspace_map", SyscallId::VSpaceMap);
    let _ = sele4n_sys::vspace::vspace_unmap(cap);
    assert_names("vspace_unmap", SyscallId::VSpaceUnmap);
    let _ =
        sele4n_sys::vspace::vspace_unify_instruction(cap, Asid::from(1u64), VAddr::from(0x1000u64));
    assert_names(
        "vspace_unify_instruction",
        SyscallId::VSpaceUnifyInstruction,
    );

    let _ = sele4n_sys::service::service_register(
        cap,
        cap,
        InterfaceId::from(1u64),
        1,
        64,
        64,
        false,
        &mut buf,
    );
    assert_names("service_register", SyscallId::ServiceRegister);
    let _ = sele4n_sys::service::service_revoke(cap, cap, &mut buf);
    assert_names("service_revoke", SyscallId::ServiceRevoke);
    let _ = sele4n_sys::service::service_query(cap, cap, &mut buf);
    assert_names("service_query", SyscallId::ServiceQuery);

    let _ = sele4n_sys::sched_context::sched_context_configure(
        cap,
        CPtr::from(1u64),
        1,
        1,
        1,
        1,
        1,
        &mut buf,
    );
    assert_names("sched_context_configure", SyscallId::SchedContextConfigure);
    let _ = sele4n_sys::sched_context::sched_context_bind(cap, CPtr::from(1u64), &mut buf);
    assert_names("sched_context_bind", SyscallId::SchedContextBind);
    let _ = sele4n_sys::sched_context::sched_context_unbind(cap);
    assert_names("sched_context_unbind", SyscallId::SchedContextUnbind);
    let _ = sele4n_sys::sched_context::sched_context_unbind_object(cap, CPtr::from(1u64), &mut buf);
    assert_names(
        "sched_context_unbind_object",
        SyscallId::SchedContextUnbindObject,
    );

    let _ = sele4n_sys::tcb::tcb_suspend(cap);
    assert_names("tcb_suspend", SyscallId::TcbSuspend);
    let _ = sele4n_sys::tcb::tcb_resume(cap);
    assert_names("tcb_resume", SyscallId::TcbResume);
    let _ = sele4n_sys::tcb::tcb_set_priority(cap, cap, 1, &mut buf);
    assert_names("tcb_set_priority", SyscallId::TcbSetPriority);
    let _ = sele4n_sys::tcb::tcb_set_mcp(cap, cap, 1, &mut buf);
    assert_names("tcb_set_mcp", SyscallId::TcbSetMCPriority);
    let _ = sele4n_sys::tcb::tcb_set_ipc_buffer(cap, 0x4000, cap, &mut buf);
    assert_names("tcb_set_ipc_buffer", SyscallId::TcbSetIPCBuffer);
    let _ = sele4n_sys::tcb::tcb_set_affinity(cap, 1);
    assert_names("tcb_set_affinity", SyscallId::TcbSetAffinity);
    let _ = sele4n_sys::tcb::tcb_bind_notification(cap, cap, &mut buf);
    assert_names("tcb_bind_notification", SyscallId::TcbBindNotification);
    let _ = sele4n_sys::tcb::tcb_unbind_notification(cap);
    assert_names("tcb_unbind_notification", SyscallId::TcbUnbindNotification);

    let _ = sele4n_sys::cspace::mint_reply_cap(cap, Slot::from(0u64), Slot::from(1u64));
    assert_names("mint_reply_cap", SyscallId::MintReplyCap);

    let _ = sele4n_sys::declassify::declassify(cap, cap, &mut buf);
    assert_names("declassify", SyscallId::Declassify);
    let _ = sele4n_sys::declassify::declassify_signal(cap, cap, &mut buf);
    assert_names("declassify_signal", SyscallId::DeclassifySignal);
    assert_no_badge_operand("declassify_signal");

    let _ = sele4n_sys::audit::audit_read(cap, sele4n_sys::audit::AuditReadOpcode::Status, 0, 0);
    assert_names("audit_read", SyscallId::AuditRead);
    let _ = sele4n_sys::audit::audit_drain(cap, 1);
    assert_names("audit_drain", SyscallId::AuditDrain);

    // The tripwire fires here: a syscall added without joining this sweep
    // (or without a `sele4n-sys` wrapper at all) is a missing discriminant,
    // named by number so the failure identifies the absentee.
    let covered = covered.borrow();
    for n in live_syscall_numbers() {
        let i = n as usize;
        assert!(
            covered[i],
            "syscall discriminant {i} ({:?}) was never driven through a real wrapper — \
             either its wrapper is missing or this sweep was not extended",
            SyscallId::from_u64(i as u64)
        );
    }
}
