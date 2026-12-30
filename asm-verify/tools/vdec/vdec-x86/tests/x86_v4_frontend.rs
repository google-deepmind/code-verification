// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Integration tests for `vdec-x86` decoding concrete x86-64 machine bytes
//! matching `X86/Testing/Conformance/FactoringCheck10.lean` and
//! `ProofLib/X86/Testing/AdversarialShapes.lean` across all 8 mandatory adversarial shapes,
//! running `vdec-core` L1 lifting + L2 canonicalization + Cert 1 / Cert 2 Lean emission in both
//! `LeakModel::Erased` and `LeakModel::Traced` modes.

use vdec_core::call_conv::CallConvRegistry;
use vdec_core::emit_v4::V4EmitConfig;
use vdec_core::ir::{BinOp, CorePureOp, MemW, Op, RawTiming, Term, Ty, W};
use vdec_core::isa::{FaultKind, IsaFrontend, RelocInfo, V4LiftConfig};
use vdec_core::leak::{LeakEvent, LeakModel, analyze_leak_events};
use vdec_core::passes::L2PassKind;
use vdec_x86::{
    X86CallConv, X86Frontend, X86Loc, X86RawId, decode_x86_insn, emit_x86_v4_certs, lift_x86_v4,
    linux_syscall, sysv_c_abi, sysv_sret, x86_raw_island_table, x86_v4_emit_config,
};

fn default_x86_emit_cfg(
    namespace: &str,
    fn_ident: &str,
    leak_model: LeakModel,
    shards: usize,
) -> V4EmitConfig {
    x86_v4_emit_config(
        namespace,
        fn_ident,
        leak_model,
        shards,
        format!("{namespace}Cert1"),
    )
}

#[test]
fn shape1_multi_effect_add_mem_rdi_eax() {
    // `add [rdi], eax` (`01 07`); `ret` (`C3`)
    let bytes: &[u8] = &[0x01, 0x07, 0xC3];
    let cc_reg = CallConvRegistry::new();
    let fe = X86Frontend::new();

    let decoded = decode_x86_insn(bytes, 0).expect("decode add [rdi], eax");
    assert_eq!(decoded.len, 2);
    let eff = fe.insn_effect(&decoded);
    assert_eq!(eff.split_micro_ops, 4);
    assert!(eff.reads.contains(&X86Loc::Rdi));
    assert!(eff.reads.contains(&X86Loc::Rax));
    for flag in X86Loc::ARITH_FLAGS {
        assert!(eff.writes.contains(&flag));
    }

    for lm in [LeakModel::Erased, LeakModel::Traced] {
        let out = lift_x86_v4(
            "add_mem_rdi_eax",
            bytes,
            0,
            &[],
            Some(sysv_c_abi("cc_1_1", 1, 1, 0, 0)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                param_names: vec![Some("ptr".to_string())],
                ..V4LiftConfig::default()
            },
        )
        .expect("lift shape 1");

        let stmts = &out.l1_fn.blocks[0].stmts;
        assert!(stmts.iter().any(|s| matches!(
            s.op,
            Op::Load {
                w: MemW::W32,
                ..
            }
        )));
        assert!(stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Bin(BinOp::Add, W::W32),
                ..
            }
        )));
        assert!(stmts.iter().any(|s| matches!(
            s.op,
            Op::Store {
                w: MemW::W32,
                ..
            }
        )));
        assert!(stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Parity8,
                ..
            }
        )));

        let certs = emit_x86_v4_certs(
            &out,
            &default_x86_emit_cfg("Testing.X86.Shape1", "addMemRdiEax", lm, 1),
        );
        let c1 = certs.cert1_single.expect("single Cert 1");
        assert!(c1.contains("public import ProofLib.X86.V4.Arch"));
        assert!(c1.contains("open ProofLib.V4 ProofLib.V4.L1 ProofLib.X86.V4"));
        assert!(c1.contains("x86RawTable"));
        assert!(c1.contains("checkL0L1 addMemRdiEax_structuralCheck"));
        assert!(c1.contains("by\n  decide"));
        assert!(certs.cert2.contains("FnRefines x86V4Arch"));
    }
}

#[test]
fn shape2_partial_register_mov_al_bl_and_ah_bl_with_l2_fold() {
    // `mov al, bl` (`88 D8`); `movzx eax, al` (`0F B6 C0`); `ret` (`C3`)
    let bytes: &[u8] = &[0x88, 0xD8, 0x0F, 0xB6, 0xC0, 0xC3];
    let cc_reg = CallConvRegistry::new();

    for lm in [LeakModel::Erased, LeakModel::Traced] {
        let out = lift_x86_v4(
            "mov_al_bl_zext",
            bytes,
            0,
            &[],
            Some(sysv_c_abi("cc_2_1", 2, 1, 0, 0)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                ..V4LiftConfig::default()
            },
        )
        .expect("lift shape 2");

        // L1 contains `InsertBits { w: W64, lo: 0, width: 8 }`.
        assert!(out.l1_fn.blocks[0].stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::InsertBits {
                    w: W::W64,
                    lo: 0,
                    width: 8
                },
                ..
            }
        )));

        // L2 `PartialRegInsertFold` folds `Trunc(W64->W8, InsertBits(W64, 0, 8, ...))` directly!
        assert!(out.l2_plan.passes.iter().any(|p| {
            p.pass == L2PassKind::PartialRegInsertFold && p.rewrites >= 1
        }));

        let certs = emit_x86_v4_certs(
            &out,
            &default_x86_emit_cfg("Testing.X86.Shape2", "movAlBl", lm, 1),
        );
        assert!(
            certs
                .cert1_single
                .as_ref()
                .unwrap()
                .contains("(.insertBits .w64 0 8)")
        );
    }

    // Also verify high-byte partial write `mov ah, bl` (`88 DC`) emits `InsertBits(W64, 8, 8)`.
    let ah_bytes: &[u8] = &[0x88, 0xDC, 0xC3];
    let ah_out = lift_x86_v4(
        "mov_ah_bl",
        ah_bytes,
        0,
        &[],
        Some(sysv_c_abi("cc_2_1", 2, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift mov ah, bl");
    assert!(ah_out.l1_fn.blocks[0].stmts.iter().any(|s| matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::InsertBits {
                w: W::W64,
                lo: 8,
                width: 8
            },
            ..
        }
    )));
}

#[test]
fn shape3_flag_tristate_inc_imul_bsf_and_shl_cl() {
    let cc_reg = CallConvRegistry::new();

    // 3a. `add rax, rdi` (`48 01 F8`); `inc rax` (`48 FF C0`); `setb al` (`0F 92 C0`); `ret` (`C3`)
    // `inc` MUST preserve `cf` from `add`, so reading `cf` in `setb al` produces NO `Op::Undef(Ty::Bool)`!
    let inc_bytes: &[u8] = &[0x48, 0x01, 0xF8, 0x48, 0xFF, 0xC0, 0x0F, 0x92, 0xC0, 0xC3];
    let inc_out = lift_x86_v4(
        "inc_preserves_cf",
        inc_bytes,
        0,
        &[],
        Some(sysv_c_abi("cc_1_1", 1, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift inc preserving cf");
    assert!(
        !inc_out.l1_fn.blocks[0]
            .stmts
            .iter()
            .any(|s| matches!(s.op, Op::Undef(Ty::Bool))),
        "inc must preserve CF so setb al does not emit Undef(Bool)"
    );

    // 3b. `imul rax, rbx` (`48 0F AF C3`); `sete al` (`0F 94 C0`); `ret` (`C3`)
    // `imul` kills `zf`/`sf`/`af`/`pf`, so reading `zf` in `sete al` MUST emit `Op::Undef(Ty::Bool)`!
    let imul_bytes: &[u8] = &[0x48, 0x0F, 0xAF, 0xC3, 0x0F, 0x94, 0xC0, 0xC3];
    let imul_out = lift_x86_v4(
        "imul_kills_zf",
        imul_bytes,
        0,
        &[],
        Some(sysv_c_abi("cc_1_1", 1, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift imul killing zf");
    assert!(
        imul_out.l1_fn.blocks[0]
            .stmts
            .iter()
            .any(|s| matches!(s.op, Op::Undef(Ty::Bool))),
        "imul must kill ZF so subsequent sete al emits Op::Undef(Ty::Bool)"
    );

    // 3c. `bsf rax, rbx` (`48 0F BC C3`); `setb al` (`0F 92 C0`); `ret` (`C3`)
    // `bsf` defines `zf`, kills `cf`/`of`/`sf`/`pf`/`af`, and uses `RawTiming::LeakInputs`!
    let bsf_bytes: &[u8] = &[0x48, 0x0F, 0xBC, 0xC3, 0x0F, 0x92, 0xC0, 0xC3];
    let bsf_out = lift_x86_v4(
        "bsf_kills_cf",
        bsf_bytes,
        0,
        &[],
        Some(sysv_c_abi("cc_1_1", 1, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift bsf");
    assert!(
        bsf_out.l1_fn.blocks[0]
            .stmts
            .iter()
            .any(|s| matches!(s.op, Op::Undef(Ty::Bool)))
    );
    let bsf_leaks = analyze_leak_events(&bsf_out.l2_fn);
    assert!(bsf_leaks.ct_admissible());
    assert!(bsf_leaks.events.iter().any(|e| matches!(
        e,
        LeakEvent::RawInputs { id, .. } if *id == X86RawId::Bsf64.id()
    )));

    // 3d. `shl rax, cl` (`48 D3 E0`); `ret` (`C3`)
    // Dynamic count `cl & 63`: emits conditional `Select(Bool)` flag preservation + `Undef(Bool)` for OF/AF!
    let shl_bytes: &[u8] = &[0x48, 0xD3, 0xE0, 0xC3];
    let shl_out = lift_x86_v4(
        "shl_cl_tristate",
        shl_bytes,
        0,
        &[],
        Some(sysv_c_abi("cc_4_1", 4, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift shl rax, cl");
    let shl_stmts = &shl_out.l1_fn.blocks[0].stmts;
    assert!(shl_stmts.iter().any(|s| matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::Select(Ty::Bool),
            ..
        }
    )));
    assert!(shl_stmts.iter().any(|s| matches!(s.op, Op::Undef(Ty::Bool))));
}

#[test]
fn shape4_rep_movsq_movsb_stosq_produce_1_block_self_loop() {
    let cc_reg = CallConvRegistry::new();

    // `cld` (`FC`); `rep movsq` (`F3 48 A5`); `ret` (`C3`)
    let bytes: &[u8] = &[0xFC, 0xF3, 0x48, 0xA5, 0xC3];
    for lm in [LeakModel::Erased, LeakModel::Traced] {
        let out = lift_x86_v4(
            "rep_movsq_copy",
            bytes,
            0,
            &[],
            Some(sysv_c_abi("cc_4_1", 4, 1, 0, 0)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                param_names: vec![
                    Some("dst_ptr".to_string()),
                    Some("src_ptr".to_string()),
                    Some("unused".to_string()),
                    Some("count".to_string()),
                ],
                ..V4LiftConfig::default()
            },
        )
        .expect("lift cld + rep movsq + ret");

        // Block 0: `cld` -> branches to block 1.
        // Block 1: 1-block self-loop (`rep movsq`) branching to itself (1) and exit (2)!
        // Block 2: `ret`.
        assert_eq!(out.l1_fn.blocks.len(), 3);
        assert!(out.cutpoints.loop_headers.contains(&1));
        assert!(out.cutpoints.cutpoints.contains(&1));

        let loop_blk = &out.l1_fn.blocks[1];
        assert!(matches!(
            loop_blk.term,
            Term::CondBr {
                then_blk: 2,
                else_blk: 1,
                ..
            }
        ));
        assert!(loop_blk.stmts.iter().any(|s| matches!(
            s.op,
            Op::Load {
                w: MemW::W64,
                ..
            }
        )));
        assert!(loop_blk.stmts.iter().any(|s| matches!(
            s.op,
            Op::Store {
                w: MemW::W64,
                ..
            }
        )));

        let certs = emit_x86_v4_certs(
            &out,
            &default_x86_emit_cfg("Testing.X86.Shape4", "repMovsq", lm, 2),
        );
        let sharded = certs.cert1_sharded.expect("2-shard Cert 1");
        assert_eq!(sharded.shards.len(), 2);
        assert!(sharded.top.contains("ListForall2.append_zipIdx"));
    }

    // Also verify `rep movsb` (`F3 A4`) and `rep stosq` (`F3 48 AB`) produce 1-block self-loops!
    for (name, seq, mem_w) in [
        ("rep_movsb", &[0xF3, 0xA4, 0xC3][..], MemW::W8),
        ("rep_stosq", &[0xF3, 0x48, 0xAB, 0xC3][..], MemW::W64),
    ] {
        let out = lift_x86_v4(
            name,
            seq,
            0,
            &[],
            Some(sysv_c_abi("cc_4_1", 4, 1, 0, 0)),
            &cc_reg,
            None,
            &V4LiftConfig::default(),
        )
        .expect(name);
        assert_eq!(out.l1_fn.blocks.len(), 2);
        assert!(matches!(
            out.l1_fn.blocks[0].term,
            Term::CondBr {
                then_blk: 1,
                else_blk: 0,
                ..
            }
        ));
        assert!(out.l1_fn.blocks[0].stmts.iter().any(|s| matches!(
            s.op,
            Op::Store { w, .. } if w == mem_w
        )));
    }
}

#[test]
fn shape5_implicit_stack_push_pop_call_ret_and_multi_sp_prologue() {
    // Multi-SP-adjust prologue + call + pop [rsp+8] + epilogue:
    //   0x00: push rbp              (55)
    //   0x01: mov rbp, rsp          (48 89 E5)
    //   0x04: push rbx              (53)
    //   0x05: sub rsp, 32           (48 83 EC 20)
    //   0x09: call rel32 (+0x10)    (E8 10 00 00 00)  [relocated to `helper`]
    //   0x0e: pop qword ptr [rsp+8] (8F 44 24 08)
    //   0x12: add rsp, 24           (48 83 C4 18)
    //   0x16: pop rbx               (5B)
    //   0x17: pop rbp               (5D)
    //   0x18: ret                   (C3)
    let bytes: &[u8] = &[
        0x55, 0x48, 0x89, 0xE5, 0x53, 0x48, 0x83, 0xEC, 0x20, 0xE8, 0x10, 0x00, 0x00, 0x00, 0x8F,
        0x44, 0x24, 0x08, 0x48, 0x83, 0xC4, 0x18, 0x5B, 0x5D, 0xC3,
    ];
    let relocs = vec![RelocInfo {
        offset: 0x09,
        sym_name: "helper".to_string(),
        addend: 0,
        is_local_atom: true,
        kind: Default::default(),
    }];
    let cc_reg = CallConvRegistry::new();
    let out = lift_x86_v4(
        "stack_frame_caller",
        bytes,
        0,
        &relocs,
        Some(sysv_c_abi("cc_2_1", 2, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift shape 5");

    // Multi-SP-adjust prologue detected: `-8, -8, -32` totaling 48B + frame pointer (`rbp`).
    assert!(out.mach_cfg.prologue.is_multi_sp_adjust());
    assert_eq!(out.mach_cfg.prologue.sp_deltas, vec![-8, -8, -32]);
    assert_eq!(out.mach_cfg.prologue.total_frame_size, 48);
    assert!(out.mach_cfg.prologue.uses_frame_pointer);

    let stmts = &out.l1_fn.blocks[0].stmts;
    assert!(stmts.iter().any(|s| matches!(s.op, Op::Call { .. })));
    // `push`/`call` store `[rsp]` slots and `pop`/`ret` load `[rsp]` slots.
    let store64_count = stmts
        .iter()
        .filter(|s| matches!(s.op, Op::Store { w: MemW::W64, .. }))
        .count();
    let load64_count = stmts
        .iter()
        .filter(|s| matches!(s.op, Op::Load { w: MemW::W64, .. }))
        .count();
    assert!(store64_count >= 4, "expected >=4 64-bit stack stores, got {store64_count}");
    assert!(load64_count >= 4, "expected >=4 64-bit stack loads, got {load64_count}");
}

#[test]
fn shape6_faulting_128_by_64_div_rcx_emits_assert_divop_and_kills_flags() {
    // `div rcx` (`48 F7 F1`); `sete al` (`0F 94 C0`); `ret` (`C3`)
    let bytes: &[u8] = &[0x48, 0xF7, 0xF1, 0x0F, 0x94, 0xC0, 0xC3];
    let cc_reg = CallConvRegistry::new();
    let fe = X86Frontend::new();

    let dec = decode_x86_insn(bytes, 0).expect("decode div rcx");
    let eff = fe.insn_effect(&dec);
    assert!(eff.fault_asserts.contains(&FaultKind::DivByZero));
    assert!(eff.fault_asserts.contains(&FaultKind::DivOverflow128By64));

    for lm in [LeakModel::Erased, LeakModel::Traced] {
        let out = lift_x86_v4(
            "div_rcx",
            bytes,
            0,
            &[],
            Some(sysv_c_abi("cc_4_1", 4, 1, 0, 0)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                ..V4LiftConfig::default()
            },
        )
        .expect("lift div rcx");

        let stmts = &out.l1_fn.blocks[0].stmts;
        assert!(stmts.iter().any(|s| matches!(s.op, Op::Assert { .. })));
        assert!(stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Bin(BinOp::UDiv, W::W64),
                ..
            }
        )));
        assert!(stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Bin(BinOp::URem, W::W64),
                ..
            }
        )));
        // `div` kills all arithmetic flags -> subsequent `sete al` reads `Op::Undef(Ty::Bool)`.
        assert!(stmts.iter().any(|s| matches!(s.op, Op::Undef(Ty::Bool))));

        let leaks = analyze_leak_events(&out.l2_fn);
        assert!(leaks.div_sites >= 1);
        assert!(
            leaks
                .events
                .iter()
                .any(|e| matches!(e, LeakEvent::DivOp { w: W::W64, signed: false, .. }))
        );

        let certs = emit_x86_v4_certs(
            &out,
            &default_x86_emit_cfg("Testing.X86.Shape6", "divRcx", lm, 1),
        );
        assert!(certs.cert1_single.as_ref().unwrap().contains("Op.assert"));
    }
}

#[test]
fn shape7_aligned_sse_movaps_and_movdqa_emit_align16_assert() {
    let cc_reg = CallConvRegistry::new();

    // `movaps xmm0, [rdi]` (`0F 28 07`); `movdqa xmm1, [rsi]` (`66 0F 6F 0E`);
    // `pxor xmm0, xmm1` (`66 0F EF C1`); `movdqu [rdi], xmm0` (`F3 0F 7F 07`); `ret` (`C3`)
    let bytes: &[u8] = &[
        0x0F, 0x28, 0x07, // movaps xmm0, [rdi] (align16 assert #1)
        0x66, 0x0F, 0x6F, 0x0E, // movdqa xmm1, [rsi] (align16 assert #2)
        0x66, 0x0F, 0xEF, 0xC1, // pxor xmm0, xmm1 (DitSafe)
        0xF3, 0x0F, 0x7F, 0x07, // movdqu [rdi], xmm0 (unaligned -> NO assert)
        0xC3, // ret
    ];

    for lm in [LeakModel::Erased, LeakModel::Traced] {
        let out = lift_x86_v4(
            "sse_aligned_loads",
            bytes,
            0,
            &[],
            Some(sysv_c_abi("cc_2_v1", 2, 0, 0, 1)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                ..V4LiftConfig::default()
            },
        )
        .expect("lift shape 7");

        let stmts = &out.l1_fn.blocks[0].stmts;
        let assert_count = stmts
            .iter()
            .filter(|s| matches!(s.op, Op::Assert { .. }))
            .count();
        assert_eq!(
            assert_count, 2,
            "expected exactly 2 align16 asserts (movaps + movdqa), not movdqu"
        );
        let load128_count = stmts
            .iter()
            .filter(|s| matches!(s.op, Op::Load { w: MemW::W128, .. }))
            .count();
        assert_eq!(load128_count, 2);
        assert!(stmts.iter().any(|s| matches!(
            s.op,
            Op::IsaRaw { id, .. } if id == X86RawId::Pxor.id()
        )));
        assert!(analyze_leak_events(&out.l2_fn).ct_admissible());
    }
}

#[test]
fn shape8_linux_syscall_emits_6_arg_op_and_kills_rcx_r11() {
    // `mov eax, 39` (`B8 27 00 00 00`); `syscall` (`0F 05`);
    // `add rax, rcx` (`48 01 C8`); `add rax, r11` (`4C 01 D8`); `ret` (`C3`)
    let bytes: &[u8] = &[
        0xB8, 0x27, 0x00, 0x00, 0x00, // mov eax, 39 (__NR_getpid)
        0x0F, 0x05, // syscall
        0x48, 0x01, 0xC8, // add rax, rcx (reads killed rcx -> Undef!)
        0x4C, 0x01, 0xD8, // add rax, r11 (reads killed r11 -> Undef!)
        0xC3, // ret
    ];
    let cc_reg = CallConvRegistry::new();
    let fe = X86Frontend::new();

    let sc_dec = decode_x86_insn(&bytes[5..], 5).expect("decode syscall");
    let sc_eff = fe.insn_effect(&sc_dec);
    assert_eq!(sc_eff.kills, vec![X86Loc::Rcx, X86Loc::R11]);

    for lm in [LeakModel::Erased, LeakModel::Traced] {
        let out = lift_x86_v4(
            "sys_getpid_clobbers",
            bytes,
            0,
            &[],
            Some(sysv_c_abi("cc_6_1", 6, 1, 0, 0)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                ..V4LiftConfig::default()
            },
        )
        .expect("lift shape 8");

        let stmts = &out.l1_fn.blocks[0].stmts;
        assert!(stmts.iter().any(|s| matches!(
            &s.op,
            Op::Syscall { args, .. } if args.len() == 6
        )));
        // Reading killed `rcx` and `r11` after `syscall` must produce `Op::Undef(Ty::Int(W64))`!
        let undef64_count = stmts
            .iter()
            .filter(|s| matches!(s.op, Op::Undef(Ty::Int(W::W64))))
            .count();
        assert!(
            undef64_count >= 2,
            "expected >=2 Undef(W64) from reading killed rcx and r11, got {undef64_count}"
        );

        let certs = emit_x86_v4_certs(
            &out,
            &default_x86_emit_cfg("Testing.X86.Shape8", "sysGetpid", lm, 1),
        );
        assert!(certs.cert1_single.as_ref().unwrap().contains("Op.syscall"));
    }
}

#[test]
fn raw_islands_dit_safe_vs_vartime_addsd_and_carry_branch_ops() {
    let cc_reg = CallConvRegistry::new();

    // 1. `addsd xmm0, xmm1` (`F2 0F 58 C1`) fails closed (`VarTime`) in `Traced` mode!
    let addsd_bytes: &[u8] = &[0xF2, 0x0F, 0x58, 0xC1, 0xC3];
    let addsd_traced = lift_x86_v4(
        "fp_addsd",
        addsd_bytes,
        0,
        &[],
        Some(sysv_c_abi("cc_v2_v1", 0, 0, 2, 1)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift addsd");
    assert!(
        !analyze_leak_events(&addsd_traced.l2_fn).ct_admissible(),
        "addsd must fail closed (RawTiming::VarTime) in Traced mode"
    );

    // Dead `addsd` is dropped by DCE in `Erased` mode, but preserved in `Traced` mode!
    let dead_addsd_erased = lift_x86_v4(
        "dead_addsd",
        addsd_bytes,
        0,
        &[],
        Some(sysv_c_abi("cc_2_1", 2, 1, 2, 0)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift dead addsd erased");
    assert!(
        !dead_addsd_erased.l2_fn.blocks[0]
            .stmts
            .iter()
            .any(|s| matches!(s.op, Op::IsaRaw { .. }))
    );

    let dead_addsd_traced = lift_x86_v4(
        "dead_addsd",
        addsd_bytes,
        0,
        &[],
        Some(sysv_c_abi("cc_2_1", 2, 1, 2, 0)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift dead addsd traced");
    assert!(
        dead_addsd_traced.l2_fn.blocks[0]
            .stmts
            .iter()
            .any(|s| matches!(s.op, Op::IsaRaw { id, .. } if id == X86RawId::Addsd.id()))
    );
    assert!(!analyze_leak_events(&dead_addsd_traced.l2_fn).ct_admissible());

    // 2. Constant-time crypto islands (`aesenc`, `pshufb`, `pclmulqdq`) are CT-admissible!
    // `aesenc xmm0, xmm1` (`66 0F 38 DC C1`)
    // `pshufb xmm0, xmm1` (`66 0F 38 00 C1`)
    // `pclmulqdq xmm0, xmm1, 0x11` (`66 0F 3A 44 C1 11`)
    // `ret` (`C3`)
    let crypto_bytes: &[u8] = &[
        0x66, 0x0F, 0x38, 0xDC, 0xC1, 0x66, 0x0F, 0x38, 0x00, 0xC1, 0x66, 0x0F, 0x3A, 0x44, 0xC1,
        0x11, 0xC3,
    ];
    let crypto_out = lift_x86_v4(
        "aes_ghash_round",
        crypto_bytes,
        0,
        &[],
        Some(sysv_c_abi("cc_v2_v1", 0, 0, 2, 1)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift crypto islands");
    assert!(analyze_leak_events(&crypto_out.l2_fn).ct_admissible());

    // 3. `adc al, bl` (`10 D8`), `sbb al, bl` (`18 D8`), `cmovne eax, ebx` (`0F 45 C3`),
    //    `cmp rax, rdi` (`48 39 F8`), `jne +2` (`75 02`), `mov eax, 1` (`B8 01 00 00 00` skipped? use 2-byte `31 C0`), `ret` (`C3`)
    let carry_branch_bytes: &[u8] = &[
        0x10, 0xD8, // adc al, bl
        0x18, 0xD8, // sbb al, bl
        0x0F, 0x45, 0xC3, // cmovne eax, ebx
        0x48, 0x39, 0xF8, // cmp rax, rdi
        0x75, 0x02, // jne +2 -> skip `xor eax, eax`
        0x31, 0xC0, // xor eax, eax
        0xC3, // ret
    ];
    let cb_out = lift_x86_v4(
        "carry_cmov_branch",
        carry_branch_bytes,
        0,
        &[],
        Some(sysv_c_abi("cc_2_1", 2, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift adc/sbb/cmov/jcc");
    assert_eq!(cb_out.l1_fn.blocks.len(), 3);
    let b0 = &cb_out.l1_fn.blocks[0].stmts;
    assert!(b0.iter().any(|s| matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::Adc(W::W8),
            ..
        }
    )));
    assert!(b0.iter().any(|s| matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::Sbb(W::W8),
            ..
        }
    )));
    assert!(b0.iter().any(|s| matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::Select(Ty::Int(W::W32)),
            ..
        }
    )));

    // 4. Verify calling conventions (`sysv_c_abi`, `sysv_sret`, `linux_syscall`) & raw table integrity.
    let sret = sysv_sret("sret_2", 2, 1);
    assert_eq!(sret.sret_loc, Some(X86Loc::Rdi));
    assert_eq!(
        sret.arg_locs,
        vec![X86Loc::Rdi, X86Loc::Rsi, X86Loc::Rdx, X86Loc::Xmm0]
    );
    assert_eq!(sret.ret_locs, vec![X86Loc::Rax]);

    let sc_cc = linux_syscall();
    assert_eq!(
        sc_cc.arg_locs,
        vec![
            X86Loc::Rdi,
            X86Loc::Rsi,
            X86Loc::Rdx,
            X86Loc::R10,
            X86Loc::R8,
            X86Loc::R9
        ]
    );
    assert!(!sc_cc.preserved_locs.contains(&X86Loc::Rcx));
    assert!(!sc_cc.preserved_locs.contains(&X86Loc::R11));

    let enum_cc = X86CallConv::SysVC {
        gpr_args: 6,
        gpr_rets: 2,
        xmm_args: 2,
        xmm_rets: 1,
    }
    .to_call_conv("full_sysv");
    assert_eq!(enum_cc.arg_locs.len(), 8);
    assert_eq!(enum_cc.ret_locs.len(), 3);

    let table = x86_raw_island_table();
    assert!(table
        .iter()
        .any(|r| r.id == X86RawId::Aesenc.id() && r.timing == RawTiming::DitSafe));
    assert!(table
        .iter()
        .any(|r| r.id == X86RawId::Bsf64.id() && r.timing == RawTiming::LeakInputs));
    assert!(table
        .iter()
        .any(|r| r.id == X86RawId::Addsd.id() && r.timing == RawTiming::VarTime));
}
