// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Track E0 Gate 1 end-to-end stress tests for `vdec-x86`.
//!
//! Wires and verifies 4 realistic multi-block x86-64 stress functions through:
//! `decode_x86_stream` -> `X86Frontend` L0 CFG -> `vdec-core` L1 lifting -> L2 canonicalization
//! -> Cert 1 (single + sharded) & Cert 2 Lean 4 emission in BOTH `LeakModel::Erased` and
//! `LeakModel::Traced` modes.
//!
//! Every instruction byte sequence is cross-checked against `X86/Trusted/ISA/{DecodePrefix,Decode,DecodeSse}.lean`
//! so Lean's `X86.decode` and `vdec-x86` agree byte-for-byte.

use vdec_core::call_conv::CallConvRegistry;
use vdec_core::emit_v4::V4EmitConfig;
use vdec_core::ir::{BinOp, CorePureOp, MemW, Op, RawTiming, Term, Ty, W};
use vdec_core::isa::{FaultKind, IsaFrontend, V4LiftConfig};
use vdec_core::leak::{LeakEvent, LeakModel, analyze_leak_events};
use vdec_core::passes::L2PassKind;
use vdec_x86::decode::{
    AluOp, CondCode, MemAddr, MulDivOp, OpSize, Operand, Reg64, Reg8, RepPrefix, RmOperand, Scale,
    SegReg, ShiftCount, ShiftOp, SseBitwiseOp, SseMoveKind, UnaryOp, XmmReg, XmmRm,
};
use vdec_x86::{
    X86Frontend, X86Instr, X86Loc, X86RawId, decode_x86_stream, emit_x86_v4_certs, lift_x86_v4,
    sysv_c_abi,
};

/// Stress Function 1 (`39` bytes): `x86_ct_upper_loop(rdi = buf, rsi = len)`.
///
/// ```text
/// 0x00: 31 C9              xor    ecx, ecx
/// 0x02: 48 39 F1           cmp    rcx, rsi        ; loop header
/// 0x05: 73 1F              jae    0x26            ; done
/// 0x07: 8A 07              mov    al, byte [rdi]  ; partial-reg write -> InsertBits(W64, 0, 8)
/// 0x09: 0F B6 C0           movzx  eax, al         ; Trunc(W64->W8) -> folded by PartialRegInsertFold
/// 0x0C: 89 C2              mov    edx, eax
/// 0x0E: 83 EA 61           sub    edx, 0x61       ; byte - 'a'
/// 0x11: 83 FA 1A           cmp    edx, 0x1A       ; unsigned < 26? (CF = 1 iff 'a'..'z')
/// 0x14: 44 8D 40 E0        lea    r8d, [rax-0x20] ; uppercase candidate (flags preserved)
/// 0x18: 41 0F 42 C0        cmovb  eax, r8d        ; branchless CT select on CF
/// 0x1C: 88 07              mov    byte [rdi], al  ; 8-bit storeback
/// 0x1E: 48 FF C7           inc    rdi
/// 0x21: 48 FF C1           inc    rcx
/// 0x24: EB DC              jmp    0x02            ; back-edge (-36)
/// 0x26: C3                 ret
/// ```
const X86_CT_UPPER_LOOP_BYTES: &[u8] = &[
    0x31, 0xC9, // xor ecx, ecx
    0x48, 0x39, 0xF1, // cmp rcx, rsi
    0x73, 0x1F, // jae +0x1F (-> 0x26)
    0x8A, 0x07, // mov al, byte ptr [rdi]
    0x0F, 0xB6, 0xC0, // movzx eax, al
    0x89, 0xC2, // mov edx, eax
    0x83, 0xEA, 0x61, // sub edx, 0x61
    0x83, 0xFA, 0x1A, // cmp edx, 0x1A
    0x44, 0x8D, 0x40, 0xE0, // lea r8d, [rax - 0x20]
    0x41, 0x0F, 0x42, 0xC0, // cmovb eax, r8d
    0x88, 0x07, // mov byte ptr [rdi], al
    0x48, 0xFF, 0xC7, // inc rdi
    0x48, 0xFF, 0xC1, // inc rcx
    0xEB, 0xDC, // jmp -0x24 (-> 0x02)
    0xC3, // ret
];

/// Stress Function 2 (`41` bytes): `x86_mem_rmw_rep_memcpy(rdi = dst, rsi = src, rdx = counterPtr, rcx = qwordCount, xmm1 = mask)`.
///
/// ```text
/// 0x00: 53                 push   rbx             ; SP -= 8
/// 0x01: 48 83 EC 10        sub    rsp, 16         ; SP -= 16 (netDelta = -24, multi-SP prologue)
/// 0x05: 66 0F 6F 06        movdqa xmm0, [rsi]     ; align16 Assert #1 + 128-bit load
/// 0x09: 66 0F EF C1        pxor   xmm0, xmm1      ; constant-time (RawTiming::DitSafe)
/// 0x0D: 66 0F 7F 07        movdqa [rdi], xmm0     ; align16 Assert #2 + 128-bit store
/// 0x11: 48 83 C6 10        add    rsi, 16
/// 0x15: 48 83 C7 10        add    rdi, 16
/// 0x19: F3 48 A5           rep    movsq           ; 1-block self-loop + loop-header cutpoint
/// 0x1C: B8 10 00 00 00     mov    eax, 16
/// 0x21: 01 02              add    [rdx], eax      ; RMW: Load(W32) + Add(W32) + Store(W32) + flags
/// 0x23: 48 83 C4 10        add    rsp, 16
/// 0x27: 5B                 pop    rbx
/// 0x28: C3                 ret
/// ```
const X86_MEM_RMW_REP_MEMCPY_BYTES: &[u8] = &[
    0x53, // push rbx
    0x48, 0x83, 0xEC, 0x10, // sub rsp, 16
    0x66, 0x0F, 0x6F, 0x06, // movdqa xmm0, [rsi]
    0x66, 0x0F, 0xEF, 0xC1, // pxor xmm0, xmm1
    0x66, 0x0F, 0x7F, 0x07, // movdqa [rdi], xmm0
    0x48, 0x83, 0xC6, 0x10, // add rsi, 16
    0x48, 0x83, 0xC7, 0x10, // add rdi, 16
    0xF3, 0x48, 0xA5, // rep movsq
    0xB8, 0x10, 0x00, 0x00, 0x00, // mov eax, 16
    0x01, 0x02, // add [rdx], eax
    0x48, 0x83, 0xC4, 0x10, // add rsp, 16
    0x5B, // pop rbx
    0xC3, // ret
];

/// Stress Function 3 (`20` bytes): `x86_div_mod_and_syscall_write`.
///
/// ```text
/// 0x00: 48 85 C9           test   rcx, rcx
/// 0x03: 74 0C              jz     0x11            ; err_exit
/// 0x05: 48 F7 F1           div    rcx             ; 128/64 div: Assert + DivOp + kills all flags
/// 0x08: 48 FF C0           inc    rax             ; flag tri-state: updates PF/AF/ZF/SF/OF, preserves CF
/// 0x0B: 48 D3 E0           shl    rax, cl         ; flag tri-state: conditional flag preservation on cl&63==0
/// 0x0E: 0F 05              syscall                ; 6-arg Op::Syscall -> rax, kills rcx & r11
/// 0x10: C3                 ret
/// 0x11: 31 C0              xor    eax, eax        ; err_exit
/// 0x13: C3                 ret
/// ```
const X86_DIV_MOD_AND_SYSCALL_WRITE_BYTES: &[u8] = &[
    0x48, 0x85, 0xC9, // test rcx, rcx
    0x74, 0x0C, // jz +0x0C (-> 0x11)
    0x48, 0xF7, 0xF1, // div rcx
    0x48, 0xFF, 0xC0, // inc rax
    0x48, 0xD3, 0xE0, // shl rax, cl
    0x0F, 0x05, // syscall
    0xC3, // ret
    0x31, 0xC0, // xor eax, eax
    0xC3, // ret
];

/// Stress Function 4 (`38` bytes): `x86_uleb128(rdi = ptr) -> (rax = val, rdx = n)`.
///
/// Exact 38-byte machine-code stream matching `x86Uleb128Bytes` in
/// `ProofLib/X86/V4/Portable/X86Instances.lean`:
///
/// ```text
/// B0 (0x00..0x05, 3 insns):
///   0x00: 31 C0                 xor    eax, eax
///   0x02: 31 C9                 xor    ecx, ecx
///   0x04: 31 D2                 xor    edx, edx
/// B1 (0x06..0x24, 9 insns, loop header):
///   0x06: 44 0F B6 04 17        movzx  r8d, byte ptr [rdi + rdx*1]
///   0x0B: 45 89 C1              mov    r9d, r8d
///   0x0E: 41 83 E0 7F           and    r8d, 0x7F
///   0x12: 49 D3 E0              shl    r8, cl
///   0x15: 4C 09 C0              or     rax, r8
///   0x18: 48 FF C2              inc    rdx
///   0x1B: 48 83 C1 07           add    rcx, 7
///   0x1F: 41 F6 C1 80           test   r9b, 0x80
///   0x23: 75 E1                 jne    0x06          ; back-edge (-0x1F)
/// B2 (0x25, 1 insn):
///   0x25: C3                    ret
/// ```
const X86_ULEB128_PORTABLE_BYTES: &[u8] = &[
    0x31, 0xC0, 0x31, 0xC9, 0x31, 0xD2,
    0x44, 0x0F, 0xB6, 0x04, 0x17, 0x45, 0x89, 0xC1,
    0x41, 0x83, 0xE0, 0x7F, 0x49, 0xD3, 0xE0, 0x4C, 0x09, 0xC0,
    0x48, 0xFF, 0xC2, 0x48, 0x83, 0xC1, 0x07,
    0x41, 0xF6, 0xC1, 0x80, 0x75, 0xE1, 0xC3,
];

fn gate1_emit_cfg(
    namespace: &str,
    fn_ident: &str,
    leak_model: LeakModel,
    shards: usize,
) -> V4EmitConfig {
    vdec_x86::x86_v4_emit_config(
        namespace,
        fn_ident,
        leak_model,
        shards,
        format!("{namespace}Cert1"),
    )
}

fn mem_base(reg: Reg64, disp: i64) -> MemAddr {
    MemAddr {
        seg: SegReg::None,
        base: Some(reg),
        index: None,
        disp,
        rip_rel: false,
        addr32: false,
    }
}

#[test]
fn gate1_stress1_x86_ct_upper_loop() {
    let decoded = decode_x86_stream(X86_CT_UPPER_LOOP_BYTES).expect("decode x86_ct_upper_loop");
    assert_eq!(decoded.len(), 15);
    assert_eq!(decoded[0].instr, X86Instr::Alu {
        op: AluOp::Xor,
        sz: OpSize::D32,
        dst: RmOperand::Reg64(Reg64::Rcx),
        src: Operand::Rm(RmOperand::Reg64(Reg64::Rcx)),
    });
    assert_eq!(decoded[1].instr, X86Instr::Alu {
        op: AluOp::Cmp,
        sz: OpSize::Q64,
        dst: RmOperand::Reg64(Reg64::Rcx),
        src: Operand::Rm(RmOperand::Reg64(Reg64::Rsi)),
    });
    assert_eq!(decoded[2].instr, X86Instr::JccRel {
        cc: CondCode::Ae,
        disp: 0x1F,
    });
    assert_eq!(decoded[3].instr, X86Instr::Mov {
        sz: OpSize::B8,
        dst: RmOperand::Reg8(Reg8::Low(Reg64::Rax)),
        src: Operand::Rm(RmOperand::Mem(mem_base(Reg64::Rdi, 0))),
    });
    assert_eq!(decoded[4].instr, X86Instr::Movzx {
        dst_sz: OpSize::D32,
        src_sz: OpSize::B8,
        dst: Reg64::Rax,
        src: RmOperand::Reg8(Reg8::Low(Reg64::Rax)),
    });
    assert_eq!(decoded[8].instr, X86Instr::Lea {
        sz: OpSize::D32,
        dst: Reg64::R8,
        addr: mem_base(Reg64::Rax, -0x20),
    });
    assert_eq!(decoded[9].instr, X86Instr::Cmovcc {
        cc: CondCode::B,
        sz: OpSize::D32,
        dst: Reg64::Rax,
        src: RmOperand::Reg64(Reg64::R8),
    });
    assert_eq!(decoded[10].instr, X86Instr::Mov {
        sz: OpSize::B8,
        dst: RmOperand::Mem(mem_base(Reg64::Rdi, 0)),
        src: Operand::Rm(RmOperand::Reg8(Reg8::Low(Reg64::Rax))),
    });
    assert_eq!(decoded[13].instr, X86Instr::JmpRel { disp: -0x24 });
    assert_eq!(decoded[14].instr, X86Instr::Ret { imm16: 0 });

    let cc_reg = CallConvRegistry::new();
    for lm in [LeakModel::Erased, LeakModel::Traced] {
        let out = lift_x86_v4(
            "x86_ct_upper_loop",
            X86_CT_UPPER_LOOP_BYTES,
            0,
            &[],
            Some(sysv_c_abi("ct_upper_cc", 2, 0, 0, 0)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                param_names: vec![Some("buf".to_string()), Some("len".to_string())],
                ..V4LiftConfig::default()
            },
        )
        .expect("lift x86_ct_upper_loop");

        // Multi-block CFG:
        //   B0 (0x00): prologue (`xor ecx, ecx`) -> Br B1
        //   B1 (0x02): loop header (`cmp rcx, rsi; jae 0x26`) -> CondBr (B3 / B2)
        //   B2 (0x07): CT loop body (`mov al, [rdi] ... cmovb ... jmp 0x02`) -> Br B1
        //   B3 (0x26): exit (`ret`) -> Ret
        assert_eq!(out.l1_fn.blocks.len(), 4);
        assert_eq!(out.mach_cfg.blocks[1].start_off, 0x02);
        assert_eq!(out.mach_cfg.blocks[2].start_off, 0x07);
        assert_eq!(out.mach_cfg.blocks[3].start_off, 0x26);
        assert!(
            out.cutpoints.loop_headers.contains(&1),
            "expected loop header cutpoint at block 1, got {:?}",
            out.cutpoints.loop_headers
        );
        assert!(out.cutpoints.cutpoints.contains(&1));

        // Loop body (block 2) is strictly branchless (`Term::Br` back to block 1),
        // uses `Select(W32)` for `cmovb`, and emits `InsertBits(W64, 0, 8)` in L1.
        let l1_body = &out.l1_fn.blocks[2];
        assert!(matches!(l1_body.term, Term::Br { target: 1, .. }));
        assert!(l1_body.stmts.iter().any(|s| matches!(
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
        assert!(l1_body.stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Select(Ty::Int(W::W32)),
                ..
            }
        )));
        assert!(l1_body.stmts.iter().any(|s| matches!(
            s.op,
            Op::Load { w: MemW::W8, .. }
        )));
        assert!(l1_body.stmts.iter().any(|s| matches!(
            s.op,
            Op::Store { w: MemW::W8, .. }
        )));

        // L2 folds partial-register `InsertBits` + `Trunc(W64->W8)` cleanly!
        assert!(
            out.l2_plan
                .passes
                .iter()
                .any(|p| p.pass == L2PassKind::PartialRegInsertFold && p.rewrites >= 1),
            "expected PartialRegInsertFold to fire on mov al, [rdi] + movzx eax, al; plan={:?}",
            out.l2_plan
        );
        // L2 also folds `jae` (`BoolNot`) on block 1's `CondBr`.
        assert!(
            out.l2_plan
                .passes
                .iter()
                .any(|p| p.pass == L2PassKind::ExplodedFlagCmpFusion && p.rewrites >= 1)
        );

        // Constant-time / leakage analysis:
        // - Zero `VarTime` ops (`ct_admissible() == true`)
        // - Zero division sites, zero indirect jumps
        // - Exactly 1 branch site in the entire function (block 1 loop bound `rcx <u rsi`),
        //   ZERO branches inside the secret-data loop body (block 2)!
        let leaks = analyze_leak_events(&out.l2_fn);
        assert!(leaks.ct_admissible());
        assert!(leaks.var_time_raw_ids.is_empty());
        assert_eq!(leaks.div_sites, 0);
        assert_eq!(leaks.ind_target_sites, 0);
        assert_eq!(
            leaks.branch_sites, 1,
            "only public loop-header branch is allowed; loop body must be branchless"
        );
        assert!(leaks.events.iter().all(|e| !matches!(
            e,
            LeakEvent::Branch { blk, .. } if *blk != 1
        )));

        // Cert 1 (single + 2-shard) and Cert 2 Lean 4 emission succeed cleanly in both modes.
        let single_certs = emit_x86_v4_certs(
            &out,
            &gate1_emit_cfg("Testing.X86.Gate1.CtUpper", "x86CtUpperLoop", lm, 1),
        );
        let c1 = single_certs.cert1_single.expect("single Cert 1");
        assert!(c1.contains("public import ProofLib.X86.V4.Arch"));
        assert!(c1.contains("x86RawTable"));
        assert!(c1.contains(lm.to_lean()));
        assert!(c1.contains("checkL0L1 x86CtUpperLoop_structuralCheck"));
        assert!(c1.contains("by\n  decide"));
        assert!(c1.contains("(.insertBits .w64 0 8)"));
        assert!(single_certs.cert2.contains("FnRefines x86V4Arch"));
        assert!(single_certs.cert2.contains("\"partialRegInsertFold\""));

        let sharded_certs = emit_x86_v4_certs(
            &out,
            &gate1_emit_cfg("Testing.X86.Gate1.CtUpper", "x86CtUpperLoop", lm, 2),
        );
        let sharded = sharded_certs.cert1_sharded.expect("2-shard Cert 1");
        assert_eq!(sharded.shards.len(), 2);
        assert!(sharded.top.contains("ListForall2.append_zipIdx"));
    }
}

#[test]
fn gate1_stress2_x86_mem_rmw_rep_memcpy() {
    let decoded =
        decode_x86_stream(X86_MEM_RMW_REP_MEMCPY_BYTES).expect("decode x86_mem_rmw_rep_memcpy");
    assert_eq!(decoded.len(), 13);
    assert_eq!(decoded[0].instr, X86Instr::Push {
        sz: OpSize::Q64,
        src: Operand::Rm(RmOperand::Reg64(Reg64::Rbx)),
    });
    assert_eq!(decoded[1].instr, X86Instr::Alu {
        op: AluOp::Sub,
        sz: OpSize::Q64,
        dst: RmOperand::Reg64(Reg64::Rsp),
        src: Operand::Imm(16),
    });
    assert_eq!(decoded[2].instr, X86Instr::SseMove128 {
        kind: SseMoveKind::Movdqa,
        dst: XmmRm::Xmm(XmmReg(0)),
        src: XmmRm::Mem(mem_base(Reg64::Rsi, 0)),
    });
    assert_eq!(decoded[3].instr, X86Instr::SseBitwise {
        op: SseBitwiseOp::Pxor,
        dst: XmmReg(0),
        src: XmmRm::Xmm(XmmReg(1)),
    });
    assert_eq!(decoded[4].instr, X86Instr::SseMove128 {
        kind: SseMoveKind::Movdqa,
        dst: XmmRm::Mem(mem_base(Reg64::Rdi, 0)),
        src: XmmRm::Xmm(XmmReg(0)),
    });
    assert_eq!(decoded[7].instr, X86Instr::Movs {
        sz: OpSize::Q64,
        rep: RepPrefix::Rep,
    });
    assert_eq!(decoded[9].instr, X86Instr::Alu {
        op: AluOp::Add,
        sz: OpSize::D32,
        dst: RmOperand::Mem(mem_base(Reg64::Rdx, 0)),
        src: Operand::Rm(RmOperand::Reg64(Reg64::Rax)),
    });
    assert_eq!(decoded[12].instr, X86Instr::Ret { imm16: 0 });

    // Verify per-instruction effect metadata on key adversarial instructions.
    let fe = X86Frontend::new();
    assert_eq!(fe.insn_effect(&decoded[2]).fault_asserts, vec![FaultKind::Align16]);
    assert_eq!(fe.insn_effect(&decoded[3]).raw_timing, Some(RawTiming::DitSafe));
    assert_eq!(fe.insn_effect(&decoded[4]).fault_asserts, vec![FaultKind::Align16]);
    assert!(fe.insn_effect(&decoded[7]).is_self_loop);
    let rmw_eff = fe.insn_effect(&decoded[9]);
    assert_eq!(rmw_eff.split_micro_ops, 4);
    for flag in X86Loc::ARITH_FLAGS {
        assert!(rmw_eff.writes.contains(&flag));
    }

    let cc_reg = CallConvRegistry::new();
    for lm in [LeakModel::Erased, LeakModel::Traced] {
        let out = lift_x86_v4(
            "x86_mem_rmw_rep_memcpy",
            X86_MEM_RMW_REP_MEMCPY_BYTES,
            0,
            &[],
            Some(sysv_c_abi("mem_rmw_rep_cc", 4, 1, 2, 0)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                param_names: vec![
                    Some("dst".to_string()),
                    Some("src".to_string()),
                    Some("counter_ptr".to_string()),
                    Some("qword_count".to_string()),
                    Some("xmm0_unused".to_string()),
                    Some("xor_mask".to_string()),
                ],
                ..V4LiftConfig::default()
            },
        )
        .expect("lift x86_mem_rmw_rep_memcpy");

        // Multi-SP-adjust prologue detected: `push rbx` (-8) + `sub rsp, 16` (-16) => netDelta = -24!
        assert!(out.mach_cfg.prologue.is_multi_sp_adjust());
        assert_eq!(out.mach_cfg.prologue.sp_deltas, vec![-8, -16]);
        assert_eq!(out.mach_cfg.prologue.total_frame_size, 24);
        assert_eq!(out.mach_cfg.prologue.saved_locs, vec![(X86Loc::Rbx, -8)]);

        // 3 blocks:
        //   B0 (0x00): prologue + movdqa/pxor/movdqa + add rsi/rdi -> Br B1
        //   B1 (0x19): `rep movsq` 1-block self-loop -> CondBr(exit=B2, loop=B1)
        //   B2 (0x1C): `mov eax, 16; add [rdx], eax; add rsp, 16; pop rbx; ret` -> Ret
        assert_eq!(out.l1_fn.blocks.len(), 3);
        assert_eq!(out.mach_cfg.blocks[1].start_off, 0x19);
        assert_eq!(out.mach_cfg.blocks[2].start_off, 0x1C);
        assert!(out.cutpoints.loop_headers.contains(&1));
        assert!(out.cutpoints.cutpoints.contains(&1));

        // Block 0: two `align16` `Op::Assert`s (movdqa load + movdqa store) + constant-time `pxor`.
        let b0_stmts = &out.l1_fn.blocks[0].stmts;
        let align_asserts = b0_stmts
            .iter()
            .filter(|s| matches!(s.op, Op::Assert { .. }))
            .count();
        assert_eq!(
            align_asserts, 2,
            "expected exactly 2 align16 asserts (movdqa load + movdqa store)"
        );
        assert!(b0_stmts.iter().any(|s| matches!(
            s.op,
            Op::Load {
                w: MemW::W128,
                ..
            }
        )));
        assert!(b0_stmts.iter().any(|s| matches!(
            s.op,
            Op::Store {
                w: MemW::W128,
                ..
            }
        )));
        assert!(b0_stmts.iter().any(|s| matches!(
            s.op,
            Op::IsaRaw { id, .. } if id == X86RawId::Pxor.id()
        )));
        let pxor_spec = out
            .l1_fn
            .lookup_raw(X86RawId::Pxor.id())
            .expect("pxor raw spec");
        assert_eq!(pxor_spec.timing, RawTiming::DitSafe);

        // Block 1: `rep movsq` 1-block self-loop (`then_blk = 2`, `else_blk = 1`).
        let b1 = &out.l1_fn.blocks[1];
        assert!(matches!(
            b1.term,
            Term::CondBr {
                then_blk: 2,
                else_blk: 1,
                ..
            }
        ));
        assert!(b1.stmts.iter().any(|s| matches!(
            s.op,
            Op::Load { w: MemW::W64, .. }
        )));
        assert!(b1.stmts.iter().any(|s| matches!(
            s.op,
            Op::Store { w: MemW::W64, .. }
        )));

        // Block 2: RMW `add [rdx], eax` splits into Load(W32) + Add(W32) + Store(W32) + flags.
        let b2_stmts = &out.l1_fn.blocks[2].stmts;
        assert!(b2_stmts.iter().any(|s| matches!(
            s.op,
            Op::Load { w: MemW::W32, .. }
        )));
        assert!(b2_stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Bin(BinOp::Add, W::W32),
                ..
            }
        )));
        assert!(b2_stmts.iter().any(|s| matches!(
            s.op,
            Op::Store { w: MemW::W32, .. }
        )));
        assert!(b2_stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Parity8,
                ..
            }
        )));

        // Entire function is `.classicCt`-admissible (`ct_admissible() == true`, zero `VarTime`).
        let leaks = analyze_leak_events(&out.l2_fn);
        assert!(leaks.ct_admissible());
        assert!(leaks.var_time_raw_ids.is_empty());

        // Cert 1 (single + 2-shard) and Cert 2 emit cleanly in both modes.
        let single_certs = emit_x86_v4_certs(
            &out,
            &gate1_emit_cfg("Testing.X86.Gate1.MemRmwRep", "x86MemRmwRepMemcpy", lm, 1),
        );
        let c1 = single_certs.cert1_single.expect("single Cert 1");
        assert!(c1.contains("public import ProofLib.X86.V4.Arch"));
        assert!(c1.contains("x86RawTable"));
        assert!(c1.contains(lm.to_lean()));
        assert!(c1.contains("Op.assert"));
        assert!(c1.contains("Op.isaRaw"));
        assert!(c1.contains("checkL0L1 x86MemRmwRepMemcpy_structuralCheck"));
        assert!(c1.contains("by\n  decide"));
        assert!(single_certs.cert2.contains("FnRefines x86V4Arch"));

        let sharded_certs = emit_x86_v4_certs(
            &out,
            &gate1_emit_cfg("Testing.X86.Gate1.MemRmwRep", "x86MemRmwRepMemcpy", lm, 2),
        );
        let sharded = sharded_certs.cert1_sharded.expect("2-shard Cert 1");
        assert_eq!(sharded.shards.len(), 2);
        assert!(sharded.top.contains("ListForall2.append_zipIdx"));
    }
}

#[test]
fn gate1_stress3_x86_div_mod_and_syscall_write() {
    let decoded = decode_x86_stream(X86_DIV_MOD_AND_SYSCALL_WRITE_BYTES)
        .expect("decode x86_div_mod_and_syscall_write");
    assert_eq!(decoded.len(), 9);
    assert_eq!(decoded[0].instr, X86Instr::Test {
        sz: OpSize::Q64,
        lhs: RmOperand::Reg64(Reg64::Rcx),
        rhs: Operand::Rm(RmOperand::Reg64(Reg64::Rcx)),
    });
    assert_eq!(decoded[1].instr, X86Instr::JccRel {
        cc: CondCode::E,
        disp: 0x0C,
    });
    assert_eq!(decoded[2].instr, X86Instr::MulDiv {
        op: MulDivOp::Div,
        sz: OpSize::Q64,
        src: RmOperand::Reg64(Reg64::Rcx),
    });
    assert_eq!(decoded[3].instr, X86Instr::Unary {
        op: UnaryOp::Inc,
        sz: OpSize::Q64,
        dst: RmOperand::Reg64(Reg64::Rax),
    });
    assert_eq!(decoded[4].instr, X86Instr::Shift {
        op: ShiftOp::Shl,
        sz: OpSize::Q64,
        dst: RmOperand::Reg64(Reg64::Rax),
        cnt: ShiftCount::Cl,
    });
    assert_eq!(decoded[5].instr, X86Instr::Syscall);
    assert_eq!(decoded[6].instr, X86Instr::Ret { imm16: 0 });
    assert_eq!(decoded[7].instr, X86Instr::Alu {
        op: AluOp::Xor,
        sz: OpSize::D32,
        dst: RmOperand::Reg64(Reg64::Rax),
        src: Operand::Rm(RmOperand::Reg64(Reg64::Rax)),
    });
    assert_eq!(decoded[8].instr, X86Instr::Ret { imm16: 0 });

    // Verify per-instruction effect metadata for `div rcx`, `inc rax`, `shl rax, cl`, `syscall`.
    let fe = X86Frontend::new();
    let div_eff = fe.insn_effect(&decoded[2]);
    assert!(div_eff.fault_asserts.contains(&FaultKind::DivByZero));
    assert!(div_eff.fault_asserts.contains(&FaultKind::DivOverflow128By64));
    for flag in X86Loc::ARITH_FLAGS {
        assert!(div_eff.kills.contains(&flag));
    }
    let inc_eff = fe.insn_effect(&decoded[3]);
    assert!(
        !inc_eff.writes.contains(&X86Loc::Cf) && !inc_eff.kills.contains(&X86Loc::Cf),
        "inc must preserve CF"
    );
    let shl_eff = fe.insn_effect(&decoded[4]);
    for flag in X86Loc::ARITH_FLAGS {
        assert!(shl_eff.reads.contains(&flag));
        assert!(shl_eff.writes.contains(&flag));
    }
    let sc_eff = fe.insn_effect(&decoded[5]);
    assert_eq!(sc_eff.kills, vec![X86Loc::Rcx, X86Loc::R11]);

    let cc_reg = CallConvRegistry::new();
    for lm in [LeakModel::Erased, LeakModel::Traced] {
        let out = lift_x86_v4(
            "x86_div_mod_and_syscall_write",
            X86_DIV_MOD_AND_SYSCALL_WRITE_BYTES,
            0,
            &[],
            Some(sysv_c_abi("div_syscall_cc", 6, 1, 0, 0)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                ..V4LiftConfig::default()
            },
        )
        .expect("lift x86_div_mod_and_syscall_write");

        // 3 blocks:
        //   B0 (0x00): `test rcx, rcx; jz err_exit` -> CondBr(then=B2, else=B1)
        //   B1 (0x05): `div rcx; inc rax; shl rax, cl; syscall; ret` -> Ret
        //   B2 (0x11): `xor eax, eax; ret` -> Ret
        assert_eq!(out.l1_fn.blocks.len(), 3);
        assert_eq!(out.mach_cfg.blocks[1].start_off, 0x05);
        assert_eq!(out.mach_cfg.blocks[2].start_off, 0x11);
        assert!(matches!(
            out.l1_fn.blocks[0].term,
            Term::CondBr {
                then_blk: 2,
                else_blk: 1,
                ..
            }
        ));

        let b1_stmts = &out.l1_fn.blocks[1].stmts;
        // 1. `div rcx` emits `Op::Assert`, `UDiv`, `URem`.
        assert!(b1_stmts.iter().any(|s| matches!(s.op, Op::Assert { .. })));
        assert!(b1_stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Bin(BinOp::UDiv, W::W64),
                ..
            }
        )));
        assert!(b1_stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Bin(BinOp::URem, W::W64),
                ..
            }
        )));

        // 2. Flag tri-state semantics (`div` kills all flags -> `inc rax` preserves killed `CF` ->
        //    `shl rax, cl` reads killed `CF` as `Undef(Bool)`, emits `Select(Bool)` conditional flag
        //    preservation and `Undef(Bool)` for OF/AF when `cl & 63 != 0`).
        let undef_bool_count = b1_stmts
            .iter()
            .filter(|s| matches!(s.op, Op::Undef(Ty::Bool)))
            .count();
        assert!(
            undef_bool_count >= 3,
            "expected >=3 Undef(Bool) (preserved-killed CF from div+inc, plus shl cl OF/AF), got {undef_bool_count}"
        );
        assert!(b1_stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Select(Ty::Bool),
                ..
            }
        )));

        // 3. `syscall` emits 6-arg `Op::Syscall`.
        assert!(b1_stmts.iter().any(|s| matches!(
            &s.op,
            Op::Syscall { args, .. } if args.len() == 6
        )));

        // In `Traced` mode, `URem` / `UDiv` cannot be DCE'd and `analyze_leak_events` reports `DivOp`!
        let leaks = analyze_leak_events(&out.l2_fn);
        assert!(leaks.div_sites >= 1);
        assert!(
            leaks
                .events
                .iter()
                .any(|e| matches!(e, LeakEvent::DivOp { w: W::W64, signed: false, .. }))
        );
        assert_eq!(leaks.branch_sites, 1);

        // In `Erased` mode, dead `URem` (unused `rdx` since `syscall` reads `rdx` BEFORE? Wait:
        // `syscall` DOES read `rdx` as arg #3! So both `UDiv` and `URem` are live!).
        // Verify both `UDiv` and `URem` remain live in L2 in both modes because `rax` feeds
        // `inc`/`shl`/`syscall nr` and `rdx` (remainder) feeds `syscall` arg #3.
        assert!(out.l2_fn.blocks[1].stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Bin(BinOp::UDiv, W::W64),
                ..
            }
        )));
        assert!(out.l2_fn.blocks[1].stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Bin(BinOp::URem, W::W64),
                ..
            }
        )));

        // Cert 1 (single + 2-shard) and Cert 2 emit cleanly in both modes.
        let single_certs = emit_x86_v4_certs(
            &out,
            &gate1_emit_cfg(
                "Testing.X86.Gate1.DivSyscall",
                "x86DivModAndSyscallWrite",
                lm,
                1,
            ),
        );
        let c1 = single_certs.cert1_single.expect("single Cert 1");
        assert!(c1.contains("public import ProofLib.X86.V4.Arch"));
        assert!(c1.contains("x86RawTable"));
        assert!(c1.contains(lm.to_lean()));
        assert!(c1.contains("Op.assert"));
        assert!(c1.contains("Op.syscall"));
        assert!(c1.contains("checkL0L1 x86DivModAndSyscallWrite_structuralCheck"));
        assert!(c1.contains("by\n  decide"));
        assert!(single_certs.cert2.contains("FnRefines x86V4Arch"));

        let sharded_certs = emit_x86_v4_certs(
            &out,
            &gate1_emit_cfg(
                "Testing.X86.Gate1.DivSyscall",
                "x86DivModAndSyscallWrite",
                lm,
                2,
            ),
        );
        let sharded = sharded_certs.cert1_sharded.expect("2-shard Cert 1");
        assert_eq!(sharded.shards.len(), 2);
        assert!(sharded.top.contains("ListForall2.append_zipIdx"));
    }
}

#[test]
fn gate1_stress4_x86_uleb128_portable() {
    assert_eq!(X86_ULEB128_PORTABLE_BYTES.len(), 38);
    let decoded =
        decode_x86_stream(X86_ULEB128_PORTABLE_BYTES).expect("decode x86_uleb128_portable");
    assert_eq!(decoded.len(), 13);

    // Exact instruction-by-instruction cross-check against `x86Uleb128Spec` in
    // `ProofLib/X86/V4/Portable/X86Instances.lean`.
    let expected: &[(u64, usize, X86Instr)] = &[
        (
            0x00,
            2,
            X86Instr::Alu {
                op: AluOp::Xor,
                sz: OpSize::D32,
                dst: RmOperand::Reg64(Reg64::Rax),
                src: Operand::Rm(RmOperand::Reg64(Reg64::Rax)),
            },
        ),
        (
            0x02,
            2,
            X86Instr::Alu {
                op: AluOp::Xor,
                sz: OpSize::D32,
                dst: RmOperand::Reg64(Reg64::Rcx),
                src: Operand::Rm(RmOperand::Reg64(Reg64::Rcx)),
            },
        ),
        (
            0x04,
            2,
            X86Instr::Alu {
                op: AluOp::Xor,
                sz: OpSize::D32,
                dst: RmOperand::Reg64(Reg64::Rdx),
                src: Operand::Rm(RmOperand::Reg64(Reg64::Rdx)),
            },
        ),
        (
            0x06,
            5,
            X86Instr::Movzx {
                dst_sz: OpSize::D32,
                src_sz: OpSize::B8,
                dst: Reg64::R8,
                src: RmOperand::Mem(MemAddr {
                    seg: SegReg::None,
                    base: Some(Reg64::Rdi),
                    index: Some((Reg64::Rdx, Scale::S1)),
                    disp: 0,
                    rip_rel: false,
                    addr32: false,
                }),
            },
        ),
        (
            0x0B,
            3,
            X86Instr::Mov {
                sz: OpSize::D32,
                dst: RmOperand::Reg64(Reg64::R9),
                src: Operand::Rm(RmOperand::Reg64(Reg64::R8)),
            },
        ),
        (
            0x0E,
            4,
            X86Instr::Alu {
                op: AluOp::And,
                sz: OpSize::D32,
                dst: RmOperand::Reg64(Reg64::R8),
                src: Operand::Imm(0x7F),
            },
        ),
        (
            0x12,
            3,
            X86Instr::Shift {
                op: ShiftOp::Shl,
                sz: OpSize::Q64,
                dst: RmOperand::Reg64(Reg64::R8),
                cnt: ShiftCount::Cl,
            },
        ),
        (
            0x15,
            3,
            X86Instr::Alu {
                op: AluOp::Or,
                sz: OpSize::Q64,
                dst: RmOperand::Reg64(Reg64::Rax),
                src: Operand::Rm(RmOperand::Reg64(Reg64::R8)),
            },
        ),
        (
            0x18,
            3,
            X86Instr::Unary {
                op: UnaryOp::Inc,
                sz: OpSize::Q64,
                dst: RmOperand::Reg64(Reg64::Rdx),
            },
        ),
        (
            0x1B,
            4,
            X86Instr::Alu {
                op: AluOp::Add,
                sz: OpSize::Q64,
                dst: RmOperand::Reg64(Reg64::Rcx),
                src: Operand::Imm(7),
            },
        ),
        (
            0x1F,
            4,
            X86Instr::Test {
                sz: OpSize::B8,
                lhs: RmOperand::Reg8(Reg8::Low(Reg64::R9)),
                rhs: Operand::Imm(0x80),
            },
        ),
        (
            0x23,
            2,
            X86Instr::JccRel {
                cc: CondCode::Ne,
                disp: -0x1F,
            },
        ),
        (0x25, 1, X86Instr::Ret { imm16: 0 }),
    ];

    for (i, (off, len, instr)) in expected.iter().enumerate() {
        assert_eq!(decoded[i].off, *off, "insn[{i}] offset mismatch");
        assert_eq!(usize::from(decoded[i].len), *len, "insn[{i}] byte length mismatch");
        assert_eq!(decoded[i].instr, *instr, "insn[{i}] decode mismatch");
    }

    let cc_reg = CallConvRegistry::new();

    for lm in [LeakModel::Erased, LeakModel::Traced] {
        let out = lift_x86_v4(
            "x86_uleb128",
            X86_ULEB128_PORTABLE_BYTES,
            0,
            &[],
            Some(sysv_c_abi("uleb128_cc", 1, 2, 0, 0)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                param_names: vec![Some("ptr".to_string())],
                ..V4LiftConfig::default()
            },
        )
        .expect("lift x86_uleb128_portable");

        // 3 CFG blocks:
        //   B0 (0x00, 3 insns): xor eax/ecx/edx -> Br B1
        //   B1 (0x06, 9 insns): loop header + ULEB128 byte decode -> CondBr (B1 / B2)
        //   B2 (0x25, 1 insn):  ret (rax = val, rdx = n)
        assert_eq!(out.mach_cfg.blocks.len(), 3);
        assert_eq!(out.l1_fn.blocks.len(), 3);
        assert_eq!(out.mach_cfg.blocks[0].start_off, 0x00);
        assert_eq!(out.mach_cfg.blocks[0].insns.len(), 3);
        assert_eq!(out.mach_cfg.blocks[1].start_off, 0x06);
        assert_eq!(out.mach_cfg.blocks[1].insns.len(), 9);
        assert_eq!(out.mach_cfg.blocks[2].start_off, 0x25);
        assert_eq!(out.mach_cfg.blocks[2].insns.len(), 1);

        // Loop-header cutpoint at B1.
        assert!(
            out.cutpoints.loop_headers.contains(&1),
            "expected loop header cutpoint at block 1, got {:?}",
            out.cutpoints.loop_headers
        );
        assert!(out.cutpoints.cutpoints.contains(&1));

        // Explicit `V4Fn::check_wf` passes on both L1 and L2.
        out.l1_fn.check_wf().expect("x86_uleb128 L1 check_wf");
        out.l2_fn.check_wf().expect("x86_uleb128 L2 check_wf");

        // Verify key lowered L1 ops in B1 (`movzx r8d, [rdi+rdx]`, `shl r8, cl`, `or rax, r8`,
        // `test r9b, 0x80`, `jne 0x06`) and B2 (`ret` returning 2 values: `rax`, `rdx`).
        let l1_b1 = &out.l1_fn.blocks[1];
        assert!(matches!(
            l1_b1.term,
            Term::CondBr {
                then_blk: 1,
                else_blk: 2,
                ..
            }
        ));
        assert!(l1_b1.stmts.iter().any(|s| matches!(
            s.op,
            Op::Load { w: MemW::W8, .. }
        )));
        assert!(l1_b1.stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Zext {
                    src: W::W8,
                    dst: W::W64
                },
                ..
            }
        )));
        assert!(l1_b1.stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Bin(BinOp::Shl, W::W64),
                ..
            }
        )));
        assert!(l1_b1.stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Bin(BinOp::Or, W::W64),
                ..
            }
        )));
        assert!(l1_b1.stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Bin(BinOp::And, W::W8),
                ..
            }
        )));
        assert!(matches!(
            &out.l1_fn.blocks[2].term,
            Term::Ret { vals } if vals.len() == 2
        ));

        // L2 canonicalization fires `ExplodedFlagCmpFusion` (inverting `jne`'s `BoolNot zf` ->
        // swapped `CondBr` / fused `Ne` comparison) and `Dce` (dropping dead flags/sub-ops).
        assert!(
            out.l2_plan
                .passes
                .iter()
                .any(|p| p.pass == L2PassKind::ExplodedFlagCmpFusion && p.rewrites >= 1),
            "expected ExplodedFlagCmpFusion on `test r9b, 0x80; jne`; plan={:?}",
            out.l2_plan
        );
        assert!(
            out.l2_plan
                .passes
                .iter()
                .any(|p| p.pass == L2PassKind::DeadCodeElim && p.rewrites >= 1),
            "expected DeadCodeElim to drop dead flag computations in x86_uleb128; plan={:?}",
            out.l2_plan
        );
        let l1_ops: usize = out.l1_fn.blocks.iter().map(|b| b.stmts.len()).sum();
        let l2_ops: usize = out.l2_fn.blocks.iter().map(|b| b.stmts.len()).sum();
        assert!(
            l2_ops < l1_ops,
            "expected L2 canonicalization to shrink x86_uleb128 ({l2_ops} < {l1_ops})"
        );

        // Leakage analysis: no variable-time ops, no division, no indirect jumps, 1 branch (`jne`).
        let leaks = analyze_leak_events(&out.l2_fn);
        assert!(leaks.ct_admissible());
        assert!(leaks.var_time_raw_ids.is_empty());
        assert_eq!(leaks.div_sites, 0);
        assert_eq!(leaks.ind_target_sites, 0);
        assert_eq!(leaks.branch_sites, 1);

        // Cert 1 (single + balanced 2-shard) and Cert 2 emit cleanly in both modes.
        let single_certs = emit_x86_v4_certs(
            &out,
            &gate1_emit_cfg("Testing.X86.Gate1.Uleb128", "x86Uleb128", lm, 1),
        );
        let c1 = single_certs.cert1_single.expect("single Cert 1");
        assert!(c1.contains("public import ProofLib.X86.V4.Arch"));
        assert!(c1.contains("x86RawTable"));
        assert!(c1.contains("callerReturnSlot := true"));
        assert!(c1.contains(lm.to_lean()));
        assert!(c1.contains("checkL0L1 x86Uleb128_structuralCheck"));
        assert!(c1.contains("by\n  decide"));
        assert!(single_certs.cert2.contains("FnRefines x86V4Arch"));
        assert!(single_certs.cert2.contains("x86Uleb128_l2_wf"));

        let sharded_certs = emit_x86_v4_certs(
            &out,
            &gate1_emit_cfg("Testing.X86.Gate1.Uleb128", "x86Uleb128", lm, 2),
        );
        let sharded = sharded_certs.cert1_sharded.expect("2-shard Cert 1");
        assert_eq!(sharded.shards.len(), 2);
        assert!(sharded.top.contains("ListForall2.append_zipIdx"));
        assert!(sharded.top.contains("x86Uleb128_l1_wf"));
    }
}
