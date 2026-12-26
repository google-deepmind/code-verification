// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Comprehensive emitter-alignment integration tests for `vdec-x86` against
//! the landed `ProofLib.Core.V4` and `ProofLib.X86.V4` Lean 4 contracts.
//!
//! Mirrors `tools/vdec/vdec-arm64/tests/v4_emitter_alignment.rs` and verifies:
//! 1. Architecture binding alignment (`ProofLib.X86.V4.Arch`, `x86V4Arch`, `X86.SepProp`,
//!    `X86Loc.gpr`/`.xmm`/`.flag`, `x86RawTable` indices `0..=2` matching `rawPxor`/`rawBsf64`/
//!    `rawAddsd` and `x86RawEntries`, `callerReturnSlot := true`, `List (BitVec 8)` L0 bytes).
//! 2. All key x86-64 CISC shapes (`add [rdi], eax`, `mov al, bl`, `mov ah, bl`, `mov ax, bx`,
//!    `rep movsq`, multi-SP prologue, `div rcx`, `movaps`/`movdqa` + `pxor`, `bsf`, `addsd`
//!    reg+mem, `syscall`) under both `LeakModel::Erased` and `LeakModel::Traced`.
//! 3. All 4 Gate 1 stress functions (`x86_ct_upper_loop`, `x86_mem_rmw_rep_memcpy`,
//!    `x86_div_mod_and_syscall_write`, `x86_uleb128` portable DWARF decoder) emitting single-file
//!    Cert 1, balanced sharded Cert 1 (`checkL0L1Slice` + `ListForall2.append_zipIdx`), and Cert 2
//!    (`V4Fn.wf x86RawTable`, `FnRefines x86V4Arch`, `OriginMem` hints, `L2Hints`/`checkRaise`
//!    compatibility), plus Track T2 parity (`decode_cfg_with_cc` noreturn calls, `insn_effect_in_cfg`
//!    + `exit_live_out` tail-call liveness, and `auto_max_rec_depth_for_fn`).
//! 4. Lean 4.35 `module` hygiene across every emitted file (Apache header, `module`, zero
//!    `import all`, zero blanket `public section`, private shard imports, balanced delimiters).

use vdec_core::call_conv::CallConvRegistry;
use vdec_core::emit_v4::V4EmittedCerts;
use vdec_core::ir::{BinOp, CorePureOp, Op, RawEffect, RawTiming, Term, Ty, W};
use vdec_core::isa::{IsaFrontend, RelocInfo, V4LiftConfig};
use vdec_core::leak::{LeakEvent, LeakModel, analyze_leak_events};
use vdec_core::origins::OriginKind;
use vdec_core::passes::L2PassKind;
use vdec_x86::{
    X86Frontend, X86Loc, X86RawId, decode_x86_insn, emit_x86_v4_certs, lift_x86_v4, sysv_c_abi,
    x86_raw_island_table, x86_v4_emit_config,
};

/// Gate 1 Stress #1: `x86_ct_upper_loop(rdi = buf, rsi = len)` (39 bytes, 15 insns, 4 blocks).
const X86_CT_UPPER_LOOP_BYTES: &[u8] = &[
    0x31, 0xC9, // xor ecx, ecx
    0x48, 0x39, 0xF1, // cmp rcx, rsi
    0x73, 0x1F, // jae +0x1F
    0x8A, 0x07, // mov al, byte [rdi]
    0x0F, 0xB6, 0xC0, // movzx eax, al
    0x89, 0xC2, // mov edx, eax
    0x83, 0xEA, 0x61, // sub edx, 0x61
    0x83, 0xFA, 0x1A, // cmp edx, 0x1A
    0x44, 0x8D, 0x40, 0xE0, // lea r8d, [rax - 0x20]
    0x41, 0x0F, 0x42, 0xC0, // cmovb eax, r8d
    0x88, 0x07, // mov byte [rdi], al
    0x48, 0xFF, 0xC7, // inc rdi
    0x48, 0xFF, 0xC1, // inc rcx
    0xEB, 0xDC, // jmp -0x24
    0xC3, // ret
];

/// Gate 1 Stress #2: `x86_mem_rmw_rep_memcpy` (40 bytes, 13 insns, 3 blocks).
const X86_MEM_RMW_REP_MEMCPY_BYTES: &[u8] = &[
    0x53, // push rbx
    0x48, 0x83, 0xEC, 0x10, // sub rsp, 16
    0x66, 0x0F, 0x6F, 0x06, // movdqa xmm0, [rsi]
    0x66, 0x0F, 0xEF, 0xC0, // pxor xmm0, xmm0
    0x0F, 0x29, 0x04, 0x24, // movaps [rsp], xmm0
    0xFC, // cld
    0xF3, 0x48, 0xA5, // rep movsq
    0x01, 0x07, // add [rdi], eax
    0x8B, 0x44, 0x24, 0x00, // mov eax, [rsp+0]
    0x48, 0x83, 0xC4, 0x10, // add rsp, 16
    0x5B, // pop rbx
    0xC3, // ret
];

/// Gate 1 Stress #3: `x86_div_mod_and_syscall_write` (20 bytes, 9 insns, 3 blocks).
const X86_DIV_MOD_AND_SYSCALL_WRITE_BYTES: &[u8] = &[
    0x48, 0x85, 0xC9, // test rcx, rcx
    0x74, 0x0C, // jz +0x0C
    0x48, 0xF7, 0xF1, // div rcx
    0x48, 0xFF, 0xC0, // inc rax
    0x48, 0xD3, 0xE0, // shl rax, cl
    0x0F, 0x05, // syscall
    0xC3, // ret
    0x31, 0xC0, // xor eax, eax
    0xC3, // ret
];

/// Gate 1 Stress #4: `x86_uleb128(rdi = ptr) -> (rax = val, rdx = n)` (38 bytes, 13 insns, 3 blocks).
/// Exact machine-code array matching `x86Uleb128Bytes` in `ProofLib/X86/V4/Portable/X86Instances.lean`.
const X86_ULEB128_PORTABLE_BYTES: &[u8] = &[
    0x31, 0xC0, 0x31, 0xC9, 0x31, 0xD2,
    0x44, 0x0F, 0xB6, 0x04, 0x17, 0x45, 0x89, 0xC1,
    0x41, 0x83, 0xE0, 0x7F, 0x49, 0xD3, 0xE0, 0x4C, 0x09, 0xC0,
    0x48, 0xFF, 0xC2, 0x48, 0x83, 0xC1, 0x07,
    0x41, 0xF6, 0xC1, 0x80, 0x75, 0xE1, 0xC3,
];

/// Extract declarations inside `namespace <ns> ... end <ns>` (stripping `open ...`).
fn extract_namespace_decls(lean_src: &str, ns: &str) -> String {
    let start_marker = format!("namespace {ns}\n");
    let end_marker = format!("end {ns}");
    let start = lean_src
        .find(&start_marker)
        .unwrap_or_else(|| panic!("missing `{start_marker}` in emitted Lean"))
        + start_marker.len();
    let end = lean_src[start..]
        .find(&end_marker)
        .unwrap_or_else(|| panic!("missing `{end_marker}` in emitted Lean"))
        + start;
    let body = &lean_src[start..end];
    let mut out = String::new();
    for line in body.lines() {
        if line.starts_with("open ") {
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out.trim().to_string()
}

/// Assert Lean 4.35 `module` hygiene, zero Arm64/legacy drift, and balanced delimiters.
fn assert_lean_module_hygiene(src: &str, label: &str) {
    assert!(
        src.contains("Apache License, Version 2.0"),
        "{label}: missing Apache 2.0 header"
    );
    assert!(
        src.contains("\nmodule\n"),
        "{label}: missing Lean 4.35 `module` header"
    );
    assert!(
        !src.contains("import all "),
        "{label}: forbidden `import all` detected"
    );
    assert!(
        !src.contains("public section"),
        "{label}: forbidden blanket `public section` detected"
    );
    assert!(
        !src.contains("X86V4.arch"),
        "{label}: stale pre-T1 `X86V4.arch` identifier detected"
    );
    assert!(
        !src.contains("Arm64"),
        "{label}: unexpected `Arm64` leakage in x86-64 emitted module"
    );

    let mut paren: i32 = 0;
    let mut bracket: i32 = 0;
    let mut brace: i32 = 0;
    let mut in_block_comment = false;
    let mut in_str = false;
    for line in src.lines() {
        let bytes = line.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if in_block_comment {
                if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                    in_block_comment = false;
                    i += 2;
                    continue;
                }
                i += 1;
                continue;
            }
            if !in_str && i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                in_block_comment = true;
                i += 2;
                continue;
            }
            if !in_str && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
                break;
            }
            if bytes[i] == b'"' && (i == 0 || bytes[i - 1] != b'\\') {
                in_str = !in_str;
                i += 1;
                continue;
            }
            if !in_str {
                match bytes[i] {
                    b'(' => paren += 1,
                    b')' => paren -= 1,
                    b'[' => bracket += 1,
                    b']' => bracket -= 1,
                    b'{' => brace += 1,
                    b'}' => brace -= 1,
                    _ => {}
                }
                assert!(paren >= 0, "{label}: unmatched `)` on line: {line}");
                assert!(bracket >= 0, "{label}: unmatched `]` on line: {line}");
                assert!(brace >= 0, "{label}: unmatched `}}` on line: {line}");
            }
            i += 1;
        }
    }
    assert_eq!(paren, 0, "{label}: unbalanced parentheses");
    assert_eq!(bracket, 0, "{label}: unbalanced brackets");
    assert_eq!(brace, 0, "{label}: unbalanced braces");
}

fn assert_emitted_certs_aligned(
    certs: &V4EmittedCerts,
    fn_ident: &str,
    lm: LeakModel,
    expect_sharded: Option<usize>,
    expect_refl: bool,
) {
    if let Some(expected_shards) = expect_sharded {
        assert!(certs.cert1_single.is_none());
        let bundle = certs
            .cert1_sharded
            .as_ref()
            .expect("expected sharded Cert 1 bundle");
        assert_eq!(bundle.shards.len(), expected_shards);
        assert_lean_module_hygiene(&bundle.meta, &format!("{fn_ident}.Meta"));
        assert!(bundle.meta.contains("public import ProofLib.X86.V4.Arch"));
        assert!(
            bundle
                .meta
                .contains("open ProofLib.V4 ProofLib.V4.L1 ProofLib.X86.V4")
        );
        assert!(
            bundle
                .meta
                .contains(&format!("def {fn_ident}_l0 : MachCFG (List (BitVec 8))"))
        );
        assert!(bundle.meta.contains("callerReturnSlot := true"));
        assert!(bundle.meta.contains("x86RawTable"));
        assert!(bundle.meta.contains(&format!("leakModel := {}", lm.to_lean())));

        for (si, shard) in bundle.shards.iter().enumerate() {
            assert_lean_module_hygiene(shard, &format!("{fn_ident}.Shard{si}"));
            assert!(shard.contains(&format!("checkL0L1Slice {fn_ident}_structuralCheck")));
            assert!(shard.contains(&format!("l0L1Slice_ok {fn_ident}_structuralCheck")));
        }

        assert_lean_module_hygiene(&bundle.top, &format!("{fn_ident}.Top"));
        assert!(bundle.top.contains("public import ProofLib.X86.V4.Arch"));
        for si in 0..expected_shards {
            let suffix = format!(".Shard{si}");
            assert!(bundle.top.contains(&suffix));
            assert!(
                !bundle
                    .top
                    .lines()
                    .any(|l| l.starts_with("public import ") && l.ends_with(&suffix)),
                "{fn_ident}.Top must use private `import` for {suffix}"
            );
        }
        assert!(bundle.top.contains("ListForall2.append_zipIdx"));
        assert!(bundle.top.contains(&format!(
            "public theorem {fn_ident}_l1_wf :\n    {fn_ident}_l1.wf x86RawTable {fn_ident}_callConvs.sigOf = true := by\n  decide"
        )));
    } else {
        assert!(certs.cert1_sharded.is_none());
        let c1 = certs
            .cert1_single
            .as_ref()
            .expect("expected single-file Cert 1");
        assert_lean_module_hygiene(c1, &format!("{fn_ident}.Cert1"));
        assert!(c1.contains("public import ProofLib.X86.V4.Arch"));
        assert!(c1.contains("open ProofLib.V4 ProofLib.V4.L1 ProofLib.X86.V4"));
        assert!(c1.contains(&format!("def {fn_ident}_l0 : MachCFG (List (BitVec 8))")));
        assert!(c1.contains("callerReturnSlot := true"));
        assert!(c1.contains("x86RawTable"));
        assert!(c1.contains(&format!("leakModel := {}", lm.to_lean())));
        assert!(c1.contains(&format!(
            "public theorem {fn_ident}_l1_wf :\n    {fn_ident}_l1.wf x86RawTable {fn_ident}_callConvs.sigOf = true := by\n  decide"
        )));
        assert!(c1.contains(&format!(
            "public theorem {fn_ident}_cert1_structural_ok :\n    checkL0L1 {fn_ident}_structuralCheck {fn_ident}_l0 {fn_ident}_l1 = true := by\n  decide"
        )));
        assert!(c1.contains(&format!(
            "l0L1BlocksOk_of_check {fn_ident}_structuralCheck {fn_ident}_l0 {fn_ident}_l1 {fn_ident}_cert1_structural_ok"
        )));
    }

    let c2 = &certs.cert2;
    assert_lean_module_hygiene(c2, &format!("{fn_ident}.Cert2"));
    assert!(c2.contains("public import ProofLib.Core.V4.WP.Refinement"));
    assert!(c2.contains("public import ProofLib.Core.V4.Shallow.Origins"));
    assert!(c2.contains("public import ProofLib.X86.V4.Arch"));
    assert!(c2.contains("open ProofLib.V4 ProofLib.V4.Shallow ProofLib.X86.V4"));
    assert!(c2.contains(&format!(
        "public theorem {fn_ident}_l2_wf :\n    {fn_ident}_l2.wf x86RawTable {fn_ident}_callConvs.sigOf = true := by\n  decide"
    )));
    assert!(c2.contains(&format!(
        "@[expose] public def {fn_ident}_L1ToL2Refines (ctx : X86.SepProp)\n    (hPers : x86V4Arch.logic.Persistent ctx) : Prop :=\n  FnRefines x86V4Arch {} ctx hPers {fn_ident}_l2 {fn_ident}_l1",
        lm.to_lean()
    )));
    if expect_refl {
        assert!(c2.contains(&format!(
            "FnRefines.refl x86V4Arch {} ctx hPers {fn_ident}_l1",
            lm.to_lean()
        )));
    }
}

#[test]
fn x86_frontend_and_raw_table_match_prooflib_x86_v4_arch() {
    let fe = X86Frontend::new();
    assert_eq!(fe.lean_arch_module(), "ProofLib.X86.V4.Arch");
    assert_eq!(fe.lean_arch_instance(), "x86V4Arch");
    assert_eq!(fe.lean_insn_type(), "List (BitVec 8)");

    let insn = decode_x86_insn(&[0x01, 0x07], 0).expect("decode add [rdi], eax");
    assert_eq!(fe.insn_to_lean(&insn), "[0x01#8, 0x07#8]");

    // Location constructor alignment with `ProofLib.X86.V4.X86Loc`.
    assert_eq!(X86Loc::Rax.lean_name(), "gpr .rax");
    assert_eq!(X86Loc::Rdi.lean_name(), "gpr .rdi");
    assert_eq!(X86Loc::R15.lean_name(), "gpr .r15");
    assert_eq!(X86Loc::Xmm0.lean_name(), "xmm .xmm0");
    assert_eq!(X86Loc::Xmm15.lean_name(), "xmm .xmm15");
    assert_eq!(X86Loc::Cf.lean_name(), "flag .cf");
    assert_eq!(X86Loc::Df.lean_name(), "flag .df");

    // Emit config alignment with `ProofLib.X86.V4.Arch`.
    let cfg = x86_v4_emit_config("Test.X86", "sample", LeakModel::Traced, 1, "Test.X86Cert1");
    assert_eq!(cfg.arch_module, "ProofLib.X86.V4.Arch");
    assert_eq!(cfg.arch_namespace, "ProofLib.X86.V4");
    assert_eq!(cfg.arch_instance, "x86V4Arch");
    assert_eq!(cfg.prop_type, "X86.SepProp");
    assert_eq!(cfg.loc_type, "X86Loc");
    assert_eq!(cfg.loc_prefix, "X86Loc.");
    assert_eq!(cfg.raw_table_expr, "x86RawTable");
    assert_eq!(cfg.insn_type, "List (BitVec 8)");
    assert_eq!(cfg.prologue_validator, None);

    // Exact 1-to-1 alignment of `RawId` 0..=2 with `ProofLib.X86.V4.Arch.x86RawTable` & `x86RawEntries`.
    assert_eq!(X86RawId::Pxor.id(), 0);
    assert_eq!(X86RawId::Bsf64.id(), 1);
    assert_eq!(X86RawId::Addsd.id(), 2);

    let tbl = x86_raw_island_table();
    let pxor = tbl.iter().find(|r| r.id == 0).expect("rawPxor = 0");
    assert_eq!(pxor.effect, RawEffect::PureDet);
    assert_eq!(pxor.timing, RawTiming::DitSafe);
    assert_eq!(pxor.arg_tys, vec![Ty::V128, Ty::V128]);
    assert_eq!(pxor.ret_tys, vec![Ty::V128]);

    let bsf = tbl.iter().find(|r| r.id == 1).expect("rawBsf64 = 1");
    assert_eq!(bsf.effect, RawEffect::PureUndef);
    assert_eq!(bsf.timing, RawTiming::LeakInputs);
    assert_eq!(bsf.arg_tys, vec![Ty::Int(W::W64), Ty::Int(W::W64)]);
    assert_eq!(
        bsf.ret_tys,
        vec![
            Ty::Int(W::W64),
            Ty::Bool,
            Ty::Bool,
            Ty::Bool,
            Ty::Bool,
            Ty::Bool,
            Ty::Bool,
        ]
    );

    let addsd = tbl.iter().find(|r| r.id == 2).expect("rawAddsd = 2");
    assert_eq!(addsd.effect, RawEffect::PureDet);
    assert_eq!(addsd.timing, RawTiming::VarTime);
    assert_eq!(addsd.arg_tys, vec![Ty::V128, Ty::V128]);
    assert_eq!(addsd.ret_tys, vec![Ty::V128]);
}

#[test]
fn x86_key_shapes_emit_prooflib_v4_aligned_cert1_and_cert2() {
    let cc_reg = CallConvRegistry::new();

    for lm in [LeakModel::Erased, LeakModel::Traced] {
        // 1. Multi-effect RMW `add [rdi], eax; ret` (`01 07 C3`) + mutable `OriginMem` hint.
        let rmw = lift_x86_v4(
            "add_mem_rdi_eax",
            &[0x01, 0x07, 0xC3],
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
        .expect("lift add [rdi], eax");
        assert!(
            rmw.origin_hints
                .origins
                .iter()
                .any(|o| o.name == "ptr" && o.kind == OriginKind::Mut)
        );
        let rmw_certs = emit_x86_v4_certs(
            &rmw,
            &x86_v4_emit_config("Test.X86.Rmw", "addMemRdiEax", lm, 1, "Test.X86.RmwCert1"),
        );
        assert_emitted_certs_aligned(&rmw_certs, "addMemRdiEax", lm, None, rmw.l1_fn == rmw.l2_fn);
        let rmw_c1 = rmw_certs.cert1_single.as_ref().unwrap();
        assert!(rmw_c1.contains("X86Loc.gpr .rdi"));
        assert!(rmw_c1.contains("X86Loc.gpr .rax"));
        assert!(rmw_c1.contains("[0x01#8, 0x07#8], [0xc3#8]"));
        assert!(rmw_c1.contains("Op.load .w32"));
        assert!(rmw_c1.contains("Op.store .w32"));
        assert!(rmw_c1.contains("Op.pure .parity8"));
        assert!(rmw_certs.cert2.contains("\"ptr\", Kind.mut"));

        // 2. Partial-register writes: `mov al, bl; movzx eax, al; ret` (`88 D8 0F B6 C0 C3`)
        //    emits `Zext(W8->W64)` + `InsertBits(W64, 0, 8)` in L1 and folds cleanly in L2!
        let partial8 = lift_x86_v4(
            "mov_al_bl",
            &[0x88, 0xD8, 0x0F, 0xB6, 0xC0, 0xC3],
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
        .expect("lift mov al, bl");
        assert!(partial8.l1_fn.blocks[0].stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Zext {
                    src: W::W8,
                    dst: W::W64
                },
                ..
            }
        )));
        assert!(
            partial8
                .l2_plan
                .passes
                .iter()
                .any(|p| p.pass == L2PassKind::PartialRegInsertFold && p.rewrites >= 1)
        );
        let p8_certs = emit_x86_v4_certs(
            &partial8,
            &x86_v4_emit_config("Test.X86.P8", "movAlBl", lm, 1, "Test.X86.P8Cert1"),
        );
        assert_emitted_certs_aligned(&p8_certs, "movAlBl", lm, None, false);
        assert!(
            p8_certs
                .cert1_single
                .as_ref()
                .unwrap()
                .contains("(.zext .w8 .w64)")
        );
        assert!(
            p8_certs
                .cert1_single
                .as_ref()
                .unwrap()
                .contains("(.insertBits .w64 0 8)")
        );
        assert!(p8_certs.cert2.contains("(\"partialRegInsertFold\", 1)"));

        // 2b. 16-bit partial-register write `mov ax, bx; ret` (`66 89 D8 C3`) emits `Zext(W16->W64)`
        //     before `InsertBits(W64, 0, 16)` and passes `V4Fn::check_wf`.
        let partial16 = lift_x86_v4(
            "mov_ax_bx",
            &[0x66, 0x89, 0xD8, 0xC3],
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
        .expect("lift mov ax, bx");
        let p16_certs = emit_x86_v4_certs(
            &partial16,
            &x86_v4_emit_config("Test.X86.P16", "movAxBx", lm, 1, "Test.X86.P16Cert1"),
        );
        assert_emitted_certs_aligned(
            &p16_certs,
            "movAxBx",
            lm,
            None,
            partial16.l1_fn == partial16.l2_fn,
        );
        assert!(
            p16_certs
                .cert1_single
                .as_ref()
                .unwrap()
                .contains("(.zext .w16 .w64)")
        );
        assert!(
            p16_certs
                .cert1_single
                .as_ref()
                .unwrap()
                .contains("(.insertBits .w64 0 16)")
        );

        // 3. Self-looping `cld; rep movsq; ret` (`FC F3 48 A5 C3`) with 2-shard Cert 1.
        let rep = lift_x86_v4(
            "rep_movsq",
            &[0xFC, 0xF3, 0x48, 0xA5, 0xC3],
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
        .expect("lift rep movsq");
        let rep_certs = emit_x86_v4_certs(
            &rep,
            &x86_v4_emit_config("Test.X86.Rep", "repMovsq", lm, 2, "Test.X86.RepCert1"),
        );
        assert_emitted_certs_aligned(&rep_certs, "repMovsq", lm, Some(2), rep.l1_fn == rep.l2_fn);

        // 4. Faulting 128-by-64 `div rcx; ret` (`48 F7 F1 C3`).
        let div = lift_x86_v4(
            "div_rcx",
            &[0x48, 0xF7, 0xF1, 0xC3],
            0,
            &[],
            Some(sysv_c_abi("cc_4_2", 4, 2, 0, 0)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                ..V4LiftConfig::default()
            },
        )
        .expect("lift div rcx");
        let div_certs = emit_x86_v4_certs(
            &div,
            &x86_v4_emit_config("Test.X86.Div", "divRcx", lm, 1, "Test.X86.DivCert1"),
        );
        assert_emitted_certs_aligned(&div_certs, "divRcx", lm, None, div.l1_fn == div.l2_fn);
        let div_c1 = div_certs.cert1_single.as_ref().unwrap();
        assert!(div_c1.contains("Op.assert"));
        assert!(div_c1.contains("(.bin .udiv .w64)"));
        assert!(div_c1.contains("(.bin .urem .w64)"));

        // 5. Aligned 128-bit SSE `movaps` + `pxor` (`rawPxor = 0`).
        let sse = lift_x86_v4(
            "movaps_pxor",
            &[0x0F, 0x28, 0x07, 0x66, 0x0F, 0xEF, 0xC1, 0xC3],
            0,
            &[],
            Some(sysv_c_abi("cc_1_v1", 1, 0, 2, 1)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                param_names: vec![Some("src_vec".to_string())],
                ..V4LiftConfig::default()
            },
        )
        .expect("lift movaps + pxor");
        let sse_certs = emit_x86_v4_certs(
            &sse,
            &x86_v4_emit_config("Test.X86.Sse", "movapsPxor", lm, 1, "Test.X86.SseCert1"),
        );
        assert_emitted_certs_aligned(&sse_certs, "movapsPxor", lm, None, sse.l1_fn == sse.l2_fn);
        let sse_c1 = sse_certs.cert1_single.as_ref().unwrap();
        assert!(sse_c1.contains("Op.assert"));
        assert!(sse_c1.contains("Op.load .w128"));
        assert!(sse_c1.contains("Op.isaRaw 0 ["));
        assert!(sse_c1.contains("X86Loc.xmm .xmm0"));
        assert!(sse_certs.cert2.contains("\"src_vec\", Kind.immut .discarded"));

        // 6. All three `ProofLib.X86.V4.Arch.x86RawTable` islands (`rawPxor=0`, `rawBsf64=1`, `rawAddsd=2`).
        let bsf = lift_x86_v4(
            "bsf_64",
            &[0x48, 0x0F, 0xBC, 0xC7, 0xC3], // bsf rax, rdi; ret
            0,
            &[],
            Some(sysv_c_abi("cc_1_1", 1, 1, 0, 0)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                ..V4LiftConfig::default()
            },
        )
        .expect("lift bsf rax, rdi");
        let bsf_certs = emit_x86_v4_certs(
            &bsf,
            &x86_v4_emit_config("Test.X86.Bsf", "bsf64", lm, 1, "Test.X86.BsfCert1"),
        );
        assert_emitted_certs_aligned(&bsf_certs, "bsf64", lm, None, bsf.l1_fn == bsf.l2_fn);
        assert!(bsf_certs.cert1_single.as_ref().unwrap().contains("Op.isaRaw 1 ["));

        let addsd = lift_x86_v4(
            "addsd_reg",
            &[0xF2, 0x0F, 0x58, 0xC1, 0xC3], // addsd xmm0, xmm1; ret
            0,
            &[],
            Some(sysv_c_abi("cc_v2_v1", 0, 0, 2, 1)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                ..V4LiftConfig::default()
            },
        )
        .expect("lift addsd xmm0, xmm1");
        assert!(!analyze_leak_events(&addsd.l2_fn).ct_admissible());
        let addsd_certs = emit_x86_v4_certs(
            &addsd,
            &x86_v4_emit_config("Test.X86.Addsd", "addsdReg", lm, 1, "Test.X86.AddsdCert1"),
        );
        assert_emitted_certs_aligned(
            &addsd_certs,
            "addsdReg",
            lm,
            None,
            addsd.l1_fn == addsd.l2_fn,
        );
        assert!(
            addsd_certs
                .cert1_single
                .as_ref()
                .unwrap()
                .contains("Op.isaRaw 2 [")
        );

        // 6b. `addsd xmm0, qword [rdi]; ret` (`F2 0F 58 07 C3`) exercises `read_xmm_rm64_into_v128`
        //     without triggering an `InsertLane128` `Int(W64)` vs `V128` type mismatch.
        let addsd_mem = lift_x86_v4(
            "addsd_mem",
            &[0xF2, 0x0F, 0x58, 0x07, 0xC3],
            0,
            &[],
            Some(sysv_c_abi("cc_1_v1_v1", 1, 0, 1, 1)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                ..V4LiftConfig::default()
            },
        )
        .expect("lift addsd xmm0, [rdi]");
        assert!(addsd_mem.l1_fn.blocks[0].stmts.iter().any(|s| matches!(
            s.op,
            Op::IsaRaw { id, .. } if id == X86RawId::Zext64ToV128.id()
        )));

        // 7. Linux x86-64 `syscall` (`mov eax, 1; syscall; ret`).
        let sc = lift_x86_v4(
            "sys_write",
            &[0xB8, 0x01, 0x00, 0x00, 0x00, 0x0F, 0x05, 0xC3],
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
        .expect("lift sys_write");
        let sc_certs = emit_x86_v4_certs(
            &sc,
            &x86_v4_emit_config("Test.X86.Sys", "sysWrite", lm, 1, "Test.X86.SysCert1"),
        );
        assert_emitted_certs_aligned(&sc_certs, "sysWrite", lm, None, sc.l1_fn == sc.l2_fn);
        assert!(sc_certs.cert1_single.as_ref().unwrap().contains("Op.syscall "));
    }
}

#[test]
fn x86_gate1_stress_functions_emit_aligned_cert1_sharded_and_cert2_both_modes() {
    let cc_reg = CallConvRegistry::new();

    for lm in [LeakModel::Erased, LeakModel::Traced] {
        // Gate 1 Stress #1: `x86_ct_upper_loop` (4 blocks, single + 3-shard recursive append_zipIdx).
        let s1 = lift_x86_v4(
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
        .expect("lift Gate 1 Stress #1");
        assert_eq!(s1.l1_fn.blocks.len(), 4);
        assert!(analyze_leak_events(&s1.l2_fn).ct_admissible());
        assert_eq!(analyze_leak_events(&s1.l2_fn).branch_sites, 1);

        let s1_single = emit_x86_v4_certs(
            &s1,
            &x86_v4_emit_config(
                "Test.X86.Gate1.S1",
                "x86CtUpperLoop",
                lm,
                1,
                "Test.X86.Gate1.S1Cert1",
            ),
        );
        assert_emitted_certs_aligned(&s1_single, "x86CtUpperLoop", lm, None, false);
        assert!(s1_single.cert2.contains("(\"partialRegInsertFold\", 1)"));
        assert!(s1_single.cert2.contains("(\"explodedFlagCmpFusion\", 1)"));
        assert!(s1_single.cert2.contains("\"buf\", Kind.mut"));

        let s1_sharded = emit_x86_v4_certs(
            &s1,
            &x86_v4_emit_config(
                "Test.X86.Gate1.S1",
                "x86CtUpperLoop",
                lm,
                3,
                "Test.X86.Gate1.S1Cert1",
            ),
        );
        assert_emitted_certs_aligned(&s1_sharded, "x86CtUpperLoop", lm, Some(3), false);
        assert_eq!(
            s1_sharded
                .cert1_sharded
                .as_ref()
                .unwrap()
                .top
                .matches("(ListForall2.append_zipIdx ")
                .count(),
            2
        );

        // Gate 1 Stress #2: `x86_mem_rmw_rep_memcpy` (multi-SP prologue, `movdqa`, `pxor`, `rep movsq`, `add [rdi], eax`).
        let s2 = lift_x86_v4(
            "x86_mem_rmw_rep_memcpy",
            X86_MEM_RMW_REP_MEMCPY_BYTES,
            0,
            &[],
            Some(sysv_c_abi("mem_rmw_rep_cc", 4, 1, 0, 0)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                param_names: vec![
                    Some("dst".to_string()),
                    Some("src".to_string()),
                    Some("unused".to_string()),
                    Some("qwords".to_string()),
                ],
                ..V4LiftConfig::default()
            },
        )
        .expect("lift Gate 1 Stress #2");
        assert_eq!(s2.mach_cfg.prologue.sp_adjusts.len(), 2);
        assert_eq!(s2.mach_cfg.prologue.sp_adjusts[0].insn_offset, 0);
        assert_eq!(s2.mach_cfg.prologue.sp_adjusts[0].delta, -8);
        assert_eq!(s2.mach_cfg.prologue.sp_adjusts[1].insn_offset, 1);
        assert_eq!(s2.mach_cfg.prologue.sp_adjusts[1].delta, -16);
        assert_eq!(s2.mach_cfg.prologue.total_frame_size, 24);
        assert!(analyze_leak_events(&s2.l2_fn).ct_admissible());

        let s2_single = emit_x86_v4_certs(
            &s2,
            &x86_v4_emit_config(
                "Test.X86.Gate1.S2",
                "x86MemRmwRepMemcpy",
                lm,
                1,
                "Test.X86.Gate1.S2Cert1",
            ),
        );
        assert_emitted_certs_aligned(
            &s2_single,
            "x86MemRmwRepMemcpy",
            lm,
            None,
            s2.l1_fn == s2.l2_fn,
        );
        let s2_c1 = s2_single.cert1_single.as_ref().unwrap();
        assert!(s2_c1.contains("insnOffset := 0, delta := (-8)"));
        assert!(s2_c1.contains("insnOffset := 1, delta := (-16)"));
        assert!(s2_c1.contains("totalFrameBytes := 24"));
        assert!(s2_c1.contains("Op.isaRaw 0 ["));
        assert!(s2_c1.contains("Op.assert"));

        let s2_sharded = emit_x86_v4_certs(
            &s2,
            &x86_v4_emit_config(
                "Test.X86.Gate1.S2",
                "x86MemRmwRepMemcpy",
                lm,
                2,
                "Test.X86.Gate1.S2Cert1",
            ),
        );
        assert_emitted_certs_aligned(
            &s2_sharded,
            "x86MemRmwRepMemcpy",
            lm,
            Some(2),
            s2.l1_fn == s2.l2_fn,
        );

        // Gate 1 Stress #3: `x86_div_mod_and_syscall_write` (`div rcx` + `inc` + `shl cl` + `syscall`).
        let s3 = lift_x86_v4(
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
        .expect("lift Gate 1 Stress #3");
        assert!(
            analyze_leak_events(&s3.l2_fn)
                .events
                .iter()
                .any(|e| matches!(e, LeakEvent::DivOp { w: W::W64, signed: false, .. }))
        );
        assert!(s3.l1_fn.blocks[1].stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::Bin(BinOp::UDiv, W::W64),
                ..
            }
        )));
        assert!(matches!(
            s3.l1_fn.blocks[0].term,
            Term::CondBr {
                then_blk: 2,
                else_blk: 1,
                ..
            }
        ));

        let s3_single = emit_x86_v4_certs(
            &s3,
            &x86_v4_emit_config(
                "Test.X86.Gate1.S3",
                "x86DivModAndSyscallWrite",
                lm,
                1,
                "Test.X86.Gate1.S3Cert1",
            ),
        );
        assert_emitted_certs_aligned(
            &s3_single,
            "x86DivModAndSyscallWrite",
            lm,
            None,
            s3.l1_fn == s3.l2_fn,
        );
        let s3_c1 = s3_single.cert1_single.as_ref().unwrap();
        assert!(s3_c1.contains("Op.assert"));
        assert!(s3_c1.contains("Op.syscall "));
        assert!(s3_c1.contains("Op.undef .bool"));
        assert!(s3_c1.contains("(.select .bool)"));

        let s3_sharded = emit_x86_v4_certs(
            &s3,
            &x86_v4_emit_config(
                "Test.X86.Gate1.S3",
                "x86DivModAndSyscallWrite",
                lm,
                2,
                "Test.X86.Gate1.S3Cert1",
            ),
        );
        assert_emitted_certs_aligned(
            &s3_sharded,
            "x86DivModAndSyscallWrite",
            lm,
            Some(2),
            s3.l1_fn == s3.l2_fn,
        );
    }
}

#[test]
fn x86_multi_sp_prologue_insn_offsets_skip_mov_rbp_rsp_accurately() {
    // `push rbp` (idx 0); `mov rbp, rsp` (idx 1); `push rbx` (idx 2); `sub rsp, 32` (idx 3); `ret` (idx 4)
    let bytes: &[u8] = &[0x55, 0x48, 0x89, 0xE5, 0x53, 0x48, 0x83, 0xEC, 0x20, 0xC3];
    let cc_reg = CallConvRegistry::new();
    let out = lift_x86_v4(
        "frame_ptr_prologue",
        bytes,
        0,
        &[],
        Some(sysv_c_abi("cc_2_1", 2, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift frame_ptr_prologue");

    let sp_adj = &out.mach_cfg.prologue.sp_adjusts;
    assert_eq!(sp_adj.len(), 3);
    assert_eq!((sp_adj[0].insn_offset, sp_adj[0].delta), (0, -8));
    assert_eq!((sp_adj[1].insn_offset, sp_adj[1].delta), (2, -8));
    assert_eq!((sp_adj[2].insn_offset, sp_adj[2].delta), (3, -32));
    assert_eq!(out.mach_cfg.prologue.total_frame_size, 48);

    let certs = emit_x86_v4_certs(
        &out,
        &x86_v4_emit_config(
            "Test.X86.Prologue",
            "framePtrPrologue",
            LeakModel::Erased,
            1,
            "Test.X86.PrologueCert1",
        ),
    );
    assert_emitted_certs_aligned(
        &certs,
        "framePtrPrologue",
        LeakModel::Erased,
        None,
        out.l1_fn == out.l2_fn,
    );
    let c1 = certs.cert1_single.as_ref().unwrap();
    assert!(c1.contains("insnOffset := 0, delta := (-8)"));
    assert!(c1.contains("insnOffset := 2, delta := (-8)"));
    assert!(c1.contains("insnOffset := 3, delta := (-32)"));
    assert!(c1.contains("totalFrameBytes := 48"));
}

struct EmitFixture<'a> {
    ident: &'a str,
    ns: &'a str,
    bytes: &'a [u8],
    gpr_args: usize,
    gpr_rets: usize,
    xmm_args: usize,
    xmm_rets: usize,
    shards: usize,
    lm: LeakModel,
}

#[test]
fn x86_combined_emitted_lean_harness_matches_checkraise_and_l2hints_syntax() {
    let cc_reg = CallConvRegistry::new();
    let mut sections: Vec<(&str, String)> = Vec::new();

    // Collect verbatim emitted Cert 1 + Cert 2 sections across key shapes and all 4 Gate 1 stress functions.
    let fixtures = [
        EmitFixture { ident: "addMemRdiEax", ns: "Rmw", bytes: &[0x01, 0x07, 0xC3], gpr_args: 1, gpr_rets: 1, xmm_args: 0, xmm_rets: 0, shards: 1, lm: LeakModel::Erased },
        EmitFixture { ident: "movAlBl", ns: "MovAlBl", bytes: &[0x88, 0xD8, 0x0F, 0xB6, 0xC0, 0xC3], gpr_args: 2, gpr_rets: 1, xmm_args: 0, xmm_rets: 0, shards: 1, lm: LeakModel::Traced },
        EmitFixture { ident: "bsf64", ns: "Bsf", bytes: &[0x48, 0x0F, 0xBC, 0xC7, 0xC3], gpr_args: 1, gpr_rets: 1, xmm_args: 0, xmm_rets: 0, shards: 1, lm: LeakModel::Traced },
        EmitFixture { ident: "addsdReg", ns: "Addsd", bytes: &[0xF2, 0x0F, 0x58, 0xC1, 0xC3], gpr_args: 0, gpr_rets: 0, xmm_args: 2, xmm_rets: 1, shards: 1, lm: LeakModel::Erased },
        EmitFixture { ident: "movapsPxor", ns: "Sse", bytes: &[0x0F, 0x28, 0x07, 0x66, 0x0F, 0xEF, 0xC1, 0xC3], gpr_args: 1, gpr_rets: 0, xmm_args: 2, xmm_rets: 1, shards: 1, lm: LeakModel::Traced },
        EmitFixture { ident: "sysWrite", ns: "Sys", bytes: &[0xB8, 0x01, 0x00, 0x00, 0x00, 0x0F, 0x05, 0xC3], gpr_args: 6, gpr_rets: 1, xmm_args: 0, xmm_rets: 0, shards: 1, lm: LeakModel::Traced },
        EmitFixture { ident: "x86CtUpperLoop", ns: "CtUpper", bytes: X86_CT_UPPER_LOOP_BYTES, gpr_args: 2, gpr_rets: 0, xmm_args: 0, xmm_rets: 0, shards: 3, lm: LeakModel::Traced },
        EmitFixture { ident: "x86MemRmwRepMemcpy", ns: "MemRmwRep", bytes: X86_MEM_RMW_REP_MEMCPY_BYTES, gpr_args: 4, gpr_rets: 1, xmm_args: 0, xmm_rets: 0, shards: 2, lm: LeakModel::Traced },
        EmitFixture { ident: "x86DivModAndSyscallWrite", ns: "DivSys", bytes: X86_DIV_MOD_AND_SYSCALL_WRITE_BYTES, gpr_args: 6, gpr_rets: 1, xmm_args: 0, xmm_rets: 0, shards: 2, lm: LeakModel::Erased },
        EmitFixture { ident: "x86Uleb128Single", ns: "Uleb128Single", bytes: X86_ULEB128_PORTABLE_BYTES, gpr_args: 1, gpr_rets: 2, xmm_args: 0, xmm_rets: 0, shards: 1, lm: LeakModel::Erased },
        EmitFixture { ident: "x86Uleb128Sharded", ns: "Uleb128Sharded", bytes: X86_ULEB128_PORTABLE_BYTES, gpr_args: 1, gpr_rets: 2, xmm_args: 0, xmm_rets: 0, shards: 2, lm: LeakModel::Traced },
    ];

    for f in fixtures {
        let lifted = lift_x86_v4(
            f.ident,
            f.bytes,
            0,
            &[],
            Some(sysv_c_abi(
                format!("{}_cc", f.ident),
                f.gpr_args,
                f.gpr_rets,
                f.xmm_args,
                f.xmm_rets,
            )),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: f.lm,
                ..V4LiftConfig::default()
            },
        )
        .unwrap_or_else(|e| panic!("lift {}: {e}", f.ident));
        let certs = emit_x86_v4_certs(
            &lifted,
            &x86_v4_emit_config(f.ns, f.ident, f.lm, f.shards, format!("{}Cert1", f.ns)),
        );
        if f.shards > 1 {
            let b = certs.cert1_sharded.as_ref().unwrap();
            sections.push((f.ident, extract_namespace_decls(&b.meta, f.ns)));
            for shard in &b.shards {
                sections.push((f.ident, extract_namespace_decls(shard, f.ns)));
            }
            sections.push((f.ident, extract_namespace_decls(&b.top, f.ns)));
        } else {
            sections.push((
                f.ident,
                extract_namespace_decls(certs.cert1_single.as_ref().unwrap(), f.ns),
            ));
        }
        sections.push((f.ident, extract_namespace_decls(&certs.cert2, f.ns)));
    }

    let mut lean_doc = String::new();
    lean_doc.push_str(
        "/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the \"Apache 2.0\"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an \"AS IS\" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.L1.Cert1
public import ProofLib.Core.V4.L2
public import ProofLib.Core.V4.Shallow.Origins
public import ProofLib.X86.V4.Arch
public import ProofLib.X86.V4.L2AndTacticsCheck

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.X86.Testing.V4.EmitterAlignment

open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.V4.L2
open ProofLib.V4.Shallow
open ProofLib.X86.V4

",
    );
    for (ident, body) in &sections {
        lean_doc.push_str(&format!("/-! ## Emitted `{ident}` -/\n\n{body}\n\n"));
    }
    // Check `checkRaise` + `L2Hints.default` + `x86RawEntries` bridge syntax on emitted L1 -> L2 pairs.
    lean_doc.push_str(
        "public theorem movAlBl_checkRaise_default :\n\
         \x20\x20\x20\x20checkRaise .traced movAlBl_l1 { L2Hints.default with rawTable := x86RawEntries } movAlBl_l2 = true := by\n\
         \x20\x20decide +kernel\n\n\
         public theorem addMemRdiEax_checkRaise_default :\n\
         \x20\x20\x20\x20checkRaise .erased addMemRdiEax_l1 { L2Hints.default with rawTable := x86RawEntries } addMemRdiEax_l2 = true := by\n\
         \x20\x20decide +kernel\n\n\
         public theorem x86MemRmwRepMemcpy_checkRaise_default :\n\
         \x20\x20\x20\x20checkRaise .traced x86MemRmwRepMemcpy_l1 { L2Hints.default with rawTable := x86RawEntries } x86MemRmwRepMemcpy_l2 = true := by\n\
         \x20\x20decide +kernel\n\n\
         public theorem x86DivModAndSyscallWrite_checkRaise_default :\n\
         \x20\x20\x20\x20checkRaise .erased x86DivModAndSyscallWrite_l1 { L2Hints.default with rawTable := x86RawEntries } x86DivModAndSyscallWrite_l2 = true := by\n\
         \x20\x20decide +kernel\n\n\
         public theorem x86Uleb128Single_checkRaise :\n\
         \x20\x20\x20\x20checkRaise .erased x86Uleb128Single_l1 { passes := [.explodedFlagCmpFusion, .deadCodeElim], rawTable := x86RawEntries } x86Uleb128Single_l2 = true := by\n\
         \x20\x20decide +kernel\n\n\
         public theorem x86Uleb128Single_l1ToL2_sound (ctx : X86.SepProp)\n\
         \x20\x20\x20\x20(hPers : x86V4Arch.logic.Persistent ctx) :\n\
         \x20\x20\x20\x20x86Uleb128Single_L1ToL2Refines ctx hPers :=\n\
         \x20\x20checkRaise_sound x86V4Arch .erased ctx hPers _ _\n\
         \x20\x20\x20\x20{ passes := [.explodedFlagCmpFusion, .deadCodeElim], rawTable := x86RawEntries }\n\
         \x20\x20\x20\x20(rodataCtxOk_nil _ _) x86RawEntries_consistent x86Uleb128Single_checkRaise\n\n\
         public theorem x86Uleb128Sharded_checkRaise :\n\
         \x20\x20\x20\x20checkRaise .traced x86Uleb128Sharded_l1 { passes := [.explodedFlagCmpFusion, .deadCodeElim], rawTable := x86RawEntries } x86Uleb128Sharded_l2 = true := by\n\
         \x20\x20decide +kernel\n\n\
         public theorem x86Uleb128Sharded_l1ToL2_sound (ctx : X86.SepProp)\n\
         \x20\x20\x20\x20(hPers : x86V4Arch.logic.Persistent ctx) :\n\
         \x20\x20\x20\x20x86Uleb128Sharded_L1ToL2Refines ctx hPers :=\n\
         \x20\x20checkRaise_sound x86V4Arch .traced ctx hPers _ _\n\
         \x20\x20\x20\x20{ passes := [.explodedFlagCmpFusion, .deadCodeElim], rawTable := x86RawEntries }\n\
         \x20\x20\x20\x20(rodataCtxOk_nil _ _) x86RawEntries_consistent x86Uleb128Sharded_checkRaise\n\n\
         end ProofLib.X86.Testing.V4.EmitterAlignment\n",
    );

    assert_lean_module_hygiene(&lean_doc, "CombinedX86EmitterAlignment");
    assert!(lean_doc.contains("checkRaise .traced movAlBl_l1"));
    assert!(lean_doc.contains("checkRaise .erased addMemRdiEax_l1"));
    assert!(lean_doc.contains("checkRaise .traced x86MemRmwRepMemcpy_l1"));
    assert!(lean_doc.contains("checkRaise .erased x86DivModAndSyscallWrite_l1"));
    assert!(lean_doc.contains("checkRaise .erased x86Uleb128Single_l1"));
    assert!(lean_doc.contains("checkRaise .traced x86Uleb128Sharded_l1"));
    assert!(lean_doc.contains("x86Uleb128Single_l1ToL2_sound"));
    assert!(lean_doc.contains("x86Uleb128Sharded_l1ToL2_sound"));
    assert!(lean_doc.contains("L2Hints.default with rawTable := x86RawEntries"));

    if let Ok(dump_path) = std::env::var("DUMP_X86_V4_EMITTER_LEAN") {
        std::fs::write(&dump_path, &lean_doc)
            .unwrap_or_else(|e| panic!("failed to write {dump_path}: {e}"));
    }
}

#[test]
fn x86_uleb128_portable_emits_aligned_cert1_sharded_and_cert2_both_modes() {
    let cc_reg = CallConvRegistry::new();
    for lm in [LeakModel::Erased, LeakModel::Traced] {
        let uleb = lift_x86_v4(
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
        .expect("lift x86_uleb128");

        assert_eq!(uleb.mach_cfg.blocks.len(), 3);
        assert!(uleb.cutpoints.loop_headers.contains(&1));
        uleb.l1_fn.check_wf().expect("L1 wf");
        uleb.l2_fn.check_wf().expect("L2 wf");
        assert!(
            uleb.l2_plan
                .passes
                .iter()
                .any(|p| p.pass == L2PassKind::ExplodedFlagCmpFusion && p.rewrites >= 1)
        );
        assert!(
            uleb.l2_plan
                .passes
                .iter()
                .any(|p| p.pass == L2PassKind::DeadCodeElim && p.rewrites >= 1)
        );
        assert!(analyze_leak_events(&uleb.l2_fn).ct_admissible());

        // Single-file Cert 1 + Cert 2.
        let single = emit_x86_v4_certs(
            &uleb,
            &x86_v4_emit_config(
                "Test.X86.Gate1.Uleb128",
                "x86Uleb128",
                lm,
                1,
                "Test.X86.Gate1.Uleb128Cert1",
            ),
        );
        assert_emitted_certs_aligned(&single, "x86Uleb128", lm, None, uleb.l1_fn == uleb.l2_fn);
        let c1 = single.cert1_single.as_ref().unwrap();
        assert!(c1.contains("X86Loc.gpr .rdi"));
        assert!(c1.contains("X86Loc.gpr .rax"));
        assert!(c1.contains("X86Loc.gpr .rdx"));

        // Balanced 2-shard Cert 1 + Cert 2.
        let sharded = emit_x86_v4_certs(
            &uleb,
            &x86_v4_emit_config(
                "Test.X86.Gate1.Uleb128",
                "x86Uleb128",
                lm,
                2,
                "Test.X86.Gate1.Uleb128Cert1",
            ),
        );
        assert_emitted_certs_aligned(
            &sharded,
            "x86Uleb128",
            lm,
            Some(2),
            uleb.l1_fn == uleb.l2_fn,
        );
    }
}

#[test]
fn x86_track_t2_parity_noreturn_tailcall_and_auto_max_rec_depth() {
    let cc_reg = CallConvRegistry::new();

    // 1. `decode_cfg_with_cc` terminates a block on noreturn `call abort` (`is_cold = true`,
    //    `Term::Unreachable`) and splits any trailing bytes into a separate block.
    //    0x00: 48 85 FF        test rdi, rdi
    //    0x03: 75 05           jne  0x0A
    //    0x05: E8 00 00 00 00  call abort (reloc at 0x05)
    //    0x0A: 48 89 F8        mov  rax, rdi
    //    0x0D: C3              ret
    let nr_bytes: &[u8] = &[
        0x48, 0x85, 0xFF, // test rdi, rdi
        0x75, 0x05, // jne +5 (-> 0x0A)
        0xE8, 0x00, 0x00, 0x00, 0x00, // call abort
        0x48, 0x89, 0xF8, // mov rax, rdi
        0xC3, // ret
    ];
    let nr_relocs = [RelocInfo {
        offset: 0x05,
        sym_name: "abort".to_string(),
        addend: 0,
        is_local_atom: false,
        kind: Default::default(),
    }];
    let nr_out = lift_x86_v4(
        "x86_noreturn_guard",
        nr_bytes,
        0,
        &nr_relocs,
        Some(sysv_c_abi("nr_cc", 1, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift noreturn guard");
    assert_eq!(nr_out.mach_cfg.blocks.len(), 3);
    assert!(nr_out.mach_cfg.blocks[1].is_cold);
    assert!(nr_out.mach_cfg.blocks[1].succs.is_empty());
    assert!(matches!(nr_out.l1_fn.blocks[1].term, Term::Unreachable));
    assert!(matches!(nr_out.l1_fn.blocks[2].term, Term::Ret { .. }));
    let nr_certs = emit_x86_v4_certs(
        &nr_out,
        &x86_v4_emit_config(
            "Test.X86.T2.Noreturn",
            "x86NoreturnGuard",
            LeakModel::Erased,
            1,
            "Test.X86.T2.NoreturnCert1",
        ),
    );
    assert_emitted_certs_aligned(
        &nr_certs,
        "x86NoreturnGuard",
        LeakModel::Erased,
        None,
        nr_out.l1_fn == nr_out.l2_fn,
    );
    assert!(
        nr_certs
            .cert1_single
            .as_ref()
            .unwrap()
            .contains("Term.unreachable")
    );

    // 2. `insn_effect_in_cfg` + `exit_live_out`: tail call (`jmp helper` with relocation) uses
    //    callee/entry arg liveness and does NOT force `ret_locs` (`rax`) live into the tail block.
    //    0x00: 48 83 C7 01     add rdi, 1
    //    0x04: E9 00 00 00 00  jmp strlen (1-arg builtin libc reloc at 0x04)
    let tail_bytes: &[u8] = &[
        0x48, 0x83, 0xC7, 0x01, // add rdi, 1
        0xE9, 0x00, 0x00, 0x00, 0x00, // jmp strlen
    ];
    let tail_relocs = [RelocInfo {
        offset: 0x04,
        sym_name: "strlen".to_string(),
        addend: 0,
        is_local_atom: false,
        kind: Default::default(),
    }];
    let tail_out = lift_x86_v4(
        "x86_tail_strlen",
        tail_bytes,
        0,
        &tail_relocs,
        Some(sysv_c_abi("tail_cc", 1, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift tail strlen");
    assert_eq!(tail_out.mach_cfg.blocks.len(), 1);
    assert!(matches!(
        &tail_out.l1_fn.blocks[0].term,
        Term::TailCall { args, .. } if args.len() == 1
    ));
    let fe = X86Frontend::new();
    let entry_cc = sysv_c_abi("tail_cc", 1, 1, 0, 0);
    assert!(
        fe.exit_live_out(&tail_out.mach_cfg.blocks[0], &tail_out.mach_cfg, &entry_cc)
            .is_empty(),
        "tail-call exit must not demand ret_locs via exit_live_out"
    );

    // 3. `auto_max_rec_depth_for_fn` (Track T2 `16cf019f`): a long single block (> 80 lowered ops)
    //    automatically emits `set_option maxRecDepth` in Cert 1 (single & sharded).
    //    Repeat `48 01 F8` (`add rax, rdi`, ~15 exploded-flag ops each) 8 times + `C3` (`ret`).
    let mut long_bytes = Vec::new();
    for _ in 0..8 {
        long_bytes.extend_from_slice(&[0x48, 0x01, 0xF8]);
    }
    long_bytes.push(0xC3);
    let long_out = lift_x86_v4(
        "x86_long_single_block",
        &long_bytes,
        0,
        &[],
        Some(sysv_c_abi("long_cc", 2, 1, 0, 0)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift long single block");
    assert!(
        long_out.l1_fn.blocks[0].stmts.len() > 80,
        "expected >80 L1 ops in single block, got {}",
        long_out.l1_fn.blocks[0].stmts.len()
    );
    let long_single = emit_x86_v4_certs(
        &long_out,
        &x86_v4_emit_config(
            "Test.X86.T2.LongBlock",
            "x86LongSingleBlock",
            LeakModel::Erased,
            1,
            "Test.X86.T2.LongBlockCert1",
        ),
    );
    assert!(
        long_single
            .cert1_single
            .as_ref()
            .unwrap()
            .contains("set_option maxRecDepth "),
        "expected Track T2 auto_max_rec_depth_for_fn on >80-op single block"
    );
}
