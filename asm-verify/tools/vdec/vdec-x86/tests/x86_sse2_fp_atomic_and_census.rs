// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Unit and integration tests for expanded x86-64 SSE2 integer/vector,
//! scalar floating-point + MXCSR, bit/atomic/string instructions, and the `x86-decompile
//! --v4-census` CLI.

use object::write::{Object, StandardSection, Symbol, SymbolSection};
use object::{Architecture, BinaryFormat, Endianness, SymbolFlags, SymbolKind, SymbolScope};
use std::process::Command;
use vdec_core::call_conv::CallConvRegistry;
use vdec_core::ir::{CorePureOp, MemOrder, Op, RawEffect, RawTiming, RmwOp, Term};
use vdec_core::isa::V4LiftConfig;
use vdec_core::leak::{LeakEvent, LeakModel, analyze_leak_events};
use vdec_x86::census::{X86CensusOptions, run_x86_v4_census_bytes};
use vdec_x86::{
    X86RawId, decode_x86_stream, lift_x86_v4, sysv_c_abi, x86_raw_island_entries,
    x86_raw_island_table,
};

fn lift_and_check(
    name: &str,
    bytes: &[u8],
    g_args: usize,
    g_rets: usize,
    x_args: usize,
    x_rets: usize,
    lm: LeakModel,
) -> vdec_core::isa::V4LiftOutput<vdec_x86::DecodedX86Insn, vdec_x86::X86Loc> {
    let decoded = decode_x86_stream(bytes).unwrap_or_else(|e| panic!("{name}: decode failed: {e}"));
    assert!(!decoded.is_empty(), "{name}: empty decode");
    let cc_reg = CallConvRegistry::new();
    let out = lift_x86_v4(
        name,
        bytes,
        0,
        &[],
        Some(sysv_c_abi(
            format!("cc_{name}"),
            g_args,
            g_rets,
            x_args,
            x_rets,
        )),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: lm,
            ..V4LiftConfig::default()
        },
    )
    .unwrap_or_else(|e| panic!("{name}: lift failed: {e}"));
    out.l1_fn
        .check_wf()
        .unwrap_or_else(|e| panic!("{name}: L1 check_wf failed: {e}"));
    out.l2_fn
        .check_wf()
        .unwrap_or_else(|e| panic!("{name}: L2 check_wf failed: {e}"));
    out
}

#[test]
fn raw_island_table_preserves_0_to_2_and_classic_ct_timings() {
    assert_eq!(X86RawId::Pxor.id(), 0);
    assert_eq!(X86RawId::Bsf64.id(), 1);
    assert_eq!(X86RawId::Addsd.id(), 2);

    let table = x86_raw_island_table();
    let entries = x86_raw_island_entries();
    assert_eq!(table.len(), X86RawId::ALL.len());
    assert_eq!(entries.len(), X86RawId::ALL.len());

    for (idx, (spec, &(id, name, eff, timing))) in table.iter().zip(entries.iter()).enumerate() {
        assert_eq!(spec.id, idx as u32, "dense RawId at index {idx}");
        assert_eq!(id, idx as u32);
        assert_eq!(spec.name, name);
        assert_eq!(spec.effect, eff);
        assert_eq!(spec.timing, timing);
    }

    // Verify constant-time SSE2 ops (including immediate shifts) are `DitSafe`.
    for id in [
        X86RawId::Pcmpeqb,
        X86RawId::Pmovmskb,
        X86RawId::Pshufd,
        X86RawId::Punpcklbw,
        X86RawId::Pandn,
        X86RawId::Pminub,
        X86RawId::Pmaxub,
        X86RawId::Pmuludq,
        X86RawId::Packuswb,
        X86RawId::Pslldq,
        X86RawId::Psrldq,
        X86RawId::Psllw,
        X86RawId::Pslld,
        X86RawId::Psllq,
        X86RawId::Psrlw,
        X86RawId::Psrld,
        X86RawId::Psrlq,
        X86RawId::Psraw,
        X86RawId::Psrad,
        X86RawId::Pextrw,
        X86RawId::Pinsrw,
    ] {
        assert_eq!(id.timing(), RawTiming::DitSafe, "{id:?} must be DitSafe");
        assert_eq!(id.effect(), RawEffect::PureDet);
    }

    // Verify bit-scan/popcnt and register-count SSE2 shifts are `LeakInputs`.
    for id in [
        X86RawId::Bsf64,
        X86RawId::Bsr64,
        X86RawId::Tzcnt64,
        X86RawId::Lzcnt64,
        X86RawId::Popcnt64,
        X86RawId::PslldqReg,
        X86RawId::PsrldqReg,
        X86RawId::PsllwReg,
        X86RawId::PslldReg,
        X86RawId::PsllqReg,
        X86RawId::PsrlwReg,
        X86RawId::PsrldReg,
        X86RawId::PsrlqReg,
        X86RawId::PsrawReg,
        X86RawId::PsradReg,
    ] {
        assert_eq!(
            id.timing(),
            RawTiming::LeakInputs,
            "{id:?} must be LeakInputs"
        );
    }

    // Verify scalar FP, MXCSR, and `RCL`/`RCR` ops are `VarTime` matching
    // `X86/Trusted/Linux/Effects.lean`.
    for id in [
        X86RawId::Addsd,
        X86RawId::Addss,
        X86RawId::Subss,
        X86RawId::Mulss,
        X86RawId::Divss,
        X86RawId::Sqrtss,
        X86RawId::Minss,
        X86RawId::Maxss,
        X86RawId::Minsd,
        X86RawId::Maxsd,
        X86RawId::Ucomiss,
        X86RawId::Ucomisd,
        X86RawId::Comiss,
        X86RawId::Comisd,
        X86RawId::Cvtsi2ss32,
        X86RawId::Cvtsi2sd64,
        X86RawId::Cvttss2si32,
        X86RawId::Cvttsd2si64,
        X86RawId::Cvtss2sd,
        X86RawId::Cvtsd2ss,
        X86RawId::ReadMxcsr,
        X86RawId::ValidateMxcsr,
        X86RawId::Cmpss,
        X86RawId::Cmpsd,
        X86RawId::Rcl,
        X86RawId::Rcr,
    ] {
        assert_eq!(id.timing(), RawTiming::VarTime, "{id:?} must be VarTime");
    }
}

#[test]
fn hashbrown_swisstable_sse2_probe() {
    // Hashbrown SwissTable Group::match_byte(rdi = ctrl_ptr, esi = tag) -> eax = index or -1:
    //   0x00: 66 0F 6E C6       movd      xmm0, esi
    //   0x04: F3 0F 6F 0F       movdqu    xmm1, [rdi]
    //   0x08: 66 0F 60 C0       punpcklbw xmm0, xmm0
    //   0x0C: 66 0F 61 C0       punpcklwd xmm0, xmm0
    //   0x10: 66 0F 70 C0 00    pshufd    xmm0, xmm0, 0
    //   0x15: 66 0F 74 C1       pcmpeqb   xmm0, xmm1
    //   0x19: 66 0F D7 C0       pmovmskb  eax, xmm0
    //   0x1D: 85 C0             test      eax, eax
    //   0x1F: 74 04             jz        +4 (0x25)
    //   0x21: 0F BC C0          bsf       eax, eax
    //   0x24: C3                ret
    //   0x25: B8 FF FF FF FF    mov       eax, -1
    //   0x2A: C3                ret
    let bytes: &[u8] = &[
        0x66, 0x0F, 0x6E, 0xC6, // movd xmm0, esi
        0xF3, 0x0F, 0x6F, 0x0F, // movdqu xmm1, [rdi]
        0x66, 0x0F, 0x60, 0xC0, // punpcklbw xmm0, xmm0
        0x66, 0x0F, 0x61, 0xC0, // punpcklwd xmm0, xmm0
        0x66, 0x0F, 0x70, 0xC0, 0x00, // pshufd xmm0, xmm0, 0
        0x66, 0x0F, 0x74, 0xC1, // pcmpeqb xmm0, xmm1
        0x66, 0x0F, 0xD7, 0xC0, // pmovmskb eax, xmm0
        0x85, 0xC0, // test eax, eax
        0x74, 0x04, // jz not_found
        0x0F, 0xBC, 0xC0, // bsf eax, eax
        0xC3, // ret
        0xB8, 0xFF, 0xFF, 0xFF, 0xFF, // mov eax, -1
        0xC3, // ret
    ];

    for lm in [LeakModel::Erased, LeakModel::Traced] {
        let out = lift_and_check("swisstable_match_byte", bytes, 2, 1, 0, 0, lm);
        let raw_ids: Vec<u32> = out
            .l1_fn
            .blocks
            .iter()
            .flat_map(|b| b.stmts.iter())
            .filter_map(|s| match s.op {
                Op::IsaRaw { id, .. } => Some(id),
                _ => None,
            })
            .collect();
        for expected in [
            X86RawId::Zext64ToV128.id(),
            X86RawId::Punpcklbw.id(),
            X86RawId::Punpcklwd.id(),
            X86RawId::Pshufd.id(),
            X86RawId::Pcmpeqb.id(),
            X86RawId::Pmovmskb.id(),
            X86RawId::Bsf64.id(),
        ] {
            assert!(
                raw_ids.contains(&expected),
                "missing expected RawId {expected} in SwissTable L1 IR: {raw_ids:?}"
            );
        }
        let leak = analyze_leak_events(&out.l1_fn);
        assert!(
            leak.var_time_raw_ids.is_empty(),
            "Hashbrown SwissTable SSE2 probe must contain zero VarTime islands"
        );
    }
}

#[test]
fn sse2_integer_vector_instructions_decode_and_lift() {
    // Exercise every newly added SSE2 integer/vector instruction in one straight-line function.
    let bytes: &[u8] = &[
        // movd / movq (GPR <-> XMM, mem, XMM <-> XMM/m64)
        0x66, 0x0F, 0x6E, 0xC7, // movd xmm0, edi
        0x66, 0x48, 0x0F, 0x6E, 0xCE, // movq xmm1, rsi
        0x66, 0x0F, 0x7E, 0xC0, // movd eax, xmm0
        0x66, 0x48, 0x0F, 0x7E, 0xCA, // movq rdx, xmm1
        0xF3, 0x0F, 0x7E, 0x17, // movq xmm2, [rdi]
        0x66, 0x0F, 0xD6, 0x17, // movq [rdi], xmm2
        // pcmpeq* / pcmpgt*
        0x66, 0x0F, 0x74, 0xC1, // pcmpeqb xmm0, xmm1
        0x66, 0x0F, 0x75, 0xC1, // pcmpeqw xmm0, xmm1
        0x66, 0x0F, 0x76, 0xC1, // pcmpeqd xmm0, xmm1
        0x66, 0x0F, 0x64, 0xC1, // pcmpgtb xmm0, xmm1
        0x66, 0x0F, 0x65, 0xC1, // pcmpgtw xmm0, xmm1
        0x66, 0x0F, 0x66, 0xC1, // pcmpgtd xmm0, xmm1
        // padd* / psub*
        0x66, 0x0F, 0xFC, 0xC1, // paddb xmm0, xmm1
        0x66, 0x0F, 0xFD, 0xC1, // paddw xmm0, xmm1
        0x66, 0x0F, 0xFE, 0xC1, // paddd xmm0, xmm1
        0x66, 0x0F, 0xD4, 0xC1, // paddq xmm0, xmm1
        0x66, 0x0F, 0xF8, 0xC1, // psubb xmm0, xmm1
        0x66, 0x0F, 0xF9, 0xC1, // psubw xmm0, xmm1
        0x66, 0x0F, 0xFA, 0xC1, // psubd xmm0, xmm1
        0x66, 0x0F, 0xFB, 0xC1, // psubq xmm0, xmm1
        // pandn / xorps / xorpd / orps / orpd / andps / andpd / andnps / andnpd
        0x66, 0x0F, 0xDF, 0xC1, // pandn xmm0, xmm1
        0x0F, 0x57, 0xC1, // xorps xmm0, xmm1
        0x66, 0x0F, 0x57, 0xC1, // xorpd xmm0, xmm1
        0x0F, 0x56, 0xC1, // orps xmm0, xmm1
        0x66, 0x0F, 0x56, 0xC1, // orpd xmm0, xmm1
        0x0F, 0x54, 0xC1, // andps xmm0, xmm1
        0x66, 0x0F, 0x54, 0xC1, // andpd xmm0, xmm1
        0x0F, 0x55, 0xC1, // andnps xmm0, xmm1
        0x66, 0x0F, 0x55, 0xC1, // andnpd xmm0, xmm1
        // punpck*
        0x66, 0x0F, 0x60, 0xC1, // punpcklbw xmm0, xmm1
        0x66, 0x0F, 0x68, 0xC1, // punpckhbw xmm0, xmm1
        0x66, 0x0F, 0x61, 0xC1, // punpcklwd xmm0, xmm1
        0x66, 0x0F, 0x69, 0xC1, // punpckhwd xmm0, xmm1
        0x66, 0x0F, 0x62, 0xC1, // punpckldq xmm0, xmm1
        0x66, 0x0F, 0x6A, 0xC1, // punpckhdq xmm0, xmm1
        0x66, 0x0F, 0x6C, 0xC1, // punpcklqdq xmm0, xmm1
        0x66, 0x0F, 0x6D, 0xC1, // punpckhqdq xmm0, xmm1
        // pshufd / pshufhw / pshuflw
        0x66, 0x0F, 0x70, 0xC1, 0x1B, // pshufd xmm0, xmm1, 0x1B
        0xF3, 0x0F, 0x70, 0xC1, 0xE4, // pshufhw xmm0, xmm1, 0xE4
        0xF2, 0x0F, 0x70, 0xC1, 0xE4, // pshuflw xmm0, xmm1, 0xE4
        // immediate shifts: pslldq / psrldq / psll* / psrl* / psra*
        0x66, 0x0F, 0x73, 0xF8, 0x02, // pslldq xmm0, 2
        0x66, 0x0F, 0x73, 0xD8, 0x02, // psrldq xmm0, 2
        0x66, 0x0F, 0x71, 0xF0, 0x03, // psllw xmm0, 3
        0x66, 0x0F, 0x72, 0xF0, 0x03, // pslld xmm0, 3
        0x66, 0x0F, 0x73, 0xF0, 0x03, // psllq xmm0, 3
        0x66, 0x0F, 0x71, 0xD0, 0x03, // psrlw xmm0, 3
        0x66, 0x0F, 0x72, 0xD0, 0x03, // psrld xmm0, 3
        0x66, 0x0F, 0x73, 0xD0, 0x03, // psrlq xmm0, 3
        0x66, 0x0F, 0x71, 0xE0, 0x03, // psraw xmm0, 3
        0x66, 0x0F, 0x72, 0xE0, 0x03, // psrad xmm0, 3
        // register shifts
        0x66, 0x0F, 0xF1, 0xC1, // psllw xmm0, xmm1
        0x66, 0x0F, 0xF2, 0xC1, // pslld xmm0, xmm1
        0x66, 0x0F, 0xF3, 0xC1, // psllq xmm0, xmm1
        0x66, 0x0F, 0xD1, 0xC1, // psrlw xmm0, xmm1
        0x66, 0x0F, 0xD2, 0xC1, // psrld xmm0, xmm1
        0x66, 0x0F, 0xD3, 0xC1, // psrlq xmm0, xmm1
        0x66, 0x0F, 0xE1, 0xC1, // psraw xmm0, xmm1
        0x66, 0x0F, 0xE2, 0xC1, // psrad xmm0, xmm1
        // pextrw / pinsrw / pminub / pmaxub / pavgb / pmuludq / packuswb
        0x66, 0x0F, 0xC5, 0xC0, 0x02, // pextrw eax, xmm0, 2
        0x66, 0x0F, 0xC4, 0xC0, 0x01, // pinsrw xmm0, eax, 1
        0x66, 0x0F, 0xDA, 0xC1, // pminub xmm0, xmm1
        0x66, 0x0F, 0xDE, 0xC1, // pmaxub xmm0, xmm1
        0x66, 0x0F, 0xE0, 0xC1, // pavgb xmm0, xmm1
        0x66, 0x0F, 0xF4, 0xC1, // pmuludq xmm0, xmm1
        0x66, 0x0F, 0x67, 0xC1, // packuswb xmm0, xmm1
        0xC3, // ret
    ];

    let out = lift_and_check("sse2_all_ops", bytes, 2, 1, 2, 1, LeakModel::Traced);
    let leak = analyze_leak_events(&out.l1_fn);
    assert!(
        leak.var_time_raw_ids.is_empty(),
        "pure SSE2 integer/vector ops must have zero VarTime islands"
    );
    assert!(
        !leak
            .events
            .iter()
            .any(|e| matches!(e, LeakEvent::RawVarTime { .. })),
        "pure SSE2 integer/vector ops must emit zero RawVarTime events"
    );
    let expected_reg_shift_ids: [u32; 8] = [
        X86RawId::PsllwReg.id(),
        X86RawId::PslldReg.id(),
        X86RawId::PsllqReg.id(),
        X86RawId::PsrlwReg.id(),
        X86RawId::PsrldReg.id(),
        X86RawId::PsrlqReg.id(),
        X86RawId::PsrawReg.id(),
        X86RawId::PsradReg.id(),
    ];
    let raw_input_ids: Vec<u32> = leak
        .events
        .iter()
        .filter_map(|e| match e {
            LeakEvent::RawInputs { id, .. } => Some(*id),
            _ => None,
        })
        .collect();
    assert_eq!(
        raw_input_ids.as_slice(),
        &expected_reg_shift_ids,
        "only the 8 register-count SSE2 shifts may emit RawInputs events"
    );
}

#[test]
fn ryu_scalar_fp_and_mxcsr_decode_lift_and_vartime() {
    // Ryu-style scalar FP routine: load double, convert int64->double, compare with ucomisd,
    // branch, store result.
    //   0x00: F2 0F 10 07       movsd    xmm0, [rdi]
    //   0x04: F2 48 0F 2A CE    cvtsi2sd xmm1, rsi
    //   0x09: 66 0F 2E C1       ucomisd  xmm0, xmm1
    //   0x0D: 77 04             ja       +4 (0x13)
    //   0x0F: F2 0F 58 C1       addsd    xmm0, xmm1
    //   0x13: F2 0F 11 07       movsd    [rdi], xmm0
    //   0x17: C3                ret
    let ryu_bytes: &[u8] = &[
        0xF2, 0x0F, 0x10, 0x07, // movsd xmm0, [rdi]
        0xF2, 0x48, 0x0F, 0x2A, 0xCE, // cvtsi2sd xmm1, rsi
        0x66, 0x0F, 0x2E, 0xC1, // ucomisd xmm0, xmm1
        0x77, 0x04, // ja +4
        0xF2, 0x0F, 0x58, 0xC1, // addsd xmm0, xmm1
        0xF2, 0x0F, 0x11, 0x07, // movsd [rdi], xmm0
        0xC3, // ret
    ];
    let ryu_out = lift_and_check("ryu_compare_and_add", ryu_bytes, 2, 0, 0, 1, LeakModel::Erased);
    let ryu_leak = analyze_leak_events(&ryu_out.l1_fn);
    assert!(
        !ryu_leak.var_time_raw_ids.is_empty(),
        "Ryu scalar FP ops (`cvtsi2sd`, `ucomisd`, `addsd`) must report VarTime"
    );

    // Exhaustive scalar FP + MXCSR coverage:
    let fp_all_bytes: &[u8] = &[
        0xF3, 0x0F, 0x10, 0xC1, // movss xmm0, xmm1
        0xF3, 0x0F, 0x10, 0x0F, // movss xmm1, [rdi]
        0xF3, 0x0F, 0x11, 0x0F, // movss [rdi], xmm1
        0xF2, 0x0F, 0x10, 0xC1, // movsd xmm0, xmm1
        0xF3, 0x0F, 0x58, 0xC1, // addss xmm0, xmm1
        0xF3, 0x0F, 0x5C, 0xC1, // subss xmm0, xmm1
        0xF3, 0x0F, 0x59, 0xC1, // mulss xmm0, xmm1
        0xF3, 0x0F, 0x5E, 0xC1, // divss xmm0, xmm1
        0xF3, 0x0F, 0x51, 0xC1, // sqrtss xmm0, xmm1
        0xF3, 0x0F, 0x5D, 0xC1, // minss xmm0, xmm1
        0xF3, 0x0F, 0x5F, 0xC1, // maxss xmm0, xmm1
        0xF2, 0x0F, 0x5D, 0xC1, // minsd xmm0, xmm1
        0xF2, 0x0F, 0x5F, 0xC1, // maxsd xmm0, xmm1
        0x0F, 0x2E, 0xC1, // ucomiss xmm0, xmm1
        0x66, 0x0F, 0x2E, 0xC1, // ucomisd xmm0, xmm1
        0x0F, 0x2F, 0xC1, // comiss xmm0, xmm1
        0x66, 0x0F, 0x2F, 0xC1, // comisd xmm0, xmm1
        0xF3, 0x0F, 0xC2, 0xC1, 0x01, // cmpss xmm0, xmm1, 1
        0xF2, 0x0F, 0xC2, 0xC1, 0x01, // cmpsd xmm0, xmm1, 1
        0xF3, 0x0F, 0x2A, 0xC6, // cvtsi2ss xmm0, esi
        0xF2, 0x48, 0x0F, 0x2A, 0xC6, // cvtsi2sd xmm0, rsi
        0xF3, 0x0F, 0x2C, 0xC0, // cvttss2si eax, xmm0
        0xF2, 0x48, 0x0F, 0x2C, 0xC0, // cvttsd2si rax, xmm0
        0xF3, 0x0F, 0x2D, 0xC0, // cvtss2si eax, xmm0
        0xF2, 0x48, 0x0F, 0x2D, 0xC0, // cvtsd2si rax, xmm0
        0xF3, 0x0F, 0x5A, 0xC1, // cvtss2sd xmm0, xmm1
        0xF2, 0x0F, 0x5A, 0xC1, // cvtsd2ss xmm0, xmm1
        0x0F, 0xAE, 0x1F, // stmxcsr [rdi]
        0x0F, 0xAE, 0x17, // ldmxcsr [rdi]
        0xC3, // ret
    ];
    let fp_out = lift_and_check("scalar_fp_all", fp_all_bytes, 2, 1, 2, 1, LeakModel::Erased);
    assert!(
        fp_out.l1_fn.blocks[0].stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::InsertLane128 { lo: 0, width: 32 },
                ..
            }
        )),
        "reg-reg movss must lower via InsertLane128(0, 32)"
    );
    assert!(
        fp_out.l1_fn.blocks[0].stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::InsertLane128 { lo: 0, width: 64 },
                ..
            }
        )),
        "reg-reg movsd must lower via InsertLane128(0, 64)"
    );
    assert!(
        fp_out
            .l1_fn
            .blocks[0]
            .stmts
            .iter()
            .any(|s| matches!(s.op, Op::Assert { .. })),
        "ldmxcsr must emit Op::Assert validating MXCSR reserved/mode bits"
    );
    let fp_leak = analyze_leak_events(&fp_out.l1_fn);
    assert!(!fp_leak.var_time_raw_ids.is_empty());
    let var_time_count = fp_leak
        .events
        .iter()
        .filter(|e| matches!(e, LeakEvent::RawVarTime { .. }))
        .count();
    assert!(
        var_time_count >= 25,
        "expected >=25 VarTime FP/MXCSR events, got {var_time_count}"
    );
}

#[test]
fn integer_bit_atomic_and_string_instructions() {
    // Bit, double-shift, atomic, and fence operations:
    let bit_atomic_bytes: &[u8] = &[
        0x48, 0x0F, 0xA4, 0xF0, 0x05, // shld rax, rsi, 5
        0x48, 0x0F, 0xA5, 0xF0, // shld rax, rsi, cl
        0x48, 0x0F, 0xAC, 0xF0, 0x05, // shrd rax, rsi, 5
        0x48, 0x0F, 0xAD, 0xF0, // shrd rax, rsi, cl
        0x48, 0x0F, 0xA3, 0xF0, // bt rax, rsi
        0x48, 0x0F, 0xAB, 0xF0, // bts rax, rsi
        0x48, 0x0F, 0xB3, 0xF0, // btr rax, rsi
        0x48, 0x0F, 0xBB, 0xF0, // btc rax, rsi
        0x48, 0x0F, 0xBA, 0xE0, 0x07, // bt rax, 7
        0xF0, 0x48, 0x0F, 0xBA, 0x2F, 0x03, // lock bts qword [rdi], 3
        0x48, 0x91, // xchg rax, rcx
        0x48, 0x87, 0x07, // xchg [rdi], rax (implicitly locked)
        0xF0, 0x48, 0x0F, 0xB1, 0x17, // lock cmpxchg [rdi], rdx
        0xF0, 0x48, 0x0F, 0xC1, 0x07, // lock xadd [rdi], rax
        0xF0, 0x48, 0x01, 0x17, // lock add [rdi], rdx
        0xF0, 0x48, 0xFF, 0x07, // lock inc qword [rdi]
        0xF3, 0x48, 0x0F, 0xBD, 0xC6, // lzcnt rax, rsi
        0xF3, 0x48, 0x0F, 0xBC, 0xC6, // tzcnt rax, rsi
        0xF3, 0x48, 0x0F, 0xB8, 0xC6, // popcnt rax, rsi
        0x0F, 0xAE, 0xF0, // mfence
        0xF3, 0x90, // pause
        0xC3, // ret
    ];

    let out = lift_and_check("bit_atomic_all", bit_atomic_bytes, 4, 1, 0, 0, LeakModel::Erased);
    let stmts = &out.l1_fn.blocks[0].stmts;
    assert!(
        stmts.iter().any(|s| matches!(
            s.op,
            Op::CasAtm {
                order: MemOrder::SeqCst,
                ..
            }
        )),
        "lock cmpxchg must lower to Op::CasAtm(SeqCst)"
    );
    assert!(
        stmts.iter().any(|s| matches!(
            s.op,
            Op::RmwAtm {
                op: RmwOp::Xchg,
                order: MemOrder::SeqCst,
                ..
            }
        )),
        "xchg [mem], reg must lower to Op::RmwAtm(Xchg, SeqCst)"
    );
    assert!(
        stmts.iter().any(|s| matches!(
            s.op,
            Op::RmwAtm {
                op: RmwOp::Add,
                order: MemOrder::SeqCst,
                ..
            }
        )),
        "lock xadd/add/inc must lower to Op::RmwAtm(Add, SeqCst)"
    );
    assert!(
        stmts.iter().any(|s| matches!(
            s.op,
            Op::RmwAtm {
                op: RmwOp::Or,
                order: MemOrder::SeqCst,
                ..
            }
        )),
        "lock bts must lower to Op::RmwAtm(Or, SeqCst)"
    );

    // `repne scasb` (strlen core) & `repe cmpsb` (memcmp core) self-looping blocks:
    let scas_bytes: &[u8] = &[
        0xFC, // cld
        0x31, 0xC0, // xor eax, eax
        0xF2, 0xAE, // repne scasb
        0x48, 0x89, 0xC8, // mov rax, rcx
        0xC3, // ret
    ];
    let scas_out = lift_and_check("repne_scasb", scas_bytes, 3, 1, 0, 0, LeakModel::Erased);
    assert!(
        scas_out.l1_fn.blocks.iter().any(|b| matches!(
            b.term,
            Term::CondBr {
                then_blk,
                else_blk,
                ..
            } if then_blk == b.id || else_blk == b.id
        )),
        "repne scasb must produce a 1-block self-loop"
    );

    let cmps_bytes: &[u8] = &[
        0xFC, // cld
        0xF3, 0xA6, // repe cmpsb
        0x0F, 0x94, 0xC0, // sete al
        0x0F, 0xB6, 0xC0, // movzx eax, al
        0xC3, // ret
    ];
    let cmps_out = lift_and_check("repe_cmpsb", cmps_bytes, 3, 1, 0, 0, LeakModel::Erased);
    assert!(
        cmps_out.l1_fn.blocks.iter().any(|b| matches!(
            b.term,
            Term::CondBr {
                then_blk,
                else_blk,
                ..
            } if then_blk == b.id || else_blk == b.id
        )),
        "repe cmpsb must produce a 1-block self-loop"
    );
}

#[test]
fn x86_decompile_v4_census_on_synthetic_elf_object() {
    // Build a synthetic EM_X86_64 relocatable ELF `.o` with 3 liftable functions
    // (Hashbrown SSE2, Ryu scalar FP, atomic CAS+XADD) + 1 intentional AVX blocker.
    let mut obj = Object::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
    let text_sec = obj.section_id(StandardSection::Text);

    let fns: &[(&str, &[u8])] = &[
        (
            "swisstable_probe",
            &[
                0x66, 0x0F, 0x6E, 0xC6, // movd xmm0, esi
                0xF3, 0x0F, 0x6F, 0x0F, // movdqu xmm1, [rdi]
                0x66, 0x0F, 0x74, 0xC1, // pcmpeqb xmm0, xmm1
                0x66, 0x0F, 0xD7, 0xC0, // pmovmskb eax, xmm0
                0x0F, 0xBC, 0xC0, // bsf eax, eax
                0xC3, // ret
            ],
        ),
        (
            "ryu_fp_compare",
            &[
                0xF2, 0x0F, 0x10, 0x07, // movsd xmm0, [rdi]
                0xF2, 0x48, 0x0F, 0x2A, 0xCE, // cvtsi2sd xmm1, rsi
                0x66, 0x0F, 0x2E, 0xC1, // ucomisd xmm0, xmm1
                0xF2, 0x0F, 0x58, 0xC1, // addsd xmm0, xmm1
                0xC3, // ret
            ],
        ),
        (
            "atomic_cas_xadd",
            &[
                0x48, 0x89, 0xF0, // mov rax, rsi
                0xF0, 0x48, 0x0F, 0xB1, 0x17, // lock cmpxchg [rdi], rdx
                0xF0, 0x48, 0x0F, 0xC1, 0x07, // lock xadd [rdi], rax
                0xC3, // ret
            ],
        ),
        (
            "cpuid_blocker",
            &[
                0x0F, 0xA2, // cpuid (intentionally unsupported by V4 lifter)
                0xC3, // ret
            ],
        ),
    ];

    for &(name, code) in fns {
        let off = obj.append_section_data(text_sec, code, 16);
        obj.add_symbol(Symbol {
            name: name.as_bytes().to_vec(),
            value: off,
            size: code.len() as u64,
            kind: SymbolKind::Text,
            scope: SymbolScope::Linkage,
            weak: false,
            section: SymbolSection::Section(text_sec),
            flags: SymbolFlags::None,
        });
    }

    let elf_bytes = obj.write().expect("write synthetic EM_X86_64 ELF");

    // 1. In-process census API check.
    let report = run_x86_v4_census_bytes("synthetic.o", &elf_bytes, &X86CensusOptions::default())
        .expect("run x86 v4 census");
    assert_eq!(report.total_fns, 4);
    assert_eq!(report.lifted_fns, 3);
    assert_eq!(report.fallback_fns, 1);
    assert_eq!(report.lifted_insns, 6 + 5 + 4);
    assert!(report.island_dit_safe >= 3);
    assert!(report.island_leak_inputs >= 1);
    assert!(report.island_var_time >= 3);
    assert_eq!(report.blockers.len(), 1);
    assert_eq!(report.blockers[0].key, "decode:0F A2");
    assert_eq!(report.blockers[0].example_fn, "cpuid_blocker");

    // 2. Subprocess CLI check (`x86-decompile --v4-census ... --json --filter`).
    let tmp_path = std::env::temp_dir().join(format!(
        "vdec_x86_census_test_{}.o",
        std::process::id()
    ));
    std::fs::write(&tmp_path, &elf_bytes).expect("write temp synthetic.o");

    let bin = env!("CARGO_BIN_EXE_x86-decompile");
    let out_text = Command::new(bin)
        .arg("--v4-census")
        .arg(&tmp_path)
        .output()
        .expect("run x86-decompile text mode");
    assert!(
        out_text.status.success(),
        "x86-decompile failed: {}",
        String::from_utf8_lossy(&out_text.stderr)
    );
    let stdout_text = String::from_utf8_lossy(&out_text.stdout);
    assert!(stdout_text.contains("Functions:          4 total (3 lifted, 1 whole-fn fallback)"));
    assert!(stdout_text.contains("decode:0F A2"));

    let out_json = Command::new(bin)
        .arg("--v4-census")
        .arg(&tmp_path)
        .arg("--filter")
        .arg("swisstable")
        .arg("--json")
        .output()
        .expect("run x86-decompile json+filter mode");
    let _ = std::fs::remove_file(&tmp_path);
    assert!(
        out_json.status.success(),
        "x86-decompile --json failed: {}",
        String::from_utf8_lossy(&out_json.stderr)
    );
    let parsed: serde_json::Value =
        serde_json::from_slice(&out_json.stdout).expect("parse census JSON");
    assert_eq!(parsed["total_fns"], 1);
    assert_eq!(parsed["lifted_fns"], 1);
    assert_eq!(parsed["fallback_fns"], 0);
    assert_eq!(parsed["liftability_pct"], 100.0);
}

#[test]
fn sse_shift_reg_is_leak_inputs_and_rcl_rcr_are_var_time() {
    // `psllw xmm0, xmm1` (`66 0F F1 C1`) + `ret` (`C3`): register-count shift uses `PsllwReg`
    // (`RawTiming::LeakInputs`), while immediate `psllw xmm0, 3` (`66 0F 71 F0 03`) uses `Psllw`
    // (`RawTiming::DitSafe`).
    let sse_shift_reg_bytes: &[u8] = &[0x66, 0x0F, 0xF1, 0xC1, 0xC3];
    let out_reg = lift_and_check("sse_shift_reg", sse_shift_reg_bytes, 0, 0, 2, 1, LeakModel::Traced);
    assert!(out_reg.l1_fn.blocks[0]
        .stmts
        .iter()
        .any(|s| matches!(s.op, Op::IsaRaw { id, .. } if id == X86RawId::PsllwReg.id())));
    let reg_leaks = analyze_leak_events(&out_reg.l2_fn);
    assert!(reg_leaks.ct_admissible());
    assert!(reg_leaks
        .events
        .iter()
        .any(|e| matches!(e, LeakEvent::RawInputs { id, .. } if *id == X86RawId::PsllwReg.id())));

    let sse_shift_imm_bytes: &[u8] = &[0x66, 0x0F, 0x71, 0xF0, 0x03, 0xC3];
    let out_imm = lift_and_check("sse_shift_imm", sse_shift_imm_bytes, 0, 0, 1, 1, LeakModel::Traced);
    assert!(out_imm.l1_fn.blocks[0]
        .stmts
        .iter()
        .any(|s| matches!(s.op, Op::IsaRaw { id, .. } if id == X86RawId::Psllw.id())));
    let imm_leaks = analyze_leak_events(&out_imm.l2_fn);
    assert!(imm_leaks.ct_admissible());
    assert!(!imm_leaks
        .events
        .iter()
        .any(|e| matches!(e, LeakEvent::RawInputs { .. })));

    // `add rdi, rsi; rcl rdi, 1; mov rax, rdi; ret` and
    // `add rdi, rsi; rcr rdi, cl; mov rax, rdi; ret` both lower to `VarTime` raw islands
    // (rejected by CT admissibility analysis regardless of LeakModel).
    let rcl_bytes: &[u8] = &[
        0x48, 0x01, 0xF7, // add rdi, rsi (defines CF, OF)
        0x48, 0xD1, 0xD7, // rcl rdi, 1
        0x48, 0x89, 0xF8, // mov rax, rdi
        0xC3, // ret
    ];
    let out_rcl = lift_and_check("rcl_one", rcl_bytes, 2, 1, 0, 0, LeakModel::Traced);
    assert!(out_rcl.l1_fn.blocks[0]
        .stmts
        .iter()
        .any(|s| matches!(s.op, Op::IsaRaw { id, .. } if id == X86RawId::Rcl.id())));
    let rcl_leaks = analyze_leak_events(&out_rcl.l2_fn);
    assert!(!rcl_leaks.ct_admissible());
    assert!(rcl_leaks.var_time_raw_ids.contains(&X86RawId::Rcl.id()));

    let rcr_bytes: &[u8] = &[
        0x48, 0x01, 0xF7, // add rdi, rsi (defines CF, OF)
        0x48, 0xD3, 0xDF, // rcr rdi, cl
        0x48, 0x89, 0xF8, // mov rax, rdi
        0xC3, // ret
    ];
    let out_rcr = lift_and_check("rcr_cl", rcr_bytes, 4, 1, 0, 0, LeakModel::Erased);
    assert!(out_rcr.l1_fn.blocks[0]
        .stmts
        .iter()
        .any(|s| matches!(s.op, Op::IsaRaw { id, .. } if id == X86RawId::Rcr.id())));
    let rcr_leaks = analyze_leak_events(&out_rcr.l2_fn);
    assert!(!rcr_leaks.ct_admissible());
    assert!(rcr_leaks.var_time_raw_ids.contains(&X86RawId::Rcr.id()));
}

#[test]
fn ymm_hi_locs_and_ssse3_avx2_raw_ids_match_contract() {
    use vdec_x86::X86Loc;
    let all = X86Loc::all_tracked();
    assert_eq!(all.len(), 55);
    assert_eq!(all[39], X86Loc::YmmHi0);
    assert_eq!(all[54], X86Loc::YmmHi15);
    assert_eq!(X86Loc::YmmHi0.lean_name(), "ymmHi .xmm0");
    assert_eq!(X86Loc::YmmHi15.lean_name(), "ymmHi .xmm15");
    assert_eq!(X86Loc::YmmHi0.ty(), vdec_core::ir::Ty::V128);

    let expected: &[(X86RawId, u32, usize, usize)] = &[
        (X86RawId::Pshufb, 11, 2, 1),
        (X86RawId::Pmulhuw, 111, 2, 1),
        (X86RawId::Pmullw, 112, 2, 1),
        (X86RawId::Psubusb, 113, 2, 1),
        (X86RawId::Pmaddubsw, 114, 2, 1),
        (X86RawId::Pmaddwd, 115, 2, 1),
        (X86RawId::Pblendw, 116, 3, 1),
        (X86RawId::Pblendd, 117, 3, 1),
        (X86RawId::BroadcastB, 118, 1, 1),
        (X86RawId::BroadcastW, 119, 1, 1),
        (X86RawId::BroadcastD, 120, 1, 1),
        (X86RawId::AvxVpermd, 121, 4, 2),
        (X86RawId::AvxVpermq, 122, 3, 2),
        (X86RawId::AvxVptest256, 123, 4, 2),
    ];
    for &(rid, num, n_args, n_rets) in expected {
        assert_eq!(rid.id(), num);
        let spec = rid.spec();
        assert_eq!(spec.effect, RawEffect::PureDet);
        assert_eq!(spec.timing, RawTiming::DitSafe);
        assert_eq!(spec.arg_tys.len(), n_args, "arg count for {rid:?}");
        assert_eq!(spec.ret_tys.len(), n_rets, "ret count for {rid:?}");
    }
}

#[test]
fn ssse3_and_avx2_instructions_decode_lift_and_check_wf() {
    // Legacy SSSE3/SSE2 + multi-byte `cs nopw` + `66 90`:
    // rdi = src ptr (aligned), rsi = dst ptr
    let ssse3_bytes: &[u8] = &[
        0x66, 0x0F, 0x6F, 0x07, // movdqa xmm0, [rdi]
        0x66, 0x0F, 0x6F, 0x4F, 0x10, // movdqa xmm1, [rdi+16]
        0x66, 0x0F, 0x38, 0x00, 0xC1, // pshufb xmm0, xmm1
        0x66, 0x0F, 0xE4, 0xC1, // pmulhuw xmm0, xmm1
        0x66, 0x0F, 0xD5, 0xC1, // pmullw xmm0, xmm1
        0x66, 0x0F, 0xD8, 0xC1, // psubusb xmm0, xmm1
        0x66, 0x0F, 0x38, 0x04, 0xC1, // pmaddubsw xmm0, xmm1
        0x66, 0x0F, 0xF5, 0xC1, // pmaddwd xmm0, xmm1
        0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, // cs nopw 0(%rax,%rax,1)
        0x66, 0x90, // xchg ax, ax (nop)
        0xF3, 0x0F, 0x7F, 0x06, // movdqu [rsi], xmm0
        0x31, 0xC0, // xor eax, eax
        0xC3, // ret
    ];
    let out_ssse3 = lift_and_check("ssse3_kernel", ssse3_bytes, 2, 1, 0, 0, LeakModel::Traced);
    let ssse3_raws: Vec<u32> = out_ssse3.l1_fn.blocks[0]
        .stmts
        .iter()
        .filter_map(|s| match s.op {
            Op::IsaRaw { id, .. } => Some(id),
            _ => None,
        })
        .collect();
    for expected in [
        X86RawId::Pshufb.id(),
        X86RawId::Pmulhuw.id(),
        X86RawId::Pmullw.id(),
        X86RawId::Psubusb.id(),
        X86RawId::Pmaddubsw.id(),
        X86RawId::Pmaddwd.id(),
    ] {
        assert!(ssse3_raws.contains(&expected), "missing SSSE3 raw id {expected}");
    }
    assert!(analyze_leak_events(&out_ssse3.l2_fn).ct_admissible());

    // AVX2 256-bit kernel exercising vmovdqa, vmovdqu, vpxor (L=0 zeroing idiom),
    // vpbroadcast{b,w,d}, vpaddb, vpsubb, vpsubusb, vpand, vpor, vpcmpeqb, vpcmpgtb,
    // vpmulhuw, vpmaddubsw, vpmaddwd, vpshufb, vpsllw, vpsrld, vpblendw, vpblendd,
    // vpermd, vpermq, vptest, vzeroupper.
    let avx2_bytes: &[u8] = &[
        0xC5, 0xFD, 0x6F, 0x07, // vmovdqa ymm0, [rdi]
        0xC5, 0xFE, 0x6F, 0x4F, 0x20, // vmovdqu ymm1, [rdi+32]
        0xC5, 0xE9, 0xEF, 0xD2, // vpxor xmm2, xmm2, xmm2 (L=0 zeroing idiom)
        0xC4, 0xE2, 0x7D, 0x78, 0x1F, // vpbroadcastb ymm3, byte [rdi]
        0xC4, 0xE2, 0x7D, 0x79, 0x27, // vpbroadcastw ymm4, word [rdi]
        0xC4, 0xE2, 0x7D, 0x58, 0x2F, // vpbroadcastd ymm5, dword [rdi]
        0xC5, 0xFD, 0xFC, 0xC1, // vpaddb ymm0, ymm0, ymm1
        0xC5, 0xFD, 0xF8, 0xC3, // vpsubb ymm0, ymm0, ymm3
        0xC5, 0xFD, 0xD8, 0xC4, // vpsubusb ymm0, ymm0, ymm4
        0xC5, 0xFD, 0xDB, 0xC5, // vpand ymm0, ymm0, ymm5
        0xC5, 0xFD, 0xEB, 0xC2, // vpor ymm0, ymm0, ymm2
        0xC5, 0xFD, 0x74, 0xC9, // vpcmpeqb ymm1, ymm0, ymm1
        0xC5, 0xFD, 0x64, 0xD3, // vpcmpgtb ymm2, ymm0, ymm3
        0xC5, 0xFD, 0xE4, 0xC1, // vpmulhuw ymm0, ymm0, ymm1
        0xC4, 0xE2, 0x7D, 0x04, 0xC2, // vpmaddubsw ymm0, ymm0, ymm2
        0xC5, 0xFD, 0xF5, 0xC3, // vpmaddwd ymm0, ymm0, ymm3
        0xC4, 0xE2, 0x7D, 0x00, 0xC4, // vpshufb ymm0, ymm0, ymm4
        0xC5, 0xFD, 0x71, 0xF0, 0x04, // vpsllw ymm0, ymm0, 4
        0xC5, 0xFD, 0x72, 0xD0, 0x02, // vpsrld ymm0, ymm0, 2
        0xC4, 0xE3, 0x7D, 0x0E, 0xC1, 0xAA, // vpblendw ymm0, ymm0, ymm1, 0xAA
        0xC4, 0xE3, 0x7D, 0x02, 0xC2, 0xC0, // vpblendd ymm0, ymm0, ymm2, 0xC0
        0xC4, 0xE2, 0x7D, 0x36, 0xC5, // vpermd ymm0, ymm0, ymm5
        0xC4, 0xE3, 0xFD, 0x00, 0xC0, 0x94, // vpermq ymm0, ymm0, 0x94
        0xC4, 0xE2, 0x7D, 0x17, 0xC1, // vptest ymm0, ymm1
        0xC5, 0xFE, 0x7F, 0x06, // vmovdqu [rsi], ymm0
        0x0F, 0x94, 0xC0, // sete al
        0x0F, 0xB6, 0xC0, // movzx eax, al
        0xC5, 0xF8, 0x77, // vzeroupper
        0xC3, // ret
    ];
    let out_avx2 = lift_and_check("avx2_kernel", avx2_bytes, 2, 1, 0, 0, LeakModel::Traced);
    let avx2_raws: Vec<u32> = out_avx2.l1_fn.blocks[0]
        .stmts
        .iter()
        .filter_map(|s| match s.op {
            Op::IsaRaw { id, .. } => Some(id),
            _ => None,
        })
        .collect();
    for expected in [
        X86RawId::BroadcastB.id(),
        X86RawId::BroadcastW.id(),
        X86RawId::BroadcastD.id(),
        X86RawId::Paddb.id(),
        X86RawId::Psubb.id(),
        X86RawId::Psubusb.id(),
        X86RawId::Pand.id(),
        X86RawId::Por.id(),
        X86RawId::Pcmpeqb.id(),
        X86RawId::Pcmpgtb.id(),
        X86RawId::Pmulhuw.id(),
        X86RawId::Pmaddubsw.id(),
        X86RawId::Pmaddwd.id(),
        X86RawId::Pshufb.id(),
        X86RawId::Psllw.id(),
        X86RawId::Psrld.id(),
        X86RawId::Pblendw.id(),
        X86RawId::Pblendd.id(),
        X86RawId::AvxVpermd.id(),
        X86RawId::AvxVpermq.id(),
        X86RawId::AvxVptest256.id(),
    ] {
        assert!(avx2_raws.contains(&expected), "missing AVX2 raw id {expected}");
    }
    // `vmovdqa ymm0, [rdi]` must emit an `Op::Assert` (32-byte alignment check).
    assert!(out_avx2.l1_fn.blocks[0]
        .stmts
        .iter()
        .any(|s| matches!(s.op, Op::Assert { .. })));
    assert!(analyze_leak_events(&out_avx2.l2_fn).ct_admissible());
}
