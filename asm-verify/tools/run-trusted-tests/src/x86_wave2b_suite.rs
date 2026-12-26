// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Structured multi-oracle differential test suite for x86-64 Wave 2B (`AVX` / `AVX2` 128/256-bit
//! `VEX`, `VZEROUPPER` / `VZEROALL`, `F16C`, `FMA3`, and `CpuProfile` feature gating) (`[TEST ONLY]`).
//!
//! Every case starts with **non-zero initial `ymm_hi[0..16]`** canaries so that:
//! - 128-bit VEX instructions strictly test upper-128-bit zeroing of `ymm_hi[dst]` AND preservation
//!   of all non-destination `ymm_hi` lanes;
//! - 256-bit VEX instructions strictly test upper-lane computation AND non-destination preservation.
//!
//! Covers:
//! - **`VZEROUPPER` & `VZEROALL`** from full non-zero `xmm` + `ymm_hi` across all 16 registers.
//! - **VEX 128/256 moves & alignment**: `VMOVDQA`/`U`, `VMOVAPS`/`U`, `VMOVAPD`/`U`, `VLDDQU`,
//!   `VMOVNT*`, `VMOVD`/`Q`, `VMOVSS`/`SD`, `VMOVH/LPS`, `VMOVH/LPD`, `VMOVHLPS`/`LHPS`,
//!   `VMOVDDUP`/`SHDUP`/`SLDUP`, valid unaligned VEX ALU/FP memory operands, and aligned-move `#GP`.
//! - **VEX bitwise & test/mask**: `VPAND`/`N`/`OR`/`XOR`, `VAND`/`ANDN`/`OR`/`XOR` `PS`/`PD`,
//!   `VPTEST`, `VTESTPS`/`VTESTPD`, `VPMOVMSKB`, `VMOVMSKPS`/`PD`.
//! - **VEX 128/256 packed integer (2-byte `C5` & 3-byte `C4` VEX)**: arithmetic, saturation,
//!   multiply/madd, pack, shuffles, `VPALIGNR`, sign/abs, horizontal ops, min/max, compares,
//!   unpacks, immediate + 128-bit-count + AVX2 variable shifts (`VPSLLVD`/`Q`, `VPSRLVD`/`Q`,
//!   `VPSRAVD`), blends, `VPMOVZX*`/`VPMOVSX*` (exact-width page-boundary mem), and insert/extract.
//! - **Broadcasts, cross-lane permutes & `VMASKMOV*`/`VPMASKMOV*`**: `VBROADCAST*`, `VPBROADCAST*`
//!   (reg & exact-width boundary mem), `VINSERTF128`/`I128`, `VEXTRACTF128`/`I128`,
//!   `VPERM2F128`/`I128` (incl. bit-3/bit-7 zeroing), `VPERMD`/`Q`/`PS`/`PD`, `VPERMILPS`/`PD`,
//!   `VSHUF*`, `VUNPCK*`, and fault-suppressing masked loads/stores across unmapped/RO addresses.
//! - **VEX scalar & packed FP (128 & 256)**: `VADD`/`VSUB`/`VMUL`/`VDIV`/`VSQRT`/`VMIN`/`VMAX`,
//!   `VHADD`/`VHSUB`/`VADDSUB`, `VCMP*` across all 32 predicates (`0..31`), `VUCOMI*`/`VCOMI*`,
//!   `VCVT*`, and `VROUND*`.
//! - **`F16C`**: `VCVTPH2PS` and `VCVTPS2PH` (128 & 256, reg & boundary mem, normals, subnormals,
//!   ±0, ±Inf, qNaN/sNaN, all 4 rounding modes + MXCSR override).
//! - **`FMA3`**: all 6 families × `{132, 213, 231}` × `{SS, SD, PS128, PD128, PS256, PD256}`,
//!   single-rounding precision / overflow-recovery / catastrophic cancellation, signed zero,
//!   `0*Inf`, `Inf-Inf`, and 3-operand NaN priority.

use std::time::Instant;

use anyhow::Result;
use isa_oracle::x86::{
    MXCSR_DEFAULT, PERM_RW, PERM_RX, X86_NO_EXIT_RIP, X86FaultKind, X86Oracle, X86Outcome,
    X86State, X86TestInput, reg,
};

use crate::x86_compare::{X86CampaignReport, X86CaseMismatch, format_hex};
use crate::x86_lean::LeanX86Oracle;
use crate::x86_suite::{
    X86_CODE_BASE, X86_DATA_BASE, X86_DATA_LEN, X86Assembler, X86TestCase, clean_state,
};

/// Exclusive end of the mapped RW data region (`0x504000`). Placing an `N`-byte memory operand at
/// `X86_DATA_END - N` guarantees that any over-read or over-write faults `#PF`.
const X86_DATA_END: u64 = X86_DATA_BASE + X86_DATA_LEN;

/// Aligned 32-byte source buffer inside `X86_DATA_BASE`.
const SRC_ADDR: u64 = X86_DATA_BASE + 0x20;
/// Aligned 32-byte destination buffer inside `X86_DATA_BASE`.
const DST_ADDR: u64 = X86_DATA_BASE + 0x60;

fn pack_u8(lanes: [u8; 16]) -> u128 {
    u128::from_le_bytes(lanes)
}

fn pack_i16(lanes: [i16; 8]) -> u128 {
    let mut b = [0u8; 16];
    for i in 0..8 {
        b[2 * i..2 * i + 2].copy_from_slice(&lanes[i].to_le_bytes());
    }
    u128::from_le_bytes(b)
}

fn pack_u32(lanes: [u32; 4]) -> u128 {
    let mut b = [0u8; 16];
    for i in 0..4 {
        b[4 * i..4 * i + 4].copy_from_slice(&lanes[i].to_le_bytes());
    }
    u128::from_le_bytes(b)
}

fn pack_i32(lanes: [i32; 4]) -> u128 {
    let mut b = [0u8; 16];
    for i in 0..4 {
        b[4 * i..4 * i + 4].copy_from_slice(&lanes[i].to_le_bytes());
    }
    u128::from_le_bytes(b)
}

fn pack_u64(lanes: [u64; 2]) -> u128 {
    let mut b = [0u8; 16];
    b[0..8].copy_from_slice(&lanes[0].to_le_bytes());
    b[8..16].copy_from_slice(&lanes[1].to_le_bytes());
    u128::from_le_bytes(b)
}

fn pack_f32(lanes: [f32; 4]) -> u128 {
    pack_u32([
        lanes[0].to_bits(),
        lanes[1].to_bits(),
        lanes[2].to_bits(),
        lanes[3].to_bits(),
    ])
}

fn pack_f64(lanes: [f64; 2]) -> u128 {
    pack_u64([lanes[0].to_bits(), lanes[1].to_bits()])
}

fn pack_u16(lanes: [u16; 8]) -> u128 {
    let mut b = [0u8; 16];
    for i in 0..8 {
        b[2 * i..2 * i + 2].copy_from_slice(&lanes[i].to_le_bytes());
    }
    u128::from_le_bytes(b)
}

fn ymm_bytes(lo: u128, hi: u128) -> Vec<u8> {
    let mut out = Vec::with_capacity(32);
    out.extend_from_slice(&lo.to_le_bytes());
    out.extend_from_slice(&hi.to_le_bytes());
    out
}

/// Create a baseline `X86State` with distinct non-zero canary patterns in ALL 16 `ymm_hi[0..16]`
/// registers (and distinct non-zero `xmm` canaries), ensuring every 128-bit VEX instruction is
/// checked for upper-128-bit zeroing and every 256-bit VEX instruction is checked for lane
/// preservation across all untouched registers.
fn wave2b_state() -> X86State {
    let mut st = clean_state();
    for i in 0..16 {
        let idx = i as u128;
        st.xmm[i] = ((0x1100_0000_0000_0000u128 + idx) << 64)
            | (0x2200_0000_0000_0000u128 + (idx << 8) + 0x5a);
        st.ymm_hi[i] = ((0xdead_beef_0000_0000u128 + (idx << 16) + idx) << 64)
            | (0xcafe_babe_a500_0000u128 + (idx << 8) + (idx ^ 0xff));
    }
    st.set_gpr(reg::RSI, SRC_ADDR);
    st.set_gpr(reg::RDI, DST_ADDR);
    st
}

/// Append all Wave 2B (`AVX`/`AVX2`/`VZERO*`/`F16C`/`FMA3`) structured differential test cases.
pub fn add_wave2b_cases(cases: &mut Vec<X86TestCase>) {
    add_vzero_cases(cases);
    add_vex_move_cases(cases);
    add_vex_bitwise_and_test_cases(cases);
    add_vex_int_cases(cases);
    add_broadcast_permute_maskmov_cases(cases);
    add_vex_fp_cases(cases);
    add_f16c_cases(cases);
    add_fma3_cases(cases);
}

// ============================================================================
// 1. VZEROUPPER & VZEROALL
// ============================================================================

fn add_vzero_cases(cases: &mut Vec<X86TestCase>) {
    // Full non-zero xmm[0..16] + ymm_hi[0..16]
    let st_full = wave2b_state();
    cases.push(X86TestCase::asm(
        "wave2b_vzero",
        "vzeroupper_all_nonzero",
        "vzeroupper",
        st_full.clone(),
    ));
    cases.push(X86TestCase::asm(
        "wave2b_vzero",
        "vzeroall_all_nonzero",
        "vzeroall",
        st_full,
    ));

    // All-ones xmm + ymm_hi
    let mut st_ones = wave2b_state();
    st_ones.xmm = [u128::MAX; 16];
    st_ones.ymm_hi = [u128::MAX; 16];
    cases.push(X86TestCase::asm(
        "wave2b_vzero",
        "vzeroupper_all_ones",
        "vzeroupper",
        st_ones.clone(),
    ));
    cases.push(X86TestCase::asm(
        "wave2b_vzero",
        "vzeroall_all_ones",
        "vzeroall",
        st_ones,
    ));

    // Already-zero ymm_hi with non-zero xmm (idempotent vzeroupper, clears xmm on vzeroall)
    let mut st_zero_hi = wave2b_state();
    st_zero_hi.ymm_hi = [0; 16];
    cases.push(X86TestCase::asm(
        "wave2b_vzero",
        "vzeroupper_already_zero_hi",
        "vzeroupper",
        st_zero_hi.clone(),
    ));
    cases.push(X86TestCase::asm(
        "wave2b_vzero",
        "vzeroall_already_zero_hi",
        "vzeroall",
        st_zero_hi,
    ));

    // Mixed sparse regs (only high regs ymm8..15 populated)
    let mut st_hi = clean_state();
    for i in 8..16 {
        st_hi.xmm[i] = 0x1234_5678_9abc_def0_0000_0000_0000_0000u128 | (i as u128);
        st_hi.ymm_hi[i] = 0xfedc_ba98_7654_3210_0000_0000_0000_0000u128 | (i as u128);
    }
    cases.push(X86TestCase::asm(
        "wave2b_vzero",
        "vzeroupper_hi_regs_only",
        "vzeroupper",
        st_hi.clone(),
    ));
    cases.push(X86TestCase::asm(
        "wave2b_vzero",
        "vzeroall_hi_regs_only",
        "vzeroall",
        st_hi,
    ));
}

// ============================================================================
// 2. VEX 128 & 256 Moves, Half-Moves, Non-Temporal, & Alignment Rules
// ============================================================================

fn add_vex_move_cases(cases: &mut Vec<X86TestCase>) {
    let pat_lo = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128;
    let pat_hi = 0x1111_2222_3333_4444_5555_6666_7777_8888u128;
    let pat_bytes32 = ymm_bytes(pat_lo, pat_hi);

    // 2a. Aligned & unaligned 128/256 reg-reg, load, store
    for &(op, aligned_only) in &[
        ("vmovdqa", true),
        ("vmovdqu", false),
        ("vmovaps", true),
        ("vmovups", false),
        ("vmovapd", true),
        ("vmovupd", false),
    ] {
        // 128-bit reg-reg (zeroes ymm_hi[0]!) & hi-reg (zeroes ymm_hi[14]!)
        let mut st = wave2b_state();
        st.xmm[1] = pat_lo;
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            format!("{op}_128_rr"),
            format!("{op} xmm0, xmm1"),
            st.clone(),
        ));
        st.xmm[15] = pat_lo;
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            format!("{op}_128_rr_hi"),
            format!("{op} xmm14, xmm15"),
            st,
        ));

        // 256-bit reg-reg (copies full 256b!) & hi-reg
        let mut st256 = wave2b_state();
        st256.xmm[1] = pat_lo;
        st256.ymm_hi[1] = pat_hi;
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            format!("{op}_256_rr"),
            format!("{op} ymm0, ymm1"),
            st256.clone(),
        ));
        st256.xmm[15] = pat_lo;
        st256.ymm_hi[15] = pat_hi;
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            format!("{op}_256_rr_hi"),
            format!("{op} ymm14, ymm15"),
            st256,
        ));

        // 128-bit & 256-bit aligned load/store
        let off = if aligned_only { 0u64 } else { 3u64 };
        let st_ls = wave2b_state();
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_moves",
                format!("{op}_128_load"),
                format!("{op} xmm0, xmmword ptr [rsi + {off}]"),
                st_ls.clone(),
            )
            .with_mem(SRC_ADDR + off, pat_lo.to_le_bytes().to_vec()),
        );
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            format!("{op}_128_store"),
            format!("{op} xmmword ptr [rdi + {off}], xmm1"),
            st_ls.clone(),
        ));
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_moves",
                format!("{op}_256_load"),
                format!("{op} ymm0, ymmword ptr [rsi + {off}]"),
                st_ls.clone(),
            )
            .with_mem(SRC_ADDR + off, pat_bytes32.clone()),
        );
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            format!("{op}_256_store"),
            format!("{op} ymmword ptr [rdi + {off}], ymm1"),
            st_ls,
        ));

        // Exact-width page-boundary load/store for unaligned ops
        if !aligned_only {
            let mut st_b16 = wave2b_state();
            st_b16.set_gpr(reg::RSI, X86_DATA_END - 16);
            st_b16.set_gpr(reg::RDI, X86_DATA_END - 16);
            let mut tc_l16 = X86TestCase::asm(
                "wave2b_vex_moves",
                format!("{op}_128_load_boundary"),
                format!("{op} xmm0, xmmword ptr [rsi]"),
                st_b16.clone(),
            )
            .with_mem(X86_DATA_END - 16, pat_lo.to_le_bytes().to_vec());
            tc_l16.watch.push((X86_DATA_END - 32, 32));
            cases.push(tc_l16);

            let mut st_b32 = wave2b_state();
            st_b32.set_gpr(reg::RSI, X86_DATA_END - 32);
            st_b32.set_gpr(reg::RDI, X86_DATA_END - 32);
            let mut tc_s32 = X86TestCase::asm(
                "wave2b_vex_moves",
                format!("{op}_256_store_boundary"),
                format!("{op} ymmword ptr [rdi], ymm1"),
                st_b32,
            );
            tc_s32.watch.push((X86_DATA_END - 32, 32));
            cases.push(tc_s32);
        }
    }

    // 2b. VLDDQU (128 & 256 unaligned + boundary)
    {
        let st = wave2b_state();
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_moves",
                "vlddqu_128_unaligned",
                "vlddqu xmm0, xmmword ptr [rsi + 5]",
                st.clone(),
            )
            .with_mem(SRC_ADDR + 5, pat_lo.to_le_bytes().to_vec()),
        );
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_moves",
                "vlddqu_256_unaligned",
                "vlddqu ymm0, ymmword ptr [rsi + 5]",
                st,
            )
            .with_mem(SRC_ADDR + 5, pat_bytes32.clone()),
        );
        let mut st_b = wave2b_state();
        st_b.set_gpr(reg::RSI, X86_DATA_END - 32);
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_moves",
                "vlddqu_256_boundary",
                "vlddqu ymm8, ymmword ptr [rsi]",
                st_b,
            )
            .with_mem(X86_DATA_END - 32, pat_bytes32.clone()),
        );
    }

    // 2c. Non-temporal VEX moves: VMOVNTDQ, VMOVNTPS, VMOVNTPD, VMOVNTDQA (128 & 256)
    for &op in &["vmovntdq", "vmovntps", "vmovntpd"] {
        let st = wave2b_state();
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            format!("{op}_128_store"),
            format!("{op} xmmword ptr [rdi], xmm1"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            format!("{op}_256_store"),
            format!("{op} ymmword ptr [rdi], ymm1"),
            st,
        ));
    }
    {
        let st = wave2b_state();
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_moves",
                "vmovntdqa_128_load",
                "vmovntdqa xmm0, xmmword ptr [rsi]",
                st.clone(),
            )
            .with_mem(SRC_ADDR, pat_lo.to_le_bytes().to_vec()),
        );
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_moves",
                "vmovntdqa_256_load",
                "vmovntdqa ymm0, ymmword ptr [rsi]",
                st,
            )
            .with_mem(SRC_ADDR, pat_bytes32.clone()),
        );
    }

    // 2d. VMOVD / VMOVQ (GPR <-> XMM, mem <-> XMM, XMM <- XMM; zeroes upper bits including ymm_hi!)
    {
        let mut st = wave2b_state();
        st.set_gpr(reg::RAX, 0xdead_beef_1234_5678);
        st.set_gpr(reg::R8, 0xcafe_babe_8765_4321);
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovd_xmm_r32",
            "vmovd xmm0, eax",
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovd_r32_xmm",
            "vmovd eax, xmm1",
            st.clone(),
        ));
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_moves",
                "vmovd_xmm_m32",
                "vmovd xmm0, dword ptr [rsi + 1]",
                st.clone(),
            )
            .with_mem(SRC_ADDR + 1, 0x9988_7766u32.to_le_bytes().to_vec()),
        );
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovd_m32_xmm",
            "vmovd dword ptr [rdi + 1], xmm1",
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovq_xmm_r64",
            "vmovq xmm0, rax",
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovq_r64_xmm",
            "vmovq r8, xmm1",
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovq_xmm_xmm",
            "vmovq xmm0, xmm1",
            st.clone(),
        ));
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_moves",
                "vmovq_xmm_m64",
                "vmovq xmm0, qword ptr [rsi + 3]",
                st.clone(),
            )
            .with_mem(SRC_ADDR + 3, 0x0102_0304_0506_0708u64.to_le_bytes().to_vec()),
        );
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovq_m64_xmm",
            "vmovq qword ptr [rdi + 3], xmm1",
            st,
        ));
    }

    // 2e. VMOVSS / VMOVSD (3-op reg merge + 2-op mem load zeroing [255:32/64] + mem store)
    {
        let st = wave2b_state();
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovss_rrr",
            "vmovss xmm0, xmm1, xmm2",
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovsd_rrr",
            "vmovsd xmm0, xmm1, xmm2",
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovss_rrr_hi",
            "vmovss xmm9, xmm10, xmm11",
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovsd_rrr_hi",
            "vmovsd xmm12, xmm13, xmm14",
            st.clone(),
        ));
        let mut st_b4 = wave2b_state();
        st_b4.set_gpr(reg::RSI, X86_DATA_END - 4);
        st_b4.set_gpr(reg::RDI, X86_DATA_END - 4);
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_moves",
                "vmovss_load_boundary",
                "vmovss xmm0, dword ptr [rsi]",
                st_b4.clone(),
            )
            .with_mem(X86_DATA_END - 4, 0x3f80_0000u32.to_le_bytes().to_vec()),
        );
        let mut tc_s4 = X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovss_store_boundary",
            "vmovss dword ptr [rdi], xmm1",
            st_b4,
        );
        tc_s4.watch.push((X86_DATA_END - 16, 16));
        cases.push(tc_s4);

        let mut st_b8 = wave2b_state();
        st_b8.set_gpr(reg::RSI, X86_DATA_END - 8);
        st_b8.set_gpr(reg::RDI, X86_DATA_END - 8);
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_moves",
                "vmovsd_load_boundary",
                "vmovsd xmm0, qword ptr [rsi]",
                st_b8.clone(),
            )
            .with_mem(X86_DATA_END - 8, 0x3ff0_0000_0000_0000u64.to_le_bytes().to_vec()),
        );
        let mut tc_s8 = X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovsd_store_boundary",
            "vmovsd qword ptr [rdi], xmm1",
            st_b8,
        );
        tc_s8.watch.push((X86_DATA_END - 16, 16));
        cases.push(tc_s8);
    }

    // 2f. VMOVH/LPS, VMOVH/LPD, VMOVHLPS/LHPS, VMOVDDUP/SHDUP/SLDUP
    {
        let st = wave2b_state();
        let q = 0xfeed_face_0123_4567u64.to_le_bytes().to_vec();
        for &op in &["vmovhps", "vmovlps", "vmovhpd", "vmovlpd"] {
            cases.push(
                X86TestCase::asm(
                    "wave2b_vex_moves",
                    format!("{op}_load"),
                    format!("{op} xmm0, xmm1, qword ptr [rsi + 3]"),
                    st.clone(),
                )
                .with_mem(SRC_ADDR + 3, q.clone()),
            );
            cases.push(X86TestCase::asm(
                "wave2b_vex_moves",
                format!("{op}_store"),
                format!("{op} qword ptr [rdi + 3], xmm1"),
                st.clone(),
            ));
        }
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovhlps_rrr",
            "vmovhlps xmm0, xmm1, xmm2",
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovlhps_rrr",
            "vmovlhps xmm0, xmm1, xmm2",
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovddup_128_rr",
            "vmovddup xmm0, xmm1",
            st.clone(),
        ));
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_moves",
                "vmovddup_128_m64",
                "vmovddup xmm0, qword ptr [rsi + 3]",
                st.clone(),
            )
            .with_mem(SRC_ADDR + 3, q),
        );
        cases.push(X86TestCase::asm(
            "wave2b_vex_moves",
            "vmovddup_256_rr",
            "vmovddup ymm0, ymm1",
            st.clone(),
        ));
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_moves",
                "vmovddup_256_m256",
                "vmovddup ymm0, ymmword ptr [rsi + 3]",
                st.clone(),
            )
            .with_mem(SRC_ADDR + 3, pat_bytes32.clone()),
        );
        for &op in &["vmovshdup", "vmovsldup"] {
            cases.push(X86TestCase::asm(
                "wave2b_vex_moves",
                format!("{op}_128_rr"),
                format!("{op} xmm0, xmm1"),
                st.clone(),
            ));
            cases.push(X86TestCase::asm(
                "wave2b_vex_moves",
                format!("{op}_256_rr"),
                format!("{op} ymm0, ymm1"),
                st.clone(),
            ));
            cases.push(
                X86TestCase::asm(
                    "wave2b_vex_moves",
                    format!("{op}_256_rm"),
                    format!("{op} ymm0, ymmword ptr [rsi + 3]"),
                    st.clone(),
                )
                .with_mem(SRC_ADDR + 3, pat_bytes32.clone()),
            );
        }
    }

    // 2g. Unaligned VEX ALU/FP memory operands are VALID (no #GP!)
    {
        let st = wave2b_state();
        for &(tag, asm) in &[
            ("unaligned_vpaddd_128", "vpaddd xmm0, xmm1, xmmword ptr [rsi + 3]"),
            ("unaligned_vpaddd_256", "vpaddd ymm0, ymm1, ymmword ptr [rsi + 5]"),
            ("unaligned_vaddps_128", "vaddps xmm0, xmm1, xmmword ptr [rsi + 1]"),
            ("unaligned_vaddpd_256", "vaddpd ymm0, ymm1, ymmword ptr [rsi + 7]"),
            ("unaligned_vxorps_256", "vxorps ymm0, ymm1, ymmword ptr [rsi + 16]"),
        ] {
            cases.push(
                X86TestCase::asm("wave2b_vex_moves", tag, asm, st.clone())
                    .with_mem(SRC_ADDR, vec![0x3f; 64]),
            );
        }
    }

    // 2h. Aligned VEX moves MUST fault `#GP` (Linux `SIGSEGV` -> `Unmapped`) when unaligned!
    // Note: 256-bit aligned moves require 32-byte alignment, so `+16` MUST fault!
    for &(tag, asm) in &[
        ("vmovdqa_128_load_gp", "vmovdqa xmm0, xmmword ptr [rsi + 4]"),
        ("vmovdqa_128_store_gp", "vmovdqa xmmword ptr [rdi + 8], xmm0"),
        ("vmovdqa_256_load_gp_off16", "vmovdqa ymm0, ymmword ptr [rsi + 16]"),
        ("vmovdqa_256_store_gp_off16", "vmovdqa ymmword ptr [rdi + 16], ymm0"),
        ("vmovaps_128_load_gp", "vmovaps xmm0, xmmword ptr [rsi + 8]"),
        ("vmovaps_256_load_gp_off16", "vmovaps ymm0, ymmword ptr [rsi + 16]"),
        ("vmovapd_256_store_gp_off8", "vmovapd ymmword ptr [rdi + 8], ymm0"),
        ("vmovntdq_128_store_gp", "vmovntdq xmmword ptr [rdi + 8], xmm0"),
        ("vmovntdq_256_store_gp_off16", "vmovntdq ymmword ptr [rdi + 16], ymm0"),
        ("vmovntps_256_store_gp_off16", "vmovntps ymmword ptr [rdi + 16], ymm0"),
        ("vmovntpd_256_store_gp_off16", "vmovntpd ymmword ptr [rdi + 16], ymm0"),
        ("vmovntdqa_128_load_gp", "vmovntdqa xmm0, xmmword ptr [rsi + 8]"),
        ("vmovntdqa_256_load_gp_off16", "vmovntdqa ymm0, ymmword ptr [rsi + 16]"),
    ] {
        cases.push(
            X86TestCase::asm("wave2b_vex_moves", tag, asm, wave2b_state()).with_gp_sigsegv(),
        );
    }
}

// ============================================================================
// 3. VEX Bitwise, VPTEST, VTESTPS/VTESTPD, VPMOVMSKB, VMOVMSKPS/PD
// ============================================================================

fn add_vex_bitwise_and_test_cases(cases: &mut Vec<X86TestCase>) {
    let a_lo = 0xf0f0_0f0f_aaaa_5555_1234_5678_9abc_def0u128;
    let a_hi = 0x8000_0001_7fff_fffe_0000_ffff_ffff_0000u128;
    let b_lo = 0x0f0f_f0f0_5555_aaaa_dead_beef_cafe_babeu128;
    let b_hi = 0x8000_0000_8000_0000_ffff_0000_0000_ffffu128;

    for &op in &[
        "vpand", "vpandn", "vpor", "vpxor", "vandps", "vandnps", "vorps", "vxorps", "vandpd",
        "vandnpd", "vorpd", "vxorpd",
    ] {
        let mut st = wave2b_state();
        st.xmm[1] = a_lo;
        st.ymm_hi[1] = a_hi;
        st.xmm[2] = b_lo;
        st.ymm_hi[2] = b_hi;
        cases.push(X86TestCase::asm(
            "wave2b_vex_bit_test",
            format!("{op}_128_rrr"),
            format!("{op} xmm0, xmm1, xmm2"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_bit_test",
            format!("{op}_256_rrr"),
            format!("{op} ymm0, ymm1, ymm2"),
            st.clone(),
        ));
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_bit_test",
                format!("{op}_256_rrm_unaligned"),
                format!("{op} ymm8, ymm1, ymmword ptr [rsi + 3]"),
                st,
            )
            .with_mem(SRC_ADDR + 3, ymm_bytes(b_lo, b_hi)),
        );
    }

    // VPTEST (128 & 256) covering all 4 (ZF, CF) combinations, including upper-128-bit-only hits!
    let ptest_cases: &[(&str, u128, u128, u128, u128)] = &[
        ("zf1_cf1_zero", 0, 0, 0, 0),
        ("zf1_cf0_disjoint_lo", 0x0f, 0, 0xf0, 0),
        ("zf0_cf1_subset_lo", 0xff, 0, 0x0f, 0),
        ("zf0_cf0_partial_lo", 0x0f, 0, 0x33, 0),
        ("zf0_cf1_hi_only", 0, 1u128 << 127, 0, 1u128 << 127),
        ("zf1_cf0_hi_only", 0, 0, 0, 1u128 << 64),
        ("zf0_cf0_hi_only", 0, 0x0f, 0, 0x33),
    ];
    for &(tag, al, ah, bl, bh) in ptest_cases {
        let mut st = wave2b_state();
        st.xmm[0] = al;
        st.ymm_hi[0] = ah;
        st.xmm[1] = bl;
        st.ymm_hi[1] = bh;
        cases.push(X86TestCase::asm(
            "wave2b_vex_bit_test",
            format!("vptest_128_{tag}"),
            "vptest xmm0, xmm1",
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_bit_test",
            format!("vptest_256_{tag}"),
            "vptest ymm0, ymm1",
            st,
        ));
    }
    // VPTEST memory operand
    {
        let mut st = wave2b_state();
        st.xmm[0] = 0x55;
        st.ymm_hi[0] = 0xaa;
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_bit_test",
                "vptest_256_rm",
                "vptest ymm0, ymmword ptr [rsi + 3]",
                st,
            )
            .with_mem(SRC_ADDR + 3, ymm_bytes(0x55, 0xff)),
        );
    }

    // VTESTPS & VTESTPD (128 & 256): inspects ONLY sign bits (bit 31 of f32, bit 63 of f64)!
    let sign_f32_a = pack_u32([0x8000_0000, 0x7fff_ffff, 0x8000_0000, 0x0000_0000]);
    let sign_f32_b = pack_u32([0x8000_0000, 0x8000_0000, 0x7fff_ffff, 0x7fff_ffff]);
    let sign_f64_a = pack_u64([0x8000_0000_0000_0000, 0x7fff_ffff_ffff_ffff]);
    let sign_f64_b = pack_u64([0x8000_0000_0000_0000, 0x8000_0000_0000_0000]);
    for &(op, al, ah, bl, bh) in &[
        ("vtestps", 0u128, 0u128, 0x7fff_ffffu128, 0x7fff_ffffu128), // zf=1, cf=1 (non-sign bits ignored!)
        ("vtestps", sign_f32_a, 0, sign_f32_b, 0),                    // zf=0, cf=0
        ("vtestps", 0, sign_f32_a, 0, sign_f32_a),                    // hi-only: zf=0, cf=1 on 256!
        ("vtestps", 0, 0, 0, sign_f32_a),                             // hi-only: zf=1, cf=0 on 256!
        ("vtestpd", 0, 0, 0x7fff_ffff_ffff_ffffu128, 0),              // zf=1, cf=1
        ("vtestpd", sign_f64_a, 0, sign_f64_b, 0),                    // zf=0, cf=0
        ("vtestpd", 0, sign_f64_a, 0, sign_f64_a),                    // hi-only: zf=0, cf=1 on 256!
    ] {
        let mut st = wave2b_state();
        st.xmm[0] = al;
        st.ymm_hi[0] = ah;
        st.xmm[1] = bl;
        st.ymm_hi[1] = bh;
        let tag = format!("{op}_{:x}_{:x}_{:x}_{:x}", al as u32, ah as u32, bl as u32, bh as u32);
        cases.push(X86TestCase::asm(
            "wave2b_vex_bit_test",
            format!("{tag}_128"),
            format!("{op} xmm0, xmm1"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_bit_test",
            format!("{tag}_256"),
            format!("{op} ymm0, ymm1"),
            st,
        ));
    }

    // VPMOVMSKB, VMOVMSKPS, VMOVMSKPD (128 & 256 -> r32 with upper 32b zero-extension check!)
    {
        let mut st = wave2b_state();
        st.set_gpr(reg::RAX, u64::MAX);
        st.set_gpr(reg::R9, u64::MAX);
        st.xmm[1] = pack_u8([
            0x80, 0x7f, 0xff, 0x00, 0x81, 0x01, 0xfe, 0x7e, 0x00, 0x80, 0x00, 0x80, 0xff, 0x00,
            0x80, 0x7f,
        ]);
        // Set bit 7 of byte 31 so bit 31 of the 32-bit mask is 1 (tests 32->64 zero extension!)
        st.ymm_hi[1] = pack_u8([
            0x00, 0x80, 0x7f, 0xff, 0x80, 0x00, 0x01, 0x81, 0xff, 0x7f, 0x80, 0x00, 0x00, 0x80,
            0x7f, 0x80,
        ]);
        for &(tag, asm) in &[
            ("vpmovmskb_128", "vpmovmskb eax, xmm1"),
            ("vpmovmskb_256_msb31", "vpmovmskb eax, ymm1"),
            ("vpmovmskb_256_hi", "vpmovmskb r9d, ymm1"),
            ("vmovmskps_128", "vmovmskps eax, xmm1"),
            ("vmovmskps_256", "vmovmskps eax, ymm1"),
            ("vmovmskpd_128", "vmovmskpd eax, xmm1"),
            ("vmovmskpd_256", "vmovmskpd eax, ymm1"),
        ] {
            cases.push(X86TestCase::asm("wave2b_vex_bit_test", tag, asm, st.clone()));
        }
    }
}

// ============================================================================
// 4. VEX 128 & 256 Packed Integer (2-byte C5 & 3-byte C4, Shifts, Blends, Ext, Insr/Extr)
// ============================================================================

fn add_vex_int_cases(cases: &mut Vec<X86TestCase>) {
    let a_lo = pack_i16([0, 1, 127, -128, 32767, -32768, 0x1234, -0x2345]);
    let a_hi = pack_i16([-1, 255, -256, 128, -32768, 32767, -100, 200]);
    let b_lo = pack_i16([1, -1, 1, -1, 1, -1, -0x1234, 0x4321]);
    let b_hi = pack_i16([i16::MIN, 1, 256, 128, -1, 1, 300, -300]);

    // 4a. Binary packed integer ops (128 + 256 + hi-reg C4 + unaligned mem)
    let bin_ops: &[&str] = &[
        "vpaddb", "vpaddw", "vpaddd", "vpaddq", "vpaddsb", "vpaddsw", "vpaddusb", "vpaddusw",
        "vpsubb", "vpsubw", "vpsubd", "vpsubq", "vpsubsb", "vpsubsw", "vpsubusb", "vpsubusw",
        "vpavgb", "vpavgw", "vpsadbw", "vpmullw", "vpmulhw", "vpmulhuw", "vpmulhrsw", "vpmulld",
        "vpmuldq", "vpmuludq", "vpmaddwd", "vpmaddubsw", "vpacksswb", "vpackuswb", "vpackssdw",
        "vpackusdw", "vpshufb", "vpsignb", "vpsignw", "vpsignd", "vphaddw", "vphaddd", "vphaddsw",
        "vphsubw", "vphsubd", "vphsubsw", "vpminsb", "vpminsw", "vpminsd", "vpminub", "vpminuw",
        "vpminud", "vpmaxsb", "vpmaxsw", "vpmaxsd", "vpmaxub", "vpmaxuw", "vpmaxud", "vpcmpeqb",
        "vpcmpeqw", "vpcmpeqd", "vpcmpeqq", "vpcmpgtb", "vpcmpgtw", "vpcmpgtd", "vpcmpgtq",
        "vpunpcklbw", "vpunpcklwd", "vpunpckldq", "vpunpcklqdq", "vpunpckhbw", "vpunpckhwd",
        "vpunpckhdq", "vpunpckhqdq",
    ];

    for (idx, &op) in bin_ops.iter().enumerate() {
        let mut st = wave2b_state();
        st.xmm[1] = a_lo;
        st.ymm_hi[1] = a_hi;
        st.xmm[2] = b_lo;
        st.ymm_hi[2] = b_hi;
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("{op}_128_rrr"),
            format!("{op} xmm0, xmm1, xmm2"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("{op}_256_rrr"),
            format!("{op} ymm0, ymm1, ymm2"),
            st.clone(),
        ));
        // High-register 3-byte C4 VEX encoding + unaligned memory operand on every 4th op (plus key ops)
        if idx % 4 == 0 || matches!(op, "vpaddd" | "vpmulld" | "vpshufb" | "vpmaddubsw" | "vpcmpgtq")
        {
            let mut st_hi = wave2b_state();
            st_hi.xmm[9] = a_lo;
            st_hi.ymm_hi[9] = a_hi;
            st_hi.xmm[15] = b_lo;
            st_hi.ymm_hi[15] = b_hi;
            cases.push(X86TestCase::asm(
                "wave2b_vex_int",
                format!("{op}_256_rrr_hi_c4"),
                format!("{op} ymm8, ymm9, ymm15"),
                st_hi,
            ));
            cases.push(
                X86TestCase::asm(
                    "wave2b_vex_int",
                    format!("{op}_256_rrm_unaligned"),
                    format!("{op} ymm0, ymm1, ymmword ptr [rsi + 5]"),
                    st,
                )
                .with_mem(SRC_ADDR + 5, ymm_bytes(b_lo, b_hi)),
            );
        }
    }

    // Explicit non-minimal 3-byte C4 VEX encoding of a 0F-map op (`vpaddd ymm0, ymm1, ymm2`:
    // C4 E1 75 FE C2 vs 2-byte C5 F5 FE C2) to ensure decoder accepts 3-byte C4 for map 1!
    {
        let mut st = wave2b_state();
        st.xmm[1] = a_lo;
        st.ymm_hi[1] = a_hi;
        st.xmm[2] = b_lo;
        st.ymm_hi[2] = b_hi;
        cases.push(X86TestCase::bytes(
            "wave2b_vex_int",
            "vpaddd_256_explicit_c4_map1",
            vec![0xc4, 0xe1, 0x75, 0xfe, 0xc2],
            st.clone(),
        ));
        // 128-bit explicit 3-byte C4 map 1 (`vpaddd xmm0, xmm1, xmm2`: C4 E1 71 FE C2)
        cases.push(X86TestCase::bytes(
            "wave2b_vex_int",
            "vpaddd_128_explicit_c4_map1",
            vec![0xc4, 0xe1, 0x71, 0xfe, 0xc2],
            st,
        ));
    }

    // 4b. Unary packed abs & imm shuffles & VPALIGNR (128 & 256)
    for &op in &["vpabsb", "vpabsw", "vpabsd"] {
        let mut st = wave2b_state();
        st.xmm[1] = pack_i32([0, -1, i32::MIN, 0x8000_8080u32 as i32]);
        st.ymm_hi[1] = pack_i32([i32::MAX, -42, i32::MIN, 1]);
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("{op}_128_rr"),
            format!("{op} xmm0, xmm1"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("{op}_256_rr"),
            format!("{op} ymm0, ymm1"),
            st,
        ));
    }
    for &op in &["vpshufd", "vpshufhw", "vpshuflw"] {
        for &imm in &[0x1bu8, 0xe4, 0x4e, 0x00, 0xff] {
            let st = wave2b_state();
            cases.push(X86TestCase::asm(
                "wave2b_vex_int",
                format!("{op}_128_i{imm:02x}"),
                format!("{op} xmm0, xmm1, {imm}"),
                st.clone(),
            ));
            cases.push(X86TestCase::asm(
                "wave2b_vex_int",
                format!("{op}_256_i{imm:02x}"),
                format!("{op} ymm0, ymm1, {imm}"),
                st,
            ));
        }
    }
    for &imm in &[0u8, 1, 7, 15, 16, 17, 31, 32] {
        let st = wave2b_state();
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("vpalignr_128_i{imm}"),
            format!("vpalignr xmm0, xmm1, xmm2, {imm}"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("vpalignr_256_i{imm}"),
            format!("vpalignr ymm0, ymm1, ymm2, {imm}"),
            st,
        ));
    }

    // 4c. Shifts: immediate, 128-bit xmm count, AND AVX2 variable shifts!
    for &op in &[
        "vpsllw", "vpslld", "vpsllq", "vpsrlw", "vpsrld", "vpsrlq", "vpsraw", "vpsrad",
    ] {
        for &imm in &[0u8, 1, 15, 16, 31, 32, 63, 64] {
            let mut st = wave2b_state();
            st.xmm[1] = pack_i32([-1, i32::MIN, 0x1234_5678, 0x7fff_ffff]);
            st.ymm_hi[1] = pack_i32([0x8000_0001u32 as i32, -256, 0x00ff_ff00, 42]);
            cases.push(X86TestCase::asm(
                "wave2b_vex_int",
                format!("{op}_128_i{imm}"),
                format!("{op} xmm0, xmm1, {imm}"),
                st.clone(),
            ));
            cases.push(X86TestCase::asm(
                "wave2b_vex_int",
                format!("{op}_256_i{imm}"),
                format!("{op} ymm0, ymm1, {imm}"),
                st,
            ));
        }
        // Register-count form (`xmm2` low 64 bits = count, with non-zero junk in xmm2[127:64] & ymm_hi[2]!)
        for &(ctag, cnt) in &[
            ("c0", 0u64),
            ("c3", 3u64),
            ("c16", 16u64),
            ("c32", 32u64),
            ("c64", 64u64),
            ("c_hi32_sat", 0x0000_0001_0000_0001u64),
        ] {
            let mut st = wave2b_state();
            st.xmm[1] = pack_i32([-1, i32::MIN, 0x1234_5678, 0x7fff_ffff]);
            st.ymm_hi[1] = pack_i32([0x8000_0001u32 as i32, -256, 0x00ff_ff00, 42]);
            st.xmm[2] = (0xdead_beef_cafe_babeu128 << 64) | (cnt as u128);
            cases.push(X86TestCase::asm(
                "wave2b_vex_int",
                format!("{op}_128_cnt_{ctag}"),
                format!("{op} xmm0, xmm1, xmm2"),
                st.clone(),
            ));
            cases.push(X86TestCase::asm(
                "wave2b_vex_int",
                format!("{op}_256_cnt_{ctag}"),
                format!("{op} ymm0, ymm1, xmm2"),
                st,
            ));
        }
    }
    // Byte-lane shifts VPSLLDQ / VPSRLDQ
    for &op in &["vpslldq", "vpsrldq"] {
        for &imm in &[0u8, 1, 7, 15, 16, 255] {
            let st = wave2b_state();
            cases.push(X86TestCase::asm(
                "wave2b_vex_int",
                format!("{op}_128_i{imm}"),
                format!("{op} xmm0, xmm1, {imm}"),
                st.clone(),
            ));
            cases.push(X86TestCase::asm(
                "wave2b_vex_int",
                format!("{op}_256_i{imm}"),
                format!("{op} ymm0, ymm1, {imm}"),
                st,
            ));
        }
    }
    // AVX2 variable per-lane shifts: VPSLLVD, VPSLLVQ, VPSRLVD, VPSRLVQ, VPSRAVD
    for &op in &["vpsllvd", "vpsrlvd", "vpsravd"] {
        let mut st = wave2b_state();
        st.xmm[1] = pack_i32([i32::MIN, -1, 0x1234_5678, 0x7fff_ffff]);
        st.ymm_hi[1] = pack_i32([-123456, 0x8000_0001u32 as i32, 0x0f0f_0f0f, -1]);
        st.xmm[2] = pack_u32([0, 1, 31, 32]);
        st.ymm_hi[2] = pack_u32([7, 16, 33, u32::MAX]);
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("{op}_128_rrr"),
            format!("{op} xmm0, xmm1, xmm2"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("{op}_256_rrr"),
            format!("{op} ymm0, ymm1, ymm2"),
            st.clone(),
        ));
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_int",
                format!("{op}_256_rrm"),
                format!("{op} ymm8, ymm1, ymmword ptr [rsi + 3]"),
                st.clone(),
            )
            .with_mem(SRC_ADDR + 3, ymm_bytes(st.xmm[2], st.ymm_hi[2])),
        );
    }
    for &op in &["vpsllvq", "vpsrlvq"] {
        let mut st = wave2b_state();
        st.xmm[1] = pack_u64([0x8000_0000_0000_0001, 0x0123_4567_89ab_cdef]);
        st.ymm_hi[1] = pack_u64([u64::MAX, 0xfedc_ba98_7654_3210]);
        st.xmm[2] = pack_u64([0, 63]);
        st.ymm_hi[2] = pack_u64([64, 0x0000_0001_0000_0001]);
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("{op}_128_rrr"),
            format!("{op} xmm0, xmm1, xmm2"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("{op}_256_rrr"),
            format!("{op} ymm0, ymm1, ymm2"),
            st,
        ));
    }

    // 4d. Blends: VPBLENDW, VPBLENDD (AVX2), VPBLENDVB (4-op), VBLENDPS/PD, VBLENDVPS/VPD (4-op)
    for &(op, imm) in &[
        ("vpblendw", 0xa5u8),
        ("vpblendd", 0x5au8),
        ("vblendps", 0x5au8),
        ("vblendpd", 0x0au8),
    ] {
        let st = wave2b_state();
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("{op}_128_rr"),
            format!("{op} xmm0, xmm1, xmm2, {imm}"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("{op}_256_rr"),
            format!("{op} ymm0, ymm1, ymm2, {imm}"),
            st,
        ));
    }
    for &op in &["vpblendvb", "vblendvps", "vblendvpd"] {
        let mut st = wave2b_state();
        st.xmm[3] = pack_u32([0x8000_0000, 0x7fff_ffff, 0x8080_0000, 0x0000_8000]);
        st.ymm_hi[3] = pack_u32([0x0000_0000, 0xffff_ffff, 0x8000_0000, 0x7fff_ffff]);
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("{op}_128_4op"),
            format!("{op} xmm0, xmm1, xmm2, xmm3"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("{op}_256_4op"),
            format!("{op} ymm0, ymm1, ymm2, ymm3"),
            st.clone(),
        ));
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_int",
                format!("{op}_256_mem_hi"),
                format!("{op} ymm9, ymm1, ymmword ptr [rsi + 3], ymm3"),
                st,
            )
            .with_mem(SRC_ADDR + 3, ymm_bytes(a_lo, a_hi)),
        );
    }

    // 4e. VPMOVZX* & VPMOVSX* (128 & 256, reg & exact-width page-boundary memory!)
    let ext_specs: &[(&str, &str, u64, &str, u64)] = &[
        ("vpmovzxbw", "qword ptr", 8, "xmmword ptr", 16),
        ("vpmovzxbd", "dword ptr", 4, "qword ptr", 8),
        ("vpmovzxbq", "word ptr", 2, "dword ptr", 4),
        ("vpmovzxwd", "qword ptr", 8, "xmmword ptr", 16),
        ("vpmovzxwq", "dword ptr", 4, "qword ptr", 8),
        ("vpmovzxdq", "qword ptr", 8, "xmmword ptr", 16),
        ("vpmovsxbw", "qword ptr", 8, "xmmword ptr", 16),
        ("vpmovsxbd", "dword ptr", 4, "qword ptr", 8),
        ("vpmovsxbq", "word ptr", 2, "dword ptr", 4),
        ("vpmovsxwd", "qword ptr", 8, "xmmword ptr", 16),
        ("vpmovsxwq", "dword ptr", 4, "qword ptr", 8),
        ("vpmovsxdq", "qword ptr", 8, "xmmword ptr", 16),
    ];
    let ext_bytes: [u8; 16] = [
        0x00, 0x7f, 0x80, 0xff, 0x01, 0xfe, 0x55, 0xaa, 0x81, 0x7e, 0x90, 0x10, 0xf0, 0x0f, 0x80,
        0x7f,
    ];
    for &(op, ptr128, w128, ptr256, w256) in ext_specs {
        let mut st = wave2b_state();
        st.xmm[1] = pack_u8(ext_bytes);
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("{op}_128_rr"),
            format!("{op} xmm0, xmm1"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_int",
            format!("{op}_256_rr"),
            format!("{op} ymm0, xmm1"),
            st.clone(),
        ));

        let mut st_m128 = wave2b_state();
        st_m128.set_gpr(reg::RSI, X86_DATA_END - w128);
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_int",
                format!("{op}_128_boundary_m{w128}"),
                format!("{op} xmm0, {ptr128} [rsi]"),
                st_m128,
            )
            .with_mem(X86_DATA_END - w128, ext_bytes[..w128 as usize].to_vec()),
        );

        let mut st_m256 = wave2b_state();
        st_m256.set_gpr(reg::RSI, X86_DATA_END - w256);
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_int",
                format!("{op}_256_boundary_m{w256}"),
                format!("{op} ymm0, {ptr256} [rsi]"),
                st_m256,
            )
            .with_mem(X86_DATA_END - w256, ext_bytes[..w256 as usize].to_vec()),
        );
    }

    // 4f. VPINSR*, VPEXTR*, VINSERTPS, VEXTRACTPS (128-bit VEX -> zeroes ymm_hi[dst]!)
    {
        let mut st = wave2b_state();
        st.set_gpr(reg::RAX, 0xdead_beef_cafe_babe);
        st.set_gpr(reg::RBX, 0x1122_3344_5566_7788);
        for &(tag, asm) in &[
            ("vpinsrb_r", "vpinsrb xmm0, xmm1, ebx, 13"),
            ("vpinsrw_r", "vpinsrw xmm0, xmm1, ebx, 5"),
            ("vpinsrd_r", "vpinsrd xmm0, xmm1, ebx, 2"),
            ("vpinsrq_r", "vpinsrq xmm0, xmm1, rbx, 1"),
            ("vpextrb_r", "vpextrb eax, xmm1, 13"),
            ("vpextrw_r", "vpextrw eax, xmm1, 5"),
            ("vpextrd_r", "vpextrd eax, xmm1, 2"),
            ("vpextrq_r", "vpextrq rax, xmm1, 1"),
            ("vinsertps_zmask", "vinsertps xmm0, xmm1, xmm2, 0x95"),
            ("vextractps_r", "vextractps eax, xmm1, 3"),
        ] {
            cases.push(X86TestCase::asm("wave2b_vex_int", tag, asm, st.clone()));
        }
        // Boundary memory extract/insert
        for &(tag, asm, w, is_store) in &[
            ("vpinsrb_m1", "vpinsrb xmm0, xmm1, byte ptr [rsi], 7", 1u64, false),
            ("vpinsrw_m2", "vpinsrw xmm0, xmm1, word ptr [rsi], 3", 2u64, false),
            ("vpinsrd_m4", "vpinsrd xmm0, xmm1, dword ptr [rsi], 1", 4u64, false),
            ("vpinsrq_m8", "vpinsrq xmm0, xmm1, qword ptr [rsi], 1", 8u64, false),
            ("vpextrb_m1", "vpextrb byte ptr [rdi], xmm1, 7", 1u64, true),
            ("vpextrw_m2", "vpextrw word ptr [rdi], xmm1, 3", 2u64, true),
            ("vpextrd_m4", "vpextrd dword ptr [rdi], xmm1, 1", 4u64, true),
            ("vpextrq_m8", "vpextrq qword ptr [rdi], xmm1, 1", 8u64, true),
            ("vinsertps_m4", "vinsertps xmm0, xmm1, dword ptr [rsi], 0x24", 4u64, false),
            ("vextractps_m4", "vextractps dword ptr [rdi], xmm1, 2", 4u64, true),
        ] {
            let mut st_b = wave2b_state();
            st_b.set_gpr(reg::RSI, X86_DATA_END - w);
            st_b.set_gpr(reg::RDI, X86_DATA_END - w);
            let mut tc = X86TestCase::asm("wave2b_vex_int", tag, asm, st_b);
            if !is_store {
                tc = tc.with_mem(X86_DATA_END - w, ext_bytes[..w as usize].to_vec());
            } else {
                tc.watch.push((X86_DATA_END - 16, 16));
            }
            cases.push(tc);
        }
    }
}

// ============================================================================
// 5. Broadcasts, Cross-Lane Permutes, & VMASKMOV* / VPMASKMOV*
// ============================================================================

fn add_broadcast_permute_maskmov_cases(cases: &mut Vec<X86TestCase>) {
    let sample_bytes: [u8; 16] = [
        0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff,
        0x01,
    ];

    // 5a. Broadcasts (reg & exact-width page-boundary mem!)
    for &(tag, asm, w_opt) in &[
        ("vbroadcastss_128_m4", "vbroadcastss xmm0, dword ptr [rsi]", Some(4u64)),
        ("vbroadcastss_256_m4", "vbroadcastss ymm0, dword ptr [rsi]", Some(4u64)),
        ("vbroadcastss_128_reg", "vbroadcastss xmm0, xmm1", None),
        ("vbroadcastss_256_reg", "vbroadcastss ymm0, xmm1", None),
        ("vbroadcastsd_256_m8", "vbroadcastsd ymm0, qword ptr [rsi]", Some(8u64)),
        ("vbroadcastsd_256_reg", "vbroadcastsd ymm0, xmm1", None),
        ("vbroadcastf128_m16", "vbroadcastf128 ymm0, xmmword ptr [rsi]", Some(16u64)),
        ("vbroadcasti128_m16", "vbroadcasti128 ymm0, xmmword ptr [rsi]", Some(16u64)),
        ("vpbroadcastb_128_reg", "vpbroadcastb xmm0, xmm1", None),
        ("vpbroadcastb_256_reg", "vpbroadcastb ymm0, xmm1", None),
        ("vpbroadcastb_128_m1", "vpbroadcastb xmm0, byte ptr [rsi]", Some(1u64)),
        ("vpbroadcastb_256_m1", "vpbroadcastb ymm0, byte ptr [rsi]", Some(1u64)),
        ("vpbroadcastw_128_reg", "vpbroadcastw xmm0, xmm1", None),
        ("vpbroadcastw_256_reg", "vpbroadcastw ymm0, xmm1", None),
        ("vpbroadcastw_128_m2", "vpbroadcastw xmm0, word ptr [rsi]", Some(2u64)),
        ("vpbroadcastw_256_m2", "vpbroadcastw ymm0, word ptr [rsi]", Some(2u64)),
        ("vpbroadcastd_128_reg", "vpbroadcastd xmm0, xmm1", None),
        ("vpbroadcastd_256_reg", "vpbroadcastd ymm0, xmm1", None),
        ("vpbroadcastd_128_m4", "vpbroadcastd xmm0, dword ptr [rsi]", Some(4u64)),
        ("vpbroadcastd_256_m4", "vpbroadcastd ymm0, dword ptr [rsi]", Some(4u64)),
        ("vpbroadcastq_128_reg", "vpbroadcastq xmm0, xmm1", None),
        ("vpbroadcastq_256_reg", "vpbroadcastq ymm0, xmm1", None),
        ("vpbroadcastq_128_m8", "vpbroadcastq xmm0, qword ptr [rsi]", Some(8u64)),
        ("vpbroadcastq_256_m8", "vpbroadcastq ymm0, qword ptr [rsi]", Some(8u64)),
    ] {
        let mut st = wave2b_state();
        st.xmm[1] = pack_u8(sample_bytes);
        if let Some(w) = w_opt {
            st.set_gpr(reg::RSI, X86_DATA_END - w);
            cases.push(
                X86TestCase::asm("wave2b_bcast_perm_maskmov", tag, asm, st)
                    .with_mem(X86_DATA_END - w, sample_bytes[..w as usize].to_vec()),
            );
        } else {
            cases.push(X86TestCase::asm("wave2b_bcast_perm_maskmov", tag, asm, st));
        }
    }

    // 5b. VINSERTF128 / VINSERTI128 & VEXTRACTF128 / VEXTRACTI128
    for &op in &["vinsertf128", "vinserti128"] {
        for &imm in &[0u8, 1, 0xfe, 0xff] {
            let st = wave2b_state();
            cases.push(X86TestCase::asm(
                "wave2b_bcast_perm_maskmov",
                format!("{op}_reg_i{imm:02x}"),
                format!("{op} ymm0, ymm1, xmm2, {imm}"),
                st.clone(),
            ));
            if imm <= 1 {
                cases.push(
                    X86TestCase::asm(
                        "wave2b_bcast_perm_maskmov",
                        format!("{op}_mem_i{imm}"),
                        format!("{op} ymm0, ymm1, xmmword ptr [rsi + 3], {imm}"),
                        st,
                    )
                    .with_mem(SRC_ADDR + 3, sample_bytes.to_vec()),
                );
            }
        }
    }
    for &op in &["vextractf128", "vextracti128"] {
        for &imm in &[0u8, 1, 2, 3] {
            let st = wave2b_state();
            cases.push(X86TestCase::asm(
                "wave2b_bcast_perm_maskmov",
                format!("{op}_reg_i{imm}"),
                format!("{op} xmm0, ymm1, {imm}"),
                st,
            ));
            if imm <= 1 {
                let mut st_b = wave2b_state();
                st_b.set_gpr(reg::RDI, X86_DATA_END - 16);
                let mut tc = X86TestCase::asm(
                    "wave2b_bcast_perm_maskmov",
                    format!("{op}_mem_boundary_i{imm}"),
                    format!("{op} xmmword ptr [rdi], ymm1, {imm}"),
                    st_b,
                );
                tc.watch.push((X86_DATA_END - 16, 16));
                cases.push(tc);
            }
        }
    }

    // 5c. VPERM2F128 / VPERM2I128 (including bit-3 and bit-7 zeroing!)
    for &op in &["vperm2f128", "vperm2i128"] {
        for &(tag, imm) in &[
            ("ident", 0x20u8),
            ("swap_src1", 0x01u8),
            ("cross_src2", 0x31u8),
            ("bcast_s2_hi", 0x33u8),
            ("zero_lo_bit3", 0x28u8),
            ("zero_hi_bit7", 0x81u8),
            ("zero_both", 0x88u8),
            ("ignore_bits2_6", 0x76u8),
        ] {
            let st = wave2b_state();
            cases.push(X86TestCase::asm(
                "wave2b_bcast_perm_maskmov",
                format!("{op}_reg_{tag}"),
                format!("{op} ymm0, ymm1, ymm2, {imm}"),
                st.clone(),
            ));
            if tag == "zero_lo_bit3" || tag == "cross_src2" {
                cases.push(
                    X86TestCase::asm(
                        "wave2b_bcast_perm_maskmov",
                        format!("{op}_mem_{tag}"),
                        format!("{op} ymm8, ymm1, ymmword ptr [rsi + 3], {imm}"),
                        st,
                    )
                    .with_mem(SRC_ADDR + 3, ymm_bytes(pack_u8(sample_bytes), !pack_u8(sample_bytes))),
                );
            }
        }
    }

    // 5d. AVX2 cross-lane & in-lane permutes: VPERMD, VPERMQ, VPERMPS, VPERMPD, VPERMILPS/PD, VSHUF*, VUNPCK*
    {
        let mut st = wave2b_state();
        // Cross-lane index vector with high bits set (only low 3 bits used!)
        st.xmm[1] = pack_u32([7, 0x100 | 5, 3, 0xffff_fff8 | 1]);
        st.ymm_hi[1] = pack_u32([6, 4, 2, 0]);
        st.xmm[2] = pack_u32([0x10, 0x20, 0x30, 0x40]);
        st.ymm_hi[2] = pack_u32([0x50, 0x60, 0x70, 0x80]);
        for &op in &["vpermd", "vpermps"] {
            cases.push(X86TestCase::asm(
                "wave2b_bcast_perm_maskmov",
                format!("{op}_rrr"),
                format!("{op} ymm0, ymm1, ymm2"),
                st.clone(),
            ));
            cases.push(
                X86TestCase::asm(
                    "wave2b_bcast_perm_maskmov",
                    format!("{op}_rrm"),
                    format!("{op} ymm9, ymm1, ymmword ptr [rsi + 3]"),
                    st.clone(),
                )
                .with_mem(SRC_ADDR + 3, ymm_bytes(st.xmm[2], st.ymm_hi[2])),
            );
        }
        for &op in &["vpermq", "vpermpd"] {
            for &imm in &[0x1bu8, 0x4e, 0xe4, 0x00, 0xff] {
                cases.push(X86TestCase::asm(
                    "wave2b_bcast_perm_maskmov",
                    format!("{op}_rr_i{imm:02x}"),
                    format!("{op} ymm0, ymm2, {imm}"),
                    st.clone(),
                ));
            }
            cases.push(
                X86TestCase::asm(
                    "wave2b_bcast_perm_maskmov",
                    format!("{op}_rm_i1b"),
                    format!("{op} ymm8, ymmword ptr [rsi + 3], 0x1b"),
                    st.clone(),
                )
                .with_mem(SRC_ADDR + 3, ymm_bytes(st.xmm[2], st.ymm_hi[2])),
            );
        }
        // VPERMILPS / VPERMILPD (imm & var, 128 & 256)
        cases.push(X86TestCase::asm(
            "wave2b_bcast_perm_maskmov",
            "vpermilps_128_imm",
            "vpermilps xmm0, xmm2, 0x1b",
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_bcast_perm_maskmov",
            "vpermilps_256_imm",
            "vpermilps ymm0, ymm2, 0x1b",
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_bcast_perm_maskmov",
            "vpermilps_128_var",
            "vpermilps xmm0, xmm2, xmm1",
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_bcast_perm_maskmov",
            "vpermilps_256_var",
            "vpermilps ymm0, ymm2, ymm1",
            st.clone(),
        ));
        // For vpermilpd variable form, selector is bit 1 of each 64-bit lane!
        let mut st_pd = st.clone();
        st_pd.xmm[1] = pack_u64([0x2, 0x0]);
        st_pd.ymm_hi[1] = pack_u64([0x3, 0x1]);
        cases.push(X86TestCase::asm(
            "wave2b_bcast_perm_maskmov",
            "vpermilpd_128_imm",
            "vpermilpd xmm0, xmm2, 0x01",
            st_pd.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_bcast_perm_maskmov",
            "vpermilpd_256_imm",
            "vpermilpd ymm0, ymm2, 0x05",
            st_pd.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_bcast_perm_maskmov",
            "vpermilpd_128_var",
            "vpermilpd xmm0, xmm2, xmm1",
            st_pd.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_bcast_perm_maskmov",
            "vpermilpd_256_var",
            "vpermilpd ymm0, ymm2, ymm1",
            st_pd,
        ));
        // VSHUFPS/PD & VUNPCKL/H PS/PD (128 & 256)
        for &(op, imm_opt) in &[
            ("vshufps", Some(0xc6u8)),
            ("vshufpd", Some(0x05u8)),
            ("vunpcklps", None),
            ("vunpckhps", None),
            ("vunpcklpd", None),
            ("vunpckhpd", None),
        ] {
            let suffix = imm_opt.map(|i| format!(", {i}")).unwrap_or_default();
            cases.push(X86TestCase::asm(
                "wave2b_bcast_perm_maskmov",
                format!("{op}_128_rrr"),
                format!("{op} xmm0, xmm1, xmm2{suffix}"),
                st.clone(),
            ));
            cases.push(X86TestCase::asm(
                "wave2b_bcast_perm_maskmov",
                format!("{op}_256_rrr"),
                format!("{op} ymm0, ymm1, ymm2{suffix}"),
                st.clone(),
            ));
        }
    }

    // 5e. VMASKMOVPS/PD & VPMASKMOVD/Q (loads & stores, normal + fault suppression!)
    let d_mask_alt_lo = pack_u32([0x8000_0000, 0x7fff_ffff, 0x8000_0000, 0x0000_0000]);
    let d_mask_alt_hi = pack_u32([0x0000_0000, 0x8000_0000, 0x7fff_ffff, 0x8000_0000]);
    let q_mask_alt_lo = pack_u64([0x8000_0000_0000_0000, 0x7fff_ffff_ffff_ffff]);
    let q_mask_alt_hi = pack_u64([0x0000_0000_0000_0000, 0x8000_0000_0000_0000]);
    let payload32 = ymm_bytes(
        pack_u32([0x1111_1111, 0x2222_2222, 0x3333_3333, 0x4444_4444]),
        pack_u32([0x5555_5555, 0x6666_6666, 0x7777_7777, 0x8888_8888]),
    );

    for &(op, is_q) in &[
        ("vmaskmovps", false),
        ("vpmaskmovd", false),
        ("vmaskmovpd", true),
        ("vpmaskmovq", true),
    ] {
        let (mlo, mhi) = if is_q {
            (q_mask_alt_lo, q_mask_alt_hi)
        } else {
            (d_mask_alt_lo, d_mask_alt_hi)
        };
        // Normal alternating-mask 128 & 256 load and store
        let mut st = wave2b_state();
        st.xmm[1] = mlo;
        st.ymm_hi[1] = mhi;
        cases.push(
            X86TestCase::asm(
                "wave2b_bcast_perm_maskmov",
                format!("{op}_128_load_alt"),
                format!("{op} xmm0, xmm1, xmmword ptr [rsi + 3]"),
                st.clone(),
            )
            .with_mem(SRC_ADDR + 3, payload32[..16].to_vec()),
        );
        cases.push(
            X86TestCase::asm(
                "wave2b_bcast_perm_maskmov",
                format!("{op}_256_load_alt"),
                format!("{op} ymm0, ymm1, ymmword ptr [rsi + 3]"),
                st.clone(),
            )
            .with_mem(SRC_ADDR + 3, payload32.clone()),
        );
        cases.push(
            X86TestCase::asm(
                "wave2b_bcast_perm_maskmov",
                format!("{op}_128_store_alt"),
                format!("{op} xmmword ptr [rdi + 3], xmm1, xmm2"),
                st.clone(),
            )
            .with_mem(DST_ADDR, vec![0xcc; 64]),
        );
        cases.push(
            X86TestCase::asm(
                "wave2b_bcast_perm_maskmov",
                format!("{op}_256_store_alt"),
                format!("{op} ymmword ptr [rdi + 3], ymm1, ymm2"),
                st,
            )
            .with_mem(DST_ADDR, vec![0xcc; 64]),
        );

        // Fault suppression 1: all-zero mask on unmapped address 0x0 (load & store) and RO code page!
        let mut st_zero = wave2b_state();
        st_zero.xmm[1] = 0;
        st_zero.ymm_hi[1] = 0;
        st_zero.set_gpr(reg::RSI, 0);
        st_zero.set_gpr(reg::RDI, 0);
        cases.push(X86TestCase::asm(
            "wave2b_bcast_perm_maskmov",
            format!("{op}_256_load_zero_mask_null_nofault"),
            format!("{op} ymm0, ymm1, ymmword ptr [rsi]"),
            st_zero.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_bcast_perm_maskmov",
            format!("{op}_256_store_zero_mask_null_nofault"),
            format!("{op} ymmword ptr [rdi], ymm1, ymm2"),
            st_zero.clone(),
        ));
        st_zero.set_gpr(reg::RDI, X86_CODE_BASE + 0x200);
        cases.push(X86TestCase::asm(
            "wave2b_bcast_perm_maskmov",
            format!("{op}_256_store_zero_mask_ro_nofault"),
            format!("{op} ymmword ptr [rdi], ymm1, ymm2"),
            st_zero,
        ));

        // Fault suppression 2: partial mask where ONLY lane 0 (first 8 bytes) is mapped at
        // `X86_DATA_END - 8`, and remaining lanes spill into unmapped `X86_DATA_END..`!
        let mut st_part = wave2b_state();
        st_part.xmm[1] = if is_q {
            pack_u64([0x8000_0000_0000_0000, 0])
        } else {
            pack_u32([0x8000_0000, 0x8000_0000, 0, 0])
        };
        st_part.ymm_hi[1] = 0;
        st_part.set_gpr(reg::RSI, X86_DATA_END - 8);
        st_part.set_gpr(reg::RDI, X86_DATA_END - 8);
        cases.push(
            X86TestCase::asm(
                "wave2b_bcast_perm_maskmov",
                format!("{op}_256_load_partial_boundary_nofault"),
                format!("{op} ymm0, ymm1, ymmword ptr [rsi]"),
                st_part.clone(),
            )
            .with_mem(X86_DATA_END - 8, payload32[..8].to_vec()),
        );
        let mut tc_sp = X86TestCase::asm(
            "wave2b_bcast_perm_maskmov",
            format!("{op}_256_store_partial_boundary_nofault"),
            format!("{op} ymmword ptr [rdi], ymm1, ymm2"),
            st_part,
        );
        tc_sp.watch.push((X86_DATA_END - 16, 16));
        cases.push(tc_sp);
    }
}

// ============================================================================
// 6. VEX Scalar & Packed FP (128 & 256), VCMP* (all 32 preds), VUCOMI/VCOMI, VCVT*, VROUND*
// ============================================================================

fn add_vex_fp_cases(cases: &mut Vec<X86TestCase>) {
    let f32_a_lo = pack_f32([1.5, -2.25, 0.0, f32::INFINITY]);
    let f32_a_hi = pack_f32([-0.0, f32::from_bits(0x7fc0_0001), 3.0, 1e-38]);
    let f32_b_lo = pack_f32([2.5, -2.25, -0.0, 1.0]);
    let f32_b_hi = pack_f32([0.0, 4.0, 0.0, 2.0]);

    let f64_a_lo = pack_f64([1.5, -2.25]);
    let f64_a_hi = pack_f64([-0.0, f64::from_bits(0x7ff8_0000_0000_0001)]);
    let f64_b_lo = pack_f64([2.5, -2.25]);
    let f64_b_hi = pack_f64([0.0, 4.0]);

    // 6a. Scalar VEX FP (3-op merge + zeroing ymm_hi[0]!)
    for &op in &[
        "vaddss", "vsubss", "vmulss", "vdivss", "vsqrtss", "vminss", "vmaxss",
    ] {
        let mut st = wave2b_state();
        st.xmm[1] = f32_a_lo;
        st.xmm[2] = f32_b_lo;
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            format!("{op}_rrr"),
            format!("{op} xmm0, xmm1, xmm2"),
            st.clone(),
        ));
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_fp",
                format!("{op}_rrm"),
                format!("{op} xmm0, xmm1, dword ptr [rsi + 1]"),
                st,
            )
            .with_mem(SRC_ADDR + 1, 2.25f32.to_bits().to_le_bytes().to_vec()),
        );
    }
    for &op in &[
        "vaddsd", "vsubsd", "vmulsd", "vdivsd", "vsqrtsd", "vminsd", "vmaxsd",
    ] {
        let mut st = wave2b_state();
        st.xmm[1] = f64_a_lo;
        st.xmm[2] = f64_b_lo;
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            format!("{op}_rrr"),
            format!("{op} xmm0, xmm1, xmm2"),
            st.clone(),
        ));
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_fp",
                format!("{op}_rrm"),
                format!("{op} xmm0, xmm1, qword ptr [rsi + 3]"),
                st,
            )
            .with_mem(SRC_ADDR + 3, 2.25f64.to_bits().to_le_bytes().to_vec()),
        );
    }

    // 6b. Packed 128 & 256 VEX FP binary & unary ops
    for &op in &["vaddps", "vsubps", "vmulps", "vdivps", "vminps", "vmaxps"] {
        let mut st = wave2b_state();
        st.xmm[1] = f32_a_lo;
        st.ymm_hi[1] = f32_a_hi;
        st.xmm[2] = f32_b_lo;
        st.ymm_hi[2] = f32_b_hi;
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            format!("{op}_128_rrr"),
            format!("{op} xmm0, xmm1, xmm2"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            format!("{op}_256_rrr"),
            format!("{op} ymm0, ymm1, ymm2"),
            st.clone(),
        ));
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_fp",
                format!("{op}_256_rrm"),
                format!("{op} ymm8, ymm1, ymmword ptr [rsi + 3]"),
                st,
            )
            .with_mem(SRC_ADDR + 3, ymm_bytes(f32_b_lo, f32_b_hi)),
        );
    }
    for &op in &["vaddpd", "vsubpd", "vmulpd", "vdivpd", "vminpd", "vmaxpd"] {
        let mut st = wave2b_state();
        st.xmm[1] = f64_a_lo;
        st.ymm_hi[1] = f64_a_hi;
        st.xmm[2] = f64_b_lo;
        st.ymm_hi[2] = f64_b_hi;
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            format!("{op}_128_rrr"),
            format!("{op} xmm0, xmm1, xmm2"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            format!("{op}_256_rrr"),
            format!("{op} ymm0, ymm1, ymm2"),
            st,
        ));
    }
    // VSQRTPS / VSQRTPD (128 & 256, including -0.0, -1.0 -> NaN+IE, +Inf, qNaN)
    {
        let mut st = wave2b_state();
        st.xmm[1] = pack_f32([4.0, -0.0, -1.0, f32::INFINITY]);
        st.ymm_hi[1] = pack_f32([0.0, 2.0, f32::from_bits(0x7fc0_0005), 9.0]);
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            "vsqrtps_128",
            "vsqrtps xmm0, xmm1",
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            "vsqrtps_256",
            "vsqrtps ymm0, ymm1",
            st,
        ));

        let mut st_d = wave2b_state();
        st_d.xmm[1] = pack_f64([4.0, -0.0]);
        st_d.ymm_hi[1] = pack_f64([-1.0, 2.0]);
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            "vsqrtpd_128",
            "vsqrtpd xmm0, xmm1",
            st_d.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            "vsqrtpd_256",
            "vsqrtpd ymm0, ymm1",
            st_d,
        ));
    }

    // 6c. VCMP* across ALL 32 AVX comparison predicates (0..31)!
    // Pack 8 f32 lanes covering <, ==, >, +0/-0, qNaN-lhs, qNaN-rhs, -Inf<+Inf, sNaN!
    let cmp_ps_a_lo = pack_f32([1.0, 2.0, 3.0, 0.0]);
    let cmp_ps_a_hi = pack_f32([f32::from_bits(0x7fc0_0001), 1.0, f32::NEG_INFINITY, 1.0]);
    let cmp_ps_b_lo = pack_f32([2.0, 2.0, 1.0, -0.0]);
    let cmp_ps_b_hi = pack_f32([1.0, f32::from_bits(0x7fc0_0002), f32::INFINITY, 2.0]);

    for pred in 0u8..32 {
        let mut st = wave2b_state();
        st.xmm[1] = cmp_ps_a_lo;
        st.ymm_hi[1] = cmp_ps_a_hi;
        st.xmm[2] = cmp_ps_b_lo;
        st.ymm_hi[2] = cmp_ps_b_hi;
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            format!("vcmpps_256_p{pred:02}"),
            format!("vcmpps ymm0, ymm1, ymm2, {pred}"),
            st.clone(),
        ));
        if pred % 4 == 0 || pred == 17 || pred == 29 {
            cases.push(X86TestCase::asm(
                "wave2b_vex_fp",
                format!("vcmpps_128_p{pred:02}"),
                format!("vcmpps xmm0, xmm1, xmm2, {pred}"),
                st.clone(),
            ));
            cases.push(X86TestCase::asm(
                "wave2b_vex_fp",
                format!("vcmpss_p{pred:02}"),
                format!("vcmpss xmm0, xmm1, xmm2, {pred}"),
                st,
            ));
        }
        // Also test all 32 predicates on vcmppd (256) with (<, ==, >, qNaN)
        let mut st_d = wave2b_state();
        st_d.xmm[1] = pack_f64([1.0, 2.0]);
        st_d.ymm_hi[1] = pack_f64([3.0, f64::from_bits(0x7ff8_0000_0000_0001)]);
        st_d.xmm[2] = pack_f64([2.0, 2.0]);
        st_d.ymm_hi[2] = pack_f64([1.0, 1.0]);
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            format!("vcmppd_256_p{pred:02}"),
            format!("vcmppd ymm0, ymm1, ymm2, {pred}"),
            st_d.clone(),
        ));
        if pred % 8 == 0 || pred == 3 || pred == 19 || pred == 31 {
            cases.push(X86TestCase::asm(
                "wave2b_vex_fp",
                format!("vcmpsd_p{pred:02}"),
                format!("vcmpsd xmm0, xmm1, xmm2, {pred}"),
                st_d,
            ));
        }
    }

    // 6d. VUCOMISS/SD & VCOMISS/SD (reg & mem; <, >, ==, +0/-0, qNaN, sNaN)
    let cmp_pairs_f32: &[(&str, u32, u32)] = &[
        ("lt", 1.0f32.to_bits(), 2.0f32.to_bits()),
        ("gt", 3.0f32.to_bits(), 2.0f32.to_bits()),
        ("eq_pz_nz", 0.0f32.to_bits(), (-0.0f32).to_bits()),
        ("qnan", 0x7fc0_0001, 1.0f32.to_bits()),
        ("snan", 0x7f80_0001, 1.0f32.to_bits()),
    ];
    for &op in &["vucomiss", "vcomiss"] {
        for &(tag, a, b) in cmp_pairs_f32 {
            let mut st = wave2b_state();
            st.xmm[0] = a as u128;
            st.xmm[1] = b as u128;
            cases.push(X86TestCase::asm(
                "wave2b_vex_fp",
                format!("{op}_{tag}"),
                format!("{op} xmm0, xmm1"),
                st,
            ));
        }
    }
    let cmp_pairs_f64: &[(&str, u64, u64)] = &[
        ("lt", 1.0f64.to_bits(), 2.0f64.to_bits()),
        ("gt", 3.0f64.to_bits(), 2.0f64.to_bits()),
        ("eq_pz_nz", 0.0f64.to_bits(), (-0.0f64).to_bits()),
        ("qnan", 0x7ff8_0000_0000_0001, 1.0f64.to_bits()),
        ("snan", 0x7ff0_0000_0000_0001, 1.0f64.to_bits()),
    ];
    for &op in &["vucomisd", "vcomisd"] {
        for &(tag, a, b) in cmp_pairs_f64 {
            let mut st = wave2b_state();
            st.xmm[0] = a as u128;
            st.xmm[1] = b as u128;
            cases.push(X86TestCase::asm(
                "wave2b_vex_fp",
                format!("{op}_{tag}"),
                format!("{op} xmm0, xmm1"),
                st,
            ));
        }
    }

    // 6e. VCVT* (scalar & packed 128 & 256!)
    {
        let mut st = wave2b_state();
        st.set_gpr(reg::RAX, 0xffff_ffff_8000_0001);
        st.set_gpr(reg::RBX, (-123_456_789i64) as u64);
        st.xmm[1] = pack_f32([1.5, -2.5, 2.5, 1e20]);
        st.ymm_hi[1] = pack_f32([-1e20, f32::from_bits(0x7fc0_0001), -0.5, 2147483520.0]);
        st.xmm[2] = pack_f64([1.5, -2.5]);
        st.ymm_hi[2] = pack_f64([2147483648.0, f64::from_bits(0x7ff8_0000_0000_0001)]);
        st.xmm[3] = pack_i32([0, -1, i32::MIN, i32::MAX]);
        st.ymm_hi[3] = pack_i32([42, -42, 1_000_000, -1_000_000]);

        for &(tag, asm) in &[
            ("vcvtsi2ss_r32", "vcvtsi2ss xmm0, xmm1, ebx"),
            ("vcvtsi2ss_r64", "vcvtsi2ss xmm0, xmm1, rbx"),
            ("vcvtsi2sd_r32", "vcvtsi2sd xmm0, xmm1, ebx"),
            ("vcvtsi2sd_r64", "vcvtsi2sd xmm0, xmm1, rbx"),
            ("vcvtss2si_r32", "vcvtss2si eax, xmm1"),
            ("vcvtss2si_r64", "vcvtss2si rax, xmm1"),
            ("vcvttss2si_r32", "vcvttss2si eax, xmm1"),
            ("vcvttss2si_r64", "vcvttss2si rax, xmm1"),
            ("vcvtsd2si_r32", "vcvtsd2si eax, xmm2"),
            ("vcvtsd2si_r64", "vcvtsd2si rax, xmm2"),
            ("vcvttsd2si_r32", "vcvttsd2si eax, xmm2"),
            ("vcvttsd2si_r64", "vcvttsd2si rax, xmm2"),
            ("vcvtss2sd_rrr", "vcvtss2sd xmm0, xmm2, xmm1"),
            ("vcvtsd2ss_rrr", "vcvtsd2ss xmm0, xmm1, xmm2"),
            ("vcvtps2pd_128", "vcvtps2pd xmm0, xmm1"),
            ("vcvtps2pd_256", "vcvtps2pd ymm0, xmm1"),
            ("vcvtpd2ps_128", "vcvtpd2ps xmm0, xmm2"),
            ("vcvtpd2ps_256", "vcvtpd2ps xmm0, ymm2"),
            ("vcvtdq2ps_128", "vcvtdq2ps xmm0, xmm3"),
            ("vcvtdq2ps_256", "vcvtdq2ps ymm0, ymm3"),
            ("vcvtps2dq_128", "vcvtps2dq xmm0, xmm1"),
            ("vcvtps2dq_256", "vcvtps2dq ymm0, ymm1"),
            ("vcvttps2dq_128", "vcvttps2dq xmm0, xmm1"),
            ("vcvttps2dq_256", "vcvttps2dq ymm0, ymm1"),
            ("vcvtdq2pd_128", "vcvtdq2pd xmm0, xmm3"),
            ("vcvtdq2pd_256", "vcvtdq2pd ymm0, xmm3"),
            ("vcvtpd2dq_128", "vcvtpd2dq xmm0, xmm2"),
            ("vcvtpd2dq_256", "vcvtpd2dq xmm0, ymm2"),
            ("vcvttpd2dq_128", "vcvttpd2dq xmm0, xmm2"),
            ("vcvttpd2dq_256", "vcvttpd2dq xmm0, ymm2"),
        ] {
            cases.push(X86TestCase::asm("wave2b_vex_fp", tag, asm, st.clone()));
        }

        // Exact-width boundary memory forms for widening/narrowing VCVT*
        let mut st_m8 = wave2b_state();
        st_m8.set_gpr(reg::RSI, X86_DATA_END - 8);
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_fp",
                "vcvtps2pd_128_boundary_m8",
                "vcvtps2pd xmm0, qword ptr [rsi]",
                st_m8.clone(),
            )
            .with_mem(X86_DATA_END - 8, st.xmm[1].to_le_bytes()[..8].to_vec()),
        );
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_fp",
                "vcvtdq2pd_128_boundary_m8",
                "vcvtdq2pd xmm0, qword ptr [rsi]",
                st_m8,
            )
            .with_mem(X86_DATA_END - 8, st.xmm[3].to_le_bytes()[..8].to_vec()),
        );

        let mut st_m32 = wave2b_state();
        st_m32.set_gpr(reg::RSI, X86_DATA_END - 32);
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_fp",
                "vcvtpd2ps_256_boundary_m32",
                "vcvtpd2ps xmm0, ymmword ptr [rsi]",
                st_m32.clone(),
            )
            .with_mem(X86_DATA_END - 32, ymm_bytes(st.xmm[2], st.ymm_hi[2])),
        );
        cases.push(
            X86TestCase::asm(
                "wave2b_vex_fp",
                "vcvtpd2dq_256_boundary_m32",
                "vcvtpd2dq xmm0, ymmword ptr [rsi]",
                st_m32,
            )
            .with_mem(X86_DATA_END - 32, ymm_bytes(st.xmm[2], st.ymm_hi[2])),
        );
    }

    // 6f. VROUNDSS / VROUNDSD / VROUNDPS / VROUNDPD (128 & 256, all rounding modes + suppress PE!)
    for &(itag, imm) in &[
        ("rn", 0x00u8),
        ("rd", 0x01u8),
        ("ru", 0x02u8),
        ("rz", 0x03u8),
        ("mxcsr", 0x04u8),
        ("rn_no_pe", 0x08u8),
        ("rd_no_pe", 0x09u8),
    ] {
        let mut st = wave2b_state();
        if itag == "mxcsr" {
            st.mxcsr = MXCSR_DEFAULT | (2 << 13); // RU in MXCSR
        }
        st.xmm[1] = pack_f32([1.5, -1.5, 2.5, -2.5]);
        st.ymm_hi[1] = pack_f32([0.25, -0.25, -0.0, f32::from_bits(0x7fc0_0001)]);
        st.xmm[2] = pack_f64([1.5, -2.5]);
        st.ymm_hi[2] = pack_f64([0.25, -0.25]);

        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            format!("vroundss_{itag}"),
            format!("vroundss xmm0, xmm3, xmm1, {imm}"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            format!("vroundsd_{itag}"),
            format!("vroundsd xmm0, xmm3, xmm2, {imm}"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            format!("vroundps_128_{itag}"),
            format!("vroundps xmm0, xmm1, {imm}"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            format!("vroundps_256_{itag}"),
            format!("vroundps ymm0, ymm1, {imm}"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            format!("vroundpd_128_{itag}"),
            format!("vroundpd xmm0, xmm2, {imm}"),
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_vex_fp",
            format!("vroundpd_256_{itag}"),
            format!("vroundpd ymm0, ymm2, {imm}"),
            st,
        ));
    }
}

// ============================================================================
// 7. F16C: VCVTPH2PS & VCVTPS2PH (128 & 256, reg & boundary mem, all edge values & rounding modes)
// ============================================================================

fn add_f16c_cases(cases: &mut Vec<X86TestCase>) {
    // 7a. VCVTPH2PS: normals, subnormals, ±0, ±Inf, qNaN, sNaN (128 & 256, reg & boundary mem)
    let f16_sets: &[(&str, [u16; 8])] = &[
        (
            "zero_sub_norm",
            [
                0x0000, // +0.0
                0x8000, // -0.0
                0x0001, // +min subnormal (2^-24)
                0x8001, // -min subnormal (-2^-24)
                0x03ff, // +max subnormal
                0x0400, // +min normal (2^-14)
                0x3c00, // +1.0
                0xbc00, // -1.0
            ],
        ),
        (
            "max_inf_nan",
            [
                0x3e00, // +1.5
                0x7bff, // +65504.0 (max finite f16)
                0xfbff, // -65504.0
                0x7c00, // +Inf
                0xfc00, // -Inf
                0x7e01, // +qNaN (payload 0x001)
                0xfe55, // -qNaN (payload 0x055)
                0x7c01, // +sNaN (sets IE, quiets to 0x7fc0_2000!)
            ],
        ),
        (
            "snan_neg_and_mid",
            [
                0xfdff, // -sNaN
                0x3555, // ~0.33325
                0xb555, // ~-0.33325
                0x0200, // mid subnormal (2^-15)
                0x8200, // -2^-15
                0x0002, // 2^-23
                0x7bfe, // 65472.0
                0x0401, // min normal + 1 ulp
            ],
        ),
    ];

    for &(tag, h8) in f16_sets {
        let mut st = wave2b_state();
        st.xmm[1] = pack_u16(h8);
        cases.push(X86TestCase::asm(
            "wave2b_f16c",
            format!("vcvtph2ps_128_reg_{tag}"),
            "vcvtph2ps xmm0, xmm1",
            st.clone(),
        ));
        cases.push(X86TestCase::asm(
            "wave2b_f16c",
            format!("vcvtph2ps_256_reg_{tag}"),
            "vcvtph2ps ymm0, xmm1",
            st,
        ));

        // Exact-width boundary memory loads: 8 bytes for 128-bit, 16 bytes for 256-bit!
        let bytes16 = pack_u16(h8).to_le_bytes();
        let mut st_m8 = wave2b_state();
        st_m8.set_gpr(reg::RSI, X86_DATA_END - 8);
        cases.push(
            X86TestCase::asm(
                "wave2b_f16c",
                format!("vcvtph2ps_128_boundary_m8_{tag}"),
                "vcvtph2ps xmm8, qword ptr [rsi]",
                st_m8,
            )
            .with_mem(X86_DATA_END - 8, bytes16[..8].to_vec()),
        );
        let mut st_m16 = wave2b_state();
        st_m16.set_gpr(reg::RSI, X86_DATA_END - 16);
        cases.push(
            X86TestCase::asm(
                "wave2b_f16c",
                format!("vcvtph2ps_256_boundary_m16_{tag}"),
                "vcvtph2ps ymm8, xmmword ptr [rsi]",
                st_m16,
            )
            .with_mem(X86_DATA_END - 16, bytes16.to_vec()),
        );
    }

    // 7b. VCVTPS2PH: all 4 explicit rounding modes + MXCSR override across overflow/subnormal/tie/NaN!
    let f32_to_f16_sets: &[(&str, u128, u128)] = &[
        (
            "ties_and_ovf",
            pack_u32([
                0x0000_0000, // +0.0
                0x8000_0000, // -0.0
                0x3f80_1000, // 1.0 + 2^-11 (tie to even -> 0x3c00)
                0x3f80_3000, // 1.0 + 3*2^-11 (tie to even -> 0x3c02)
            ]),
            pack_u32([
                65504.0f32.to_bits(),  // exact max finite f16
                65519.0f32.to_bits(),  // < 65520 -> rounds to 65504 in RNE, Inf in RU
                65520.0f32.to_bits(),  // exact midpoint -> Inf in RNE/RU, 65504 in RZ/RD!
                (-65520.0f32).to_bits(), // -Inf in RNE/RD, -65504 in RZ/RU!
            ]),
        ),
        (
            "subnormal_and_uf",
            pack_u32([
                0x3880_0000, // 2^-14 (min normal f16 = 0x0400)
                0x387f_f000, // just below min normal (subnormal round-up to 0x0400 in RNE!)
                0x3800_0000, // 2^-15 (subnormal 0x0200)
                0x3380_0000, // 2^-24 (min subnormal 0x0001)
            ]),
            pack_u32([
                0x3300_0000, // 2^-25 (half min subnormal -> 0 in RNE/RZ/RD, 0x0001 in RU!)
                0xb300_0000, // -2^-25
                0x3300_0001, // > 2^-25 (rounds up to 0x0001 in RNE!)
                0x0000_0001, // f32 min subnormal (underflows to +0 or +0x0001 in RU!)
            ]),
        ),
        (
            "inf_nan_large",
            pack_u32([
                0x7f80_0000, // +Inf
                0xff80_0000, // -Inf
                0x7fc0_2000, // +qNaN
                0x7f80_2001, // +sNaN (sets IE + quiets!)
            ]),
            pack_u32([
                0xffc0_4000, // -qNaN
                0xff80_4000, // -sNaN
                1e10f32.to_bits(),
                (-1e10f32).to_bits(),
            ]),
        ),
    ];

    for &(tag, lo, hi) in f32_to_f16_sets {
        for &(rtag, imm, mxcsr_rc) in &[
            ("rn", 0x00u8, 0u32),
            ("rd", 0x01u8, 0u32),
            ("ru", 0x02u8, 0u32),
            ("rz", 0x03u8, 0u32),
            ("mxcsr_rd", 0x04u8, 1u32),
            ("mxcsr_ru", 0x04u8, 2u32),
            ("mxcsr_rz", 0x04u8, 3u32),
        ] {
            let mut st = wave2b_state();
            st.mxcsr = MXCSR_DEFAULT | (mxcsr_rc << 13);
            st.xmm[1] = lo;
            st.ymm_hi[1] = hi;
            cases.push(X86TestCase::asm(
                "wave2b_f16c",
                format!("vcvtps2ph_128_reg_{tag}_{rtag}"),
                format!("vcvtps2ph xmm0, xmm1, {imm}"),
                st.clone(),
            ));
            cases.push(X86TestCase::asm(
                "wave2b_f16c",
                format!("vcvtps2ph_256_reg_{tag}_{rtag}"),
                format!("vcvtps2ph xmm0, ymm1, {imm}"),
                st,
            ));
        }

        // Exact-width boundary memory stores: 8 bytes for 128-bit, 16 bytes for 256-bit!
        let mut st_s8 = wave2b_state();
        st_s8.xmm[1] = lo;
        st_s8.set_gpr(reg::RDI, X86_DATA_END - 8);
        let mut tc_s8 = X86TestCase::asm(
            "wave2b_f16c",
            format!("vcvtps2ph_128_boundary_m8_{tag}"),
            "vcvtps2ph qword ptr [rdi], xmm1, 0",
            st_s8,
        );
        tc_s8.watch.push((X86_DATA_END - 16, 16));
        cases.push(tc_s8);

        let mut st_s16 = wave2b_state();
        st_s16.xmm[1] = lo;
        st_s16.ymm_hi[1] = hi;
        st_s16.set_gpr(reg::RDI, X86_DATA_END - 16);
        let mut tc_s16 = X86TestCase::asm(
            "wave2b_f16c",
            format!("vcvtps2ph_256_boundary_m16_{tag}"),
            "vcvtps2ph xmmword ptr [rdi], ymm1, 0",
            st_s16,
        );
        tc_s16.watch.push((X86_DATA_END - 16, 16));
        cases.push(tc_s16);
    }
}

// ============================================================================
// 8. FMA3: All 6 Families × {132, 213, 231} × {SS, SD, PS128, PD128, PS256, PD256}
//    + Single-Rounding Precision, Signed Zero, 0*Inf, Inf-Inf, 3-Operand NaN Priority
// ============================================================================

fn add_fma3_cases(cases: &mut Vec<X86TestCase>) {
    // 8a. Full matrix: all 6 families × {132, 213, 231} × all valid widths
    let scalar_fams = ["vfmadd", "vfmsub", "vfnmadd", "vfnmsub"];
    let packed_only_fams = ["vfmaddsub", "vfmsubadd"];
    let orders = ["132", "213", "231"];

    let a_ps_lo = pack_f32([1.5, -2.5, 3.25, -0.5]);
    let a_ps_hi = pack_f32([4.0, -0.125, 7.5, -1.75]);
    let b_ps_lo = pack_f32([2.0, 3.0, -4.0, 5.5]);
    let b_ps_hi = pack_f32([-2.5, 8.0, 0.5, -3.0]);
    let c_ps_lo = pack_f32([0.25, -1.5, 10.0, 2.75]);
    let c_ps_hi = pack_f32([-1.0, 0.5, -3.75, 4.25]);

    let a_pd_lo = pack_f64([1.5, -2.5]);
    let a_pd_hi = pack_f64([3.25, -0.125]);
    let b_pd_lo = pack_f64([2.0, 3.0]);
    let b_pd_hi = pack_f64([-4.0, 8.0]);
    let c_pd_lo = pack_f64([0.25, -1.5]);
    let c_pd_hi = pack_f64([10.0, 0.5]);

    for &fam in &scalar_fams {
        for &ord in &orders {
            let mut st_ps = wave2b_state();
            st_ps.xmm[0] = a_ps_lo;
            st_ps.ymm_hi[0] = a_ps_hi;
            st_ps.xmm[1] = b_ps_lo;
            st_ps.ymm_hi[1] = b_ps_hi;
            st_ps.xmm[2] = c_ps_lo;
            st_ps.ymm_hi[2] = c_ps_hi;

            cases.push(X86TestCase::asm(
                "wave2b_fma3",
                format!("{fam}{ord}ss_rrr"),
                format!("{fam}{ord}ss xmm0, xmm1, xmm2"),
                st_ps.clone(),
            ));
            cases.push(X86TestCase::asm(
                "wave2b_fma3",
                format!("{fam}{ord}ps_128_rrr"),
                format!("{fam}{ord}ps xmm0, xmm1, xmm2"),
                st_ps.clone(),
            ));
            cases.push(X86TestCase::asm(
                "wave2b_fma3",
                format!("{fam}{ord}ps_256_rrr"),
                format!("{fam}{ord}ps ymm0, ymm1, ymm2"),
                st_ps.clone(),
            ));
            // Unaligned memory 3rd operand on 213
            if ord == "213" {
                cases.push(
                    X86TestCase::asm(
                        "wave2b_fma3",
                        format!("{fam}{ord}ps_256_rrm_unaligned"),
                        format!("{fam}{ord}ps ymm0, ymm1, ymmword ptr [rsi + 3]"),
                        st_ps,
                    )
                    .with_mem(SRC_ADDR + 3, ymm_bytes(c_ps_lo, c_ps_hi)),
                );
            }

            let mut st_pd = wave2b_state();
            st_pd.xmm[0] = a_pd_lo;
            st_pd.ymm_hi[0] = a_pd_hi;
            st_pd.xmm[1] = b_pd_lo;
            st_pd.ymm_hi[1] = b_pd_hi;
            st_pd.xmm[2] = c_pd_lo;
            st_pd.ymm_hi[2] = c_pd_hi;

            cases.push(X86TestCase::asm(
                "wave2b_fma3",
                format!("{fam}{ord}sd_rrr"),
                format!("{fam}{ord}sd xmm0, xmm1, xmm2"),
                st_pd.clone(),
            ));
            cases.push(X86TestCase::asm(
                "wave2b_fma3",
                format!("{fam}{ord}pd_128_rrr"),
                format!("{fam}{ord}pd xmm0, xmm1, xmm2"),
                st_pd.clone(),
            ));
            cases.push(X86TestCase::asm(
                "wave2b_fma3",
                format!("{fam}{ord}pd_256_rrr"),
                format!("{fam}{ord}pd ymm0, ymm1, ymm2"),
                st_pd.clone(),
            ));
            if ord == "231" {
                cases.push(
                    X86TestCase::asm(
                        "wave2b_fma3",
                        format!("{fam}{ord}sd_rrm"),
                        format!("{fam}{ord}sd xmm0, xmm1, qword ptr [rsi + 3]"),
                        st_pd,
                    )
                    .with_mem(SRC_ADDR + 3, c_pd_lo.to_le_bytes()[..8].to_vec()),
                );
            }
        }
    }

    for &fam in &packed_only_fams {
        for &ord in &orders {
            let mut st_ps = wave2b_state();
            st_ps.xmm[0] = a_ps_lo;
            st_ps.ymm_hi[0] = a_ps_hi;
            st_ps.xmm[1] = b_ps_lo;
            st_ps.ymm_hi[1] = b_ps_hi;
            st_ps.xmm[2] = c_ps_lo;
            st_ps.ymm_hi[2] = c_ps_hi;
            cases.push(X86TestCase::asm(
                "wave2b_fma3",
                format!("{fam}{ord}ps_128_rrr"),
                format!("{fam}{ord}ps xmm0, xmm1, xmm2"),
                st_ps.clone(),
            ));
            cases.push(X86TestCase::asm(
                "wave2b_fma3",
                format!("{fam}{ord}ps_256_rrr"),
                format!("{fam}{ord}ps ymm0, ymm1, ymm2"),
                st_ps,
            ));

            let mut st_pd = wave2b_state();
            st_pd.xmm[0] = a_pd_lo;
            st_pd.ymm_hi[0] = a_pd_hi;
            st_pd.xmm[1] = b_pd_lo;
            st_pd.ymm_hi[1] = b_pd_hi;
            st_pd.xmm[2] = c_pd_lo;
            st_pd.ymm_hi[2] = c_pd_hi;
            cases.push(X86TestCase::asm(
                "wave2b_fma3",
                format!("{fam}{ord}pd_128_rrr"),
                format!("{fam}{ord}pd xmm0, xmm1, xmm2"),
                st_pd.clone(),
            ));
            cases.push(X86TestCase::asm(
                "wave2b_fma3",
                format!("{fam}{ord}pd_256_rrr"),
                format!("{fam}{ord}pd ymm0, ymm1, ymm2"),
                st_pd,
            ));
        }
    }

    // 8b. Single-rounding precision cases (where unfused mul+add diverges!)
    // - f32: (1 + 2^-23)*(1 - 2^-23) - 1.0 = -2^-46 (unfused rounds product to 1.0 -> 0.0!)
    // - f32: (1 + 2^-23)*(1 + 2^-23) - (1 + 2^-22) = +2^-46
    // - f32: 2^64 * 2^64 - 2^127 = +2^127 (unfused product 2^128 overflows to +Inf!)
    // - f32: 2^-70 * 2^-70 + 2^-126 (subnormal intermediate recovery)
    let f32_1p = f32::from_bits(0x3f80_0001); // 1.0 + 2^-23
    let f32_1m = f32::from_bits(0x3f7f_fffe); // 1.0 - 2^-23
    let f32_1p2 = f32::from_bits(0x3f80_0002); // 1.0 + 2^-22
    let f32_2p64 = f32::from_bits(0x5f80_0000); // 2^64
    let f32_2p127 = f32::from_bits(0x7f00_0000); // 2^127
    let f32_2m70 = f32::from_bits(0x1c80_0000); // 2^-70
    let f32_2m126 = f32::from_bits(0x0080_0000); // 2^-126

    // f64: (1 + 2^-52)*(1 - 2^-52) - 1.0 = -2^-104
    // f64: 2^512 * 2^512 - 2^1023 = +2^1023 (unfused 2^1024 overflows!)
    let f64_1p = f64::from_bits(0x3ff0_0000_0000_0001); // 1.0 + 2^-52
    let f64_1m = f64::from_bits(0x3fef_ffff_ffff_fffe); // 1.0 - 2^-52
    let f64_2p512 = f64::from_bits(0x5ff0_0000_0000_0000); // 2^512
    let f64_2p1023 = f64::from_bits(0x7fe0_0000_0000_0000); // 2^1023

    for (rm, rtag) in [(0u32, "rn"), (1, "rd"), (2, "ru"), (3, "rz")] {
        let mut st_ps = wave2b_state();
        st_ps.mxcsr = MXCSR_DEFAULT | (rm << 13);
        st_ps.xmm[0] = pack_f32([f32_1p, f32_1p, f32_2p64, f32_2m70]);
        st_ps.ymm_hi[0] = pack_f32([f32_1p, f32_2p64, 1.0, -1.0]);
        st_ps.xmm[1] = pack_f32([f32_1m, f32_1p, f32_2p64, f32_2m70]);
        st_ps.ymm_hi[1] = pack_f32([f32_1m, f32_2p64, -1.0, 1.0]);
        st_ps.xmm[2] = pack_f32([-1.0, -f32_1p2, -f32_2p127, f32_2m126]);
        st_ps.ymm_hi[2] = pack_f32([-1.0, -f32_2p127, 1.0, 1.0]);
        cases.push(X86TestCase::asm(
            "wave2b_fma3",
            format!("single_round_ps256_{rtag}"),
            "vfmadd213ps ymm0, ymm1, ymm2",
            st_ps,
        ));

        let mut st_pd = wave2b_state();
        st_pd.mxcsr = MXCSR_DEFAULT | (rm << 13);
        st_pd.xmm[0] = pack_f64([f64_1p, f64_2p512]);
        st_pd.ymm_hi[0] = pack_f64([1.0, -1.0]);
        st_pd.xmm[1] = pack_f64([f64_1m, f64_2p512]);
        st_pd.ymm_hi[1] = pack_f64([-1.0, 1.0]);
        st_pd.xmm[2] = pack_f64([-1.0, -f64_2p1023]);
        st_pd.ymm_hi[2] = pack_f64([1.0, 1.0]);
        cases.push(X86TestCase::asm(
            "wave2b_fma3",
            format!("single_round_pd256_{rtag}"),
            "vfmadd213pd ymm0, ymm1, ymm2",
            st_pd,
        ));
    }

    // 8c. Signed-zero, 0*Inf, Inf-Inf, and 3-operand NaN priority across {132, 213, 231}
    for (rm, rtag) in [(0u32, "rn"), (1, "rd")] {
        let mut st_z = wave2b_state();
        st_z.mxcsr = MXCSR_DEFAULT | (rm << 13);
        // Lanes: (+0)*(+0)+(-0), (-0)*(-0)+(-0), (+0)*(-0)+(+0), (+1)*(-1)+(+1)
        st_z.xmm[0] = pack_f32([0.0, -0.0, 0.0, 1.0]);
        st_z.ymm_hi[0] = pack_f32([-1.0, 0.0, f32::INFINITY, f32::INFINITY]);
        st_z.xmm[1] = pack_f32([0.0, -0.0, -0.0, -1.0]);
        st_z.ymm_hi[1] = pack_f32([1.0, f32::INFINITY, 1.0, -1.0]);
        st_z.xmm[2] = pack_f32([-0.0, -0.0, 0.0, 1.0]);
        st_z.ymm_hi[2] = pack_f32([1.0, 5.0, f32::NEG_INFINITY, f32::INFINITY]);
        cases.push(X86TestCase::asm(
            "wave2b_fma3",
            format!("signed_zero_inf_ps256_{rtag}"),
            "vfmadd213ps ymm0, ymm1, ymm2",
            st_z,
        ));
    }

    // 0 * Inf + qNaN/sNaN/finite (per Intel SDM Vol. 1 Table 14-17 row 3, lanes 0-1 preserve
    // qNaN payload with MXCSR.IE = 0, while lanes 2-3 [sNaN and finite addend] set MXCSR.IE = 1).
    {
        let mut st_0inf = wave2b_state();
        st_0inf.xmm[0] = pack_f32([0.0, f32::INFINITY, 0.0, f32::INFINITY]);
        st_0inf.xmm[1] = pack_f32([f32::INFINITY, 0.0, f32::INFINITY, 0.0]);
        st_0inf.xmm[2] = pack_u32([0x7fc0_0123, 0xffc0_0456, 0x7f80_0789, 1.0f32.to_bits()]);
        cases.push(X86TestCase::asm(
            "wave2b_fma3",
            "zero_times_inf_plus_nan_ps128",
            "vfmadd213ps xmm0, xmm1, xmm2",
            st_0inf,
        ));
    }

    // 3-operand NaN priority: distinct qNaN/sNaN payloads in op1, op2, op3 across 132/213/231!
    for &ord in &orders {
        let mut st_nan = wave2b_state();
        // lane0: all 3 qNaN; lane1: op2 & op3 qNaN; lane2: op1 sNaN, op2 qNaN; lane3: op2 sNaN, op3 qNaN
        st_nan.xmm[0] = pack_u32([0x7fc0_0011, 1.0f32.to_bits(), 0x7f80_0021, 1.0f32.to_bits()]);
        st_nan.xmm[1] = pack_u32([0x7fc0_0012, 0x7fc0_0022, 0x7fc0_0032, 0x7f80_0042]);
        st_nan.xmm[2] = pack_u32([0x7fc0_0013, 0x7fc0_0023, 2.0f32.to_bits(), 0x7fc0_0043]);
        cases.push(X86TestCase::asm(
            "wave2b_fma3",
            format!("nan_priority_vfmadd{ord}ps_128"),
            format!("vfmadd{ord}ps xmm0, xmm1, xmm2"),
            st_nan,
        ));

        let mut st_nand = wave2b_state();
        st_nand.xmm[0] = pack_u64([0x7ff8_0000_0000_0011, 1.0f64.to_bits()]);
        st_nand.xmm[1] = pack_u64([0x7ff8_0000_0000_0012, 0x7ff0_0000_0000_0022]);
        st_nand.xmm[2] = pack_u64([0x7ff8_0000_0000_0013, 0x7ff8_0000_0000_0023]);
        cases.push(X86TestCase::asm(
            "wave2b_fma3",
            format!("nan_priority_vfmadd{ord}pd_128"),
            format!("vfmadd{ord}pd xmm0, xmm1, xmm2"),
            st_nand,
        ));
    }

    // 0 * Inf + QNaN and Inf * 0 + QNaN (both SS/PS and SD/PD): per Intel SDM Vol. 1 Table 14-17
    // row 3 and x86-64 silicon, returns the quiet NaN addend Q(c) with MXCSR.IE = 0 (only an SNaN
    // addend sets MXCSR.IE = 1).
    for &(ord, tag, a_reg, b_reg, c_reg) in &[
        ("132", "0inf_qnan_132", 0usize, 2usize, 1usize),
        ("213", "0inf_qnan_213", 1usize, 0usize, 2usize),
        ("231", "0inf_qnan_231", 1usize, 2usize, 0usize),
    ] {
        // Single-precision scalar (SS): (+0 * +inf) + QNaN and (+inf * -0) + QNaN
        let mut st_ss1 = wave2b_state();
        st_ss1.xmm[a_reg] = pack_u32([0.0f32.to_bits(), 0, 0, 0]);
        st_ss1.xmm[b_reg] = pack_u32([f32::INFINITY.to_bits(), 0, 0, 0]);
        st_ss1.xmm[c_reg] = pack_u32([0x7fc0_0055, 0, 0, 0]);
        cases.push(X86TestCase::asm(
            "wave2b_fma3",
            format!("{tag}_ss_zero_inf"),
            format!("vfmadd{ord}ss xmm0, xmm1, xmm2"),
            st_ss1,
        ));

        let mut st_ss2 = wave2b_state();
        st_ss2.xmm[a_reg] = pack_u32([f32::INFINITY.to_bits(), 0, 0, 0]);
        st_ss2.xmm[b_reg] = pack_u32([(-0.0f32).to_bits(), 0, 0, 0]);
        st_ss2.xmm[c_reg] = pack_u32([0x7fc0_0077, 0, 0, 0]);
        cases.push(X86TestCase::asm(
            "wave2b_fma3",
            format!("{tag}_ss_inf_zero"),
            format!("vfmadd{ord}ss xmm0, xmm1, xmm2"),
            st_ss2,
        ));

        // Double-precision scalar (SD): (+0 * +inf) + QNaN and (+inf * +0) + QNaN
        let mut st_sd1 = wave2b_state();
        st_sd1.xmm[a_reg] = pack_u64([0.0f64.to_bits(), 0]);
        st_sd1.xmm[b_reg] = pack_u64([f64::INFINITY.to_bits(), 0]);
        st_sd1.xmm[c_reg] = pack_u64([0x7ff8_0000_0000_0055, 0]);
        cases.push(X86TestCase::asm(
            "wave2b_fma3",
            format!("{tag}_sd_zero_inf"),
            format!("vfmadd{ord}sd xmm0, xmm1, xmm2"),
            st_sd1,
        ));

        let mut st_sd2 = wave2b_state();
        st_sd2.xmm[a_reg] = pack_u64([f64::INFINITY.to_bits(), 0]);
        st_sd2.xmm[b_reg] = pack_u64([0.0f64.to_bits(), 0]);
        st_sd2.xmm[c_reg] = pack_u64([0x7ff8_0000_0000_0077, 0]);
        cases.push(X86TestCase::asm(
            "wave2b_fma3",
            format!("{tag}_sd_inf_zero"),
            format!("vfmadd{ord}sd xmm0, xmm1, xmm2"),
            st_sd2,
        ));

        // Packed 128-bit PS and PD variants
        let mut st_ps = wave2b_state();
        st_ps.xmm[a_reg] = pack_u32([0.0f32.to_bits(), f32::INFINITY.to_bits(), 1.0f32.to_bits(), 2.0f32.to_bits()]);
        st_ps.xmm[b_reg] = pack_u32([f32::INFINITY.to_bits(), (-0.0f32).to_bits(), 3.0f32.to_bits(), 4.0f32.to_bits()]);
        st_ps.xmm[c_reg] = pack_u32([0x7fc0_00a1, 0x7fc0_00b2, 5.0f32.to_bits(), 6.0f32.to_bits()]);
        cases.push(X86TestCase::asm(
            "wave2b_fma3",
            format!("{tag}_ps_128"),
            format!("vfmadd{ord}ps xmm0, xmm1, xmm2"),
            st_ps,
        ));

        let mut st_pd = wave2b_state();
        st_pd.xmm[a_reg] = pack_u64([0.0f64.to_bits(), f64::INFINITY.to_bits()]);
        st_pd.xmm[b_reg] = pack_u64([f64::INFINITY.to_bits(), 0.0f64.to_bits()]);
        st_pd.xmm[c_reg] = pack_u64([0x7ff8_0000_0000_00a1, 0x7ff8_0000_0000_00b2]);
        cases.push(X86TestCase::asm(
            "wave2b_fma3",
            format!("{tag}_pd_128"),
            format!("vfmadd{ord}pd xmm0, xmm1, xmm2"),
            st_pd,
        ));
    }
}

// ============================================================================
// 9. Lean `CpuProfile` Feature-Gating Checks for Wave 2B (`AVX`/`AVX2`/`F16C`/`FMA3`)
// ============================================================================

/// Run Lean-specific `CpuProfile` feature-gating tests for Wave 2B (`avx`/`osAvx`, `avx2`,
/// `f16c`, `fma`): verifies that AVX (`VZEROUPPER`, `VZEROALL`, `VMOVDQA`, `VADDPS`, `VADDSS`,
/// `VBROADCASTSS`, `VPERMILPS`, `VMASKMOVPS`), AVX2 (256-bit `VPADDD`, `VPSLLVD`, `VPERMD`,
/// `VPBROADCASTD`, `VPMASKMOVD`, `VPBLENDD`, `VEXTRACTI128`, `VPERM2I128`), F16C (`VCVTPH2PS`,
/// `VCVTPS2PH`), and FMA3 (`VFMADD213PS`, `VFMADD132SD`, `VFNMSUB231PD`, `VFMADDSUB213PS`)
/// fault `#UD` on `"baseline"` and `"x86_64_v2"`, and succeed (`Ok`) on `"x86_64_v3"`.
pub fn run_x86_wave2b_profile_suite(
    lean: &mut LeanX86Oracle,
    asm: &X86Assembler,
    filter: Option<&str>,
) -> Result<X86CampaignReport> {
    let start = Instant::now();
    let mut report = X86CampaignReport {
        oracle_mode: "LeanX86(Wave2B-CpuProfile)".to_string(),
        ..Default::default()
    };

    let should_run = |name: &str| match filter {
        Some(f) => name.contains(f) || "wave2b_cpu_profile".contains(f),
        None => true,
    };

    // (label, asm, baseline_ok, v2_ok, v3_ok)
    let probes: &[(&str, &str, bool, bool, bool)] = &[
        // AVX (requires avx && osAvx)
        ("avx_vzeroupper", "vzeroupper", false, false, true),
        ("avx_vzeroall", "vzeroall", false, false, true),
        ("avx_vmovdqa_256", "vmovdqa ymm0, ymm1", false, false, true),
        ("avx_vaddps_256", "vaddps ymm0, ymm1, ymm2", false, false, true),
        ("avx_vaddss_128", "vaddss xmm0, xmm1, xmm2", false, false, true),
        ("avx_vbroadcastss_m32", "vbroadcastss ymm0, dword ptr [rsi]", false, false, true),
        ("avx_vpermilps_256", "vpermilps ymm0, ymm1, 0x1b", false, false, true),
        ("avx_vmaskmovps_256", "vmaskmovps ymm0, ymm1, ymmword ptr [rsi]", false, false, true),
        // AVX2 (requires avx2 && osAvx)
        ("avx2_vpaddd_256", "vpaddd ymm0, ymm1, ymm2", false, false, true),
        ("avx2_vpsllvd_256", "vpsllvd ymm0, ymm1, ymm2", false, false, true),
        ("avx2_vpermd_256", "vpermd ymm0, ymm1, ymm2", false, false, true),
        ("avx2_vpbroadcastd_256", "vpbroadcastd ymm0, xmm1", false, false, true),
        ("avx2_vpmaskmovd_256", "vpmaskmovd ymm0, ymm1, ymmword ptr [rsi]", false, false, true),
        ("avx2_vpblendd_256", "vpblendd ymm0, ymm1, ymm2, 0x55", false, false, true),
        ("avx2_vextracti128", "vextracti128 xmm0, ymm1, 1", false, false, true),
        ("avx2_vperm2i128", "vperm2i128 ymm0, ymm1, ymm2, 0x21", false, false, true),
        // F16C (requires f16c && osAvx)
        ("f16c_vcvtph2ps_128", "vcvtph2ps xmm0, xmm1", false, false, true),
        ("f16c_vcvtph2ps_256", "vcvtph2ps ymm0, xmm1", false, false, true),
        ("f16c_vcvtps2ph_128", "vcvtps2ph xmm0, xmm1, 0", false, false, true),
        ("f16c_vcvtps2ph_256", "vcvtps2ph xmm0, ymm1, 0", false, false, true),
        // FMA3 (requires fma && osAvx)
        ("fma3_vfmadd213ps_128", "vfmadd213ps xmm0, xmm1, xmm2", false, false, true),
        ("fma3_vfmadd213ps_256", "vfmadd213ps ymm0, ymm1, ymm2", false, false, true),
        ("fma3_vfmadd132sd", "vfmadd132sd xmm0, xmm1, xmm2", false, false, true),
        ("fma3_vfnmsub231pd_256", "vfnmsub231pd ymm0, ymm1, ymm2", false, false, true),
        ("fma3_vfmaddsub213ps_256", "vfmaddsub213ps ymm0, ymm1, ymm2", false, false, true),
    ];

    let snips: Vec<String> = probes.iter().map(|p| p.1.to_string()).collect();
    let assembled = asm.assemble_batch(&snips)?;

    for (idx, &(label, _asm_str, baseline_ok, v2_ok, v3_ok)) in probes.iter().enumerate() {
        for &(profile, ptag, expect_ok) in &[
            ("baseline", "baseline", baseline_ok),
            ("x86_64_v2", "v2", v2_ok),
            ("x86_64_v3", "v3", v3_ok),
        ] {
            let case_name = format!("{label}_{ptag}_{}", if expect_ok { "ok" } else { "ud" });
            if !should_run(&case_name) {
                continue;
            }
            let mut st = wave2b_state();
            st.xmm[0] = pack_f32([1.0, 2.0, 3.0, 4.0]);
            st.ymm_hi[0] = pack_f32([5.0, 6.0, 7.0, 8.0]);
            st.xmm[1] = pack_f32([1.5, 2.5, 3.5, 4.5]);
            st.ymm_hi[1] = pack_f32([5.5, 6.5, 7.5, 8.5]);
            st.xmm[2] = pack_f32([0.5, 0.5, 0.5, 0.5]);
            st.ymm_hi[2] = pack_f32([0.5, 0.5, 0.5, 0.5]);

            let inp = X86TestInput {
                code: vec![(X86_CODE_BASE, assembled[idx].clone())],
                mem: vec![(SRC_ADDR, vec![0x3f; 64])],
                mapped: vec![
                    (X86_CODE_BASE, 0x1000, PERM_RX),
                    (X86_DATA_BASE, X86_DATA_LEN, PERM_RW),
                ],
                watch: vec![(DST_ADDR, 0x20)],
                initial: st,
                exit_rip: X86_NO_EXIT_RIP,
                max_steps: 1,
                cpu_profile: Some(profile.to_string()),
            };
            let out = lean.run(&inp);
            let mut diffs = Vec::new();
            if expect_ok {
                if !matches!(out, X86Outcome::Ok(_)) {
                    diffs.push(format!("expected Ok on {profile}, got {}", out.summary()));
                }
            } else if !matches!(out, X86Outcome::Fault(X86FaultKind::Undefined)) {
                diffs.push(format!(
                    "expected Fault(Undefined) on {profile}, got {}",
                    out.summary()
                ));
            }

            report.counts.total_cases += 1;
            *report
                .family_counts
                .entry("wave2b_cpu_profile".to_string())
                .or_insert(0) += 1;
            if diffs.is_empty() {
                if matches!(out, X86Outcome::Fault(_)) {
                    report.counts.fault_compared += 1;
                } else {
                    report.counts.executed_compared += 1;
                }
            } else {
                report.mismatches.push(X86CaseMismatch {
                    family: "wave2b_cpu_profile".to_string(),
                    case_name,
                    bytes_hex: format_hex(&assembled[idx]),
                    step_index: None,
                    lean_outcome: out.summary(),
                    sail_outcome: None,
                    unicorn_outcome: None,
                    native_outcome: None,
                    oracle_name: "Wave2BCpuProfileSpec".to_string(),
                    diffs,
                });
            }
        }
    }

    report.elapsed_secs = start.elapsed().as_secs_f64();
    Ok(report)
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use isa_oracle::x86::{X86Policy, diff_x86_with_policy};
    use unicorn_x86::UnicornX86Oracle;
    use x86_native_oracle::NativeX86Oracle;

    use crate::x86_compare::unicorn_policy;
    use crate::x86_suite::{X86Code, build_test_input};

    /// Verify that:
    /// 1. Every Wave 2B structured test case assembles cleanly via `llvm-mc` and executes cleanly
    ///    on real physical x86-64 silicon (`NativeX86Oracle`) with zero unexpected decode/fault
    ///    errors (including `VZEROUPPER`/`VZEROALL`, 128-bit VEX `ymm_hi` zeroing, 256-bit lane
    ///    updates, exact-width boundary memory ops, aligned `#GP` checks, fault-suppressing
    ///    `VMASKMOV*`/`VPMASKMOV*`, `F16C`, and single-rounding `FMA3`).
    /// 2. `NativeX86Oracle` vs `UnicornX86Oracle` agree bit-for-bit on 256-bit `ymm_hi` state for
    ///    non-VEX instructions (and Unicorn's QEMU 5.0 TCG VEX coverage is observed cleanly).
    #[test]
    fn test_x86_wave2b_native_oracle_smoke() {
        assert!(
            std::is_x86_feature_detected!("avx2")
                && std::is_x86_feature_detected!("f16c")
                && std::is_x86_feature_detected!("fma"),
            "Wave 2B native smoke test requires host CPU with AVX2 + F16C + FMA3"
        );

        let asm = X86Assembler::discover().expect("discover llvm-mc");
        let mut cases = Vec::new();
        add_wave2b_cases(&mut cases);
        assert!(
            cases.len() >= 500,
            "expected >= 500 Wave 2B cases, got {}",
            cases.len()
        );

        let mut asm_indices = Vec::new();
        let mut snippets = Vec::new();
        for (idx, c) in cases.iter().enumerate() {
            if let X86Code::Asm(s) = &c.code {
                asm_indices.push(idx);
                snippets.push(s.clone());
            }
        }
        let assembled = asm.assemble_batch(&snippets).expect("assemble Wave 2B cases");
        let mut code_bytes: Vec<Vec<u8>> = cases
            .iter()
            .map(|c| match &c.code {
                X86Code::Asm(_) => Vec::new(),
                X86Code::Bytes(b) => b.clone(),
            })
            .collect();
        for (slot, bytes) in asm_indices.into_iter().zip(assembled.into_iter()) {
            code_bytes[slot] = bytes;
        }

        let inputs: Vec<X86TestInput> = cases
            .iter()
            .zip(code_bytes.iter())
            .map(|(c, b)| build_test_input(c, b.clone()))
            .collect();

        let mut native = NativeX86Oracle::new().expect("init NativeX86Oracle");
        let n_outs = native.run_batch(&inputs);
        let mut unicorn = UnicornX86Oracle::new().expect("init UnicornX86Oracle");
        let u_outs = unicorn.run_batch(&inputs);

        let mut family_counts: BTreeMap<&'static str, usize> = BTreeMap::new();
        let mut native_failures = Vec::new();
        let mut native_ok_count = 0usize;
        let mut native_gp_count = 0usize;
        let mut unicorn_match = 0usize;
        let mut unicorn_ud_or_quirk = 0usize;

        for (i, c) in cases.iter().enumerate() {
            *family_counts.entry(c.family).or_insert(0) += 1;
            let n = &n_outs[i];
            let u = &u_outs[i];

            if c.allow_gp_as_sigsegv {
                if matches!(n, X86Outcome::Fault(X86FaultKind::Unmapped)) {
                    native_gp_count += 1;
                } else {
                    native_failures.push(format!(
                        "[{}] {} expected Native SIGSEGV/Unmapped for unaligned #GP, got {}",
                        c.family,
                        c.name,
                        n.summary()
                    ));
                }
            } else if let X86Outcome::Ok(out) = n {
                native_ok_count += 1;
                // Spot-check key architectural invariants directly on real silicon!
                match c.name.as_str() {
                    "vzeroupper_all_nonzero" => {
                        assert_eq!(out.state.xmm, c.initial.xmm, "vzeroupper must preserve XMM");
                        assert_eq!(out.state.ymm_hi, [0; 16], "vzeroupper must zero YMM_HI");
                    }
                    "vzeroall_all_nonzero" => {
                        assert_eq!(out.state.xmm, [0; 16], "vzeroall must zero XMM");
                        assert_eq!(out.state.ymm_hi, [0; 16], "vzeroall must zero YMM_HI");
                    }
                    "vpaddd_128_rrr" => {
                        assert_eq!(
                            out.state.ymm_hi[0], 0,
                            "128-bit vpaddd must zero ymm_hi[0]"
                        );
                        assert_eq!(
                            out.state.ymm_hi[1..],
                            c.initial.ymm_hi[1..],
                            "128-bit vpaddd must preserve ymm_hi[1..16]"
                        );
                    }
                    "single_round_ps256_rn" => {
                        // Lane 0: (1 + 2^-23)*(1 - 2^-23) - 1.0 = -2^-46 (0xa8800000), NOT 0.0!
                        let lane0 = out.state.xmm[0] as u32;
                        assert_eq!(
                            lane0, 0xa880_0000,
                            "FMA3 single-rounding lane 0 mismatch: got 0x{lane0:08x}"
                        );
                        // Lane 2: 2^64 * 2^64 - 2^127 = +2^127 (0x7f000000), NOT +Inf!
                        let lane2 = (out.state.xmm[0] >> 64) as u32;
                        assert_eq!(
                            lane2, 0x7f00_0000,
                            "FMA3 overflow-recovery lane 2 mismatch: got 0x{lane2:08x}"
                        );
                    }
                    "single_round_pd256_rn" => {
                        // Lane 0: (1 + 2^-52)*(1 - 2^-52) - 1.0 = -2^-104 (0xb970_0000_0000_0000)!
                        let lane0 = out.state.xmm[0] as u64;
                        assert_eq!(
                            lane0, 0xb970_0000_0000_0000,
                            "FMA3 f64 single-rounding lane 0 mismatch: got 0x{lane0:016x}"
                        );
                        // Lane 1: 2^512 * 2^512 - 2^1023 = +2^1023 (0x7fe0_0000_0000_0000)!
                        let lane1 = (out.state.xmm[0] >> 64) as u64;
                        assert_eq!(
                            lane1, 0x7fe0_0000_0000_0000,
                            "FMA3 f64 overflow-recovery lane 1 mismatch: got 0x{lane1:016x}"
                        );
                    }
                    _ => {}
                }
            } else {
                native_failures.push(format!(
                    "[{}] {} unexpected Native outcome (bytes={}): {}",
                    c.family,
                    c.name,
                    format_hex(&code_bytes[i]),
                    n.summary()
                ));
            }

            let base_policy = X86Policy {
                allow_gp_as_unmapped: c.allow_gp_as_sigsegv,
                extra_undef_flags: c.extra_undef_flags,
                extra_undef_gpr: c.extra_undef_gpr,
                ..Default::default()
            };
            let nu_diffs = diff_x86_with_policy(n, u, &unicorn_policy(&base_policy));
            if nu_diffs.is_empty() {
                unicorn_match += 1;
            } else {
                unicorn_ud_or_quirk += 1;
            }
        }

        // Cross-check NativeX86Oracle vs UnicornX86Oracle on 256-bit `ymm_hi` preservation across
        // legacy SSE/GP instructions (both oracles carry full 16 × 256-bit YMM state!).
        let cross_snips = vec![
            "paddd xmm0, xmm1".to_string(),
            "addps xmm8, xmm15".to_string(),
            "movdqu xmmword ptr [rdi], xmm2".to_string(),
            "add rax, rbx".to_string(),
        ];
        let cross_bytes = asm
            .assemble_batch(&cross_snips)
            .expect("assemble ymm_hi cross-check snippets");
        for (snip, bs) in cross_snips.iter().zip(cross_bytes.into_iter()) {
            let mut st = wave2b_state();
            st.xmm[8] = pack_f32([1.0, 2.0, 3.0, 4.0]);
            st.xmm[15] = pack_f32([0.5, 1.5, 2.5, 3.5]);
            st.set_gpr(reg::RAX, 0x1111_2222);
            st.set_gpr(reg::RBX, 0x3333_4444);
            let tc = X86TestCase::bytes("ymm_hi_cross", snip, bs.clone(), st.clone());
            let inp = build_test_input(&tc, bs);
            let n_out = native.run(&inp);
            let u_out = unicorn.run(&inp);
            let diffs = diff_x86_with_policy(&n_out, &u_out, &unicorn_policy(&X86Policy::default()));
            assert!(
                diffs.is_empty(),
                "Native vs Unicorn 256-bit ymm_hi mismatch on `{snip}`: {diffs:?}"
            );
            if let X86Outcome::Ok(o) = n_out {
                assert_eq!(o.state.ymm_hi, st.ymm_hi, "`{snip}` must preserve ymm_hi");
            }
        }

        eprintln!(
            "Wave 2B smoke: {} cases (Ok={}, expected_GP={}) | families={:?}",
            cases.len(),
            native_ok_count,
            native_gp_count,
            family_counts
        );
        eprintln!(
            "  Unicorn QEMU 5.0 TCG on VEX: {}/{} match ({} unimplemented/#UD/quirks); Native vs Unicorn 256-bit ymm_hi cross-check: 4/4 exact match",
            unicorn_match,
            cases.len(),
            unicorn_ud_or_quirk
        );

        assert!(
            native_failures.is_empty(),
            "{} Wave 2B NativeX86Oracle failures:\n{}",
            native_failures.len(),
            native_failures
                .iter()
                .take(25)
                .cloned()
                .collect::<Vec<_>>()
                .join("\n")
        );
    }
}
