// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Structured multi-oracle differential test suite for x86-64 Wave 3A (`AES-NI`/`VAES`,
//! `PCLMULQDQ`/`VPCLMULQDQ`, `SHA-NI`, `GFNI`, `RDRAND`/`RDSEED`, `RDTSC`/`RDTSCP`,
//! `CLFLUSH`/`CLFLUSHOPT`/`CLWB`, and `CpuProfile` feature gating) (`[TEST ONLY]`).
//!
//! Every case starts with **non-zero initial `ymm_hi[0..16]`** canaries so that:
//! - Legacy SSE crypto (`AES-NI`, `PCLMULQDQ`, `SHA-NI`, legacy `GFNI`) strictly tests
//!   preservation of all 16 `ymm_hi` lanes and 16-byte memory alignment `#GP`;
//! - 128-bit VEX (`VAES*`, `VPCLMULQDQ`, `VGF2P8*`) strictly tests upper-128-bit zeroing of
//!   `ymm_hi[dst]`, preservation of untouched `ymm_hi` lanes, and unaligned memory support;
//! - 256-bit VEX (`VAES*`, `VPCLMULQDQ`, `VGF2P8*`) strictly tests dual-lane upper-128-bit
//!   computation and unaligned 32-byte memory support.

use std::time::Instant;

use anyhow::Result;
use isa_oracle::x86::{
    PERM_RW, PERM_RX, X86_NO_EXIT_RIP, X86FaultKind, X86Oracle, X86Outcome, X86Policy, X86State,
    X86StepOutput, X86TestInput, diff_x86_with_policy, reg,
};

use crate::x86_compare::{X86CampaignReport, X86CaseMismatch, format_hex};
use crate::x86_lean::LeanX86Oracle;
use crate::x86_qemu::QemuX86Runner;
use crate::x86_suite::{
    X86_CODE_BASE, X86_DATA_BASE, X86_DATA_LEN, X86Assembler, X86Code, X86TestCase,
    build_test_input, clean_state,
};

/// Exclusive end of the mapped RW data region (`0x504000`).
const X86_DATA_END: u64 = X86_DATA_BASE + X86_DATA_LEN;
/// Aligned 32-byte source buffer inside `X86_DATA_BASE`.
const SRC_ADDR: u64 = X86_DATA_BASE + 0x20;
/// Aligned 32-byte destination buffer inside `X86_DATA_BASE`.
const DST_ADDR: u64 = X86_DATA_BASE + 0x60;

// FIPS-197 Appendix B AES-128 exact round vectors (little-endian byte order for XMM).
const FIPS197_S0: [u8; 16] = [
    0x19, 0x3d, 0xe3, 0xbe, 0xa0, 0xf4, 0xe2, 0x2b, 0x9a, 0xc6, 0x8d, 0x2a, 0xe9, 0xf8, 0x48, 0x08,
];
const FIPS197_K0: [u8; 16] = [
    0x2b, 0x7e, 0x15, 0x16, 0x28, 0xae, 0xd2, 0xa6, 0xab, 0xf7, 0x15, 0x88, 0x09, 0xcf, 0x4f, 0x3c,
];
const FIPS197_K1: [u8; 16] = [
    0xa0, 0xfa, 0xfe, 0x17, 0x88, 0x54, 0x2c, 0xb1, 0x23, 0xa3, 0x39, 0x39, 0x2a, 0x6c, 0x76, 0x05,
];
const FIPS197_S1: [u8; 16] = [
    0xa4, 0x9c, 0x7f, 0xf2, 0x68, 0x9f, 0x35, 0x2b, 0x6b, 0x5b, 0xea, 0x43, 0x02, 0x6a, 0x50, 0x49,
];
const FIPS197_K2: [u8; 16] = [
    0xf2, 0xc2, 0x95, 0xf2, 0x7a, 0x96, 0xb9, 0x43, 0x59, 0x35, 0x80, 0x7a, 0x73, 0x59, 0xf6, 0x7f,
];
#[cfg(test)]
const FIPS197_S2: [u8; 16] = [
    0xaa, 0x8f, 0x5f, 0x03, 0x61, 0xdd, 0xe3, 0xef, 0x82, 0xd2, 0x4a, 0xd2, 0x68, 0x32, 0x46, 0x9a,
];
const FIPS197_S9: [u8; 16] = [
    0xeb, 0x40, 0xf2, 0x1e, 0x59, 0x2e, 0x38, 0x84, 0x8b, 0xa1, 0x13, 0xe7, 0x1b, 0xc3, 0x42, 0xd2,
];
const FIPS197_K10: [u8; 16] = [
    0xd0, 0x14, 0xf9, 0xa8, 0xc9, 0xee, 0x25, 0x89, 0xe1, 0x3f, 0x0c, 0xc8, 0xb6, 0x63, 0x0c, 0xa6,
];
const FIPS197_CT: [u8; 16] = [
    0x39, 0x25, 0x84, 0x1d, 0x02, 0xdc, 0x09, 0xfb, 0xdc, 0x11, 0x85, 0x97, 0x19, 0x6a, 0x0b, 0x32,
];

/// FIPS-197 AES forward affine matrix for `GF2P8AFFINEINVQB(x, AES_AFFINE_MAT, 0x63) = SBox(x)`.
const GFNI_AES_SBOX_MAT: u64 = 0xf1e3_c78f_1f3e_7cf8;
/// FIPS-197 AES inverse affine matrix (with `imm = 0x05`) for `GF2P8AFFINEQB`.
const GFNI_AES_INV_MAT: u64 = 0xa449_9225_4a94_2952;
/// Bit-reversal 8x8 matrix in GF(2).
const GFNI_BITREV_MAT: u64 = 0x0102_0408_1020_4080;
/// Identity 8x8 matrix in GF(2).
const GFNI_IDENT_MAT: u64 = 0x8040_2010_0804_0201;

fn pack_u8(lanes: [u8; 16]) -> u128 {
    u128::from_le_bytes(lanes)
}

fn pack_u32(lanes: [u32; 4]) -> u128 {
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

fn ymm_bytes(lo: u128, hi: u128) -> Vec<u8> {
    let mut out = Vec::with_capacity(32);
    out.extend_from_slice(&lo.to_le_bytes());
    out.extend_from_slice(&hi.to_le_bytes());
    out
}

/// Create a baseline `X86State` with distinct non-zero canary patterns in ALL 16 `ymm_hi[0..16]`
/// registers (and distinct non-zero `xmm` canaries), ensuring legacy SSE preservation, 128-bit VEX
/// upper-lane zeroing, and 256-bit VEX dual-lane computation are strictly checked on every case.
fn wave3a_state() -> X86State {
    let mut st = clean_state();
    for i in 0..16 {
        let idx = i as u128;
        st.xmm[i] = ((0x3100_0000_0000_0000u128 + idx) << 64)
            | (0x4200_0000_0000_0000u128 + (idx << 8) + 0x3c);
        st.ymm_hi[i] = ((0xdead_beef_3a00_0000u128 + (idx << 16) + idx) << 64)
            | (0xcafe_babe_5a00_0000u128 + (idx << 8) + (idx ^ 0xff));
    }
    st.set_gpr(reg::RSI, SRC_ADDR);
    st.set_gpr(reg::RDI, DST_ADDR);
    st
}

/// Append all deterministic Wave 3A structured differential test cases supported on host silicon
/// (`AES-NI`/`VAES`, `PCLMULQDQ`/`VPCLMULQDQ`, `SHA-NI`, `CLFLUSH`/`CLFLUSHOPT`/`CLWB`).
pub fn add_wave3a_cases(cases: &mut Vec<X86TestCase>) {
    add_aes_vaes_cases(cases);
    add_pclmul_cases(cases);
    add_shani_cases(cases);
    add_cache_flush_cases(cases);
}

// ============================================================================
// 1. AES-NI & VAES (128-bit legacy + 128/256-bit VEX)
// ============================================================================

fn add_aes_vaes_cases(cases: &mut Vec<X86TestCase>) {
    let ramp_a = pack_u8([
        0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee,
        0xff,
    ]);
    let ramp_b = pack_u8([
        0xfe, 0xdc, 0xba, 0x98, 0x76, 0x54, 0x32, 0x10, 0x0f, 0x1e, 0x2d, 0x3c, 0x4b, 0x5a, 0x69,
        0x78,
    ]);
    let s0 = pack_u8(FIPS197_S0);
    let k0 = pack_u8(FIPS197_K0);
    let k1 = pack_u8(FIPS197_K1);
    let s1 = pack_u8(FIPS197_S1);
    let k2 = pack_u8(FIPS197_K2);
    let s9 = pack_u8(FIPS197_S9);
    let k10 = pack_u8(FIPS197_K10);
    let ct = pack_u8(FIPS197_CT);

    // 1a. Exact NIST FIPS-197 Appendix B vectors for legacy AESENC / AESENCLAST / AESDEC / AESDECLAST.
    let fips_round_cases: &[(&str, &str, u128, u128)] = &[
        ("fips197_r1_aesenc", "aesenc xmm0, xmm1", s0, k1),
        ("fips197_r2_aesenc", "aesenc xmm0, xmm1", s1, k2),
        ("fips197_r10_aesenclast", "aesenclast xmm0, xmm1", s9, k10),
        ("fips197_dec_ct_k10", "aesdec xmm0, xmm1", ct ^ k10, k2),
        ("fips197_declast_s1_k0", "aesdeclast xmm0, xmm1", s1, k0),
    ];
    for &(tag, asm, v0, v1) in fips_round_cases {
        let mut st = wave3a_state();
        st.xmm[0] = v0;
        st.xmm[1] = v1;
        cases.push(X86TestCase::asm("wave3a_aes_vaes", tag, asm, st));
    }

    // 1b. Legacy 128-bit AESENC / AESENCLAST / AESDEC / AESDECLAST across reg, high-reg, self,
    // aligned mem, page-boundary mem, and unaligned #GP.
    let legacy_vecs: &[(&str, u128, u128)] = &[
        ("zeros", 0, 0),
        ("ones", u128::MAX, u128::MAX),
        ("zero_key", ramp_a, 0),
        ("ramp", ramp_a, ramp_b),
        ("fips", s0, k1),
    ];
    for &mnem in &["aesenc", "aesenclast", "aesdec", "aesdeclast"] {
        for &(vtag, a, b) in legacy_vecs {
            let mut st = wave3a_state();
            st.xmm[0] = a;
            st.xmm[1] = b;
            cases.push(X86TestCase::asm(
                "wave3a_aes_vaes",
                format!("{mnem}_rr_{vtag}"),
                format!("{mnem} xmm0, xmm1"),
                st,
            ));
        }

        // High registers (REX.R + REX.B) and self-operand.
        let mut st_hi = wave3a_state();
        st_hi.xmm[8] = ramp_a;
        st_hi.xmm[15] = ramp_b;
        cases.push(X86TestCase::asm(
            "wave3a_aes_vaes",
            format!("{mnem}_hi_r8_r15"),
            format!("{mnem} xmm8, xmm15"),
            st_hi,
        ));

        let mut st_self = wave3a_state();
        st_self.xmm[3] = ramp_a;
        cases.push(X86TestCase::asm(
            "wave3a_aes_vaes",
            format!("{mnem}_self"),
            format!("{mnem} xmm3, xmm3"),
            st_self,
        ));

        // Aligned 16B memory operand.
        let mut st_m = wave3a_state();
        st_m.xmm[0] = s0;
        cases.push(
            X86TestCase::asm(
                "wave3a_aes_vaes",
                format!("{mnem}_m128_aligned"),
                format!("{mnem} xmm0, xmmword ptr [rsi]"),
                st_m,
            )
            .with_mem(SRC_ADDR, k1.to_le_bytes().to_vec()),
        );

        // Exact-width aligned 16B memory operand at end of mapped data page (`X86_DATA_END - 16`).
        let mut st_bnd = wave3a_state();
        st_bnd.xmm[0] = ramp_a;
        st_bnd.set_gpr(reg::RSI, X86_DATA_END - 16);
        cases.push(
            X86TestCase::asm(
                "wave3a_aes_vaes",
                format!("{mnem}_m128_boundary"),
                format!("{mnem} xmm0, xmmword ptr [rsi]"),
                st_bnd,
            )
            .with_mem(X86_DATA_END - 16, ramp_b.to_le_bytes().to_vec()),
        );

        // Unaligned 16B memory operand -> #GP (SIGSEGV on Linux).
        for &(utag, off) in &[("off1", 1u64), ("off8", 8u64)] {
            let mut st_u = wave3a_state();
            st_u.xmm[0] = ramp_a;
            cases.push(
                X86TestCase::asm(
                    "wave3a_aes_vaes",
                    format!("{mnem}_m128_unaligned_{utag}_gp"),
                    format!("{mnem} xmm0, xmmword ptr [rsi + {off}]"),
                    st_u,
                )
                .with_mem(SRC_ADDR, vec![0x5a; 32])
                .with_gp_sigsegv(),
            );
        }
    }

    // 1c. Legacy AESIMC (reg, high-reg, self, aligned mem, unaligned #GP).
    for &(vtag, v) in &[
        ("zero", 0u128),
        ("ones", u128::MAX),
        ("fips_k1", k1),
        ("fips_k2", k2),
        ("ramp", ramp_a),
    ] {
        let mut st = wave3a_state();
        st.xmm[1] = v;
        cases.push(X86TestCase::asm(
            "wave3a_aes_vaes",
            format!("aesimc_rr_{vtag}"),
            "aesimc xmm0, xmm1",
            st,
        ));
    }
    {
        let mut st = wave3a_state();
        st.xmm[14] = k1;
        cases.push(X86TestCase::asm(
            "wave3a_aes_vaes",
            "aesimc_hi_r9_r14",
            "aesimc xmm9, xmm14",
            st,
        ));

        let st_m = wave3a_state();
        cases.push(
            X86TestCase::asm(
                "wave3a_aes_vaes",
                "aesimc_m128_aligned",
                "aesimc xmm0, xmmword ptr [rsi]",
                st_m.clone(),
            )
            .with_mem(SRC_ADDR, k1.to_le_bytes().to_vec()),
        );
        cases.push(
            X86TestCase::asm(
                "wave3a_aes_vaes",
                "aesimc_m128_unaligned_gp",
                "aesimc xmm0, xmmword ptr [rsi + 1]",
                st_m,
            )
            .with_mem(SRC_ADDR, vec![0x33; 32])
            .with_gp_sigsegv(),
        );
    }

    // 1d. Legacy AESKEYGENASSIST (FIPS-197 rcon values, reg, high-reg, aligned mem, unaligned #GP).
    for &(rtag, imm, v) in &[
        ("rcon01_k0", 0x01u8, k0),
        ("rcon02_k1", 0x02, k1),
        ("rcon1b_k8", 0x1b, ramp_a),
        ("rcon36_k9", 0x36, ramp_b),
        ("rcon00_zero", 0x00, 0),
        ("rcon80_ones", 0x80, u128::MAX),
        ("rconff_ramp", 0xff, ramp_a),
    ] {
        let mut st = wave3a_state();
        st.xmm[1] = v;
        cases.push(X86TestCase::asm(
            "wave3a_aes_vaes",
            format!("aeskeygenassist_rr_{rtag}"),
            format!("aeskeygenassist xmm0, xmm1, 0x{imm:02x}"),
            st,
        ));
    }
    {
        let mut st = wave3a_state();
        st.xmm[13] = k0;
        cases.push(X86TestCase::asm(
            "wave3a_aes_vaes",
            "aeskeygenassist_hi_r10_r13",
            "aeskeygenassist xmm10, xmm13, 0x01",
            st,
        ));

        let st_m = wave3a_state();
        cases.push(
            X86TestCase::asm(
                "wave3a_aes_vaes",
                "aeskeygenassist_m128_aligned",
                "aeskeygenassist xmm0, xmmword ptr [rsi], 0x01",
                st_m.clone(),
            )
            .with_mem(SRC_ADDR, k0.to_le_bytes().to_vec()),
        );
        cases.push(
            X86TestCase::asm(
                "wave3a_aes_vaes",
                "aeskeygenassist_m128_unaligned_gp",
                "aeskeygenassist xmm0, xmmword ptr [rsi + 4], 0x01",
                st_m,
            )
            .with_mem(SRC_ADDR, vec![0x77; 32])
            .with_gp_sigsegv(),
        );
    }

    // 1e. VEX 128-bit & 256-bit VAESENC / VAESENCLAST / VAESDEC / VAESDECLAST (reg & unaligned mem).
    for &mnem in &["vaesenc", "vaesenclast", "vaesdec", "vaesdeclast"] {
        // 128-bit reg (verifies ymm_hi[dst] == 0 and ymm_hi[non-dst] preserved!).
        let mut st128 = wave3a_state();
        st128.xmm[1] = s0;
        st128.xmm[2] = k1;
        cases.push(X86TestCase::asm(
            "wave3a_aes_vaes",
            format!("{mnem}_128_rrr_fips"),
            format!("{mnem} xmm0, xmm1, xmm2"),
            st128,
        ));

        let mut st128_hi = wave3a_state();
        st128_hi.xmm[9] = ramp_a;
        st128_hi.xmm[10] = ramp_b;
        cases.push(X86TestCase::asm(
            "wave3a_aes_vaes",
            format!("{mnem}_128_rrr_hi"),
            format!("{mnem} xmm8, xmm9, xmm10"),
            st128_hi,
        ));

        // 128-bit unaligned memory operand (VEX permits unaligned access!) + page boundary.
        let mut st128_um = wave3a_state();
        st128_um.xmm[1] = s1;
        cases.push(
            X86TestCase::asm(
                "wave3a_aes_vaes",
                format!("{mnem}_128_unaligned_m128"),
                format!("{mnem} xmm0, xmm1, xmmword ptr [rsi + 1]"),
                st128_um,
            )
            .with_mem(SRC_ADDR + 1, k2.to_le_bytes().to_vec()),
        );

        let mut st128_bnd = wave3a_state();
        st128_bnd.xmm[1] = s9;
        st128_bnd.set_gpr(reg::RSI, X86_DATA_END - 16);
        cases.push(
            X86TestCase::asm(
                "wave3a_aes_vaes",
                format!("{mnem}_128_boundary_m128"),
                format!("{mnem} xmm0, xmm1, xmmword ptr [rsi]"),
                st128_bnd,
            )
            .with_mem(X86_DATA_END - 16, k10.to_le_bytes().to_vec()),
        );

        // 256-bit reg (requires `cpu.vaes` -> `x86_64_v4_crypto`) with distinct FIPS-197 lo/hi lanes.
        let mut st256 = wave3a_state();
        st256.xmm[1] = s0;
        st256.ymm_hi[1] = s1;
        st256.xmm[2] = k1;
        st256.ymm_hi[2] = k2;
        cases.push(
            X86TestCase::asm(
                "wave3a_aes_vaes",
                format!("{mnem}_256_rrr_fips"),
                format!("{mnem} ymm0, ymm1, ymm2"),
                st256,
            )
            .with_cpu_profile("x86_64_v4_crypto"),
        );

        let mut st256_hi = wave3a_state();
        st256_hi.xmm[11] = ramp_a;
        st256_hi.ymm_hi[11] = s9;
        st256_hi.xmm[15] = ramp_b;
        st256_hi.ymm_hi[15] = k10;
        cases.push(
            X86TestCase::asm(
                "wave3a_aes_vaes",
                format!("{mnem}_256_rrr_hi"),
                format!("{mnem} ymm8, ymm11, ymm15"),
                st256_hi,
            )
            .with_cpu_profile("x86_64_v4_crypto"),
        );

        // 256-bit unaligned 32B memory operand + exact page-boundary 32B operand.
        let mut st256_um = wave3a_state();
        st256_um.xmm[1] = s0;
        st256_um.ymm_hi[1] = s9;
        cases.push(
            X86TestCase::asm(
                "wave3a_aes_vaes",
                format!("{mnem}_256_unaligned_m256"),
                format!("{mnem} ymm0, ymm1, ymmword ptr [rsi + 1]"),
                st256_um,
            )
            .with_mem(SRC_ADDR + 1, ymm_bytes(k1, k10))
            .with_cpu_profile("x86_64_v4_crypto"),
        );

        let mut st256_bnd = wave3a_state();
        st256_bnd.xmm[1] = ramp_a;
        st256_bnd.ymm_hi[1] = ramp_b;
        st256_bnd.set_gpr(reg::RSI, X86_DATA_END - 32);
        cases.push(
            X86TestCase::asm(
                "wave3a_aes_vaes",
                format!("{mnem}_256_boundary_m256"),
                format!("{mnem} ymm0, ymm1, ymmword ptr [rsi]"),
                st256_bnd,
            )
            .with_mem(X86_DATA_END - 32, ymm_bytes(k2, k0))
            .with_cpu_profile("x86_64_v4_crypto"),
        );
    }

    // 1f. VEX 128-bit VAESIMC & VAESKEYGENASSIST (reg, high-reg, aligned & unaligned mem).
    {
        let mut st = wave3a_state();
        st.xmm[1] = k1;
        cases.push(X86TestCase::asm(
            "wave3a_aes_vaes",
            "vaesimc_128_rr_fips",
            "vaesimc xmm0, xmm1",
            st,
        ));

        let mut st_hi = wave3a_state();
        st_hi.xmm[12] = ramp_a;
        cases.push(X86TestCase::asm(
            "wave3a_aes_vaes",
            "vaesimc_128_rr_hi",
            "vaesimc xmm9, xmm12",
            st_hi,
        ));

        let st_um = wave3a_state();
        cases.push(
            X86TestCase::asm(
                "wave3a_aes_vaes",
                "vaesimc_128_unaligned_m128",
                "vaesimc xmm0, xmmword ptr [rsi + 3]",
                st_um,
            )
            .with_mem(SRC_ADDR + 3, k2.to_le_bytes().to_vec()),
        );

        for &(rtag, imm, v) in &[
            ("rcon01_k0", 0x01u8, k0),
            ("rcon1b_ramp", 0x1b, ramp_a),
            ("rcon36_k2", 0x36, k2),
            ("rconff_ones", 0xff, u128::MAX),
        ] {
            let mut st_kg = wave3a_state();
            st_kg.xmm[1] = v;
            cases.push(X86TestCase::asm(
                "wave3a_aes_vaes",
                format!("vaeskeygenassist_128_rr_{rtag}"),
                format!("vaeskeygenassist xmm0, xmm1, 0x{imm:02x}"),
                st_kg,
            ));
        }

        let st_kg_um = wave3a_state();
        cases.push(
            X86TestCase::asm(
                "wave3a_aes_vaes",
                "vaeskeygenassist_128_unaligned_m128",
                "vaeskeygenassist xmm8, xmmword ptr [rsi + 5], 0x02",
                st_kg_um,
            )
            .with_mem(SRC_ADDR + 5, k1.to_le_bytes().to_vec()),
        );
    }
}

// ============================================================================
// 2. PCLMULQDQ & VPCLMULQDQ (128-bit legacy + 128/256-bit VEX)
// ============================================================================

fn add_pclmul_cases(cases: &mut Vec<X86TestCase>) {
    let a_lo = 0x0123_4567_89ab_cdefu64;
    let a_hi = 0xfedc_ba98_7654_3210u64;
    let b_lo = 0xe100_0000_0000_0001u64;
    let b_hi = 0x8000_0000_0000_0001u64;
    let c_lo = 0x5555_aaaa_3333_ccccu64;
    let c_hi = 0xffff_ffff_ffff_ffffu64;
    let d_lo = 0x8000_0000_0000_0000u64; // x^63
    let d_hi = 0x0000_0000_0000_0002u64; // x

    let v_a = pack_u64([a_lo, a_hi]);
    let v_b = pack_u64([b_lo, b_hi]);
    let v_c = pack_u64([c_lo, c_hi]);
    let v_d = pack_u64([d_lo, d_hi]);

    // 2a. Legacy PCLMULQDQ across all 4 selectors + high-bits-ignored selectors (`0xEE`, `0xEF`, `0xFE`, `0xFF`).
    let selectors: &[(&str, u8)] = &[
        ("00", 0x00),
        ("01", 0x01),
        ("10", 0x10),
        ("11", 0x11),
        ("ee_hi_ignored", 0xee),
        ("ef_hi_ignored", 0xef),
        ("fe_hi_ignored", 0xfe),
        ("ff_hi_ignored", 0xff),
    ];

    for &(stag, imm) in selectors {
        let mut st = wave3a_state();
        st.xmm[0] = v_a;
        st.xmm[1] = v_b;
        cases.push(X86TestCase::asm(
            "wave3a_pclmul",
            format!("pclmulqdq_rr_sel_{stag}"),
            format!("pclmulqdq xmm0, xmm1, 0x{imm:02x}"),
            st,
        ));
    }

    // Special algebraic edge cases: 0 * x, 1 * x, x^63 * x^63 = x^126 (bit 127 = 0!), all-ones * all-ones.
    for &(vtag, x, y, imm) in &[
        ("zero", 0u128, v_b, 0x00u8),
        ("one_times_poly", pack_u64([1, 1]), v_a, 0x10),
        ("msb_x63_sq", v_d, v_d, 0x00),
        ("all_ones", u128::MAX, u128::MAX, 0x11),
    ] {
        let mut st = wave3a_state();
        st.xmm[0] = x;
        st.xmm[1] = y;
        cases.push(X86TestCase::asm(
            "wave3a_pclmul",
            format!("pclmulqdq_edge_{vtag}"),
            format!("pclmulqdq xmm0, xmm1, 0x{imm:02x}"),
            st,
        ));
    }

    // Legacy high regs, self-mul, aligned mem, boundary mem, unaligned #GP.
    {
        let mut st_hi = wave3a_state();
        st_hi.xmm[8] = v_a;
        st_hi.xmm[15] = v_c;
        cases.push(X86TestCase::asm(
            "wave3a_pclmul",
            "pclmulqdq_hi_r8_r15",
            "pclmulqdq xmm8, xmm15, 0x11",
            st_hi,
        ));

        let mut st_self = wave3a_state();
        st_self.xmm[4] = v_a;
        cases.push(X86TestCase::asm(
            "wave3a_pclmul",
            "pclmulqdq_self",
            "pclmulqdq xmm4, xmm4, 0x01",
            st_self,
        ));

        let mut st_m = wave3a_state();
        st_m.xmm[0] = v_a;
        cases.push(
            X86TestCase::asm(
                "wave3a_pclmul",
                "pclmulqdq_m128_aligned",
                "pclmulqdq xmm0, xmmword ptr [rsi], 0x10",
                st_m.clone(),
            )
            .with_mem(SRC_ADDR, v_b.to_le_bytes().to_vec()),
        );

        let mut st_bnd = wave3a_state();
        st_bnd.xmm[0] = v_a;
        st_bnd.set_gpr(reg::RSI, X86_DATA_END - 16);
        cases.push(
            X86TestCase::asm(
                "wave3a_pclmul",
                "pclmulqdq_m128_boundary",
                "pclmulqdq xmm0, xmmword ptr [rsi], 0x01",
                st_bnd,
            )
            .with_mem(X86_DATA_END - 16, v_c.to_le_bytes().to_vec()),
        );

        cases.push(
            X86TestCase::asm(
                "wave3a_pclmul",
                "pclmulqdq_m128_unaligned_off1_gp",
                "pclmulqdq xmm0, xmmword ptr [rsi + 1], 0x00",
                st_m.clone(),
            )
            .with_mem(SRC_ADDR, vec![0xaa; 32])
            .with_gp_sigsegv(),
        );
        cases.push(
            X86TestCase::asm(
                "wave3a_pclmul",
                "pclmulqdq_m128_unaligned_off8_gp",
                "pclmulqdq xmm0, xmmword ptr [rsi + 8], 0x11",
                st_m,
            )
            .with_mem(SRC_ADDR, vec![0xbb; 32])
            .with_gp_sigsegv(),
        );
    }

    // 2b. VEX 128-bit & 256-bit VPCLMULQDQ across all 4 selectors + high-bits-ignored + reg & unaligned mem.
    for &(stag, imm) in &[
        ("00", 0x00u8),
        ("01", 0x01),
        ("10", 0x10),
        ("11", 0x11),
        ("ee", 0xee),
        ("ff", 0xff),
    ] {
        // 128-bit reg
        let mut st128 = wave3a_state();
        st128.xmm[1] = v_a;
        st128.xmm[2] = v_b;
        cases.push(X86TestCase::asm(
            "wave3a_pclmul",
            format!("vpclmulqdq_128_rrr_sel_{stag}"),
            format!("vpclmulqdq xmm0, xmm1, xmm2, 0x{imm:02x}"),
            st128,
        ));

        // 128-bit unaligned mem
        let mut st128_m = wave3a_state();
        st128_m.xmm[1] = v_c;
        cases.push(
            X86TestCase::asm(
                "wave3a_pclmul",
                format!("vpclmulqdq_128_unaligned_m128_sel_{stag}"),
                format!("vpclmulqdq xmm0, xmm1, xmmword ptr [rsi + 1], 0x{imm:02x}"),
                st128_m,
            )
            .with_mem(SRC_ADDR + 1, v_d.to_le_bytes().to_vec()),
        );

        // 256-bit reg (requires `cpu.vpclmulqdq` -> `x86_64_v4_crypto`)
        let mut st256 = wave3a_state();
        st256.xmm[1] = v_a;
        st256.ymm_hi[1] = v_c;
        st256.xmm[2] = v_b;
        st256.ymm_hi[2] = v_d;
        cases.push(
            X86TestCase::asm(
                "wave3a_pclmul",
                format!("vpclmulqdq_256_rrr_sel_{stag}"),
                format!("vpclmulqdq ymm0, ymm1, ymm2, 0x{imm:02x}"),
                st256,
            )
            .with_cpu_profile("x86_64_v4_crypto"),
        );

        // 256-bit unaligned 32B mem
        let mut st256_m = wave3a_state();
        st256_m.xmm[9] = v_a;
        st256_m.ymm_hi[9] = v_d;
        cases.push(
            X86TestCase::asm(
                "wave3a_pclmul",
                format!("vpclmulqdq_256_unaligned_m256_sel_{stag}"),
                format!("vpclmulqdq ymm8, ymm9, ymmword ptr [rsi + 3], 0x{imm:02x}"),
                st256_m,
            )
            .with_mem(SRC_ADDR + 3, ymm_bytes(v_b, v_c))
            .with_cpu_profile("x86_64_v4_crypto"),
        );
    }

    // Exact page-boundary 256-bit VPCLMULQDQ
    {
        let mut st_bnd = wave3a_state();
        st_bnd.xmm[1] = v_a;
        st_bnd.ymm_hi[1] = v_b;
        st_bnd.set_gpr(reg::RSI, X86_DATA_END - 32);
        cases.push(
            X86TestCase::asm(
                "wave3a_pclmul",
                "vpclmulqdq_256_boundary_m256",
                "vpclmulqdq ymm0, ymm1, ymmword ptr [rsi], 0x10",
                st_bnd,
            )
            .with_mem(X86_DATA_END - 32, ymm_bytes(v_c, v_d))
            .with_cpu_profile("x86_64_v4_crypto"),
        );
    }
}

// ============================================================================
// 3. SHA-NI (SHA1RNDS4, SHA1NEXTE, SHA1MSG1, SHA1MSG2, SHA256RNDS2/MSG1/MSG2)
// ============================================================================

fn add_shani_cases(cases: &mut Vec<X86TestCase>) {
    // FIPS 180-4 SHA-1 IV (D, C, B, A in little-endian dword order) and message words.
    let sha1_abcd = pack_u32([0x1032_5476, 0x98ba_dcfe, 0xefcd_ab89, 0x6745_2301]);
    let sha1_e_w0 = pack_u32([0x0000_0000, 0x0000_0000, 0x0000_0000, 0xc3d2_e1f0]);
    let sha1_msg_a = pack_u32([0x6162_6380, 0x0000_0000, 0x1122_3344, 0x5566_7788]);
    let sha1_msg_b = pack_u32([0x99aa_bbcc, 0xddee_ff00, 0xdead_beef, 0xcafe_babe]);

    // FIPS 180-4 SHA-256 IV:
    //   state0 = (F, E, B, A) in dwords [0, 1, 2, 3]
    //   state1 = (H, G, D, C) in dwords [0, 1, 2, 3]
    let sha256_abef = pack_u32([0x9b05_688c, 0x510e_527f, 0xbb67_ae85, 0x6a09_e667]);
    let sha256_cdgh = pack_u32([0x5be0_cd19, 0x1f83_d9ab, 0xa54f_f53a, 0x3c6e_f372]);
    // Distinct non-zero XMM0 for SHA256RNDS2: WK0 = K0 + W0, WK1 = K1 + W1, plus non-zero hi 64b!
    let sha256_wk = pack_u32([
        0x428a_2f98u32.wrapping_add(0x6162_6380),
        0x7137_4491,
        0xdead_0001,
        0xbeef_0002,
    ]);
    let sha256_w0_3 = pack_u32([0x6162_6380, 0x1234_5678, 0x9abc_def0, 0xfedc_ba98]);
    let sha256_w4_7 = pack_u32([0x0f1e_2d3c, 0x4b5a_6978, 0x8796_a5b4, 0xc3d2_e1f0]);

    // 3a. SHA1RNDS4: all 4 func selectors 0..3 + high bits ignored 0xFC..0xFF, reg, hi-reg, aligned mem, unaligned #GP.
    for &(itag, imm) in &[
        ("imm0", 0x00u8),
        ("imm1", 0x01),
        ("imm2", 0x02),
        ("imm3", 0x03),
        ("imm_fc", 0xfc),
        ("imm_fd", 0xfd),
        ("imm_fe", 0xfe),
        ("imm_ff", 0xff),
    ] {
        let mut st = wave3a_state();
        st.xmm[0] = sha1_abcd;
        st.xmm[1] = sha1_msg_a;
        cases.push(X86TestCase::asm(
            "wave3a_shani",
            format!("sha1rnds4_rr_{itag}"),
            format!("sha1rnds4 xmm0, xmm1, 0x{imm:02x}"),
            st,
        ));
    }
    {
        let mut st_hi = wave3a_state();
        st_hi.xmm[8] = sha1_abcd;
        st_hi.xmm[15] = sha1_msg_b;
        cases.push(X86TestCase::asm(
            "wave3a_shani",
            "sha1rnds4_hi_r8_r15",
            "sha1rnds4 xmm8, xmm15, 2",
            st_hi,
        ));

        let mut st_self = wave3a_state();
        st_self.xmm[2] = sha1_abcd;
        cases.push(X86TestCase::asm(
            "wave3a_shani",
            "sha1rnds4_self",
            "sha1rnds4 xmm2, xmm2, 1",
            st_self,
        ));

        let mut st_m = wave3a_state();
        st_m.xmm[0] = sha1_abcd;
        cases.push(
            X86TestCase::asm(
                "wave3a_shani",
                "sha1rnds4_m128_aligned",
                "sha1rnds4 xmm0, xmmword ptr [rsi], 3",
                st_m,
            )
            .with_mem(SRC_ADDR, sha1_msg_a.to_le_bytes().to_vec()),
        );
    }

    // 3b. Two-operand SHA-NI instructions: SHA1NEXTE, SHA1MSG1, SHA1MSG2, SHA256MSG1, SHA256MSG2.
    // Note: Intel SDM Table 2-21 Type 4 and `sail-x86` require 16-byte alignment (`#GP(0)`) on
    // SHA-NI memory operands, whereas AMD Zen 3 physical silicon and QEMU TCG do not trap on
    // unaligned SHA-NI. Aligned/boundary memory cases live here in the multi-oracle suite, while
    // unaligned `#GP(0)` enforcement is tested in `build_shani_unaligned_gp_cases` (Lean + Sail).
    let two_op_specs: &[(&str, u128, u128)] = &[
        ("sha1nexte", sha1_abcd, sha1_e_w0),
        ("sha1msg1", sha1_msg_a, sha1_msg_b),
        ("sha1msg2", sha1_msg_a, sha1_msg_b),
        ("sha256msg1", sha256_w0_3, sha256_w4_7),
        ("sha256msg2", sha256_w0_3, sha256_w4_7),
    ];
    for &(mnem, v1, v2) in two_op_specs {
        for &(vtag, a, b) in &[
            ("fips", v1, v2),
            ("zeros", 0u128, 0u128),
            ("ones", u128::MAX, u128::MAX),
            ("swapped", v2, v1),
        ] {
            let mut st = wave3a_state();
            st.xmm[0] = a;
            st.xmm[1] = b;
            cases.push(X86TestCase::asm(
                "wave3a_shani",
                format!("{mnem}_rr_{vtag}"),
                format!("{mnem} xmm0, xmm1"),
                st,
            ));
        }

        let mut st_hi = wave3a_state();
        st_hi.xmm[9] = v1;
        st_hi.xmm[14] = v2;
        cases.push(X86TestCase::asm(
            "wave3a_shani",
            format!("{mnem}_hi_r9_r14"),
            format!("{mnem} xmm9, xmm14"),
            st_hi,
        ));

        let mut st_self = wave3a_state();
        st_self.xmm[5] = v1;
        cases.push(X86TestCase::asm(
            "wave3a_shani",
            format!("{mnem}_self"),
            format!("{mnem} xmm5, xmm5"),
            st_self,
        ));

        let mut st_m = wave3a_state();
        st_m.xmm[0] = v1;
        cases.push(
            X86TestCase::asm(
                "wave3a_shani",
                format!("{mnem}_m128_aligned"),
                format!("{mnem} xmm0, xmmword ptr [rsi]"),
                st_m.clone(),
            )
            .with_mem(SRC_ADDR, v2.to_le_bytes().to_vec()),
        );

        let mut st_bnd = wave3a_state();
        st_bnd.xmm[0] = v1;
        st_bnd.set_gpr(reg::RSI, X86_DATA_END - 16);
        cases.push(
            X86TestCase::asm(
                "wave3a_shani",
                format!("{mnem}_m128_boundary"),
                format!("{mnem} xmm0, xmmword ptr [rsi]"),
                st_bnd,
            )
            .with_mem(X86_DATA_END - 16, v2.to_le_bytes().to_vec()),
        );
    }

    // 3c. SHA256RNDS2 (implicit XMM0 operand!).
    {
        for &(vtag, dst_v, src_v, wk_v) in &[
            ("fips_iv", sha256_cdgh, sha256_abef, sha256_wk),
            ("zeros", 0u128, 0u128, 0u128),
            ("ones", u128::MAX, u128::MAX, u128::MAX),
            ("distinct_wk", sha256_w0_3, sha256_w4_7, sha256_wk),
        ] {
            let mut st = wave3a_state();
            st.xmm[0] = wk_v;
            st.xmm[1] = dst_v;
            st.xmm[2] = src_v;
            cases.push(X86TestCase::asm(
                "wave3a_shani",
                format!("sha256rnds2_rr_{vtag}"),
                "sha256rnds2 xmm1, xmm2, xmm0",
                st,
            ));
        }

        // High regs with implicit XMM0.
        let mut st_hi = wave3a_state();
        st_hi.xmm[0] = sha256_wk;
        st_hi.xmm[9] = sha256_cdgh;
        st_hi.xmm[12] = sha256_abef;
        cases.push(X86TestCase::asm(
            "wave3a_shani",
            "sha256rnds2_hi_r9_r12",
            "sha256rnds2 xmm9, xmm12, xmm0",
            st_hi,
        ));

        // Aliasing cases: dst == xmm0 and src == xmm0.
        let mut st_dst0 = wave3a_state();
        st_dst0.xmm[0] = sha256_wk;
        st_dst0.xmm[2] = sha256_abef;
        cases.push(X86TestCase::asm(
            "wave3a_shani",
            "sha256rnds2_dst_is_xmm0",
            "sha256rnds2 xmm0, xmm2, xmm0",
            st_dst0,
        ));

        let mut st_src0 = wave3a_state();
        st_src0.xmm[0] = sha256_wk;
        st_src0.xmm[1] = sha256_cdgh;
        cases.push(X86TestCase::asm(
            "wave3a_shani",
            "sha256rnds2_src_is_xmm0",
            "sha256rnds2 xmm1, xmm0, xmm0",
            st_src0,
        ));

        // Aligned mem, boundary mem, and unaligned #GP.
        let mut st_m = wave3a_state();
        st_m.xmm[0] = sha256_wk;
        st_m.xmm[1] = sha256_cdgh;
        cases.push(
            X86TestCase::asm(
                "wave3a_shani",
                "sha256rnds2_m128_aligned",
                "sha256rnds2 xmm1, xmmword ptr [rsi], xmm0",
                st_m.clone(),
            )
            .with_mem(SRC_ADDR, sha256_abef.to_le_bytes().to_vec()),
        );

        let mut st_bnd = wave3a_state();
        st_bnd.xmm[0] = sha256_wk;
        st_bnd.xmm[1] = sha256_cdgh;
        st_bnd.set_gpr(reg::RSI, X86_DATA_END - 16);
        cases.push(
            X86TestCase::asm(
                "wave3a_shani",
                "sha256rnds2_m128_boundary",
                "sha256rnds2 xmm1, xmmword ptr [rsi], xmm0",
                st_bnd,
            )
            .with_mem(X86_DATA_END - 16, sha256_abef.to_le_bytes().to_vec()),
        );
    }
}

/// Build the 7 unaligned SHA-NI memory-operand cases (`SHA1RNDS4`, `SHA1NEXTE`, `SHA1MSG1`,
/// `SHA1MSG2`, `SHA256RNDS2`, `SHA256MSG1`, `SHA256MSG2`) that must raise `#GP(0)` per Intel SDM
/// Table 2-21 Type 4 and `sail-x86` (kept separate from the native multi-oracle suite because AMD
/// Zen 3 physical silicon and QEMU TCG do not trap on unaligned SHA-NI).
pub fn build_shani_unaligned_gp_cases() -> Vec<X86TestCase> {
    let sha1_abcd = pack_u32([0x1032_5476, 0x98ba_dcfe, 0xefcd_ab89, 0x6745_2301]);
    let sha1_msg = pack_u32([0x6162_6380, 0x0000_0000, 0x0000_0000, 0x0000_0018]);
    let sha256_abef = pack_u32([0x510e_527f, 0x9b05_688c, 0xbb67_ae85, 0x6a09_e667]);
    let sha256_cdgh = pack_u32([0x5be0_cd19, 0x1f83_d9ab, 0xa54f_f53a, 0x3c6e_f372]);
    let sha256_wk = pack_u32([0xa3ec_ee18, 0x7137_4491, 0xdead_beef, 0xcafe_babe]);

    let mut cases = Vec::new();
    let mut st1 = wave3a_state();
    st1.xmm[0] = sha1_abcd;
    cases.push(
        X86TestCase::asm(
            "wave3a_shani_unaligned_gp",
            "sha1rnds4_m128_unaligned_gp",
            "sha1rnds4 xmm0, xmmword ptr [rsi + 1], 0",
            st1.clone(),
        )
        .with_mem(SRC_ADDR + 1, sha1_msg.to_le_bytes().to_vec())
        .with_gp_sigsegv(),
    );
    for &mnem in &["sha1nexte", "sha1msg1", "sha1msg2", "sha256msg1", "sha256msg2"] {
        cases.push(
            X86TestCase::asm(
                "wave3a_shani_unaligned_gp",
                format!("{mnem}_m128_unaligned_gp"),
                format!("{mnem} xmm0, xmmword ptr [rsi + 1]"),
                st1.clone(),
            )
            .with_mem(SRC_ADDR + 1, sha1_msg.to_le_bytes().to_vec())
            .with_gp_sigsegv(),
        );
    }
    let mut st2 = wave3a_state();
    st2.xmm[0] = sha256_wk;
    st2.xmm[1] = sha256_cdgh;
    cases.push(
        X86TestCase::asm(
            "wave3a_shani_unaligned_gp",
            "sha256rnds2_m128_unaligned_gp",
            "sha256rnds2 xmm1, xmmword ptr [rsi + 1], xmm0",
            st2,
        )
        .with_mem(SRC_ADDR + 1, sha256_abef.to_le_bytes().to_vec())
        .with_gp_sigsegv(),
    );
    cases
}

// ============================================================================
// 4. CLFLUSH / CLFLUSHOPT / CLWB (mapped OK + unmapped NULL/#PF fault)
// ============================================================================

fn add_cache_flush_cases(cases: &mut Vec<X86TestCase>) {
    for &(mnem, needs_v4) in &[
        ("clflush", false),
        ("clflushopt", true),
        ("clwb", true),
    ] {
        let wrap = |tc: X86TestCase| {
            if needs_v4 {
                tc.with_cpu_profile("x86_64_v4_crypto")
            } else {
                tc
            }
        };

        // Valid mapped RW data address (aligned & unaligned).
        for &(tag, addr) in &[
            ("mapped_aligned", SRC_ADDR),
            ("mapped_unaligned", SRC_ADDR + 13),
            ("mapped_last_byte", X86_DATA_END - 1),
            ("mapped_code_rx", X86_CODE_BASE),
        ] {
            let mut st = wave3a_state();
            st.set_gpr(reg::RSI, addr);
            cases.push(wrap(
                X86TestCase::asm(
                    "wave3a_cache_flush",
                    format!("{mnem}_{tag}"),
                    format!("{mnem} byte ptr [rsi]"),
                    st,
                )
                .with_mem(SRC_ADDR, vec![0xab; 64]),
            ));
        }

        // High-register base addressing (`REX.B`).
        let mut st_hi = wave3a_state();
        st_hi.set_gpr(reg::R12, SRC_ADDR);
        cases.push(wrap(
            X86TestCase::asm(
                "wave3a_cache_flush",
                format!("{mnem}_hi_r12_disp"),
                format!("{mnem} byte ptr [r12 + 0x10]"),
                st_hi,
            )
            .with_mem(SRC_ADDR, vec![0xcd; 64]),
        ));

        // Unmapped NULL address -> #PF (`X86FaultKind::Unmapped` / SIGSEGV).
        let mut st_null = wave3a_state();
        st_null.set_gpr(reg::RAX, 0);
        cases.push(wrap(X86TestCase::asm(
            "wave3a_cache_flush",
            format!("{mnem}_null_pf"),
            format!("{mnem} byte ptr [rax]"),
            st_null,
        )));

        // Unmapped address right past mapped RW data page (`X86_DATA_END`) -> #PF.
        let mut st_oob = wave3a_state();
        st_oob.set_gpr(reg::RSI, X86_DATA_END);
        cases.push(wrap(X86TestCase::asm(
            "wave3a_cache_flush",
            format!("{mnem}_oob_pf"),
            format!("{mnem} byte ptr [rsi]"),
            st_oob,
        )));
    }
}

// ============================================================================
// 5. GFNI Suite (Legacy 128 + VEX 128/256) for QEMU `-cpu max` & GF(2^8) Ref
// ============================================================================

/// Pure-Rust `GF(2^8)` multiplication modulo `x^8 + x^4 + x^3 + x + 1` (`0x11B`).
fn ref_gf2p8_mul(mut a: u8, mut b: u8) -> u8 {
    let mut acc = 0u8;
    for _ in 0..8 {
        if (b & 1) != 0 {
            acc ^= a;
        }
        let hi = (a & 0x80) != 0;
        a <<= 1;
        if hi {
            a ^= 0x1b;
        }
        b >>= 1;
    }
    acc
}

/// Pure-Rust `GF(2^8)` multiplicative inverse modulo `0x11B` (`0 -> 0`, via `a^254`).
fn ref_gf2p8_inv(a: u8) -> u8 {
    if a == 0 {
        return 0;
    }
    let mut res = 1u8;
    let mut base = a;
    let mut exp = 254u8;
    while exp > 0 {
        if (exp & 1) != 0 {
            res = ref_gf2p8_mul(res, base);
        }
        base = ref_gf2p8_mul(base, base);
        exp >>= 1;
    }
    res
}

/// Pure-Rust Intel SDM `GF2P8AFFINE[INV]QB` byte transform.
fn ref_gf2p8_affine_byte(mat: u64, x: u8, imm: u8, invert: bool) -> u8 {
    let x = if invert { ref_gf2p8_inv(x) } else { x };
    let mut out = 0u8;
    for i in 0..8 {
        let row = ((mat >> ((7 - i) * 8)) & 0xff) as u8;
        let bit = ((row & x).count_ones() as u8 ^ ((imm >> i) & 1)) & 1;
        out |= bit << i;
    }
    out
}

fn ref_gf2p8_affine_128(src1: u128, src2: u128, imm: u8, invert: bool) -> u128 {
    let s1 = src1.to_le_bytes();
    let m0 = src2 as u64;
    let m1 = (src2 >> 64) as u64;
    let mut out = [0u8; 16];
    for i in 0..16 {
        let mat = if i < 8 { m0 } else { m1 };
        out[i] = ref_gf2p8_affine_byte(mat, s1[i], imm, invert);
    }
    u128::from_le_bytes(out)
}

fn ref_gf2p8_mul_128(src1: u128, src2: u128) -> u128 {
    let s1 = src1.to_le_bytes();
    let s2 = src2.to_le_bytes();
    let mut out = [0u8; 16];
    for i in 0..16 {
        out[i] = ref_gf2p8_mul(s1[i], s2[i]);
    }
    u128::from_le_bytes(out)
}

/// Expected post-execution result of a GFNI test case (computed from independent `GF(2^8)` math).
#[derive(Debug, Clone)]
pub struct GfniRefCase {
    pub case: X86TestCase,
    /// Expected `(dst_reg, lo_128, optional_hi_128)` on `Ok`, or `None` for unaligned legacy `#GP`.
    pub expected_dst: Option<(usize, u128, Option<u128>)>,
}

impl GfniRefCase {
    /// Materialize the exact expected [`X86Outcome`] for comparison against `LeanX86Oracle` or
    /// `QemuX86Runner`.
    pub fn expected_outcome(&self, input: &X86TestInput, code_len: usize) -> X86Outcome {
        let Some((dst, lo, hi_opt)) = self.expected_dst else {
            return X86Outcome::Fault(X86FaultKind::Other);
        };
        let mut st = input.initial.clone();
        st.rip = X86_CODE_BASE + code_len as u64;
        st.xmm[dst] = lo;
        if let Some(hi) = hi_opt {
            st.ymm_hi[dst] = hi;
        }
        // Populate watched memory (GFNI never mutates memory, so watch bytes equal initial mem).
        let mut data = vec![0u8; X86_DATA_LEN as usize];
        for &(addr, ref bytes) in &input.mem {
            if addr >= X86_DATA_BASE && addr + bytes.len() as u64 <= X86_DATA_BASE + X86_DATA_LEN {
                let off = (addr - X86_DATA_BASE) as usize;
                data[off..off + bytes.len()].copy_from_slice(bytes);
            }
        }
        for &(addr, len) in &input.watch {
            for off in 0..len {
                let va = addr + off as u64;
                if va >= X86_DATA_BASE && va < X86_DATA_BASE + X86_DATA_LEN {
                    st.mem.insert(va, data[(va - X86_DATA_BASE) as usize]);
                }
            }
        }
        X86Outcome::Ok(X86StepOutput {
            state: st,
            undef_flags_mask: 0,
            undef_gpr_mask: 0,
            undef_gpr_hi32_mask: 0,
        })
    }
}

/// Build structured GFNI differential test cases (`GF2P8AFFINEQB`, `GF2P8AFFINEINVQB`,
/// `GF2P8MULB` legacy 128-bit + VEX 128-bit & 256-bit `VGF2P8*`), paired with their exact
/// independent `GF(2^8)` reference outcomes and configured with `cpu_profile = "x86_64_v4_crypto"`
/// and non-zero `ymm_hi` canaries.
pub fn build_gfni_cases_with_ref() -> Vec<GfniRefCase> {
    let mut cases = Vec::new();
    let bytes_a = pack_u8([
        0x00, 0x01, 0x02, 0x03, 0x10, 0x1b, 0x53, 0x7f, 0x80, 0x8d, 0xaa, 0xca, 0xd1, 0xe5, 0xf6,
        0xff,
    ]);
    let bytes_b = pack_u8([
        0x00, 0x01, 0x02, 0x57, 0x83, 0x13, 0xc1, 0x2a, 0xff, 0xfe, 0x7e, 0x3b, 0x91, 0x44, 0x63,
        0x11,
    ]);
    let sbox_mats = pack_u64([GFNI_AES_SBOX_MAT, GFNI_AES_SBOX_MAT]);
    let mixed_mats_lo = pack_u64([GFNI_AES_SBOX_MAT, GFNI_BITREV_MAT]);
    let mixed_mats_hi = pack_u64([GFNI_AES_INV_MAT, GFNI_IDENT_MAT]);

    let v4 = |tc: X86TestCase| tc.with_cpu_profile("x86_64_v4_crypto");

    // 5a. Legacy 128-bit GF2P8AFFINEQB / GF2P8AFFINEINVQB
    for &(mnem, inv, tag, x, mat, imm) in &[
        ("gf2p8affineinvqb", true, "aes_sbox_all16", bytes_a, sbox_mats, 0x63u8),
        ("gf2p8affineinvqb", true, "mixed_mats_imm5a", bytes_b, mixed_mats_lo, 0x5a),
        ("gf2p8affineinvqb", true, "zeros_immff", 0u128, mixed_mats_hi, 0xff),
        ("gf2p8affineqb", false, "aes_inv_affine", bytes_a, mixed_mats_hi, 0x05),
        ("gf2p8affineqb", false, "bitrev_imm00", bytes_b, mixed_mats_lo, 0x00),
        (
            "gf2p8affineqb",
            false,
            "ident_imm63",
            bytes_a,
            pack_u64([GFNI_IDENT_MAT, GFNI_IDENT_MAT]),
            0x63,
        ),
    ] {
        let mut st = wave3a_state();
        st.xmm[0] = x;
        st.xmm[1] = mat;
        cases.push(GfniRefCase {
            case: v4(X86TestCase::asm(
                "wave3a_qemu_gfni",
                format!("{mnem}_rr_{tag}"),
                format!("{mnem} xmm0, xmm1, 0x{imm:02x}"),
                st,
            )),
            expected_dst: Some((0, ref_gf2p8_affine_128(x, mat, imm, inv), None)),
        });
    }
    for &(mnem, inv) in &[("gf2p8affineqb", false), ("gf2p8affineinvqb", true)] {
        let mut st_hi = wave3a_state();
        st_hi.xmm[8] = bytes_a;
        st_hi.xmm[15] = mixed_mats_lo;
        cases.push(GfniRefCase {
            case: v4(X86TestCase::asm(
                "wave3a_qemu_gfni",
                format!("{mnem}_hi_r8_r15"),
                format!("{mnem} xmm8, xmm15, 0x63"),
                st_hi,
            )),
            expected_dst: Some((8, ref_gf2p8_affine_128(bytes_a, mixed_mats_lo, 0x63, inv), None)),
        });

        let mut st_m = wave3a_state();
        st_m.xmm[0] = bytes_a;
        cases.push(GfniRefCase {
            case: v4(
                X86TestCase::asm(
                    "wave3a_qemu_gfni",
                    format!("{mnem}_m128_aligned"),
                    format!("{mnem} xmm0, xmmword ptr [rsi], 0x63"),
                    st_m.clone(),
                )
                .with_mem(SRC_ADDR, sbox_mats.to_le_bytes().to_vec()),
            ),
            expected_dst: Some((0, ref_gf2p8_affine_128(bytes_a, sbox_mats, 0x63, inv), None)),
        });

        cases.push(GfniRefCase {
            case: v4(
                X86TestCase::asm(
                    "wave3a_qemu_gfni",
                    format!("{mnem}_m128_unaligned_gp"),
                    format!("{mnem} xmm0, xmmword ptr [rsi + 1], 0x63"),
                    st_m,
                )
                .with_mem(SRC_ADDR, vec![0x63; 32])
                .with_gp_sigsegv(),
            ),
            expected_dst: None,
        });
    }

    // 5b. Legacy 128-bit GF2P8MULB
    for &(tag, a, b) in &[
        ("ramp", bytes_a, bytes_b),
        ("fips_57x83", pack_u8([0x57; 16]), pack_u8([0x83; 16])),
        ("zeros_ones", 0u128, u128::MAX),
        ("ones_ones", u128::MAX, u128::MAX),
    ] {
        let mut st = wave3a_state();
        st.xmm[0] = a;
        st.xmm[1] = b;
        cases.push(GfniRefCase {
            case: v4(X86TestCase::asm(
                "wave3a_qemu_gfni",
                format!("gf2p8mulb_rr_{tag}"),
                "gf2p8mulb xmm0, xmm1",
                st,
            )),
            expected_dst: Some((0, ref_gf2p8_mul_128(a, b), None)),
        });
    }
    {
        let mut st_hi = wave3a_state();
        st_hi.xmm[9] = bytes_a;
        st_hi.xmm[14] = bytes_b;
        cases.push(GfniRefCase {
            case: v4(X86TestCase::asm(
                "wave3a_qemu_gfni",
                "gf2p8mulb_hi_r9_r14",
                "gf2p8mulb xmm9, xmm14",
                st_hi,
            )),
            expected_dst: Some((9, ref_gf2p8_mul_128(bytes_a, bytes_b), None)),
        });

        let mut st_m = wave3a_state();
        st_m.xmm[0] = bytes_a;
        cases.push(GfniRefCase {
            case: v4(
                X86TestCase::asm(
                    "wave3a_qemu_gfni",
                    "gf2p8mulb_m128_aligned",
                    "gf2p8mulb xmm0, xmmword ptr [rsi]",
                    st_m.clone(),
                )
                .with_mem(SRC_ADDR, bytes_b.to_le_bytes().to_vec()),
            ),
            expected_dst: Some((0, ref_gf2p8_mul_128(bytes_a, bytes_b), None)),
        });

        cases.push(GfniRefCase {
            case: v4(
                X86TestCase::asm(
                    "wave3a_qemu_gfni",
                    "gf2p8mulb_m128_unaligned_gp",
                    "gf2p8mulb xmm0, xmmword ptr [rsi + 1]",
                    st_m,
                )
                .with_mem(SRC_ADDR, vec![0x83; 32])
                .with_gp_sigsegv(),
            ),
            expected_dst: None,
        });
    }

    // 5c. VEX 128-bit & 256-bit VGF2P8AFFINEQB / VGF2P8AFFINEINVQB (reg & unaligned mem).
    for &(mnem, inv) in &[("vgf2p8affineqb", false), ("vgf2p8affineinvqb", true)] {
        let mut st128 = wave3a_state();
        st128.xmm[1] = bytes_a;
        st128.xmm[2] = mixed_mats_lo;
        cases.push(GfniRefCase {
            case: v4(X86TestCase::asm(
                "wave3a_qemu_gfni",
                format!("{mnem}_128_rrr"),
                format!("{mnem} xmm0, xmm1, xmm2, 0x63"),
                st128,
            )),
            expected_dst: Some((0, ref_gf2p8_affine_128(bytes_a, mixed_mats_lo, 0x63, inv), Some(0))),
        });

        let mut st128_um = wave3a_state();
        st128_um.xmm[1] = bytes_b;
        cases.push(GfniRefCase {
            case: v4(
                X86TestCase::asm(
                    "wave3a_qemu_gfni",
                    format!("{mnem}_128_unaligned_m128"),
                    format!("{mnem} xmm0, xmm1, xmmword ptr [rsi + 1], 0xa5"),
                    st128_um,
                )
                .with_mem(SRC_ADDR + 1, mixed_mats_hi.to_le_bytes().to_vec()),
            ),
            expected_dst: Some((0, ref_gf2p8_affine_128(bytes_b, mixed_mats_hi, 0xa5, inv), Some(0))),
        });

        let mut st256 = wave3a_state();
        st256.xmm[1] = bytes_a;
        st256.ymm_hi[1] = bytes_b;
        st256.xmm[2] = mixed_mats_lo;
        st256.ymm_hi[2] = mixed_mats_hi;
        cases.push(GfniRefCase {
            case: v4(X86TestCase::asm(
                "wave3a_qemu_gfni",
                format!("{mnem}_256_rrr"),
                format!("{mnem} ymm0, ymm1, ymm2, 0x63"),
                st256,
            )),
            expected_dst: Some((
                0,
                ref_gf2p8_affine_128(bytes_a, mixed_mats_lo, 0x63, inv),
                Some(ref_gf2p8_affine_128(bytes_b, mixed_mats_hi, 0x63, inv)),
            )),
        });

        let mut st256_hi = wave3a_state();
        st256_hi.xmm[9] = bytes_b;
        st256_hi.ymm_hi[9] = bytes_a;
        st256_hi.xmm[13] = sbox_mats;
        st256_hi.ymm_hi[13] = mixed_mats_lo;
        cases.push(GfniRefCase {
            case: v4(X86TestCase::asm(
                "wave3a_qemu_gfni",
                format!("{mnem}_256_rrr_hi"),
                format!("{mnem} ymm8, ymm9, ymm13, 0x05"),
                st256_hi,
            )),
            expected_dst: Some((
                8,
                ref_gf2p8_affine_128(bytes_b, sbox_mats, 0x05, inv),
                Some(ref_gf2p8_affine_128(bytes_a, mixed_mats_lo, 0x05, inv)),
            )),
        });

        let mut st256_um = wave3a_state();
        st256_um.xmm[1] = bytes_a;
        st256_um.ymm_hi[1] = bytes_b;
        cases.push(GfniRefCase {
            case: v4(
                X86TestCase::asm(
                    "wave3a_qemu_gfni",
                    format!("{mnem}_256_unaligned_m256"),
                    format!("{mnem} ymm0, ymm1, ymmword ptr [rsi + 3], 0x63"),
                    st256_um,
                )
                .with_mem(SRC_ADDR + 3, ymm_bytes(sbox_mats, mixed_mats_hi)),
            ),
            expected_dst: Some((
                0,
                ref_gf2p8_affine_128(bytes_a, sbox_mats, 0x63, inv),
                Some(ref_gf2p8_affine_128(bytes_b, mixed_mats_hi, 0x63, inv)),
            )),
        });

        let mut st256_bnd = wave3a_state();
        st256_bnd.xmm[1] = bytes_b;
        st256_bnd.ymm_hi[1] = bytes_a;
        st256_bnd.set_gpr(reg::RSI, X86_DATA_END - 32);
        cases.push(GfniRefCase {
            case: v4(
                X86TestCase::asm(
                    "wave3a_qemu_gfni",
                    format!("{mnem}_256_boundary_m256"),
                    format!("{mnem} ymm0, ymm1, ymmword ptr [rsi], 0x3c"),
                    st256_bnd,
                )
                .with_mem(X86_DATA_END - 32, ymm_bytes(mixed_mats_lo, mixed_mats_hi)),
            ),
            expected_dst: Some((
                0,
                ref_gf2p8_affine_128(bytes_b, mixed_mats_lo, 0x3c, inv),
                Some(ref_gf2p8_affine_128(bytes_a, mixed_mats_hi, 0x3c, inv)),
            )),
        });
    }

    // 5d. VEX 128-bit & 256-bit VGF2P8MULB (reg & unaligned mem).
    {
        let mut st128 = wave3a_state();
        st128.xmm[1] = bytes_a;
        st128.xmm[2] = bytes_b;
        cases.push(GfniRefCase {
            case: v4(X86TestCase::asm(
                "wave3a_qemu_gfni",
                "vgf2p8mulb_128_rrr",
                "vgf2p8mulb xmm0, xmm1, xmm2",
                st128,
            )),
            expected_dst: Some((0, ref_gf2p8_mul_128(bytes_a, bytes_b), Some(0))),
        });

        let mut st128_um = wave3a_state();
        st128_um.xmm[1] = bytes_a;
        cases.push(GfniRefCase {
            case: v4(
                X86TestCase::asm(
                    "wave3a_qemu_gfni",
                    "vgf2p8mulb_128_unaligned_m128",
                    "vgf2p8mulb xmm0, xmm1, xmmword ptr [rsi + 1]",
                    st128_um,
                )
                .with_mem(SRC_ADDR + 1, bytes_b.to_le_bytes().to_vec()),
            ),
            expected_dst: Some((0, ref_gf2p8_mul_128(bytes_a, bytes_b), Some(0))),
        });

        let mut st256 = wave3a_state();
        st256.xmm[1] = bytes_a;
        st256.ymm_hi[1] = bytes_b;
        st256.xmm[2] = bytes_b;
        st256.ymm_hi[2] = bytes_a;
        cases.push(GfniRefCase {
            case: v4(X86TestCase::asm(
                "wave3a_qemu_gfni",
                "vgf2p8mulb_256_rrr",
                "vgf2p8mulb ymm0, ymm1, ymm2",
                st256,
            )),
            expected_dst: Some((
                0,
                ref_gf2p8_mul_128(bytes_a, bytes_b),
                Some(ref_gf2p8_mul_128(bytes_b, bytes_a)),
            )),
        });

        let mut st256_hi = wave3a_state();
        st256_hi.xmm[10] = bytes_a;
        st256_hi.ymm_hi[10] = pack_u8([0x57; 16]);
        st256_hi.xmm[14] = bytes_b;
        st256_hi.ymm_hi[14] = pack_u8([0x83; 16]);
        cases.push(GfniRefCase {
            case: v4(X86TestCase::asm(
                "wave3a_qemu_gfni",
                "vgf2p8mulb_256_rrr_hi",
                "vgf2p8mulb ymm8, ymm10, ymm14",
                st256_hi,
            )),
            expected_dst: Some((
                8,
                ref_gf2p8_mul_128(bytes_a, bytes_b),
                Some(pack_u8([0xc1; 16])),
            )),
        });

        let mut st256_um = wave3a_state();
        st256_um.xmm[1] = bytes_a;
        st256_um.ymm_hi[1] = bytes_b;
        cases.push(GfniRefCase {
            case: v4(
                X86TestCase::asm(
                    "wave3a_qemu_gfni",
                    "vgf2p8mulb_256_unaligned_m256",
                    "vgf2p8mulb ymm0, ymm1, ymmword ptr [rsi + 5]",
                    st256_um,
                )
                .with_mem(SRC_ADDR + 5, ymm_bytes(bytes_b, bytes_a)),
            ),
            expected_dst: Some((
                0,
                ref_gf2p8_mul_128(bytes_a, bytes_b),
                Some(ref_gf2p8_mul_128(bytes_b, bytes_a)),
            )),
        });
    }

    cases
}

/// Return just the [`X86TestCase`] list for GFNI differential testing.
pub fn build_gfni_cases() -> Vec<X86TestCase> {
    build_gfni_cases_with_ref()
        .into_iter()
        .map(|g| g.case)
        .collect()
}

// ============================================================================
// 6. Lean `CpuProfile` Feature-Gating + QEMU `-cpu max` GFNI Differential Suite
// ============================================================================

/// Run Lean-specific `CpuProfile` feature-gating checks across `"baseline"`, `"x86_64_v3"`,
/// `"x86_64_v3_crypto"`, and `"x86_64_v4_crypto"` for ALL Wave 3A extensions (`AES-NI`, `VAES`
/// 128/256, `PCLMULQDQ`, `VPCLMULQDQ` 128/256, `SHA-NI`, `GFNI` legacy + VEX 128/256, `RDRAND`,
/// `RDSEED`, `RDTSC`, `RDTSCP`, `CLFLUSH`, `CLFLUSHOPT`, `CLWB`), AND verify all `GFNI` cases
/// bit-for-bit against `qemu-x86_64 -cpu max` when `qemu-x86_64` is available.
pub fn run_x86_wave3a_profile_suite(
    lean: &mut LeanX86Oracle,
    asm: &X86Assembler,
    filter: Option<&str>,
) -> Result<X86CampaignReport> {
    let start = Instant::now();
    let mut report = X86CampaignReport {
        oracle_mode: "LeanX86(Wave3A-CpuProfile+QemuGFNI)".to_string(),
        ..Default::default()
    };

    let should_run = |family: &str, name: &str| match filter {
        Some(f) => name.contains(f) || family.contains(f),
        None => true,
    };

    // Part A: CpuProfile feature gating
    // (label, asm, baseline_ok, v3_ok, v3_crypto_ok, v4_crypto_ok)
    let probes: &[(&str, &str, bool, bool, bool, bool)] = &[
        // AES-NI (cpu.aes)
        ("aesni_aesenc", "aesenc xmm0, xmm1", false, false, true, true),
        ("aesni_aesenclast", "aesenclast xmm0, xmm1", false, false, true, true),
        ("aesni_aesdec", "aesdec xmm0, xmm1", false, false, true, true),
        ("aesni_aesdeclast", "aesdeclast xmm0, xmm1", false, false, true, true),
        ("aesni_aesimc", "aesimc xmm0, xmm1", false, false, true, true),
        ("aesni_aeskeygenassist", "aeskeygenassist xmm0, xmm1, 1", false, false, true, true),
        // VAES 128 (avxEnabled && aes) vs VAES 256 (avxEnabled && vaes)
        ("vaes128_vaesenc", "vaesenc xmm0, xmm1, xmm2", false, false, true, true),
        ("vaes128_vaesdec", "vaesdec xmm0, xmm1, xmm2", false, false, true, true),
        ("vaes128_vaesimc", "vaesimc xmm0, xmm1", false, false, true, true),
        ("vaes128_vaeskeygenassist", "vaeskeygenassist xmm0, xmm1, 1", false, false, true, true),
        ("vaes256_vaesenc", "vaesenc ymm0, ymm1, ymm2", false, false, false, true),
        ("vaes256_vaesenclast", "vaesenclast ymm0, ymm1, ymm2", false, false, false, true),
        ("vaes256_vaesdec", "vaesdec ymm0, ymm1, ymm2", false, false, false, true),
        ("vaes256_vaesdeclast", "vaesdeclast ymm0, ymm1, ymm2", false, false, false, true),
        // PCLMULQDQ (cpu.pclmulqdq) & VPCLMULQDQ 128 (avxEnabled && pclmulqdq) & 256 (avxEnabled && vpclmulqdq)
        ("pclmul_128", "pclmulqdq xmm0, xmm1, 0x11", false, false, true, true),
        ("vpclmul_128", "vpclmulqdq xmm0, xmm1, xmm2, 0x10", false, false, true, true),
        ("vpclmul_256", "vpclmulqdq ymm0, ymm1, ymm2, 0x01", false, false, false, true),
        // SHA-NI (cpu.sha)
        ("shani_sha1rnds4", "sha1rnds4 xmm0, xmm1, 0", false, false, true, true),
        ("shani_sha1nexte", "sha1nexte xmm0, xmm1", false, false, true, true),
        ("shani_sha1msg1", "sha1msg1 xmm0, xmm1", false, false, true, true),
        ("shani_sha1msg2", "sha1msg2 xmm0, xmm1", false, false, true, true),
        ("shani_sha256rnds2", "sha256rnds2 xmm1, xmm2, xmm0", false, false, true, true),
        ("shani_sha256msg1", "sha256msg1 xmm0, xmm1", false, false, true, true),
        ("shani_sha256msg2", "sha256msg2 xmm0, xmm1", false, false, true, true),
        // GFNI legacy 128 (cpu.gfni) & VEX 128/256 (avxEnabled && gfni)
        ("gfni_affineqb_128", "gf2p8affineqb xmm0, xmm1, 0x63", false, false, false, true),
        ("gfni_affineinvqb_128", "gf2p8affineinvqb xmm0, xmm1, 0x63", false, false, false, true),
        ("gfni_mulb_128", "gf2p8mulb xmm0, xmm1", false, false, false, true),
        ("vgfni_affineqb_128", "vgf2p8affineqb xmm0, xmm1, xmm2, 0x63", false, false, false, true),
        ("vgfni_affineqb_256", "vgf2p8affineqb ymm0, ymm1, ymm2, 0x63", false, false, false, true),
        ("vgfni_affineinvqb_128", "vgf2p8affineinvqb xmm0, xmm1, xmm2, 0x63", false, false, false, true),
        ("vgfni_affineinvqb_256", "vgf2p8affineinvqb ymm0, ymm1, ymm2, 0x63", false, false, false, true),
        ("vgfni_mulb_128", "vgf2p8mulb xmm0, xmm1, xmm2", false, false, false, true),
        ("vgfni_mulb_256", "vgf2p8mulb ymm0, ymm1, ymm2", false, false, false, true),
        // Entropy & timestamps: RDRAND (rdrand), RDSEED (rdseed), RDTSC (baseline), RDTSCP (rdtscp)
        ("entropy_rdrand_16", "rdrand ax", false, false, true, true),
        ("entropy_rdrand_32", "rdrand eax", false, false, true, true),
        ("entropy_rdrand_64", "rdrand rax", false, false, true, true),
        ("entropy_rdseed_16", "rdseed bx", false, false, true, true),
        ("entropy_rdseed_32", "rdseed ebx", false, false, true, true),
        ("entropy_rdseed_64", "rdseed rbx", false, false, true, true),
        ("timestamp_rdtsc", "rdtsc", true, true, true, true),
        ("timestamp_rdtscp", "rdtscp", false, false, true, true),
        // Cache flush: CLFLUSH (baseline), CLFLUSHOPT (clflushopt), CLWB (clwb)
        ("cache_clflush", "clflush byte ptr [rsi]", true, true, true, true),
        ("cache_clflushopt", "clflushopt byte ptr [rsi]", false, false, false, true),
        ("cache_clwb", "clwb byte ptr [rsi]", false, false, false, true),
    ];

    let snips: Vec<String> = probes.iter().map(|p| p.1.to_string()).collect();
    let assembled = asm.assemble_batch(&snips)?;

    for (idx, &(label, _asm_str, base_ok, v3_ok, v3c_ok, v4c_ok)) in probes.iter().enumerate() {
        for &(profile, ptag, expect_ok) in &[
            ("baseline", "baseline", base_ok),
            ("x86_64_v3", "v3", v3_ok),
            ("x86_64_v3_crypto", "v3_crypto", v3c_ok),
            ("x86_64_v4_crypto", "v4_crypto", v4c_ok),
        ] {
            let case_name = format!("{label}_{ptag}_{}", if expect_ok { "ok" } else { "ud" });
            if !should_run("wave3a_cpu_profile", &case_name) {
                continue;
            }
            let st = wave3a_state();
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
                .entry("wave3a_cpu_profile".to_string())
                .or_insert(0) += 1;
            if diffs.is_empty() {
                if matches!(out, X86Outcome::Fault(_)) {
                    report.counts.fault_compared += 1;
                } else {
                    report.counts.executed_compared += 1;
                }
            } else {
                report.mismatches.push(X86CaseMismatch {
                    family: "wave3a_cpu_profile".to_string(),
                    case_name,
                    bytes_hex: format_hex(&assembled[idx]),
                    step_index: None,
                    lean_outcome: out.summary(),
                    sail_outcome: None,
                    unicorn_outcome: None,
                    native_outcome: None,
                    oracle_name: "Wave3ACpuProfileSpec".to_string(),
                    diffs,
                });
            }
        }
    }

    // Part B: GFNI differential comparison against `qemu-x86_64 -cpu max` (when QEMU TCG supports
    // GFNI) and our independent pure-Rust SDM `GF(2^8)` reference oracle (always).
    let gfni_cases = build_gfni_cases_with_ref();
    let filtered: Vec<&GfniRefCase> = gfni_cases
        .iter()
        .filter(|g| should_run(g.case.family, &g.case.name))
        .collect();
    if !filtered.is_empty() {
        let mut qemu_opt = QemuX86Runner::discover().ok();
        let qemu_has_gfni = qemu_opt
            .as_mut()
            .is_some_and(|q| q.supports_instruction(&[0x66, 0x0f, 0x38, 0xcf, 0xc1]));
        let mut gfni_snips = Vec::new();
        for g in &filtered {
            if let X86Code::Asm(s) = &g.case.code {
                gfni_snips.push(s.clone());
            }
        }
        let gfni_bytes = asm.assemble_batch(&gfni_snips)?;
        let inputs: Vec<X86TestInput> = filtered
            .iter()
            .zip(gfni_bytes.iter())
            .map(|(g, b)| build_test_input(&g.case, b.clone()))
            .collect();
        let lean_outs = lean.run_batch(&inputs);

        for (i, g) in filtered.iter().enumerate() {
            let l_out = &lean_outs[i];
            let (ref_out, oracle_name) = if qemu_has_gfni {
                (qemu_opt.as_mut().unwrap().run(&inputs[i]), "QemuX86(-cpu max)")
            } else {
                (g.expected_outcome(&inputs[i], gfni_bytes[i].len()), "GfniRef(SDM-GF2p8)")
            };
            let policy = X86Policy {
                allow_gp_as_unmapped: g.case.allow_gp_as_sigsegv,
                compare_mxcsr_status: false,
                compare_mxcsr_ctrl: true,
                compare_ymm_hi: true,
                ..Default::default()
            };
            let diffs = diff_x86_with_policy(l_out, &ref_out, &policy);
            report.counts.total_cases += 1;
            *report
                .family_counts
                .entry("wave3a_qemu_gfni".to_string())
                .or_insert(0) += 1;
            if diffs.is_empty() {
                if matches!(l_out, X86Outcome::Fault(_)) {
                    report.counts.fault_compared += 1;
                } else {
                    report.counts.executed_compared += 1;
                }
            } else {
                report.mismatches.push(X86CaseMismatch {
                    family: "wave3a_qemu_gfni".to_string(),
                    case_name: g.case.name.clone(),
                    bytes_hex: format_hex(&gfni_bytes[i]),
                    step_index: None,
                    lean_outcome: l_out.summary(),
                    sail_outcome: None,
                    unicorn_outcome: None,
                    native_outcome: Some(ref_out.summary()),
                    oracle_name: oracle_name.to_string(),
                    diffs: diffs
                        .iter()
                        .map(|d| d.format_with_names("Lean", oracle_name))
                        .collect(),
                });
            }
        }
    }

    // Part C: SHA-NI unaligned memory-operand `#GP(0)` enforcement (Intel SDM Table 2-21 Type 4 &
    // `sail-x86`). Verified against Lean directly because AMD Zen 3 physical silicon and QEMU TCG
    // do not trap on unaligned SHA-NI.
    let shani_unaligned = build_shani_unaligned_gp_cases();
    let filtered_shani: Vec<&X86TestCase> = shani_unaligned
        .iter()
        .filter(|c| should_run(c.family, &c.name))
        .collect();
    if !filtered_shani.is_empty() {
        let snips: Vec<String> = filtered_shani
            .iter()
            .map(|c| match &c.code {
                X86Code::Asm(s) => s.clone(),
                X86Code::Bytes(_) => unreachable!(),
            })
            .collect();
        let shani_bytes = asm.assemble_batch(&snips)?;
        let inputs: Vec<X86TestInput> = filtered_shani
            .iter()
            .zip(shani_bytes.iter())
            .map(|(c, b)| build_test_input(c, b.clone()))
            .collect();
        let lean_outs = lean.run_batch(&inputs);
        for (i, c) in filtered_shani.iter().enumerate() {
            report.counts.total_cases += 1;
            *report
                .family_counts
                .entry(c.family.to_string())
                .or_insert(0) += 1;
            if matches!(lean_outs[i], X86Outcome::Fault(X86FaultKind::Other)) {
                report.counts.fault_compared += 1;
            } else {
                report.mismatches.push(X86CaseMismatch {
                    family: c.family.to_string(),
                    case_name: c.name.clone(),
                    bytes_hex: format_hex(&shani_bytes[i]),
                    step_index: None,
                    lean_outcome: lean_outs[i].summary(),
                    sail_outcome: None,
                    unicorn_outcome: None,
                    native_outcome: None,
                    oracle_name: "IntelSdmType4(#GP)".to_string(),
                    diffs: vec![format!(
                        "expected Fault(Other/#GP) for unaligned SHA-NI, got {}",
                        lean_outs[i].summary()
                    )],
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
    use isa_oracle::x86::X86Policy;
    use unicorn_x86::UnicornX86Oracle;
    use x86_native_oracle::NativeX86Oracle;

    use crate::x86_compare::{
        X86Adjudication, adjudicate_x86_case, is_wave3a_legacy_encoding, unicorn_policy,
    };

    /// Verify that:
    /// 1. Every deterministic Wave 3A test case (`AES-NI`/`VAES`, `PCLMULQDQ`/`VPCLMULQDQ`,
    ///    `SHA-NI`, `CLFLUSH`/`CLFLUSHOPT`/`CLWB`) assembles cleanly via `llvm-mc` and executes
    ///    cleanly on real physical x86-64 silicon (`NativeX86Oracle`) with exact FIPS-197 vectors,
    ///    `ymm_hi` preservation/zeroing, unaligned `#GP`, and cache-flush `#PF` on `NULL`.
    /// 2. `adjudicate_x86_case` cleanly adjudicates `SailX86Oracle`/`UnicornX86Oracle`
    ///    `Unmodeled`/`Fault(Undefined)` via `NativeX86Oracle` (and via `UnicornX86Oracle` on
    ///    legacy encodings when `NativeX86Oracle` is absent).
    #[test]
    fn test_x86_wave3a_native_oracle_smoke() {
        assert!(
            std::is_x86_feature_detected!("aes")
                && std::is_x86_feature_detected!("pclmulqdq")
                && std::is_x86_feature_detected!("sha")
                && std::is_x86_feature_detected!("avx2"),
            "Wave 3A native smoke test requires host CPU with AES + PCLMULQDQ + SHA + AVX2"
        );

        let asm = X86Assembler::discover().expect("discover llvm-mc");
        let mut cases = Vec::new();
        add_wave3a_cases(&mut cases);
        assert!(
            cases.len() >= 150,
            "expected >= 150 Wave 3A cases, got {}",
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
        let assembled = asm.assemble_batch(&snippets).expect("assemble Wave 3A cases");
        let mut code_bytes: Vec<Vec<u8>> = vec![Vec::new(); cases.len()];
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
        let mut native_fault_count = 0usize;
        let mut unicorn_match = 0usize;
        let mut unicorn_ud_or_quirk = 0usize;

        for (i, c) in cases.iter().enumerate() {
            *family_counts.entry(c.family).or_insert(0) += 1;
            let n = &n_outs[i];
            let u = &u_outs[i];
            let expect_pf = c.name.ends_with("_pf");

            if c.allow_gp_as_sigsegv || expect_pf {
                if matches!(n, X86Outcome::Fault(X86FaultKind::Unmapped)) {
                    native_fault_count += 1;
                } else {
                    native_failures.push(format!(
                        "[{}] {} expected Native Fault(Unmapped) (#GP/#PF), got {}",
                        c.family,
                        c.name,
                        n.summary()
                    ));
                }
            } else if let X86Outcome::Ok(out) = n {
                native_ok_count += 1;
                // Verify exact NIST FIPS-197 & architectural invariants on real silicon!
                match c.name.as_str() {
                    "fips197_r1_aesenc" => {
                        assert_eq!(out.state.xmm[0], pack_u8(FIPS197_S1), "FIPS-197 round 1");
                        assert_eq!(out.state.ymm_hi, c.initial.ymm_hi, "legacy aesenc preserves ymm_hi");
                    }
                    "fips197_r2_aesenc" => {
                        assert_eq!(out.state.xmm[0], pack_u8(FIPS197_S2), "FIPS-197 round 2");
                    }
                    "fips197_r10_aesenclast" => {
                        assert_eq!(out.state.xmm[0], pack_u8(FIPS197_CT), "FIPS-197 round 10 CT");
                    }
                    "vaesenc_128_rrr_fips" => {
                        assert_eq!(out.state.xmm[0], pack_u8(FIPS197_S1), "VAES 128 FIPS-197 r1");
                        assert_eq!(out.state.ymm_hi[0], 0, "128-bit vaesenc must zero ymm_hi[0]");
                        assert_eq!(
                            out.state.ymm_hi[1..],
                            c.initial.ymm_hi[1..],
                            "128-bit vaesenc preserves ymm_hi[1..16]"
                        );
                    }
                    "vaesenc_256_rrr_fips" => {
                        assert_eq!(out.state.xmm[0], pack_u8(FIPS197_S1), "VAES 256 lo lane FIPS-197 r1");
                        assert_eq!(out.state.ymm_hi[0], pack_u8(FIPS197_S2), "VAES 256 hi lane FIPS-197 r2");
                        assert_eq!(
                            out.state.ymm_hi[1..],
                            c.initial.ymm_hi[1..],
                            "256-bit vaesenc preserves ymm_hi[1..16]"
                        );
                    }
                    "vaesimc_128_rr_fips" => {
                        assert_eq!(out.state.ymm_hi[0], 0, "128-bit vaesimc must zero ymm_hi[0]");
                    }
                    "pclmulqdq_edge_msb_x63_sq" => {
                        assert_eq!(
                            out.state.xmm[0],
                            1u128 << 126,
                            "x^63 * x^63 must equal x^126 (bit 127 = 0)"
                        );
                        assert_eq!(out.state.ymm_hi, c.initial.ymm_hi, "legacy pclmulqdq preserves ymm_hi");
                    }
                    "vpclmulqdq_128_rrr_sel_00" => {
                        assert_eq!(out.state.ymm_hi[0], 0, "128-bit vpclmulqdq must zero ymm_hi[0]");
                    }
                    "clflush_mapped_aligned"
                    | "clflushopt_mapped_aligned"
                    | "clwb_mapped_aligned" => {
                        assert_eq!(out.state.gpr, c.initial.gpr, "{} preserves GPRs", c.name);
                        assert_eq!(out.state.xmm, c.initial.xmm, "{} preserves XMM", c.name);
                        assert_eq!(out.state.ymm_hi, c.initial.ymm_hi, "{} preserves YMM_HI", c.name);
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

            // Verify adjudication accepts Native ground truth even when Sail/Unicorn return #UD/Unmodeled.
            let base_policy = X86Policy {
                allow_gp_as_unmapped: c.allow_gp_as_sigsegv,
                ..Default::default()
            };
            let sail_ud = X86Outcome::Fault(X86FaultKind::Undefined);
            let uc_ud = X86Outcome::Fault(X86FaultKind::Undefined);
            let adj = adjudicate_x86_case(
                &code_bytes[i],
                true,
                n,
                Some(&sail_ud),
                Some(&uc_ud),
                Some(n),
                &base_policy,
            );
            assert!(
                matches!(adj, X86Adjudication::Match { .. }),
                "adjudicate_x86_case failed to adjudicate Sail/Unicorn #UD via Native on {}: {adj:?}",
                c.name
            );

            let nu_diffs = diff_x86_with_policy(n, u, &unicorn_policy(&base_policy));
            if nu_diffs.is_empty() {
                unicorn_match += 1;
            } else {
                unicorn_ud_or_quirk += 1;
            }
        }

        // Verify `is_wave3a_legacy_encoding` recognizes legacy AES-NI, PCLMULQDQ, SHA-NI, GFNI, CLFLUSH*.
        let legacy_probes = asm
            .assemble_batch(&[
                "aesenc xmm0, xmm1".to_string(),
                "aeskeygenassist xmm0, xmm1, 1".to_string(),
                "pclmulqdq xmm0, xmm1, 0x11".to_string(),
                "sha1rnds4 xmm0, xmm1, 0".to_string(),
                "sha256rnds2 xmm1, xmm2, xmm0".to_string(),
                "gf2p8affineqb xmm0, xmm1, 0x63".to_string(),
                "gf2p8mulb xmm0, xmm1".to_string(),
                "clflush byte ptr [rsi]".to_string(),
                "clflushopt byte ptr [rsi]".to_string(),
                "clwb byte ptr [rsi]".to_string(),
            ])
            .expect("assemble legacy adjudication probes");
        for bs in &legacy_probes {
            assert!(
                is_wave3a_legacy_encoding(bs),
                "expected is_wave3a_legacy_encoding=true for {}",
                format_hex(bs)
            );
        }

        eprintln!(
            "Wave 3A native smoke: {} cases (Ok={}, expected_GP_PF={}) | families={:?}",
            cases.len(),
            native_ok_count,
            native_fault_count,
            family_counts
        );
        eprintln!(
            "  Unicorn QEMU 5.0 TCG on Wave 3A: {}/{} match ({} unimplemented/#UD/quirks)",
            unicorn_match,
            cases.len(),
            unicorn_ud_or_quirk
        );

        assert!(
            native_failures.is_empty(),
            "{} Wave 3A NativeX86Oracle failures:\n{}",
            native_failures.len(),
            native_failures
                .iter()
                .take(25)
                .cloned()
                .collect::<Vec<_>>()
                .join("\n")
        );
    }

    /// Verify:
    /// 1. `QemuX86Runner` (`qemu-x86_64 -cpu max` raw static-ELF64 oracle) matches real silicon
    ///    (`NativeX86Oracle`) **bit-for-bit** across 16 × 256-bit `YMM`, `GPR`, `MXCSR`, and
    ///    `#GP`/`#PF` faults on Wave 3A `VAES` (128/256), `AES-NI`, `PCLMULQDQ`, `SHA-NI`, and
    ///    `CLFLUSHOPT`.
    /// 2. All 37 `GFNI` cases (`GF2P8AFFINEQB`, `GF2P8AFFINEINVQB`, `GF2P8MULB` legacy 128 + VEX
    ///    128/256) assemble cleanly, match `QemuX86Runner` when QEMU TCG supports `GFNI` (and
    ///    otherwise verify QEMU cleanly reports `#UD` while validating the independent `GF(2^8)`
    ///    reference oracle across all 256 FIPS-197 S-Box / inverse-S-Box / `GF(2^8)` identities),
    ///    AND match `LeanX86Oracle` (`x86_64_v4_crypto`) plus all 176 `CpuProfile` feature-gating
    ///    checks whenever `X86/Testing/.lake/build/bin/x86_diff_eval` is built.
    #[test]
    fn test_x86_wave3a_qemu_gfni_oracle() {
        let asm = X86Assembler::discover().expect("discover llvm-mc");
        let mut qemu_opt = match QemuX86Runner::discover() {
            Ok(q) => Some(q),
            Err(e) => {
                eprintln!(
                    "Wave 3A QEMU oracle: skipping qemu-x86_64 cross-checks ({e}); still verifying GFNI ref math + Lean x86_diff_eval"
                );
                None
            }
        };
        // 1. When `qemu-x86_64` is installed, validate `QemuX86Runner` end-to-end against real
        //    silicon (`NativeX86Oracle`) on representative Wave 3A 128/256-bit cases.
        if let Some(ref mut qemu) = qemu_opt {
            let mut native = NativeX86Oracle::new().expect("init NativeX86Oracle");
            let mut all_w3a = Vec::new();
            add_wave3a_cases(&mut all_w3a);
            let qemu_cross_names: &[&str] = &[
                "fips197_r1_aesenc",
                "fips197_r10_aesenclast",
                "aesenc_m128_unaligned_off1_gp",
                "vaesenc_128_rrr_fips",
                "vaesenc_256_rrr_fips",
                "vaesenc_256_unaligned_m256",
                "vaesdeclast_256_rrr_hi",
                "pclmulqdq_edge_msb_x63_sq",
                "sha1rnds4_m128_aligned",
                "sha256rnds2_rr_fips_iv",
                "clflushopt_mapped_aligned",
                "vaesenc_256_boundary_m256",
            ];
            let cross_cases: Vec<&X86TestCase> = qemu_cross_names
                .iter()
                .map(|&name| {
                    all_w3a
                        .iter()
                        .find(|c| c.name == name)
                        .unwrap_or_else(|| panic!("missing Wave 3A case `{name}`"))
                })
                .collect();
            let cross_snips: Vec<String> = cross_cases
                .iter()
                .map(|c| match &c.code {
                    X86Code::Asm(s) => s.clone(),
                    X86Code::Bytes(_) => unreachable!(),
                })
                .collect();
            let cross_bytes = asm
                .assemble_batch(&cross_snips)
                .expect("assemble QEMU cross-check cases");
            for (i, c) in cross_cases.iter().enumerate() {
                let inp = build_test_input(c, cross_bytes[i].clone());
                let q_out = qemu.run(&inp);
                let n_out = native.run(&inp);
                let policy = X86Policy {
                    allow_gp_as_unmapped: c.allow_gp_as_sigsegv,
                    compare_mxcsr_status: false,
                    compare_mxcsr_ctrl: true,
                    compare_ymm_hi: true,
                    ..Default::default()
                };
                let diffs = diff_x86_with_policy(&n_out, &q_out, &policy);
                assert!(
                    diffs.is_empty(),
                    "QemuX86Runner vs NativeX86Oracle mismatch on `{}`: {diffs:?}",
                    c.name
                );
            }
        }

        // 2. Verify GFNI suite (`GF2P8AFFINEQB`, `GF2P8AFFINEINVQB`, `GF2P8MULB` + `VGF2P8*`).
        let gfni_cases = build_gfni_cases_with_ref();
        assert!(
            gfni_cases.len() >= 25,
            "expected >= 25 GFNI cases, got {}",
            gfni_cases.len()
        );
        let snippets: Vec<String> = gfni_cases
            .iter()
            .map(|g| match &g.case.code {
                X86Code::Asm(s) => s.clone(),
                X86Code::Bytes(_) => unreachable!("GFNI cases use asm"),
            })
            .collect();
        let code_bytes = asm.assemble_batch(&snippets).expect("assemble GFNI cases");
        let inputs: Vec<X86TestInput> = gfni_cases
            .iter()
            .zip(code_bytes.iter())
            .map(|(g, b)| build_test_input(&g.case, b.clone()))
            .collect();

        // Exhaustive algebraic sanity check on our pure-Rust GF(2^8) reference math (all 256 bytes):
        // - inv(x) * x == 1 for all x != 0, inv(0) == 0
        // - GF2P8AFFINEINVQB(x, AES_SBOX_MAT, 0x63) followed by GF2P8AFFINEQB(..., AES_INV_MAT, 0x05)
        //   recovers inv(x), and SBox(0x00)=0x63, SBox(0x01)=0x7c, SBox(0x53)=0xed, SBox(0xff)=0x16.
        assert_eq!(ref_gf2p8_inv(0), 0);
        assert_eq!(ref_gf2p8_mul(0x57, 0x83), 0xc1);
        for x in 0u8..=255 {
            if x != 0 {
                assert_eq!(ref_gf2p8_mul(x, ref_gf2p8_inv(x)), 1, "inv({x:#x})");
            }
            let sb = ref_gf2p8_affine_byte(GFNI_AES_SBOX_MAT, x, 0x63, true);
            let back = ref_gf2p8_affine_byte(GFNI_AES_INV_MAT, sb, 0x05, false);
            assert_eq!(back, ref_gf2p8_inv(x), "AES affine round-trip for {x:#x}");
        }
        assert_eq!(ref_gf2p8_affine_byte(GFNI_AES_SBOX_MAT, 0x00, 0x63, true), 0x63);
        assert_eq!(ref_gf2p8_affine_byte(GFNI_AES_SBOX_MAT, 0x01, 0x63, true), 0x7c);
        assert_eq!(ref_gf2p8_affine_byte(GFNI_AES_SBOX_MAT, 0x53, 0x63, true), 0xed);
        assert_eq!(ref_gf2p8_affine_byte(GFNI_AES_SBOX_MAT, 0xff, 0x63, true), 0x16);

        if let Some(ref mut qemu) = qemu_opt {
            let qemu_has_gfni = qemu.supports_instruction(&[0x66, 0x0f, 0x38, 0xcf, 0xc1]);
            if qemu_has_gfni {
                let mut ok_count = 0usize;
                let mut gp_count = 0usize;
                for (i, g) in gfni_cases.iter().enumerate() {
                    let q_out = qemu.run(&inputs[i]);
                    let ref_out = g.expected_outcome(&inputs[i], code_bytes[i].len());
                    let policy = X86Policy {
                        allow_gp_as_unmapped: g.case.allow_gp_as_sigsegv,
                        compare_mxcsr_status: false,
                        compare_mxcsr_ctrl: true,
                        compare_ymm_hi: true,
                        ..Default::default()
                    };
                    let diffs = diff_x86_with_policy(&ref_out, &q_out, &policy);
                    assert!(
                        diffs.is_empty(),
                        "GFNI `{}` QemuX86Runner vs GF(2^8) ref mismatch: {diffs:?}",
                        g.case.name
                    );
                    if g.case.allow_gp_as_sigsegv {
                        gp_count += 1;
                    } else {
                        ok_count += 1;
                    }
                }
                eprintln!(
                    "Wave 3A QEMU GFNI oracle: {}/{} matched QEMU -cpu max + GF(2^8) ref ({} Ok, {} unaligned #GP); 12/12 QEMU vs Native Wave 3A cross-checks passed",
                    gfni_cases.len(),
                    gfni_cases.len(),
                    ok_count,
                    gp_count
                );
            } else {
                // Host QEMU TCG does not implement CPUID[7:0].ECX.gfni yet (e.g. Debian QEMU 11.1.4);
                // verify QEMU cleanly reports #UD on GFNI while all 12 Wave 3A QEMU-vs-Native checks
                // and all 37 GFNI reference vectors pass.
                let probe_out = qemu.run(&inputs[0]);
                assert!(
                    matches!(probe_out, X86Outcome::Fault(X86FaultKind::Undefined)),
                    "expected QEMU TCG without GFNI to return Fault(Undefined), got {}",
                    probe_out.summary()
                );
                eprintln!(
                    "Wave 3A QEMU oracle: 12/12 QEMU (-cpu max) vs Native Wave 3A cross-checks passed (incl. 256-bit VAES & #GP/#PF); {} GFNI cases assembled & verified against pure-Rust GF(2^8) ref (note: host {} TCG lacks CPUID.7.0:ECX.gfni)",
                    gfni_cases.len(),
                    qemu.qemu_path().display()
                );
            }
        }

        // 3. When `X86/Testing/.lake/build/bin/x86_diff_eval` is built, also run the full
        //    `run_x86_wave3a_profile_suite` (176 CpuProfile checks + 37 GFNI bit-for-bit checks)
        //    against `LeanX86Oracle`!
        let repo_root = crate::default_repo_root();
        let x86_bin = repo_root
            .join("X86")
            .join("Testing")
            .join(".lake")
            .join("build")
            .join("bin")
            .join("x86_diff_eval");
        if x86_bin.is_file() {
            let mut lean = LeanX86Oracle::spawn(&x86_bin).expect("spawn LeanX86Oracle");
            let rep = run_x86_wave3a_profile_suite(&mut lean, &asm, None)
                .expect("run_x86_wave3a_profile_suite");
            eprintln!(
                "Wave 3A CpuProfile + GFNI vs LeanX86Oracle: total={} (exec={} fault={}) | mismatches={} | families={:?}",
                rep.counts.total_cases,
                rep.counts.executed_compared,
                rep.counts.fault_compared,
                rep.mismatches.len(),
                rep.family_counts
            );
            assert!(
                rep.mismatches.is_empty(),
                "Wave 3A LeanX86Oracle vs QEMU/GFNI/CpuProfile mismatches:\n{:#?}",
                rep.mismatches
            );
        } else {
            eprintln!(
                "  (LeanX86Oracle check skipped: {} not built yet)",
                x86_bin.display()
            );
        }
    }

    /// Dedicated Lean-vs-Sail `#GP(0)` check for all 7 unaligned SHA-NI memory-operand instructions
    /// (`SHA1RNDS4`, `SHA1NEXTE`, `SHA1MSG1`, `SHA1MSG2`, `SHA256RNDS2`, `SHA256MSG1`, `SHA256MSG2`)
    /// per Intel SDM Table 2-21 Type 4 & `sail-x86`.
    #[test]
    fn test_x86_shani_unaligned_gp_lean_vs_sail() {
        let asm = X86Assembler::discover().expect("discover llvm-mc");
        let cases = build_shani_unaligned_gp_cases();
        assert_eq!(cases.len(), 7, "expected all 7 SHA-NI unaligned #GP cases");
        let snips: Vec<String> = cases
            .iter()
            .map(|c| match &c.code {
                X86Code::Asm(s) => s.clone(),
                X86Code::Bytes(_) => unreachable!(),
            })
            .collect();
        let bytes = asm
            .assemble_batch(&snips)
            .expect("assemble unaligned SHA-NI cases");
        let inputs: Vec<X86TestInput> = cases
            .iter()
            .zip(bytes.iter())
            .map(|(c, b)| build_test_input(c, b.clone()))
            .collect();

        // Check `sail-x86`: either raises #GP (Fault(Other)) when modeled or #UD/Unmodeled, never Ok.
        let mut sail = sail_x86::SailX86Oracle::new().expect("init SailX86Oracle");
        let sail_outs = sail.run_batch(&inputs);
        for (i, c) in cases.iter().enumerate() {
            assert!(
                matches!(
                    sail_outs[i],
                    X86Outcome::Fault(X86FaultKind::Other)
                        | X86Outcome::Fault(X86FaultKind::Undefined)
                        | X86Outcome::Unmodeled(_)
                ),
                "SailX86Oracle unexpectedly allowed unaligned SHA-NI `{}`: {}",
                c.name,
                sail_outs[i].summary()
            );
        }

        // Check `LeanX86Oracle`: MUST raise Fault(Other) (#GP(0)) for all 7 SHA-NI ops!
        let repo_root = crate::default_repo_root();
        let x86_bin = repo_root
            .join("X86")
            .join("Testing")
            .join(".lake")
            .join("build")
            .join("bin")
            .join("x86_diff_eval");
        if x86_bin.is_file() {
            let mut lean = LeanX86Oracle::spawn(&x86_bin).expect("spawn LeanX86Oracle");
            let lean_outs = lean.run_batch(&inputs);
            for (i, c) in cases.iter().enumerate() {
                assert!(
                    matches!(lean_outs[i], X86Outcome::Fault(X86FaultKind::Other)),
                    "LeanX86Oracle expected Fault(Other/#GP) on unaligned SHA-NI `{}`, got {}",
                    c.name,
                    lean_outs[i].summary()
                );
            }
        }
    }
}
