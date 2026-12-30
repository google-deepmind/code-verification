// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Structured multi-oracle differential test suite for x86-64 Wave 2A (`SSE1`–`SSE4.2`
//! completeness) and Lean-specific `CpuProfile` feature-gating checks (`[TEST ONLY]`).
//!
//! Covers:
//! - **SSE2 packed integer gaps**: `PMULUDQ`, `PMULLW`, `PMULHW`, `PMULHUW`, `PACKUSWB`,
//!   `PACKSSWB`, `PACKSSDW`, `PMADDWD`, `PSADBW`, `PAVGW`, `PMINSW`, `PMAXSW`, `PADDSB`/`W`,
//!   `PADDUSB`/`W`, `PSUBSB`/`W`, `PSUBUSB`/`W` (register & memory).
//! - **SSSE3**: `PSHUFB` (including bit-7 zeroing), `PALIGNR`, `PMADDUBSW` (saturation),
//!   `PMULHRSW`, `PSIGNB`/`W`/`D`, `PABSB`/`W`/`D`, `PHADDW`/`D`/`SW`, `PHSUBW`/`D`/`SW`.
//! - **SSE4.1**: `PMULLD`, `PMULDQ`, `PMINSB`/`SD`/`UW`/`UD`, `PMAXSB`/`SD`/`UW`/`UD`,
//!   `PCMPEQQ`, `PACKUSDW`, `PBLENDVB`, `PBLENDW`, `BLENDPS`/`PD`, `BLENDVPS`/`VPD`, `PTEST`,
//!   `PMOVZX*`/`PMOVSX*` (reg & exact-width page-boundary mem), `PINSRB`/`D`/`Q`,
//!   `PEXTRB`/`W`(SSE4.1)/`D`/`Q`, `INSERTPS`, `EXTRACTPS`, `ROUNDSS`/`SD`/`PS`/`PD`, `MOVNTDQA`.
//! - **SSE4.2**: `PCMPGTQ`, `CRC32` (all 5 encodings, reg & exact-width mem), and
//!   `PCMPESTRI`/`PCMPESTRM`/`PCMPISTRI`/`PCMPISTRM` across all aggregation modes, formats,
//!   polarities, output selections, `REX.W` 64-bit lengths, zero/negative/oversized lengths, and
//!   implicit null terminators.
//! - **SSE1/SSE2/SSE3 packed FP, shuffles, half-moves, non-temporal**: `ADD`/`SUB`/`MUL`/`DIV`/
//!   `SQRT`/`MIN`/`MAX`/`CMP` `PS` & `PD`, `CVTPS2PD`/`CVTPD2PS`/`CVTDQ2PS`/`CVTPS2DQ`/
//!   `CVTTPS2DQ`/`CVTDQ2PD`/`CVTPD2DQ`/`CVTTPD2DQ`, `SHUFPS`/`PD`, `MOVHLPS`/`MOVLHPS`,
//!   `UNPCKL`/`HPS`, `UNPCKL`/`HPD`, `MOVMSKPS`/`PD`, `MOVH`/`LPS`, `MOVH`/`LPD`, `LDDQU`,
//!   `MOVDDUP`, `MOVSHDUP`, `MOVSLDUP`, `MOVNTI`, `MOVNTPS`/`MOVNTPD`/`MOVNTDQ`.

use std::time::Instant;

use anyhow::Result;
use isa_oracle::x86::{
    MXCSR_DEFAULT, PERM_RW, PERM_RX, RFLAGS_DEFAULT, RFLAGS_DF, RFLAGS_STATUS_MASK,
    X86_NO_EXIT_RIP, X86FaultKind, X86Oracle, X86Outcome, X86TestInput, reg,
};

use crate::x86_compare::{X86CampaignReport, X86CaseMismatch, format_hex};
use crate::x86_lean::LeanX86Oracle;
use crate::x86_suite::{
    X86_CODE_BASE, X86_DATA_BASE, X86_DATA_LEN, X86Assembler, X86TestCase, clean_state,
    filled_state,
};

/// Exclusive end of the mapped RW data region (`0x504000`). Placing an `N`-byte memory operand at
/// `X86_DATA_END - N` guarantees that any over-read or over-write faults `#PF`.
const X86_DATA_END: u64 = X86_DATA_BASE + X86_DATA_LEN;

fn pack_u8(lanes: [u8; 16]) -> u128 {
    u128::from_le_bytes(lanes)
}

fn pack_i8(lanes: [i8; 16]) -> u128 {
    let mut b = [0u8; 16];
    for i in 0..16 {
        b[i] = lanes[i] as u8;
    }
    u128::from_le_bytes(b)
}

fn pack_u16(lanes: [u16; 8]) -> u128 {
    let mut b = [0u8; 16];
    for i in 0..8 {
        b[2 * i..2 * i + 2].copy_from_slice(&lanes[i].to_le_bytes());
    }
    u128::from_le_bytes(b)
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

fn pack_i64(lanes: [i64; 2]) -> u128 {
    pack_u64([lanes[0] as u64, lanes[1] as u64])
}

/// Append all Wave 2A (`SSE1`–`SSE4.2` completeness) structured multi-oracle differential test
/// cases to `cases`.
pub fn add_wave2a_cases(cases: &mut Vec<X86TestCase>) {
    add_sse2_int_ext_cases(cases);
    add_ssse3_cases(cases);
    add_sse41_cases(cases);
    add_sse42_cases(cases);
    add_sse123_fp_shuf_nt_cases(cases);
}

// ============================================================================
// 1. SSE2 Packed Integer Gaps
// ============================================================================

fn add_sse2_int_ext_cases(cases: &mut Vec<X86TestCase>) {
    let vec_pairs: &[(&str, u128, u128)] = &[
        (
            "sat_edges",
            pack_i16([
                0,
                1,
                127,
                128,
                -128,
                -129,
                i16::MAX,
                i16::MIN,
            ]),
            pack_i16([
                0,
                -1,
                1,
                255,
                -128,
                32767,
                1,
                i16::MIN,
            ]),
        ),
        (
            "byte_word_mix",
            pack_u8([
                0x00, 0x01, 0x7f, 0x80, 0xfe, 0xff, 0x40, 0xc0, 0x10, 0x20, 0x7e, 0x81, 0xaa,
                0x55, 0x0f, 0xf0,
            ]),
            pack_u8([
                0xff, 0x01, 0x7f, 0x80, 0x02, 0x01, 0x40, 0x40, 0x30, 0x20, 0x02, 0x81, 0x55,
                0xaa, 0xf1, 0x10,
            ]),
        ),
        (
            "dword_edges",
            pack_i32([0, 32767, -32768, i32::MIN]),
            pack_i32([32768, -32769, i32::MAX, -1]),
        ),
        ("zero_ones", 0u128, u128::MAX),
        ("ones_zero", u128::MAX, 0u128),
    ];

    let ops: &[&str] = &[
        "pmuludq", "pmullw", "pmulhw", "pmulhuw", "packuswb", "packsswb", "packssdw", "pmaddwd",
        "psadbw", "pavgw", "pminsw", "pmaxsw", "paddsb", "paddsw", "paddusb", "paddusw", "psubsb",
        "psubsw", "psubusb", "psubusw",
    ];

    for &op in ops {
        for &(vtag, a, b) in vec_pairs {
            // Register form (low regs)
            let mut st = clean_state();
            st.xmm[0] = a;
            st.xmm[1] = b;
            cases.push(X86TestCase::asm(
                "wave2a_sse2_int",
                format!("{op}_rr_{vtag}"),
                format!("{op} xmm0, xmm1"),
                st,
            ));

            // High-register form on sat_edges + 16B aligned memory form on sat_edges & byte_word_mix
            if vtag == "sat_edges" {
                let mut st_hi = clean_state();
                st_hi.xmm[8] = a;
                st_hi.xmm[15] = b;
                cases.push(X86TestCase::asm(
                    "wave2a_sse2_int",
                    format!("{op}_rr_hi"),
                    format!("{op} xmm8, xmm15"),
                    st_hi,
                ));
            }
            if vtag == "sat_edges" || vtag == "byte_word_mix" {
                let mut st_m = clean_state();
                st_m.xmm[0] = a;
                st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
                cases.push(
                    X86TestCase::asm(
                        "wave2a_sse2_int",
                        format!("{op}_rm_{vtag}"),
                        format!("{op} xmm0, xmmword ptr [rsi]"),
                        st_m,
                    )
                    .with_mem(X86_DATA_BASE + 0x10, b.to_le_bytes().to_vec()),
                );
            }
        }
    }

    // Specific PMADDWD INT_MIN*INT_MIN + INT_MIN*INT_MIN = 0x80000000 wrapping corner case
    // and PMULUDQ ignoring odd 32-bit lanes!
    {
        let mut st = clean_state();
        st.xmm[0] = pack_i16([i16::MIN, i16::MIN, 32767, 32767, -32768, 32767, 1, -1]);
        st.xmm[1] = pack_i16([i16::MIN, i16::MIN, 32767, 32767, 32767, -32768, 2, 3]);
        cases.push(X86TestCase::asm(
            "wave2a_sse2_int",
            "pmaddwd_intmin_wrap",
            "pmaddwd xmm0, xmm1",
            st,
        ));

        let mut st_u = clean_state();
        st_u.xmm[0] = pack_u32([0xffff_ffff, 0xdead_beef, 0x8000_0001, 0xcafe_babe]);
        st_u.xmm[1] = pack_u32([0xffff_ffff, 0x1111_2222, 0x0000_0003, 0x3333_4444]);
        cases.push(X86TestCase::asm(
            "wave2a_sse2_int",
            "pmuludq_odd_lanes_ignored",
            "pmuludq xmm0, xmm1",
            st_u,
        ));
    }

    // Unaligned 16-byte #GP fault check
    let mut st_gp = clean_state();
    st_gp.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
    cases.push(
        X86TestCase::asm(
            "wave2a_sse2_int",
            "pmullw_unaligned_gp",
            "pmullw xmm0, xmmword ptr [rsi + 4]",
            st_gp,
        )
        .with_gp_sigsegv(),
    );
}

// ============================================================================
// 2. SSSE3
// ============================================================================

fn add_ssse3_cases(cases: &mut Vec<X86TestCase>) {
    // 2a. PSHUFB: identity, reverse, broadcast, bit-7 zeroing, bits [6:4] ignored, self, mem, hi-reg
    let data_seq = pack_u8([
        0x10, 0x21, 0x32, 0x43, 0x54, 0x65, 0x76, 0x87, 0x98, 0xa9, 0xba, 0xcb, 0xdc, 0xed, 0xfe,
        0x0f,
    ]);
    let pshufb_masks: &[(&str, u128)] = &[
        (
            "ident",
            pack_u8([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
        ),
        (
            "rev",
            pack_u8([15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]),
        ),
        (
            "bit7_zero",
            pack_u8([
                0x80, 0x00, 0x81, 0x0f, 0xff, 0x95, 0x7f, 0xf0, 0x08, 0x88, 0x10, 0x53, 0x8f,
                0xfe, 0x6e, 0xbf,
            ]),
        ),
        (
            "hi_nib_ignored",
            pack_u8([
                0x10, 0x21, 0x32, 0x43, 0x54, 0x65, 0x76, 0x77, 0x68, 0x59, 0x4a, 0x3b, 0x2c,
                0x1d, 0x7e, 0x7f,
            ]),
        ),
        ("all_zeroed", pack_u8([0x80; 16])),
    ];
    for &(mtag, mask) in pshufb_masks {
        let mut st = clean_state();
        st.xmm[0] = data_seq;
        st.xmm[1] = mask;
        cases.push(X86TestCase::asm(
            "wave2a_ssse3",
            format!("pshufb_rr_{mtag}"),
            "pshufb xmm0, xmm1",
            st,
        ));
    }
    {
        let mut st_m = clean_state();
        st_m.xmm[0] = data_seq;
        st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_ssse3",
                "pshufb_rm_bit7_zero",
                "pshufb xmm0, xmmword ptr [rsi]",
                st_m,
            )
            .with_mem(X86_DATA_BASE + 0x10, pshufb_masks[2].1.to_le_bytes().to_vec()),
        );
        let mut st_hi = clean_state();
        st_hi.xmm[9] = data_seq;
        st_hi.xmm[14] = pshufb_masks[2].1;
        cases.push(X86TestCase::asm(
            "wave2a_ssse3",
            "pshufb_rr_hi",
            "pshufb xmm9, xmm14",
            st_hi,
        ));
        let mut st_self = clean_state();
        st_self.xmm[0] = pshufb_masks[2].1;
        cases.push(X86TestCase::asm(
            "wave2a_ssse3",
            "pshufb_self",
            "pshufb xmm0, xmm0",
            st_self,
        ));
    }

    // 2b. PALIGNR: imm = 0, 1, 7, 15, 16, 17, 31, 32, 255 (reg & mem + unaligned #GP)
    let dst_seq = pack_u8([
        0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e,
        0x1f,
    ]);
    let src_seq = pack_u8([
        0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e,
        0x0f,
    ]);
    for &imm in &[0u8, 1, 7, 15, 16, 17, 31, 32, 255] {
        let mut st = clean_state();
        st.xmm[0] = dst_seq;
        st.xmm[1] = src_seq;
        cases.push(X86TestCase::asm(
            "wave2a_ssse3",
            format!("palignr_rr_i{imm}"),
            format!("palignr xmm0, xmm1, {imm}"),
            st,
        ));
        if matches!(imm, 0 | 7 | 16 | 17 | 32) {
            let mut st_m = clean_state();
            st_m.xmm[0] = dst_seq;
            st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
            cases.push(
                X86TestCase::asm(
                    "wave2a_ssse3",
                    format!("palignr_rm_i{imm}"),
                    format!("palignr xmm0, xmmword ptr [rsi], {imm}"),
                    st_m,
                )
                .with_mem(X86_DATA_BASE + 0x10, src_seq.to_le_bytes().to_vec()),
            );
        }
    }
    {
        let mut st_gp = clean_state();
        st_gp.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_ssse3",
                "palignr_unaligned_gp",
                "palignr xmm0, xmmword ptr [rsi + 3], 5",
                st_gp,
            )
            .with_gp_sigsegv(),
        );
    }

    // 2c. PMADDUBSW (unsigned dst * signed src, pairwise add with signed 16-bit saturation!)
    let pmaddubsw_pairs: &[(&str, u128, u128)] = &[
        (
            "sat_pos_neg",
            pack_u8([
                255, 255, // 255*127 + 255*127 -> +32767
                255, 255, // 255*-128 + 255*-128 -> -32768
                255, 255, // 255*127 + 255*-127 -> 0
                255, 0, // 255*-128 + 0 -> -32640 (no sat)
                128, 128, // 128*-128 + 128*-128 -> -32768 (exact)
                255, 1, // 255*127 + 1*127 -> 32512
                100, 200, // 100*-5 + 200*10 -> 1500
                0, 0, // 0
            ]),
            pack_i8([
                127, 127, -128, -128, 127, -127, -128, 127, -128, -128, 127, 127, -5, 10, -1, 1,
            ]),
        ),
        (
            "all_max_min",
            u128::MAX,
            pack_i8([-128; 16]),
        ),
    ];
    for &(tag, a, b) in pmaddubsw_pairs {
        let mut st = clean_state();
        st.xmm[0] = a;
        st.xmm[1] = b;
        cases.push(X86TestCase::asm(
            "wave2a_ssse3",
            format!("pmaddubsw_rr_{tag}"),
            "pmaddubsw xmm0, xmm1",
            st,
        ));
        let mut st_m = clean_state();
        st_m.xmm[0] = a;
        st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_ssse3",
                format!("pmaddubsw_rm_{tag}"),
                "pmaddubsw xmm0, xmmword ptr [rsi]",
                st_m,
            )
            .with_mem(X86_DATA_BASE + 0x10, b.to_le_bytes().to_vec()),
        );
    }

    // 2d. PMULHRSW (signed fixed-point multiply high with round & scale, incl. INT_MIN * INT_MIN!)
    let pmulhrsw_pairs: &[(&str, u128, u128)] = &[
        (
            "edges",
            pack_i16([i16::MIN, i16::MAX, i16::MIN, 16384, 16384, 8192, -8192, 0]),
            pack_i16([i16::MIN, i16::MAX, i16::MAX, 1, -1, 1, 1, i16::MIN]),
        ),
        (
            "rounding",
            pack_i16([16383, 16385, -16384, -16383, 32767, -1, 1, 12345]),
            pack_i16([1, 1, 1, 1, -1, -1, 16384, -23456]),
        ),
    ];
    for &(tag, a, b) in pmulhrsw_pairs {
        let mut st = clean_state();
        st.xmm[0] = a;
        st.xmm[1] = b;
        cases.push(X86TestCase::asm(
            "wave2a_ssse3",
            format!("pmulhrsw_rr_{tag}"),
            "pmulhrsw xmm0, xmm1",
            st,
        ));
        let mut st_m = clean_state();
        st_m.xmm[0] = a;
        st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_ssse3",
                format!("pmulhrsw_rm_{tag}"),
                "pmulhrsw xmm0, xmmword ptr [rsi]",
                st_m,
            )
            .with_mem(X86_DATA_BASE + 0x10, b.to_le_bytes().to_vec()),
        );
    }

    // 2e. PSIGNB / PSIGNW / PSIGND (neg/zero/pos controls + INT_MIN wrapping!)
    let psign_cases: &[(&str, u128, u128)] = &[
        (
            "psignb",
            pack_i8([
                i8::MIN,
                i8::MIN,
                i8::MIN,
                i8::MAX,
                i8::MAX,
                i8::MAX,
                0,
                1,
                -1,
                42,
                -42,
                100,
                -100,
                5,
                -5,
                127,
            ]),
            pack_i8([
                -1,
                0,
                1,
                -1,
                0,
                1,
                -1,
                i8::MIN,
                i8::MIN,
                -1,
                0,
                1,
                i8::MAX,
                -128,
                -128,
                0,
            ]),
        ),
        (
            "psignw",
            pack_i16([i16::MIN, i16::MIN, i16::MIN, i16::MAX, i16::MAX, 0, -1, 1234]),
            pack_i16([-1, 0, 1, -1, 0, -1, i16::MIN, i16::MAX]),
        ),
        (
            "psignd",
            pack_i32([i32::MIN, i32::MIN, i32::MAX, -42]),
            pack_i32([-1, 0, -1, i32::MAX]),
        ),
    ];
    for &(op, a, b) in psign_cases {
        let mut st = clean_state();
        st.xmm[0] = a;
        st.xmm[1] = b;
        cases.push(X86TestCase::asm(
            "wave2a_ssse3",
            format!("{op}_rr"),
            format!("{op} xmm0, xmm1"),
            st,
        ));
        let mut st_m = clean_state();
        st_m.xmm[0] = a;
        st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_ssse3",
                format!("{op}_rm"),
                format!("{op} xmm0, xmmword ptr [rsi]"),
                st_m,
            )
            .with_mem(X86_DATA_BASE + 0x10, b.to_le_bytes().to_vec()),
        );
    }

    // 2f. PABSB / PABSW / PABSD (including INT_MIN!)
    let pabs_cases: &[(&str, u128)] = &[
        (
            "pabsb",
            pack_i8([
                0,
                1,
                -1,
                i8::MAX,
                i8::MIN,
                -42,
                42,
                -127,
                126,
                -2,
                2,
                -64,
                64,
                -100,
                100,
                i8::MIN,
            ]),
        ),
        (
            "pabsw",
            pack_i16([0, 1, -1, i16::MAX, i16::MIN, -32767, 12345, -12345]),
        ),
        ("pabsd", pack_i32([0, 1, -1, i32::MIN])),
    ];
    for &(op, src) in pabs_cases {
        let mut st = filled_state(true);
        st.xmm[1] = src;
        cases.push(X86TestCase::asm(
            "wave2a_ssse3",
            format!("{op}_rr"),
            format!("{op} xmm0, xmm1"),
            st,
        ));
        let mut st_m = filled_state(true);
        st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_ssse3",
                format!("{op}_rm"),
                format!("{op} xmm0, xmmword ptr [rsi]"),
                st_m,
            )
            .with_mem(X86_DATA_BASE + 0x10, src.to_le_bytes().to_vec()),
        );
    }

    // 2g. PHADDW / PHADDD / PHADDSW / PHSUBW / PHSUBD / PHSUBSW
    let ph_w_a = pack_i16([i16::MAX, 1, i16::MIN, -1, i16::MIN, 1, 100, -50]);
    let ph_w_b = pack_i16([i16::MAX, -1, -30000, -10000, 30000, 10000, 0, i16::MIN]);
    let ph_d_a = pack_i32([i32::MAX, 1, i32::MIN, -1]);
    let ph_d_b = pack_i32([1000, -2000, i32::MIN, i32::MIN]);
    for &(op, a, b) in &[
        ("phaddw", ph_w_a, ph_w_b),
        ("phaddd", ph_d_a, ph_d_b),
        ("phaddsw", ph_w_a, ph_w_b),
        ("phsubw", ph_w_a, ph_w_b),
        ("phsubd", ph_d_a, ph_d_b),
        ("phsubsw", ph_w_a, ph_w_b),
    ] {
        let mut st = clean_state();
        st.xmm[0] = a;
        st.xmm[1] = b;
        cases.push(X86TestCase::asm(
            "wave2a_ssse3",
            format!("{op}_rr"),
            format!("{op} xmm0, xmm1"),
            st,
        ));
        let mut st_self = clean_state();
        st_self.xmm[0] = a;
        cases.push(X86TestCase::asm(
            "wave2a_ssse3",
            format!("{op}_self"),
            format!("{op} xmm0, xmm0"),
            st_self,
        ));
        let mut st_m = clean_state();
        st_m.xmm[0] = a;
        st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_ssse3",
                format!("{op}_rm"),
                format!("{op} xmm0, xmmword ptr [rsi]"),
                st_m,
            )
            .with_mem(X86_DATA_BASE + 0x10, b.to_le_bytes().to_vec()),
        );
    }
}

// ============================================================================
// 3. SSE4.1
// ============================================================================

fn add_sse41_cases(cases: &mut Vec<X86TestCase>) {
    // 3a. PMULLD / PMULDQ / PMIN* / PMAX* / PCMPEQQ / PACKUSDW
    let sse41_int_pairs: &[(&str, u128, u128)] = &[
        (
            "signed_unsigned_bounds",
            pack_i32([i32::MIN, -1, 0, i32::MAX]),
            pack_i32([i32::MIN, 1, i32::MAX, -1]),
        ),
        (
            "mixed_lanes",
            pack_u8([
                0x00, 0x7f, 0x80, 0xff, 0x01, 0xfe, 0x7e, 0x81, 0x12, 0x34, 0x56, 0x78, 0x9a,
                0xbc, 0xde, 0xf0,
            ]),
            pack_u8([
                0xff, 0x80, 0x7f, 0x00, 0xfe, 0x01, 0x81, 0x7e, 0x12, 0x34, 0x56, 0x78, 0x9a,
                0xbc, 0xde, 0xf1,
            ]),
        ),
        (
            "packusdw_edges",
            pack_i32([-1, 0, 65535, 65536]),
            pack_i32([i32::MIN, -100, 12345, i32::MAX]),
        ),
        (
            "qword_eq",
            pack_u64([0x8000_0000_0000_0000, 0xdead_beef_cafe_babe]),
            pack_u64([0x8000_0000_0000_0000, 0xdead_beef_cafe_babf]),
        ),
    ];

    for &op in &[
        "pmulld", "pmuldq", "pminsb", "pminsd", "pminuw", "pminud", "pmaxsb", "pmaxsd", "pmaxuw",
        "pmaxud", "pcmpeqq", "packusdw",
    ] {
        for &(vtag, a, b) in sse41_int_pairs {
            let mut st = clean_state();
            st.xmm[0] = a;
            st.xmm[1] = b;
            cases.push(X86TestCase::asm(
                "wave2a_sse41",
                format!("{op}_rr_{vtag}"),
                format!("{op} xmm0, xmm1"),
                st,
            ));
            if vtag == "signed_unsigned_bounds" {
                let mut st_m = clean_state();
                st_m.xmm[0] = a;
                st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
                cases.push(
                    X86TestCase::asm(
                        "wave2a_sse41",
                        format!("{op}_rm"),
                        format!("{op} xmm0, xmmword ptr [rsi]"),
                        st_m,
                    )
                    .with_mem(X86_DATA_BASE + 0x10, b.to_le_bytes().to_vec()),
                );
            }
        }
    }

    // 3b. Variable blends: PBLENDVB, BLENDVPS, BLENDVPD (implicit XMM0 mask!)
    let blend_a = 0x1111_2222_3333_4444_5555_6666_7777_8888u128;
    let blend_b = 0xaaaa_bbbb_cccc_dddd_eeee_ffff_9999_0000u128;
    let var_masks: &[(&str, u128)] = &[
        ("zero", 0u128),
        ("all_ones", u128::MAX),
        // Only MSB of each lane matters; low bits all-ones must NOT select src!
        (
            "msb_only_alt",
            pack_u8([
                0x80, 0x7f, 0x80, 0x7f, 0x00, 0xff, 0x7f, 0x80, 0x7f, 0x7f, 0x7f, 0x80, 0x7f,
                0x7f, 0x7f, 0x7f,
            ]),
        ),
        (
            "d_q_msbs",
            pack_u32([0x7fff_ffff, 0x8000_0000, 0x8000_0000, 0x7fff_ffff]),
        ),
    ];
    for &op in &["pblendvb", "blendvps", "blendvpd"] {
        for &(mtag, mask) in var_masks {
            let mut st = clean_state();
            st.xmm[0] = mask;
            st.xmm[1] = blend_a;
            st.xmm[2] = blend_b;
            cases.push(X86TestCase::asm(
                "wave2a_sse41",
                format!("{op}_rr_{mtag}"),
                format!("{op} xmm1, xmm2, xmm0"),
                st,
            ));
        }
        // Aliasing dst == xmm0 (mask == dst!) and aligned memory form
        let mut st_alias = clean_state();
        st_alias.xmm[0] = var_masks[2].1;
        st_alias.xmm[2] = blend_b;
        cases.push(X86TestCase::asm(
            "wave2a_sse41",
            format!("{op}_dst_is_xmm0"),
            format!("{op} xmm0, xmm2, xmm0"),
            st_alias,
        ));

        let mut st_m = clean_state();
        st_m.xmm[0] = var_masks[2].1;
        st_m.xmm[9] = blend_a;
        st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse41",
                format!("{op}_rm_hi"),
                format!("{op} xmm9, xmmword ptr [rsi], xmm0"),
                st_m,
            )
            .with_mem(X86_DATA_BASE + 0x10, blend_b.to_le_bytes().to_vec()),
        );
    }

    // 3c. Immediate blends: PBLENDW, BLENDPS, BLENDPD
    for &imm in &[0x00u8, 0xff, 0xaa, 0x55, 0x0f, 0xf0] {
        let mut st = clean_state();
        st.xmm[0] = blend_a;
        st.xmm[1] = blend_b;
        cases.push(X86TestCase::asm(
            "wave2a_sse41",
            format!("pblendw_rr_i{imm:02x}"),
            format!("pblendw xmm0, xmm1, {imm}"),
            st,
        ));
    }
    for &imm in &[0x00u8, 0x0f, 0x05, 0x0a, 0xf5] {
        let mut st = clean_state();
        st.xmm[0] = blend_a;
        st.xmm[1] = blend_b;
        cases.push(X86TestCase::asm(
            "wave2a_sse41",
            format!("blendps_rr_i{imm:02x}"),
            format!("blendps xmm0, xmm1, {imm}"),
            st,
        ));
    }
    for &imm in &[0x00u8, 0x01, 0x02, 0x03, 0xfd] {
        let mut st = clean_state();
        st.xmm[0] = blend_a;
        st.xmm[1] = blend_b;
        cases.push(X86TestCase::asm(
            "wave2a_sse41",
            format!("blendpd_rr_i{imm:02x}"),
            format!("blendpd xmm0, xmm1, {imm}"),
            st,
        ));
    }
    for &(op, imm) in &[("pblendw", 0xa5u8), ("blendps", 0x06), ("blendpd", 0x02)] {
        let mut st_m = clean_state();
        st_m.xmm[0] = blend_a;
        st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse41",
                format!("{op}_rm"),
                format!("{op} xmm0, xmmword ptr [rsi], {imm}"),
                st_m,
            )
            .with_mem(X86_DATA_BASE + 0x10, blend_b.to_le_bytes().to_vec()),
        );
    }

    // 3d. PTEST: all 4 (ZF, CF) outcomes, upper-64b-only bits, flags clearing (OF/SF/AF/PF), DF preserved
    let ptest_cases: &[(&str, u128, u128)] = &[
        ("zf1_cf1_both_zero", 0, 0),
        ("zf1_cf1_b_zero", u128::MAX, 0),
        ("zf1_cf0_disjoint", 0x00ff_00ff_00ff_00ff_00ff_00ff_00ff_00ff, 0xff00_ff00_ff00_ff00_ff00_ff00_ff00_ff00),
        ("zf0_cf1_subset", u128::MAX, 0x0000_0000_0000_0001_0000_0000_0000_0000),
        ("zf0_cf1_bit127", 1u128 << 127, 1u128 << 127),
        ("zf0_cf0_partial", 0x0f0f_0f0f_0f0f_0f0f_0f0f_0f0f_0f0f_0f0f, 0x0330_0000_0000_0000_0000_0000_0000_0000),
        ("zf1_cf0_hi_bit", 1u128 << 0, 1u128 << 127),
    ];
    for &(tag, a, b) in ptest_cases {
        let mut st = clean_state();
        st.xmm[0] = a;
        st.xmm[1] = b;
        // Start with all status flags + DF set to verify OF/SF/AF/PF are cleared and DF preserved!
        st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK | RFLAGS_DF;
        cases.push(X86TestCase::asm(
            "wave2a_sse41",
            format!("ptest_rr_{tag}"),
            "ptest xmm0, xmm1",
            st,
        ));
    }
    {
        let mut st_m = clean_state();
        st_m.xmm[0] = ptest_cases[3].1;
        st_m.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK;
        st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse41",
                "ptest_rm_zf0_cf1",
                "ptest xmm0, xmmword ptr [rsi]",
                st_m,
            )
            .with_mem(X86_DATA_BASE + 0x10, ptest_cases[3].2.to_le_bytes().to_vec()),
        );
    }

    // 3e. PMOVZX* & PMOVSX* (all 12 opcodes: reg form AND exact-width mem at page boundary!)
    let pmov_src_vec = pack_u8([
        0x80, 0x7f, 0xff, 0x00, 0x01, 0xfe, 0x81, 0x7e, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x11,
        0x22,
    ]);
    let pmov_specs: &[(&str, &str, usize)] = &[
        ("pmovzxbw", "qword ptr", 8),
        ("pmovzxbd", "dword ptr", 4),
        ("pmovzxbq", "word ptr", 2),
        ("pmovzxwd", "qword ptr", 8),
        ("pmovzxwq", "dword ptr", 4),
        ("pmovzxdq", "qword ptr", 8),
        ("pmovsxbw", "qword ptr", 8),
        ("pmovsxbd", "dword ptr", 4),
        ("pmovsxbq", "word ptr", 2),
        ("pmovsxwd", "qword ptr", 8),
        ("pmovsxwq", "dword ptr", 4),
        ("pmovsxdq", "qword ptr", 8),
    ];
    for &(op, ptr_kw, mem_width) in pmov_specs {
        // Reg form (with filled dst to verify all 128 bits overwritten & upper src bytes ignored)
        let mut st_r = filled_state(true);
        st_r.xmm[1] = pmov_src_vec;
        cases.push(X86TestCase::asm(
            "wave2a_sse41",
            format!("{op}_rr"),
            format!("{op} xmm0, xmm1"),
            st_r,
        ));

        // Exact-width memory form AT PAGE BOUNDARY (`X86_DATA_END - mem_width`)!
        // Any over-read (e.g. reading 16 bytes instead of 2/4/8) faults `#PF` on `0x504000`!
        let boundary_addr = X86_DATA_END - mem_width as u64;
        let mem_bytes = pmov_src_vec.to_le_bytes()[..mem_width].to_vec();
        let mut st_m = filled_state(true);
        st_m.set_gpr(reg::RSI, boundary_addr);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse41",
                format!("{op}_rm_page_boundary_{mem_width}b"),
                format!("{op} xmm0, {ptr_kw} [rsi]"),
                st_m,
            )
            .with_mem(boundary_addr, mem_bytes.clone()),
        );

        // Unaligned interior memory address (confirms no 16B alignment `#GP`!)
        let unaligned_addr = X86_DATA_BASE + 0x11;
        let mut st_u = clean_state();
        st_u.set_gpr(reg::RSI, unaligned_addr);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse41",
                format!("{op}_rm_unaligned"),
                format!("{op} xmm8, {ptr_kw} [rsi]"),
                st_u,
            )
            .with_mem(unaligned_addr, mem_bytes),
        );
    }

    // 3f. PINSRB / PINSRD / PINSRQ (reg & exact-width page-boundary mem)
    let base_xmm = 0x0f0e_0d0c_0b0a_0908_0706_0504_0302_0100u128;
    for &(op, reg_asm, imm) in &[
        ("pinsrb", "pinsrb xmm0, ebx, 0", 0u8),
        ("pinsrb", "pinsrb xmm0, ebx, 7", 7),
        ("pinsrb", "pinsrb xmm0, ebx, 15", 15),
        ("pinsrb", "pinsrb xmm0, r9d, 19", 19), // imm masked mod 16 -> 3
        ("pinsrd", "pinsrd xmm0, ebx, 0", 0),
        ("pinsrd", "pinsrd xmm0, ebx, 3", 3),
        ("pinsrd", "pinsrd xmm10, r9d, 6", 6), // imm masked mod 4 -> 2
        ("pinsrq", "pinsrq xmm0, rbx, 0", 0),
        ("pinsrq", "pinsrq xmm0, rbx, 1", 1),
        ("pinsrq", "pinsrq xmm10, r9, 5", 5), // imm masked mod 2 -> 1
    ] {
        let mut st = clean_state();
        st.xmm[0] = base_xmm;
        st.xmm[10] = base_xmm;
        st.set_gpr(reg::RBX, 0xdead_beef_cafe_ba55);
        st.set_gpr(reg::R9, 0x1122_3344_5566_7788);
        cases.push(X86TestCase::asm(
            "wave2a_sse41",
            format!("{op}_rr_i{imm}"),
            reg_asm,
            st,
        ));
    }
    for &(op, ptr_kw, width, imm) in &[
        ("pinsrb", "byte ptr", 1usize, 13u8),
        ("pinsrd", "dword ptr", 4, 2),
        ("pinsrq", "qword ptr", 8, 1),
    ] {
        let addr = X86_DATA_END - width as u64;
        let data = 0xfeed_face_cafe_babeu64.to_le_bytes()[..width].to_vec();
        let mut st = clean_state();
        st.xmm[0] = base_xmm;
        st.set_gpr(reg::RSI, addr);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse41",
                format!("{op}_rm_boundary_{width}b"),
                format!("{op} xmm0, {ptr_kw} [rsi], {imm}"),
                st,
            )
            .with_mem(addr, data),
        );
    }

    // 3g. PEXTRB / PEXTRW (SSE4.1 `66 0F 3A 15`) / PEXTRD / PEXTRQ (reg dual-fill & mem!)
    for &(tag, asm) in &[
        ("pextrb_r32_i0", "pextrb eax, xmm0, 0"),
        ("pextrb_r32_i15", "pextrb eax, xmm0, 15"),
        ("pextrb_r64_i19", "pextrb rax, xmm0, 19"),
        ("pextrb_r9_hi", "pextrb r9d, xmm10, 9"),
        ("pextrd_r32_i0", "pextrd eax, xmm0, 0"),
        ("pextrd_r32_i3", "pextrd eax, xmm0, 3"),
        ("pextrd_r9_i7", "pextrd r9d, xmm10, 7"),
        ("pextrq_r64_i0", "pextrq rax, xmm0, 0"),
        ("pextrq_r64_i1", "pextrq rax, xmm0, 1"),
        ("pextrq_r9_i5", "pextrq r9, xmm10, 5"),
    ] {
        let mut st = filled_state(true);
        st.xmm[0] = 0x8899_aabb_ccdd_eeff_0123_4567_89ab_cdefu128;
        st.xmm[10] = 0xfe76_5432_1098_ba98_7766_5544_3322_1100u128;
        cases.push(X86TestCase::asm("wave2a_sse41", tag, asm, st));
    }
    // Explicit SSE4.1 `66 0F 3A 15` register-destination PEXTRW encodings (since llvm-mc emits
    // SSE2 `66 0F C5` for reg-dst `pextrw`!).
    for &(tag, raw) in &[
        // 66 0F 3A 15 C0 03 -> pextrw eax, xmm0, 3 (SSE4.1)
        ("pextrw41_r32_i3", &[0x66u8, 0x0f, 0x3a, 0x15, 0xc0, 0x03][..]),
        // 66 48 0F 3A 15 C0 07 -> pextrw rax, xmm0, 7 (SSE4.1, REX.W=1)
        ("pextrw41_r64_i7", &[0x66u8, 0x48, 0x0f, 0x3a, 0x15, 0xc0, 0x07][..]),
        // 66 45 0F 3A 15 D1 05 -> pextrw r9d, xmm10, 5 (SSE4.1, REX.R=1, REX.B=1)
        ("pextrw41_r9_hi_i5", &[0x66u8, 0x45, 0x0f, 0x3a, 0x15, 0xd1, 0x05][..]),
    ] {
        let mut st = filled_state(true);
        st.xmm[0] = 0x8899_aabb_ccdd_eeff_0123_4567_89ab_cdefu128;
        st.xmm[10] = 0xfe76_5432_1098_ba98_7766_5544_3322_1100u128;
        cases.push(X86TestCase::bytes("wave2a_sse41", tag, raw.to_vec(), st));
    }
    // Memory-destination PEXTR{B,W,D,Q} at both interior watched address AND page boundary!
    for &(op, ptr_kw, width, imm) in &[
        ("pextrb", "byte ptr", 1usize, 14u8),
        ("pextrw", "word ptr", 2, 6),
        ("pextrd", "dword ptr", 4, 3),
        ("pextrq", "qword ptr", 8, 1),
    ] {
        let mut st = clean_state();
        st.xmm[0] = 0x8899_aabb_ccdd_eeff_0123_4567_89ab_cdefu128;
        st.set_gpr(reg::RDI, X86_DATA_BASE + 0x43);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse41",
                format!("{op}_mr_unaligned"),
                format!("{op} {ptr_kw} [rdi], xmm0, {imm}"),
                st,
            )
            .with_mem(X86_DATA_BASE + 0x40, vec![0xaa; 16]),
        );

        let baddr = X86_DATA_END - width as u64;
        let mut st_b = clean_state();
        st_b.xmm[0] = 0x8899_aabb_ccdd_eeff_0123_4567_89ab_cdefu128;
        st_b.set_gpr(reg::RDI, baddr);
        let mut tc = X86TestCase::asm(
            "wave2a_sse41",
            format!("{op}_mr_boundary_{width}b"),
            format!("{op} {ptr_kw} [rdi], xmm0, {imm}"),
            st_b,
        )
        .with_mem(baddr, vec![0x55; width]);
        tc.watch.push((baddr, width));
        cases.push(tc);
    }

    // 3h. INSERTPS (countS, countD, zero-mask including zeroing countD!, and 4B boundary mem!)
    let ins_dst = pack_u32([0x3f80_0000, 0x4000_0000, 0x4040_0000, 0x4080_0000]);
    let ins_src = pack_u32([0xbf80_0000, 0xc000_0000, 0xc040_0000, 0xc080_0000]);
    for &imm in &[
        0x00u8, // src[0] -> dst[0], zmask=0
        0xde,   // src[3] -> dst[1], zmask=0b1110 (zeroes lane 1 after insert!)
        0x94,   // src[2] -> dst[1], zmask=0b0100 (zeroes lane 2)
        0x71,   // src[1] -> dst[3], zmask=0b0001 (zeroes lane 0)
        0xcf,   // zmask=0b1111 (zeroes all lanes)
        0x30,   // src[0] -> dst[3], zmask=0
    ] {
        let mut st = clean_state();
        st.xmm[0] = ins_dst;
        st.xmm[1] = ins_src;
        cases.push(X86TestCase::asm(
            "wave2a_sse41",
            format!("insertps_rr_i{imm:02x}"),
            format!("insertps xmm0, xmm1, {imm}"),
            st,
        ));
    }
    // 4-byte memory INSERTPS at page boundary (countS bits [7:6] = 3 must be ignored for mem!)
    for &imm in &[0x20u8, 0xe4, 0xf8] {
        let baddr = X86_DATA_END - 4;
        let mut st = clean_state();
        st.xmm[0] = ins_dst;
        st.set_gpr(reg::RSI, baddr);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse41",
                format!("insertps_rm_boundary_i{imm:02x}"),
                format!("insertps xmm0, dword ptr [rsi], {imm}"),
                st,
            )
            .with_mem(baddr, 0x4120_0000u32.to_le_bytes().to_vec()),
        );
    }

    // 3i. EXTRACTPS (reg dual-fill & 4B mem at interior + page boundary)
    for &imm in &[0u8, 1, 2, 3, 7] {
        let mut st = filled_state(true);
        st.xmm[0] = pack_u32([0x1122_3344, 0x5566_7788, 0x99aa_bbcc, 0xddee_ff01]);
        cases.push(X86TestCase::asm(
            "wave2a_sse41",
            format!("extractps_r32_i{imm}"),
            format!("extractps eax, xmm0, {imm}"),
            st,
        ));
    }
    {
        let baddr = X86_DATA_END - 4;
        let mut st = clean_state();
        st.xmm[11] = pack_u32([0x1122_3344, 0x5566_7788, 0x99aa_bbcc, 0xddee_ff01]);
        st.set_gpr(reg::RDI, baddr);
        let mut tc = X86TestCase::asm(
            "wave2a_sse41",
            "extractps_mr_boundary_4b",
            "extractps dword ptr [rdi], xmm11, 2",
            st,
        )
        .with_mem(baddr, vec![0xcc; 4]);
        tc.watch.push((baddr, 4));
        cases.push(tc);
    }

    // 3j. ROUNDSS / ROUNDSD / ROUNDPS / ROUNDPD (all 4 modes + MXCSR override + PE suppress + NaN/±0.0)
    let f32_round_vecs: &[(&str, u128)] = &[
        (
            "halves",
            pack_u32([
                0x3f00_0000, // +0.5
                0xbf00_0000, // -0.5
                0x3fc0_0000, // +1.5
                0xbfc0_0000, // -1.5
            ]),
        ),
        (
            "fracs_zeros",
            pack_u32([
                0x0000_0000, // +0.0
                0x8000_0000, // -0.0
                0x3e80_0000, // +0.25
                0xbe80_0000, // -0.25
            ]),
        ),
        (
            "specials",
            pack_u32([
                0x7f80_0000, // +Inf
                0xff80_0000, // -Inf
                0x7fc0_0042, // +QNaN
                0x7f80_0013, // +SNaN
            ]),
        ),
        (
            "neg_nans",
            pack_u32([
                0xffc0_0042, // -QNaN
                0xff80_0013, // -SNaN
                0xffc0_1234, // -QNaN payload
                0xff80_5678, // -SNaN payload
            ]),
        ),
        (
            "subs_big",
            pack_u32([
                0x0000_0001, // +min_sub
                0x8000_0001, // -min_sub
                0x4b00_0000, // 2^23 (already integral)
                0xc020_0000, // -2.5
            ]),
        ),
    ];
    let f64_round_vecs: &[(&str, u128)] = &[
        ("halves_p", pack_u64([0x3fe0_0000_0000_0000, 0x3ff8_0000_0000_0000])), // +0.5, +1.5
        ("halves_n", pack_u64([0xbfe0_0000_0000_0000, 0xbff8_0000_0000_0000])), // -0.5, -1.5
        ("zeros", pack_u64([0x0000_0000_0000_0000, 0x8000_0000_0000_0000])),    // +0.0, -0.0
        ("fracs", pack_u64([0x3fd0_0000_0000_0000, 0xbfd0_0000_0000_0000])),    // +0.25, -0.25
        ("inf", pack_u64([0x7ff0_0000_0000_0000, 0xfff0_0000_0000_0000])),      // +Inf, -Inf
        ("nans", pack_u64([0x7ff8_0000_0000_0042, 0x7ff0_0000_0000_0013])),     // +QNaN, +SNaN
        ("neg_nans", pack_u64([0xfff8_0000_0000_0042, 0xfff0_0000_0000_0013])), // -QNaN, -SNaN
        ("subs", pack_u64([0x0000_0000_0000_0001, 0x8000_0000_0000_0001])),     // +min_sub, -min_sub
    ];
    // imm8: 0..=3 (RNE/RD/RU/RTZ with PE), 0x08..=0x0b (PE suppressed), 0x04 (MXCSR.RC), 0x0c (MXCSR.RC + suppress PE)
    for &imm in &[0x00u8, 0x01, 0x02, 0x03, 0x08, 0x09, 0x0a, 0x0b] {
        for &(vtag, v) in f32_round_vecs {
            let mut st = clean_state();
            st.xmm[0] = 0xdead_beef_cafe_babe_1122_3344_5566_7788u128;
            st.xmm[1] = v;
            cases.push(X86TestCase::asm(
                "wave2a_sse41",
                format!("roundps_{vtag}_i{imm:02x}"),
                format!("roundps xmm0, xmm1, {imm}"),
                st,
            ));
        }
        for &(vtag, v) in f64_round_vecs {
            let mut st = clean_state();
            st.xmm[0] = 0xdead_beef_cafe_babe_1122_3344_5566_7788u128;
            st.xmm[1] = v;
            cases.push(X86TestCase::asm(
                "wave2a_sse41",
                format!("roundpd_{vtag}_i{imm:02x}"),
                format!("roundpd xmm0, xmm1, {imm}"),
                st,
            ));
        }
    }
    // Scalar ROUNDSS / ROUNDSD (verify upper lanes preserved + exact-width page-boundary mem!)
    for &(vtag, v) in &[
        ("p0p5", 0x3f00_0000u32),
        ("n0p5", 0xbf00_0000),
        ("n1p5", 0xbfc0_0000),
        ("nzero", 0x8000_0000),
        ("qnan", 0x7fc0_0042),
        ("snan", 0x7f80_0013),
        ("nqnan", 0xffc0_0042),
        ("nsnan", 0xff80_0013),
        ("min_sub", 0x0000_0001),
    ] {
        for &imm in &[0x00u8, 0x01, 0x02, 0x03, 0x09] {
            let mut st = clean_state();
            st.xmm[0] = 0xaaaa_bbbb_cccc_dddd_eeee_ffff_0000_0000u128;
            st.xmm[1] = (0x1234_5678_9abc_def0_1111_2222u128 << 32) | (v as u128);
            cases.push(X86TestCase::asm(
                "wave2a_sse41",
                format!("roundss_{vtag}_i{imm:02x}"),
                format!("roundss xmm0, xmm1, {imm}"),
                st,
            ));
        }
    }
    for &(vtag, v) in &[
        ("p0p5", 0x3fe0_0000_0000_0000u64),
        ("n0p5", 0xbfe0_0000_0000_0000),
        ("n1p5", 0xbff8_0000_0000_0000),
        ("nzero", 0x8000_0000_0000_0000),
        ("qnan", 0x7ff8_0000_0000_0042),
        ("snan", 0x7ff0_0000_0000_0013),
        ("nqnan", 0xfff8_0000_0000_0042),
        ("nsnan", 0xfff0_0000_0000_0013),
        ("min_sub", 0x0000_0000_0000_0001),
    ] {
        for &imm in &[0x00u8, 0x01, 0x02, 0x03, 0x0a] {
            let mut st = clean_state();
            st.xmm[0] = 0xaaaa_bbbb_cccc_dddd_0000_0000_0000_0000u128;
            st.xmm[1] = (0x1234_5678_9abc_def0u128 << 64) | (v as u128);
            cases.push(X86TestCase::asm(
                "wave2a_sse41",
                format!("roundsd_{vtag}_i{imm:02x}"),
                format!("roundsd xmm0, xmm1, {imm}"),
                st,
            ));
        }
    }
    // MXCSR.RC override (imm[2]=1 -> 0x04 and 0x0c) across all 4 MXCSR rounding modes!
    for &(rname, rc_bits) in &[
        ("rne", 0x0000u32),
        ("rd", 0x2000),
        ("ru", 0x4000),
        ("rtz", 0x6000),
    ] {
        for &imm in &[0x04u8, 0x0c] {
            for &(op, vec_val) in &[
                ("roundps", f32_round_vecs[0].1),
                ("roundpd", f64_round_vecs[1].1),
                ("roundss", f32_round_vecs[0].1),
                ("roundsd", f64_round_vecs[1].1),
            ] {
                let mut st = clean_state();
                st.mxcsr = MXCSR_DEFAULT | rc_bits;
                st.xmm[0] = 0xfeed_face_cafe_babe_1234_5678_9abc_def0u128;
                st.xmm[1] = vec_val;
                cases.push(X86TestCase::asm(
                    "wave2a_sse41",
                    format!("{op}_mxcsr_{rname}_i{imm:02x}"),
                    format!("{op} xmm0, xmm1, {imm}"),
                    st,
                ));
            }
        }
    }
    // Memory forms for ROUND{SS,SD,PS,PD} + unaligned #GP on ROUNDPS/ROUNDPD
    {
        let b4 = X86_DATA_END - 4;
        let mut st_ss = clean_state();
        st_ss.xmm[0] = 0xaaaa_bbbb_cccc_dddd_eeee_ffff_0000_0000u128;
        st_ss.set_gpr(reg::RSI, b4);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse41",
                "roundss_rm_boundary_4b",
                "roundss xmm0, dword ptr [rsi], 1",
                st_ss,
            )
            .with_mem(b4, 0xbfc0_0000u32.to_le_bytes().to_vec()),
        );

        let b8 = X86_DATA_END - 8;
        let mut st_sd = clean_state();
        st_sd.xmm[0] = 0xaaaa_bbbb_cccc_dddd_0000_0000_0000_0000u128;
        st_sd.set_gpr(reg::RSI, b8);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse41",
                "roundsd_rm_boundary_8b",
                "roundsd xmm0, qword ptr [rsi], 2",
                st_sd,
            )
            .with_mem(b8, 0xbff8_0000_0000_0000u64.to_le_bytes().to_vec()),
        );

        let mut st_ps = clean_state();
        st_ps.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse41",
                "roundps_rm_aligned",
                "roundps xmm0, xmmword ptr [rsi], 3",
                st_ps,
            )
            .with_mem(X86_DATA_BASE + 0x10, f32_round_vecs[0].1.to_le_bytes().to_vec()),
        );

        let mut st_gp = clean_state();
        st_gp.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse41",
                "roundps_unaligned_gp",
                "roundps xmm0, xmmword ptr [rsi + 4], 0",
                st_gp,
            )
            .with_gp_sigsegv(),
        );
    }

    // 3k. MOVNTDQA (aligned & unaligned #GP)
    {
        let payload = 0xdead_beef_cafe_babe_0123_4567_89ab_cdefu128;
        let mut st = clean_state();
        st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse41",
                "movntdqa_aligned",
                "movntdqa xmm0, xmmword ptr [rsi]",
                st,
            )
            .with_mem(X86_DATA_BASE + 0x10, payload.to_le_bytes().to_vec()),
        );
        let mut st_hi = clean_state();
        st_hi.set_gpr(reg::RSI, X86_DATA_BASE + 0x20);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse41",
                "movntdqa_aligned_hi",
                "movntdqa xmm11, xmmword ptr [rsi]",
                st_hi,
            )
            .with_mem(X86_DATA_BASE + 0x20, payload.to_le_bytes().to_vec()),
        );
        for &(tag, off) in &[("movntdqa_unaligned_4_gp", 4u64), ("movntdqa_unaligned_1_gp", 1)] {
            let mut st_gp = clean_state();
            st_gp.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
            cases.push(
                X86TestCase::asm(
                    "wave2a_sse41",
                    tag,
                    format!("movntdqa xmm0, xmmword ptr [rsi + {off}]"),
                    st_gp,
                )
                .with_gp_sigsegv(),
            );
        }
    }
}

// ============================================================================
// 4. SSE4.2 (`PCMPGTQ`, `CRC32`, `PCMP*STR*`)
// ============================================================================

fn add_sse42_cases(cases: &mut Vec<X86TestCase>) {
    // 4a. PCMPGTQ (signed 64-bit comparison)
    let pcmpgtq_pairs: &[(&str, u128, u128)] = &[
        ("min_vs_max", pack_i64([i64::MIN, i64::MAX]), pack_i64([i64::MAX, i64::MIN])),
        ("neg1_vs_zero", pack_i64([-1, 0]), pack_i64([0, -1])),
        ("equal", pack_i64([i64::MIN, 0x1234_5678_9abc_def0]), pack_i64([i64::MIN, 0x1234_5678_9abc_def0])),
        ("lsb_diff", pack_i64([0x1000_0000_0000_0001, -2]), pack_i64([0x1000_0000_0000_0000, -1])),
    ];
    for &(tag, a, b) in pcmpgtq_pairs {
        let mut st = clean_state();
        st.xmm[0] = a;
        st.xmm[1] = b;
        cases.push(X86TestCase::asm(
            "wave2a_sse42",
            format!("pcmpgtq_rr_{tag}"),
            "pcmpgtq xmm0, xmm1",
            st,
        ));
    }
    {
        let mut st_m = clean_state();
        st_m.xmm[8] = pcmpgtq_pairs[0].1;
        st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse42",
                "pcmpgtq_rm_hi",
                "pcmpgtq xmm8, xmmword ptr [rsi]",
                st_m,
            )
            .with_mem(X86_DATA_BASE + 0x10, pcmpgtq_pairs[0].2.to_le_bytes().to_vec()),
        );
        let mut st_gp = clean_state();
        st_gp.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse42",
                "pcmpgtq_unaligned_gp",
                "pcmpgtq xmm0, xmmword ptr [rsi + 8]",
                st_gp,
            )
            .with_gp_sigsegv(),
        );
    }

    // 4b. CRC32 (all 5 encodings: r32/m8, r64/m8, r32/m16 [66 F2], r32/m32, r64/m64; reg & boundary mem)
    let crc_inputs: &[(&str, u64, u64)] = &[
        ("zero", 0, 0),
        ("ones", u64::MAX, u64::MAX),
        ("seed_poly", 0xdead_beef_ffff_ffff, 0x0123_4567_89ab_cdef),
        ("hi_dst_cleared", 0xffff_ffff_1234_5678, 0x82f6_3b78_1edc_6f41),
    ];
    let crc_reg_forms: &[(&str, &str)] = &[
        ("r32_r8_bl", "crc32 eax, bl"),
        ("r32_r8_bh", "crc32 eax, bh"),
        ("r32_r8_hi", "crc32 r8d, r9b"),
        ("r64_r8_bl", "crc32 rax, bl"),
        ("r64_r8_sil", "crc32 rax, sil"),
        ("r64_r8_hi", "crc32 r8, r9b"),
        ("r32_r16", "crc32 eax, bx"),
        ("r32_r16_hi", "crc32 r8d, r9w"),
        ("r32_r32", "crc32 eax, ebx"),
        ("r32_r32_hi", "crc32 r8d, r9d"),
        ("r64_r64", "crc32 rax, rbx"),
        ("r64_r64_hi", "crc32 r8, r9"),
    ];
    for &(ftag, asm) in crc_reg_forms {
        for &(vtag, init_dst, src_val) in crc_inputs {
            // Keep high-reg forms focused on 2 representative inputs to avoid redundant bloat.
            if ftag.ends_with("_hi") && !matches!(vtag, "seed_poly" | "hi_dst_cleared") {
                continue;
            }
            let mut st = filled_state(true);
            st.set_gpr(reg::RAX, init_dst);
            st.set_gpr(reg::R8, init_dst);
            st.set_gpr(reg::RBX, src_val);
            st.set_gpr(reg::RSI, src_val);
            st.set_gpr(reg::R9, src_val);
            st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK | RFLAGS_DF;
            cases.push(X86TestCase::asm(
                "wave2a_sse42",
                format!("crc32_{ftag}_{vtag}"),
                asm,
                st,
            ));
        }
    }
    // Exact-width page-boundary memory forms for all 5 CRC32 encodings!
    let crc_mem_forms: &[(&str, &str, usize)] = &[
        ("r32_m8", "crc32 eax, byte ptr [rsi]", 1),
        ("r64_m8", "crc32 rax, byte ptr [rsi]", 1),
        ("r32_m16", "crc32 eax, word ptr [rsi]", 2),
        ("r32_m32", "crc32 eax, dword ptr [rsi]", 4),
        ("r64_m64", "crc32 rax, qword ptr [rsi]", 8),
    ];
    for &(ftag, asm, width) in crc_mem_forms {
        for &(vtag, init_dst, src_val) in &crc_inputs[2..] {
            let baddr = X86_DATA_END - width as u64;
            let data = src_val.to_le_bytes()[..width].to_vec();
            let mut st = filled_state(true);
            st.set_gpr(reg::RAX, init_dst);
            st.set_gpr(reg::RSI, baddr);
            st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK;
            cases.push(
                X86TestCase::asm(
                    "wave2a_sse42",
                    format!("crc32_{ftag}_boundary_{vtag}"),
                    asm,
                    st,
                )
                .with_mem(baddr, data),
            );
        }
    }

    // 4c. PCMPESTRI / PCMPESTRM / PCMPISTRI / PCMPISTRM
    // imm8 bits:
    //   [1:0]: 0=ub, 1=uw, 2=sb, 3=sw
    //   [3:2]: 0=equal_any, 1=ranges, 2=equal_each, 3=equal_ordered
    //   [5:4]: 0=pos, 1=neg, 2=masked_pos, 3=masked_neg
    //   [6]:   0=LSB / bitmask, 1=MSB / unit-mask
    let str_a_ascii = pack_u8(*b"aeiouAEIOU012345");
    let str_b_ascii = pack_u8(*b"hello_world_1234");
    let str_range_u = pack_u8([b'a', b'z', b'0', b'9', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    let str_range_s = pack_i8([-10, 10, 50, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    let str_signed_b = pack_i8([-20, -10, 0, 10, 11, 50, 75, 100, 101, -128, 127, 5, -5, 60, -1, 0]);
    let str_needle = pack_u8(*b"abc\0xxxxxxxxxxxx");
    let str_haystack = pack_u8(*b"xxab_abc_ab\0zzzz");
    let str_haystack_edge = pack_u8(*b"zzzzzzzzzzzzzzab"); // partial match at tail!
    let str_words_a = pack_u16([0x0041, 0x0042, 0x8000, 0x7fff, 0x0000, 0x1234, 0x5678, 0xffff]);
    let str_words_b = pack_u16([0x0040, 0x0041, 0x0042, 0x8000, 0x7fff, 0xff00, 0x0000, 0x0041]);
    let str_words_range = pack_i16([-100, 100, 1000, 2000, 0, 0, 0, 0]);
    let str_words_sdata = pack_i16([-200, -100, 0, 100, 101, 1500, 2001, 0]);

    // Matrix of (label, xmm1, xmm2, eax_len, edx_len, imm8) run across BOTH PCMPESTRI & PCMPESTRM!
    let estri_matrix: &[(&str, u128, u128, u64, u64, u8)] = &[
        // Aggregation mode 0: Equal Any (ub, sb, uw, sw; pos/neg/masked_neg; LSB/MSB)
        ("eq_any_ub_pos_lsb", str_a_ascii, str_b_ascii, 10, 16, 0x00),
        ("eq_any_ub_pos_msb", str_a_ascii, str_b_ascii, 10, 16, 0x40),
        ("eq_any_ub_neg_lsb", str_a_ascii, str_b_ascii, 10, 12, 0x10),
        ("eq_any_ub_mneg_msb", str_a_ascii, str_b_ascii, 10, 12, 0x70),
        ("eq_any_ub_mpos_lsb", str_a_ascii, str_b_ascii, 10, 12, 0x20),
        ("eq_any_uw_pos_lsb", str_words_a, str_words_b, 4, 6, 0x01),
        ("eq_any_uw_mneg_msb", str_words_a, str_words_b, 4, 6, 0x71),
        ("eq_any_sb_pos_lsb", str_range_s, str_signed_b, 4, 15, 0x02),
        ("eq_any_sw_neg_msb", str_words_a, str_words_b, 4, 8, 0x53),
        // Aggregation mode 1: Ranges (unsigned & signed bytes/words)
        ("ranges_ub_pos_lsb", str_range_u, str_b_ascii, 4, 16, 0x04),
        ("ranges_ub_neg_msb", str_range_u, str_b_ascii, 4, 14, 0x54),
        ("ranges_ub_mneg_lsb", str_range_u, str_b_ascii, 4, 12, 0x34),
        ("ranges_sb_pos_lsb", str_range_s, str_signed_b, 4, 15, 0x06),
        ("ranges_sb_pos_msb", str_range_s, str_signed_b, 4, 15, 0x46),
        ("ranges_sw_pos_lsb", str_words_range, str_words_sdata, 4, 7, 0x07),
        ("ranges_sw_mneg_msb", str_words_range, str_words_sdata, 4, 7, 0x77),
        // Aggregation mode 2: Equal Each
        ("eq_each_ub_pos_lsb", str_b_ascii, str_b_ascii, 16, 16, 0x08),
        ("eq_each_ub_neg_lsb", str_a_ascii, str_b_ascii, 10, 12, 0x18),
        ("eq_each_ub_mneg_msb", str_a_ascii, str_b_ascii, 10, 12, 0x78),
        ("eq_each_uw_pos_msb", str_words_a, str_words_b, 6, 6, 0x49),
        // Aggregation mode 3: Equal Ordered (substring)
        ("eq_ord_ub_match_lsb", str_needle, str_haystack, 3, 11, 0x0c),
        ("eq_ord_ub_match_msb", str_needle, str_haystack, 3, 11, 0x4c),
        ("eq_ord_ub_tail_partial", str_needle, str_haystack_edge, 3, 16, 0x0c),
        ("eq_ord_ub_mneg_lsb", str_needle, str_haystack, 3, 11, 0x3c),
        ("eq_ord_uw_pos_lsb", str_words_a, str_words_b, 2, 6, 0x0d),
        // Boundary lengths: EAX=0, EDX=0, both 0, negative lengths, i32::MIN, oversized!
        ("len_eax0_eq_any", str_a_ascii, str_b_ascii, 0, 8, 0x00),
        ("len_eax0_eq_each_neg", str_a_ascii, str_b_ascii, 0, 8, 0x18),
        ("len_eax0_eq_ord", str_a_ascii, str_b_ascii, 0, 8, 0x0c),
        ("len_edx0_eq_any", str_a_ascii, str_b_ascii, 8, 0, 0x00),
        ("len_edx0_mneg", str_a_ascii, str_b_ascii, 8, 0, 0x30),
        ("len_both0_eq_each", str_a_ascii, str_b_ascii, 0, 0, 0x08),
        ("len_both0_eq_ord", str_a_ascii, str_b_ascii, 0, 0, 0x0c),
        ("len_neg_abs", str_needle, str_haystack, (-3i32 as u32) as u64, (-11i32 as u32) as u64, 0x0c),
        ("len_i32min_clamp", str_a_ascii, str_b_ascii, 0x8000_0000, 0x8000_0000, 0x00),
        ("len_oversized", str_a_ascii, str_b_ascii, 100, 200, 0x08),
        // High 32 bits of RAX/RDX non-zero: 32-bit PCMPESTR* MUST ignore upper 32 bits (sees 0)!
        ("len32_hi_bits_ignored", str_a_ascii, str_b_ascii, 0x0000_0001_0000_0000, 0x0000_0002_0000_0005, 0x00),
    ];

    for &(tag, a, b, eax, edx, imm) in estri_matrix {
        for &op in &["pcmpestri", "pcmpestrm"] {
            let mut st = clean_state();
            st.xmm[0] = 0xdead_beef_cafe_babe_1122_3344_5566_7788u128;
            st.xmm[1] = a;
            st.xmm[2] = b;
            st.set_gpr(reg::RAX, eax);
            st.set_gpr(reg::RDX, edx);
            st.set_gpr(reg::RCX, 0xdead_beef_cafe_babe);
            st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK | RFLAGS_DF;
            cases.push(X86TestCase::asm(
                "wave2a_sse42",
                format!("{op}_{tag}"),
                format!("{op} xmm1, xmm2, {imm}"),
                st,
            ));
        }
    }

    // REX.W = 1 64-bit explicit lengths (`66 48 0F 3A 61 CA imm` = pcmpestri xmm1, xmm2, imm;
    // `66 48 0F 3A 60 CA imm` = pcmpestrm xmm1, xmm2, imm).
    for &(tag, rax, rdx, imm) in &[
        ("hi32_nonzero_clamped", 0x0000_0001_0000_0000u64, 0x0000_0000_0000_0008u64, 0x00u8),
        ("i64min_clamp", 0x8000_0000_0000_0000u64, (-4i64) as u64, 0x08u8),
        ("neg64_abs", (-3i64) as u64, (-11i64) as u64, 0x0cu8),
        ("word_hi32_nonzero", 0x0000_0001_0000_0000u64, 4u64, 0x01u8),
    ] {
        for &(op, op3) in &[("pcmpestri_rexw", 0x61u8), ("pcmpestrm_rexw", 0x60u8)] {
            let mut st = clean_state();
            st.xmm[0] = 0xfeed_face_cafe_babe_0000_1111_2222_3333u128;
            st.xmm[1] = str_needle;
            st.xmm[2] = str_haystack;
            st.set_gpr(reg::RAX, rax);
            st.set_gpr(reg::RDX, rdx);
            st.set_gpr(reg::RCX, 0xdead_beef_cafe_babe);
            st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK;
            cases.push(X86TestCase::bytes(
                "wave2a_sse42",
                format!("{op}_{tag}"),
                vec![0x66, 0x48, 0x0f, 0x3a, op3, 0xca, imm],
                st,
            ));
        }
    }

    // Implicit-length PCMPISTRI / PCMPISTRM (null-terminated bytes & words, full 16B/8W without NUL,
    // NUL at index 0, word containing single 0x00 byte that is NOT a word NUL!)
    let str_empty_nul = pack_u8(*b"\0abcdefghijklmno");
    let str_nul_at_15 = pack_u8(*b"abcdefghijklmno\0");
    let str_word_non_nul_00byte =
        pack_u16([0x0041, 0x4100, 0x0001, 0x0100, 0x0000, 0x0041, 0x0042, 0x0043]);
    let istri_matrix: &[(&str, u128, u128, u8)] = &[
        ("eq_any_nul_ub", str_needle, str_haystack, 0x00),
        ("eq_any_nul_ub_msb", str_needle, str_haystack, 0x40),
        ("eq_any_nul_ub_mneg", str_needle, str_haystack, 0x30),
        ("eq_any_empty_a", str_empty_nul, str_haystack, 0x00),
        ("eq_any_empty_b", str_needle, str_empty_nul, 0x10),
        ("eq_any_both_empty", str_empty_nul, str_empty_nul, 0x08),
        ("eq_any_no_nul", str_a_ascii, str_b_ascii, 0x00),
        ("eq_any_nul_at_15", str_a_ascii, str_nul_at_15, 0x00),
        ("ranges_nul_ub", str_range_u, str_haystack, 0x04),
        ("ranges_nul_sb", str_range_s, str_signed_b, 0x06),
        ("eq_each_nul_ub", str_haystack, str_haystack, 0x08),
        ("eq_each_nul_mneg", str_needle, str_haystack, 0x38),
        ("eq_ord_nul_match_lsb", str_needle, str_haystack, 0x0c),
        ("eq_ord_nul_match_msb", str_needle, str_haystack, 0x4c),
        ("eq_ord_tail_no_nul", str_needle, str_haystack_edge, 0x0c),
        // Word mode: 0x0041 and 0x4100 must NOT terminate string; only 0x0000 terminates!
        ("word_00byte_not_nul_eq_any", str_words_a, str_word_non_nul_00byte, 0x01),
        ("word_00byte_not_nul_eq_each", str_word_non_nul_00byte, str_word_non_nul_00byte, 0x49),
        ("word_signed_ranges_nul", str_words_range, str_words_sdata, 0x07),
        ("word_eq_ord_nul", str_words_a, str_words_b, 0x0d),
    ];
    for &(tag, a, b, imm) in istri_matrix {
        for &op in &["pcmpistri", "pcmpistrm"] {
            let mut st = clean_state();
            st.xmm[0] = 0xdead_beef_cafe_babe_1122_3344_5566_7788u128;
            st.xmm[1] = a;
            st.xmm[2] = b;
            st.set_gpr(reg::RCX, 0xdead_beef_cafe_babe);
            st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK | RFLAGS_DF;
            cases.push(X86TestCase::asm(
                "wave2a_sse42",
                format!("{op}_{tag}"),
                format!("{op} xmm1, xmm2, {imm}"),
                st,
            ));
        }
    }

    // Memory forms for PCMP*STR*: Intel SDM Vol. 2B explicitly specifies that PCMP*STR*
    // does NOT fault `#GP` on unaligned 16-byte memory operands (Type 4 exception class
    // with no 16B alignment check)!
    {
        let mut st_m = clean_state();
        st_m.xmm[1] = str_needle;
        st_m.set_gpr(reg::RAX, 3);
        st_m.set_gpr(reg::RDX, 11);
        st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse42",
                "pcmpestri_rm_aligned",
                "pcmpestri xmm1, xmmword ptr [rsi], 0x0c",
                st_m,
            )
            .with_mem(X86_DATA_BASE + 0x10, str_haystack.to_le_bytes().to_vec()),
        );

        let mut st_eu = clean_state();
        st_eu.xmm[1] = str_needle;
        st_eu.set_gpr(reg::RAX, 3);
        st_eu.set_gpr(reg::RDX, 11);
        st_eu.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse42",
                "pcmpestri_rm_unaligned",
                "pcmpestri xmm1, xmmword ptr [rsi + 3], 0x0c",
                st_eu,
            )
            .with_mem(X86_DATA_BASE + 0x13, str_haystack.to_le_bytes().to_vec()),
        );

        let mut st_iu = clean_state();
        st_iu.xmm[1] = str_needle;
        st_iu.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse42",
                "pcmpistri_rm_unaligned",
                "pcmpistri xmm1, xmmword ptr [rsi + 2], 0x00",
                st_iu,
            )
            .with_mem(X86_DATA_BASE + 0x12, str_haystack.to_le_bytes().to_vec()),
        );
    }
}

// ============================================================================
// 5. SSE1 / SSE2 / SSE3 Packed FP, Conversions, Shuffles, Half-Moves, Non-Temporal
// ============================================================================

fn add_sse123_fp_shuf_nt_cases(cases: &mut Vec<X86TestCase>) {
    // 5a. Packed FP arithmetic: ADD/SUB/MUL/DIV/SQRT/MIN/MAX PS & PD (normal, ±0.0, subnormals, Inf, QNaN, SNaN)
    let ps_pairs: &[(&str, u128, u128)] = &[
        (
            "normals",
            pack_u32([0x3fc0_0000, 0xc020_0000, 0x4080_0000, 0xbe80_0000]), // +1.5, -2.5, +4.0, -0.25
            pack_u32([0x4000_0000, 0x3f80_0000, 0xbf00_0000, 0x4040_0000]), // +2.0, +1.0, -0.5, +3.0
        ),
        (
            "signed_zeros",
            pack_u32([0x0000_0000, 0x0000_0000, 0x8000_0000, 0x8000_0000]), // +0, +0, -0, -0
            pack_u32([0x0000_0000, 0x8000_0000, 0x0000_0000, 0x8000_0000]), // +0, -0, +0, -0
        ),
        (
            "nans_infs",
            pack_u32([0x7fc0_0042, 0x3f80_0000, 0x7f80_0000, 0x7f80_0013]), // QNaN, +1, +Inf, SNaN
            pack_u32([0x3f80_0000, 0x7fc0_0099, 0xff80_0000, 0x3f80_0000]), // +1, QNaN, -Inf, +1
        ),
        (
            "neg_nans",
            pack_u32([0xffc0_0042, 0x3f80_0000, 0xff80_0013, 0xffc0_0011]), // -QNaN, +1, -SNaN, -QNaN
            pack_u32([0x3f80_0000, 0xffc0_0099, 0x3f80_0000, 0xff80_0022]), // +1, -QNaN, +1, -SNaN
        ),
        (
            "subs_overflow",
            pack_u32([0x0000_0001, 0x8000_0001, 0x7f7f_ffff, 0x3f80_0000]), // +min_sub, -min_sub, max_fin, +1
            pack_u32([0x0000_0001, 0x0000_0000, 0x7f7f_ffff, 0x0000_0000]), // +min_sub, +0, max_fin, +0
        ),
    ];
    let pd_pairs: &[(&str, u128, u128)] = &[
        (
            "normals",
            pack_u64([0x3ff8_0000_0000_0000, 0xc004_0000_0000_0000]), // +1.5, -2.5
            pack_u64([0x4000_0000_0000_0000, 0xbff0_0000_0000_0000]), // +2.0, -1.0
        ),
        (
            "signed_zeros",
            pack_u64([0x0000_0000_0000_0000, 0x8000_0000_0000_0000]), // +0, -0
            pack_u64([0x8000_0000_0000_0000, 0x0000_0000_0000_0000]), // -0, +0
        ),
        (
            "nans_infs",
            pack_u64([0x7ff8_0000_0000_0042, 0x7ff0_0000_0000_0000]), // QNaN, +Inf
            pack_u64([0x3ff0_0000_0000_0000, 0xfff0_0000_0000_0000]), // +1.0, -Inf
        ),
        (
            "snan_sub",
            pack_u64([0x7ff0_0000_0000_0013, 0x0000_0000_0000_0001]), // SNaN, +min_sub
            pack_u64([0x3ff0_0000_0000_0000, 0x8000_0000_0000_0001]), // +1.0, -min_sub
        ),
        (
            "neg_nans",
            pack_u64([0xfff8_0000_0000_0042, 0xfff0_0000_0000_0013]), // -QNaN, -SNaN
            pack_u64([0x3ff0_0000_0000_0000, 0xfff8_0000_0000_0099]), // +1.0, -QNaN
        ),
    ];

    for &op in &["addps", "subps", "mulps", "divps", "sqrtps", "minps", "maxps"] {
        for &(tag, a, b) in ps_pairs {
            let mut st = clean_state();
            st.xmm[0] = a;
            st.xmm[1] = b;
            cases.push(X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                format!("{op}_rr_{tag}"),
                format!("{op} xmm0, xmm1"),
                st,
            ));
            if tag == "normals" {
                let mut st_m = clean_state();
                st_m.xmm[0] = a;
                st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
                cases.push(
                    X86TestCase::asm(
                        "wave2a_sse_fp_shuf_nt",
                        format!("{op}_rm"),
                        format!("{op} xmm0, xmmword ptr [rsi]"),
                        st_m,
                    )
                    .with_mem(X86_DATA_BASE + 0x10, b.to_le_bytes().to_vec()),
                );
            }
        }
    }
    for &op in &["addpd", "subpd", "mulpd", "divpd", "sqrtpd", "minpd", "maxpd"] {
        for &(tag, a, b) in pd_pairs {
            let mut st = clean_state();
            st.xmm[0] = a;
            st.xmm[1] = b;
            cases.push(X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                format!("{op}_rr_{tag}"),
                format!("{op} xmm0, xmm1"),
                st,
            ));
            if tag == "normals" {
                let mut st_m = clean_state();
                st_m.xmm[0] = a;
                st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
                cases.push(
                    X86TestCase::asm(
                        "wave2a_sse_fp_shuf_nt",
                        format!("{op}_rm"),
                        format!("{op} xmm0, xmmword ptr [rsi]"),
                        st_m,
                    )
                    .with_mem(X86_DATA_BASE + 0x10, b.to_le_bytes().to_vec()),
                );
            }
        }
    }
    // Packed FP rounding modes (RD/RU/RTZ) + SQRT negative input + unaligned #GP
    for &(rname, rc_bits) in &[("rd", 0x2000u32), ("ru", 0x4000), ("rtz", 0x6000)] {
        for &(op, a, b) in &[
            ("divps", ps_pairs[0].1, ps_pairs[0].2),
            ("divpd", pd_pairs[0].1, pd_pairs[0].2),
        ] {
            let mut st = clean_state();
            st.mxcsr = MXCSR_DEFAULT | rc_bits;
            st.xmm[0] = a;
            st.xmm[1] = b;
            cases.push(X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                format!("{op}_{rname}"),
                format!("{op} xmm0, xmm1"),
                st,
            ));
        }
    }
    {
        let mut st_neg = clean_state();
        st_neg.xmm[1] = pack_u32([0x8000_0000, 0xbf80_0000, 0x4080_0000, 0x7f80_0000]);
        cases.push(X86TestCase::asm(
            "wave2a_sse_fp_shuf_nt",
            "sqrtps_neg_zero_and_neg1",
            "sqrtps xmm0, xmm1",
            st_neg,
        ));
        let mut st_gp = clean_state();
        st_gp.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                "addps_unaligned_gp",
                "addps xmm0, xmmword ptr [rsi + 4]",
                st_gp,
            )
            .with_gp_sigsegv(),
        );
    }

    // 5b. CMPPS & CMPPD: ALL 8 predicates (0..=7) + high imm bits ignored (0x82) across <, ==, >, ±0, QNaN, SNaN
    let cmpps_sets: &[(&str, u128, u128)] = &[
        (
            "ord_rel",
            pack_u32([0xbf80_0000, 0x0000_0000, 0x4000_0000, 0x0000_0001]), // -1, +0, +2, +min_sub
            pack_u32([0x3f80_0000, 0x8000_0000, 0x3f80_0000, 0x0000_0000]), // +1, -0, +1, +0
        ),
        (
            "nans",
            pack_u32([0x7fc0_0042, 0x3f80_0000, 0x7f80_0013, 0x7fc0_0001]), // QNaN, +1, SNaN, QNaN
            pack_u32([0x3f80_0000, 0x7fc0_0042, 0x3f80_0000, 0x7fc0_0002]), // +1, QNaN, +1, QNaN
        ),
    ];
    let cmppd_sets: &[(&str, u128, u128)] = &[
        (
            "lt_eq",
            pack_u64([0xbff0_0000_0000_0000, 0x0000_0000_0000_0000]), // -1, +0
            pack_u64([0x3ff0_0000_0000_0000, 0x8000_0000_0000_0000]), // +1, -0
        ),
        (
            "gt_qnan",
            pack_u64([0x4000_0000_0000_0000, 0x7ff8_0000_0000_0042]), // +2, QNaN
            pack_u64([0x3ff0_0000_0000_0000, 0x3ff0_0000_0000_0000]), // +1, +1
        ),
        (
            "snan_sub",
            pack_u64([0x7ff0_0000_0000_0013, 0x0000_0000_0000_0001]), // SNaN, +min_sub
            pack_u64([0x3ff0_0000_0000_0000, 0x0000_0000_0000_0000]), // +1, +0
        ),
    ];
    for &pred in &[0u8, 1, 2, 3, 4, 5, 6, 7, 0x82] {
        for &(tag, a, b) in cmpps_sets {
            let mut st = clean_state();
            st.xmm[0] = a;
            st.xmm[1] = b;
            cases.push(X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                format!("cmpps_p{pred:02x}_{tag}"),
                format!("cmpps xmm0, xmm1, {pred}"),
                st,
            ));
        }
        for &(tag, a, b) in cmppd_sets {
            let mut st = clean_state();
            st.xmm[0] = a;
            st.xmm[1] = b;
            cases.push(X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                format!("cmppd_p{pred:02x}_{tag}"),
                format!("cmppd xmm0, xmm1, {pred}"),
                st,
            ));
        }
    }
    {
        let mut st_m = clean_state();
        st_m.xmm[0] = cmpps_sets[0].1;
        st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                "cmpps_rm_p01",
                "cmpps xmm0, xmmword ptr [rsi], 1",
                st_m,
            )
            .with_mem(X86_DATA_BASE + 0x10, cmpps_sets[0].2.to_le_bytes().to_vec()),
        );
    }

    // 5c. Packed conversions:
    // CVTPS2PD (8B mem!), CVTPD2PS, CVTDQ2PS, CVTPS2DQ, CVTTPS2DQ, CVTDQ2PD (8B mem!), CVTPD2DQ, CVTTPD2DQ
    for &(tag, src) in &[
        ("norm_zeros", pack_u32([0x3fc0_0000, 0x8000_0000, 0xdead_beef, 0xcafe_babe])),
        ("sub_snan", pack_u32([0x0000_0001, 0x7f80_0013, 0, 0])),
        ("inf_qnan", pack_u32([0xff80_0000, 0x7fc0_0042, 0, 0])),
    ] {
        let mut st = filled_state(true);
        st.xmm[1] = src;
        cases.push(X86TestCase::asm(
            "wave2a_sse_fp_shuf_nt",
            format!("cvtps2pd_rr_{tag}"),
            "cvtps2pd xmm0, xmm1",
            st,
        ));
    }
    // CVTPS2PD 8-byte memory at page boundary!
    {
        let b8 = X86_DATA_END - 8;
        let mut st = filled_state(true);
        st.set_gpr(reg::RSI, b8);
        let mut data = Vec::with_capacity(8);
        data.extend_from_slice(&0x3fc0_0000u32.to_le_bytes());
        data.extend_from_slice(&0xbf80_0000u32.to_le_bytes());
        cases.push(
            X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                "cvtps2pd_rm_boundary_8b",
                "cvtps2pd xmm0, qword ptr [rsi]",
                st,
            )
            .with_mem(b8, data),
        );
    }

    // CVTPD2PS (verifying upper 64 bits ZEROED!)
    for &(tag, src, rc_bits) in &[
        ("norm_rne", pack_u64([0x3ff8_0000_0000_0000, 0x8000_0000_0000_0000]), 0x0000u32),
        ("ovf_unf_rd", pack_u64([0x7fef_ffff_ffff_ffff, 0x36a0_0000_0000_0000]), 0x2000),
        ("inf_snan", pack_u64([0xfff0_0000_0000_0000, 0x7ff0_0000_0000_0013]), 0x0000),
    ] {
        let mut st = filled_state(true);
        st.mxcsr = MXCSR_DEFAULT | rc_bits;
        st.xmm[1] = src;
        cases.push(X86TestCase::asm(
            "wave2a_sse_fp_shuf_nt",
            format!("cvtpd2ps_rr_{tag}"),
            "cvtpd2ps xmm0, xmm1",
            st,
        ));
    }
    {
        let mut st_m = filled_state(true);
        st_m.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                "cvtpd2ps_rm_aligned",
                "cvtpd2ps xmm0, xmmword ptr [rsi]",
                st_m,
            )
            .with_mem(
                X86_DATA_BASE + 0x10,
                pack_u64([0x3ff8_0000_0000_0000, 0xc004_0000_0000_0000])
                    .to_le_bytes()
                    .to_vec(),
            ),
        );
    }

    // CVTDQ2PS
    for &(tag, src, rc_bits) in &[
        ("edges_rne", pack_i32([0, 1, -1, i32::MIN]), 0x0000u32),
        ("inexact_ru", pack_i32([i32::MAX, 0x0100_0001, -0x0100_0001, 42]), 0x4000),
    ] {
        let mut st = clean_state();
        st.mxcsr = MXCSR_DEFAULT | rc_bits;
        st.xmm[1] = src;
        cases.push(X86TestCase::asm(
            "wave2a_sse_fp_shuf_nt",
            format!("cvtdq2ps_rr_{tag}"),
            "cvtdq2ps xmm0, xmm1",
            st,
        ));
    }

    // CVTPS2DQ & CVTTPS2DQ (including overflow 2^31 -> 0x8000_0000, exact -2^31, NaN, Inf, rounding modes)
    let f32_to_dq_vecs: &[(&str, u128)] = &[
        (
            "halves",
            pack_u32([0x3f00_0000, 0xbf00_0000, 0x3fc0_0000, 0xbfc0_0000]),
        ),
        (
            "bounds",
            pack_u32([
                0x4eff_ffff, // 2147483520.0 (max exact f32 < 2^31)
                0x4f00_0000, // 2^31 -> overflow indefinite 0x80000000 + IE
                0xcf00_0000, // -2^31 (exact i32::MIN!)
                0xcf00_0001, // < -2^31 -> overflow 0x80000000 + IE
            ]),
        ),
        (
            "specials",
            pack_u32([0x0000_0000, 0x8000_0000, 0x7f80_0000, 0x7fc0_0042]),
        ),
    ];
    for &op in &["cvtps2dq", "cvttps2dq"] {
        for &(tag, v) in f32_to_dq_vecs {
            let mut st = clean_state();
            st.xmm[1] = v;
            cases.push(X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                format!("{op}_rr_{tag}"),
                format!("{op} xmm0, xmm1"),
                st,
            ));
        }
    }
    for &(rname, rc_bits) in &[("rd", 0x2000u32), ("ru", 0x4000), ("rtz", 0x6000)] {
        let mut st = clean_state();
        st.mxcsr = MXCSR_DEFAULT | rc_bits;
        st.xmm[1] = f32_to_dq_vecs[0].1;
        cases.push(X86TestCase::asm(
            "wave2a_sse_fp_shuf_nt",
            format!("cvtps2dq_{rname}"),
            "cvtps2dq xmm0, xmm1",
            st,
        ));
    }

    // CVTDQ2PD (reg & 8-byte page-boundary mem!)
    {
        let mut st = filled_state(true);
        st.xmm[1] = pack_i32([i32::MIN, i32::MAX, -1, 0]);
        cases.push(X86TestCase::asm(
            "wave2a_sse_fp_shuf_nt",
            "cvtdq2pd_rr",
            "cvtdq2pd xmm0, xmm1",
            st,
        ));

        let b8 = X86_DATA_END - 8;
        let mut st_m = filled_state(true);
        st_m.set_gpr(reg::RSI, b8);
        let mut data = Vec::with_capacity(8);
        data.extend_from_slice(&(-42i32).to_le_bytes());
        data.extend_from_slice(&i32::MAX.to_le_bytes());
        cases.push(
            X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                "cvtdq2pd_rm_boundary_8b",
                "cvtdq2pd xmm0, qword ptr [rsi]",
                st_m,
            )
            .with_mem(b8, data),
        );
    }

    // CVTPD2DQ & CVTTPD2DQ (verifying upper 64 bits ZEROED!)
    let f64_to_dq_vecs: &[(&str, u128)] = &[
        ("halves", pack_u64([0x3ff8_0000_0000_0000, 0xbfe0_0000_0000_0000])), // +1.5, -0.5
        (
            "max_ovf",
            pack_u64([
                0x41df_ffff_ffc0_0000, // 2147483647.0 (i32::MAX)
                0x41e0_0000_0000_0000, // 2147483648.0 (overflow -> 0x80000000 + IE)
            ]),
        ),
        (
            "min_ovf",
            pack_u64([
                0xc1e0_0000_0000_0000, // -2147483648.0 (exact i32::MIN)
                0xc1e0_0000_0020_0000, // -2147483649.0 (overflow -> 0x80000000 + IE)
            ]),
        ),
        ("inf_nan", pack_u64([0xfff0_0000_0000_0000, 0x7ff8_0000_0000_0042])),
    ];
    for &op in &["cvtpd2dq", "cvttpd2dq"] {
        for &(tag, v) in f64_to_dq_vecs {
            let mut st = filled_state(true);
            st.xmm[1] = v;
            cases.push(X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                format!("{op}_rr_{tag}"),
                format!("{op} xmm0, xmm1"),
                st,
            ));
        }
    }
    for &(rname, rc_bits) in &[("rd", 0x2000u32), ("ru", 0x4000), ("rtz", 0x6000)] {
        let mut st = filled_state(true);
        st.mxcsr = MXCSR_DEFAULT | rc_bits;
        st.xmm[1] = f64_to_dq_vecs[0].1;
        cases.push(X86TestCase::asm(
            "wave2a_sse_fp_shuf_nt",
            format!("cvtpd2dq_{rname}"),
            "cvtpd2dq xmm0, xmm1",
            st,
        ));
    }

    // 5d. Shuffles, unpacks, MOVHLPS/MOVLHPS, MOVMSKPS/PD, half-moves, SSE3 LDDQU/MOVDDUP/MOVSHDUP/MOVSLDUP
    let lane_a = pack_u32([0x1111_0000, 0x2222_0001, 0x3333_0002, 0x4444_0003]);
    let lane_b = pack_u32([0xaaaa_0004, 0xbbbb_0005, 0xcccc_0006, 0xdddd_0007]);

    for &imm in &[0x00u8, 0x1b, 0x4e, 0xe4, 0xb1, 0xff] {
        let mut st = clean_state();
        st.xmm[0] = lane_a;
        st.xmm[1] = lane_b;
        cases.push(X86TestCase::asm(
            "wave2a_sse_fp_shuf_nt",
            format!("shufps_rr_i{imm:02x}"),
            format!("shufps xmm0, xmm1, {imm}"),
            st,
        ));
    }
    for &imm in &[0x00u8, 0x01, 0x02, 0x03, 0xfd] {
        let mut st = clean_state();
        st.xmm[0] = lane_a;
        st.xmm[1] = lane_b;
        cases.push(X86TestCase::asm(
            "wave2a_sse_fp_shuf_nt",
            format!("shufpd_rr_i{imm:02x}"),
            format!("shufpd xmm0, xmm1, {imm}"),
            st,
        ));
    }
    for &(op, asm) in &[
        ("shufps_rm", "shufps xmm0, xmmword ptr [rsi], 0x4e"),
        ("shufpd_rm", "shufpd xmm0, xmmword ptr [rsi], 0x01"),
        ("movhlps_rr", "movhlps xmm0, xmm1"),
        ("movhlps_self", "movhlps xmm0, xmm0"),
        ("movlhps_rr", "movlhps xmm0, xmm1"),
        ("movlhps_self", "movlhps xmm0, xmm0"),
        ("unpcklps_rr", "unpcklps xmm0, xmm1"),
        ("unpckhps_rr", "unpckhps xmm0, xmm1"),
        ("unpcklpd_rr", "unpcklpd xmm0, xmm1"),
        ("unpckhpd_rr", "unpckhpd xmm0, xmm1"),
        ("unpcklps_rm", "unpcklps xmm0, xmmword ptr [rsi]"),
        ("unpckhpd_rm", "unpckhpd xmm0, xmmword ptr [rsi]"),
        ("movshdup_rr", "movshdup xmm0, xmm1"),
        ("movsldup_rr", "movsldup xmm0, xmm1"),
        ("movshdup_rm", "movshdup xmm0, xmmword ptr [rsi]"),
        ("movsldup_rm", "movsldup xmm0, xmmword ptr [rsi]"),
        ("movddup_rr", "movddup xmm0, xmm1"),
    ] {
        let mut st = clean_state();
        st.xmm[0] = lane_a;
        st.xmm[1] = lane_b;
        st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm("wave2a_sse_fp_shuf_nt", op, asm, st)
                .with_mem(X86_DATA_BASE + 0x10, lane_b.to_le_bytes().to_vec()),
        );
    }

    // MOVMSKPS / MOVMSKPD (dual-fill verifying upper bits of 64-bit GPR zeroed!)
    for &(tag, v) in &[
        ("none", pack_u32([0x7fff_ffff, 0x0000_0000, 0x7fff_ffff, 0x0000_0000])),
        ("all", pack_u32([0x8000_0000, 0xffff_ffff, 0x8000_0000, 0xffff_ffff])),
        ("alt_1010", pack_u32([0x7fff_ffff, 0x8000_0000, 0x7fff_ffff, 0x8000_0000])),
        ("alt_0101", pack_u32([0x8000_0000, 0x7fff_ffff, 0x8000_0000, 0x7fff_ffff])),
    ] {
        for &(op, asm) in &[
            ("movmskps", "movmskps eax, xmm1"),
            ("movmskpd", "movmskpd r9d, xmm1"),
        ] {
            let mut st = filled_state(true);
            st.xmm[1] = v;
            cases.push(X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                format!("{op}_{tag}"),
                asm,
                st,
            ));
        }
    }

    // Half-XMM loads & stores (`MOVLPS`, `MOVHPS`, `MOVLPD`, `MOVHPD`) at exact 8-byte page boundary
    // AND unaligned interior addresses!
    for &op in &["movlps", "movhps", "movlpd", "movhpd"] {
        // 8-byte load at page boundary (verifying the untouched 64-bit half of xmm0 is preserved!)
        let b8 = X86_DATA_END - 8;
        let mut st_l = clean_state();
        st_l.xmm[0] = lane_a;
        st_l.set_gpr(reg::RSI, b8);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                format!("{op}_load_boundary_8b"),
                format!("{op} xmm0, qword ptr [rsi]"),
                st_l,
            )
            .with_mem(b8, 0xfeed_face_cafe_babeu64.to_le_bytes().to_vec()),
        );

        // 8-byte unaligned load
        let mut st_lu = clean_state();
        st_lu.xmm[0] = lane_a;
        st_lu.set_gpr(reg::RSI, X86_DATA_BASE + 0x13);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                format!("{op}_load_unaligned"),
                format!("{op} xmm0, qword ptr [rsi]"),
                st_lu,
            )
            .with_mem(X86_DATA_BASE + 0x13, 0x1122_3344_5566_7788u64.to_le_bytes().to_vec()),
        );

        // 8-byte store at watched interior + page boundary
        let mut st_s = clean_state();
        st_s.xmm[0] = lane_a;
        st_s.set_gpr(reg::RDI, X86_DATA_BASE + 0x45);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                format!("{op}_store_unaligned"),
                format!("{op} qword ptr [rdi], xmm0"),
                st_s,
            )
            .with_mem(X86_DATA_BASE + 0x40, vec![0xcc; 16]),
        );

        let mut st_sb = clean_state();
        st_sb.xmm[0] = lane_a;
        st_sb.set_gpr(reg::RDI, b8);
        let mut tc = X86TestCase::asm(
            "wave2a_sse_fp_shuf_nt",
            format!("{op}_store_boundary_8b"),
            format!("{op} qword ptr [rdi], xmm0"),
            st_sb,
        )
        .with_mem(b8, vec![0xdd; 8]);
        tc.watch.push((b8, 8));
        cases.push(tc);
    }

    // MOVDDUP 8-byte page-boundary memory load & unaligned load + MOVSHDUP unaligned #GP
    {
        let b8 = X86_DATA_END - 8;
        let mut st_dd = filled_state(true);
        st_dd.set_gpr(reg::RSI, b8);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                "movddup_rm_boundary_8b",
                "movddup xmm0, qword ptr [rsi]",
                st_dd,
            )
            .with_mem(b8, 0x0123_4567_89ab_cdefu64.to_le_bytes().to_vec()),
        );

        let mut st_ddu = clean_state();
        st_ddu.set_gpr(reg::RSI, X86_DATA_BASE + 0x13);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                "movddup_rm_unaligned",
                "movddup xmm8, qword ptr [rsi]",
                st_ddu,
            )
            .with_mem(X86_DATA_BASE + 0x13, 0xdead_beef_cafe_babeu64.to_le_bytes().to_vec()),
        );

        let mut st_gp = clean_state();
        st_gp.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                "movshdup_unaligned_gp",
                "movshdup xmm0, xmmword ptr [rsi + 4]",
                st_gp,
            )
            .with_gp_sigsegv(),
        );
    }

    // LDDQU: aligned + unaligned 16-byte loads (+0, +1, +3, +7, +15)
    let lddqu_buf: Vec<u8> = (0u8..48).collect();
    for &off in &[0u64, 1, 3, 7, 15] {
        let mut st = clean_state();
        st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                format!("lddqu_off{off}"),
                format!("lddqu xmm0, xmmword ptr [rsi + {off}]"),
                st,
            )
            .with_mem(X86_DATA_BASE + 0x10, lddqu_buf.clone()),
        );
    }

    // 5e. Non-temporal stores: MOVNTI (32/64, aligned/unaligned/boundary) & MOVNTPS/MOVNTPD/MOVNTDQ (aligned & unaligned #GP)
    for &(tag, asm, off, width) in &[
        ("movnti_32_aligned", "movnti dword ptr [rdi], eax", 0x40u64, 4usize),
        ("movnti_32_unaligned", "movnti dword ptr [rdi], r9d", 0x43, 4),
        ("movnti_64_aligned", "movnti qword ptr [rdi], rax", 0x50, 8),
        ("movnti_64_unaligned", "movnti qword ptr [rdi], r9", 0x55, 8),
    ] {
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0xdead_beef_cafe_babe);
        st.set_gpr(reg::R9, 0x0123_4567_89ab_cdef);
        st.set_gpr(reg::RDI, X86_DATA_BASE + off);
        cases.push(
            X86TestCase::asm("wave2a_sse_fp_shuf_nt", tag, asm, st)
                .with_mem(X86_DATA_BASE + 0x40, vec![0xaa; 0x30]),
        );
        let _ = width;
    }
    for &(tag, asm, width) in &[
        ("movnti_32_boundary_4b", "movnti dword ptr [rdi], eax", 4usize),
        ("movnti_64_boundary_8b", "movnti qword ptr [rdi], rax", 8usize),
    ] {
        let baddr = X86_DATA_END - width as u64;
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0xdead_beef_cafe_babe);
        st.set_gpr(reg::RDI, baddr);
        let mut tc = X86TestCase::asm("wave2a_sse_fp_shuf_nt", tag, asm, st)
            .with_mem(baddr, vec![0x55; width]);
        tc.watch.push((baddr, width));
        cases.push(tc);
    }

    for &op in &["movntps", "movntpd", "movntdq"] {
        let mut st = clean_state();
        st.xmm[0] = lane_a;
        st.set_gpr(reg::RDI, X86_DATA_BASE + 0x40);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                format!("{op}_aligned"),
                format!("{op} xmmword ptr [rdi], xmm0"),
                st,
            )
            .with_mem(X86_DATA_BASE + 0x40, vec![0xee; 16]),
        );

        let mut st_gp = clean_state();
        st_gp.xmm[0] = lane_a;
        st_gp.set_gpr(reg::RDI, X86_DATA_BASE + 0x40);
        cases.push(
            X86TestCase::asm(
                "wave2a_sse_fp_shuf_nt",
                format!("{op}_unaligned_gp"),
                format!("{op} xmmword ptr [rdi + 8], xmm0"),
                st_gp,
            )
            .with_gp_sigsegv(),
        );
    }
}

// ============================================================================
// 6. Lean `CpuProfile` Feature-Gating Checks for Wave 2A (`SSE3`–`SSE4.2`)
// ============================================================================

/// Run Lean-specific `CpuProfile` feature-gating tests for Wave 2A (`SSE3`, `SSSE3`, `SSE4.1`,
/// `SSE4.2`): verifies that `SSE3` (`LDDQU`, `MOVDDUP`, `MOVSHDUP`, `MOVSLDUP`), `SSSE3`
/// (`PSHUFB`, `PALIGNR`, `PMADDUBSW`, `PABSB`, `PHADDW`), `SSE4.1` (`PMULLD`, `PTEST`, `ROUNDPS`,
/// `MOVNTDQA`, `PMOVZXBW`, `INSERTPS`, `EXTRACTPS`, `PBLENDVB`, `PINSRD`, `PEXTRB`), and `SSE4.2`
/// (`PCMPGTQ`, `CRC32`, `PCMPESTRI`, `PCMPESTRM`, `PCMPISTRI`, `PCMPISTRM`) fault `#UD` on
/// `"baseline"` and succeed on `"x86_64_v2"`, while baseline SSE1/SSE2 extensions (`PMULLW`,
/// `ADDPS`, `CVTPS2PD`, `MOVNTPS`, `MOVNTI`) succeed on `"baseline"`.
pub fn run_x86_wave2a_profile_suite(
    lean: &mut LeanX86Oracle,
    asm: &X86Assembler,
    filter: Option<&str>,
) -> Result<X86CampaignReport> {
    let start = Instant::now();
    let mut report = X86CampaignReport {
        oracle_mode: "LeanX86(Wave2A-CpuProfile)".to_string(),
        ..Default::default()
    };

    let should_run = |name: &str| match filter {
        Some(f) => name.contains(f) || "wave2a_cpu_profile".contains(f),
        None => true,
    };

    // (label, asm, baseline_ok, v2_ok)
    let probes: &[(&str, &str, bool, bool)] = &[
        // Baseline SSE1/SSE2 extensions must succeed on both "baseline" and "x86_64_v2".
        ("sse2_pmullw", "pmullw xmm0, xmm1", true, true),
        ("sse1_addps", "addps xmm0, xmm1", true, true),
        ("sse2_cvtps2pd", "cvtps2pd xmm0, xmm1", true, true),
        ("sse1_movntps", "movntps xmmword ptr [rdi], xmm0", true, true),
        ("sse2_movnti", "movnti qword ptr [rdi], rax", true, true),
        // SSE3: #UD on baseline, Ok on x86_64_v2.
        ("sse3_lddqu", "lddqu xmm0, xmmword ptr [rsi + 3]", false, true),
        ("sse3_movddup", "movddup xmm0, xmm1", false, true),
        ("sse3_movshdup", "movshdup xmm0, xmm1", false, true),
        ("sse3_movsldup", "movsldup xmm0, xmm1", false, true),
        // SSSE3: #UD on baseline, Ok on x86_64_v2.
        ("ssse3_pshufb", "pshufb xmm0, xmm1", false, true),
        ("ssse3_palignr", "palignr xmm0, xmm1, 5", false, true),
        ("ssse3_pmaddubsw", "pmaddubsw xmm0, xmm1", false, true),
        ("ssse3_pabsb", "pabsb xmm0, xmm1", false, true),
        ("ssse3_phaddw", "phaddw xmm0, xmm1", false, true),
        // SSE4.1: #UD on baseline, Ok on x86_64_v2.
        ("sse41_pmulld", "pmulld xmm0, xmm1", false, true),
        ("sse41_ptest", "ptest xmm0, xmm1", false, true),
        ("sse41_roundps", "roundps xmm0, xmm1, 0", false, true),
        ("sse41_movntdqa", "movntdqa xmm0, xmmword ptr [rsi]", false, true),
        ("sse41_pmovzxbw", "pmovzxbw xmm0, xmm1", false, true),
        ("sse41_insertps", "insertps xmm0, xmm1, 0x10", false, true),
        ("sse41_extractps", "extractps eax, xmm0, 1", false, true),
        ("sse41_pblendvb", "pblendvb xmm1, xmm2, xmm0", false, true),
        ("sse41_pinsrd", "pinsrd xmm0, ebx, 2", false, true),
        ("sse41_pextrb", "pextrb eax, xmm0, 3", false, true),
        // SSE4.2: #UD on baseline, Ok on x86_64_v2.
        ("sse42_pcmpgtq", "pcmpgtq xmm0, xmm1", false, true),
        ("sse42_crc32_r32_r8", "crc32 eax, bl", false, true),
        ("sse42_crc32_r32_r16", "crc32 eax, bx", false, true),
        ("sse42_crc32_r64_r64", "crc32 rax, rbx", false, true),
        ("sse42_pcmpestri", "pcmpestri xmm1, xmm2, 0x00", false, true),
        ("sse42_pcmpestrm", "pcmpestrm xmm1, xmm2, 0x08", false, true),
        ("sse42_pcmpistri", "pcmpistri xmm1, xmm2, 0x0c", false, true),
        ("sse42_pcmpistrm", "pcmpistrm xmm1, xmm2, 0x04", false, true),
    ];

    let snips: Vec<String> = probes.iter().map(|p| p.1.to_string()).collect();
    let assembled = asm.assemble_batch(&snips)?;

    for (idx, &(label, _asm_str, baseline_ok, v2_ok)) in probes.iter().enumerate() {
        for &(profile, ptag, expect_ok) in &[
            ("baseline", "baseline", baseline_ok),
            ("x86_64_v2", "v2", v2_ok),
        ] {
            let case_name = format!("{label}_{ptag}_{}", if expect_ok { "ok" } else { "ud" });
            if !should_run(&case_name) {
                continue;
            }
            let mut st = clean_state();
            st.set_gpr(reg::RAX, 4);
            st.set_gpr(reg::RBX, 0x1234_5678);
            st.set_gpr(reg::RDX, 8);
            st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
            st.set_gpr(reg::RDI, X86_DATA_BASE + 0x40);
            st.xmm[0] = 0x3f80_0000_4000_0000_3f80_0000_4000_0000u128;
            st.xmm[1] = 0x4040_0000_4080_0000_4040_0000_4080_0000u128;
            st.xmm[2] = 0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10u128;

            let inp = X86TestInput {
                code: vec![(X86_CODE_BASE, assembled[idx].clone())],
                mem: vec![(X86_DATA_BASE + 0x10, vec![0x42; 32])],
                mapped: vec![
                    (X86_CODE_BASE, 0x1000, PERM_RX),
                    (X86_DATA_BASE, X86_DATA_LEN, PERM_RW),
                ],
                watch: vec![(X86_DATA_BASE + 0x40, 0x20)],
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
                .entry("wave2a_cpu_profile".to_string())
                .or_insert(0) += 1;
            if diffs.is_empty() {
                if matches!(out, X86Outcome::Fault(_)) {
                    report.counts.fault_compared += 1;
                } else {
                    report.counts.executed_compared += 1;
                }
            } else {
                report.mismatches.push(X86CaseMismatch {
                    family: "wave2a_cpu_profile".to_string(),
                    case_name,
                    bytes_hex: format_hex(&assembled[idx]),
                    step_index: None,
                    lean_outcome: out.summary(),
                    sail_outcome: None,
                    unicorn_outcome: None,
                    native_outcome: None,
                    oracle_name: "Wave2ACpuProfileSpec".to_string(),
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
    use sail_x86::SailX86Oracle;
    use unicorn_x86::UnicornX86Oracle;
    use x86_native_oracle::NativeX86Oracle;

    use crate::x86_compare::{sail_policy, unicorn_policy};
    use crate::x86_suite::{X86Code, build_test_input};

    /// Verify that every Wave 2A structured test case assembles cleanly via `llvm-mc`, executes
    /// cleanly on physical x86-64 silicon (`NativeX86Oracle`) with zero unexpected decode/fault
    /// errors (confirming exact-width page-boundary memory operands do not over-read/over-write
    /// and unaligned 16B ops raise `#GP`/`SIGSEGV`), and cross-checks `UnicornX86Oracle` &
    /// `SailX86Oracle` coverage.
    #[test]
    fn test_x86_wave2a_native_oracle_smoke() {
        let asm = X86Assembler::discover().expect("discover llvm-mc");
        let mut cases = Vec::new();
        add_wave2a_cases(&mut cases);
        assert!(
            cases.len() >= 600,
            "expected >= 600 Wave 2A cases, got {}",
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
        let assembled = asm.assemble_batch(&snippets).expect("assemble Wave 2A cases");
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
        let mut sail = SailX86Oracle::new().expect("init SailX86Oracle");
        let s_outs = sail.run_batch(&inputs);

        let mut family_counts: BTreeMap<&'static str, usize> = BTreeMap::new();
        let mut native_failures = Vec::new();
        let mut native_ok_count = 0usize;
        let mut native_gp_count = 0usize;
        let mut unicorn_match = 0usize;
        let mut unicorn_quirks = Vec::new();
        let mut sail_match = 0usize;
        let mut sail_unmodeled_or_fault = 0usize;
        let mut sail_diff = 0usize;

        let mut sail_diff_samples = Vec::new();
        for (i, c) in cases.iter().enumerate() {
            *family_counts.entry(c.family).or_insert(0) += 1;
            let n = &n_outs[i];
            let u = &u_outs[i];
            let s = &s_outs[i];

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
            } else if matches!(n, X86Outcome::Ok(_)) {
                native_ok_count += 1;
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
                unicorn_quirks.push(format!(
                    "[{}] {} (Native={} vs Unicorn={}): {nu_diffs:?}",
                    c.family,
                    c.name,
                    n.summary(),
                    u.summary()
                ));
            }

            let mut ns_policy = sail_policy(&base_policy);
            ns_policy.allow_gp_as_unmapped = base_policy.allow_gp_as_unmapped;
            let ns_diffs = diff_x86_with_policy(n, s, &ns_policy);
            if ns_diffs.is_empty() {
                sail_match += 1;
            } else if matches!(
                s,
                X86Outcome::Unmodeled(_) | X86Outcome::Fault(X86FaultKind::Undefined)
            ) {
                sail_unmodeled_or_fault += 1;
            } else {
                sail_diff += 1;
                sail_diff_samples.push(format!(
                    "[{}] {} (Native={} vs Sail={}): {ns_diffs:?}",
                    c.family,
                    c.name,
                    n.summary(),
                    s.summary()
                ));
            }
        }

        eprintln!(
            "Wave 2A smoke: {} cases (Ok={}, expected_GP={}) | families={:?}",
            cases.len(),
            native_ok_count,
            native_gp_count,
            family_counts
        );
        eprintln!(
            "  Unicorn: {}/{} exact match ({} quirks) | Sail: {}/{} exact match ({} unmodeled/#UD, {} diffs)",
            unicorn_match,
            cases.len(),
            unicorn_quirks.len(),
            sail_match,
            cases.len(),
            sail_unmodeled_or_fault,
            sail_diff
        );
        for d in sail_diff_samples.iter().take(12) {
            eprintln!("  Sail diff sample: {d}");
        }
        for q in unicorn_quirks.iter().take(10) {
            eprintln!("  Unicorn quirk sample: {q}");
        }

        assert!(
            native_failures.is_empty(),
            "{} Wave 2A NativeX86Oracle failures:\n{}",
            native_failures.len(),
            native_failures.iter().take(20).cloned().collect::<Vec<_>>().join("\n")
        );
    }
}
