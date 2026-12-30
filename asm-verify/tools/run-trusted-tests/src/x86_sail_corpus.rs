// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! MIT-licensed `shina-lab/sail-x86` differential test corpus (`[TEST ONLY]`).
//!
//! # Provenance & License
//! Test vectors in this module are derived exclusively from the MIT-licensed
//! `shina-lab/sail-x86` repository at commit `1829cb6ecc5f924b0fd920582953a2402357a12a`
//! (arXiv:2611.40606; see `third_party/sail-x86-tests/LICENSE` and
//! `third_party/sail-x86-tests/README.md`), specifically:
//! - `kvm/kvm-tests-alu.cpp` (30 integer boundary values, 11 shift counts, 8/16/32/64-bit
//!   ALU/shift/unary/mul/div/register-pair vectors)
//! - `kvm/kvm-tests-encoding.cpp` (REX R/B/X, SIB with R13 base / R8 index, multi-byte NOPs,
//!   prefix stacking `66+REX.W`/`66 66`/`67`/`0x40` byte regs, LZCNT/TZCNT/POPCNT, BSF/BSR,
//!   BSWAP, XCHG, MOVSX/MOVSXD, BT/BTS/BTR/BTC)
//! - `kvm/kvm-tests-baseline.cpp` (state preservation, ALU immediates & corners, all 16 SETcc
//!   and CMOVcc conditions, short branches, far signed memory bit offsets `BT/BTS/BTR/BTC`,
//!   stack/CALL/RET/RET imm16, LEA incl. `67h` 32-bit wrap & RIP-relative, SHLD/SHRD,
//!   `C6` `MOV r/m8,imm8`, `D0` `Shift r/m8 by 1`, `CMPXCHG`/`XADD` 8-bit & LOCK & self/accum,
//!   multi-instruction chains, `REP` string ops)
//! - `kvm/kvm-tests-sse.cpp` (SSE/SSE2 128-bit aligned vs misaligned `#GP`/OK checks,
//!   `movd`/`movq`/`movss`/`movsd`, bitwise, packed int, packed shifts, shuffles,
//!   `pinsrw`/`pextrw`/`pmovmskb`, `xmm8..xmm15`)
//! - `kvm/kvm-tests-fp-edge.cpp` (scalar IEEE-754 f32/f64 NaN/SNaN/Inf/signed-zero/subnormal
//!   edge pairs, all 4 MXCSR rounding modes `RN/RD/RU/RZ`, `cvt*`, `OpSize Edge` 16-bit)
//! - `test/hello.c` and `test/auxv-test.c` (freestanding static ELF differential tests)
//!
//! Every instruction vector is executed 3-way across:
//! `LeanX86Oracle` (`X86/Trusted/ISA/*`) vs `NativeX86Oracle` (real x86-64 silicon)
//! vs `UnicornX86Oracle`.

use std::fs;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, anyhow, bail};
use isa_oracle::x86::{
    MXCSR_DEFAULT, RFLAGS_CF, RFLAGS_DEFAULT, RFLAGS_DF, RFLAGS_OF, RFLAGS_PF, RFLAGS_SF,
    RFLAGS_ZF, reg,
};
use unicorn_x86::UnicornX86Oracle;
use x86_native_oracle::NativeX86Oracle;

use crate::x86_lean::{LeanX86Oracle, ensure_x86_diff_eval_bin};
use crate::x86_suite::{
    ElfDiffResult, X86_DATA_BASE, X86Assembler, X86DiffReport, X86TestCase, clean_state,
    parse_run_elf_output, run_x86_cases,
};

/// Exact 30 integer boundary values from `sail-x86/kvm/kvm-tests-alu.cpp` (`VALS[]`).
pub const SAIL_ALU_VALS: &[u64] = &[
    0x0000_0000_0000_0000, // zero
    0x0000_0000_0000_0001, // one
    0xFFFF_FFFF_FFFF_FFFF, // -1 / all bits set
    0x7FFF_FFFF_FFFF_FFFF, // INT64_MAX
    0x8000_0000_0000_0000, // INT64_MIN
    0x0000_0000_FFFF_FFFF, // UINT32_MAX / lower half set
    0x0000_0000_8000_0000, // INT32_MIN (sign bit of dword)
    0x0000_0000_7FFF_FFFF, // INT32_MAX
    0x0000_0000_0000_FFFF, // UINT16_MAX
    0x0000_0000_0000_8000, // INT16_MIN (sign bit of word)
    0x0000_0000_0000_7FFF, // INT16_MAX
    0x0000_0000_0000_00FF, // UINT8_MAX
    0x0000_0000_0000_0080, // INT8_MIN (sign bit of byte)
    0x0000_0000_0000_007F, // INT8_MAX
    0x5555_5555_5555_5555, // alternating 01
    0xAAAA_AAAA_AAAA_AAAA, // alternating 10
    0x0000_0001_0000_0000, // bit 32 (dword/qword boundary)
    0x0000_0000_0000_0002, // two
    0xFFFF_FFFF_FFFF_FFFE, // -2
    0x7FFF_FFFF_FFFF_FFFE, // INT64_MAX - 1
    0x8000_0000_0000_0001, // INT64_MIN + 1
    0x1234_5678_9ABC_DEF0, // non-trivial mixed pattern
    0x0000_0000_0000_0100, // UINT8_MAX + 1 (256)
    0x0000_0000_0001_0000, // UINT16_MAX + 1 (65536)
    0x0000_0000_FFFF_FFFE, // UINT32_MAX - 1
    0x0000_0000_0000_00FE, // UINT8_MAX - 1
    0x0000_0000_0000_FFFE, // UINT16_MAX - 1
    0xFFFF_FFFF_0000_0000, // upper dword set (32-bit ops see 0)
    0x0000_0000_7FFF_FFFE, // INT32_MAX - 1
    0x0000_0000_8000_0001, // INT32_MIN + 1
];

/// Exact 11 shift/rotate counts from `sail-x86/kvm/kvm-tests-alu.cpp` (`SHIFT_COUNTS[]`).
pub const SAIL_SHIFT_COUNTS: &[u64] = &[0, 1, 2, 7, 8, 15, 16, 31, 32, 33, 63];

const GPR_NAMES: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12",
    "r13", "r14", "r15",
];

fn xmm_u32(a: u32, b: u32, c: u32, d: u32) -> u128 {
    (a as u128) | ((b as u128) << 32) | ((c as u128) << 64) | ((d as u128) << 96)
}

fn xmm_f32(a: f32, b: f32, c: f32, d: f32) -> u128 {
    xmm_u32(a.to_bits(), b.to_bits(), c.to_bits(), d.to_bits())
}

fn xmm_u64(lo: u64, hi: u64) -> u128 {
    (lo as u128) | ((hi as u128) << 64)
}

fn xmm_f64(lo: f64, hi: f64) -> u128 {
    xmm_u64(lo.to_bits(), hi.to_bits())
}

/// Encode ALU `OP r/m, reg` (from `sail-x86/kvm/kvm-tests-alu.cpp::encode_alu_rr`).
fn encode_alu_rr(base: u8, sz: usize, dst: usize, src: usize) -> Vec<u8> {
    let modrm = 0xC0u8 | (((src & 7) as u8) << 3) | ((dst & 7) as u8);
    let need_rex = sz == 64 || src >= 8 || dst >= 8;
    let rex = 0x40u8
        | if sz == 64 { 8 } else { 0 }
        | if src >= 8 { 4 } else { 0 }
        | if dst >= 8 { 1 } else { 0 };
    let mut code = Vec::with_capacity(4);
    if sz == 16 {
        code.push(0x66);
    }
    if need_rex {
        code.push(rex);
    }
    code.push(if sz == 8 { base } else { base + 1 });
    code.push(modrm);
    code
}

/// Encode shift/rotate by `CL` (`D2`/`D3` `/digit`, from `kvm-tests-alu.cpp::encode_shift_cl`).
fn encode_shift_cl(digit: u8, sz: usize, r: usize) -> Vec<u8> {
    let modrm = 0xC0u8 | (digit << 3) | ((r & 7) as u8);
    let need_rex = sz == 64 || r >= 8;
    let rex = 0x40u8 | if sz == 64 { 8 } else { 0 } | if r >= 8 { 1 } else { 0 };
    let mut code = Vec::with_capacity(4);
    if sz == 16 {
        code.push(0x66);
    }
    if need_rex {
        code.push(rex);
    }
    code.push(if sz == 8 { 0xD2 } else { 0xD3 });
    code.push(modrm);
    code
}

/// Encode unary `FE`/`FF` or `F6`/`F7` `/digit` (from `kvm-tests-alu.cpp::encode_unary`).
fn encode_unary(op8: u8, op: u8, digit: u8, sz: usize, r: usize) -> Vec<u8> {
    let modrm = 0xC0u8 | (digit << 3) | ((r & 7) as u8);
    let need_rex = sz == 64 || r >= 8;
    let rex = 0x40u8 | if sz == 64 { 8 } else { 0 } | if r >= 8 { 1 } else { 0 };
    let mut code = Vec::with_capacity(4);
    if sz == 16 {
        code.push(0x66);
    }
    if need_rex {
        code.push(rex);
    }
    code.push(if sz == 8 { op8 } else { op });
    code.push(modrm);
    code
}

fn with_watch_4k(mut tc: X86TestCase) -> X86TestCase {
    tc.watch.push((X86_DATA_BASE, 0x1000));
    tc
}

/// Build the full MIT-licensed `sail-x86` derived differential corpus.
pub fn build_sail_x86_corpus() -> Vec<X86TestCase> {
    let mut cases = Vec::with_capacity(2048);
    add_sail_alu_boundary_cases(&mut cases);
    add_sail_encoding_cases(&mut cases);
    add_sail_baseline_cases(&mut cases);
    add_sail_sse_int_cases(&mut cases);
    add_sail_fp_edge_cases(&mut cases);
    cases
}

/// Vectors from `sail-x86/kvm/kvm-tests-alu.cpp`.
fn add_sail_alu_boundary_cases(cases: &mut Vec<X86TestCase>) {
    let fam = "sail_alu";
    let sizes = [8usize, 16, 32, 64];
    let alu_ops: &[(&str, u8)] = &[
        ("add", 0x00),
        ("or", 0x08),
        ("adc", 0x10),
        ("sbb", 0x18),
        ("and", 0x20),
        ("sub", 0x28),
        ("xor", 0x30),
        ("cmp", 0x38),
        ("test", 0x84),
    ];

    // Representative boundary pair index table covering all 30 SAIL_ALU_VALS entries
    // plus critical cross-boundary pairs (overflow, carry, sign flips, upper-32 mask).
    let pair_indices: &[(usize, usize)] = &[
        (0, 0),
        (0, 1),
        (1, 2),
        (2, 1),
        (3, 1),
        (4, 1),
        (3, 4),
        (5, 1),
        (6, 7),
        (8, 1),
        (9, 10),
        (11, 1),
        (12, 13),
        (14, 15),
        (16, 27),
        (17, 18),
        (19, 20),
        (21, 22),
        (23, 24),
        (25, 26),
        (28, 29),
    ];

    for &sz in &sizes {
        for &(op_name, base) in alu_ops {
            for &(i, j) in pair_indices {
                let mut st = clean_state();
                st.set_gpr(reg::RAX, SAIL_ALU_VALS[i]);
                st.set_gpr(reg::RBX, SAIL_ALU_VALS[j]);
                cases.push(X86TestCase::bytes(
                    fam,
                    format!("sail_{op_name}{sz}_{i}_{j}"),
                    encode_alu_rr(base, sz, 0, 3),
                    st,
                ));
            }
        }
        // ADC and SBB with CF=1 across key boundary pairs.
        for &(op_name, base) in &[("adc", 0x10u8), ("sbb", 0x18u8)] {
            for &(i, j) in &pair_indices[..12] {
                let mut st = clean_state();
                st.set_gpr(reg::RAX, SAIL_ALU_VALS[i]);
                st.set_gpr(reg::RBX, SAIL_ALU_VALS[j]);
                st.rflags = RFLAGS_DEFAULT | RFLAGS_CF;
                cases.push(X86TestCase::bytes(
                    fam,
                    format!("sail_{op_name}{sz}_cf1_{i}_{j}"),
                    encode_alu_rr(base, sz, 0, 3),
                    st,
                ));
            }
        }
    }

    // Shifts & rotates by CL: all 7 ops × 4 widths × all 11 SAIL_SHIFT_COUNTS.
    let shift_ops: &[(&str, u8, bool)] = &[
        ("shl", 4, false),
        ("shr", 5, false),
        ("sar", 7, false),
        ("rol", 0, false),
        ("ror", 1, false),
        ("rcl", 2, true),
        ("rcr", 3, true),
    ];
    let shift_val_idxs = [0usize, 1, 2, 3, 4, 6, 9, 12, 14, 15, 21, 27];
    for &(op_name, digit, needs_cf) in shift_ops {
        for &sz in &sizes {
            for (ci, &cnt) in SAIL_SHIFT_COUNTS.iter().enumerate() {
                let vi = shift_val_idxs[(ci + sz) % shift_val_idxs.len()];
                let mut st = clean_state();
                st.set_gpr(reg::RAX, SAIL_ALU_VALS[vi]);
                st.set_gpr(reg::RCX, cnt);
                // Set non-zero initial flags on cnt==0 to verify flags are preserved.
                if cnt == 0 {
                    st.rflags = RFLAGS_DEFAULT | RFLAGS_CF | RFLAGS_ZF | RFLAGS_SF | RFLAGS_OF;
                }
                cases.push(X86TestCase::bytes(
                    fam,
                    format!("sail_{op_name}{sz}_c{cnt}_v{vi}"),
                    encode_shift_cl(digit, sz, 0),
                    st,
                ));
                if needs_cf {
                    let mut st_cf = clean_state();
                    st_cf.set_gpr(reg::RAX, SAIL_ALU_VALS[vi]);
                    st_cf.set_gpr(reg::RCX, cnt);
                    st_cf.rflags = RFLAGS_DEFAULT | RFLAGS_CF;
                    cases.push(X86TestCase::bytes(
                        fam,
                        format!("sail_{op_name}{sz}_cf1_c{cnt}_v{vi}"),
                        encode_shift_cl(digit, sz, 0),
                        st_cf,
                    ));
                }
            }
        }
    }

    // Unary ops (INC/DEC/NEG/NOT) × 4 widths × key boundary values (CF=1 on INC/DEC).
    let unary_ops: &[(&str, u8, u8, u8, bool)] = &[
        ("inc", 0xFE, 0xFF, 0, true),
        ("dec", 0xFE, 0xFF, 1, true),
        ("neg", 0xF6, 0xF7, 3, false),
        ("not", 0xF6, 0xF7, 2, false),
    ];
    let unary_idxs = [0usize, 1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 21];
    for &(op_name, op8, op, digit, test_cf_preserve) in unary_ops {
        for &sz in &sizes {
            for &vi in &unary_idxs {
                let mut st = clean_state();
                st.set_gpr(reg::RAX, SAIL_ALU_VALS[vi]);
                if test_cf_preserve {
                    st.rflags = RFLAGS_DEFAULT | RFLAGS_CF;
                }
                cases.push(X86TestCase::bytes(
                    fam,
                    format!("sail_{op_name}{sz}_v{vi}"),
                    encode_unary(op8, op, digit, sz, 0),
                    st,
                ));
            }
        }
    }

    // 64-bit MUL / IMUL / DIV / IDIV across boundary pairs.
    let muldiv_pairs: &[(usize, usize)] = &[
        (0, 1),
        (1, 2),
        (2, 2),
        (3, 1),
        (3, 17),
        (4, 17),
        (5, 5),
        (6, 7),
        (14, 15),
        (16, 16),
        (18, 21),
        (21, 27),
    ];
    for &(i, j) in muldiv_pairs {
        let mut st = clean_state();
        st.set_gpr(reg::RAX, SAIL_ALU_VALS[i]);
        st.set_gpr(reg::RBX, SAIL_ALU_VALS[j]);
        cases.push(X86TestCase::bytes(
            fam,
            format!("sail_mul64_{i}_{j}"),
            vec![0x48, 0xF7, 0xE3],
            st.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            format!("sail_imul64_{i}_{j}"),
            vec![0x48, 0xF7, 0xEB],
            st,
        ));
    }

    for &(i, j) in muldiv_pairs {
        let divisor = SAIL_ALU_VALS[j];
        if divisor == 0 {
            continue;
        }
        let mut st_div = clean_state();
        st_div.set_gpr(reg::RAX, SAIL_ALU_VALS[i]);
        st_div.set_gpr(reg::RBX, divisor);
        st_div.set_gpr(reg::RDX, 0);
        cases.push(X86TestCase::bytes(
            fam,
            format!("sail_div64_{i}_{j}"),
            vec![0x48, 0xF7, 0xF3],
            st_div,
        ));

        let dividend_s = SAIL_ALU_VALS[i] as i64;
        let divisor_s = divisor as i64;
        if !(dividend_s == i64::MIN && divisor_s == -1) {
            let mut st_idiv = clean_state();
            st_idiv.set_gpr(reg::RAX, SAIL_ALU_VALS[i]);
            st_idiv.set_gpr(reg::RBX, divisor);
            st_idiv.set_gpr(reg::RDX, if dividend_s < 0 { u64::MAX } else { 0 });
            cases.push(X86TestCase::bytes(
                fam,
                format!("sail_idiv64_{i}_{j}"),
                vec![0x48, 0xF7, 0xFB],
                st_idiv,
            ));
        }
    }

    // Register variation: ADD r64, r64 covering all 15 non-RSP GPRs as both dst and src.
    for dst in 0..16usize {
        if dst == reg::RSP {
            continue;
        }
        for step in [1usize, 7, 13] {
            let mut src = (dst + step) % 16;
            if src == reg::RSP || src == dst {
                src = (src + 1) % 16;
            }
            if src == reg::RSP || src == dst {
                continue;
            }
            let mut st = clean_state();
            st.set_gpr(dst, 0x1234_5678_9ABC_DEF0);
            st.set_gpr(src, 0x0FED_CBA9_8765_4321);
            cases.push(X86TestCase::bytes(
                fam,
                format!("sail_add_{}_{}", GPR_NAMES[dst], GPR_NAMES[src]),
                encode_alu_rr(0x00, 64, dst, src),
                st,
            ));
        }
    }
}

/// Vectors from `sail-x86/kvm/kvm-tests-encoding.cpp` and `OpSize Edge` in `kvm-tests-fp-edge.cpp`.
fn add_sail_encoding_cases(cases: &mut Vec<X86TestCase>) {
    let fam = "sail_encoding";

    // --- REX R/B/X interactions ---
    {
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0x100);
        st.set_gpr(reg::R8, 0x200);
        cases.push(X86TestCase::bytes(
            fam,
            "rex_b_add_r8_rax",
            vec![0x49, 0x01, 0xC0],
            st.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            "rex_r_add_rax_r8",
            vec![0x4C, 0x01, 0xC0],
            st,
        ));

        let mut st = clean_state();
        st.set_gpr(reg::R9, 0xAAAA_AAAA_AAAA_AAAA);
        st.set_gpr(reg::R10, 0x5555_5555_5555_5555);
        cases.push(X86TestCase::bytes(
            fam,
            "rex_rb_add_r9_r10",
            vec![0x4D, 0x01, 0xD1],
            st,
        ));

        let mut st = clean_state();
        st.set_gpr(reg::RAX, 1);
        st.set_gpr(reg::R8, 0xFFFF_FFFF_0000_0001);
        cases.push(X86TestCase::bytes(
            fam,
            "rex_b_add32_r8d_eax",
            vec![0x41, 0x01, 0xC0],
            st,
        ));

        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0xFFFF_FFFF_0000_0001);
        st.set_gpr(reg::R8, 1);
        cases.push(X86TestCase::bytes(
            fam,
            "rex_r_add32_eax_r8d",
            vec![0x44, 0x01, 0xC0],
            st,
        ));

        // REX.B memory base: MOV RAX, [R8]
        let mut st = clean_state();
        st.set_gpr(reg::R8, X86_DATA_BASE);
        cases.push(
            X86TestCase::bytes(fam, "rex_b_mov_rax_mem_r8", vec![0x49, 0x8B, 0x00], st)
                .with_mem(X86_DATA_BASE, vec![0x78, 0x56, 0x34, 0x12, 0xAA, 0xBB, 0xCC, 0xDD]),
        );

        // REX.X SIB index: MOV RAX, [RDI + R8*2]
        let mut st = clean_state();
        st.set_gpr(reg::RDI, X86_DATA_BASE);
        st.set_gpr(reg::R8, 4);
        let mut data = vec![0u8; 16];
        data[8..16].copy_from_slice(&[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88]);
        cases.push(
            X86TestCase::bytes(
                fam,
                "rex_x_sib_mov_rax_rdi_r8x2",
                vec![0x4A, 0x8B, 0x04, 0x47],
                st,
            )
            .with_mem(X86_DATA_BASE, data),
        );

        // REX.B SIB base (R13 requires mod=01 disp8=0): MOV RAX, [R13 + RCX*1 + 0]
        let mut st = clean_state();
        st.set_gpr(reg::RCX, 8);
        st.set_gpr(reg::R13, X86_DATA_BASE);
        let mut data = vec![0u8; 16];
        data[8..16].copy_from_slice(&[0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0xFF, 0x11, 0x22]);
        cases.push(
            X86TestCase::bytes(
                fam,
                "rex_b_sib_r13_base",
                vec![0x49, 0x8B, 0x44, 0x0D, 0x00],
                st,
            )
            .with_mem(X86_DATA_BASE, data),
        );

        // REX.X+B SIB: MOV RAX, [R13 + R8*4 + 0]
        let mut st = clean_state();
        st.set_gpr(reg::R8, 2);
        st.set_gpr(reg::R13, X86_DATA_BASE);
        let mut data = vec![0u8; 16];
        data[8..16].copy_from_slice(&[0x12, 0x34, 0x56, 0x78, 0x9A, 0xBC, 0xDE, 0xF0]);
        cases.push(
            X86TestCase::bytes(
                fam,
                "rex_xb_sib_r13_r8x4",
                vec![0x4B, 0x8B, 0x44, 0x85, 0x00],
                st,
            )
            .with_mem(X86_DATA_BASE, data),
        );

        // REX.R+X+B: ADD [R13 + R8*1 + 0], R9
        let mut st = clean_state();
        st.set_gpr(reg::R8, 8);
        st.set_gpr(reg::R9, 0x100);
        st.set_gpr(reg::R13, X86_DATA_BASE);
        let mut data = vec![0u8; 16];
        data[8] = 0x42;
        cases.push(
            X86TestCase::bytes(
                fam,
                "rex_rxb_add_mem_r13_r8_r9",
                vec![0x4F, 0x01, 0x4C, 0x05, 0x00],
                st,
            )
            .with_mem(X86_DATA_BASE, data),
        );

        // Bare REX 0x40: 32-bit ADD EAX, EBX
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0xFFFF_FFFF_0000_0001);
        st.set_gpr(reg::RBX, 1);
        cases.push(X86TestCase::bytes(
            fam,
            "bare_rex40_add_eax_ebx",
            vec![0x40, 0x01, 0xD8],
            st,
        ));

        // REX.B opcode-reg: MOV R8, imm64
        cases.push(X86TestCase::bytes(
            fam,
            "rex_b_mov_r8_imm64",
            vec![0x49, 0xB8, 0xEF, 0xCD, 0xAB, 0x89, 0x67, 0x45, 0x23, 0x01],
            clean_state(),
        ));

        // REX.B PUSH R8; POP R9
        let mut st = clean_state();
        st.set_gpr(reg::R8, 0x1234_5678_9ABC_DEF0);
        cases.push(
            X86TestCase::bytes(fam, "rex_b_push_r8_pop_r9", vec![0x41, 0x50, 0x41, 0x59], st)
                .with_steps(4, true),
        );
    }

    // --- Multi-byte NOPs (1B..9B + chained) ---
    {
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0x1234_5678_9ABC_DEF0);
        st.set_gpr(reg::RBX, 0xFEDC_BA98_7654_3210);
        st.set_gpr(reg::RCX, 0xAAAA_AAAA_BBBB_BBBB);
        st.set_gpr(reg::RDX, 0xCCCC_CCCC_DDDD_DDDD);
        st.set_gpr(reg::RDI, X86_DATA_BASE);
        st.set_gpr(reg::R8, 0x1111_1111_2222_2222);
        st.set_gpr(reg::R9, 0x3333_3333_4444_4444);

        let nops: &[(&str, &[u8], usize, bool)] = &[
            ("nop_1b", &[0x90], 1, false),
            ("nop_2b", &[0x66, 0x90], 1, false),
            ("nop_3b", &[0x0F, 0x1F, 0x00], 1, false),
            ("nop_4b", &[0x0F, 0x1F, 0x40, 0x00], 1, false),
            ("nop_5b", &[0x0F, 0x1F, 0x44, 0x00, 0x00], 1, false),
            ("nop_6b", &[0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00], 1, false),
            ("nop_7b", &[0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00], 1, false),
            (
                "nop_8b",
                &[0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
                1,
                false,
            ),
            (
                "nop_9b",
                &[0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
                1,
                false,
            ),
            (
                "nop_chain_3_5_1",
                &[0x0F, 0x1F, 0x00, 0x0F, 0x1F, 0x44, 0x00, 0x00, 0x90],
                4,
                true,
            ),
        ];
        for &(name, bytes, steps, exit_end) in nops {
            cases.push(
                X86TestCase::bytes(fam, name, bytes.to_vec(), st.clone())
                    .with_steps(steps, exit_end),
            );
        }
    }

    // --- Redundant / stacked prefixes ---
    {
        // 66 + REX.W -> REX.W wins (64-bit ADD)
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0x1_0000_0000);
        st.set_gpr(reg::RBX, 0x2_0000_0000);
        cases.push(X86TestCase::bytes(
            fam,
            "prefix_66_rexw_add64",
            vec![0x66, 0x48, 0x01, 0xD8],
            st,
        ));

        // Double 66 prefix: ADD AX, BX
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0xDEAD_0000_BEEF_7FFF);
        st.set_gpr(reg::RBX, 0x1234_5678_0000_0001);
        cases.push(X86TestCase::bytes(
            fam,
            "prefix_double_66_add16",
            vec![0x66, 0x66, 0x01, 0xD8],
            st,
        ));

        // 67h address-size override with non-zero upper 32 bits in RDI (truncated to EDI!)
        let mut st = clean_state();
        st.set_gpr(reg::RDI, 0xDEAD_BEEF_0000_0000 | X86_DATA_BASE);
        cases.push(
            X86TestCase::bytes(fam, "prefix_67_mov_eax_edi", vec![0x67, 0x8B, 0x07], st.clone())
                .with_mem(X86_DATA_BASE, vec![0x42, 0x43, 0x44, 0x45, 0, 0, 0, 0]),
        );
        cases.push(
            X86TestCase::bytes(
                fam,
                "prefix_67_rexw_mov_rax_edi",
                vec![0x67, 0x48, 0x8B, 0x07],
                st,
            )
            .with_mem(
                X86_DATA_BASE,
                vec![0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88],
            ),
        );

        // Bare REX 0x40 byte register decoding: BPL vs CH
        let mut st = clean_state();
        st.set_gpr(reg::RBP, 0xABCD_EF01_2345_6789);
        st.set_gpr(reg::RCX, 0x1234_5678_9ABC_00DE);
        cases.push(X86TestCase::bytes(
            fam,
            "prefix_rex40_movzx_eax_bpl",
            vec![0x40, 0x0F, 0xB6, 0xC5],
            st.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            "prefix_norex_movzx_eax_ch",
            vec![0x0F, 0xB6, 0xC5],
            st,
        ));
    }

    // --- LZCNT / TZCNT / POPCNT / BSF / BSR ---
    {
        let bit_cnt_cases: &[(&str, &[u8], u64)] = &[
            ("lzcnt32_msb", &[0xF3, 0x0F, 0xBD, 0xC0], 0x8000_0000),
            ("lzcnt32_zero", &[0xF3, 0x0F, 0xBD, 0xC0], 0),
            ("lzcnt32_one", &[0xF3, 0x0F, 0xBD, 0xC0], 1),
            ("lzcnt64_bit32", &[0xF3, 0x48, 0x0F, 0xBD, 0xC0], 0x0000_0001_0000_0000),
            ("lzcnt64_zero", &[0xF3, 0x48, 0x0F, 0xBD, 0xC0], 0),
            ("lzcnt16_one", &[0x66, 0xF3, 0x0F, 0xBD, 0xC0], 0xDEAD_0000_0000_0001),
            ("lzcnt16_zero", &[0x66, 0xF3, 0x0F, 0xBD, 0xC0], 0xDEAD_0000_0000_0000),
            ("tzcnt32_lsb", &[0xF3, 0x0F, 0xBC, 0xC0], 1),
            ("tzcnt32_zero", &[0xF3, 0x0F, 0xBC, 0xC0], 0),
            ("tzcnt32_msb", &[0xF3, 0x0F, 0xBC, 0xC0], 0x8000_0000),
            ("tzcnt64_bit63", &[0xF3, 0x48, 0x0F, 0xBC, 0xC0], 0x8000_0000_0000_0000),
            ("tzcnt16_msb16", &[0x66, 0xF3, 0x0F, 0xBC, 0xC0], 0xDEAD_0000_0000_8000),
            ("popcnt32_zero", &[0xF3, 0x0F, 0xB8, 0xC0], 0),
            ("popcnt32_allones", &[0xF3, 0x0F, 0xB8, 0xC0], 0xFFFF_FFFF),
            ("popcnt32_msb", &[0xF3, 0x0F, 0xB8, 0xC0], 0x8000_0000),
            ("popcnt32_alt", &[0xF3, 0x0F, 0xB8, 0xC0], 0x5555_5555),
            ("popcnt64_allones", &[0xF3, 0x48, 0x0F, 0xB8, 0xC0], u64::MAX),
            ("popcnt16_allones", &[0x66, 0xF3, 0x0F, 0xB8, 0xC0], 0xDEAD_0000_0000_FFFF),
        ];
        for &(name, bytes, rax) in bit_cnt_cases {
            let mut st = clean_state();
            st.set_gpr(reg::RAX, rax);
            cases.push(X86TestCase::bytes(fam, name, bytes.to_vec(), st));
        }

        // Memory operand forms for LZCNT / TZCNT
        let mut st = clean_state();
        st.set_gpr(reg::RDI, X86_DATA_BASE);
        cases.push(
            X86TestCase::bytes(fam, "lzcnt32_mem", vec![0xF3, 0x0F, 0xBD, 0x07], st.clone())
                .with_mem(X86_DATA_BASE, vec![0x00, 0x00, 0x01, 0x00, 0, 0, 0, 0]),
        );
        cases.push(
            X86TestCase::bytes(fam, "lzcnt64_mem", vec![0xF3, 0x48, 0x0F, 0xBD, 0x07], st.clone())
                .with_mem(X86_DATA_BASE, vec![0, 0, 0, 0, 0x01, 0, 0, 0]),
        );
        cases.push(
            X86TestCase::bytes(fam, "tzcnt32_mem", vec![0xF3, 0x0F, 0xBC, 0x07], st.clone())
                .with_mem(X86_DATA_BASE, vec![0x00, 0x01, 0, 0, 0, 0, 0, 0]),
        );
        cases.push(
            X86TestCase::bytes(fam, "tzcnt64_mem", vec![0xF3, 0x48, 0x0F, 0xBC, 0x07], st)
                .with_mem(X86_DATA_BASE, vec![0, 0, 0, 0, 0, 0, 0, 0x80]),
        );

        // BSF / BSR (including zero input where dst is architecturally undefined)
        let bsf_bsr_cases: &[(&str, &[u8], u64)] = &[
            ("bsf32_lsb", &[0x0F, 0xBC, 0xC3], 1),
            ("bsf32_msb", &[0x0F, 0xBC, 0xC3], 0x8000_0000),
            ("bsf32_zero", &[0x0F, 0xBC, 0xC3], 0),
            ("bsf64_zero", &[0x48, 0x0F, 0xBC, 0xC3], 0),
            ("bsf16_zero", &[0x66, 0x0F, 0xBC, 0xC3], 0xDEAD_0000_0000_0000),
            ("bsf64_bit32", &[0x48, 0x0F, 0xBC, 0xC3], 0x0000_0001_0000_0000),
            ("bsf16_0x100", &[0x66, 0x0F, 0xBC, 0xC3], 0xDEAD_0000_0000_0100),
            ("bsr32_lsb", &[0x0F, 0xBD, 0xC3], 1),
            ("bsr32_msb", &[0x0F, 0xBD, 0xC3], 0x8000_0000),
            ("bsr32_zero", &[0x0F, 0xBD, 0xC3], 0),
            ("bsr64_zero", &[0x48, 0x0F, 0xBD, 0xC3], 0),
            ("bsr64_bit63", &[0x48, 0x0F, 0xBD, 0xC3], 0x8000_0000_0000_0000),
            ("bsr32_0xff", &[0x0F, 0xBD, 0xC3], 0xFF),
        ];
        for &(name, bytes, rbx) in bsf_bsr_cases {
            let mut st = clean_state();
            st.set_gpr(reg::RAX, 0xDEAD_BEEF_CAFE_BABE);
            st.set_gpr(reg::RBX, rbx);
            cases.push(X86TestCase::bytes(fam, name, bytes.to_vec(), st));
        }
    }

    // --- BSWAP / XCHG / MOVSX / MOVSXD / OpSize Edge ---
    {
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0xDEAD_DEAD_1234_5678);
        cases.push(X86TestCase::bytes(fam, "bswap_eax", vec![0x0F, 0xC8], st));

        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0x0102_0304_0506_0708);
        cases.push(X86TestCase::bytes(fam, "bswap_rax", vec![0x48, 0x0F, 0xC8], st));

        let mut st = clean_state();
        st.set_gpr(reg::R8, 0xAABB_CCDD_EEFF_0011);
        cases.push(X86TestCase::bytes(fam, "bswap_r8", vec![0x49, 0x0F, 0xC8], st));

        let mut st = clean_state();
        st.set_gpr(reg::R15, 0xDEAD_DEAD_AABB_CCDD);
        cases.push(X86TestCase::bytes(fam, "bswap_r15d", vec![0x41, 0x0F, 0xCF], st));

        // XCHG (note `41 90` = XCHG R8D, EAX, NOT NOP!)
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0xDEAD_0000_1111_1111);
        st.set_gpr(reg::RBX, 0xBEEF_0000_2222_2222);
        st.set_gpr(reg::R8, 0xCAFE_0000_3333_3333);
        cases.push(X86TestCase::bytes(fam, "xchg_eax_ebx", vec![0x93], st.clone()));
        cases.push(X86TestCase::bytes(fam, "xchg_rax_rbx", vec![0x48, 0x93], st.clone()));
        cases.push(X86TestCase::bytes(fam, "xchg_ax_bx", vec![0x66, 0x93], st.clone()));
        cases.push(X86TestCase::bytes(fam, "xchg_r8d_eax_41_90", vec![0x41, 0x90], st.clone()));
        cases.push(X86TestCase::bytes(fam, "xchg_rax_r8_49_90", vec![0x49, 0x90], st.clone()));
        cases.push(X86TestCase::bytes(fam, "xchg_ebx_eax_modrm", vec![0x87, 0xC3], st.clone()));
        cases.push(X86TestCase::bytes(fam, "xchg_al_bl", vec![0x86, 0xD8], st));

        // MOVSX / MOVSXD (including 63 C3 without REX.W!)
        let movsx_cases: &[(&str, &[u8], usize, u64)] = &[
            ("movsx_eax_bl_neg", &[0x0F, 0xBE, 0xC3], reg::RBX, 0x80),
            ("movsx_eax_bl_pos", &[0x0F, 0xBE, 0xC3], reg::RBX, 0x7F),
            ("movsx_rax_bl_neg", &[0x48, 0x0F, 0xBE, 0xC3], reg::RBX, 0xFF),
            ("movsx_eax_bx_neg", &[0x0F, 0xBF, 0xC3], reg::RBX, 0x8000),
            ("movsx_rax_bx_neg", &[0x48, 0x0F, 0xBF, 0xC3], reg::RBX, 0x8000),
            ("movsxd_rax_ebx_neg", &[0x48, 0x63, 0xC3], reg::RBX, 0x8000_0000),
            ("movsxd_rax_ebx_pos", &[0x48, 0x63, 0xC3], reg::RBX, 0x7FFF_FFFF),
            ("movsxd_eax_ebx_norexw", &[0x63, 0xC3], reg::RBX, 0x8000_0000),
            ("movsx_eax_r8b_neg", &[0x41, 0x0F, 0xBE, 0xC0], reg::R8, 0xFE),
        ];
        for &(name, bytes, r, v) in movsx_cases {
            let mut st = clean_state();
            st.set_gpr(reg::RAX, 0xDEAD_BEEF_CAFE_BABE);
            st.set_gpr(r, v);
            cases.push(X86TestCase::bytes(fam, name, bytes.to_vec(), st));
        }

        // OpSize Edge (16-bit prefix 0x66 preserving upper 48 bits, from kvm-tests-fp-edge.cpp)
        let opsize16: &[(&str, &[u8], u64, u64)] = &[
            ("op16_add_ax_cx_ovfl", &[0x66, 0x01, 0xC8], 0xDEAD_0000_BEEF_7FFF, 0x1234_5678_0000_0001),
            ("op16_sub_ax_cx_borrow", &[0x66, 0x29, 0xC8], 0xDEAD_0000_BEEF_0000, 0x1234_5678_0000_0001),
            ("op16_imul_ax_cx_ovfl", &[0x66, 0x0F, 0xAF, 0xC1], 0xDEAD_0000_BEEF_0100, 0x1234_5678_0000_0100),
            ("op16_movzx_ax_cl", &[0x66, 0x0F, 0xB6, 0xC1], 0xDEAD_0000_BEEF_AAAA, 0xFF),
            ("op16_shl_ax_1", &[0x66, 0xD1, 0xE0], 0xDEAD_0000_BEEF_C000, 0),
            ("op16_cmp_ax_cx_sign", &[0x66, 0x39, 0xC8], 0xDEAD_0000_BEEF_8000, 0x1234_5678_0000_7FFF),
            ("op16_inc_ax_wrap", &[0x66, 0xFF, 0xC0], 0xDEAD_0000_BEEF_FFFF, 0),
            ("op16_xchg_ax_cx", &[0x66, 0x91], 0xDEAD_0000_BEEF_1234, 0x1234_5678_0000_5678),
        ];
        for &(name, bytes, rax, rcx) in opsize16 {
            let mut st = clean_state();
            st.set_gpr(reg::RAX, rax);
            st.set_gpr(reg::RCX, rcx);
            cases.push(X86TestCase::bytes(fam, name, bytes.to_vec(), st));
        }
    }
}

/// Vectors from `sail-x86/kvm/kvm-tests-baseline.cpp`.
fn add_sail_baseline_cases(cases: &mut Vec<X86TestCase>) {
    let fam = "sail_baseline";

    // --- State preservation with DF set/clear ---
    for &df in &[false, true] {
        let mut st = clean_state();
        if df {
            st.rflags |= RFLAGS_DF;
        }
        st.set_gpr(reg::RAX, 0x0123_4567_89AB_CDEF);
        st.xmm[1] = xmm_u64(0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3210);
        let sfx = if df { "df1" } else { "df0" };
        cases.push(X86TestCase::bytes(fam, format!("preserve_nop_{sfx}"), vec![0x90], st.clone()));
        cases.push(X86TestCase::bytes(
            fam,
            format!("preserve_movdqa_{sfx}"),
            vec![0x66, 0x0F, 0x6F, 0xC1],
            st.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            format!("preserve_shl_al_0_{sfx}"),
            vec![0xC0, 0xE0, 0x00],
            st,
        ));
    }

    // --- ALU reg,imm (Group 1: 83 imm8 sign-ext, 81 imm32) ---
    {
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 100);
        let imm_cases: &[(&str, &[u8], bool)] = &[
            ("alu_add_imm8", &[0x48, 0x83, 0xC0, 0x2A], false),
            ("alu_sub_imm8", &[0x48, 0x83, 0xE8, 0x0A], false),
            ("alu_and_imm8", &[0x48, 0x83, 0xE0, 0x0F], false),
            ("alu_xor_imm8_neg1", &[0x48, 0x83, 0xF0, 0xFF], false),
            ("alu_cmp_imm8", &[0x48, 0x83, 0xF8, 0x64], false),
            ("alu_adc_imm8_cf1", &[0x48, 0x83, 0xD0, 0x05], true),
            ("alu_sbb_imm8_cf1", &[0x48, 0x83, 0xD8, 0x05], true),
            ("alu_add_imm32", &[0x48, 0x81, 0xC0, 0x00, 0x01, 0x00, 0x00], false),
            ("alu_add_neg1_imm8", &[0x48, 0x83, 0xC0, 0xFF], false),
        ];
        for &(name, bytes, cf) in imm_cases {
            let mut s = st.clone();
            if cf {
                s.rflags |= RFLAGS_CF;
            }
            cases.push(X86TestCase::bytes(fam, name, bytes.to_vec(), s));
        }
    }

    // --- All 16 SETcc + CMOVcc conditions across 4 flag states ---
    {
        let cc_names = [
            "o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g",
        ];
        let flag_states: &[(&str, u64)] = &[
            ("cf", RFLAGS_DEFAULT | RFLAGS_CF),
            ("zf_pf", RFLAGS_DEFAULT | RFLAGS_ZF | RFLAGS_PF),
            ("sf", RFLAGS_DEFAULT | RFLAGS_SF),
            ("sf_of", RFLAGS_DEFAULT | RFLAGS_SF | RFLAGS_OF),
        ];
        for (cc, &cc_name) in cc_names.iter().enumerate() {
            for &(fl_name, fl) in flag_states {
                let mut st = clean_state();
                st.set_gpr(reg::RAX, 0xDEAD_BEEF_CAFE_0055);
                st.rflags = fl;
                cases.push(X86TestCase::bytes(
                    fam,
                    format!("set{cc_name}_{fl_name}"),
                    vec![0x0F, (0x90 + cc) as u8, 0xC0],
                    st,
                ));
            }
        }
        for &(cc_name, op, fl_t, fl_f) in &[
            ("cmove", 0x44u8, RFLAGS_DEFAULT | RFLAGS_ZF, RFLAGS_DEFAULT | RFLAGS_CF),
            ("cmovb", 0x42u8, RFLAGS_DEFAULT | RFLAGS_CF, RFLAGS_DEFAULT | RFLAGS_ZF),
            ("cmovl", 0x4Cu8, RFLAGS_DEFAULT | RFLAGS_SF, RFLAGS_DEFAULT | RFLAGS_SF | RFLAGS_OF),
            ("cmovg", 0x4Fu8, RFLAGS_DEFAULT | RFLAGS_CF, RFLAGS_DEFAULT | RFLAGS_ZF),
        ] {
            for &(label, fl) in &[("taken", fl_t), ("nottaken", fl_f)] {
                let mut st = clean_state();
                st.set_gpr(reg::RAX, 0x1111_2222_3333_4444);
                st.set_gpr(reg::RBX, 42);
                st.rflags = fl;
                cases.push(X86TestCase::bytes(
                    fam,
                    format!("{cc_name}_{label}"),
                    vec![0x48, 0x0F, op, 0xC3],
                    st,
                ));
            }
        }
    }

    // --- Branches (JE, JL, JMP rel8) ---
    {
        let br_cases: &[(&str, &[u8], u64)] = &[
            ("je_taken", &[0x74, 0x03, 0x48, 0xFF, 0xC0], RFLAGS_DEFAULT | RFLAGS_ZF),
            ("je_nottaken", &[0x74, 0x03, 0x48, 0xFF, 0xC0], RFLAGS_DEFAULT),
            ("jl_taken", &[0x7C, 0x03, 0x48, 0xFF, 0xC0], RFLAGS_DEFAULT | RFLAGS_SF),
            ("jl_nottaken", &[0x7C, 0x03, 0x48, 0xFF, 0xC0], RFLAGS_DEFAULT),
            ("jmp_rel8", &[0xEB, 0x03, 0x48, 0xFF, 0xC0], RFLAGS_DEFAULT),
        ];
        for &(name, bytes, fl) in br_cases {
            let mut st = clean_state();
            st.rflags = fl;
            cases.push(
                X86TestCase::bytes(fam, name, bytes.to_vec(), st).with_steps(4, true),
            );
        }
    }

    // --- BT/BTS/BTR/BTC register, immediate, AND far signed memory offsets! ---
    {
        let bt_reg_cases: &[(&str, &[u8], u64, u64)] = &[
            ("bt_reg_set", &[0x48, 0x0F, 0xA3, 0xD8], 0x80, 7),
            ("bt_reg_clear", &[0x48, 0x0F, 0xA3, 0xD8], 0x80, 6),
            ("bt32_reg_wrap", &[0x0F, 0xA3, 0xD8], 1, 32),
            ("bts_reg", &[0x48, 0x0F, 0xAB, 0xD8], 0, 5),
            ("btr_reg", &[0x48, 0x0F, 0xB3, 0xD8], u64::MAX, 63),
            ("btc_reg", &[0x48, 0x0F, 0xBB, 0xD8], 0, 10),
            ("bt_imm63", &[0x48, 0x0F, 0xBA, 0xE0, 0x3F], 0x8000_0000_0000_0000, 0),
            ("bts_imm0", &[0x48, 0x0F, 0xBA, 0xE8, 0x00], 0, 0),
            ("btr_imm31", &[0x48, 0x0F, 0xBA, 0xF0, 0x1F], u64::MAX, 0),
            ("btc32_imm7", &[0x0F, 0xBA, 0xF8, 0x07], 0x80, 0),
        ];
        for &(name, bytes, rax, rbx) in bt_reg_cases {
            let mut st = clean_state();
            st.set_gpr(reg::RAX, rax);
            st.set_gpr(reg::RBX, rbx);
            cases.push(X86TestCase::bytes(fam, name, bytes.to_vec(), st));
        }

        // Far signed memory bit offsets (from `Baseline/BT mem far` in kvm-tests-baseline.cpp).
        let page: Vec<u8> = (0..0x1000usize)
            .map(|i| (0x35usize.wrapping_add(i.wrapping_mul(7))) as u8)
            .collect();
        let far_cases: &[(&str, &[u8], u64)] = &[
            ("bt_mem64_p5000", &[0x48, 0x0F, 0xA3, 0x07], 5000),
            ("bt_mem64_p16381", &[0x48, 0x0F, 0xA3, 0x07], 16381),
            ("bt_mem64_m5000", &[0x48, 0x0F, 0xA3, 0x07], (-5000i64) as u64),
            ("bt_mem64_m1", &[0x48, 0x0F, 0xA3, 0x07], (-1i64) as u64),
            ("bts_mem64_p5000", &[0x48, 0x0F, 0xAB, 0x07], 5000),
            ("btr_mem64_p5001", &[0x48, 0x0F, 0xB3, 0x07], 5001),
            ("btc_mem64_p5002", &[0x48, 0x0F, 0xBB, 0x07], 5002),
            ("bts_mem64_m5000", &[0x48, 0x0F, 0xAB, 0x07], (-5000i64) as u64),
            ("btr_mem64_m5001", &[0x48, 0x0F, 0xB3, 0x07], (-5001i64) as u64),
            ("btc_mem64_m5002", &[0x48, 0x0F, 0xBB, 0x07], (-5002i64) as u64),
            ("bt_mem32_p9000", &[0x0F, 0xA3, 0x07], 9000),
            ("bts_mem32_m9000", &[0x0F, 0xAB, 0x07], ((-9000i32) as u32) as u64),
            ("bt_mem16_p15000", &[0x66, 0x0F, 0xA3, 0x07], 15000),
            ("btc_mem16_m2000", &[0x66, 0x0F, 0xBB, 0x07], ((-2000i16) as u16) as u64),
        ];
        for &(name, bytes, off) in far_cases {
            let mut st = clean_state();
            st.set_gpr(reg::RDI, X86_DATA_BASE + 0x800);
            st.set_gpr(reg::RAX, off);
            cases.push(with_watch_4k(
                X86TestCase::bytes(fam, name, bytes.to_vec(), st)
                    .with_mem(X86_DATA_BASE, page.clone()),
            ));
        }
    }

    // --- Stack operations, CALL/RET, RET imm16 ---
    {
        let mut st = clean_state();
        st.set_gpr(reg::RBX, 0xDEAD_BEEF_CAFE_BABE);
        cases.push(
            X86TestCase::bytes(fam, "push_rbx_pop_rax", vec![0x53, 0x58], st).with_steps(4, true),
        );
        cases.push(
            X86TestCase::bytes(fam, "push_imm8_neg1_pop_rax", vec![0x6A, 0xFF, 0x58], clean_state())
                .with_steps(4, true),
        );
        cases.push(
            X86TestCase::bytes(
                fam,
                "push_imm32_pop_rax",
                vec![0x68, 0x78, 0x56, 0x34, 0x12, 0x58],
                clean_state(),
            )
            .with_steps(4, true),
        );
        // CALL +2 -> RET -> returns to JMP +1 -> end
        cases.push(
            X86TestCase::bytes(
                fam,
                "call_ret",
                vec![0xE8, 0x02, 0x00, 0x00, 0x00, 0xEB, 0x01, 0xC3],
                clean_state(),
            )
            .with_steps(6, true),
        );
        // CALL +2 -> INC RAX; RET -> returns to JMP +4 -> end
        cases.push(
            X86TestCase::bytes(
                fam,
                "call_inc_ret",
                vec![0xE8, 0x02, 0x00, 0x00, 0x00, 0xEB, 0x04, 0x48, 0xFF, 0xC0, 0xC3],
                clean_state(),
            )
            .with_steps(8, true),
        );
        // CALL +2 -> RET 8 (C2 08 00) -> returns to JMP +3 -> end
        cases.push(
            X86TestCase::bytes(
                fam,
                "call_ret_imm16_8",
                vec![0xE8, 0x02, 0x00, 0x00, 0x00, 0xEB, 0x03, 0xC2, 0x08, 0x00],
                clean_state(),
            )
            .with_steps(6, true),
        );
    }

    // --- LEA (SIB, 32-bit operand, 67h 32-bit address wrap, RIP-relative) ---
    {
        let mut st = clean_state();
        st.set_gpr(reg::RBX, 100);
        st.set_gpr(reg::RCX, 7);
        st.set_gpr(reg::RSI, 0x1000);
        cases.push(X86TestCase::bytes(
            fam,
            "lea_sib_rbx_rcx2",
            vec![0x48, 0x8D, 0x04, 0x4B],
            st.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            "lea_sib_rbx_rcx8_d8",
            vec![0x48, 0x8D, 0x44, 0xCB, 0x10],
            st.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            "lea_rsi_disp32",
            vec![0x48, 0x8D, 0x86, 0x00, 0x01, 0x00, 0x00],
            st.clone(),
        ));
        // RIP-relative LEA RAX, [RIP + 0x1234]
        cases.push(X86TestCase::bytes(
            fam,
            "lea_rip_rel",
            vec![0x48, 0x8D, 0x05, 0x34, 0x12, 0x00, 0x00],
            st,
        ));

        // LEA EAX, [RBX + RCX] (32-bit op, 64-bit addr, zero-extends)
        let mut st = clean_state();
        st.set_gpr(reg::RBX, 0x1_0000_0000);
        st.set_gpr(reg::RCX, 0x2_0000_0000);
        cases.push(X86TestCase::bytes(fam, "lea_eax_64addr", vec![0x8D, 0x04, 0x0B], st));

        // LEA RAX, [EBX + ECX] (67h 32-bit addr truncation + wrap)
        let mut st = clean_state();
        st.set_gpr(reg::RBX, 0x0000_0001_0000_1000);
        st.set_gpr(reg::RCX, 0x0000_0002_0000_0200);
        cases.push(X86TestCase::bytes(
            fam,
            "lea_rax_67h_trunc",
            vec![0x67, 0x48, 0x8D, 0x04, 0x0B],
            st,
        ));

        let mut st = clean_state();
        st.set_gpr(reg::RBX, 0xFFFF_FF00);
        st.set_gpr(reg::RCX, 0x0000_0200);
        cases.push(X86TestCase::bytes(
            fam,
            "lea_rax_67h_wrap32",
            vec![0x67, 0x48, 0x8D, 0x04, 0x0B],
            st,
        ));

        let mut st = clean_state();
        st.set_gpr(reg::RBX, 0x0000_0001_0000_0100);
        st.set_gpr(reg::RCX, 0x0000_0002_0000_0008);
        cases.push(X86TestCase::bytes(
            fam,
            "lea_rax_67h_sib_disp8",
            vec![0x67, 0x48, 0x8D, 0x44, 0x8B, 0x10],
            st,
        ));
    }

    // --- Memory operands, SHLD/SHRD, MOV r/m8 imm8 ---
    {
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 100);
        st.set_gpr(reg::RCX, 4);
        st.set_gpr(reg::RDI, X86_DATA_BASE);
        cases.push(
            X86TestCase::bytes(fam, "mem_add_mem_rax", vec![0x48, 0x01, 0x07], st.clone())
                .with_mem(X86_DATA_BASE, vec![42, 0, 0, 0, 0, 0, 0, 0]),
        );
        cases.push(
            X86TestCase::bytes(fam, "mem_shl_qword_cl", vec![0x48, 0xD3, 0x27], st.clone())
                .with_mem(X86_DATA_BASE, vec![0xFF, 0, 0, 0, 0, 0, 0, 0]),
        );
        cases.push(
            X86TestCase::bytes(fam, "mem_inc_qword_ovfl", vec![0x48, 0xFF, 0x07], st)
                .with_mem(
                    X86_DATA_BASE,
                    vec![0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F],
                ),
        );

        let mut ds = clean_state();
        ds.set_gpr(reg::RAX, 0x1234_5678_9ABC_DEF0);
        ds.set_gpr(reg::RBX, 0xFEDC_BA98_7654_3210);
        ds.set_gpr(reg::RCX, 8);
        cases.push(X86TestCase::bytes(fam, "shld_cl8", vec![0x48, 0x0F, 0xA5, 0xD8], ds.clone()));
        cases.push(X86TestCase::bytes(fam, "shrd_cl8", vec![0x48, 0x0F, 0xAD, 0xD8], ds.clone()));
        ds.set_gpr(reg::RCX, 1);
        cases.push(X86TestCase::bytes(fam, "shld_cl1", vec![0x48, 0x0F, 0xA5, 0xD8], ds.clone()));
        cases.push(X86TestCase::bytes(fam, "shrd_cl1", vec![0x48, 0x0F, 0xAD, 0xD8], ds.clone()));
        cases.push(X86TestCase::bytes(
            fam,
            "shld_imm4",
            vec![0x48, 0x0F, 0xA4, 0xD8, 0x04],
            ds.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            "shrd_imm4",
            vec![0x48, 0x0F, 0xAC, 0xD8, 0x04],
            ds,
        ));

        // C6 /0 ib: MOV r/m8, imm8 (bl, ah, sil REX, r8b, r15b, mem)
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0x1122_3344_5566_7788);
        st.set_gpr(reg::RBX, 0x1122_3344_5566_7788);
        st.set_gpr(reg::RSI, 0x1122_3344_5566_7788);
        st.set_gpr(reg::R8, 0x1122_3344_5566_7788);
        st.set_gpr(reg::R15, 0x1122_3344_5566_7788);
        st.set_gpr(reg::RDI, X86_DATA_BASE);
        cases.push(X86TestCase::bytes(fam, "mov_bl_imm8", vec![0xC6, 0xC3, 0x5A], st.clone()));
        cases.push(X86TestCase::bytes(fam, "mov_ah_imm8", vec![0xC6, 0xC4, 0xA5], st.clone()));
        cases.push(X86TestCase::bytes(
            fam,
            "mov_sil_imm8_rex",
            vec![0x40, 0xC6, 0xC6, 0x80],
            st.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            "mov_r8b_imm8",
            vec![0x41, 0xC6, 0xC0, 0x7F],
            st.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            "mov_r15b_imm8",
            vec![0x41, 0xC6, 0xC7, 0x00],
            st.clone(),
        ));
        cases.push(
            X86TestCase::bytes(fam, "mov_mem8_disp3_imm8", vec![0xC6, 0x47, 0x03, 0xFF], st)
                .with_mem(X86_DATA_BASE, vec![0xCC; 8]),
        );
    }

    // --- D0 /digit: Shift/rotate r/m8 by 1 (bl, ch, r10b, [rdi]) ---
    {
        let ops: &[(&str, u8, bool)] = &[
            ("rol", 0, false),
            ("ror", 1, false),
            ("rcl", 2, true),
            ("rcr", 3, true),
            ("shl", 4, false),
            ("shr", 5, false),
            ("sar", 7, false),
        ];
        for &(op_name, d, reads_cf) in ops {
            for &val in &[0x00u8, 0x7F, 0x80, 0xFF, 0x81] {
                let mut st = clean_state();
                st.set_gpr(reg::RBX, 0xDEAD_BEEF_CAFE_0000 | val as u64);
                if reads_cf {
                    st.rflags |= RFLAGS_CF;
                }
                cases.push(X86TestCase::bytes(
                    fam,
                    format!("d0_{op_name}_bl_{val:02x}"),
                    vec![0xD0, 0xC3 | (d << 3)],
                    st,
                ));
            }
            // High-byte register CH
            let mut st_ch = clean_state();
            st_ch.set_gpr(reg::RCX, 0xDEAD_BEEF_0000_8155);
            st_ch.rflags |= RFLAGS_CF;
            cases.push(X86TestCase::bytes(
                fam,
                format!("d0_{op_name}_ch"),
                vec![0xD0, 0xC5 | (d << 3)],
                st_ch,
            ));
            // REX.B r10b
            let mut st_r10 = clean_state();
            st_r10.set_gpr(reg::R10, 0xDEAD_BEEF_0000_0081);
            cases.push(X86TestCase::bytes(
                fam,
                format!("d0_{op_name}_r10b"),
                vec![0x41, 0xD0, 0xC2 | (d << 3)],
                st_r10,
            ));
            // Memory byte [rdi]
            let mut st_m = clean_state();
            st_m.set_gpr(reg::RDI, X86_DATA_BASE);
            st_m.rflags |= RFLAGS_CF;
            cases.push(
                X86TestCase::bytes(fam, format!("d0_{op_name}_mem8"), vec![0xD0, 0x07 | (d << 3)], st_m)
                    .with_mem(X86_DATA_BASE, vec![0x81, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC]),
            );
        }
    }

    // --- CMPXCHG (64-bit, r/m8, high-byte ch/dh, r8b/r9b, LOCK mem, accumulator-as-dest!) ---
    {
        for &equal in &[true, false] {
            let sfx = if equal { "eq" } else { "ne" };
            let dest = if equal { 0x42u8 } else { 0x99u8 };

            let mut st = clean_state();
            st.set_gpr(reg::RAX, 0xDEAD_0000_0000_0042);
            st.set_gpr(reg::RBX, 0xBEEF_0000_0000_0000 | dest as u64);
            st.set_gpr(reg::RCX, 0xCAFE_0000_0000_0077);
            cases.push(X86TestCase::bytes(
                fam,
                format!("cmpxchg_bl_cl_{sfx}"),
                vec![0x0F, 0xB0, 0xCB],
                st,
            ));

            // High-byte regs ch, dh
            let mut h = clean_state();
            h.set_gpr(reg::RAX, 0xDEAD_0000_0000_0042);
            h.set_gpr(reg::RCX, 0x1111_0000_0000_00AA | ((dest as u64) << 8));
            h.set_gpr(reg::RDX, 0x2222_0000_0000_77BB);
            cases.push(X86TestCase::bytes(
                fam,
                format!("cmpxchg_ch_dh_{sfx}"),
                vec![0x0F, 0xB0, 0xF5],
                h,
            ));

            // REX.R+B r8b, r9b
            let mut r = clean_state();
            r.set_gpr(reg::RAX, 0x42);
            r.set_gpr(reg::R8, 0x1111_0000_0000_0000 | dest as u64);
            r.set_gpr(reg::R9, 0x77);
            cases.push(X86TestCase::bytes(
                fam,
                format!("cmpxchg_r8b_r9b_{sfx}"),
                vec![0x45, 0x0F, 0xB0, 0xC8],
                r,
            ));

            // Memory & LOCK memory
            let mut m = clean_state();
            m.set_gpr(reg::RAX, 0x42);
            m.set_gpr(reg::RCX, 0x77);
            m.set_gpr(reg::RDI, X86_DATA_BASE);
            let mut data = vec![0xCCu8; 8];
            data[0] = dest;
            cases.push(
                X86TestCase::bytes(
                    fam,
                    format!("cmpxchg_mem8_{sfx}"),
                    vec![0x0F, 0xB0, 0x0F],
                    m.clone(),
                )
                .with_mem(X86_DATA_BASE, data.clone()),
            );
            cases.push(
                X86TestCase::bytes(
                    fam,
                    format!("lock_cmpxchg_mem8_{sfx}"),
                    vec![0xF0, 0x0F, 0xB0, 0x0F],
                    m,
                )
                .with_mem(X86_DATA_BASE, data),
            );
        }

        // Accumulator as destination (always compares equal!)
        let mut a = clean_state();
        a.set_gpr(reg::RAX, 0xDEAD_BEEF_0000_0042);
        a.set_gpr(reg::RCX, 0x1234_5678_7777_7777);
        cases.push(X86TestCase::bytes(fam, "cmpxchg_al_cl_accum_dst", vec![0x0F, 0xB0, 0xC8], a.clone()));
        cases.push(X86TestCase::bytes(fam, "cmpxchg_ax_cx_accum_dst", vec![0x66, 0x0F, 0xB1, 0xC8], a.clone()));
        cases.push(X86TestCase::bytes(fam, "cmpxchg_eax_ecx_accum_dst", vec![0x0F, 0xB1, 0xC8], a.clone()));
        cases.push(X86TestCase::bytes(fam, "cmpxchg_rax_rcx_accum_dst", vec![0x48, 0x0F, 0xB1, 0xC8], a));
    }

    // --- XADD (64-bit, r/m8, ch/dh, r8b/r9b, LOCK mem, same-register al,al!) ---
    {
        for &(p0, p1) in &[(0x01u8, 0x02u8), (0x7F, 0x01), (0xFF, 0x01), (0x80, 0x80)] {
            let mut st = clean_state();
            st.set_gpr(reg::RBX, 0xDEAD_0000_0000_0000 | p0 as u64);
            st.set_gpr(reg::RCX, 0xBEEF_0000_0000_0000 | p1 as u64);
            cases.push(X86TestCase::bytes(
                fam,
                format!("xadd_bl_cl_{p0:02x}_{p1:02x}"),
                vec![0x0F, 0xC0, 0xCB],
                st,
            ));

            let mut h = clean_state();
            h.set_gpr(reg::RCX, 0x1111_0000_0000_00AA | ((p0 as u64) << 8));
            h.set_gpr(reg::RDX, 0x2222_0000_0000_00BB | ((p1 as u64) << 8));
            cases.push(X86TestCase::bytes(
                fam,
                format!("xadd_ch_dh_{p0:02x}_{p1:02x}"),
                vec![0x0F, 0xC0, 0xF5],
                h,
            ));

            let mut m = clean_state();
            m.set_gpr(reg::RCX, p1 as u64);
            m.set_gpr(reg::RDI, X86_DATA_BASE);
            let mut data = vec![0xCCu8; 8];
            data[0] = p0;
            cases.push(
                X86TestCase::bytes(
                    fam,
                    format!("lock_xadd_mem8_{p0:02x}_{p1:02x}"),
                    vec![0xF0, 0x0F, 0xC0, 0x0F],
                    m,
                )
                .with_mem(X86_DATA_BASE, data),
            );
        }
        // Same register for both operands: DEST := DEST + DEST wins over SRC := DEST!
        let mut a = clean_state();
        a.set_gpr(reg::RAX, 0xDEAD_BEEF_0000_0081);
        cases.push(X86TestCase::bytes(fam, "xadd_al_al_same_reg", vec![0x0F, 0xC0, 0xC0], a));
    }

    // --- Multi-instruction chains ---
    {
        let mut chain = clean_state();
        chain.set_gpr(reg::RAX, u64::MAX);
        chain.set_gpr(reg::RBX, 2);
        cases.push(
            X86TestCase::bytes(
                fam,
                "chain_add_adc",
                vec![0x48, 0x01, 0xD8, 0x48, 0x11, 0xCA],
                chain,
            )
            .with_steps(4, true),
        );

        let mut cmpseq = clean_state();
        cmpseq.set_gpr(reg::RAX, 10);
        cmpseq.set_gpr(reg::RBX, 20);
        cmpseq.set_gpr(reg::RCX, 99);
        cases.push(
            X86TestCase::bytes(
                fam,
                "chain_cmp_cmovl_taken",
                vec![0x48, 0x39, 0xD8, 0x48, 0x0F, 0x4C, 0xC1],
                cmpseq.clone(),
            )
            .with_steps(4, true),
        );
        cmpseq.set_gpr(reg::RAX, 30);
        cases.push(
            X86TestCase::bytes(
                fam,
                "chain_cmp_cmovl_nottaken",
                vec![0x48, 0x39, 0xD8, 0x48, 0x0F, 0x4C, 0xC1],
                cmpseq,
            )
            .with_steps(4, true),
        );
    }

    // --- REP String ops (fwd/bwd/zero movsb, movsq, stosb/d/q, repe cmpsb, repne scasb) ---
    {
        let mut data = vec![0u8; 512];
        for i in 0..16 {
            data[i] = (0x10 + i) as u8;
        }
        let mut st = clean_state();
        st.set_gpr(reg::RCX, 8);
        st.set_gpr(reg::RSI, X86_DATA_BASE);
        st.set_gpr(reg::RDI, X86_DATA_BASE + 256);
        cases.push(with_watch_4k(
            X86TestCase::bytes(fam, "rep_movsb_fwd8", vec![0xF3, 0xA4], st.clone())
                .with_mem(X86_DATA_BASE, data.clone())
                .with_steps(32, true),
        ));

        // Backward DF=1
        let mut st_bwd = clean_state();
        st_bwd.set_gpr(reg::RCX, 4);
        st_bwd.set_gpr(reg::RSI, X86_DATA_BASE + 3);
        st_bwd.set_gpr(reg::RDI, X86_DATA_BASE + 256 + 3);
        st_bwd.rflags |= RFLAGS_DF;
        let mut bwd_data = vec![0u8; 512];
        bwd_data[0..4].copy_from_slice(&[0xAA, 0xBB, 0xCC, 0xDD]);
        cases.push(with_watch_4k(
            X86TestCase::bytes(fam, "rep_movsb_bwd4", vec![0xF3, 0xA4], st_bwd)
                .with_mem(X86_DATA_BASE, bwd_data)
                .with_steps(32, true),
        ));

        // Zero count no-op
        let mut st_z = st.clone();
        st_z.set_gpr(reg::RCX, 0);
        cases.push(with_watch_4k(
            X86TestCase::bytes(fam, "rep_movsb_zero", vec![0xF3, 0xA4], st_z)
                .with_mem(X86_DATA_BASE, data.clone())
                .with_steps(4, true),
        ));

        // REP MOVSQ 2 qwords
        let mut st_q = st;
        st_q.set_gpr(reg::RCX, 2);
        cases.push(with_watch_4k(
            X86TestCase::bytes(fam, "rep_movsq_fwd2", vec![0xF3, 0x48, 0xA5], st_q)
                .with_mem(X86_DATA_BASE, data)
                .with_steps(16, true),
        ));

        // REP STOSB / STOSD / STOSQ
        let mut st_s = clean_state();
        st_s.set_gpr(reg::RAX, 0x0102_0304_0506_0742);
        st_s.set_gpr(reg::RCX, 8);
        st_s.set_gpr(reg::RDI, X86_DATA_BASE);
        cases.push(
            X86TestCase::bytes(fam, "rep_stosb_8", vec![0xF3, 0xAA], st_s.clone())
                .with_steps(32, true),
        );
        st_s.set_gpr(reg::RCX, 2);
        cases.push(
            X86TestCase::bytes(fam, "rep_stosd_2", vec![0xF3, 0xAB], st_s.clone())
                .with_steps(16, true),
        );
        st_s.set_gpr(reg::RCX, 1);
        cases.push(
            X86TestCase::bytes(fam, "rep_stosq_1", vec![0xF3, 0x48, 0xAB], st_s)
                .with_steps(16, true),
        );

        // REPE CMPSB equal & diff@2
        let mut cdata = vec![0u8; 512];
        cdata[0..4].copy_from_slice(&[0x11, 0x22, 0x33, 0x44]);
        cdata[256..260].copy_from_slice(&[0x11, 0x22, 0x33, 0x44]);
        let mut st_c = clean_state();
        st_c.set_gpr(reg::RCX, 4);
        st_c.set_gpr(reg::RSI, X86_DATA_BASE);
        st_c.set_gpr(reg::RDI, X86_DATA_BASE + 256);
        cases.push(
            X86TestCase::bytes(fam, "repe_cmpsb_equal", vec![0xF3, 0xA6], st_c.clone())
                .with_mem(X86_DATA_BASE, cdata.clone())
                .with_steps(16, true),
        );
        cdata[258] = 0xFF;
        cases.push(
            X86TestCase::bytes(fam, "repe_cmpsb_diff2", vec![0xF3, 0xA6], st_c)
                .with_mem(X86_DATA_BASE, cdata)
                .with_steps(16, true),
        );

        // REPNE SCASB found & notfound
        let mut st_sc = clean_state();
        st_sc.set_gpr(reg::RAX, 0x42);
        st_sc.set_gpr(reg::RCX, 8);
        st_sc.set_gpr(reg::RDI, X86_DATA_BASE);
        cases.push(
            X86TestCase::bytes(fam, "repne_scasb_found", vec![0xF2, 0xAE], st_sc.clone())
                .with_mem(X86_DATA_BASE, vec![0, 1, 2, 0x42, 4, 5, 6, 7])
                .with_steps(16, true),
        );
        st_sc.set_gpr(reg::RAX, 0xFF);
        st_sc.set_gpr(reg::RCX, 4);
        cases.push(
            X86TestCase::bytes(fam, "repne_scasb_notfound", vec![0xF2, 0xAE], st_sc)
                .with_mem(X86_DATA_BASE, vec![0, 1, 2, 3])
                .with_steps(16, true),
        );
    }

    // --- Sign-extension conversions (CBW/CWDE/CDQE/CWD/CDQ/CQO) + CLD/STD ---
    {
        let mut mv = clean_state();
        mv.set_gpr(reg::RAX, 0x1234_5678_9ABC_DE80);
        cases.push(X86TestCase::bytes(fam, "cbw_neg", vec![0x66, 0x98], mv.clone()));
        mv.set_gpr(reg::RAX, 0x1234_5678_9ABC_8000);
        cases.push(X86TestCase::bytes(fam, "cwde_neg", vec![0x98], mv.clone()));
        mv.set_gpr(reg::RAX, 0x1234_5678_8000_0000);
        cases.push(X86TestCase::bytes(fam, "cdqe_neg", vec![0x48, 0x98], mv.clone()));
        mv.set_gpr(reg::RAX, 0x8000);
        mv.set_gpr(reg::RDX, 0xDEAD_BEEF_1234_5678);
        cases.push(X86TestCase::bytes(fam, "cwd_neg", vec![0x66, 0x99], mv.clone()));
        mv.set_gpr(reg::RAX, 0x8000_0000);
        cases.push(X86TestCase::bytes(fam, "cdq_neg", vec![0x99], mv.clone()));
        mv.set_gpr(reg::RAX, 0x8000_0000_0000_0000);
        cases.push(X86TestCase::bytes(fam, "cqo_neg", vec![0x48, 0x99], mv.clone()));
        mv.set_gpr(reg::RAX, 0x7FFF_FFFF_FFFF_FFFF);
        cases.push(X86TestCase::bytes(fam, "cqo_pos", vec![0x48, 0x99], mv));

        let mut fl_s = clean_state();
        fl_s.rflags |= RFLAGS_DF;
        cases.push(X86TestCase::bytes(fam, "cld", vec![0xFC], fl_s));
        cases.push(X86TestCase::bytes(fam, "std", vec![0xFD], clean_state()));
    }

    // --- 0x80 /digit ALU r/m8, imm8 (bl, ah, sil, r8b, mem) ---
    {
        let ops: &[(&str, u8, bool)] = &[
            ("add", 0, false),
            ("or", 1, false),
            ("adc", 2, true),
            ("sbb", 3, true),
            ("and", 4, false),
            ("sub", 5, false),
            ("xor", 6, false),
            ("cmp", 7, false),
        ];
        for &(op_name, digit, reads_cf) in ops {
            for &a in &[0x00u8, 0x7F, 0x80, 0xFF] {
                let mut h = clean_state();
                h.set_gpr(reg::RAX, 0xDEAD_0000_0000_00AA | ((a as u64) << 8));
                cases.push(X86TestCase::bytes(
                    fam,
                    format!("alu80_{op_name}_ah_{a:02x}"),
                    vec![0x80, 0xC4 | (digit << 3), 0x0F],
                    h,
                ));

                let mut r = clean_state();
                r.set_gpr(reg::RSI, 0xBEEF_0000_0000_0000 | a as u64);
                if reads_cf {
                    r.rflags |= RFLAGS_CF;
                }
                cases.push(X86TestCase::bytes(
                    fam,
                    format!("alu80_{op_name}_sil_{a:02x}"),
                    vec![0x40, 0x80, 0xC6 | (digit << 3), 0x81],
                    r,
                ));

                let mut x = clean_state();
                x.set_gpr(reg::R8, 0xCAFE_0000_0000_0000 | a as u64);
                cases.push(X86TestCase::bytes(
                    fam,
                    format!("alu80_{op_name}_r8b_{a:02x}"),
                    vec![0x41, 0x80, 0xC0 | (digit << 3), 0xFF],
                    x,
                ));

                let mut m = clean_state();
                m.set_gpr(reg::RDI, X86_DATA_BASE);
                if reads_cf {
                    m.rflags |= RFLAGS_CF;
                }
                let mut data = vec![0xCCu8; 8];
                data[0] = a;
                cases.push(
                    X86TestCase::bytes(
                        fam,
                        format!("alu80_{op_name}_mem_{a:02x}"),
                        vec![0x80, 0x07 | (digit << 3), 0x7F],
                        m,
                    )
                    .with_mem(X86_DATA_BASE, data),
                );
            }
        }
    }

    // --- A8 / A9 TEST AL/AX/EAX/RAX, imm (including REX.W sign-extended imm32) ---
    {
        for &a in &[0x00u8, 0x0F, 0x80, 0xFF, 0x55] {
            for &imm in &[0x00u8, 0x80, 0xFF, 0xAA] {
                let mut st = clean_state();
                st.set_gpr(reg::RAX, 0xDEAD_BEEF_CAFE_0000 | a as u64);
                cases.push(X86TestCase::bytes(
                    fam,
                    format!("test_a8_{a:02x}_{imm:02x}"),
                    vec![0xA8, imm],
                    st,
                ));
            }
        }
        for (vi, &a) in [
            0u64,
            0x8000_0000,
            0xFFFF_FFFF,
            0x0123_4567_89AB_CDEF,
            0x8000_0000_0000_0000,
            0xFFFF_FFFF_0000_0000,
        ]
        .iter()
        .enumerate()
        {
            let mut st = clean_state();
            st.set_gpr(reg::RAX, a);
            cases.push(X86TestCase::bytes(
                fam,
                format!("test_a9_eax_{vi}"),
                vec![0xA9, 0x00, 0x00, 0x00, 0x80],
                st.clone(),
            ));
            cases.push(X86TestCase::bytes(
                fam,
                format!("test_a9_ax_{vi}"),
                vec![0x66, 0xA9, 0x00, 0x80],
                st.clone(),
            ));
            cases.push(X86TestCase::bytes(
                fam,
                format!("test_a9_rax_sext_{vi}"),
                vec![0x48, 0xA9, 0x00, 0x00, 0x00, 0x80],
                st,
            ));
        }
    }

    // --- 8/16/32-bit MUL/IMUL/DIV/IDIV & LOCK BT/BTS/BTR/BTC far memory offset ---
    {
        let mut mul = clean_state();
        mul.set_gpr(reg::RAX, 200);
        mul.set_gpr(reg::RBX, 200);
        cases.push(X86TestCase::bytes(fam, "mul8_bl", vec![0xF6, 0xE3], mul.clone()));
        mul.set_gpr(reg::RAX, 100_000);
        mul.set_gpr(reg::RBX, 100_000);
        cases.push(X86TestCase::bytes(fam, "mul32_ebx", vec![0xF7, 0xE3], mul.clone()));
        mul.set_gpr(reg::RAX, 42);
        mul.set_gpr(reg::RBX, 100);
        cases.push(X86TestCase::bytes(fam, "imul2_rax_rbx", vec![0x48, 0x0F, 0xAF, 0xC3], mul.clone()));
        cases.push(X86TestCase::bytes(fam, "imul3_imm8_neg", vec![0x48, 0x6B, 0xC3, 0xF6], mul.clone()));
        cases.push(X86TestCase::bytes(
            fam,
            "imul3_imm32",
            vec![0x48, 0x69, 0xC3, 0xE8, 0x03, 0x00, 0x00],
            mul,
        ));

        let mut dv = clean_state();
        dv.set_gpr(reg::RAX, 0);
        dv.set_gpr(reg::RDX, 1);
        dv.set_gpr(reg::RBX, 3);
        cases.push(X86TestCase::bytes(fam, "div64_large_rdx1", vec![0x48, 0xF7, 0xF3], dv.clone()));
        dv.set_gpr(reg::RAX, 1000);
        dv.set_gpr(reg::RDX, 0);
        dv.set_gpr(reg::RBX, 7);
        cases.push(X86TestCase::bytes(fam, "div32_ebx", vec![0xF7, 0xF3], dv.clone()));
        dv.set_gpr(reg::RAX, 100);
        cases.push(X86TestCase::bytes(fam, "idiv8_bl", vec![0xF6, 0xFB], dv));

        // LOCK BTS/BTR/BTC far signed memory bit offset + LOCK ADD/INC/DEC
        let page: Vec<u8> = (0..0x1000usize)
            .map(|i| (0x35usize.wrapping_add(i.wrapping_mul(7))) as u8)
            .collect();
        let mut lm = clean_state();
        lm.set_gpr(reg::RDI, X86_DATA_BASE + 0x800);
        lm.set_gpr(reg::RAX, (-5000i64) as u64);
        cases.push(with_watch_4k(
            X86TestCase::bytes(fam, "lock_bts_mem64_m5000", vec![0xF0, 0x48, 0x0F, 0xAB, 0x07], lm.clone())
                .with_mem(X86_DATA_BASE, page.clone()),
        ));
        cases.push(with_watch_4k(
            X86TestCase::bytes(fam, "lock_btc_mem64_m5000", vec![0xF0, 0x48, 0x0F, 0xBB, 0x07], lm.clone())
                .with_mem(X86_DATA_BASE, page),
        ));
        lm.set_gpr(reg::RAX, 0x1234_5678);
        cases.push(with_watch_4k(
            X86TestCase::bytes(fam, "lock_add_mem64", vec![0xF0, 0x48, 0x01, 0x07], lm.clone())
                .with_mem(X86_DATA_BASE + 0x800, vec![0xFF; 8]),
        ));
        cases.push(with_watch_4k(
            X86TestCase::bytes(fam, "xchg_mem64_rax", vec![0x48, 0x87, 0x07], lm)
                .with_mem(X86_DATA_BASE + 0x800, vec![1, 2, 3, 4, 5, 6, 7, 8]),
        ));
    }
}

/// Vectors from `sail-x86/kvm/kvm-tests-sse.cpp` (supported SSE/SSE2 moves, bitwise,
/// packed integer, shifts, shuffles, `pinsrw`/`pextrw`/`pmovmskb`, and alignment fault vs OK).
fn add_sail_sse_int_cases(cases: &mut Vec<X86TestCase>) {
    let fam = "sail_sse_int";
    let align_data = vec![0x42u8; 64];

    let add_misalign_fault = |cases: &mut Vec<X86TestCase>, name: &str, bytes: &[u8]| {
        let mut st = clean_state();
        st.set_gpr(reg::RDI, X86_DATA_BASE + 1);
        st.xmm[0] = xmm_u64(0x1111_1111_1111_1111, 0x2222_2222_2222_2222);
        cases.push(
            X86TestCase::bytes(fam, name, bytes.to_vec(), st)
                .with_mem(X86_DATA_BASE, align_data.clone())
                .with_gp_sigsegv(),
        );
    };
    let add_misalign_ok = |cases: &mut Vec<X86TestCase>, name: &str, bytes: &[u8]| {
        let mut st = clean_state();
        st.set_gpr(reg::RDI, X86_DATA_BASE + 1);
        st.xmm[0] = xmm_u64(0x1111_1111_1111_1111, 0x2222_2222_2222_2222);
        cases.push(
            X86TestCase::bytes(fam, name, bytes.to_vec(), st)
                .with_mem(X86_DATA_BASE, align_data.clone()),
        );
    };

    // --- 128-bit moves & alignment checks ---
    {
        let mut st = clean_state();
        st.xmm[0] = xmm_u64(0xDEAD_BEEF_CAFE_BABE, 0x1234_5678_9ABC_DEF0);
        cases.push(X86TestCase::bytes(fam, "movaps_xmm2_xmm0", vec![0x0F, 0x28, 0xD0], st.clone()));
        cases.push(X86TestCase::bytes(fam, "movups_xmm2_xmm0", vec![0x0F, 0x10, 0xD0], st.clone()));
        cases.push(X86TestCase::bytes(fam, "movdqa_xmm2_xmm0", vec![0x66, 0x0F, 0x6F, 0xD0], st.clone()));
        cases.push(X86TestCase::bytes(fam, "movdqu_xmm2_xmm0", vec![0xF3, 0x0F, 0x6F, 0xD0], st));

        add_misalign_fault(cases, "movaps_load_misaligned_gp", &[0x0F, 0x28, 0x07]);
        add_misalign_fault(cases, "movaps_store_misaligned_gp", &[0x0F, 0x29, 0x07]);
        add_misalign_fault(cases, "movdqa_load_misaligned_gp", &[0x66, 0x0F, 0x6F, 0x07]);
        add_misalign_fault(cases, "movdqa_store_misaligned_gp", &[0x66, 0x0F, 0x7F, 0x07]);
        add_misalign_ok(cases, "movups_load_misaligned_ok", &[0x0F, 0x10, 0x07]);
        add_misalign_ok(cases, "movups_store_misaligned_ok", &[0x0F, 0x11, 0x07]);
        add_misalign_ok(cases, "movdqu_load_misaligned_ok", &[0xF3, 0x0F, 0x6F, 0x07]);
        add_misalign_ok(cases, "movdqu_store_misaligned_ok", &[0xF3, 0x0F, 0x7F, 0x07]);
        add_misalign_ok(cases, "movq_load_misaligned_ok", &[0xF3, 0x0F, 0x7E, 0x07]);
        add_misalign_ok(cases, "movq_store_misaligned_ok", &[0x66, 0x0F, 0xD6, 0x07]);
        add_misalign_ok(cases, "movd_load_misaligned_ok", &[0x66, 0x0F, 0x6E, 0x07]);
        add_misalign_ok(cases, "movd_store_misaligned_ok", &[0x66, 0x0F, 0x7E, 0x07]);
        add_misalign_ok(cases, "movss_load_misaligned_ok", &[0xF3, 0x0F, 0x10, 0x07]);
        add_misalign_ok(cases, "movss_store_misaligned_ok", &[0xF3, 0x0F, 0x11, 0x07]);
        add_misalign_ok(cases, "movsd_load_misaligned_ok", &[0xF2, 0x0F, 0x10, 0x07]);
        add_misalign_ok(cases, "movsd_store_misaligned_ok", &[0xF2, 0x0F, 0x11, 0x07]);
    }

    // --- MOVD/MOVQ GPR <-> XMM & MOVSS/MOVSD reg-reg merge ---
    {
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0x1234_5678_9ABC_DEF0);
        st.xmm[0] = u128::MAX;
        cases.push(X86TestCase::bytes(fam, "movq_xmm0_rax", vec![0x66, 0x48, 0x0F, 0x6E, 0xC0], st.clone()));
        cases.push(X86TestCase::bytes(fam, "movd_xmm0_eax", vec![0x66, 0x0F, 0x6E, 0xC0], st));

        let mut st2 = clean_state();
        st2.xmm[1] = xmm_u64(0xDEAD_BEEF_CAFE_BABE, 0x1234_5678_90AB_CDEF);
        cases.push(X86TestCase::bytes(fam, "movq_rax_xmm1", vec![0x66, 0x48, 0x0F, 0x7E, 0xC8], st2.clone()));
        cases.push(X86TestCase::bytes(fam, "movd_eax_xmm1", vec![0x66, 0x0F, 0x7E, 0xC8], st2));

        let mut sm = clean_state();
        sm.xmm[0] = xmm_f32(1.0, 2.0, 3.0, 4.0);
        sm.xmm[1] = xmm_f32(10.0, 20.0, 30.0, 40.0);
        cases.push(X86TestCase::bytes(fam, "movss_reg_merge", vec![0xF3, 0x0F, 0x10, 0xC1], sm.clone()));
        cases.push(X86TestCase::bytes(fam, "movsd_reg_merge", vec![0xF2, 0x0F, 0x10, 0xC1], sm));
    }

    // --- Bitwise SSE/SSE2 + misaligned #GP checks ---
    {
        let mut st = clean_state();
        st.xmm[0] = xmm_u64(0xFF00_FF00_FF00_FF00, 0x0F0F_0F0F_0F0F_0F0F);
        st.xmm[1] = xmm_u64(0x00FF_00FF_00FF_00FF, 0xF0F0_F0F0_F0F0_F0F0);
        let bit_ops: &[(&str, &[u8], &[u8])] = &[
            ("andps", &[0x0F, 0x54, 0xC1], &[0x0F, 0x54, 0x07]),
            ("andnps", &[0x0F, 0x55, 0xC1], &[0x0F, 0x55, 0x07]),
            ("orps", &[0x0F, 0x56, 0xC1], &[0x0F, 0x56, 0x07]),
            ("xorps", &[0x0F, 0x57, 0xC1], &[0x0F, 0x57, 0x07]),
            ("andpd", &[0x66, 0x0F, 0x54, 0xC1], &[0x66, 0x0F, 0x54, 0x07]),
            ("andnpd", &[0x66, 0x0F, 0x55, 0xC1], &[0x66, 0x0F, 0x55, 0x07]),
            ("orpd", &[0x66, 0x0F, 0x56, 0xC1], &[0x66, 0x0F, 0x56, 0x07]),
            ("xorpd", &[0x66, 0x0F, 0x57, 0xC1], &[0x66, 0x0F, 0x57, 0x07]),
            ("pand", &[0x66, 0x0F, 0xDB, 0xC1], &[0x66, 0x0F, 0xDB, 0x07]),
            ("pandn", &[0x66, 0x0F, 0xDF, 0xC1], &[0x66, 0x0F, 0xDF, 0x07]),
            ("por", &[0x66, 0x0F, 0xEB, 0xC1], &[0x66, 0x0F, 0xEB, 0x07]),
            ("pxor", &[0x66, 0x0F, 0xEF, 0xC1], &[0x66, 0x0F, 0xEF, 0x07]),
        ];
        for &(name, rr, mem) in bit_ops {
            cases.push(X86TestCase::bytes(fam, name, rr.to_vec(), st.clone()));
            add_misalign_fault(cases, &format!("{name}_misaligned_gp"), mem);
        }
    }

    // --- Packed integer ops (padd*, psub*, pcmpeq*, pcmpgt*, punpck*, pminub/pmaxub/pavgb) ---
    {
        let mut st = clean_state();
        st.xmm[0] = xmm_u64(0x0102_0304_0506_0708, 0x7F80_FF01_FE02_7E81);
        st.xmm[1] = xmm_u64(0x1011_1213_1415_1617, 0x0180_017F_01FE_8001);
        let packed_ops: &[(&str, &[u8], &[u8])] = &[
            ("paddb", &[0x66, 0x0F, 0xFC, 0xC1], &[0x66, 0x0F, 0xFC, 0x07]),
            ("paddw", &[0x66, 0x0F, 0xFD, 0xC1], &[0x66, 0x0F, 0xFD, 0x07]),
            ("paddd", &[0x66, 0x0F, 0xFE, 0xC1], &[0x66, 0x0F, 0xFE, 0x07]),
            ("paddq", &[0x66, 0x0F, 0xD4, 0xC1], &[0x66, 0x0F, 0xD4, 0x07]),
            ("psubb", &[0x66, 0x0F, 0xF8, 0xC1], &[0x66, 0x0F, 0xF8, 0x07]),
            ("psubw", &[0x66, 0x0F, 0xF9, 0xC1], &[0x66, 0x0F, 0xF9, 0x07]),
            ("psubd", &[0x66, 0x0F, 0xFA, 0xC1], &[0x66, 0x0F, 0xFA, 0x07]),
            ("psubq", &[0x66, 0x0F, 0xFB, 0xC1], &[0x66, 0x0F, 0xFB, 0x07]),
            ("pcmpeqb", &[0x66, 0x0F, 0x74, 0xC1], &[0x66, 0x0F, 0x74, 0x07]),
            ("pcmpeqw", &[0x66, 0x0F, 0x75, 0xC1], &[0x66, 0x0F, 0x75, 0x07]),
            ("pcmpeqd", &[0x66, 0x0F, 0x76, 0xC1], &[0x66, 0x0F, 0x76, 0x07]),
            ("pcmpgtb", &[0x66, 0x0F, 0x64, 0xC1], &[0x66, 0x0F, 0x64, 0x07]),
            ("pcmpgtw", &[0x66, 0x0F, 0x65, 0xC1], &[0x66, 0x0F, 0x65, 0x07]),
            ("pcmpgtd", &[0x66, 0x0F, 0x66, 0xC1], &[0x66, 0x0F, 0x66, 0x07]),
            ("punpcklbw", &[0x66, 0x0F, 0x60, 0xC1], &[0x66, 0x0F, 0x60, 0x07]),
            ("punpcklwd", &[0x66, 0x0F, 0x61, 0xC1], &[0x66, 0x0F, 0x61, 0x07]),
            ("punpckldq", &[0x66, 0x0F, 0x62, 0xC1], &[0x66, 0x0F, 0x62, 0x07]),
            ("punpcklqdq", &[0x66, 0x0F, 0x6C, 0xC1], &[0x66, 0x0F, 0x6C, 0x07]),
            ("punpckhbw", &[0x66, 0x0F, 0x68, 0xC1], &[0x66, 0x0F, 0x68, 0x07]),
            ("punpckhwd", &[0x66, 0x0F, 0x69, 0xC1], &[0x66, 0x0F, 0x69, 0x07]),
            ("punpckhdq", &[0x66, 0x0F, 0x6A, 0xC1], &[0x66, 0x0F, 0x6A, 0x07]),
            ("punpckhqdq", &[0x66, 0x0F, 0x6D, 0xC1], &[0x66, 0x0F, 0x6D, 0x07]),
            ("pminub", &[0x66, 0x0F, 0xDA, 0xC1], &[0x66, 0x0F, 0xDA, 0x07]),
            ("pmaxub", &[0x66, 0x0F, 0xDE, 0xC1], &[0x66, 0x0F, 0xDE, 0x07]),
            ("pavgb", &[0x66, 0x0F, 0xE0, 0xC1], &[0x66, 0x0F, 0xE0, 0x07]),
        ];
        for &(name, rr, mem) in packed_ops {
            cases.push(X86TestCase::bytes(fam, name, rr.to_vec(), st.clone()));
            add_misalign_fault(cases, &format!("{name}_misaligned_gp"), mem);
        }

        // Upper registers XMM8+ with REX.R+B: PADDD XMM8, XMM9
        let mut st_hi = clean_state();
        st_hi.xmm[8] = st.xmm[0];
        st_hi.xmm[9] = st.xmm[1];
        cases.push(X86TestCase::bytes(
            fam,
            "paddd_xmm8_xmm9",
            vec![0x66, 0x45, 0x0F, 0xFE, 0xC1],
            st_hi,
        ));
    }

    // --- Packed shifts (imm8 & XMM count misaligned #GP), shuffles, pinsrw/pextrw/pmovmskb ---
    {
        let mut st = clean_state();
        st.xmm[0] = xmm_u64(0x8102_F304_8506_F708, 0x090A_0B0C_8D0E_FF10);
        st.xmm[1] = xmm_u64(4, 0);
        let shift_imm_cases: &[(&str, &[u8])] = &[
            ("psllw_4", &[0x66, 0x0F, 0x71, 0xF0, 0x04]),
            ("pslld_4", &[0x66, 0x0F, 0x72, 0xF0, 0x04]),
            ("psllq_4", &[0x66, 0x0F, 0x73, 0xF0, 0x04]),
            ("psrlw_4", &[0x66, 0x0F, 0x71, 0xD0, 0x04]),
            ("psrld_4", &[0x66, 0x0F, 0x72, 0xD0, 0x04]),
            ("psrlq_4", &[0x66, 0x0F, 0x73, 0xD0, 0x04]),
            ("psraw_4", &[0x66, 0x0F, 0x71, 0xE0, 0x04]),
            ("psrad_4", &[0x66, 0x0F, 0x72, 0xE0, 0x04]),
            ("pslldq_3", &[0x66, 0x0F, 0x73, 0xF8, 0x03]),
            ("psrldq_3", &[0x66, 0x0F, 0x73, 0xD8, 0x03]),
            ("psllw_xmm", &[0x66, 0x0F, 0xF1, 0xC1]),
            ("pslld_xmm", &[0x66, 0x0F, 0xF2, 0xC1]),
            ("psllq_xmm", &[0x66, 0x0F, 0xF3, 0xC1]),
            ("psrlw_xmm", &[0x66, 0x0F, 0xD1, 0xC1]),
            ("psrld_xmm", &[0x66, 0x0F, 0xD2, 0xC1]),
            ("psrlq_xmm", &[0x66, 0x0F, 0xD3, 0xC1]),
            ("psraw_xmm", &[0x66, 0x0F, 0xE1, 0xC1]),
            ("psrad_xmm", &[0x66, 0x0F, 0xE2, 0xC1]),
        ];
        for &(name, bytes) in shift_imm_cases {
            cases.push(X86TestCase::bytes(fam, name, bytes.to_vec(), st.clone()));
        }
        // Misaligned memory shift counts must #GP
        for &(name, bytes) in &[
            ("psrlw_mem_misaligned_gp", &[0x66u8, 0x0F, 0xD1, 0x07][..]),
            ("psrld_mem_misaligned_gp", &[0x66, 0x0F, 0xD2, 0x07]),
            ("psrlq_mem_misaligned_gp", &[0x66, 0x0F, 0xD3, 0x07]),
            ("psraw_mem_misaligned_gp", &[0x66, 0x0F, 0xE1, 0x07]),
            ("psrad_mem_misaligned_gp", &[0x66, 0x0F, 0xE2, 0x07]),
            ("psllw_mem_misaligned_gp", &[0x66, 0x0F, 0xF1, 0x07]),
            ("pslld_mem_misaligned_gp", &[0x66, 0x0F, 0xF2, 0x07]),
            ("psllq_mem_misaligned_gp", &[0x66, 0x0F, 0xF3, 0x07]),
        ] {
            add_misalign_fault(cases, name, bytes);
        }

        // Shuffles: PSHUFD (0x00, 0xFF, 0x1B, 0xE4, 0x55), PSHUFHW, PSHUFLW
        let mut sh = clean_state();
        sh.xmm[0] = xmm_u32(0xAAAA_AAAA, 0xBBBB_BBBB, 0xCCCC_CCCC, 0xDDDD_DDDD);
        for &imm in &[0x00u8, 0xFF, 0x1B, 0xE4, 0x55] {
            cases.push(X86TestCase::bytes(
                fam,
                format!("pshufd_{imm:02x}"),
                vec![0x66, 0x0F, 0x70, 0xC0, imm],
                sh.clone(),
            ));
        }
        cases.push(X86TestCase::bytes(
            fam,
            "pshufhw_1b",
            vec![0xF3, 0x0F, 0x70, 0xC8, 0x1B],
            sh.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            "pshuflw_1b",
            vec![0xF2, 0x0F, 0x70, 0xC8, 0x1B],
            sh.clone(),
        ));
        add_misalign_fault(cases, "pshufd_mem_misaligned_gp", &[0x66, 0x0F, 0x70, 0x07, 0x00]);
        add_misalign_fault(cases, "pshufhw_mem_misaligned_gp", &[0xF3, 0x0F, 0x70, 0x07, 0x00]);
        add_misalign_fault(cases, "pshuflw_mem_misaligned_gp", &[0xF2, 0x0F, 0x70, 0x07, 0x00]);

        // PINSRW / PEXTRW / PMOVMSKB
        let mut pe = clean_state();
        pe.set_gpr(reg::RAX, 0xDEAD_BEEF_0000_1234);
        pe.xmm[0] = xmm_u64(0x0001_0002_0003_0004, 0x8005_0006_8007_0008);
        pe.xmm[1] = xmm_u64(0x0001_0002_0003_0004, 0x0005_0006_0007_0008);
        cases.push(X86TestCase::bytes(
            fam,
            "pinsrw_xmm0_eax_3",
            vec![0x66, 0x0F, 0xC4, 0xC0, 0x03],
            pe.clone(),
        ));
        add_misalign_ok(cases, "pinsrw_mem_misaligned_ok", &[0x66, 0x0F, 0xC4, 0x07, 0x00]);
        cases.push(X86TestCase::bytes(
            fam,
            "pextrw_eax_xmm1_2",
            vec![0x66, 0x0F, 0xC5, 0xC1, 0x02],
            pe.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            "pmovmskb_eax_xmm0",
            vec![0x66, 0x0F, 0xD7, 0xC0],
            pe,
        ));

        // Large packed shift counts (>= lane width: logical zeros out, arithmetic saturates sign)
        let mut ls = clean_state();
        ls.xmm[0] = xmm_u64(0x8000_7FFF_FFFF_0001, 0x8000_0000_7FFF_FFFF);
        ls.xmm[1] = xmm_u64(64, 0);
        for &(name, bytes) in &[
            ("psllw_imm16_zero", &[0x66u8, 0x0F, 0x71, 0xF0, 16][..]),
            ("psrlw_imm16_zero", &[0x66, 0x0F, 0x71, 0xD0, 16]),
            ("psraw_imm16_sat", &[0x66, 0x0F, 0x71, 0xE0, 16]),
            ("psrad_imm32_sat", &[0x66, 0x0F, 0x72, 0xE0, 32]),
            ("pslldq_imm16_zero", &[0x66, 0x0F, 0x73, 0xF8, 16]),
            ("psrldq_imm16_zero", &[0x66, 0x0F, 0x73, 0xD8, 16]),
            ("psraw_xmm64_sat", &[0x66, 0x0F, 0xE1, 0xC1]),
            ("psrad_xmm64_sat", &[0x66, 0x0F, 0xE2, 0xC1]),
            ("psrlq_xmm64_zero", &[0x66, 0x0F, 0xD3, 0xC1]),
        ] {
            cases.push(X86TestCase::bytes(fam, name, bytes.to_vec(), ls.clone()));
        }

        // STMXCSR / LDMXCSR round-trip with RZ rounding mode
        let mut mx = clean_state();
        mx.mxcsr = MXCSR_DEFAULT | (3 << 13);
        mx.set_gpr(reg::RDI, X86_DATA_BASE);
        cases.push(X86TestCase::bytes(fam, "stmxcsr_rz", vec![0x0F, 0xAE, 0x1F], mx.clone()));
        let mut mx_ld = clean_state();
        mx_ld.set_gpr(reg::RDI, X86_DATA_BASE);
        cases.push(
            X86TestCase::bytes(fam, "ldmxcsr_rd", vec![0x0F, 0xAE, 0x17], mx_ld)
                .with_mem(X86_DATA_BASE, (MXCSR_DEFAULT | (1 << 13)).to_le_bytes().to_vec()),
        );
    }
}

/// Scalar IEEE-754 f32/f64 edge cases from `sail-x86/kvm/kvm-tests-fp-edge.cpp` and `kvm-tests-sse.cpp`.
fn add_sail_fp_edge_cases(cases: &mut Vec<X86TestCase>) {
    let fam = "sail_fp_edge";

    // Special f32 bit patterns directly from `kvm-tests-fp-edge.cpp`.
    const POS_ZERO: u32 = 0x0000_0000;
    const NEG_ZERO: u32 = 0x8000_0000;
    const POS_INF: u32 = 0x7F80_0000;
    const NEG_INF: u32 = 0xFF80_0000;
    const QNAN: u32 = 0x7FC0_0000;
    const F32_SNAN: u32 = 0x7F80_0001;
    const QNAN2: u32 = 0x7FC0_0042;
    const SNAN_CUSTOM: u32 = 0x7F80_0042;
    const DENORM: u32 = 0x0000_0001;
    const DENORM2: u32 = 0x007F_FFFF;
    const NEG_DENORM: u32 = 0x8000_0001;
    const ONE: u32 = 0x3F80_0000;
    const NEG_ONE: u32 = 0xBF80_0000;
    const TWO: u32 = 0x4000_0000;
    const MAX_NORM: u32 = 0x7F7F_FFFF;

    // All 24 f32 edge pairs from `kvm-tests-fp-edge.cpp`.
    let f32_pairs: &[(u32, u32, &str)] = &[
        (POS_ZERO, NEG_ZERO, "pz_nz"),
        (NEG_ZERO, POS_ZERO, "nz_pz"),
        (POS_INF, ONE, "pinf_1"),
        (NEG_INF, ONE, "ninf_1"),
        (POS_INF, NEG_INF, "pinf_ninf"),
        (POS_INF, POS_INF, "pinf_pinf"),
        (QNAN, ONE, "qnan_1"),
        (ONE, QNAN, "1_qnan"),
        (QNAN, QNAN2, "qnan_qnan2"),
        (F32_SNAN, ONE, "snan_1"),
        (ONE, F32_SNAN, "1_snan"),
        (F32_SNAN, QNAN, "snan_qnan"),
        (DENORM, ONE, "denorm_1"),
        (ONE, DENORM, "1_denorm"),
        (DENORM, DENORM, "denorm_denorm"),
        (NEG_DENORM, ONE, "ndenorm_1"),
        (DENORM2, DENORM2, "maxdenorm2"),
        (MAX_NORM, ONE, "maxnorm_1"),
        (MAX_NORM, MAX_NORM, "maxnorm2"),
        (NEG_ONE, POS_ZERO, "n1_pz"),
        (POS_ZERO, POS_ZERO, "pz_pz"),
        (NEG_ZERO, NEG_ZERO, "nz_nz"),
        (POS_INF, QNAN, "pinf_qnan"),
        (QNAN, POS_INF, "qnan_pinf"),
    ];

    let scalar_f32_ops: &[(&str, &[u8])] = &[
        ("addss", &[0xF3, 0x0F, 0x58, 0xC1]),
        ("subss", &[0xF3, 0x0F, 0x5C, 0xC1]),
        ("mulss", &[0xF3, 0x0F, 0x59, 0xC1]),
        ("divss", &[0xF3, 0x0F, 0x5E, 0xC1]),
        ("minss", &[0xF3, 0x0F, 0x5D, 0xC1]),
        ("maxss", &[0xF3, 0x0F, 0x5F, 0xC1]),
        ("ucomiss", &[0x0F, 0x2E, 0xC1]),
        ("comiss", &[0x0F, 0x2F, 0xC1]),
    ];

    for &(op_name, bytes) in scalar_f32_ops {
        for &(a, b, desc) in f32_pairs {
            let mut st = clean_state();
            // Non-zero upper lanes check that scalar ops preserve bits [127:32] of dst!
            st.xmm[0] = xmm_u32(a, 0x1111_2222, 0x3333_4444, 0x5555_6666);
            st.xmm[1] = xmm_u32(b, 0xAAAA_BBBB, 0xCCCC_DDDD, 0xEEEE_FFFF);
            cases.push(X86TestCase::bytes(
                fam,
                format!("{op_name}_{desc}"),
                bytes.to_vec(),
                st,
            ));
        }
    }

    // SNaN custom payload quieting, div-by-zero, 0 * Inf
    for &(name, bytes, a, b) in &[
        ("addss_snan_quiet", &[0xF3u8, 0x0F, 0x58, 0xC1][..], SNAN_CUSTOM, POS_ZERO),
        ("divss_p1_pz", &[0xF3, 0x0F, 0x5E, 0xC1], ONE, POS_ZERO),
        ("divss_n1_pz", &[0xF3, 0x0F, 0x5E, 0xC1], NEG_ONE, POS_ZERO),
        ("divss_p1_nz", &[0xF3, 0x0F, 0x5E, 0xC1], ONE, NEG_ZERO),
        ("mulss_pz_pinf", &[0xF3, 0x0F, 0x59, 0xC1], POS_ZERO, POS_INF),
        ("mulss_pinf_pz", &[0xF3, 0x0F, 0x59, 0xC1], POS_INF, POS_ZERO),
    ] {
        let mut st = clean_state();
        st.xmm[0] = xmm_u32(a, 0x1234_5678, 0, 0);
        st.xmm[1] = xmm_u32(b, 0x9ABC_DEF0, 0, 0);
        cases.push(X86TestCase::bytes(fam, name, bytes.to_vec(), st));
    }

    // SQRTSS across all 11 sail-x86 sqrt_vals
    let sqrt_f32_vals: &[(u32, &str)] = &[
        (POS_ZERO, "pz"),
        (NEG_ZERO, "nz"),
        (POS_INF, "pinf"),
        (NEG_INF, "ninf"),
        (QNAN, "qnan"),
        (F32_SNAN, "snan"),
        (DENORM, "denorm"),
        (NEG_ONE, "n1"),
        (ONE, "1"),
        (TWO, "2"),
        (MAX_NORM, "maxnorm"),
    ];
    for &(v, desc) in sqrt_f32_vals {
        let mut st = clean_state();
        st.xmm[0] = xmm_u32(v, 0xDEAD_BEEF, 0xCAFE_BABE, 0x0102_0304);
        cases.push(X86TestCase::bytes(
            fam,
            format!("sqrtss_{desc}"),
            vec![0xF3, 0x0F, 0x51, 0xC0],
            st,
        ));
    }

    // Special f64 bit patterns directly from `kvm-tests-fp-edge.cpp`.
    const POS_ZERO_D: u64 = 0x0000_0000_0000_0000;
    const NEG_ZERO_D: u64 = 0x8000_0000_0000_0000;
    const POS_INF_D: u64 = 0x7FF0_0000_0000_0000;
    const NEG_INF_D: u64 = 0xFFF0_0000_0000_0000;
    const QNAN_D: u64 = 0x7FF8_0000_0000_0000;
    const QNAN2_D: u64 = 0x7FF8_0000_0000_0042;
    const SNAN_D: u64 = 0x7FF0_0000_0000_0001;
    const DENORM_D: u64 = 0x0000_0000_0000_0001;
    const ONE_D: u64 = 0x3FF0_0000_0000_0000;
    const NEG_ONE_D: u64 = 0xBFF0_0000_0000_0000;
    const MAX_NORM_D: u64 = 0x7FEF_FFFF_FFFF_FFFF;

    let f64_pairs: &[(u64, u64, &str)] = &[
        (POS_ZERO_D, NEG_ZERO_D, "pz_nz"),
        (NEG_ZERO_D, POS_ZERO_D, "nz_pz"),
        (POS_INF_D, ONE_D, "pinf_1"),
        (NEG_INF_D, ONE_D, "ninf_1"),
        (POS_INF_D, NEG_INF_D, "pinf_ninf"),
        (QNAN_D, ONE_D, "qnan_1"),
        (ONE_D, QNAN_D, "1_qnan"),
        (QNAN_D, QNAN2_D, "qnan_qnan2"),
        (SNAN_D, ONE_D, "snan_1"),
        (SNAN_D, QNAN_D, "snan_qnan"),
        (DENORM_D, ONE_D, "denorm_1"),
        (DENORM_D, DENORM_D, "denorm2"),
        (NEG_ZERO_D, NEG_ZERO_D, "nz_nz"),
        (MAX_NORM_D, MAX_NORM_D, "maxnorm2"),
    ];
    let scalar_f64_ops: &[(&str, &[u8])] = &[
        ("addsd", &[0xF2, 0x0F, 0x58, 0xC1]),
        ("subsd", &[0xF2, 0x0F, 0x5C, 0xC1]),
        ("mulsd", &[0xF2, 0x0F, 0x59, 0xC1]),
        ("divsd", &[0xF2, 0x0F, 0x5E, 0xC1]),
        ("minsd", &[0xF2, 0x0F, 0x5D, 0xC1]),
        ("maxsd", &[0xF2, 0x0F, 0x5F, 0xC1]),
        ("ucomisd", &[0x66, 0x0F, 0x2E, 0xC1]),
        ("comisd", &[0x66, 0x0F, 0x2F, 0xC1]),
    ];
    for &(op_name, bytes) in scalar_f64_ops {
        for &(a, b, desc) in f64_pairs {
            let mut st = clean_state();
            st.xmm[0] = xmm_u64(a, 0x1122_3344_5566_7788);
            st.xmm[1] = xmm_u64(b, 0x99AA_BBCC_DDEE_FF00);
            cases.push(X86TestCase::bytes(
                fam,
                format!("{op_name}_{desc}"),
                bytes.to_vec(),
                st,
            ));
        }
    }

    for &(v, desc) in &[
        (POS_ZERO_D, "pz"),
        (NEG_ZERO_D, "nz"),
        (POS_INF_D, "pinf"),
        (NEG_INF_D, "ninf"),
        (QNAN_D, "qnan"),
        (SNAN_D, "snan"),
        (DENORM_D, "denorm"),
        (NEG_ONE_D, "n1"),
        (ONE_D, "1"),
        (MAX_NORM_D, "maxnorm"),
    ] {
        let mut st = clean_state();
        st.xmm[0] = xmm_u64(v, 0xDEAD_BEEF_CAFE_BABE);
        cases.push(X86TestCase::bytes(
            fam,
            format!("sqrtsd_{desc}"),
            vec![0xF2, 0x0F, 0x51, 0xC0],
            st,
        ));
    }

    // --- MXCSR rounding modes (RN, RD, RU, RZ) ---
    let rc_names = ["RN", "RD", "RU", "RZ"];
    let round_f32_vals: &[f32] = &[1.5, 2.5, -1.5, -2.5, -0.5, 0.7, 3.3, -3.7];
    let round_f64_vals: &[f64] = &[1.5, 2.5, -1.5, -2.5, -0.5, 0.7];
    for (rc, &rc_name) in rc_names.iter().enumerate() {
        let mxcsr = MXCSR_DEFAULT | ((rc as u32) << 13);

        // CVTSS2SI (32-bit and 64-bit)
        for (vi, &v) in round_f32_vals.iter().enumerate() {
            let mut st = clean_state();
            st.mxcsr = mxcsr;
            st.xmm[0] = xmm_f32(v, 0.0, 0.0, 0.0);
            cases.push(X86TestCase::bytes(
                fam,
                format!("cvtss2si32_{rc_name}_{vi}"),
                vec![0xF3, 0x0F, 0x2D, 0xC0],
                st.clone(),
            ));
            cases.push(X86TestCase::bytes(
                fam,
                format!("cvtss2si64_{rc_name}_{vi}"),
                vec![0xF3, 0x48, 0x0F, 0x2D, 0xC0],
                st,
            ));
        }

        // CVTSD2SI (32-bit and 64-bit)
        for (vi, &v) in round_f64_vals.iter().enumerate() {
            let mut st = clean_state();
            st.mxcsr = mxcsr;
            st.xmm[0] = xmm_f64(v, 0.0);
            cases.push(X86TestCase::bytes(
                fam,
                format!("cvtsd2si32_{rc_name}_{vi}"),
                vec![0xF2, 0x0F, 0x2D, 0xC0],
                st.clone(),
            ));
            cases.push(X86TestCase::bytes(
                fam,
                format!("cvtsd2si64_{rc_name}_{vi}"),
                vec![0xF2, 0x48, 0x0F, 0x2D, 0xC0],
                st,
            ));
        }

        // ADDSS 1.0 + 2^-24 (1+ulp rounding test from kvm-tests-fp-edge.cpp)
        let mut st = clean_state();
        st.mxcsr = mxcsr;
        st.xmm[0] = xmm_u32(ONE, 0x1111_1111, 0, 0);
        st.xmm[1] = xmm_u32(0x3380_0000, 0, 0, 0); // 2^-24
        cases.push(X86TestCase::bytes(
            fam,
            format!("addss_1_plus_ulp_{rc_name}"),
            vec![0xF3, 0x0F, 0x58, 0xC1],
            st,
        ));

        // ADDSD 1.0 + 2^-53
        let mut st_d = clean_state();
        st_d.mxcsr = mxcsr;
        st_d.xmm[0] = xmm_u64(ONE_D, 0x2222_2222_2222_2222);
        st_d.xmm[1] = xmm_u64(0x3CA0_0000_0000_0000, 0); // 2^-53
        cases.push(X86TestCase::bytes(
            fam,
            format!("addsd_1_plus_ulp_{rc_name}"),
            vec![0xF2, 0x0F, 0x58, 0xC1],
            st_d,
        ));

        // CVTSI2SS / CVTSI2SD large non-exact ints (from kvm-tests-fp-edge.cpp)
        for &(label, val) in &[
            ("i32max", 0x7FFF_FFFFu64),
            ("i32minp1", 0x8000_0001u64),
            ("i64large", 0x7FFF_FFFF_FFFF_FFFFu64),
        ] {
            let mut st_i = clean_state();
            st_i.mxcsr = mxcsr;
            st_i.set_gpr(reg::RAX, val);
            cases.push(X86TestCase::bytes(
                fam,
                format!("cvtsi2ss32_{rc_name}_{label}"),
                vec![0xF3, 0x0F, 0x2A, 0xC0],
                st_i.clone(),
            ));
            cases.push(X86TestCase::bytes(
                fam,
                format!("cvtsi2ss64_{rc_name}_{label}"),
                vec![0xF3, 0x48, 0x0F, 0x2A, 0xC0],
                st_i.clone(),
            ));
            cases.push(X86TestCase::bytes(
                fam,
                format!("cvtsi2sd64_{rc_name}_{label}"),
                vec![0xF2, 0x48, 0x0F, 0x2A, 0xC0],
                st_i,
            ));
        }
    }

    // --- CVTTSS2SI / CVTSS2SI / CVTTSD2SI / CVTSS2SD / CVTSD2SS edge values ---
    let cvt_f32_edges: &[(u32, &str)] = &[
        (POS_ZERO, "pz"),
        (NEG_ZERO, "nz"),
        (POS_INF, "pinf"),
        (NEG_INF, "ninf"),
        (QNAN, "qnan"),
        (F32_SNAN, "snan"),
        (MAX_NORM, "maxnorm"),
        (DENORM, "denorm"),
        (0x4F00_0000, "2p31"),
        (0xCF00_0000, "n2p31"),
        (0x4F80_0000, "2p32"),
    ];
    for &(v, desc) in cvt_f32_edges {
        let mut st = clean_state();
        st.xmm[0] = xmm_u32(v, 0xABCD_1234, 0, 0);
        cases.push(X86TestCase::bytes(
            fam,
            format!("cvtss2si32_edge_{desc}"),
            vec![0xF3, 0x0F, 0x2D, 0xC0],
            st.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            format!("cvttss2si32_edge_{desc}"),
            vec![0xF3, 0x0F, 0x2C, 0xC0],
            st.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            format!("cvttss2si64_edge_{desc}"),
            vec![0xF3, 0x48, 0x0F, 0x2C, 0xC0],
            st.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            format!("cvtss2sd_edge_{desc}"),
            vec![0xF3, 0x0F, 0x5A, 0xC8],
            st,
        ));
    }

    let cvt_f64_edges: &[(u64, &str)] = &[
        (POS_ZERO_D, "pz"),
        (NEG_ZERO_D, "nz"),
        (POS_INF_D, "pinf"),
        (NEG_INF_D, "ninf"),
        (QNAN_D, "qnan"),
        (SNAN_D, "snan"),
        (DENORM_D, "denorm"),
        (MAX_NORM_D, "maxnorm"),
        (0x43E0_0000_0000_0000, "2p63"),
        (0xC3E0_0000_0000_0000, "n2p63"),
    ];
    for &(v, desc) in cvt_f64_edges {
        let mut st = clean_state();
        st.xmm[0] = xmm_u64(v, 0x1122_3344_5566_7788);
        cases.push(X86TestCase::bytes(
            fam,
            format!("cvttsd2si32_edge_{desc}"),
            vec![0xF2, 0x0F, 0x2C, 0xC0],
            st.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            format!("cvttsd2si64_edge_{desc}"),
            vec![0xF2, 0x48, 0x0F, 0x2C, 0xC0],
            st.clone(),
        ));
        cases.push(X86TestCase::bytes(
            fam,
            format!("cvtsd2ss_edge_{desc}"),
            vec![0xF2, 0x0F, 0x5A, 0xC8],
            st,
        ));
    }

    // --- Misaligned scalar FP memory operands (must NOT fault, from kvm-tests-sse.cpp) ---
    let align_data = vec![0x42u8; 64];
    for &(name, bytes) in &[
        ("addss_mem_misaligned_ok", &[0xF3u8, 0x0F, 0x58, 0x07][..]),
        ("subss_mem_misaligned_ok", &[0xF3, 0x0F, 0x5C, 0x07]),
        ("mulss_mem_misaligned_ok", &[0xF3, 0x0F, 0x59, 0x07]),
        ("divss_mem_misaligned_ok", &[0xF3, 0x0F, 0x5E, 0x07]),
        ("minss_mem_misaligned_ok", &[0xF3, 0x0F, 0x5D, 0x07]),
        ("maxss_mem_misaligned_ok", &[0xF3, 0x0F, 0x5F, 0x07]),
        ("sqrtss_mem_misaligned_ok", &[0xF3, 0x0F, 0x51, 0x07]),
        ("addsd_mem_misaligned_ok", &[0xF2, 0x0F, 0x58, 0x07]),
        ("subsd_mem_misaligned_ok", &[0xF2, 0x0F, 0x5C, 0x07]),
        ("mulsd_mem_misaligned_ok", &[0xF2, 0x0F, 0x59, 0x07]),
        ("divsd_mem_misaligned_ok", &[0xF2, 0x0F, 0x5E, 0x07]),
        ("minsd_mem_misaligned_ok", &[0xF2, 0x0F, 0x5D, 0x07]),
        ("maxsd_mem_misaligned_ok", &[0xF2, 0x0F, 0x5F, 0x07]),
        ("sqrtsd_mem_misaligned_ok", &[0xF2, 0x0F, 0x51, 0x07]),
        ("ucomiss_mem_misaligned_ok", &[0x0F, 0x2E, 0x07]),
        ("comiss_mem_misaligned_ok", &[0x0F, 0x2F, 0x07]),
        ("ucomisd_mem_misaligned_ok", &[0x66, 0x0F, 0x2E, 0x07]),
        ("comisd_mem_misaligned_ok", &[0x66, 0x0F, 0x2F, 0x07]),
        ("cvtss2sd_mem_misaligned_ok", &[0xF3, 0x0F, 0x5A, 0x07]),
        ("cvtsd2ss_mem_misaligned_ok", &[0xF2, 0x0F, 0x5A, 0x07]),
        ("cvtsi2ss_mem_misaligned_ok", &[0xF3, 0x0F, 0x2A, 0x07]),
        ("cvtsi2sd_mem_misaligned_ok", &[0xF2, 0x0F, 0x2A, 0x07]),
        ("cvtss2si_mem_misaligned_ok", &[0xF3, 0x0F, 0x2D, 0x07]),
        ("cvtsd2si_mem_misaligned_ok", &[0xF2, 0x0F, 0x2D, 0x07]),
        ("cvttss2si_mem_misaligned_ok", &[0xF3, 0x0F, 0x2C, 0x07]),
        ("cvttsd2si_mem_misaligned_ok", &[0xF2, 0x0F, 0x2C, 0x07]),
    ] {
        let mut st = clean_state();
        st.set_gpr(reg::RDI, X86_DATA_BASE + 1);
        st.xmm[0] = xmm_f32(1.5, 2.5, 3.5, 4.5);
        cases.push(
            X86TestCase::bytes(fam, name, bytes.to_vec(), st)
                .with_mem(X86_DATA_BASE, align_data.clone()),
        );
    }
}

/// Compile and differentially run freestanding static x86-64 ELF programs derived from
/// `sail-x86/test/hello.c` and `sail-x86/test/auxv-test.c` under `x86_diff_eval --run-elf`
/// vs native host Linux execution.
pub fn run_sail_elf_differential_tests(
    repo_root: &Path,
    x86_diff_eval: &Path,
) -> Result<ElfDiffResult> {
    let tmp = tempfile::tempdir().context("create tempdir for sail-x86 ELF tests")?;
    let mut res = ElfDiffResult {
        cases_run: 0,
        passed: 0,
        failures: Vec::new(),
    };

    // 1. `hello.c` (verbatim from `sail-x86/test/hello.c` via `third_party/sail-x86-tests/hello.c`)
    let vendored_hello = repo_root.join("third_party/sail-x86-tests/hello.c");
    let hello_src = if vendored_hello.is_file() {
        fs::read_to_string(&vendored_hello).context("read third_party/sail-x86-tests/hello.c")?
    } else {
        r#"
static void sys_write(int fd, const char *buf, unsigned long len) {
    __asm__ volatile("syscall" : : "a"(1), "D"(fd), "S"(buf), "d"(len) : "rcx", "r11", "memory");
}
static void sys_exit(int code) {
    __asm__ volatile("syscall" : : "a"(60), "D"(code) : "rcx", "r11");
    __builtin_unreachable();
}
void _start(void) {
    sys_write(1, "Hello, world!\n", 14);
    sys_exit(0);
}
"#
        .to_string()
    };

    // 2. Compact `auxv` test derived from `sail-x86/test/auxv-test.c`, checking the standard
    //    Linux x86-64 auxiliary vector entries populated identically by Linux and `X86/Trusted/Process/Loader.lean`.
    let auxv_src = r#"
typedef unsigned long u64;
static inline void sys_write(int fd, const char *buf, u64 len) {
    __asm__ volatile("syscall" : : "a"(1UL), "D"((u64)fd), "S"(buf), "d"(len) : "rcx", "r11", "memory");
}
static inline __attribute__((noreturn)) void sys_exit(int code) {
    __asm__ volatile("syscall" : : "a"(60UL), "D"((u64)code) : "rcx", "r11");
    __builtin_unreachable();
}
static int streq(const char *a, const char *b) {
    while (*a && *b && *a == *b) { a++; b++; }
    return *a == *b;
}
static u64 find_auxv(u64 *auxv, u64 type, int *found) {
    for (int i = 0; auxv[i] || auxv[i + 1]; i += 2) {
        if (auxv[i] == type) { *found = 1; return auxv[i + 1]; }
    }
    *found = 0;
    return 0;
}
__attribute__((used)) void do_auxv_tests(u64 *sp) {
    u64 argc = sp[0];
    char **argv = (char **)(sp + 1);
    char **p = argv + argc + 1;
    while (*p) p++;
    p++;
    u64 *auxv = (u64 *)p;
    int found = 0;
    u64 v = 0;
    v = find_auxv(auxv, 3, &found);  if (!found || v == 0) sys_exit(1);   // AT_PHDR
    v = find_auxv(auxv, 4, &found);  if (!found || v != 56) sys_exit(2);  // AT_PHENT
    v = find_auxv(auxv, 5, &found);  if (!found || v == 0) sys_exit(3);   // AT_PHNUM
    v = find_auxv(auxv, 6, &found);  if (!found || v != 4096) sys_exit(4);// AT_PAGESZ
    v = find_auxv(auxv, 9, &found);  if (!found || v == 0) sys_exit(5);   // AT_ENTRY
    v = find_auxv(auxv, 15, &found); if (!found || !streq((const char *)v, "x86_64")) sys_exit(6); // AT_PLATFORM
    v = find_auxv(auxv, 25, &found); if (!found || v == 0) sys_exit(7);   // AT_RANDOM
    find_auxv(auxv, 23, &found);     if (!found) sys_exit(8);             // AT_SECURE
    sys_write(1, "auxv ok\n", 8);
    sys_exit(0);
}
__asm__(
    ".globl _start\n"
    "_start:\n"
    "  mov %rsp, %rdi\n"
    "  call do_auxv_tests\n"
);
"#;

    for &(label, src, max_steps) in &[
        ("sail_hello.elf", hello_src.as_str(), "10000"),
        ("sail_auxv.elf", auxv_src, "50000"),
    ] {
        res.cases_run += 1;
        let c_path = tmp.path().join(format!("{label}.c"));
        let elf_path = tmp.path().join(label);
        fs::write(&c_path, src).with_context(|| format!("write {label}.c"))?;
        let cc = Command::new("gcc")
            .args([
                "-O2",
                "-mno-avx",
                "-mno-sse3",
                "-nostdlib",
                "-static",
                "-no-pie",
                "-fno-stack-protector",
                "-o",
            ])
            .arg(&elf_path)
            .arg(&c_path)
            .output()
            .with_context(|| format!("gcc {label}"))?;
        if !cc.status.success() {
            bail!(
                "gcc failed for {label}:\n{}",
                String::from_utf8_lossy(&cc.stderr)
            );
        }

        let nat = Command::new(&elf_path)
            .output()
            .with_context(|| format!("run native {label}"))?;
        let nat_code = nat.status.code().unwrap_or(-1);
        let nat_stdout = String::from_utf8_lossy(&nat.stdout).to_string();
        let nat_stderr = String::from_utf8_lossy(&nat.stderr).to_string();

        let lean = Command::new(x86_diff_eval)
            .args(["--run-elf"])
            .arg(&elf_path)
            .args(["--max-steps", max_steps])
            .output()
            .with_context(|| format!("run lean {label}"))?;
        let lean_code = lean.status.code().unwrap_or(-1);
        let lean_raw = String::from_utf8_lossy(&lean.stdout).to_string();
        let (lean_stdout, lean_stderr) = parse_run_elf_output(&lean_raw);

        if nat_code == 0 && lean_code == 0 && nat_stdout == lean_stdout && nat_stderr == lean_stderr
        {
            res.passed += 1;
        } else {
            res.failures.push(format!(
                "{label}: exit native={nat_code} lean={lean_code} | \
                 stdout native={nat_stdout:?} lean={lean_stdout:?} | \
                 stderr native={nat_stderr:?} lean={lean_stderr:?}\n  raw lean output:\n{lean_raw}"
            ));
        }
    }

    Ok(res)
}

/// Run the full `sail-x86` MIT-licensed differential corpus (3-way ISA + freestanding ELF tests).
pub fn run_sail_x86_corpus(
    repo_root: &Path,
    x86_diff_eval_override: Option<&Path>,
    filter: Option<&str>,
) -> Result<(X86DiffReport, ElfDiffResult)> {
    let bin = ensure_x86_diff_eval_bin(repo_root, x86_diff_eval_override)?;
    let asm = X86Assembler::discover()?;
    let mut lean = LeanX86Oracle::spawn(&bin).map_err(|e| anyhow!(e))?;
    let mut native = NativeX86Oracle::new().map_err(|e| anyhow!(e))?;
    let mut unicorn = UnicornX86Oracle::new().map_err(|e| anyhow!(e))?;

    let cases = build_sail_x86_corpus();
    let report = run_x86_cases(&cases, &asm, &mut lean, &mut native, &mut unicorn, filter)?;
    let elf_report = if filter.is_none() {
        run_sail_elf_differential_tests(repo_root, &bin)?
    } else {
        ElfDiffResult {
            cases_run: 0,
            passed: 0,
            failures: Vec::new(),
        }
    };
    Ok((report, elf_report))
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;

    #[test]
    fn test_sail_x86_mit_corpus_3way_differential() {
        let repo_root = crate::default_repo_root();
        let (report, elf) = run_sail_x86_corpus(&repo_root, None, None)
            .expect("sail-x86 MIT corpus 3-way differential execution");
        if !report.mismatches.is_empty() {
            let mut msg = format!(
                "{} / {} sail-x86 MIT corpus mismatches:\n",
                report.mismatches.len(),
                report.total_cases
            );
            for m in report.mismatches.iter().take(40) {
                msg.push_str(&format!(
                    "  [{}] {} | bytes={:02x?}\n    native={} lean={} unicorn={}\n    diffs={:?}\n",
                    m.family,
                    m.case_name,
                    m.bytes,
                    m.native_outcome,
                    m.lean_outcome,
                    m.unicorn_outcome,
                    m.diffs
                ));
            }
            panic!("{msg}");
        }
        assert!(
            elf.failures.is_empty(),
            "sail-x86 static ELF differential failures:\n{}",
            elf.failures.join("\n")
        );
        assert!(
            report.total_cases >= 1500,
            "expected >= 1500 sail-x86 MIT corpus cases, got {}",
            report.total_cases
        );
        assert_eq!(elf.cases_run, 2, "expected 2 sail-x86 ELF cases");
    }
}
