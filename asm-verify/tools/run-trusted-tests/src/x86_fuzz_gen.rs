// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Stratified 40-family byte-level x86-64 instruction, prefix/ModR/M/SIB, IEEE-754 FP,
//! fail-closed boundary, and multi-instruction basic-block generator (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (direct machine-code byte generator for differential
//!   validation of `X86/Trusted/ISA/` against Sail x86-64, Unicorn, and physical silicon).
//! - **Purpose:** Mirrors ARM64's `fuzz_gen.rs` without depending on an external assembler:
//!   - Emits raw x86-64 instruction bytes directly (orders of magnitude faster than `llvm-mc`
//!     and capable of exercising non-canonical encodings: redundant/stacked prefixes,
//!     legacy-after-REX invalidation, SIB `index=100` with `REX.X=0/1`, `mod=00 rm=101`
//!     RIP-relative with `REX.B`, `0x67` addr32 truncation, 15/16-byte limits, illegal `LOCK`,
//!     and mutated/random decode-boundary bytes).
//!   - Covers all 69 `X86.Instr` constructors across 40 named families ([`X86_FAMILY_NAMES`]).
//!   - Provides stratified IEEE-754 `f32`/`f64` edge-value samplers matching `fuzz_gen.rs`
//!     across all 4 MXCSR rounding modes.

use std::collections::BTreeMap;

use isa_oracle::x86::{
    MXCSR_DEFAULT, PERM_RW, PERM_RX, RFLAGS_AF, RFLAGS_CF, RFLAGS_DEFAULT, RFLAGS_DF, RFLAGS_OF,
    RFLAGS_PF, RFLAGS_SF, RFLAGS_ZF, X86State, X86TestInput, X86_NO_EXIT_RIP, reg,
};

use crate::fuzz_gen::{FP32_EDGES, FP64_EDGES, SplitMix64};
use crate::x86_suite::{
    BOUNDARY_U64S, X86_CODE_BASE, X86_DATA_BASE, X86_DATA_LEN, X86_FS_BASE, X86_STACK_TOP,
};

/// All 40 x86-64 differential fuzzing families covering every modeled ISA class plus prefix/SIB,
/// IEEE-754 FP, fault, decode-boundary, and multi-step lockstep blocks.
pub const X86_FAMILY_NAMES: &[&str] = &[
    "alu_reg_rm",
    "alu_imm",
    "test_op",
    "unary_inc_dec",
    "mul_imul",
    "div_idiv",
    "shift_sal_shr_sar",
    "rotate_rol_ror_rcl_rcr",
    "shld_shrd",
    "bit_test",
    "bit_scan_count",
    "mov_gp_moffs",
    "movzx_movsx_sxd",
    "lea_addr_modes",
    "xchg_cmpxchg_xadd",
    "lock_atomics",
    "cmovcc_setcc",
    "push_pop_stack",
    "signext_bswap",
    "ctrl_flow",
    "string_ops",
    "sys_misc_mxcsr",
    "prefix_sib_stress",
    "modrm_sib_matrix",
    "sse_mov128",
    "sse_mov_scalar_gp",
    "sse_bitwise",
    "sse_packed_arith",
    "sse_unpack_shuffle",
    "sse_shifts",
    "sse_extract_insert_mask",
    "sse_fp_binop_f32",
    "sse_fp_binop_f64",
    "sse_fp_minmax_sqrt",
    "sse_fp_cmp",
    "sse_fp_cvt_int",
    "sse_fp_cvt_width",
    "fault_probes",
    "decode_boundary_random",
    "multi_step_blocks",
];

/// Generated x86-64 differential probe carrying its family label, raw bytes, and runnable input.
#[derive(Debug, Clone)]
pub struct GeneratedX86Case {
    pub family: &'static str,
    pub label: String,
    pub bytes: Vec<u8>,
    pub input: X86TestInput,
    /// Allow Linux `SIGSEGV` (`Unmapped`) to match architectural `#GP` (`Other`) on native silicon.
    pub allow_gp_as_unmapped: bool,
    /// When `true`, step instruction-by-instruction in lockstep across all oracles.
    pub lockstep: bool,
}

/// Safe base/index/general registers (excluding `RSP=4` when mutating freely).
const SAFE_REGS: &[u8] = &[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
const ALL_REGS: &[u8] = &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
/// Pointer registers kept pointing inside `[X86_DATA_BASE + 0x40, X86_DATA_BASE + 0xC0)` by
/// default (`RSI=6`, `RDI=7`, `RBX=3`, `R12=12`, `R13=13`).
const PTR_REGS: &[u8] = &[3, 6, 7, 12, 13];

/// Curated shift/rotate counts exercising `0`, `1`, `w-1`, `w`, `w+1`, `31`, `32`, `63`, `64`.
const SHIFT_COUNTS: &[u8] = &[
    0, 1, 2, 7, 8, 9, 15, 16, 17, 18, 27, 31, 32, 33, 48, 63, 64, 65, 127, 255,
];

#[inline]
fn rex(w: bool, r: u8, x: u8, b: u8) -> u8 {
    0x40 | ((w as u8) << 3) | (((r >> 3) & 1) << 2) | (((x >> 3) & 1) << 1) | ((b >> 3) & 1)
}

#[inline]
fn modrm(m: u8, reg_op: u8, rm: u8) -> u8 {
    ((m & 3) << 6) | ((reg_op & 7) << 3) | (rm & 7)
}

#[inline]
fn sib(scale: u8, idx: u8, base: u8) -> u8 {
    ((scale & 3) << 6) | ((idx & 7) << 3) | (base & 7)
}

/// Emit optional `REX` byte if needed (`w`, high register bits, or forced for `SPL..DIL`).
fn push_rex(out: &mut Vec<u8>, w: bool, r: u8, x: u8, b: u8, force: bool) {
    let byte = rex(w, r, x, b);
    if force || byte != 0x40 {
        out.push(byte);
    }
}

/// Stratified 64-bit integer edge sampler (45% curated boundaries, 55% widths/uniform).
pub fn sample_x86_u64(rng: &mut SplitMix64) -> u64 {
    match (rng.next_u64() % 20) as u8 {
        0..=8 => rng.choose(BOUNDARY_U64S),
        9 => rng.next_u64() & 0xff,
        10 => rng.next_u64() & 0xffff,
        11 => rng.next_u64() & 0xffff_ffff,
        12 => 0xffff_ffff_ffff_ff00 | (rng.next_u64() & 0xff),
        13 => 1u64 << (rng.next_u64() % 64),
        14 => !(1u64 << (rng.next_u64() % 64)),
        _ => rng.next_u64(),
    }
}

/// Stratified IEEE-754 `f32` sampler mixing curated edge values (60%) and random floats (40%).
pub fn sample_x86_f32(rng: &mut SplitMix64) -> u32 {
    match rng.next_u64() % 10 {
        0..=5 => rng.choose(FP32_EDGES),
        6 => {
            // Random subnormal
            let sign = (rng.next_u32() & 1) << 31;
            let frac = (rng.next_u32() & 0x007f_ffff).max(1);
            sign | frac
        }
        7 => {
            // Random NaN (qNaN or sNaN)
            let sign = (rng.next_u32() & 1) << 31;
            let quiet = (rng.next_u32() & 1) << 22;
            let payload = (rng.next_u32() & 0x003f_ffff).max(1);
            sign | 0x7f80_0000 | quiet | payload
        }
        _ => rng.next_u32(),
    }
}

/// Stratified IEEE-754 `f64` sampler mixing curated edge values (60%) and random doubles (40%).
pub fn sample_x86_f64(rng: &mut SplitMix64) -> u64 {
    match rng.next_u64() % 10 {
        0..=5 => rng.choose(FP64_EDGES),
        6 => {
            let sign = (rng.next_u64() & 1) << 63;
            let frac = (rng.next_u64() & 0x000f_ffff_ffff_ffff).max(1);
            sign | frac
        }
        7 => {
            let sign = (rng.next_u64() & 1) << 63;
            let quiet = (rng.next_u64() & 1) << 51;
            let payload = (rng.next_u64() & 0x0007_ffff_ffff_ffff).max(1);
            sign | 0x7ff0_0000_0000_0000 | quiet | payload
        }
        _ => rng.next_u64(),
    }
}

/// Build a fresh randomized [`X86State`] + initial scratch memory & standard mapped regions.
fn make_base_state(rng: &mut SplitMix64, fp_mode: bool) -> (X86State, Vec<(u64, Vec<u8>)>) {
    let bg = (rng.next_u64() % 3) as u8;
    let mut gpr = match bg {
        0 => [0u64; 16],
        1 => [u64::MAX; 16],
        _ => [0u64; 16],
    };
    for r in &mut gpr {
        if bg == 2 || (rng.next_u64() % 3) == 0 {
            *r = sample_x86_u64(rng);
        }
    }
    // Keep stack and designated memory pointer registers valid inside DATA_BASE.
    gpr[reg::RSP] = X86_STACK_TOP;
    gpr[reg::RBX] = X86_DATA_BASE + 0x100;
    gpr[reg::RSI] = X86_DATA_BASE + 0x200;
    gpr[reg::RDI] = X86_DATA_BASE + 0x300;
    gpr[reg::R12] = X86_DATA_BASE + 0x400;
    gpr[reg::R13] = X86_DATA_BASE + 0x500;

    let mut xmm = [0u128; 16];
    for x in &mut xmm {
        if fp_mode {
            let lo = if (rng.next_u64() & 1) == 0 {
                sample_x86_f64(rng) as u128
            } else {
                ((sample_x86_f32(rng) as u128) << 32) | (sample_x86_f32(rng) as u128)
            };
            let hi = rng.next_u64() as u128;
            *x = (hi << 64) | lo;
        } else {
            *x = match bg {
                0 if (rng.next_u64() % 3) != 0 => 0,
                1 if (rng.next_u64() % 3) != 0 => u128::MAX,
                _ => ((sample_x86_u64(rng) as u128) << 64) | (sample_x86_u64(rng) as u128),
            };
        }
    }

    let mut rflags = RFLAGS_DEFAULT;
    for &bit in &[
        RFLAGS_CF,
        RFLAGS_PF,
        RFLAGS_AF,
        RFLAGS_ZF,
        RFLAGS_SF,
        RFLAGS_OF,
        RFLAGS_DF,
    ] {
        if (rng.next_u64() & 1) != 0 {
            rflags |= bit;
        }
    }

    let rm = ((rng.next_u64() % 4) as u32) << 13;
    let mxcsr = MXCSR_DEFAULT | rm;

    let st = X86State {
        gpr,
        rip: X86_CODE_BASE,
        rflags,
        fs_base: X86_FS_BASE,
        xmm,
        ymm_hi: [0; 16],
        mxcsr,
        mem: BTreeMap::new(),
    };

    // Populate 0x600 bytes at DATA_BASE, 0x80 bytes at FS_BASE, and 0x80 bytes around STACK_TOP.
    let mut data = vec![0u8; 0x600];
    if fp_mode {
        for chunk in data.chunks_mut(8) {
            let v = if (rng.next_u64() & 1) == 0 {
                sample_x86_f64(rng)
            } else {
                ((sample_x86_f32(rng) as u64) << 32) | (sample_x86_f32(rng) as u64)
            };
            chunk.copy_from_slice(&v.to_le_bytes());
        }
    } else {
        for chunk in data.chunks_mut(8) {
            chunk.copy_from_slice(&sample_x86_u64(rng).to_le_bytes());
        }
    }
    let mut tls = vec![0u8; 0x80];
    for chunk in tls.chunks_mut(8) {
        chunk.copy_from_slice(&sample_x86_u64(rng).to_le_bytes());
    }
    let mut stack = vec![0u8; 0x80];
    for chunk in stack.chunks_mut(8) {
        chunk.copy_from_slice(&sample_x86_u64(rng).to_le_bytes());
    }

    let mem = vec![
        (X86_DATA_BASE, data),
        (X86_FS_BASE, tls),
        (X86_STACK_TOP - 0x40, stack),
    ];
    (st, mem)
}

fn wrap_case(
    family: &'static str,
    label: String,
    bytes: Vec<u8>,
    st: X86State,
    mem: Vec<(u64, Vec<u8>)>,
    max_steps: usize,
    allow_gp_as_unmapped: bool,
    lockstep: bool,
) -> GeneratedX86Case {
    let input = X86TestInput {
        code: vec![(X86_CODE_BASE, bytes.clone())],
        mem,
        mapped: vec![
            (X86_CODE_BASE, 0x1000, PERM_RX),
            (X86_DATA_BASE, X86_DATA_LEN, PERM_RW),
        ],
        watch: vec![
            (X86_DATA_BASE, 0x600),
            (X86_FS_BASE, 0x80),
            (X86_STACK_TOP - 0x40, 0x80),
        ],
        initial: st,
        exit_rip: X86_NO_EXIT_RIP,
        max_steps,
        cpu_profile: None,
    };
    GeneratedX86Case {
        family,
        label,
        bytes,
        input,
        allow_gp_as_unmapped,
        lockstep,
    }
}

/// Emit a ModR/M (plus optional SIB + disp8/disp32) targeting either a register or a valid memory
/// location inside `X86_DATA_BASE`. Returns `(rex_x, rex_b, tail_bytes)`.
fn encode_rm_operand(
    rng: &mut SplitMix64,
    reg_field: u8,
    allow_mem: bool,
    align16: bool,
    force_mem: bool,
    st: &mut X86State,
) -> (u8, u8, Vec<u8>) {
    let use_mem = force_mem || (allow_mem && (rng.next_u64() % 3) == 0);
    if !use_mem {
        let rm = rng.choose(SAFE_REGS);
        return (0, rm, vec![modrm(3, reg_field, rm)]);
    }

    let disp_align = if align16 { !0x0fi32 } else { !0i32 };
    match rng.next_u64() % 5 {
        // [ptr_reg] (handling r12 SIB and r13/rbp disp8)
        0 => {
            let base = rng.choose(PTR_REGS);
            let mut tail = Vec::new();
            if (base & 7) == 4 {
                tail.push(modrm(0, reg_field, 4));
                tail.push(sib(0, 4, base));
            } else if (base & 7) == 5 {
                tail.push(modrm(1, reg_field, base));
                tail.push(0);
            } else {
                tail.push(modrm(0, reg_field, base));
            }
            (0, base, tail)
        }
        // [ptr_reg + disp8]
        1 => {
            let base = rng.choose(PTR_REGS);
            let disp8 = ((((rng.next_u64() % 9) as i32) - 4) * 16) & disp_align;
            let disp8 = (disp8 + if align16 { 0 } else { (rng.next_u64() % 16) as i32 }) as i8;
            let mut tail = Vec::new();
            if (base & 7) == 4 {
                tail.push(modrm(1, reg_field, 4));
                tail.push(sib(0, 4, base));
            } else {
                tail.push(modrm(1, reg_field, base));
            }
            tail.push(disp8 as u8);
            (0, base, tail)
        }
        // [ptr_reg + disp32]
        2 => {
            let base = rng.choose(PTR_REGS);
            let raw_off = (((rng.next_u64() % 16) as i32) - 8) * 16;
            let disp32 = if align16 {
                raw_off
            } else {
                raw_off + ((rng.next_u64() % 16) as i32)
            };
            let mut tail = Vec::new();
            if (base & 7) == 4 {
                tail.push(modrm(2, reg_field, 4));
                tail.push(sib(0, 4, base));
            } else {
                tail.push(modrm(2, reg_field, base));
            }
            tail.extend_from_slice(&disp32.to_le_bytes());
            (0, base, tail)
        }
        // SIB: [ptr_reg + idx*scale + disp8] with small index in `r8` or `r9`
        3 => {
            let base = rng.choose(PTR_REGS);
            let idx = if (rng.next_u64() & 1) == 0 { 8u8 } else { 9u8 };
            let scale = (rng.next_u64() % 4) as u8;
            let max_idx = if align16 { 4 } else { 8 };
            let idx_val = if align16 {
                (rng.next_u64() % max_idx) * (16 >> scale)
            } else {
                rng.next_u64() % max_idx
            };
            st.gpr[idx as usize] = idx_val;
            let disp8: i8 = if align16 { 0x10 } else { 0x07 };
            let mut tail = Vec::new();
            tail.push(modrm(1, reg_field, 4));
            tail.push(sib(scale, idx, base));
            tail.push(disp8 as u8);
            (idx, base, tail)
        }
        // SIB disp32-only: [idx*scale + disp32] (mod=00, base=101, testing REX.B ignored for no-base)
        _ => {
            let use_idx = (rng.next_u64() & 1) == 0;
            let (idx, rex_x) = if use_idx {
                let r = if (rng.next_u64() & 1) == 0 { 10u8 } else { 12u8 };
                st.gpr[r as usize] = if align16 { 2 } else { 3 };
                (r, r)
            } else {
                (4u8, 0u8) // index=100, REX.X=0 => no index!
            };
            let scale = if align16 { 3u8 } else { (rng.next_u64() % 4) as u8 };
            let base_bits = if (rng.next_u64() & 1) == 0 { 5u8 } else { 13u8 };
            let off = if align16 { 0x180u32 } else { 0x183u32 };
            let disp32 = (X86_DATA_BASE as u32).wrapping_add(off);
            let mut tail = Vec::new();
            tail.push(modrm(0, reg_field, 4));
            tail.push(sib(scale, idx, base_bits));
            tail.extend_from_slice(&disp32.to_le_bytes());
            (rex_x, base_bits, tail)
        }
    }
}

/// Emit `MOV` / ALU / SSE instruction with optional size prefix (`0=8b, 1=16b, 2=32b, 3=64b`).
fn choose_size(rng: &mut SplitMix64, allow_8: bool) -> u8 {
    if allow_8 {
        (rng.next_u64() % 4) as u8
    } else {
        1 + (rng.next_u64() % 3) as u8
    }
}

/// Generate a single x86-64 differential case for the given `family_idx` (`0..X86_FAMILY_NAMES.len()`).
pub fn gen_x86_family_case(rng: &mut SplitMix64, family_idx: usize) -> GeneratedX86Case {
    let fidx = family_idx % X86_FAMILY_NAMES.len();
    let family = X86_FAMILY_NAMES[fidx];
    let fp_mode = matches!(fidx, 31..=36);
    let (mut st, mem) = make_base_state(rng, fp_mode);

    match fidx {
        // 0: alu_reg_rm (00..3B, 8/16/32/64, incl. AH..BH vs REX SPL..DIL)
        0 => {
            let op_idx = (rng.next_u64() % 8) as u8;
            let sz = choose_size(rng, true);
            let dir_to_reg = (rng.next_u64() & 1) != 0;
            let mut b = Vec::new();
            if sz == 1 {
                b.push(0x66);
            }
            let r = rng.choose(SAFE_REGS);
            let (rx, rb, tail) = encode_rm_operand(rng, r, true, false, false, &mut st);
            let force_rex = sz == 0 && (rng.next_u64() & 1) != 0;
            if sz == 0 && !force_rex {
                // Deliberately exercise non-REX AH..BH (indices 4..7) as well as AL..BL.
                let r_lo = (rng.next_u64() % 8) as u8;
                let rm_lo = (rng.next_u64() % 8) as u8;
                let op = (op_idx << 3) | if dir_to_reg { 2 } else { 0 };
                b.push(op);
                b.push(modrm(3, r_lo, rm_lo));
                return wrap_case(family, format!("alu8_norex_op{op_idx}"), b, st, mem, 1, false, false);
            }
            push_rex(&mut b, sz == 3, r, rx, rb, force_rex);
            let op = (op_idx << 3) | if dir_to_reg { 2 } else { 0 } | if sz == 0 { 0 } else { 1 };
            b.push(op);
            b.extend_from_slice(&tail);
            wrap_case(family, format!("alu_op{op_idx}_sz{sz}"), b, st, mem, 1, false, false)
        }

        // 1: alu_imm (04..3D AL/AX/EAX/RAX imm + 80/81/83 r/m, imm)
        1 => {
            let op_idx = (rng.next_u64() % 8) as u8;
            let sz = choose_size(rng, true);
            let mut b = Vec::new();
            if sz == 1 {
                b.push(0x66);
            }
            if (rng.next_u64() % 4) == 0 {
                // Short accumulator encoding 04..3D
                if sz == 3 {
                    b.push(0x48);
                }
                b.push((op_idx << 3) | if sz == 0 { 4 } else { 5 });
                match sz {
                    0 => b.push(rng.next_u64() as u8),
                    1 => b.extend_from_slice(&(rng.next_u64() as u16).to_le_bytes()),
                    _ => b.extend_from_slice(&(sample_x86_u64(rng) as u32).to_le_bytes()),
                }
            } else {
                let (rx, rb, tail) = encode_rm_operand(rng, op_idx, true, false, false, &mut st);
                let use_s8 = sz >= 1 && (rng.next_u64() & 1) != 0;
                let force_rex = sz == 0 && (rng.next_u64() & 1) != 0;
                push_rex(&mut b, sz == 3, 0, rx, rb, force_rex);
                let op = if sz == 0 {
                    0x80
                } else if use_s8 {
                    0x83
                } else {
                    0x81
                };
                b.push(op);
                b.extend_from_slice(&tail);
                if sz == 0 || use_s8 {
                    b.push(rng.next_u64() as u8);
                } else if sz == 1 {
                    b.extend_from_slice(&(rng.next_u64() as u16).to_le_bytes());
                } else {
                    b.extend_from_slice(&(sample_x86_u64(rng) as u32).to_le_bytes());
                }
            }
            wrap_case(family, format!("alu_imm_op{op_idx}_sz{sz}"), b, st, mem, 1, false, false)
        }

        // 2: test_op (84/85, A8/A9, F6/F7 /0 and /1 alias)
        2 => {
            let sz = choose_size(rng, true);
            let mut b = Vec::new();
            if sz == 1 {
                b.push(0x66);
            }
            match rng.next_u64() % 3 {
                0 => {
                    let r = rng.choose(SAFE_REGS);
                    let (rx, rb, tail) = encode_rm_operand(rng, r, true, false, false, &mut st);
                    push_rex(&mut b, sz == 3, r, rx, rb, sz == 0 && (rng.next_u64() & 1) != 0);
                    b.push(if sz == 0 { 0x84 } else { 0x85 });
                    b.extend_from_slice(&tail);
                }
                1 => {
                    if sz == 3 {
                        b.push(0x48);
                    }
                    b.push(if sz == 0 { 0xA8 } else { 0xA9 });
                    match sz {
                        0 => b.push(rng.next_u64() as u8),
                        1 => b.extend_from_slice(&(rng.next_u64() as u16).to_le_bytes()),
                        _ => b.extend_from_slice(&(sample_x86_u64(rng) as u32).to_le_bytes()),
                    }
                }
                _ => {
                    // Both /0 and /1 (canonical TEST alias)
                    let ext = (rng.next_u64() & 1) as u8;
                    let (rx, rb, tail) = encode_rm_operand(rng, ext, true, false, false, &mut st);
                    push_rex(&mut b, sz == 3, 0, rx, rb, sz == 0 && (rng.next_u64() & 1) != 0);
                    b.push(if sz == 0 { 0xF6 } else { 0xF7 });
                    b.extend_from_slice(&tail);
                    match sz {
                        0 => b.push(rng.next_u64() as u8),
                        1 => b.extend_from_slice(&(rng.next_u64() as u16).to_le_bytes()),
                        _ => b.extend_from_slice(&(sample_x86_u64(rng) as u32).to_le_bytes()),
                    }
                }
            }
            wrap_case(family, format!("test_sz{sz}"), b, st, mem, 1, false, false)
        }

        // 3: unary_inc_dec (NOT/NEG F6/F7 /2,/3; INC/DEC FE/FF /0,/1)
        3 => {
            let sz = choose_size(rng, true);
            let mut b = Vec::new();
            if sz == 1 {
                b.push(0x66);
            }
            let which = rng.next_u64() % 4;
            let (op, ext) = match which {
                0 => (if sz == 0 { 0xF6 } else { 0xF7 }, 2u8), // NOT
                1 => (if sz == 0 { 0xF6 } else { 0xF7 }, 3u8), // NEG
                2 => (if sz == 0 { 0xFE } else { 0xFF }, 0u8), // INC
                _ => (if sz == 0 { 0xFE } else { 0xFF }, 1u8), // DEC
            };
            let (rx, rb, tail) = encode_rm_operand(rng, ext, true, false, false, &mut st);
            push_rex(&mut b, sz == 3, 0, rx, rb, sz == 0 && (rng.next_u64() & 1) != 0);
            b.push(op);
            b.extend_from_slice(&tail);
            wrap_case(family, format!("unary_{which}_sz{sz}"), b, st, mem, 1, false, false)
        }

        // 4: mul_imul (1-op MUL/IMUL, 2-op IMUL 0F AF, 3-op IMUL 69/6B)
        4 => {
            let mut b = Vec::new();
            match rng.next_u64() % 3 {
                0 => {
                    let sz = choose_size(rng, true);
                    let ext = if (rng.next_u64() & 1) == 0 { 4u8 } else { 5u8 };
                    if sz == 1 {
                        b.push(0x66);
                    }
                    let (rx, rb, tail) = encode_rm_operand(rng, ext, true, false, false, &mut st);
                    push_rex(&mut b, sz == 3, 0, rx, rb, sz == 0 && (rng.next_u64() & 1) != 0);
                    b.push(if sz == 0 { 0xF6 } else { 0xF7 });
                    b.extend_from_slice(&tail);
                }
                1 => {
                    let sz = choose_size(rng, false);
                    let dst = rng.choose(SAFE_REGS);
                    if sz == 1 {
                        b.push(0x66);
                    }
                    let (rx, rb, tail) = encode_rm_operand(rng, dst, true, false, false, &mut st);
                    push_rex(&mut b, sz == 3, dst, rx, rb, false);
                    b.extend_from_slice(&[0x0F, 0xAF]);
                    b.extend_from_slice(&tail);
                }
                _ => {
                    let sz = choose_size(rng, false);
                    let dst = rng.choose(SAFE_REGS);
                    let imm8 = (rng.next_u64() & 1) != 0;
                    if sz == 1 {
                        b.push(0x66);
                    }
                    let (rx, rb, tail) = encode_rm_operand(rng, dst, true, false, false, &mut st);
                    push_rex(&mut b, sz == 3, dst, rx, rb, false);
                    b.push(if imm8 { 0x6B } else { 0x69 });
                    b.extend_from_slice(&tail);
                    if imm8 {
                        b.push(rng.next_u64() as u8);
                    } else if sz == 1 {
                        b.extend_from_slice(&(rng.next_u64() as u16).to_le_bytes());
                    } else {
                        b.extend_from_slice(&(sample_x86_u64(rng) as u32).to_le_bytes());
                    }
                }
            }
            wrap_case(family, "mul_imul".to_string(), b, st, mem, 1, false, false)
        }

        // 5: div_idiv (8/16/32/64 valid + deliberate #DE overflow/zero/MIN_INT/-1)
        5 => {
            let sz = choose_size(rng, true);
            let signed = (rng.next_u64() & 1) != 0;
            let div_reg = 1u8; // RCX
            let trigger_de = (rng.next_u64() % 5) == 0;
            if trigger_de {
                match rng.next_u64() % 3 {
                    0 => st.gpr[div_reg as usize] = 0,
                    1 => {
                        // Quotient overflow: large RDX/AH with divisor 1
                        st.gpr[reg::RDX] = 0x7fff_ffff_ffff_ffff;
                        st.gpr[reg::RAX] = 0x7fff_ffff_ffff_ffff;
                        st.gpr[div_reg as usize] = 1;
                    }
                    _ => {
                        // Signed MIN_INT / -1
                        match sz {
                            0 => {
                                st.gpr[reg::RAX] = 0x0080; // -128 in AX (sign-extended? no, 0xFF80!)
                                st.gpr[reg::RAX] = 0xff80;
                            }
                            1 => {
                                st.gpr[reg::RDX] = 0xffff;
                                st.gpr[reg::RAX] = 0x8000;
                            }
                            2 => {
                                st.gpr[reg::RDX] = 0xffff_ffff;
                                st.gpr[reg::RAX] = 0x8000_0000;
                            }
                            _ => {
                                st.gpr[reg::RDX] = u64::MAX;
                                st.gpr[reg::RAX] = i64::MIN as u64;
                            }
                        }
                        st.gpr[div_reg as usize] = u64::MAX;
                    }
                }
            } else {
                // Construct a guaranteed-in-range dividend/divisor pair most of the time.
                let q = (rng.next_u64() % 100) as i64 - if signed { 50 } else { 0 };
                let d = ((rng.next_u64() % 50) + 1) as i64 * if signed && (rng.next_u64() & 1) != 0 { -1 } else { 1 };
                let rem = ((rng.next_u64() % (d.unsigned_abs())) as i64) * if q < 0 { -1 } else { 1 };
                let n = q.wrapping_mul(d).wrapping_add(rem);
                st.gpr[div_reg as usize] = d as u64;
                match sz {
                    0 => st.gpr[reg::RAX] = (n as i16 as u16) as u64,
                    1 => {
                        st.gpr[reg::RAX] = (n as u16) as u64;
                        st.gpr[reg::RDX] = if signed && n < 0 { 0xffff } else { 0 };
                    }
                    2 => {
                        st.gpr[reg::RAX] = (n as u32) as u64;
                        st.gpr[reg::RDX] = if signed && n < 0 { 0xffff_ffff } else { 0 };
                    }
                    _ => {
                        st.gpr[reg::RAX] = n as u64;
                        st.gpr[reg::RDX] = if signed && n < 0 { u64::MAX } else { 0 };
                    }
                }
            }
            let mut b = Vec::new();
            if sz == 1 {
                b.push(0x66);
            }
            push_rex(&mut b, sz == 3, 0, 0, div_reg, false);
            b.push(if sz == 0 { 0xF6 } else { 0xF7 });
            b.push(modrm(3, if signed { 7 } else { 6 }, div_reg));
            wrap_case(family, format!("div_s{signed}_sz{sz}"), b, st, mem, 1, false, false)
        }

        // 6: shift_sal_shr_sar (C0/C1/D0/D1/D2/D3 /4,/5,/7 across all curated shift counts)
        6 => {
            let sz = choose_size(rng, true);
            let ext = rng.choose(&[4u8, 5, 7]);
            let mode = rng.next_u64() % 3; // 0=imm8, 1=1, 2=CL
            let cnt = rng.choose(SHIFT_COUNTS);
            if mode == 2 {
                st.gpr[reg::RCX] = (st.gpr[reg::RCX] & !0xff) | (cnt as u64);
            }
            let mut b = Vec::new();
            if sz == 1 {
                b.push(0x66);
            }
            let (rx, rb, tail) = encode_rm_operand(rng, ext, true, false, false, &mut st);
            push_rex(&mut b, sz == 3, 0, rx, rb, sz == 0 && (rng.next_u64() & 1) != 0);
            let op = match (mode, sz == 0) {
                (0, true) => 0xC0,
                (0, false) => 0xC1,
                (1, true) => 0xD0,
                (1, false) => 0xD1,
                (_, true) => 0xD2,
                (_, false) => 0xD3,
            };
            b.push(op);
            b.extend_from_slice(&tail);
            if mode == 0 {
                b.push(cnt);
            }
            wrap_case(family, format!("shift_ext{ext}_sz{sz}_cnt{cnt}"), b, st, mem, 1, false, false)
        }

        // 7: rotate_rol_ror_rcl_rcr (C0/C1/D0..D3 /0,/1,/2,/3 across curated counts & CF=0/1)
        7 => {
            let sz = choose_size(rng, true);
            let ext = (rng.next_u64() % 4) as u8;
            let mode = rng.next_u64() % 3;
            let cnt = rng.choose(SHIFT_COUNTS);
            if mode == 2 {
                st.gpr[reg::RCX] = (st.gpr[reg::RCX] & !0xff) | (cnt as u64);
            }
            let mut b = Vec::new();
            if sz == 1 {
                b.push(0x66);
            }
            let (rx, rb, tail) = encode_rm_operand(rng, ext, true, false, false, &mut st);
            push_rex(&mut b, sz == 3, 0, rx, rb, sz == 0 && (rng.next_u64() & 1) != 0);
            let op = match (mode, sz == 0) {
                (0, true) => 0xC0,
                (0, false) => 0xC1,
                (1, true) => 0xD0,
                (1, false) => 0xD1,
                (_, true) => 0xD2,
                (_, false) => 0xD3,
            };
            b.push(op);
            b.extend_from_slice(&tail);
            if mode == 0 {
                b.push(cnt);
            }
            wrap_case(family, format!("rot_ext{ext}_sz{sz}_cnt{cnt}"), b, st, mem, 1, false, false)
        }

        // 8: shld_shrd (0F A4/A5/AC/AD across 16/32/64, incl. count=0,1,w-1,w,>w)
        8 => {
            let sz = choose_size(rng, false);
            let is_right = (rng.next_u64() & 1) != 0;
            let by_cl = (rng.next_u64() & 1) != 0;
            let cnt = rng.choose(SHIFT_COUNTS);
            if by_cl {
                st.gpr[reg::RCX] = (st.gpr[reg::RCX] & !0xff) | (cnt as u64);
            }
            let src = rng.choose(SAFE_REGS);
            let mut b = Vec::new();
            if sz == 1 {
                b.push(0x66);
            }
            // Allow memory dst except for 16-bit count>16 where Lean intentionally fails closed #UD.
            let allow_mem = !(sz == 1 && (cnt & 31) > 16);
            let (rx, rb, tail) = encode_rm_operand(rng, src, allow_mem, false, false, &mut st);
            push_rex(&mut b, sz == 3, src, rx, rb, false);
            let op2 = match (is_right, by_cl) {
                (false, false) => 0xA4,
                (false, true) => 0xA5,
                (true, false) => 0xAC,
                (true, true) => 0xAD,
            };
            b.extend_from_slice(&[0x0F, op2]);
            b.extend_from_slice(&tail);
            if !by_cl {
                b.push(cnt);
            }
            wrap_case(family, format!("shd_r{is_right}_sz{sz}_cnt{cnt}"), b, st, mem, 1, false, false)
        }

        // 9: bit_test (BT/BTS/BTR/BTC reg & mem with signed positive/negative bit offsets + imm8)
        9 => {
            let sz = choose_size(rng, false);
            let bt_kind = (rng.next_u64() % 4) as u8; // 0=BT,1=BTS,2=BTR,3=BTC
            let is_imm = (rng.next_u64() % 3) == 0;
            let mut b = Vec::new();
            if sz == 1 {
                b.push(0x66);
            }
            if is_imm {
                let ext = 4 + bt_kind;
                let (rx, rb, tail) = encode_rm_operand(rng, ext, true, false, false, &mut st);
                push_rex(&mut b, sz == 3, 0, rx, rb, false);
                b.extend_from_slice(&[0x0F, 0xBA]);
                b.extend_from_slice(&tail);
                b.push(rng.next_u64() as u8);
            } else {
                let bit_reg = rng.choose(&[0u8, 1, 2, 8, 9, 10]);
                // Small signed bit offset (-256..+255) so memory BT stays safely inside DATA_BASE!
                let signed_bit = ((rng.next_u64() % 512) as i64) - 256;
                st.gpr[bit_reg as usize] = signed_bit as u64;
                let (rx, rb, tail) = encode_rm_operand(rng, bit_reg, true, false, false, &mut st);
                push_rex(&mut b, sz == 3, bit_reg, rx, rb, false);
                let op2 = [0xA3u8, 0xAB, 0xB3, 0xBB][bt_kind as usize];
                b.extend_from_slice(&[0x0F, op2]);
                b.extend_from_slice(&tail);
            }
            wrap_case(family, format!("bt{bt_kind}_imm{is_imm}_sz{sz}"), b, st, mem, 1, false, false)
        }

        // 10: bit_scan_count (BSF, BSR, TZCNT, LZCNT, POPCNT incl. src=0!)
        10 => {
            let sz = choose_size(rng, false);
            let which = rng.next_u64() % 5; // 0=BSF,1=BSR,2=TZCNT,3=LZCNT,4=POPCNT
            let dst = rng.choose(SAFE_REGS);
            let mut b = Vec::new();
            if which >= 2 {
                b.push(0xF3);
            }
            if sz == 1 {
                b.push(0x66);
            }
            let force_zero = (rng.next_u64() % 4) == 0;
            let (rx, rb, tail) = if force_zero {
                let src = rng.choose(SAFE_REGS);
                st.gpr[src as usize] = 0;
                (0, src, vec![modrm(3, dst, src)])
            } else {
                encode_rm_operand(rng, dst, true, false, false, &mut st)
            };
            push_rex(&mut b, sz == 3, dst, rx, rb, false);
            let op2 = match which {
                0 | 2 => 0xBC,
                1 | 3 => 0xBD,
                _ => 0xB8,
            };
            b.extend_from_slice(&[0x0F, op2]);
            b.extend_from_slice(&tail);
            wrap_case(family, format!("bitcnt_{which}_sz{sz}_z{force_zero}"), b, st, mem, 1, false, false)
        }

        // 11: mov_gp_moffs (88..8B, B0..BF incl. movabs, C6/C7, A0..A3 moffs)
        11 => {
            let sz = choose_size(rng, true);
            let mut b = Vec::new();
            if sz == 1 {
                b.push(0x66);
            }
            match rng.next_u64() % 4 {
                0 => {
                    let r = rng.choose(SAFE_REGS);
                    let dir = (rng.next_u64() & 1) != 0;
                    let (rx, rb, tail) = encode_rm_operand(rng, r, true, false, false, &mut st);
                    push_rex(&mut b, sz == 3, r, rx, rb, sz == 0 && (rng.next_u64() & 1) != 0);
                    b.push(0x88 | if dir { 2 } else { 0 } | if sz == 0 { 0 } else { 1 });
                    b.extend_from_slice(&tail);
                }
                1 => {
                    let dst = rng.choose(SAFE_REGS);
                    push_rex(&mut b, sz == 3, 0, 0, dst, sz == 0 && (rng.next_u64() & 1) != 0);
                    b.push((if sz == 0 { 0xB0 } else { 0xB8 }) | (dst & 7));
                    match sz {
                        0 => b.push(rng.next_u64() as u8),
                        1 => b.extend_from_slice(&(rng.next_u64() as u16).to_le_bytes()),
                        2 => b.extend_from_slice(&(sample_x86_u64(rng) as u32).to_le_bytes()),
                        _ => b.extend_from_slice(&sample_x86_u64(rng).to_le_bytes()),
                    }
                }
                2 => {
                    let (rx, rb, tail) = encode_rm_operand(rng, 0, true, false, false, &mut st);
                    push_rex(&mut b, sz == 3, 0, rx, rb, sz == 0 && (rng.next_u64() & 1) != 0);
                    b.push(if sz == 0 { 0xC6 } else { 0xC7 });
                    b.extend_from_slice(&tail);
                    match sz {
                        0 => b.push(rng.next_u64() as u8),
                        1 => b.extend_from_slice(&(rng.next_u64() as u16).to_le_bytes()),
                        _ => b.extend_from_slice(&(sample_x86_u64(rng) as u32).to_le_bytes()),
                    }
                }
                _ => {
                    // A0..A3 moffs (with optional 0x67 32-bit moffs!)
                    let addr32 = (rng.next_u64() & 1) != 0;
                    if addr32 {
                        b.push(0x67);
                    }
                    if sz == 3 {
                        b.push(0x48);
                    }
                    let is_store = (rng.next_u64() & 1) != 0;
                    b.push(0xA0 | if is_store { 2 } else { 0 } | if sz == 0 { 0 } else { 1 });
                    let addr = X86_DATA_BASE + ((rng.next_u64() % 0x100) & !7);
                    if addr32 {
                        b.extend_from_slice(&(addr as u32).to_le_bytes());
                    } else {
                        b.extend_from_slice(&addr.to_le_bytes());
                    }
                }
            }
            wrap_case(family, format!("mov_sz{sz}"), b, st, mem, 1, false, false)
        }

        // 12: movzx_movsx_sxd (0F B6/B7, 0F BE/BF, 63 MOVSXD with/without REX.W & 66)
        12 => {
            let mut b = Vec::new();
            let dst = rng.choose(SAFE_REGS);
            match rng.next_u64() % 3 {
                0 => {
                    // MOVZX
                    let sz = choose_size(rng, false);
                    let src16 = (rng.next_u64() & 1) != 0;
                    if sz == 1 {
                        b.push(0x66);
                    }
                    let (rx, rb, tail) = encode_rm_operand(rng, dst, true, false, false, &mut st);
                    push_rex(&mut b, sz == 3, dst, rx, rb, !src16 && (rng.next_u64() & 1) != 0);
                    b.extend_from_slice(&[0x0F, if src16 { 0xB7 } else { 0xB6 }]);
                    b.extend_from_slice(&tail);
                }
                1 => {
                    // MOVSX
                    let sz = choose_size(rng, false);
                    let src16 = (rng.next_u64() & 1) != 0;
                    if sz == 1 {
                        b.push(0x66);
                    }
                    let (rx, rb, tail) = encode_rm_operand(rng, dst, true, false, false, &mut st);
                    push_rex(&mut b, sz == 3, dst, rx, rb, !src16 && (rng.next_u64() & 1) != 0);
                    b.extend_from_slice(&[0x0F, if src16 { 0xBF } else { 0xBE }]);
                    b.extend_from_slice(&tail);
                }
                _ => {
                    // MOVSXD (opcode 63): test REX.W=1 (64<-32), REX.W=0 (32<-32), and 66 (16<-16)
                    let variant = rng.next_u64() % 3;
                    if variant == 2 {
                        b.push(0x66);
                    }
                    let (rx, rb, tail) = encode_rm_operand(rng, dst, true, false, false, &mut st);
                    push_rex(&mut b, variant == 0, dst, rx, rb, false);
                    b.push(0x63);
                    b.extend_from_slice(&tail);
                }
            }
            wrap_case(family, "mov_ext".to_string(), b, st, mem, 1, false, false)
        }

        // 13: lea_addr_modes (16/32/64, 0x67 addr32, FS:/GS: ignored, RIP-rel, SIB)
        13 => {
            let sz = choose_size(rng, false);
            let dst = rng.choose(SAFE_REGS);
            let mut b = Vec::new();
            if (rng.next_u64() % 3) == 0 {
                b.push(0x64); // FS: must be ignored by LEA!
            }
            if (rng.next_u64() % 3) == 0 {
                b.push(0x67); // 32-bit address size override!
            }
            if sz == 1 {
                b.push(0x66);
            }
            if (rng.next_u64() % 4) == 0 {
                // RIP-relative LEA (mod=00, rm=101, with REX.B=0 or 1)
                let rb = if (rng.next_u64() & 1) == 0 { 5 } else { 13 };
                push_rex(&mut b, sz == 3, dst, 0, rb, false);
                b.push(0x8D);
                b.push(modrm(0, dst, 5));
                let disp = ((rng.next_u64() % 256) as i32) - 128;
                b.extend_from_slice(&disp.to_le_bytes());
            } else {
                let (rx, rb, tail) = encode_rm_operand(rng, dst, true, false, true, &mut st);
                push_rex(&mut b, sz == 3, dst, rx, rb, false);
                b.push(0x8D);
                b.extend_from_slice(&tail);
            }
            wrap_case(family, format!("lea_sz{sz}"), b, st, mem, 1, false, false)
        }

        // 14: xchg_cmpxchg_xadd (incl. 41 90 XCHG r8d,eax, CMPXCHG r32 mismatch, same-reg XADD)
        14 => {
            let sz = choose_size(rng, true);
            let mut b = Vec::new();
            if sz == 1 {
                b.push(0x66);
            }
            match rng.next_u64() % 4 {
                0 => {
                    // Short XCHG rAX, r (90..97) incl. 41 90 (XCHG r8d, eax)!
                    let r = rng.choose(SAFE_REGS);
                    let sz_w = if sz == 0 { 2 } else { sz };
                    if sz_w == 1 {
                        b.clear();
                        b.push(0x66);
                    }
                    push_rex(&mut b, sz_w == 3, 0, 0, r, false);
                    b.push(0x90 | (r & 7));
                }
                1 => {
                    // XCHG r/m, r (86/87)
                    let r = rng.choose(SAFE_REGS);
                    let (rx, rb, tail) = encode_rm_operand(rng, r, true, false, false, &mut st);
                    push_rex(&mut b, sz == 3, r, rx, rb, sz == 0 && (rng.next_u64() & 1) != 0);
                    b.push(if sz == 0 { 0x86 } else { 0x87 });
                    b.extend_from_slice(&tail);
                }
                2 => {
                    // CMPXCHG r/m, r (0F B0/B1): 50% force equal to RAX, 50% mismatch
                    let r = rng.choose(SAFE_REGS);
                    let (rx, rb, tail) = encode_rm_operand(rng, r, true, false, false, &mut st);
                    if (rng.next_u64() & 1) == 0 && tail.len() == 1 && (tail[0] >> 6) == 3 {
                        st.gpr[reg::RAX] = st.gpr[rb as usize];
                    }
                    push_rex(&mut b, sz == 3, r, rx, rb, sz == 0 && (rng.next_u64() & 1) != 0);
                    b.extend_from_slice(&[0x0F, if sz == 0 { 0xB0 } else { 0xB1 }]);
                    b.extend_from_slice(&tail);
                }
                _ => {
                    // XADD r/m, r (0F C0/C1), including same-register xadd r, r!
                    let r = rng.choose(SAFE_REGS);
                    let (rx, rb, tail) = if (rng.next_u64() % 4) == 0 {
                        (0, r, vec![modrm(3, r, r)])
                    } else {
                        encode_rm_operand(rng, r, true, false, false, &mut st)
                    };
                    push_rex(&mut b, sz == 3, r, rx, rb, sz == 0 && (rng.next_u64() & 1) != 0);
                    b.extend_from_slice(&[0x0F, if sz == 0 { 0xC0 } else { 0xC1 }]);
                    b.extend_from_slice(&tail);
                }
            }
            wrap_case(family, format!("xchg_rmw_sz{sz}"), b, st, mem, 1, false, false)
        }

        // 15: lock_atomics (F0 prefix on all legal memory RMW ops)
        15 => {
            let sz = choose_size(rng, true);
            let mut b = vec![0xF0];
            if sz == 1 {
                b.push(0x66);
            }
            match rng.next_u64() % 6 {
                0 => {
                    // LOCK ALU mem, reg (ADD/OR/ADC/SBB/AND/SUB/XOR — never CMP=7!)
                    let op_idx = (rng.next_u64() % 7) as u8;
                    let r = rng.choose(SAFE_REGS);
                    let (rx, rb, tail) = encode_rm_operand(rng, r, true, false, true, &mut st);
                    push_rex(&mut b, sz == 3, r, rx, rb, sz == 0 && (rng.next_u64() & 1) != 0);
                    b.push((op_idx << 3) | if sz == 0 { 0 } else { 1 });
                    b.extend_from_slice(&tail);
                }
                1 => {
                    // LOCK INC/DEC/NEG/NOT mem
                    let w = rng.next_u64() % 4;
                    let (op, ext) = match w {
                        0 => (if sz == 0 { 0xFE } else { 0xFF }, 0u8),
                        1 => (if sz == 0 { 0xFE } else { 0xFF }, 1u8),
                        2 => (if sz == 0 { 0xF6 } else { 0xF7 }, 2u8),
                        _ => (if sz == 0 { 0xF6 } else { 0xF7 }, 3u8),
                    };
                    let (rx, rb, tail) = encode_rm_operand(rng, ext, true, false, true, &mut st);
                    push_rex(&mut b, sz == 3, 0, rx, rb, false);
                    b.push(op);
                    b.extend_from_slice(&tail);
                }
                2 => {
                    // LOCK CMPXCHG mem, reg
                    let r = rng.choose(SAFE_REGS);
                    let (rx, rb, tail) = encode_rm_operand(rng, r, true, false, true, &mut st);
                    push_rex(&mut b, sz == 3, r, rx, rb, sz == 0 && (rng.next_u64() & 1) != 0);
                    b.extend_from_slice(&[0x0F, if sz == 0 { 0xB0 } else { 0xB1 }]);
                    b.extend_from_slice(&tail);
                }
                3 => {
                    // LOCK XADD mem, reg
                    let r = rng.choose(SAFE_REGS);
                    let (rx, rb, tail) = encode_rm_operand(rng, r, true, false, true, &mut st);
                    push_rex(&mut b, sz == 3, r, rx, rb, sz == 0 && (rng.next_u64() & 1) != 0);
                    b.extend_from_slice(&[0x0F, if sz == 0 { 0xC0 } else { 0xC1 }]);
                    b.extend_from_slice(&tail);
                }
                4 => {
                    // LOCK XCHG mem, reg
                    let r = rng.choose(SAFE_REGS);
                    let (rx, rb, tail) = encode_rm_operand(rng, r, true, false, true, &mut st);
                    push_rex(&mut b, sz == 3, r, rx, rb, sz == 0 && (rng.next_u64() & 1) != 0);
                    b.push(if sz == 0 { 0x86 } else { 0x87 });
                    b.extend_from_slice(&tail);
                }
                _ => {
                    // LOCK BTS/BTR/BTC mem, imm8 (never BT=4!)
                    let sz_w = if sz == 0 { 2 } else { sz };
                    if sz_w == 1 {
                        b = vec![0xF0, 0x66];
                    } else {
                        b = vec![0xF0];
                    }
                    let ext = 5 + (rng.next_u64() % 3) as u8;
                    let (rx, rb, tail) = encode_rm_operand(rng, ext, true, false, true, &mut st);
                    push_rex(&mut b, sz_w == 3, 0, rx, rb, false);
                    b.extend_from_slice(&[0x0F, 0xBA]);
                    b.extend_from_slice(&tail);
                    b.push((rng.next_u64() % 64) as u8);
                }
            }
            wrap_case(family, format!("lock_sz{sz}"), b, st, mem, 1, false, false)
        }

        // 16: cmovcc_setcc (all 16 CCs, 16/32/64 CMOVcc incl. false 32-bit zero-ext, SETcc)
        16 => {
            let cc = (rng.next_u64() % 16) as u8;
            let mut b = Vec::new();
            if (rng.next_u64() & 1) == 0 {
                let sz = choose_size(rng, false);
                let dst = rng.choose(SAFE_REGS);
                if sz == 1 {
                    b.push(0x66);
                }
                let (rx, rb, tail) = encode_rm_operand(rng, dst, true, false, false, &mut st);
                push_rex(&mut b, sz == 3, dst, rx, rb, false);
                b.extend_from_slice(&[0x0F, 0x40 + cc]);
                b.extend_from_slice(&tail);
            } else {
                let (rx, rb, tail) = encode_rm_operand(rng, 0, true, false, false, &mut st);
                push_rex(&mut b, false, 0, rx, rb, (rng.next_u64() & 1) != 0);
                b.extend_from_slice(&[0x0F, 0x90 + cc]);
                b.extend_from_slice(&tail);
            }
            wrap_case(family, format!("cc{cc}"), b, st, mem, 1, false, false)
        }

        // 17: push_pop_stack (PUSH/POP reg, PUSH RSP, POP RSP, POP [RSP+disp], PUSH imm8/imm32, 16-bit)
        17 => {
            let mut b = Vec::new();
            match rng.next_u64() % 8 {
                0 => {
                    // PUSH r64 (incl. PUSH RSP!)
                    let r = rng.choose(ALL_REGS);
                    push_rex(&mut b, false, 0, 0, r, false);
                    b.push(0x50 | (r & 7));
                }
                1 => {
                    // POP r64 (keep valid RSP if POP RSP by placing valid stack ptr on top of stack)
                    let r = rng.choose(ALL_REGS);
                    push_rex(&mut b, false, 0, 0, r, false);
                    b.push(0x58 | (r & 7));
                }
                2 => {
                    // PUSH imm8 (sign-extended to 64b)
                    b.push(0x6A);
                    b.push(rng.next_u64() as u8);
                }
                3 => {
                    // PUSH imm32 (sign-extended to 64b)
                    b.push(0x68);
                    b.extend_from_slice(&(sample_x86_u64(rng) as u32).to_le_bytes());
                }
                4 => {
                    // PUSH r/m64 (FF /6)
                    let (rx, rb, tail) = encode_rm_operand(rng, 6, true, false, false, &mut st);
                    push_rex(&mut b, false, 0, rx, rb, false);
                    b.push(0xFF);
                    b.extend_from_slice(&tail);
                }
                5 => {
                    // POP [RSP + disp8] (tests post-increment RSP effective address per SDM!)
                    let disp8: i8 = ((rng.next_u64() % 4) as i8) * 8;
                    b.extend_from_slice(&[0x8F, modrm(1, 0, 4), sib(0, 4, 4), disp8 as u8]);
                }
                6 => {
                    // POP r/m64 (8F /0)
                    let (rx, rb, tail) = encode_rm_operand(rng, 0, true, false, true, &mut st);
                    push_rex(&mut b, false, 0, rx, rb, false);
                    b.push(0x8F);
                    b.extend_from_slice(&tail);
                }
                _ => {
                    // 16-bit PUSH/POP (66 50..5F)
                    let r = rng.choose(SAFE_REGS);
                    b.push(0x66);
                    push_rex(&mut b, false, 0, 0, r, false);
                    let base_op = if (rng.next_u64() & 1) == 0 { 0x50 } else { 0x58 };
                    b.push(base_op | (r & 7));
                }
            }
            wrap_case(family, "stack".to_string(), b, st, mem, 1, false, false)
        }

        // 18: signext_bswap (CBW/CWDE/CDQE, CWD/CDQ/CQO, BSWAP 32/64)
        18 => {
            let mut b = Vec::new();
            match rng.next_u64() % 3 {
                0 => {
                    // CBW / CWDE / CDQE (98)
                    match rng.next_u64() % 3 {
                        0 => b.extend_from_slice(&[0x66, 0x98]),
                        1 => b.push(0x98),
                        _ => b.extend_from_slice(&[0x48, 0x98]),
                    }
                }
                1 => {
                    // CWD / CDQ / CQO (99)
                    match rng.next_u64() % 3 {
                        0 => b.extend_from_slice(&[0x66, 0x99]),
                        1 => b.push(0x99),
                        _ => b.extend_from_slice(&[0x48, 0x99]),
                    }
                }
                _ => {
                    // BSWAP r32 / r64 (0F C8..CF)
                    let r = rng.choose(SAFE_REGS);
                    let is64 = (rng.next_u64() & 1) != 0;
                    push_rex(&mut b, is64, 0, 0, r, false);
                    b.extend_from_slice(&[0x0F, 0xC8 | (r & 7)]);
                }
            }
            wrap_case(family, "signext_bswap".to_string(), b, st, mem, 1, false, false)
        }

        // 19: ctrl_flow (JMP rel8/32, Jcc rel8/32 all 16 CCs, CALL rel32, CALL/JMP ind, RET, RET imm16)
        19 => {
            let mut b = Vec::new();
            let target = X86_CODE_BASE + 0x100;
            match rng.next_u64() % 7 {
                0 => {
                    // JMP rel8
                    let disp = ((rng.next_u64() % 64) + 2) as u8;
                    b.extend_from_slice(&[0xEB, disp]);
                }
                1 => {
                    // JMP rel32
                    let disp = ((rng.next_u64() % 256) as i32) + 8;
                    b.push(0xE9);
                    b.extend_from_slice(&disp.to_le_bytes());
                }
                2 => {
                    // Jcc rel8
                    let cc = (rng.next_u64() % 16) as u8;
                    b.extend_from_slice(&[0x70 + cc, 0x20]);
                }
                3 => {
                    // Jcc rel32
                    let cc = (rng.next_u64() % 16) as u8;
                    b.extend_from_slice(&[0x0F, 0x80 + cc]);
                    b.extend_from_slice(&0x40i32.to_le_bytes());
                }
                4 => {
                    // CALL rel32
                    b.push(0xE8);
                    b.extend_from_slice(&0x30i32.to_le_bytes());
                }
                5 => {
                    // Indirect JMP / CALL via register
                    let r = rng.choose(&[0u8, 1, 2, 8, 9, 10]);
                    st.gpr[r as usize] = target;
                    let is_call = (rng.next_u64() & 1) != 0;
                    push_rex(&mut b, false, 0, 0, r, false);
                    b.extend_from_slice(&[0xFF, modrm(3, if is_call { 2 } else { 4 }, r)]);
                }
                _ => {
                    // RET / RET imm16 (write valid return target onto stack top)
                    let mut mem = mem;
                    mem.push((X86_STACK_TOP, target.to_le_bytes().to_vec()));
                    if (rng.next_u64() & 1) == 0 {
                        b.push(0xC3);
                    } else {
                        let imm16 = ((rng.next_u64() % 4) as u16) * 8;
                        b.push(0xC2);
                        b.extend_from_slice(&imm16.to_le_bytes());
                    }
                    return wrap_case(family, "ret".to_string(), b, st, mem, 1, false, false);
                }
            }
            wrap_case(family, "ctrl".to_string(), b, st, mem, 1, false, false)
        }

        // 20: string_ops (MOVS/STOS/SCAS/CMPS bare and REP/REPE/REPNE, RCX=0,1,2,4, DF=0/1)
        20 => {
            let sz = choose_size(rng, true);
            let op_kind = rng.next_u64() % 4; // 0=MOVS, 1=STOS, 2=SCAS, 3=CMPS
            let rep_mode = rng.next_u64() % 3; // 0=none, 1=F3(REP/REPE), 2=F2(REPNE)
            let count = rng.choose(&[0u64, 1, 2, 3, 4]);
            st.gpr[reg::RCX] = count;
            // Place RSI/RDI mid-buffer so both DF=0 and DF=1 stay inside mapped DATA_BASE.
            st.gpr[reg::RSI] = X86_DATA_BASE + 0x200;
            st.gpr[reg::RDI] = X86_DATA_BASE + 0x300;
            let mut b = Vec::new();
            // For MOVS/STOS, F2/F3 behave as REP; for SCAS/CMPS, F3=REPE and F2=REPNE.
            if rep_mode == 1 {
                b.push(0xF3);
            } else if rep_mode == 2 && op_kind >= 2 {
                b.push(0xF2);
            }
            if sz == 1 {
                b.push(0x66);
            }
            if sz == 3 {
                b.push(0x48);
            }
            let base = match op_kind {
                0 => 0xA4,
                1 => 0xAA,
                2 => 0xAE,
                _ => 0xA6,
            };
            b.push(base | if sz == 0 { 0 } else { 1 });
            // Note: Lean models REP string ops one iteration per step, while Sail/Unicorn
            // execute all RCX iterations in one step (or exit after RCX steps). To compare
            // single-step equivalence cleanly, test count<=1 in single-step mode and count>1 with
            // exit_rip = X86_CODE_BASE + b.len()!
            let next_rip = X86_CODE_BASE + b.len() as u64;
            let mut c = wrap_case(
                family,
                format!("str_op{op_kind}_rep{rep_mode}_sz{sz}_rcx{count}"),
                b,
                st,
                mem,
                if rep_mode == 0 { 1 } else { (count as usize).max(1) + 1 },
                false,
                false,
            );
            c.input.exit_rip = next_rip;
            c
        }

        // 21: sys_misc_mxcsr (NOPs, PAUSE, ENDBR, CLD/STD, fences, STMXCSR, LDMXCSR)
        21 => {
            let mut b = Vec::new();
            let mut allow_gp = false;
            match rng.next_u64() % 9 {
                0 => b.push(0x90),
                1 => b.extend_from_slice(&[0x0F, 0x1F, 0x44, 0x00, 0x00]), // 5-byte NOP
                2 => b.extend_from_slice(&[0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00]),
                3 => b.extend_from_slice(&[0xF3, 0x90]), // PAUSE
                4 => b.extend_from_slice(&[0xF3, 0x0F, 0x1E, 0xFA]), // ENDBR64
                5 => b.push(if (rng.next_u64() & 1) == 0 { 0xFC } else { 0xFD }), // CLD/STD
                6 => {
                    let ext = rng.choose(&[5u8, 6, 7]);
                    b.extend_from_slice(&[0x0F, 0xAE, modrm(3, ext, 0)]); // LFENCE/MFENCE/SFENCE
                }
                7 => {
                    // STMXCSR [rbx]
                    b.extend_from_slice(&[0x0F, 0xAE, modrm(0, 3, reg::RBX as u8)]);
                }
                _ => {
                    // LDMXCSR [rbx]: valid rounding mode + sticky flags, or reserved-bit #GP
                    let mut mem = mem;
                    let mx_val = if (rng.next_u64() % 4) == 0 {
                        allow_gp = true;
                        0x0001_1f80u32 // reserved bit 16 => #GP
                    } else {
                        let rm = ((rng.next_u64() % 4) as u32) << 13;
                        let flags = (rng.next_u64() as u32) & 0x3f;
                        MXCSR_DEFAULT | rm | flags
                    };
                    mem.push((st.gpr[reg::RBX], mx_val.to_le_bytes().to_vec()));
                    b.extend_from_slice(&[0x0F, 0xAE, modrm(0, 2, reg::RBX as u8)]);
                    return wrap_case(family, "ldmxcsr".to_string(), b, st, mem, 1, allow_gp, false);
                }
            }
            wrap_case(family, "sys_misc".to_string(), b, st, mem, 1, allow_gp, false)
        }

        // 22: prefix_sib_stress (stacked/redundant prefixes, legacy-after-REX, 0x67 addr32, FS:, 15B cap)
        22 => {
            let mut b = Vec::new();
            match rng.next_u64() % 7 {
                0 => {
                    // Double 66 + REX.W (REX.W overrides 66)
                    b.extend_from_slice(&[0x66, 0x66, 0x48, 0x01, modrm(3, 1, 0)]);
                }
                1 => {
                    // Redundant REX bytes: last REX wins! (48 40 01 C8 => 32-bit ADD eax, ecx!)
                    b.extend_from_slice(&[0x48, 0x40, 0x01, modrm(3, 1, 0)]);
                }
                2 => {
                    // Legacy prefix AFTER REX invalidates earlier REX (48 66 01 C8 => 16-bit ADD ax, cx!)
                    b.extend_from_slice(&[0x48, 0x66, 0x01, modrm(3, 1, 0)]);
                }
                3 => {
                    // 0x67 32-bit address truncation: high 32 bits of RBX ignored!
                    st.gpr[reg::RBX] = 0xdead_beef_0000_0000 | (X86_DATA_BASE + 0x100);
                    b.extend_from_slice(&[0x67, 0x48, 0x8B, modrm(0, 0, reg::RBX as u8)]);
                }
                4 => {
                    // 0x64 FS: TLS load/store
                    let is_store = (rng.next_u64() & 1) != 0;
                    let off = ((rng.next_u64() % 8) as u32) * 8;
                    b.extend_from_slice(&[0x64, 0x48, if is_store { 0x89 } else { 0x8B }, modrm(0, 0, 4), sib(0, 4, 5)]);
                    b.extend_from_slice(&off.to_le_bytes());
                }
                5 => {
                    // Null segment prefix (2E/3E/26/36) in 64-bit mode is ignored
                    let seg = rng.choose(&[0x2Eu8, 0x3E, 0x26, 0x36]);
                    b.extend_from_slice(&[seg, 0x48, 0x8B, modrm(0, 0, reg::RBX as u8)]);
                }
                _ => {
                    // Exact 15-byte valid instruction (12x 0x66 + REX.W + ADD r64, r64 = 15 bytes!)
                    for _ in 0..12 {
                        b.push(0x66);
                    }
                    b.extend_from_slice(&[0x48, 0x01, modrm(3, 1, 0)]);
                }
            }
            wrap_case(family, "prefix_stress".to_string(), b, st, mem, 1, false, false)
        }

        // 23: modrm_sib_matrix (exhaustive ModR/M + SIB edge cases: RIP-rel, r12/r13, index=100)
        23 => {
            let mut b = Vec::new();
            let dst = rng.choose(SAFE_REGS);
            match rng.next_u64() % 5 {
                0 => {
                    // RIP-relative load from code page (mod=00, rm=101, REX.B=0 or 1)
                    let rb = if (rng.next_u64() & 1) == 0 { 5 } else { 13 };
                    push_rex(&mut b, true, dst, 0, rb, false);
                    b.push(0x8B);
                    b.push(modrm(0, dst, 5));
                    b.extend_from_slice(&0i32.to_le_bytes());
                }
                1 => {
                    // SIB with index=100, REX.X=1 (R12 IS used as index!)
                    st.gpr[reg::R12] = 2;
                    push_rex(&mut b, true, dst, 12, reg::RBX as u8, false);
                    b.push(0x8B);
                    b.push(modrm(0, dst, 4));
                    b.push(sib(3, 4, reg::RBX as u8)); // [rbx + r12*8]
                }
                2 => {
                    // SIB with index=100, REX.X=0 (no index — RSP is NOT added!)
                    push_rex(&mut b, true, dst, 0, reg::RBX as u8, false);
                    b.push(0x8B);
                    b.push(modrm(0, dst, 4));
                    b.push(sib(3, 4, reg::RBX as u8)); // [rbx]
                }
                3 => {
                    // [r12 + disp8] (requires SIB because low 3 bits of r12 == 4)
                    push_rex(&mut b, true, dst, 0, 12, false);
                    b.push(0x8B);
                    b.push(modrm(1, dst, 4));
                    b.push(sib(0, 4, 4));
                    b.push(0x10);
                }
                _ => {
                    // [r13 + disp8] (requires mod=01 because mod=00 rm=5 is RIP-rel!)
                    push_rex(&mut b, true, dst, 0, 13, false);
                    b.push(0x8B);
                    b.push(modrm(1, dst, 5));
                    b.push(0x18);
                }
            }
            wrap_case(family, "modrm_sib".to_string(), b, st, mem, 1, false, false)
        }

        // 24: sse_mov128 (MOVUPS/UPD/APS/APD/DQU/DQA aligned & unaligned #GP!)
        24 => {
            let which = rng.next_u64() % 6;
            let is_store = (rng.next_u64() & 1) != 0;
            let aligned_req = matches!(which, 2 | 3 | 5);
            let test_unaligned_gp = aligned_req && (rng.next_u64() % 4) == 0;
            let (pfx, op_load, op_store) = match which {
                0 => (None, 0x10u8, 0x11u8),        // MOVUPS
                1 => (Some(0x66u8), 0x10, 0x11),    // MOVUPD
                2 => (None, 0x28, 0x29),            // MOVAPS
                3 => (Some(0x66), 0x28, 0x29),      // MOVAPD
                4 => (Some(0xF3), 0x6F, 0x7F),      // MOVDQU
                _ => (Some(0x66), 0x6F, 0x7F),      // MOVDQA
            };
            let xmm = (rng.next_u64() % 16) as u8;
            let mut b = Vec::new();
            if let Some(p) = pfx {
                b.push(p);
            }
            let (rx, rb, tail) = if test_unaligned_gp {
                // Deliberately unaligned [rbx + 1] => #GP!
                (0, reg::RBX as u8, vec![modrm(1, xmm, reg::RBX as u8), 1])
            } else {
                encode_rm_operand(rng, xmm, true, aligned_req, false, &mut st)
            };
            push_rex(&mut b, false, xmm, rx, rb, false);
            b.extend_from_slice(&[0x0F, if is_store { op_store } else { op_load }]);
            b.extend_from_slice(&tail);
            wrap_case(family, format!("sse_mov128_{which}"), b, st, mem, 1, test_unaligned_gp, false)
        }

        // 25: sse_mov_scalar_gp (MOVSS/MOVSD reg & mem, MOVQ xmm, MOVD/MOVQ GP<->XMM)
        25 => {
            let mut b = Vec::new();
            let xmm = (rng.next_u64() % 16) as u8;
            match rng.next_u64() % 5 {
                0 | 1 => {
                    // MOVSS (F3 0F 10/11) or MOVSD (F2 0F 10/11)
                    let is_sd = (rng.next_u64() & 1) != 0;
                    let is_store = (rng.next_u64() & 1) != 0;
                    b.push(if is_sd { 0xF2 } else { 0xF3 });
                    let (rx, rb, tail) = encode_rm_operand(rng, xmm, true, false, false, &mut st);
                    push_rex(&mut b, false, xmm, rx, rb, false);
                    b.extend_from_slice(&[0x0F, if is_store { 0x11 } else { 0x10 }]);
                    b.extend_from_slice(&tail);
                }
                2 => {
                    // MOVQ xmm, xmm/m64 (F3 0F 7E)
                    b.push(0xF3);
                    let (rx, rb, tail) = encode_rm_operand(rng, xmm, true, false, false, &mut st);
                    push_rex(&mut b, false, xmm, rx, rb, false);
                    b.extend_from_slice(&[0x0F, 0x7E]);
                    b.extend_from_slice(&tail);
                }
                3 => {
                    // MOVQ xmm/m64, xmm (66 0F D6)
                    b.push(0x66);
                    let (rx, rb, tail) = encode_rm_operand(rng, xmm, true, false, false, &mut st);
                    push_rex(&mut b, false, xmm, rx, rb, false);
                    b.extend_from_slice(&[0x0F, 0xD6]);
                    b.extend_from_slice(&tail);
                }
                _ => {
                    // MOVD/MOVQ GP <-> XMM (66 0F 6E / 66 0F 7E with REX.W=0/1)
                    let is64 = (rng.next_u64() & 1) != 0;
                    let to_gp = (rng.next_u64() & 1) != 0;
                    b.push(0x66);
                    let (rx, rb, tail) = encode_rm_operand(rng, xmm, true, false, false, &mut st);
                    push_rex(&mut b, is64, xmm, rx, rb, false);
                    b.extend_from_slice(&[0x0F, if to_gp { 0x7E } else { 0x6E }]);
                    b.extend_from_slice(&tail);
                }
            }
            wrap_case(family, "sse_mov_scalar_gp".to_string(), b, st, mem, 1, false, false)
        }

        // 26: sse_bitwise (ANDPS/ORPS/XORPS/ANDNPS, *PD, PAND/POR/PXOR/PANDN)
        26 => {
            const OPS: &[(Option<u8>, u8)] = &[
                (None, 0x54),        // ANDPS
                (None, 0x55),        // ANDNPS
                (None, 0x56),        // ORPS
                (None, 0x57),        // XORPS
                (Some(0x66), 0x54),  // ANDPD
                (Some(0x66), 0x55),  // ANDNPD
                (Some(0x66), 0x56),  // ORPD
                (Some(0x66), 0x57),  // XORPD
                (Some(0x66), 0xDB),  // PAND
                (Some(0x66), 0xDF),  // PANDN
                (Some(0x66), 0xEB),  // POR
                (Some(0x66), 0xEF),  // PXOR
            ];
            let (pfx, op) = rng.choose(OPS);
            let xmm = (rng.next_u64() % 16) as u8;
            let test_unaligned = (rng.next_u64() % 8) == 0;
            let mut b = Vec::new();
            if let Some(p) = pfx {
                b.push(p);
            }
            let (rx, rb, tail) = if test_unaligned {
                (0, reg::RBX as u8, vec![modrm(1, xmm, reg::RBX as u8), 4])
            } else {
                encode_rm_operand(rng, xmm, true, true, false, &mut st)
            };
            push_rex(&mut b, false, xmm, rx, rb, false);
            b.extend_from_slice(&[0x0F, op]);
            b.extend_from_slice(&tail);
            wrap_case(family, format!("sse_bit_{op:02x}"), b, st, mem, 1, test_unaligned, false)
        }

        // 27: sse_packed_arith (PADD/PSUB B/W/D/Q, PCMPEQ/PCMPGT B/W/D, PMINUB/PMAXUB/PAVGB)
        27 => {
            const OPS: &[u8] = &[
                0xFC, 0xFD, 0xFE, 0xD4, // PADDB/W/D/Q
                0xF8, 0xF9, 0xFA, 0xFB, // PSUBB/W/D/Q
                0x74, 0x75, 0x76,       // PCMPEQB/W/D
                0x64, 0x65, 0x66,       // PCMPGTB/W/D
                0xDA, 0xDE, 0xE0,       // PMINUB, PMAXUB, PAVGB
            ];
            let op = rng.choose(OPS);
            let xmm = (rng.next_u64() % 16) as u8;
            let mut b = vec![0x66];
            let (rx, rb, tail) = encode_rm_operand(rng, xmm, true, true, false, &mut st);
            push_rex(&mut b, false, xmm, rx, rb, false);
            b.extend_from_slice(&[0x0F, op]);
            b.extend_from_slice(&tail);
            wrap_case(family, format!("sse_parith_{op:02x}"), b, st, mem, 1, false, false)
        }

        // 28: sse_unpack_shuffle (PUNPCKL/H BW/WD/DQ/QDQ, PSHUFD/LW/HW)
        28 => {
            let xmm = (rng.next_u64() % 16) as u8;
            let mut b = Vec::new();
            if (rng.next_u64() & 1) == 0 {
                const OPS: &[u8] = &[0x60, 0x61, 0x62, 0x6C, 0x68, 0x69, 0x6A, 0x6D];
                let op = rng.choose(OPS);
                b.push(0x66);
                let (rx, rb, tail) = encode_rm_operand(rng, xmm, true, true, false, &mut st);
                push_rex(&mut b, false, xmm, rx, rb, false);
                b.extend_from_slice(&[0x0F, op]);
                b.extend_from_slice(&tail);
            } else {
                let pfx = rng.choose(&[0x66u8, 0xF2, 0xF3]); // PSHUFD, PSHUFLW, PSHUFHW
                b.push(pfx);
                let (rx, rb, tail) = encode_rm_operand(rng, xmm, true, true, false, &mut st);
                push_rex(&mut b, false, xmm, rx, rb, false);
                b.extend_from_slice(&[0x0F, 0x70]);
                b.extend_from_slice(&tail);
                b.push(rng.next_u64() as u8);
            }
            wrap_case(family, "sse_unpack_shuf".to_string(), b, st, mem, 1, false, false)
        }

        // 29: sse_shifts (PSLL/PSRL/PSRA W/D/Q imm8 & xmm/m128, PSLLDQ/PSRLDQ)
        29 => {
            let xmm = (rng.next_u64() % 16) as u8;
            let mut b = vec![0x66];
            if (rng.next_u64() & 1) == 0 {
                // Immediate form: 66 0F 71/72/73 /ext xmm, imm8
                const IMM_OPS: &[(u8, u8)] = &[
                    (0x71, 2), (0x71, 4), (0x71, 6), // PSRLW, PSRAW, PSLLW
                    (0x72, 2), (0x72, 4), (0x72, 6), // PSRLD, PSRAD, PSLLD
                    (0x73, 2), (0x73, 3), (0x73, 6), (0x73, 7), // PSRLQ, PSRLDQ, PSLLQ, PSLLDQ
                ];
                let (op, ext) = rng.choose(IMM_OPS);
                push_rex(&mut b, false, 0, 0, xmm, false);
                b.extend_from_slice(&[0x0F, op, modrm(3, ext, xmm), rng.choose(SHIFT_COUNTS)]);
            } else {
                // XMM/m128 count form (incl. counts >= 64 and huge 64-bit counts!)
                const REG_OPS: &[u8] = &[0xD1, 0xD2, 0xD3, 0xE1, 0xE2, 0xF1, 0xF2, 0xF3];
                let op = rng.choose(REG_OPS);
                let src = (rng.next_u64() % 16) as u8;
                let cnt: u64 = match rng.next_u64() % 4 {
                    0 => rng.choose(SHIFT_COUNTS) as u64,
                    1 => 0x0000_0001_0000_0001, // tests that upper 32 bits of count[63:0] are NOT ignored!
                    2 => 0x100,
                    _ => sample_x86_u64(rng),
                };
                st.xmm[src as usize] = (st.xmm[src as usize] & !0xffff_ffff_ffff_ffffu128) | (cnt as u128);
                push_rex(&mut b, false, xmm, 0, src, false);
                b.extend_from_slice(&[0x0F, op, modrm(3, xmm, src)]);
            }
            wrap_case(family, "sse_shifts".to_string(), b, st, mem, 1, false, false)
        }

        // 30: sse_extract_insert_mask (PEXTRW, PINSRW reg & m16, PMOVMSKB)
        30 => {
            let mut b = vec![0x66];
            match rng.next_u64() % 3 {
                0 => {
                    // PEXTRW r32/r64, xmm, imm8 (66 0F C5 /r ib)
                    let dst = rng.choose(SAFE_REGS);
                    let src = (rng.next_u64() % 16) as u8;
                    let w = (rng.next_u64() & 1) != 0;
                    push_rex(&mut b, w, dst, 0, src, false);
                    b.extend_from_slice(&[0x0F, 0xC5, modrm(3, dst, src), rng.next_u64() as u8]);
                }
                1 => {
                    // PINSRW xmm, r32/m16, imm8 (66 0F C4 /r ib)
                    let dst = (rng.next_u64() % 16) as u8;
                    let (rx, rb, tail) = encode_rm_operand(rng, dst, true, false, false, &mut st);
                    push_rex(&mut b, (rng.next_u64() & 1) != 0, dst, rx, rb, false);
                    b.extend_from_slice(&[0x0F, 0xC4]);
                    b.extend_from_slice(&tail);
                    b.push(rng.next_u64() as u8);
                }
                _ => {
                    // PMOVMSKB r32/r64, xmm (66 0F D7 /r)
                    let dst = rng.choose(SAFE_REGS);
                    let src = (rng.next_u64() % 16) as u8;
                    push_rex(&mut b, (rng.next_u64() & 1) != 0, dst, 0, src, false);
                    b.extend_from_slice(&[0x0F, 0xD7, modrm(3, dst, src)]);
                }
            }
            wrap_case(family, "sse_ext_ins_msk".to_string(), b, st, mem, 1, false, false)
        }

        // 31: sse_fp_binop_f32 (ADDSS/SUBSS/MULSS/DIVSS across all 4 rounding modes & FP32_EDGES)
        31 => {
            let op = rng.choose(&[0x58u8, 0x5C, 0x59, 0x5E]);
            let dst = (rng.next_u64() % 16) as u8;
            let mut b = vec![0xF3];
            let (rx, rb, tail) = encode_rm_operand(rng, dst, true, false, false, &mut st);
            push_rex(&mut b, false, dst, rx, rb, false);
            b.extend_from_slice(&[0x0F, op]);
            b.extend_from_slice(&tail);
            wrap_case(family, format!("fp32_bin_{op:02x}"), b, st, mem, 1, false, false)
        }

        // 32: sse_fp_binop_f64 (ADDSD/SUBSD/MULSD/DIVSD across all 4 rounding modes & FP64_EDGES)
        32 => {
            let op = rng.choose(&[0x58u8, 0x5C, 0x59, 0x5E]);
            let dst = (rng.next_u64() % 16) as u8;
            let mut b = vec![0xF2];
            let (rx, rb, tail) = encode_rm_operand(rng, dst, true, false, false, &mut st);
            push_rex(&mut b, false, dst, rx, rb, false);
            b.extend_from_slice(&[0x0F, op]);
            b.extend_from_slice(&tail);
            wrap_case(family, format!("fp64_bin_{op:02x}"), b, st, mem, 1, false, false)
        }

        // 33: sse_fp_minmax_sqrt (MINSS/MAXSS/MINSD/MAXSD/SQRTSS/SQRTSD)
        33 => {
            let is_sd = (rng.next_u64() & 1) != 0;
            let op = rng.choose(&[0x5Du8, 0x5F, 0x51]); // MIN, MAX, SQRT
            let dst = (rng.next_u64() % 16) as u8;
            let mut b = vec![if is_sd { 0xF2 } else { 0xF3 }];
            let (rx, rb, tail) = encode_rm_operand(rng, dst, true, false, false, &mut st);
            push_rex(&mut b, false, dst, rx, rb, false);
            b.extend_from_slice(&[0x0F, op]);
            b.extend_from_slice(&tail);
            wrap_case(family, format!("fp_mmsq_{op:02x}_sd{is_sd}"), b, st, mem, 1, false, false)
        }

        // 34: sse_fp_cmp (UCOMISS/COMISS/UCOMISD/COMISD)
        34 => {
            let is_sd = (rng.next_u64() & 1) != 0;
            let op = if (rng.next_u64() & 1) == 0 { 0x2Eu8 } else { 0x2Fu8 };
            let dst = (rng.next_u64() % 16) as u8;
            let mut b = Vec::new();
            if is_sd {
                b.push(0x66);
            }
            let (rx, rb, tail) = encode_rm_operand(rng, dst, true, false, false, &mut st);
            push_rex(&mut b, false, dst, rx, rb, false);
            b.extend_from_slice(&[0x0F, op]);
            b.extend_from_slice(&tail);
            wrap_case(family, format!("fp_cmp_{op:02x}_sd{is_sd}"), b, st, mem, 1, false, false)
        }

        // 35: sse_fp_cvt_int (CVTSI2SS/SD, CVTTSS2SI/SD, CVTSS2SI/SD 32 & 64-bit)
        35 => {
            let is_sd = (rng.next_u64() & 1) != 0;
            let is64 = (rng.next_u64() & 1) != 0;
            let op = rng.choose(&[0x2Au8, 0x2C, 0x2D]);
            let dst = if op == 0x2A {
                (rng.next_u64() % 16) as u8
            } else {
                rng.choose(SAFE_REGS)
            };
            let mut b = vec![if is_sd { 0xF2 } else { 0xF3 }];
            let (rx, rb, tail) = encode_rm_operand(rng, dst, true, false, false, &mut st);
            push_rex(&mut b, is64, dst, rx, rb, false);
            b.extend_from_slice(&[0x0F, op]);
            b.extend_from_slice(&tail);
            wrap_case(family, format!("fp_cvti_{op:02x}_sd{is_sd}_w{is64}"), b, st, mem, 1, false, false)
        }

        // 36: sse_fp_cvt_width (CVTSS2SD F3 0F 5A, CVTSD2SS F2 0F 5A)
        36 => {
            let sd2ss = (rng.next_u64() & 1) != 0;
            let dst = (rng.next_u64() % 16) as u8;
            let mut b = vec![if sd2ss { 0xF2 } else { 0xF3 }];
            let (rx, rb, tail) = encode_rm_operand(rng, dst, true, false, false, &mut st);
            push_rex(&mut b, false, dst, rx, rb, false);
            b.extend_from_slice(&[0x0F, 0x5A]);
            b.extend_from_slice(&tail);
            wrap_case(family, format!("fp_cvtw_sd2ss{sd2ss}"), b, st, mem, 1, false, false)
        }

        // 37: fault_probes (deliberate #PF, #GP, #DE, #UD)
        37 => {
            let mut b = Vec::new();
            let mut allow_gp = false;
            match rng.next_u64() % 5 {
                0 => {
                    // #PF unmapped read from 0x1000
                    st.gpr[reg::RAX] = 0x1000;
                    b.extend_from_slice(&[0x48, 0x8B, modrm(0, 1, 0)]);
                }
                1 => {
                    // #PF write to RX code page
                    st.gpr[reg::RAX] = X86_CODE_BASE + 0x100;
                    b.extend_from_slice(&[0x48, 0x89, modrm(0, 1, 0)]);
                }
                2 => {
                    // #GP unaligned MOVDQA
                    allow_gp = true;
                    b.extend_from_slice(&[0x66, 0x0F, 0x6F, modrm(1, 0, reg::RBX as u8), 3]);
                }
                3 => {
                    // #DE div by zero
                    st.gpr[reg::RCX] = 0;
                    b.extend_from_slice(&[0x48, 0xF7, modrm(3, 6, reg::RCX as u8)]);
                }
                _ => {
                    // #UD (UD2)
                    b.extend_from_slice(&[0x0F, 0x0B]);
                }
            }
            wrap_case(family, "fault_probe".to_string(), b, st, mem, 1, allow_gp, false)
        }

        // 38: decode_boundary_random (random 1..16B, illegal LOCK, 16B overlong, mutated valid)
        38 => {
            let mut b = Vec::new();
            match rng.next_u64() % 6 {
                0 => {
                    // Pure random 1..15 bytes
                    let len = 1 + (rng.next_u64() % 15) as usize;
                    for _ in 0..len {
                        b.push(rng.next_u64() as u8);
                    }
                }
                1 => {
                    // 0F + random 1..14 bytes (probes 2-byte SSE/GP decode boundary)
                    if (rng.next_u64() & 1) != 0 {
                        b.push(rng.choose(&[0x66u8, 0xF2, 0xF3]));
                    }
                    b.push(0x0F);
                    let len = 1 + (rng.next_u64() % 10) as usize;
                    for _ in 0..len {
                        b.push(rng.next_u64() as u8);
                    }
                }
                2 => {
                    // 16-byte overlong instruction (must fail closed in Lean & #GP in Sail!)
                    for _ in 0..13 {
                        b.push(0x66);
                    }
                    b.extend_from_slice(&[0x48, 0x01, modrm(3, 1, 0)]);
                }
                3 => {
                    // Illegal LOCK forms (LOCK ADD reg,reg; LOCK BT mem; LOCK MOV; LOCK PXOR)
                    match rng.next_u64() % 4 {
                        0 => b.extend_from_slice(&[0xF0, 0x48, 0x01, modrm(3, 1, 0)]),
                        1 => b.extend_from_slice(&[0xF0, 0x0F, 0xA3, modrm(0, 1, reg::RBX as u8)]),
                        2 => b.extend_from_slice(&[0xF0, 0x48, 0x89, modrm(0, 1, reg::RBX as u8)]),
                        _ => b.extend_from_slice(&[0xF0, 0x66, 0x0F, 0xEF, modrm(0, 0, reg::RBX as u8)]),
                    }
                }
                4 => {
                    // Ambiguous segment override (FS followed by CS) or 66-prefixed near JMP/BSWAP
                    match rng.next_u64() % 3 {
                        0 => b.extend_from_slice(&[0x64, 0x2E, 0x48, 0x8B, modrm(0, 0, reg::RBX as u8)]),
                        1 => b.extend_from_slice(&[0x66, 0xEB, 0x04]),
                        _ => b.extend_from_slice(&[0x66, 0x0F, 0xC8]),
                    }
                }
                _ => {
                    // Non-66 MMX opcodes (must return Unmodeled, never misdecode as SSE2!)
                    let op = rng.choose(&[0x6Eu8, 0x7E, 0xC4, 0xC5, 0xD4, 0xD7, 0xDB, 0xEF, 0xFC]);
                    b.extend_from_slice(&[0x0F, op, modrm(3, 0, 1), 0x00]);
                }
            }
            wrap_case(family, "decode_boundary".to_string(), b, st, mem, 1, true, false)
        }

        // 39: multi_step_blocks (4..10 instruction lockstep blocks chaining GP + flags + stack + SSE)
        _ => {
            let n_insns = 4 + (rng.next_u64() % 7) as usize;
            let mut b = Vec::new();
            // Track whether `OF` is architecturally defined (shifts with `count > 1` leave `OF`
            // undefined, so `CMOVcc` conditions reading `OF` (`o/no/l/ge/le/g`) must not follow
            // them without an intervening flag-defining op).
            let mut of_defined = true;
            for _ in 0..n_insns {
                match rng.next_u64() % 8 {
                    0 => {
                        // ADD/SUB/XOR r64, r64
                        let op = rng.choose(&[0x01u8, 0x29, 0x31]);
                        let s = rng.choose(&[0u8, 1, 2, 8, 9, 10]);
                        let d = rng.choose(&[0u8, 1, 2, 8, 9, 10]);
                        push_rex(&mut b, true, s, 0, d, false);
                        b.extend_from_slice(&[op, modrm(3, s, d)]);
                        of_defined = true;
                    }
                    1 => {
                        // 32-bit ADD/SUB (tests zero-extension feeding later 64-bit op)
                        let op = rng.choose(&[0x01u8, 0x29, 0x89]);
                        let s = rng.choose(&[0u8, 1, 2, 8, 9, 10]);
                        let d = rng.choose(&[0u8, 1, 2, 8, 9, 10]);
                        push_rex(&mut b, false, s, 0, d, false);
                        b.extend_from_slice(&[op, modrm(3, s, d)]);
                        if op != 0x89 {
                            of_defined = true;
                        }
                    }
                    2 => {
                        // SHL/SHR/SAR r64, imm8
                        let ext = rng.choose(&[4u8, 5, 7]);
                        let d = rng.choose(&[0u8, 1, 2, 8, 9, 10]);
                        let cnt = (rng.next_u64() % 64) as u8;
                        push_rex(&mut b, true, 0, 0, d, false);
                        b.extend_from_slice(&[0xC1, modrm(3, ext, d), cnt]);
                        if cnt > 1 {
                            of_defined = false;
                        }
                    }
                    3 => {
                        // CMOVcc r64, r64 (consumes flags from previous insn!)
                        let cc = if of_defined {
                            (rng.next_u64() % 16) as u8
                        } else {
                            // Avoid OF-dependent cc (0,1,12,13,14,15); CF/ZF/SF/PF are defined!
                            2 + (rng.next_u64() % 10) as u8
                        };
                        let d = rng.choose(&[0u8, 1, 2, 8, 9, 10]);
                        let s = rng.choose(&[0u8, 1, 2, 8, 9, 10]);
                        push_rex(&mut b, true, d, 0, s, false);
                        b.extend_from_slice(&[0x0F, 0x40 + cc, modrm(3, d, s)]);
                    }
                    4 => {
                        // ADC/SBB r64, r64 (consumes CF!)
                        let op = if (rng.next_u64() & 1) == 0 { 0x11 } else { 0x19 };
                        let s = rng.choose(&[0u8, 1, 2, 8, 9, 10]);
                        let d = rng.choose(&[0u8, 1, 2, 8, 9, 10]);
                        push_rex(&mut b, true, s, 0, d, false);
                        b.extend_from_slice(&[op, modrm(3, s, d)]);
                        of_defined = true;
                    }
                    5 => {
                        // Store/load [rbx + off]
                        let r = rng.choose(&[0u8, 1, 2, 8, 9, 10]);
                        let off = ((rng.next_u64() % 8) as u8) * 8;
                        let op = if (rng.next_u64() & 1) == 0 { 0x89 } else { 0x8B };
                        push_rex(&mut b, true, r, 0, reg::RBX as u8, false);
                        b.extend_from_slice(&[op, modrm(1, r, reg::RBX as u8), off]);
                    }
                    6 => {
                        // PUSH + POP pair (keeps stack balanced)
                        let r1 = rng.choose(&[0u8, 1, 2, 8, 9]);
                        let r2 = rng.choose(&[0u8, 1, 2, 8, 9]);
                        push_rex(&mut b, false, 0, 0, r1, false);
                        b.push(0x50 | (r1 & 7));
                        push_rex(&mut b, false, 0, 0, r2, false);
                        b.push(0x58 | (r2 & 7));
                    }
                    _ => {
                        // SSE PADDD/PXOR xmm, xmm
                        let op = if (rng.next_u64() & 1) == 0 { 0xFE } else { 0xEF };
                        let d = (rng.next_u64() % 8) as u8;
                        let s = (rng.next_u64() % 8) as u8;
                        b.extend_from_slice(&[0x66, 0x0F, op, modrm(3, d, s)]);
                    }
                }
            }
            let exit_rip = X86_CODE_BASE + b.len() as u64;
            let mut c = wrap_case(family, format!("block_{n_insns}"), b, st, mem, n_insns * 2, false, true);
            c.input.exit_rip = exit_rip;
            c
        }
    }
}
