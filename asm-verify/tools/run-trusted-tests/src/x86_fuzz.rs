// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Deterministic seeded 3-way x86-64 differential fuzzer (`LeanX86Oracle` vs `NativeX86Oracle`
//! [real x86-64 silicon] vs `UnicornX86Oracle`) (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (randomly generates valid x86-64 instructions across all
//!   modeled GP and SSE/SSE2 families with boundary/random register, flag, MXCSR, and memory
//!   inputs, assembles them in batch via `llvm-mc`, and verifies 0 mismatches against real silicon).

use std::path::Path;

use anyhow::{Result, anyhow};
use isa_oracle::x86::{
    MXCSR_DEFAULT, RFLAGS_AF, RFLAGS_CF, RFLAGS_DEFAULT, RFLAGS_OF, RFLAGS_PF, RFLAGS_SF,
    RFLAGS_ZF, X86Oracle, X86State, reg,
};
use unicorn_x86::UnicornX86Oracle;
use x86_native_oracle::NativeX86Oracle;

use std::time::{Duration, Instant};

use crate::fuzz_gen::SplitMix64;
use crate::x86_compare::{
    X86Adjudication, X86CampaignReport, X86CaseMismatch, X86OracleBundle, X86OracleSelection,
    adjudicate_x86_case, compare_x86_step_traces, format_hex, run_x86_case_lockstep,
};
use crate::x86_fuzz_gen::{GeneratedX86Case, X86_FAMILY_NAMES, gen_x86_family_case};
use crate::x86_lean::{LeanX86Oracle, ensure_x86_diff_eval_bin};
use crate::x86_suite::{
    BOUNDARY_U64S, X86_CODE_BASE, X86_DATA_BASE, X86_FS_BASE, X86_STACK_TOP, X86Assembler,
    X86DiffReport, X86TestCase, run_x86_cases,
};

/// Default number of randomized x86-64 differential fuzz cases.
pub const DEFAULT_X86_FUZZ_CASES: usize = 2500;
/// Default deterministic PRNG seed.
pub const DEFAULT_X86_FUZZ_SEED: u64 = 0x2026_1201_8664_cafe;

/// Deterministic SplitMix64 PRNG for reproducible differential fuzzing.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn range(&mut self, n: usize) -> usize {
        (self.next_u64() as usize) % n
    }

    fn pick<'a, T>(&mut self, slice: &'a [T]) -> &'a T {
        &slice[self.range(slice.len())]
    }

    fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) != 0
    }

    /// Generate a GP integer mixing boundary values (40%) and uniform random bits (60%).
    fn interesting_u64(&mut self) -> u64 {
        match self.range(10) {
            0..=3 => *self.pick(BOUNDARY_U64S),
            4 => self.next_u64() & 0xff,
            5 => self.next_u64() & 0xffff,
            6 => self.next_u64() & 0xffff_ffff,
            _ => self.next_u64(),
        }
    }

    /// Generate an IEEE-754 f32 bit pattern mixing special values (50%) and random floats (50%).
    fn interesting_f32(&mut self) -> u32 {
        const SPECIAL_F32: &[u32] = &[
            0x0000_0000, // +0.0
            0x8000_0000, // -0.0
            0x3f80_0000, // +1.0
            0xbf80_0000, // -1.0
            0x3fc0_0000, // +1.5
            0xc020_0000, // -2.5
            0x0000_0001, // +min subnormal
            0x8000_0001, // -min subnormal
            0x007f_ffff, // +max subnormal
            0x7f7f_ffff, // +max finite
            0xff7f_ffff, // -max finite
            0x7f80_0000, // +Inf
            0xff80_0000, // -Inf
            0x7fc0_0042, // QNaN
            0x7f80_0013, // SNaN
            0x4f00_0000, // 2^31
            0xcf00_0000, // -2^31
            0x5f00_0000, // 2^63
            0xdf00_0000, // -2^63
        ];
        if self.next_bool() {
            *self.pick(SPECIAL_F32)
        } else {
            self.next_u64() as u32
        }
    }

    /// Generate an IEEE-754 f64 bit pattern mixing special values (50%) and random doubles (50%).
    fn interesting_f64(&mut self) -> u64 {
        const SPECIAL_F64: &[u64] = &[
            0x0000_0000_0000_0000, // +0.0
            0x8000_0000_0000_0000, // -0.0
            0x3ff0_0000_0000_0000, // +1.0
            0xbff0_0000_0000_0000, // -1.0
            0x3ff8_0000_0000_0000, // +1.5
            0xc004_0000_0000_0000, // -2.5
            0x0000_0000_0000_0001, // +min subnormal
            0x8000_0000_0000_0001, // -min subnormal
            0x000f_ffff_ffff_ffff, // +max subnormal
            0x7fef_ffff_ffff_ffff, // +max finite
            0xffef_ffff_ffff_ffff, // -max finite
            0x7ff0_0000_0000_0000, // +Inf
            0xfff0_0000_0000_0000, // -Inf
            0x7ff8_0000_0000_0042, // QNaN
            0x7ff0_0000_0000_0013, // SNaN
            0x41e0_0000_0000_0000, // 2^31
            0xc1e0_0000_0000_0000, // -2^31
            0x43e0_0000_0000_0000, // 2^63
            0xc3e0_0000_0000_0000, // -2^63
        ];
        if self.next_bool() {
            *self.pick(SPECIAL_F64)
        } else {
            self.next_u64()
        }
    }

    fn random_state(&mut self, fp_mode: bool) -> (X86State, Vec<(u64, Vec<u8>)>) {
        // Alternate between 0x00 fill, 0xFF fill, and random GPR/XMM state for dual-fill coverage.
        let bg_mode = self.range(3);
        let mut gpr = match bg_mode {
            0 => [0u64; 16],
            1 => [u64::MAX; 16],
            _ => [0u64; 16],
        };
        for r in &mut gpr {
            if bg_mode == 2 || self.range(3) == 0 {
                *r = self.interesting_u64();
            }
        }
        // Keep RSP valid, RSI/RDI pointing into safe 16-byte-aligned scratch data inside DATA_BASE.
        gpr[reg::RSP] = X86_STACK_TOP;
        gpr[reg::RSI] = X86_DATA_BASE + 0x40;
        gpr[reg::RDI] = X86_DATA_BASE + 0x80;

        let mut xmm = [0u128; 16];
        for x in &mut xmm {
            if fp_mode {
                let lo = if self.next_bool() {
                    self.interesting_f64() as u128
                } else {
                    ((self.interesting_f32() as u128) << 32) | (self.interesting_f32() as u128)
                };
                let hi = self.next_u64() as u128;
                *x = (hi << 64) | lo;
            } else {
                *x = match bg_mode {
                    0 if self.range(3) != 0 => 0,
                    1 if self.range(3) != 0 => u128::MAX,
                    _ => ((self.interesting_u64() as u128) << 64) | (self.interesting_u64() as u128),
                };
            }
        }

        let mut rflags = RFLAGS_DEFAULT;
        for &bit in &[RFLAGS_CF, RFLAGS_PF, RFLAGS_AF, RFLAGS_ZF, RFLAGS_SF, RFLAGS_OF] {
            if self.next_bool() {
                rflags |= bit;
            }
        }

        // All 4 IEEE-754 rounding modes (exceptions remain masked).
        let rm = (self.range(4) as u32) << 13;
        let mxcsr = MXCSR_DEFAULT | rm;

        let st = X86State {
            gpr,
            rip: X86_CODE_BASE,
            rflags,
            fs_base: X86_FS_BASE,
            xmm,
            ymm_hi: [0; 16],
            mxcsr,
            mem: std::collections::BTreeMap::new(),
        };

        // Populate 256 bytes of random data at DATA_BASE and 64 bytes at STACK_TOP - 0x20.
        let mut data = vec![0u8; 0x100];
        for chunk in data.chunks_mut(8) {
            chunk.copy_from_slice(&self.interesting_u64().to_le_bytes());
        }
        let mut stack = vec![0u8; 0x40];
        for chunk in stack.chunks_mut(8) {
            chunk.copy_from_slice(&self.interesting_u64().to_le_bytes());
        }
        let mem = vec![
            (X86_DATA_BASE, data),
            (X86_STACK_TOP - 0x20, stack),
        ];
        (st, mem)
    }
}

// Safe general-purpose registers excluding RSP (4), RSI (6), RDI (7) so stack & memory pointers stay valid.
const R64_POOL: &[&str] = &["rax", "rcx", "rdx", "rbx", "rbp", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"];
const R32_POOL: &[&str] = &["eax", "ecx", "edx", "ebx", "ebp", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d"];
const R16_POOL: &[&str] = &["ax", "cx", "dx", "bx", "bp", "r8w", "r9w", "r10w", "r11w", "r12w", "r13w", "r14w", "r15w"];
const R8_POOL: &[&str] = &["al", "cl", "dl", "bl", "ah", "ch", "dh", "bh"];
const R8_REX_POOL: &[&str] = &["al", "cl", "dl", "bl", "bpl", "r8b", "r9b", "r10b", "r11b", "r12b", "r15b"];
const XMM_POOL: &[&str] = &[
    "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7",
    "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
];
const CONDS: &[&str] = &[
    "o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g",
];

fn gen_fuzz_case(rng: &mut Rng, idx: usize) -> X86TestCase {
    let family_idx = idx % 14;
    let fp_mode = matches!(family_idx, 11 | 12 | 13);
    let (mut st, mem) = rng.random_state(fp_mode);

    let (family, asm) = match family_idx {
        // 0: GP binary ALU (8/16/32/64 reg-reg, reg-imm, reg-mem, mem-reg)
        0 => {
            let op = *rng.pick(&["add", "adc", "sub", "sbb", "cmp", "and", "or", "xor", "test"]);
            let asm = match rng.range(6) {
                0 => {
                    let (d, s) = (*rng.pick(R8_POOL), *rng.pick(R8_POOL));
                    format!("{op} {d}, {s}")
                }
                1 => {
                    let (d, s) = (*rng.pick(R8_REX_POOL), *rng.pick(R8_REX_POOL));
                    format!("{op} {d}, {s}")
                }
                2 => {
                    let (d, s) = (*rng.pick(R16_POOL), *rng.pick(R16_POOL));
                    format!("{op} {d}, {s}")
                }
                3 => {
                    let (d, s) = (*rng.pick(R32_POOL), *rng.pick(R32_POOL));
                    format!("{op} {d}, {s}")
                }
                4 => {
                    let (d, s) = (*rng.pick(R64_POOL), *rng.pick(R64_POOL));
                    format!("{op} {d}, {s}")
                }
                _ => {
                    let imm = (rng.next_u64() as i8) as i64;
                    if rng.next_bool() {
                        let d = *rng.pick(R64_POOL);
                        format!("{op} {d}, {imm}")
                    } else if op != "test" {
                        let s = *rng.pick(R64_POOL);
                        format!("{op} qword ptr [rsi], {s}")
                    } else {
                        let s = *rng.pick(R32_POOL);
                        format!("test dword ptr [rsi], {s}")
                    }
                }
            };
            ("fuzz_alu", asm)
        }
        // 1: GP unary (inc/dec/neg/not) & xchg & bswap & signExt
        1 => {
            let asm = match rng.range(5) {
                0 => {
                    let op = *rng.pick(&["inc", "dec", "neg", "not"]);
                    let d = *rng.pick(R64_POOL);
                    format!("{op} {d}")
                }
                1 => {
                    let op = *rng.pick(&["inc", "dec", "neg", "not"]);
                    let d = *rng.pick(R32_POOL);
                    format!("{op} {d}")
                }
                2 => {
                    let op = *rng.pick(&["inc", "dec", "neg", "not"]);
                    let d = *rng.pick(R8_POOL);
                    format!("{op} {d}")
                }
                3 => {
                    if rng.next_bool() {
                        format!("bswap {}", rng.pick(R64_POOL))
                    } else {
                        format!("bswap {}", rng.pick(R32_POOL))
                    }
                }
                _ => (*rng.pick(&["cbw", "cwde", "cdqe", "cwd", "cdq", "cqo"])).to_string(),
            };
            ("fuzz_unary", asm)
        }
        // 2: Mul / Imul / Div / Idiv
        2 => {
            let asm = match rng.range(5) {
                0 => {
                    let op = *rng.pick(&["mul", "imul"]);
                    match rng.range(4) {
                        0 => format!("{op} {}", rng.pick(R8_REX_POOL)),
                        1 => format!("{op} {}", rng.pick(R16_POOL)),
                        2 => format!("{op} {}", rng.pick(R32_POOL)),
                        _ => format!("{op} {}", rng.pick(R64_POOL)),
                    }
                }
                1 => format!("imul {}, {}", rng.pick(R64_POOL), rng.pick(R64_POOL)),
                2 => format!("imul {}, {}", rng.pick(R32_POOL), rng.pick(R32_POOL)),
                3 => {
                    let imm = (rng.next_u64() as i8) as i64;
                    format!("imul {}, {}, {imm}", rng.pick(R64_POOL), rng.pick(R64_POOL))
                }
                _ => {
                    // div / idiv (include both non-faulting and occasional #DE cases!)
                    let op = *rng.pick(&["div", "idiv"]);
                    if rng.range(4) != 0 {
                        // Bias toward valid non-overflowing quotients most of the time.
                        let d = (rng.next_u64() & 0xffff) | 1;
                        st.set_gpr(reg::RBX, d);
                        st.set_gpr(reg::RDX, 0);
                        st.set_gpr(reg::RAX, rng.next_u64() & 0x7fff_ffff);
                    }
                    match rng.range(3) {
                        0 => format!("{op} bl"),
                        1 => format!("{op} ebx"),
                        _ => format!("{op} rbx"),
                    }
                }
            };
            ("fuzz_muldiv", asm)
        }
        // 3: Shifts & rotates & shld/shrd
        3 => {
            let cnt = *rng.pick(&[0u8, 1, 2, 7, 8, 15, 16, 31, 32, 63, 64, 65]);
            st.set_gpr(reg::RCX, cnt as u64);
            let asm = match rng.range(4) {
                0 => {
                    let op = *rng.pick(&["shl", "shr", "sar", "rol", "ror", "rcl", "rcr"]);
                    let d = *rng.pick(&["rax", "rbx", "rdx", "r8", "r12"]);
                    if rng.next_bool() {
                        format!("{op} {d}, cl")
                    } else {
                        format!("{op} {d}, {cnt}")
                    }
                }
                1 => {
                    let op = *rng.pick(&["shl", "shr", "sar", "rol", "ror", "rcl", "rcr"]);
                    let d = *rng.pick(&["eax", "ebx", "edx", "r9d"]);
                    format!("{op} {d}, cl")
                }
                2 => {
                    let op = *rng.pick(&["shl", "shr", "sar", "rol", "ror", "rcl", "rcr"]);
                    let d = *rng.pick(&["al", "bl", "ax", "bx"]);
                    format!("{op} {d}, cl")
                }
                _ => {
                    let op = *rng.pick(&["shld", "shrd"]);
                    if rng.next_bool() {
                        format!("{op} rax, rbx, cl")
                    } else {
                        format!("{op} eax, ebx, {}", cnt & 31)
                    }
                }
            };
            ("fuzz_shift", asm)
        }
        // 4: Bit tests & bit scans & popcnt/tzcnt/lzcnt
        4 => {
            let asm = match rng.range(4) {
                0 => {
                    let op = *rng.pick(&["bt", "bts", "btr", "btc"]);
                    let (d, s) = (*rng.pick(R64_POOL), *rng.pick(R64_POOL));
                    format!("{op} {d}, {s}")
                }
                1 => {
                    let op = *rng.pick(&["bt", "bts", "btr", "btc"]);
                    let bit = rng.range(64);
                    format!("{op} {}, {bit}", rng.pick(R64_POOL))
                }
                2 => {
                    let op = *rng.pick(&["bt", "bts", "btr", "btc"]);
                    // Bounded bit index [-128..127] around [rsi] so address stays in DATA_BASE!
                    let bit = ((rng.next_u64() as i8) as i64) as u64;
                    st.set_gpr(reg::RBX, bit);
                    format!("{op} qword ptr [rsi], rbx")
                }
                _ => {
                    let op = *rng.pick(&["bsf", "bsr", "tzcnt", "lzcnt", "popcnt"]);
                    match rng.range(3) {
                        0 => format!("{op} {}, {}", rng.pick(R16_POOL), rng.pick(R16_POOL)),
                        1 => format!("{op} {}, {}", rng.pick(R32_POOL), rng.pick(R32_POOL)),
                        _ => format!("{op} {}, {}", rng.pick(R64_POOL), rng.pick(R64_POOL)),
                    }
                }
            };
            ("fuzz_bit", asm)
        }
        // 5: Data movement, movzx/movsx/movsxd, lea, cmovcc, setcc, push/pop
        5 => {
            let asm = match rng.range(6) {
                0 => {
                    let cc = *rng.pick(CONDS);
                    match rng.range(3) {
                        0 => format!("cmov{cc} {}, {}", rng.pick(R16_POOL), rng.pick(R16_POOL)),
                        1 => format!("cmov{cc} {}, {}", rng.pick(R32_POOL), rng.pick(R32_POOL)),
                        _ => format!("cmov{cc} {}, {}", rng.pick(R64_POOL), rng.pick(R64_POOL)),
                    }
                }
                1 => {
                    let cc = *rng.pick(CONDS);
                    if rng.next_bool() {
                        format!("set{cc} {}", rng.pick(R8_POOL))
                    } else {
                        format!("set{cc} {}", rng.pick(R8_REX_POOL))
                    }
                }
                2 => {
                    let disp = (rng.next_u64() as i8) as i64;
                    let scale = *rng.pick(&[1, 2, 4, 8]);
                    let d = *rng.pick(R64_POOL);
                    let b = *rng.pick(R64_POOL);
                    let i = *rng.pick(R64_POOL);
                    if rng.next_bool() {
                        format!("lea {d}, [{b} + {i}*{scale} + {disp}]")
                    } else {
                        format!("lea {}, [rip + {disp}]", rng.pick(R32_POOL))
                    }
                }
                3 => {
                    match rng.range(5) {
                        0 => format!("movzx {}, {}", rng.pick(R64_POOL), rng.pick(R8_REX_POOL)),
                        1 => format!("movzx {}, {}", rng.pick(R32_POOL), rng.pick(R16_POOL)),
                        2 => format!("movsx {}, {}", rng.pick(R64_POOL), rng.pick(R8_REX_POOL)),
                        3 => format!("movsx {}, {}", rng.pick(R64_POOL), rng.pick(R16_POOL)),
                        _ => format!("movsxd {}, {}", rng.pick(R64_POOL), rng.pick(R32_POOL)),
                    }
                }
                4 => {
                    if rng.next_bool() {
                        format!("push {}", rng.pick(R64_POOL))
                    } else {
                        format!("pop {}", rng.pick(R64_POOL))
                    }
                }
                _ => {
                    if rng.next_bool() {
                        format!("xchg {}, {}", rng.pick(R64_POOL), rng.pick(R64_POOL))
                    } else {
                        format!("xchg qword ptr [rsi], {}", rng.pick(R64_POOL))
                    }
                }
            };
            ("fuzz_mov_ctrl", asm)
        }
        // 6: LOCK atomics
        6 => {
            let asm = match rng.range(4) {
                0 => {
                    let r = *rng.pick(R64_POOL);
                    format!("lock cmpxchg qword ptr [rsi], {r}")
                }
                1 => {
                    let r = *rng.pick(R32_POOL);
                    format!("lock xadd dword ptr [rsi], {r}")
                }
                2 => {
                    let op = *rng.pick(&["add", "sub", "and", "or", "xor"]);
                    let r = *rng.pick(R64_POOL);
                    format!("lock {op} qword ptr [rsi], {r}")
                }
                _ => {
                    let op = *rng.pick(&["inc", "dec"]);
                    format!("lock {op} qword ptr [rsi]")
                }
            };
            ("fuzz_lock", asm)
        }
        // 7: SSE moves & bitwise
        7 => {
            let (d, s) = (*rng.pick(XMM_POOL), *rng.pick(XMM_POOL));
            let asm = match rng.range(5) {
                0 => {
                    let op = *rng.pick(&["movups", "movaps", "movdqu", "movdqa", "movss", "movsd", "movq"]);
                    format!("{op} {d}, {s}")
                }
                1 => {
                    let op = *rng.pick(&["movups", "movaps", "movdqu", "movdqa"]);
                    if rng.next_bool() {
                        format!("{op} {d}, xmmword ptr [rsi]")
                    } else {
                        format!("{op} xmmword ptr [rdi], {s}")
                    }
                }
                2 => {
                    let op = *rng.pick(&[
                        "xorps", "xorpd", "pxor", "orps", "orpd", "por",
                        "andps", "andpd", "pand", "andnps", "andnpd", "pandn",
                    ]);
                    format!("{op} {d}, {s}")
                }
                3 => {
                    if rng.next_bool() {
                        format!("movd {d}, {}", rng.pick(R32_POOL))
                    } else {
                        format!("movd {}, {s}", rng.pick(R32_POOL))
                    }
                }
                _ => {
                    if rng.next_bool() {
                        format!("movq {d}, {}", rng.pick(R64_POOL))
                    } else {
                        format!("movq {}, {s}", rng.pick(R64_POOL))
                    }
                }
            };
            ("fuzz_sse_mov", asm)
        }
        // 8: SSE2 packed integer arithmetic, comparisons, unpacks, min/max/avg
        8 => {
            let (d, s) = (*rng.pick(XMM_POOL), *rng.pick(XMM_POOL));
            let op = *rng.pick(&[
                "paddb", "paddw", "paddd", "paddq",
                "psubb", "psubw", "psubd", "psubq",
                "pcmpeqb", "pcmpeqw", "pcmpeqd",
                "pcmpgtb", "pcmpgtw", "pcmpgtd",
                "punpcklbw", "punpcklwd", "punpckldq", "punpcklqdq",
                "punpckhbw", "punpckhwd", "punpckhdq", "punpckhqdq",
                "pminub", "pmaxub", "pavgb",
            ]);
            let asm = if rng.range(4) == 0 {
                format!("{op} {d}, xmmword ptr [rsi]")
            } else {
                format!("{op} {d}, {s}")
            };
            ("fuzz_sse_int", asm)
        }
        // 9: SSE2 packed shifts & shuffles
        9 => {
            let (d, s) = (*rng.pick(XMM_POOL), *rng.pick(XMM_POOL));
            let asm = match rng.range(3) {
                0 => {
                    let op = *rng.pick(&["pshufd", "pshuflw", "pshufhw"]);
                    let imm = rng.next_u64() as u8;
                    format!("{op} {d}, {s}, {imm}")
                }
                1 => {
                    let op = *rng.pick(&[
                        "psllw", "pslld", "psllq", "psrlw", "psrld", "psrlq",
                        "psraw", "psrad", "pslldq", "psrldq",
                    ]);
                    let imm = *rng.pick(&[0u8, 1, 3, 7, 15, 16, 31, 32, 63, 64]);
                    format!("{op} {d}, {imm}")
                }
                _ => {
                    let op = *rng.pick(&["psllw", "pslld", "psllq", "psrlw", "psrld", "psrlq", "psraw", "psrad"]);
                    // Bias count in `s` toward 0..70 half the time.
                    if rng.next_bool() {
                        let c = rng.range(72) as u128;
                        let s_idx = XMM_POOL.iter().position(|&x| x == s).unwrap();
                        st.xmm[s_idx] = (rng.next_u64() as u128) << 64 | c;
                    }
                    format!("{op} {d}, {s}")
                }
            };
            ("fuzz_sse_shift", asm)
        }
        // 10: pmovmskb / pextrw / pinsrw
        10 => {
            let (x, g) = (*rng.pick(XMM_POOL), *rng.pick(R32_POOL));
            let imm = rng.range(16);
            let asm = match rng.range(3) {
                0 => format!("pmovmskb {g}, {x}"),
                1 => format!("pextrw {g}, {x}, {imm}"),
                _ => format!("pinsrw {x}, {g}, {imm}"),
            };
            ("fuzz_sse_lane", asm)
        }
        // 11: Scalar f32 IEEE-754 binops & sqrt
        11 => {
            let (d, s) = (*rng.pick(XMM_POOL), *rng.pick(XMM_POOL));
            let op = *rng.pick(&["addss", "subss", "mulss", "divss", "minss", "maxss", "sqrtss"]);
            let asm = format!("{op} {d}, {s}");
            ("fuzz_fp32", asm)
        }
        // 12: Scalar f64 IEEE-754 binops & sqrt
        12 => {
            let (d, s) = (*rng.pick(XMM_POOL), *rng.pick(XMM_POOL));
            let op = *rng.pick(&["addsd", "subsd", "mulsd", "divsd", "minsd", "maxsd", "sqrtsd"]);
            let asm = format!("{op} {d}, {s}");
            ("fuzz_fp64", asm)
        }
        // 13: FP compares & conversions
        _ => {
            let (d, s) = (*rng.pick(XMM_POOL), *rng.pick(XMM_POOL));
            let asm = match rng.range(8) {
                0 => format!("ucomiss {d}, {s}"),
                1 => format!("comiss {d}, {s}"),
                2 => format!("ucomisd {d}, {s}"),
                3 => format!("comisd {d}, {s}"),
                4 => format!("cvtss2sd {d}, {s}"),
                5 => format!("cvtsd2ss {d}, {s}"),
                6 => {
                    let op = *rng.pick(&["cvtsi2ss", "cvtsi2sd"]);
                    if rng.next_bool() {
                        format!("{op} {d}, {}", rng.pick(R32_POOL))
                    } else {
                        format!("{op} {d}, {}", rng.pick(R64_POOL))
                    }
                }
                _ => {
                    let op = *rng.pick(&["cvttss2si", "cvttsd2si", "cvtss2si", "cvtsd2si"]);
                    if rng.next_bool() {
                        format!("{op} {}, {s}", rng.pick(R32_POOL))
                    } else {
                        format!("{op} {}, {s}", rng.pick(R64_POOL))
                    }
                }
            };
            ("fuzz_fp_cvt", asm)
        }
    };

    let mut case = X86TestCase::asm(family, format!("fuzz_{idx:05}_{family}"), asm, st);
    for (addr, data) in mem {
        case = case.with_mem(addr, data);
    }
    case
}

/// Generate `num_cases` deterministic randomized x86-64 differential fuzz cases from `seed`.
pub fn generate_x86_fuzz_cases(seed: u64, num_cases: usize) -> Vec<X86TestCase> {
    let mut rng = Rng::new(seed);
    (0..num_cases).map(|i| gen_fuzz_case(&mut rng, i)).collect()
}

/// Run a deterministic seeded 3-way x86-64 differential fuzz campaign.
pub fn run_x86_fuzz_campaign(
    repo_root: &Path,
    x86_diff_eval_override: Option<&Path>,
    seed: u64,
    num_cases: usize,
) -> Result<X86DiffReport> {
    let bin = ensure_x86_diff_eval_bin(repo_root, x86_diff_eval_override)?;
    let asm = X86Assembler::discover()?;
    let mut lean = LeanX86Oracle::spawn(&bin).map_err(|e| anyhow!(e))?;
    let mut native = NativeX86Oracle::new().map_err(|e| anyhow!(e))?;
    let mut unicorn = UnicornX86Oracle::new().map_err(|e| anyhow!(e))?;

    let cases = generate_x86_fuzz_cases(seed, num_cases);
    run_x86_cases(&cases, &asm, &mut lean, &mut native, &mut unicorn, None)
}

/// Configuration for the stratified 40-family byte-level x86-64 differential fuzz campaign.
#[derive(Clone, Debug)]
pub struct X86ByteFuzzConfig {
    pub seed: u64,
    /// Target case count (used when `duration` is `None`).
    pub num_cases: usize,
    /// Optional wall-clock fuzzing budget (`--fuzz-secs`), overriding `num_cases` when `Some`.
    pub duration: Option<Duration>,
    /// Optional list of family names (subset of [`X86_FAMILY_NAMES`]); empty = all 40 families.
    pub families: Vec<String>,
    /// Which external oracles to run alongside `LeanX86Oracle`.
    pub oracle_selection: X86OracleSelection,
    /// Enable Sail vs Unicorn single-step data memory-access trace verification on memory probes.
    pub trace_diff: bool,
}

impl Default for X86ByteFuzzConfig {
    fn default() -> Self {
        Self {
            seed: DEFAULT_X86_FUZZ_SEED,
            num_cases: 4000,
            duration: None,
            families: Vec::new(),
            oracle_selection: X86OracleSelection::SailUnicorn,
            trace_diff: false,
        }
    }
}

/// Resolve requested family names into indices into [`X86_FAMILY_NAMES`].
fn resolve_family_indices(requested: &[String]) -> Result<Vec<usize>> {
    if requested.is_empty() {
        return Ok((0..X86_FAMILY_NAMES.len()).collect());
    }
    let mut out = Vec::with_capacity(requested.len());
    for req in requested {
        let trimmed = req.trim();
        if trimmed.is_empty() {
            continue;
        }
        let pos = X86_FAMILY_NAMES
            .iter()
            .position(|&name| name == trimmed)
            .ok_or_else(|| {
                anyhow!(
                    "unknown x86 fuzz family `{trimmed}` (valid: {})",
                    X86_FAMILY_NAMES.join(", ")
                )
            })?;
        out.push(pos);
    }
    if out.is_empty() {
        Ok((0..X86_FAMILY_NAMES.len()).collect())
    } else {
        Ok(out)
    }
}

/// Evaluate a batch of generated byte-level cases against `bundle` (`Sail`, `Unicorn`, optional `Native`).
pub fn eval_generated_x86_batch(
    bundle: &mut X86OracleBundle,
    cases: &[GeneratedX86Case],
    trace_diff: bool,
    report: &mut X86CampaignReport,
) {
    let mut single_indices = Vec::with_capacity(cases.len());
    let mut lockstep_indices = Vec::new();
    for (i, c) in cases.iter().enumerate() {
        if c.lockstep {
            lockstep_indices.push(i);
        } else {
            single_indices.push(i);
        }
    }

    // 1. Batched evaluation for single-step / fixed-step probes.
    if !single_indices.is_empty() {
        let lean_inputs: Vec<isa_oracle::x86::X86TestInput> = single_indices
            .iter()
            .map(|&i| cases[i].input.clone())
            .collect();
        let lean_outs = bundle.lean.run_batch(&lean_inputs);

        // Neutralize unmodeled Lean probes to NOP (0x90) before running external oracles so
        // adversarial random bytes never crash or stall emulators on unmodeled instructions.
        let ref_inputs: Vec<isa_oracle::x86::X86TestInput> = lean_inputs
            .iter()
            .zip(lean_outs.iter())
            .map(|(inp, l_out)| {
                if matches!(l_out, isa_oracle::x86::X86Outcome::Unmodeled(_)) {
                    inp.neutralized_to_nop()
                } else {
                    inp.clone()
                }
            })
            .collect();

        let sail_outs = bundle.sail.as_mut().map(|s| s.run_batch(&ref_inputs));
        let unicorn_outs = bundle.unicorn.as_mut().map(|u| u.run_batch(&ref_inputs));
        let native_outs = bundle.native.as_mut().map(|n| n.run_batch(&ref_inputs));

        for (pos, &case_idx) in single_indices.iter().enumerate() {
            let c = &cases[case_idx];
            report.counts.total_cases += 1;
            *report
                .family_counts
                .entry(c.family.to_string())
                .or_insert(0) += 1;
            let l = &lean_outs[pos];
            let s = sail_outs.as_ref().map(|v| &v[pos]);
            let u = unicorn_outs.as_ref().map(|v| &v[pos]);
            let n = native_outs.as_ref().map(|v| &v[pos]);
            let policy = isa_oracle::x86::X86Policy {
                allow_gp_as_unmapped: c.allow_gp_as_unmapped,
                ..Default::default()
            };
            let single_step_no_exit =
                c.input.max_steps == 1 && c.input.exit_rip == isa_oracle::x86::X86_NO_EXIT_RIP;
            match adjudicate_x86_case(
                &c.bytes,
                single_step_no_exit,
                l,
                s,
                u,
                n,
                &policy,
            ) {
                X86Adjudication::Unmodeled => {
                    report.counts.unmodeled_decode += 1;
                }
                X86Adjudication::Match {
                    is_fault,
                    unicorn_quirk,
                    sail_quirk,
                } => {
                    if is_fault {
                        report.counts.fault_compared += 1;
                    } else {
                        report.counts.executed_compared += 1;
                    }
                    if let Some(ref q) = unicorn_quirk {
                        report.counts.unicorn_quirks_adjudicated += 1;
                        if report.unicorn_quirk_samples.len() < 12 {
                            report
                                .unicorn_quirk_samples
                                .push(format!("{}: {q}", c.label));
                        }
                    }
                    if let Some(ref q) = sail_quirk {
                        report.counts.sail_quirks_adjudicated += 1;
                        if report.sail_quirk_samples.len() < 12 {
                            report
                                .sail_quirk_samples
                                .push(format!("{}: {q}", c.label));
                        }
                    }
                    // Optional single-step memory-access effect-trace diffing (Sail vs Unicorn).
                    if trace_diff
                        && !is_fault
                        && unicorn_quirk.is_none()
                        && sail_quirk.is_none()
                        && c.input.max_steps == 1
                        && let (Some(sail), Some(uc)) =
                            (bundle.sail.as_mut(), bundle.unicorn.as_mut())
                        && sail.load(&c.input).is_ok()
                        && uc.load(&c.input).is_ok()
                    {
                        let (_, st) = sail.step_with_trace();
                        let (_, ut) = uc.step_with_trace();
                        if let (Some(st), Some(ut)) = (st, ut) {
                            report.counts.effect_traces_compared += 1;
                            let (tdiffs, trace_quirk) =
                                compare_x86_step_traces(&c.bytes, &st, &ut);
                            if trace_quirk {
                                report.counts.unicorn_quirks_adjudicated += 1;
                            } else if !tdiffs.is_empty() {
                                report.mismatches.push(X86CaseMismatch {
                                    family: c.family.to_string(),
                                    case_name: format!("{}_trace", c.label),
                                    bytes_hex: format_hex(&c.bytes),
                                    step_index: Some(0),
                                    lean_outcome: l.summary(),
                                    sail_outcome: s.map(|o| o.summary()),
                                    unicorn_outcome: u.map(|o| o.summary()),
                                    native_outcome: n.map(|o| o.summary()),
                                    oracle_name: "SailVsUnicornTrace".to_string(),
                                    diffs: tdiffs
                                        .iter()
                                        .map(|d| d.format_with_names("Sail", "Unicorn"))
                                        .collect(),
                                });
                            }
                        }
                    }
                }
                X86Adjudication::Mismatch { oracle_name, diffs } => {
                    report.mismatches.push(X86CaseMismatch {
                        family: c.family.to_string(),
                        case_name: c.label.clone(),
                        bytes_hex: format_hex(&c.bytes),
                        step_index: None,
                        lean_outcome: l.summary(),
                        sail_outcome: s.map(|o| o.summary()),
                        unicorn_outcome: u.map(|o| o.summary()),
                        native_outcome: n.map(|o| o.summary()),
                        oracle_name: oracle_name.to_string(),
                        diffs: diffs
                            .iter()
                            .map(|d| d.format_with_names("Lean", oracle_name))
                            .collect(),
                    });
                }
            }
        }
    }

    // 2. Instruction-by-instruction lockstep evaluation for multi-step basic blocks.
    for case_idx in lockstep_indices {
        let c = &cases[case_idx];
        report.counts.total_cases += 1;
        *report
            .family_counts
            .entry(c.family.to_string())
            .or_insert(0) += 1;
        let policy = isa_oracle::x86::X86Policy {
            allow_gp_as_unmapped: c.allow_gp_as_unmapped,
            ..Default::default()
        };
        if let Err(mismatch) = run_x86_case_lockstep(
            bundle,
            &c.input,
            &policy,
            c.family,
            &c.label,
            &c.bytes,
            &mut report.counts,
        ) {
            report.mismatches.push(mismatch);
        }
    }
}

/// Run the stratified 40-family byte-level differential fuzz campaign (count- or time-bounded)
/// using [`X86OracleBundle`].
pub fn run_x86_byte_fuzz_campaign(
    bundle: &mut X86OracleBundle,
    cfg: &X86ByteFuzzConfig,
) -> Result<X86CampaignReport> {
    let mut family_indices = resolve_family_indices(&cfg.families)?;
    // Neither Sail-x86 nor Unicorn 2.1.3 supports AVX/AVX2/FMA3/F16C (Wave 2B VEX families),
    // so when no explicit `--families` list is given and Native x86-64 silicon is absent
    // (`SailUnicorn` cross-platform mode), run the 43 Sail/Unicorn-supported families.
    if cfg.families.is_empty() && bundle.native.is_none() {
        family_indices.retain(|&idx| !X86_FAMILY_NAMES[idx].starts_with("wave2b_"));
    }
    let mut rng = SplitMix64::new(cfg.seed);
    let start = Instant::now();
    let mut report = X86CampaignReport {
        seed: format!("0x{:016x}", cfg.seed),
        oracle_mode: format!("{:?}", bundle.selection),
        ..Default::default()
    };

    const CHUNK: usize = 256;
    let mut generated = 0usize;
    loop {
        if let Some(dur) = cfg.duration {
            if start.elapsed() >= dur {
                break;
            }
        } else if generated >= cfg.num_cases {
            break;
        }
        let batch_len = if cfg.duration.is_some() {
            CHUNK
        } else {
            CHUNK.min(cfg.num_cases - generated)
        };
        let mut batch = Vec::with_capacity(batch_len);
        for _ in 0..batch_len {
            let fidx = family_indices[generated % family_indices.len()];
            batch.push(gen_x86_family_case(&mut rng, fidx));
            generated += 1;
        }
        eval_generated_x86_batch(bundle, &batch, cfg.trace_diff, &mut report);
    }

    report.elapsed_secs = start.elapsed().as_secs_f64();
    Ok(report)
}

/// Run targeted Intel SDM Rev. 093 audit regression vectors:
/// - Unbounded-exponent tininess-after-rounding (`MXCSR.UE | PE`) at the `minNormal` boundary
///   for `MULSS`, `MULSD`, and `CVTSD2SS` across all 4 rounding modes;
/// - Conflicting `F2`+`F3` Group-1 repeat prefixes failing closed (`Unmodeled`);
/// - `HLT` (`0xF4`) faulting `#GP(0)` at CPL=3;
/// - Exhaustive Cartesian product of IEEE-754 special values (NaNs/Inf/±0/subnormals/boundaries)
///   across scalar SSE FP ops and all 4 MXCSR rounding modes.
pub fn run_x86_sdm_regression_suite(bundle: &mut X86OracleBundle) -> Result<X86CampaignReport> {
    use isa_oracle::x86::{PERM_RW, PERM_RX, X86TestInput, X86_NO_EXIT_RIP};

    let start = Instant::now();
    let mut cases = Vec::new();
    let mk_fp_case = |label: String, bytes: Vec<u8>, x0: u128, x1: u128, rm: u32| {
        let mut st = X86State::new(X86_CODE_BASE, X86_STACK_TOP);
        st.xmm[0] = x0;
        st.xmm[1] = x1;
        st.mxcsr = MXCSR_DEFAULT | ((rm & 3) << 13);
        let input = X86TestInput {
            code: vec![(X86_CODE_BASE, bytes.clone())],
            mem: Vec::new(),
            mapped: vec![
                (X86_CODE_BASE, 0x1000, PERM_RX),
                (X86_DATA_BASE, crate::x86_suite::X86_DATA_LEN, PERM_RW),
            ],
            watch: Vec::new(),
            initial: st,
            exit_rip: X86_NO_EXIT_RIP,
            max_steps: 1,
            cpu_profile: None,
        };
        GeneratedX86Case {
            family: "sdm_regression",
            label,
            bytes,
            input,
            allow_gp_as_unmapped: false,
            lockstep: false,
        }
    };
    let mk_fp3_case = |label: String,
                       bytes: Vec<u8>,
                       x0: u128,
                       x1: u128,
                       x2: u128,
                       y0: u128,
                       y1: u128,
                       y2: u128,
                       rm: u32,
                       sticky: u32| {
        let mut st = X86State::new(X86_CODE_BASE, X86_STACK_TOP);
        st.xmm[0] = x0;
        st.xmm[1] = x1;
        st.xmm[2] = x2;
        st.ymm_hi[0] = y0;
        st.ymm_hi[1] = y1;
        st.ymm_hi[2] = y2;
        st.ymm_hi[3] = 0xa5a5_5a5a_1122_3344_5566_7788_99aa_bbccu128;
        st.mxcsr = MXCSR_DEFAULT | ((rm & 3) << 13) | (sticky & 0x3f);
        let input = X86TestInput {
            code: vec![(X86_CODE_BASE, bytes.clone())],
            mem: Vec::new(),
            mapped: vec![
                (X86_CODE_BASE, 0x1000, PERM_RX),
                (X86_DATA_BASE, crate::x86_suite::X86_DATA_LEN, PERM_RW),
            ],
            watch: Vec::new(),
            initial: st,
            exit_rip: X86_NO_EXIT_RIP,
            max_steps: 1,
            cpu_profile: Some("x86_64_v3_crypto".to_string()),
        };
        GeneratedX86Case {
            family: "sdm_regression",
            label,
            bytes,
            input,
            allow_gp_as_unmapped: false,
            lockstep: false,
        }
    };
    let rep_u32 = |v: u32| -> u128 {
        let w = v as u128;
        w | (w << 32) | (w << 64) | (w << 96)
    };
    let rep_u64 = |v: u64| -> u128 {
        let q = v as u128;
        q | (q << 64)
    };

    // 1. Unbounded-exponent tininess-after-rounding at minNormal boundary (all 4 rounding modes)
    //    across scalar SSE, packed SSE, VEX FP, and FMA3.
    let f32_tiny_num = 0x00ff_ffffu32;
    let f32_tiny_neg = 0x80ff_ffffu32;
    let f32_half = 0x3f00_0000u32;
    let f32_two = 0x4000_0000u32;
    let f64_tiny_num = 0x001f_ffff_ffff_ffffu64;
    let f64_tiny_neg = 0x801f_ffff_ffff_ffffu64;
    let f64_half = 0x3fe0_0000_0000_0000u64;
    let f64_two = 0x4000_0000_0000_0000u64;
    let cvt_tiny_pd = rep_u64(0x380f_ffff_e000_0000u64);

    for rm in 0..4u32 {
        // Scalar MULSS / MULSD / DIVSS / DIVSD (pos & neg)
        cases.push(mk_fp_case(
            format!("mulss_minNormal_tiny_rm{rm}"),
            vec![0xF3, 0x0F, 0x59, 0xC1],
            f32_tiny_num as u128,
            f32_half as u128,
            rm,
        ));
        cases.push(mk_fp_case(
            format!("mulsd_minNormal_tiny_rm{rm}"),
            vec![0xF2, 0x0F, 0x59, 0xC1],
            f64_tiny_num as u128,
            f64_half as u128,
            rm,
        ));
        cases.push(mk_fp_case(
            format!("divss_minNormal_tiny_pos_rm{rm}"),
            vec![0xF3, 0x0F, 0x5E, 0xC1],
            f32_tiny_num as u128,
            f32_two as u128,
            rm,
        ));
        cases.push(mk_fp_case(
            format!("divss_minNormal_tiny_neg_rm{rm}"),
            vec![0xF3, 0x0F, 0x5E, 0xC1],
            f32_tiny_neg as u128,
            f32_two as u128,
            rm,
        ));
        cases.push(mk_fp_case(
            format!("divsd_minNormal_tiny_pos_rm{rm}"),
            vec![0xF2, 0x0F, 0x5E, 0xC1],
            f64_tiny_num as u128,
            f64_two as u128,
            rm,
        ));
        cases.push(mk_fp_case(
            format!("divsd_minNormal_tiny_neg_rm{rm}"),
            vec![0xF2, 0x0F, 0x5E, 0xC1],
            f64_tiny_neg as u128,
            f64_two as u128,
            rm,
        ));

        // Packed SSE MULPS / MULPD / DIVPS / DIVPD / CVTPD2PS
        cases.push(mk_fp_case(
            format!("mulps_minNormal_tiny_rm{rm}"),
            vec![0x0F, 0x59, 0xC1],
            rep_u32(f32_tiny_num),
            rep_u32(f32_half),
            rm,
        ));
        cases.push(mk_fp_case(
            format!("mulpd_minNormal_tiny_rm{rm}"),
            vec![0x66, 0x0F, 0x59, 0xC1],
            rep_u64(f64_tiny_num),
            rep_u64(f64_half),
            rm,
        ));
        cases.push(mk_fp_case(
            format!("divps_minNormal_tiny_rm{rm}"),
            vec![0x0F, 0x5E, 0xC1],
            rep_u32(f32_tiny_num),
            rep_u32(f32_two),
            rm,
        ));
        cases.push(mk_fp_case(
            format!("divpd_minNormal_tiny_rm{rm}"),
            vec![0x66, 0x0F, 0x5E, 0xC1],
            rep_u64(f64_tiny_num),
            rep_u64(f64_two),
            rm,
        ));
        cases.push(mk_fp_case(
            format!("cvtpd2ps_minNormal_tiny_rm{rm}"),
            vec![0x66, 0x0F, 0x5A, 0xC1],
            0,
            cvt_tiny_pd,
            rm,
        ));

        // VEX FP tininess-after-rounding: VMULSS/SD/PS/PD, VDIVSS/SD, VCVTSD2SS, VCVTPD2PS
        cases.push(mk_fp3_case(
            format!("vmulss_minNormal_tiny_rm{rm}"),
            vec![0xC5, 0xF2, 0x59, 0xC2], // vmulss xmm0, xmm1, xmm2
            0,
            f32_tiny_num as u128,
            f32_half as u128,
            0x1111,
            0x2222,
            0x3333,
            rm,
            0,
        ));
        cases.push(mk_fp3_case(
            format!("vmulsd_minNormal_tiny_rm{rm}"),
            vec![0xC5, 0xF3, 0x59, 0xC2], // vmulsd xmm0, xmm1, xmm2
            0,
            f64_tiny_num as u128,
            f64_half as u128,
            0x1111,
            0x2222,
            0x3333,
            rm,
            0,
        ));
        cases.push(mk_fp3_case(
            format!("vdivss_minNormal_tiny_rm{rm}"),
            vec![0xC5, 0xF2, 0x5E, 0xC2], // vdivss xmm0, xmm1, xmm2
            0,
            f32_tiny_num as u128,
            f32_two as u128,
            0x1111,
            0x2222,
            0x3333,
            rm,
            0,
        ));
        cases.push(mk_fp3_case(
            format!("vdivsd_minNormal_tiny_rm{rm}"),
            vec![0xC5, 0xF3, 0x5E, 0xC2], // vdivsd xmm0, xmm1, xmm2
            0,
            f64_tiny_num as u128,
            f64_two as u128,
            0x1111,
            0x2222,
            0x3333,
            rm,
            0,
        ));
        cases.push(mk_fp3_case(
            format!("vmulps256_minNormal_tiny_rm{rm}"),
            vec![0xC5, 0xF4, 0x59, 0xC2], // vmulps ymm0, ymm1, ymm2
            0,
            rep_u32(f32_tiny_num),
            rep_u32(f32_half),
            0,
            rep_u32(f32_tiny_neg),
            rep_u32(f32_half),
            rm,
            0,
        ));
        cases.push(mk_fp3_case(
            format!("vmulpd256_minNormal_tiny_rm{rm}"),
            vec![0xC5, 0xF5, 0x59, 0xC2], // vmulpd ymm0, ymm1, ymm2
            0,
            rep_u64(f64_tiny_num),
            rep_u64(f64_half),
            0,
            rep_u64(f64_tiny_neg),
            rep_u64(f64_half),
            rm,
            0,
        ));
        cases.push(mk_fp3_case(
            format!("vcvtpd2ps256_minNormal_tiny_rm{rm}"),
            vec![0xC5, 0xFD, 0x5A, 0xC1], // vcvtpd2ps xmm0, ymm1
            0,
            cvt_tiny_pd,
            0,
            0xdead_beef,
            rep_u64(0xb80f_ffff_e000_0000u64),
            0,
            rm,
            0,
        ));

        // FMA3 tininess-after-rounding: VFMADD213{SS,SD,PS,PD} & VFNMADD231{SS,SD}
        cases.push(mk_fp3_case(
            format!("vfmadd213ss_minNormal_tiny_rm{rm}"),
            vec![0xC4, 0xE2, 0x71, 0xA9, 0xC2], // vfmadd213ss xmm0, xmm1, xmm2 (= xmm1*xmm0 + xmm2)
            f32_tiny_num as u128,
            f32_half as u128,
            0,
            0x1111,
            0x2222,
            0x3333,
            rm,
            0,
        ));
        cases.push(mk_fp3_case(
            format!("vfmadd213sd_minNormal_tiny_rm{rm}"),
            vec![0xC4, 0xE2, 0xF1, 0xA9, 0xC2], // vfmadd213sd xmm0, xmm1, xmm2
            f64_tiny_num as u128,
            f64_half as u128,
            0,
            0x1111,
            0x2222,
            0x3333,
            rm,
            0,
        ));
        cases.push(mk_fp3_case(
            format!("vfmadd213ps256_minNormal_tiny_rm{rm}"),
            vec![0xC4, 0xE2, 0x75, 0xA8, 0xC2], // vfmadd213ps ymm0, ymm1, ymm2
            rep_u32(f32_tiny_num),
            rep_u32(f32_half),
            0,
            rep_u32(f32_tiny_neg),
            rep_u32(f32_half),
            0,
            rm,
            0,
        ));
        cases.push(mk_fp3_case(
            format!("vfmadd213pd256_minNormal_tiny_rm{rm}"),
            vec![0xC4, 0xE2, 0xF5, 0xA8, 0xC2], // vfmadd213pd ymm0, ymm1, ymm2
            rep_u64(f64_tiny_num),
            rep_u64(f64_half),
            0,
            rep_u64(f64_tiny_neg),
            rep_u64(f64_half),
            0,
            rm,
            0,
        ));
        cases.push(mk_fp3_case(
            format!("vfnmadd231ss_minNormal_tiny_rm{rm}"),
            vec![0xC4, 0xE2, 0x71, 0xBD, 0xC2], // vfnmadd231ss xmm0, xmm1, xmm2 (= -(xmm1*xmm2) + xmm0)
            0,
            f32_half as u128,
            f32_tiny_num as u128,
            0x1111,
            0x2222,
            0x3333,
            rm,
            0,
        ));
        cases.push(mk_fp3_case(
            format!("vfnmadd231sd_minNormal_tiny_rm{rm}"),
            vec![0xC4, 0xE2, 0xF1, 0xBD, 0xC2], // vfnmadd231sd xmm0, xmm1, xmm2
            0,
            f64_half as u128,
            f64_tiny_num as u128,
            0x1111,
            0x2222,
            0x3333,
            rm,
            0,
        ));

        // CVTSD2SS on tiny-after-unbounded vs not-tiny-after-unbounded boundary values:
        for (tag, bits) in [
            ("exact_24b_tiny", 0x380f_ffff_e000_0000u64),
            ("rtp_tiny", 0x380f_ffff_c000_0001u64),
            ("not_tiny_rne", 0x380f_ffff_f000_0000u64),
            ("neg_exact_24b_tiny", 0xb80f_ffff_e000_0000u64),
            ("neg_not_tiny_rne", 0xb80f_ffff_f000_0000u64),
        ] {
            cases.push(mk_fp_case(
                format!("cvtsd2ss_{tag}_rm{rm}"),
                vec![0xF2, 0x0F, 0x5A, 0xC1],
                0xdead_beef_cafe_babe_1122_3344_5566_7788u128,
                bits as u128,
                rm,
            ));
        }
    }

    // 2. Conflicting Group-1 repeat prefixes (F2+F3) must fail closed (Unmodeled).
    for (tag, bytes) in [
        ("f2_f3_tzcnt", vec![0xF2, 0xF3, 0x0F, 0xBC, 0xC0]),
        ("f3_f2_bsf", vec![0xF3, 0xF2, 0x0F, 0xBC, 0xC0]),
        ("f2_f3_movss", vec![0xF2, 0xF3, 0x0F, 0x10, 0xC1]),
        ("f3_f2_movsd", vec![0xF3, 0xF2, 0x0F, 0x10, 0xC1]),
        ("f2_f3_pshufhw", vec![0xF2, 0xF3, 0x0F, 0x70, 0xC1, 0x00]),
        ("f2_f3_cmpsb", vec![0xF2, 0xF3, 0xA6]),
    ] {
        let mut c = mk_fp_case(format!("ambiguous_rep_{tag}"), bytes, 0, 0, 0);
        c.allow_gp_as_unmapped = true;
        cases.push(c);
    }

    // 3. HLT (0xF4) at CPL=3 must raise #GP(0) (Fault(Other) on Sail/Lean, SIGSEGV on Linux).
    let mut hlt_case = mk_fp_case("hlt_cpl3_gp".to_string(), vec![0xF4], 0, 0, 0);
    hlt_case.allow_gp_as_unmapped = true;
    cases.push(hlt_case);

    // 4. Exhaustive Cartesian product of critical IEEE-754 f32 & f64 pairs across ADD/SUB/MUL/DIV/MIN/MAX/UCOMI/COMI.
    const KEY_F32: &[u32] = &[
        0x0000_0000, // +0.0
        0x8000_0000, // -0.0
        0x0000_0001, // +minSub
        0x8000_0001, // -minSub
        0x0080_0000, // +minNorm
        0x3f80_0000, // +1.0
        0x7f7f_ffff, // +maxFin
        0x7f80_0000, // +Inf
        0xff80_0000, // -Inf
        0x7fc0_0011, // +qNaN
        0xff80_0022, // -sNaN
    ];
    for &(op_name, op_byte, pfx) in &[
        ("addss", 0x58u8, Some(0xF3u8)),
        ("subss", 0x5C, Some(0xF3)),
        ("mulss", 0x59, Some(0xF3)),
        ("divss", 0x5E, Some(0xF3)),
        ("minss", 0x5D, Some(0xF3)),
        ("maxss", 0x5F, Some(0xF3)),
        ("ucomiss", 0x2E, None),
        ("comiss", 0x2F, None),
    ] {
        let mut insn = Vec::new();
        if let Some(p) = pfx {
            insn.push(p);
        }
        insn.extend_from_slice(&[0x0F, op_byte, 0xC1]);
        for (ia, &a) in KEY_F32.iter().enumerate() {
            for (ib, &b) in KEY_F32.iter().enumerate() {
                let rm = ((ia + ib) % 4) as u32;
                cases.push(mk_fp_case(
                    format!("{op_name}_{ia}_{ib}_rm{rm}"),
                    insn.clone(),
                    (0xaaaa_bbbb_cccc_dddd_0000_0000u128 << 32) | (a as u128),
                    b as u128,
                    rm,
                ));
            }
        }
    }

    // 4b. Exhaustive Cartesian product of critical IEEE-754 f64 values across ADDSD..COMISD!
    const KEY_F64: &[u64] = &[
        0x0000_0000_0000_0000, // +0.0
        0x8000_0000_0000_0000, // -0.0
        0x3ff0_0000_0000_0000, // +1.0
        0xbff0_0000_0000_0000, // -1.0
        0x0000_0000_0000_0001, // +minSub
        0x8000_0000_0000_0001, // -minSub
        0x000f_ffff_ffff_ffff, // +maxSub
        0x800f_ffff_ffff_ffff, // -maxSub
        0x0010_0000_0000_0000, // +minNorm
        0x8010_0000_0000_0000, // -minNorm
        0x7ff0_0000_0000_0000, // +Inf
        0xfff0_0000_0000_0000, // -Inf
        0x7ff8_0000_0000_0011, // +QNaN
        0xfff8_0000_0000_0022, // -QNaN
        0x7ff0_0000_0000_0033, // +SNaN
        0xfff0_0000_0000_0044, // -SNaN
    ];
    for &(op_name, op_byte, pfx) in &[
        ("addsd", 0x58u8, 0xF2u8),
        ("subsd", 0x5C, 0xF2),
        ("mulsd", 0x59, 0xF2),
        ("divsd", 0x5E, 0xF2),
        ("minsd", 0x5D, 0xF2),
        ("maxsd", 0x5F, 0xF2),
        ("ucomisd", 0x2E, 0x66),
        ("comisd", 0x2F, 0x66),
    ] {
        let insn = vec![pfx, 0x0F, op_byte, 0xC1];
        for (ia, &a) in KEY_F64.iter().enumerate() {
            for (ib, &b) in KEY_F64.iter().enumerate() {
                let rm = ((ia + ib) % 4) as u32;
                cases.push(mk_fp_case(
                    format!("{op_name}_{ia}_{ib}_rm{rm}"),
                    insn.clone(),
                    (0xdead_beef_cafe_babeu128 << 64) | (a as u128),
                    b as u128,
                    rm,
                ));
            }
        }
    }

    // 5. Rounding-mode (RN/RD/RU/RZ) int-conversion boundary matrix (±2^31 ± 0.5, ±2^63 ± 512).
    let f64_int_bounds: &[(&str, u64)] = &[
        ("p2p31_m1", 0x41df_ffff_ffc0_0000),      // +2^31 - 1.0
        ("p2p31_m0p5", 0x41df_ffff_ffe0_0000),    // +2^31 - 0.5
        ("p2p31_m0p75", 0x41df_ffff_ffd0_0000),   // +2^31 - 0.75
        ("p2p31", 0x41e0_0000_0000_0000),         // +2^31
        ("p2p31_p0p5", 0x41e0_0000_0010_0000),    // +2^31 + 0.5
        ("n2p31", 0xc1e0_0000_0000_0000),         // -2^31
        ("n2p31_m0p5", 0xc1e0_0000_0010_0000),    // -2^31 - 0.5
        ("n2p31_m1", 0xc1e0_0000_0020_0000),      // -2^31 - 1.0
        ("p2p63_m1024", 0x43df_ffff_ffff_ffff),   // +2^63 - 1024 (max f64 < 2^63)
        ("p2p63", 0x43e0_0000_0000_0000),         // +2^63
        ("p2p63_p2048", 0x43e0_0000_0000_0001),   // +2^63 + 2048
        ("n2p63", 0xc3e0_0000_0000_0000),         // -2^63
        ("n2p63_m2048", 0xc3e0_0000_0000_0001),   // -2^63 - 2048
        ("p2p63_m512_approx", 0x43df_ffff_ffff_fffe),
    ];
    let f32_int_bounds: &[(&str, u32)] = &[
        ("p2p31_m128", 0x4eff_ffff),
        ("p2p31", 0x4f00_0000),
        ("n2p31", 0xcf00_0000),
        ("n2p31_m256", 0xcf00_0001),
        ("p2p63_m512g", 0x5eff_ffff),
        ("p2p63", 0x5f00_0000),
        ("n2p63", 0xdf00_0000),
        ("n2p63_m1t", 0xdf00_0001),
    ];
    for rm in 0..4u32 {
        for &(tag, bits) in f64_int_bounds {
            for &(op_name, insn) in &[
                ("cvtsd2si32", &[0xF2u8, 0x0F, 0x2D, 0xC1][..]),
                ("cvttsd2si32", &[0xF2u8, 0x0F, 0x2C, 0xC1][..]),
                ("cvtsd2si64", &[0xF2u8, 0x48, 0x0F, 0x2D, 0xC1][..]),
                ("cvttsd2si64", &[0xF2u8, 0x48, 0x0F, 0x2C, 0xC1][..]),
                ("cvtpd2dq", &[0xF2u8, 0x0F, 0xE6, 0xC1][..]),
                ("cvttpd2dq", &[0x66u8, 0x0F, 0xE6, 0xC1][..]),
            ] {
                cases.push(mk_fp_case(
                    format!("{op_name}_{tag}_rm{rm}"),
                    insn.to_vec(),
                    0,
                    rep_u64(bits),
                    rm,
                ));
            }
        }
        for &(tag, bits) in f32_int_bounds {
            for &(op_name, insn) in &[
                ("cvtss2si32", &[0xF3u8, 0x0F, 0x2D, 0xC1][..]),
                ("cvttss2si32", &[0xF3u8, 0x0F, 0x2C, 0xC1][..]),
                ("cvtss2si64", &[0xF3u8, 0x48, 0x0F, 0x2D, 0xC1][..]),
                ("cvttss2si64", &[0xF3u8, 0x48, 0x0F, 0x2C, 0xC1][..]),
            ] {
                cases.push(mk_fp_case(
                    format!("{op_name}_{tag}_rm{rm}"),
                    insn.to_vec(),
                    0,
                    bits as u128,
                    rm,
                ));
            }
        }
    }

    // 6. Non-zero initial sticky MXCSR[5:0] preservation across exact scalar/packed/VEX/FMA3 ops.
    for &(stag, sticky) in &[("ie_ze_ue", 0x15u32), ("de_oe_pe", 0x2au32), ("all_sticky", 0x3fu32)] {
        for &(op_name, insn, x0, x1, x2) in &[
            ("addss", &[0xF3u8, 0x0F, 0x58, 0xC1][..], 0x3f80_0000u128, 0x4000_0000u128, 0u128),
            ("addsd", &[0xF2u8, 0x0F, 0x58, 0xC1][..], 0x3ff0_0000_0000_0000u128, 0x4000_0000_0000_0000u128, 0),
            ("mulps", &[0x0Fu8, 0x59, 0xC1][..], rep_u32(0x3f80_0000), rep_u32(0x4000_0000), 0),
            ("ucomiss", &[0x0Fu8, 0x2E, 0xC1][..], 0x3f80_0000, 0x4000_0000, 0),
            ("vaddsd", &[0xC5u8, 0xF3, 0x58, 0xC2][..], 0, 0x3ff0_0000_0000_0000, 0x4000_0000_0000_0000),
            ("vfmadd213ss", &[0xC4u8, 0xE2, 0x71, 0xA9, 0xC2][..], 0x3f80_0000, 0x4000_0000, 0x3f80_0000),
        ] {
            cases.push(mk_fp3_case(
                format!("sticky_{op_name}_{stag}"),
                insn.to_vec(),
                x0,
                x1,
                x2,
                0x1111,
                0x2222,
                0x3333,
                0,
                sticky,
            ));
        }
    }

    if bundle.native.is_none() {
        // VEX/FMA3 tininess and sticky-MXCSR cases require Native silicon (Sail and Unicorn 2.1.3
        // do not implement AVX/FMA3).
        cases.retain(|c| !crate::x86_compare::is_vex_encoding(&c.bytes));
    }

    let mut report = X86CampaignReport {
        seed: "sdm_regression".to_string(),
        oracle_mode: format!("{:?}", bundle.selection),
        ..Default::default()
    };
    eval_generated_x86_batch(bundle, &cases, false, &mut report);
    report.elapsed_secs = start.elapsed().as_secs_f64();
    Ok(report)
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;

    #[test]
    fn test_x86_3way_differential_fuzzer_2500_cases() {
        let repo_root = crate::default_repo_root();
        let report = run_x86_fuzz_campaign(
            &repo_root,
            None,
            DEFAULT_X86_FUZZ_SEED,
            DEFAULT_X86_FUZZ_CASES,
        )
        .expect("x86 3-way differential fuzz campaign");
        if !report.mismatches.is_empty() {
            let mut msg = format!(
                "{} / {} x86-64 fuzz mismatches (seed=0x{:016x}):\n",
                report.mismatches.len(),
                report.total_cases,
                DEFAULT_X86_FUZZ_SEED
            );
            for m in report.mismatches.iter().take(20) {
                msg.push_str(&format!(
                    "  [{}] {} | asm=`{}` bytes={:02x?}\n    native={} lean={} unicorn={}\n    diffs={:?}\n",
                    m.family, m.case_name, m.asm, m.bytes, m.native_outcome, m.lean_outcome, m.unicorn_outcome, m.diffs
                ));
            }
            panic!("{msg}");
        }
        assert_eq!(report.passed, DEFAULT_X86_FUZZ_CASES);
    }

    #[test]
    fn test_x86_sail_unicorn_sdm_and_byte_fuzz_1000_cases() {
        let repo_root = crate::default_repo_root();
        let mut bundle =
            X86OracleBundle::new(&repo_root, None, X86OracleSelection::Auto).expect("oracle bundle");

        let sdm = run_x86_sdm_regression_suite(&mut bundle).expect("x86 SDM regression suite");
        assert!(
            sdm.mismatches.is_empty(),
            "x86 SDM regression mismatches: {:?}",
            &sdm.mismatches[..sdm.mismatches.len().min(10)]
        );
        assert!(
            sdm.counts.executed_compared >= 900 && sdm.counts.unmodeled_decode >= 6,
            "unexpected SDM regression counts: {:?}",
            sdm.counts
        );

        let cfg = X86ByteFuzzConfig {
            seed: DEFAULT_X86_FUZZ_SEED,
            num_cases: 1000,
            duration: None,
            families: Vec::new(),
            oracle_selection: X86OracleSelection::Auto,
            trace_diff: true,
        };
        let fuzz = run_x86_byte_fuzz_campaign(&mut bundle, &cfg).expect("x86 byte fuzz campaign");
        assert!(
            fuzz.mismatches.is_empty(),
            "x86 byte-fuzz mismatches: {:?}",
            &fuzz.mismatches[..fuzz.mismatches.len().min(10)]
        );
        assert_eq!(fuzz.counts.total_cases, 1000);
        assert!(
            fuzz.counts.effect_traces_compared >= 500,
            "expected >= 500 Sail-vs-Unicorn effect traces compared, got {}",
            fuzz.counts.effect_traces_compared
        );
        assert!(
            fuzz.counts.lockstep_steps_verified >= 100,
            "expected >= 100 lockstep steps verified, got {}",
            fuzz.counts.lockstep_steps_verified
        );
    }
}
