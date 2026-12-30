// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Multi-oracle x86-64 Wave 3B validation suite covering `EVEX` (`0x62`), VEX opmasks (`k0..k7`),
//! `AVX-512{F,BW,VL,DQ,CD,IFMA,VBMI,VBMI2,VNNI,BITALG,VPOPCNTDQ}`, and 128/256/512-bit EVEX
//! `VAES`, `VPCLMULQDQ`, and `GFNI` (`[TEST ONLY]`).
//!
//! Because typical host x86-64 silicon and QEMU 11.1.4 lack AVX-512, this suite validates Lean's
//! `X86/Trusted/ISA/` semantics against **4 independent oracles**:
//! 1. **Native Physical Silicon VEX vs EVEX 128/256-bit Cross-Check**: executes VEX forms natively
//!    on physical x86-64 silicon (`NativeX86Oracle`) and asserts bit-for-bit agreement with Lean's
//!    EVEX 128/256-bit execution (plus strict `zmm_hi[dst] == 0` upper-256-bit zeroing and
//!    preservation of untouched `zmm0..31` and `k0..k7`).
//! 2. **Disassembler Encoding Verification (`/usr/bin/objdump`)**: verifies every valid Wave 3B
//!    instruction byte sequence decodes cleanly as a single instruction via
//!    `/usr/bin/objdump -D -b binary -m i386:x86-64` and matches expected mnemonics, masks
//!    (`{%k1}`, `{z}`), broadcasts (`{1toN}`), high registers (`%zmm16..31`), and compressed
//!    `disp8*N` effective offsets.
//! 3. **Independent Pure-Rust Intel SDM Rev. 093 Reference Evaluator**: independently computes
//!    exact post-execution `zmm0..31`, `k0..k7`, `RFLAGS`, GPRs, watched memory, and faults
//!    (`#GP` alignment, `#PF` fault suppression vs non-suppression) across all Wave 3B families.
//! 4. **`CpuProfile` Fail-Closed `#UD` & Illegal-EVEX `#UD` Matrix**: toggles every individual
//!    AVX-512 feature bit (verifying `#UD` when disabled, `Ok` when enabled, and `VMOVD`/`VMOVQ`
//!    working without `AVX512VL`) and tests illegal EVEX encodings (`z=1` with `k0`, `z=1` on
//!    store/compare, `b=1` on register/non-broadcast, `L'L=3`, forbidden prefixes, etc.).

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

use anyhow::{Context, Result, bail};
use isa_oracle::x86::{
    PERM_RW, PERM_RX, RFLAGS_AF, RFLAGS_CF, RFLAGS_DEFAULT, RFLAGS_DF, RFLAGS_OF, RFLAGS_PF,
    RFLAGS_SF, RFLAGS_ZF, X86_NO_EXIT_RIP, X86FaultKind, X86Oracle, X86Outcome, X86TestInput, reg,
};
use serde_json::{Map, Value, json};
use x86_native_oracle::NativeX86Oracle;

use crate::x86_compare::{X86CampaignReport, X86CaseMismatch, format_hex};
use crate::x86_lean::{
    LeanX86Oracle, X86FullOutcome, X86FullState, X86FullTestInput,
};
use crate::x86_suite::{
    X86_CODE_BASE, X86_DATA_BASE, X86_DATA_LEN, X86_FS_BASE, X86_STACK_TOP, X86Assembler, X86Code,
    clean_state,
};

/// Exclusive end of the mapped RW data region (`0x504000`), used for `#PF` fault-suppression tests.
const X86_DATA_END: u64 = X86_DATA_BASE + X86_DATA_LEN;
/// 64-byte aligned source buffer inside `X86_DATA_BASE`.
const SRC_ADDR: u64 = X86_DATA_BASE + 0x40;
/// 64-byte aligned destination buffer inside `X86_DATA_BASE`.
const DST_ADDR: u64 = X86_DATA_BASE + 0x100;
/// 64-byte aligned secondary buffer inside `X86_DATA_BASE`.
const AUX_ADDR: u64 = X86_DATA_BASE + 0x200;

/// NIST FIPS-197 AES-128 round vectors (little-endian XMM byte order).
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

/// FIPS-197 AES forward affine matrix: `VGF2P8AFFINEINVQB(x, mat, 0x63) = SBox(x)`.
const GFNI_AES_SBOX_MAT: u64 = 0xf1e3_c78f_1f3e_7cf8;
/// FIPS-197 AES inverse affine matrix (with `imm = 0x05`).
const GFNI_AES_INV_MAT: u64 = 0xa449_9225_4a94_2952;
/// Bit-reversal 8×8 matrix in GF(2).
const GFNI_BITREV_MAT: u64 = 0x0102_0408_1020_4080;

/// Expected outcome for an Oracle 3 (SDM reference) or Oracle 4 (`CpuProfile` / illegal EVEX) case.
#[derive(Debug, Clone)]
pub enum Wave3bExpected {
    /// Exact full architectural state (`base.rip` is filled in with `X86_CODE_BASE + bytes.len()`).
    Ok(Box<X86FullState>),
    /// Expect `X86FullOutcome::Ok(_)` without checking exact post-register values (used for positive
    /// feature-gate probes when the same instruction is already bit-for-bit verified in Oracle 3).
    AnyOk,
    /// Expect a specific architectural fault (`#GP` = `Other`, `#PF` = `Unmapped`, `#UD` = `Undefined`).
    Fault(X86FaultKind),
    /// Expect decoder fail-closed rejection (`Unmodeled` or `Fault(Undefined)`).
    DecodeReject,
}

/// One Wave 3B reference or feature-gate / illegal-EVEX test case.
#[derive(Debug, Clone)]
pub struct Wave3bRefCase {
    pub name: String,
    pub family: &'static str,
    pub code: X86Code,
    pub initial: X86FullState,
    pub mem: Vec<(u64, Vec<u8>)>,
    pub watch: Vec<(u64, usize)>,
    pub expected: Wave3bExpected,
    /// Required substrings in `/usr/bin/objdump -D -b binary -m i386:x86-64 --insn-width=15` output.
    pub disasm_expect: Vec<String>,
    /// JSON `cpu_profile` field (string preset or object with bool overrides).
    pub cpu_profile: Value,
    /// If `Some(n)`, assert assembled instruction has exact byte length `n` (e.g. compressed disp8).
    pub expect_len: Option<usize>,
}

impl Wave3bRefCase {
    fn asm(
        family: &'static str,
        name: impl Into<String>,
        asm: impl Into<String>,
        initial: X86FullState,
        expected: Wave3bExpected,
    ) -> Self {
        Self {
            name: name.into(),
            family,
            code: X86Code::Asm(asm.into()),
            initial,
            mem: Vec::new(),
            watch: default_watch(),
            expected,
            disasm_expect: Vec::new(),
            cpu_profile: json!("x86_64_v4_crypto"),
            expect_len: None,
        }
    }

    fn bytes(
        family: &'static str,
        name: impl Into<String>,
        bytes: Vec<u8>,
        initial: X86FullState,
        expected: Wave3bExpected,
    ) -> Self {
        Self {
            name: name.into(),
            family,
            code: X86Code::Bytes(bytes),
            initial,
            mem: Vec::new(),
            watch: default_watch(),
            expected,
            disasm_expect: Vec::new(),
            cpu_profile: json!("x86_64_v4_crypto"),
            expect_len: None,
        }
    }

    fn with_disasm(mut self, tokens: &[&str]) -> Self {
        self.disasm_expect = tokens.iter().map(|s| (*s).to_string()).collect();
        self
    }

    fn with_profile(mut self, profile: Value) -> Self {
        self.cpu_profile = profile;
        self
    }
}

/// One Oracle 1 VEX (physical silicon) vs EVEX (Lean) 128/256-bit cross-check case.
#[derive(Debug, Clone)]
pub struct VexEvexCrossCase {
    pub name: String,
    pub family: &'static str,
    pub vex_asm: String,
    pub evex_asm: String,
    /// Destination ZMM register (`Some(r)` when EVEX writes `zmm{r}` and must zero bits `[511:256]`;
    /// `None` for memory stores or GPR destinations where all `zmm_hi` must be preserved).
    pub dst_zmm: Option<usize>,
    pub initial: X86FullState,
    pub mem: Vec<(u64, Vec<u8>)>,
    pub watch: Vec<(u64, usize)>,
    pub disasm_expect: Vec<String>,
}

fn default_watch() -> Vec<(u64, usize)> {
    vec![
        (X86_DATA_BASE, 0x280),
        (X86_FS_BASE, 0x40),
        (X86_STACK_TOP - 0x40, 0x80),
    ]
}

/// Construct a `cpu_profile` JSON object overriding individual bool flags atop `base`.
pub fn cpu_profile_override(base: &str, overrides: &[(&str, bool)]) -> Value {
    let mut map = Map::new();
    map.insert("base".to_string(), json!(base));
    for &(k, v) in overrides {
        map.insert(k.to_string(), json!(v));
    }
    Value::Object(map)
}

/// Create a Wave 3B baseline `X86FullState` with distinct non-zero canary patterns in ALL 32
/// `zmm0..31` registers (including `xmm`, `ymm_hi`, `zmm_hi`, `zmm16..31`) and ALL 8 opmasks
/// `k0..k7` (including non-zero `k0` so any buggy `k0` masking is immediately exposed).
pub fn wave3b_state() -> X86FullState {
    let mut st = X86FullState::from_base(clean_state());
    for r in 0..32usize {
        let mut q = [0u64; 8];
        for lane in 0..8usize {
            let tag = ((r as u64) << 8) | (lane as u64);
            q[lane] = 0x3b00_0000_0000_0000u64
                | (tag << 32)
                | ((0xa500u64 + (r as u64) * 17 + (lane as u64) * 3) << 16)
                | (0x1000u64 ^ ((r as u64) * 0x111) ^ ((lane as u64) * 0x0f0f));
        }
        st.set_zmm_u64(r, q);
    }
    // Distinct non-zero opmasks (including k0 != 0 and k0 != all-ones!).
    st.avx512.kmasks = [
        0x0000_0000_0000_0005, // k0: non-zero partial pattern (MUST act as all-ones when used as EVEX mask!)
        0x5a5a_a5a5_3c3c_c3c3, // k1
        0x0f0f_f0f0_55aa_aa55, // k2
        0xffff_0000_1234_5678, // k3
        0x8001_0000_8000_0001, // k4
        0x00ff_ff00_0f0f_00ff, // k5
        0xdead_beef_cafe_babe, // k6
        0xffff_ffff_ffff_ffff, // k7
    ];
    st.base.set_gpr(reg::RAX, 0x1122_3344_5566_7788);
    st.base.set_gpr(reg::RBX, 0x99aa_bbcc_ddee_ff01);
    st.base.set_gpr(reg::RCX, 0x0123_4567_89ab_cdef);
    st.base.set_gpr(reg::RDX, AUX_ADDR);
    st.base.set_gpr(reg::RSI, SRC_ADDR);
    st.base.set_gpr(reg::RDI, DST_ADDR);
    st.base.set_gpr(reg::R8, 0xfedc_ba98_7654_3210);
    st.base.set_gpr(reg::R9, 0x0000_0000_dead_beef);
    st.base.set_gpr(reg::R12, 0x7654_3210_fedc_ba98);
    st.base.set_gpr(reg::R15, 0x0f1e_2d3c_4b5a_6978);
    st
}

fn build_full_input(
    code: Vec<u8>,
    mem: &[(u64, Vec<u8>)],
    watch: &[(u64, usize)],
    initial: &X86FullState,
    cpu_profile: Value,
) -> X86FullTestInput {
    let input = X86TestInput {
        code: vec![(X86_CODE_BASE, code)],
        mem: mem.to_vec(),
        mapped: vec![
            (X86_CODE_BASE, 0x1000, PERM_RX),
            (X86_DATA_BASE, X86_DATA_LEN, PERM_RW),
        ],
        watch: watch.to_vec(),
        initial: initial.base.clone(),
        exit_rip: X86_NO_EXIT_RIP,
        max_steps: 1,
        cpu_profile: None,
    };
    X86FullTestInput {
        input,
        avx512: Some(initial.avx512.clone()),
        cpu_profile_json: Some(cpu_profile),
    }
}

/// Populate `st.base.mem` for all watched addresses from the initial memory writes (zero-filled
/// elsewhere), so `X86FullState::diff_full` verifies every watched byte cleanly.
fn seed_watched_mem(st: &mut X86FullState, mem: &[(u64, Vec<u8>)], watch: &[(u64, usize)]) {
    st.base.mem.clear();
    for &(base, len) in watch {
        for off in 0..len {
            st.base.mem.insert(base + off as u64, 0u8);
        }
    }
    for (base, bytes) in mem {
        for (i, &b) in bytes.iter().enumerate() {
            let addr = base + i as u64;
            if st.base.mem.contains_key(&addr) {
                st.base.mem.insert(addr, b);
            }
        }
    }
}

fn write_watched_bytes(st: &mut X86FullState, addr: u64, data: &[u8]) {
    for (i, &b) in data.iter().enumerate() {
        let a = addr + i as u64;
        if st.base.mem.contains_key(&a) {
            st.base.mem.insert(a, b);
        }
    }
}

// ============================================================================
// Independent Pure-Rust Intel SDM Rev. 093 Reference Evaluators
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ElemSz {
    B8 = 1,
    W16 = 2,
    D32 = 4,
    Q64 = 8,
}

impl ElemSz {
    fn bytes(self) -> usize {
        self as usize
    }
    fn bits(self) -> usize {
        self.bytes() * 8
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum VecW {
    W128 = 16,
    W256 = 32,
    W512 = 64,
}

impl VecW {
    fn bytes(self) -> usize {
        self as usize
    }
}

fn zmm_from_u16(lanes: [u16; 32]) -> [u8; 64] {
    let mut out = [0u8; 64];
    for i in 0..32 {
        out[2 * i..2 * i + 2].copy_from_slice(&lanes[i].to_le_bytes());
    }
    out
}

fn zmm_from_u32(lanes: [u32; 16]) -> [u8; 64] {
    let mut out = [0u8; 64];
    for i in 0..16 {
        out[4 * i..4 * i + 4].copy_from_slice(&lanes[i].to_le_bytes());
    }
    out
}

fn zmm_from_u64(lanes: [u64; 8]) -> [u8; 64] {
    let mut out = [0u8; 64];
    for i in 0..8 {
        out[8 * i..8 * i + 8].copy_from_slice(&lanes[i].to_le_bytes());
    }
    out
}

fn zmm_to_u16(b: &[u8; 64]) -> [u16; 32] {
    let mut out = [0u16; 32];
    for i in 0..32 {
        out[i] = u16::from_le_bytes([b[2 * i], b[2 * i + 1]]);
    }
    out
}

fn zmm_to_u32(b: &[u8; 64]) -> [u32; 16] {
    let mut out = [0u32; 16];
    for i in 0..16 {
        out[i] = u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap());
    }
    out
}

fn zmm_to_u64(b: &[u8; 64]) -> [u64; 8] {
    let mut out = [0u64; 8];
    for i in 0..8 {
        out[i] = u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap());
    }
    out
}

/// Apply EVEX writemask (`k_idx == 0` means unmasked), then zero upper bits `[511:w]`.
fn ref_apply_evex_mask(
    w: VecW,
    elem: ElemSz,
    k_idx: usize,
    zeroing: bool,
    k_val: u64,
    merge_base: [u8; 64],
    computed: [u8; 64],
) -> [u8; 64] {
    let mut out = [0u8; 64];
    let eb = elem.bytes();
    let n_lanes = w.bytes() / eb;
    for i in 0..n_lanes {
        let active = k_idx == 0 || ((k_val >> i) & 1) != 0;
        let dst_slice = &mut out[i * eb..(i + 1) * eb];
        if active {
            dst_slice.copy_from_slice(&computed[i * eb..(i + 1) * eb]);
        } else if zeroing {
            dst_slice.fill(0);
        } else {
            dst_slice.copy_from_slice(&merge_base[i * eb..(i + 1) * eb]);
        }
    }
    // Upper bytes `[w.bytes()..64]` remain 0 (EVEX always zeroes above VL).
    out
}

fn ref_broadcast_elem(elem: ElemSz, val: u64, w: VecW) -> [u8; 64] {
    let mut out = [0u8; 64];
    let eb = elem.bytes();
    let raw = val.to_le_bytes();
    for i in 0..(w.bytes() / eb) {
        out[i * eb..(i + 1) * eb].copy_from_slice(&raw[..eb]);
    }
    out
}

fn ref_broadcast_chunk(chunk: &[u8], w: VecW) -> [u8; 64] {
    let mut out = [0u8; 64];
    let c = chunk.len();
    for i in 0..(w.bytes() / c) {
        out[i * c..(i + 1) * c].copy_from_slice(chunk);
    }
    out
}

/// Independent GF(2^8) multiplication modulo AES polynomial `x^8 + x^4 + x^3 + x + 1` (`0x11b`).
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

/// Independent GF(2^8) multiplicative inverse (`inv(0) = 0`, `a^254` via Fermat's Little Theorem).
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

/// Independent Intel SDM `VGF2P8AFFINEQB` / `VGF2P8AFFINEINVQB` per-byte kernel.
fn ref_gf2p8_affine_byte(mat_qword: u64, x: u8, imm8: u8, invert: bool) -> u8 {
    let v = if invert { ref_gf2p8_inv(x) } else { x };
    let mut out = 0u8;
    for bit in 0..8usize {
        // Row `7 - bit` of 8×8 matrix stored in byte `7 - bit` of `mat_qword` per SDM.
        let row = ((mat_qword >> ((7 - bit) * 8)) & 0xff) as u8;
        let p = (row & v).count_ones() as u8 & 1;
        let imm_bit = (imm8 >> bit) & 1;
        out |= (p ^ imm_bit) << bit;
    }
    out
}

fn ref_gf2p8_affine_zmm(a: [u8; 64], b: [u8; 64], imm8: u8, invert: bool, w: VecW) -> [u8; 64] {
    let mut out = [0u8; 64];
    for q in 0..(w.bytes() / 8) {
        let mat = u64::from_le_bytes(b[q * 8..q * 8 + 8].try_into().unwrap());
        for j in 0..8 {
            out[q * 8 + j] = ref_gf2p8_affine_byte(mat, a[q * 8 + j], imm8, invert);
        }
    }
    out
}

fn ref_gf2p8_mul_zmm(a: [u8; 64], b: [u8; 64], w: VecW) -> [u8; 64] {
    let mut out = [0u8; 64];
    for i in 0..w.bytes() {
        out[i] = ref_gf2p8_mul(a[i], b[i]);
    }
    out
}

/// Independent carryless 64×64 -> 128-bit multiplication in GF(2)[x] (`PCLMULQDQ`).
fn ref_clmul64(a: u64, b: u64) -> u128 {
    let mut acc = 0u128;
    for i in 0..64 {
        if ((b >> i) & 1) != 0 {
            acc ^= (a as u128) << i;
        }
    }
    acc
}

fn ref_vpclmulqdq_zmm(a: [u8; 64], b: [u8; 64], imm8: u8, w: VecW) -> [u8; 64] {
    let mut out = [0u8; 64];
    let sel_a = (imm8 & 0x01) as usize;
    let sel_b = ((imm8 >> 4) & 0x01) as usize;
    for lane in 0..(w.bytes() / 16) {
        let base = lane * 16;
        let qa = u64::from_le_bytes(a[base + sel_a * 8..base + sel_a * 8 + 8].try_into().unwrap());
        let qb = u64::from_le_bytes(b[base + sel_b * 8..base + sel_b * 8 + 8].try_into().unwrap());
        let prod = ref_clmul64(qa, qb);
        out[base..base + 16].copy_from_slice(&prod.to_le_bytes());
    }
    out
}

/// Independent FIPS-197 AES round primitives (`AESENC`, `AESENCLAST`, `AESDEC`, `AESDECLAST`).
fn ref_aes_sbox(x: u8) -> u8 {
    ref_gf2p8_affine_byte(GFNI_AES_SBOX_MAT, x, 0x63, true)
}

fn ref_aes_inv_sbox(x: u8) -> u8 {
    ref_gf2p8_inv(ref_gf2p8_affine_byte(GFNI_AES_INV_MAT, x, 0x05, false))
}

fn ref_aes_round_128(state: [u8; 16], rkey: [u8; 16], dec: bool, last: bool) -> [u8; 16] {
    if !dec {
        // ShiftRows then SubBytes (commute):
        let sr_idx = [0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11];
        let mut s = [0u8; 16];
        for i in 0..16 {
            s[i] = ref_aes_sbox(state[sr_idx[i]]);
        }
        if !last {
            // MixColumns
            let mut m = [0u8; 16];
            for c in 0..4 {
                let (s0, s1, s2, s3) = (s[4 * c], s[4 * c + 1], s[4 * c + 2], s[4 * c + 3]);
                m[4 * c] = ref_gf2p8_mul(2, s0) ^ ref_gf2p8_mul(3, s1) ^ s2 ^ s3;
                m[4 * c + 1] = s0 ^ ref_gf2p8_mul(2, s1) ^ ref_gf2p8_mul(3, s2) ^ s3;
                m[4 * c + 2] = s0 ^ s1 ^ ref_gf2p8_mul(2, s2) ^ ref_gf2p8_mul(3, s3);
                m[4 * c + 3] = ref_gf2p8_mul(3, s0) ^ s1 ^ s2 ^ ref_gf2p8_mul(2, s3);
            }
            s = m;
        }
        for i in 0..16 {
            s[i] ^= rkey[i];
        }
        s
    } else {
        // InvShiftRows then InvSubBytes:
        let isr_idx = [0, 13, 10, 7, 4, 1, 14, 11, 8, 5, 2, 15, 12, 9, 6, 3];
        let mut s = [0u8; 16];
        for i in 0..16 {
            s[i] = ref_aes_inv_sbox(state[isr_idx[i]]);
        }
        if !last {
            // InvMixColumns
            let mut m = [0u8; 16];
            for c in 0..4 {
                let (s0, s1, s2, s3) = (s[4 * c], s[4 * c + 1], s[4 * c + 2], s[4 * c + 3]);
                m[4 * c] = ref_gf2p8_mul(0x0e, s0)
                    ^ ref_gf2p8_mul(0x0b, s1)
                    ^ ref_gf2p8_mul(0x0d, s2)
                    ^ ref_gf2p8_mul(0x09, s3);
                m[4 * c + 1] = ref_gf2p8_mul(0x09, s0)
                    ^ ref_gf2p8_mul(0x0e, s1)
                    ^ ref_gf2p8_mul(0x0b, s2)
                    ^ ref_gf2p8_mul(0x0d, s3);
                m[4 * c + 2] = ref_gf2p8_mul(0x0d, s0)
                    ^ ref_gf2p8_mul(0x09, s1)
                    ^ ref_gf2p8_mul(0x0e, s2)
                    ^ ref_gf2p8_mul(0x0b, s3);
                m[4 * c + 3] = ref_gf2p8_mul(0x0b, s0)
                    ^ ref_gf2p8_mul(0x0d, s1)
                    ^ ref_gf2p8_mul(0x09, s2)
                    ^ ref_gf2p8_mul(0x0e, s3);
            }
            s = m;
        }
        for i in 0..16 {
            s[i] ^= rkey[i];
        }
        s
    }
}

fn ref_vaes_zmm(a: [u8; 64], b: [u8; 64], dec: bool, last: bool, w: VecW) -> [u8; 64] {
    let mut out = [0u8; 64];
    for lane in 0..(w.bytes() / 16) {
        let base = lane * 16;
        let sa: [u8; 16] = a[base..base + 16].try_into().unwrap();
        let sb: [u8; 16] = b[base..base + 16].try_into().unwrap();
        out[base..base + 16].copy_from_slice(&ref_aes_round_128(sa, sb, dec, last));
    }
    out
}

/// Independent `VPTERNLOGD/Q` bitwise truth-table evaluator (per bit position).
fn ref_vpternlog(a: [u8; 64], b: [u8; 64], c: [u8; 64], imm8: u8, w: VecW) -> [u8; 64] {
    let mut out = [0u8; 64];
    for byte_i in 0..w.bytes() {
        let mut r = 0u8;
        for bit in 0..8 {
            let ba = (a[byte_i] >> bit) & 1;
            let bb = (b[byte_i] >> bit) & 1;
            let bc = (c[byte_i] >> bit) & 1;
            let idx = (ba << 2) | (bb << 1) | bc;
            if ((imm8 >> idx) & 1) != 0 {
                r |= 1 << bit;
            }
        }
        out[byte_i] = r;
    }
    out
}

/// Independent `VPCMP*` predicate (`imm8[2:0]`) on signed or unsigned 64-bit values.
fn ref_cmp_pred_u64(a: u64, b: u64, imm8: u8) -> bool {
    match imm8 & 7 {
        0 => a == b,
        1 => a < b,
        2 => a <= b,
        3 => false,
        4 => a != b,
        5 => a >= b,
        6 => a > b,
        _ => true,
    }
}

fn ref_cmp_pred_i64(a: i64, b: i64, imm8: u8) -> bool {
    match imm8 & 7 {
        0 => a == b,
        1 => a < b,
        2 => a <= b,
        3 => false,
        4 => a != b,
        5 => a >= b,
        6 => a > b,
        _ => true,
    }
}

fn read_lane_u64(v: &[u8; 64], elem: ElemSz, i: usize) -> u64 {
    let eb = elem.bytes();
    let mut buf = [0u8; 8];
    buf[..eb].copy_from_slice(&v[i * eb..(i + 1) * eb]);
    u64::from_le_bytes(buf)
}

fn read_lane_i64(v: &[u8; 64], elem: ElemSz, i: usize) -> i64 {
    let raw = read_lane_u64(v, elem, i);
    match elem {
        ElemSz::B8 => (raw as u8 as i8) as i64,
        ElemSz::W16 => (raw as u16 as i16) as i64,
        ElemSz::D32 => (raw as u32 as i32) as i64,
        ElemSz::Q64 => raw as i64,
    }
}

fn write_lane_u64(v: &mut [u8; 64], elem: ElemSz, i: usize, val: u64) {
    let eb = elem.bytes();
    let raw = val.to_le_bytes();
    v[i * eb..(i + 1) * eb].copy_from_slice(&raw[..eb]);
}

/// Independent `VPSHLD*` (`left = true`) / `VPSHRD*` (`left = false`) lane kernel.
fn ref_concat_shift(left: bool, elem: ElemSz, hi: u64, lo: u64, cnt: usize) -> u64 {
    let bits = elem.bits();
    let r = cnt % bits;
    let mask: u128 = if bits == 64 {
        u64::MAX as u128
    } else {
        (1u128 << bits) - 1
    };
    let cat: u128 = (((hi as u128) & mask) << bits) | ((lo as u128) & mask);
    let shifted = if left {
        (cat << r) >> bits
    } else {
        cat >> r
    };
    (shifted & mask) as u64
}

/// Independent `VPMADD52LUQ` (`hi = false`) / `VPMADD52HUQ` (`hi = true`).
fn ref_vpmadd52(dst: [u8; 64], src1: [u8; 64], src2: [u8; 64], hi: bool, w: VecW) -> [u8; 64] {
    let d = zmm_to_u64(&dst);
    let a = zmm_to_u64(&src1);
    let b = zmm_to_u64(&src2);
    let mut out = [0u64; 8];
    let mask52: u128 = (1u128 << 52) - 1;
    for i in 0..(w.bytes() / 8) {
        let prod = ((a[i] as u128) & mask52) * ((b[i] as u128) & mask52);
        let slice = if hi {
            ((prod >> 52) & mask52) as u64
        } else {
            (prod & mask52) as u64
        };
        out[i] = d[i].wrapping_add(slice);
    }
    zmm_from_u64(out)
}

/// Independent `VPDPBUSD` / `VPDPBUSDS`.
fn ref_vpdpbusd(dst: [u8; 64], src1: [u8; 64], src2: [u8; 64], sat: bool, w: VecW) -> [u8; 64] {
    let d = zmm_to_u32(&dst);
    let mut out = [0u32; 16];
    for i in 0..(w.bytes() / 4) {
        let mut sum: i64 = (d[i] as i32) as i64;
        for j in 0..4 {
            let u = src1[4 * i + j] as i64;
            let s = (src2[4 * i + j] as i8) as i64;
            sum += u * s;
        }
        out[i] = if sat {
            sum.clamp(i32::MIN as i64, i32::MAX as i64) as i32 as u32
        } else {
            sum as i32 as u32
        };
    }
    zmm_from_u32(out)
}

/// Independent `VPDPWSSD` / `VPDPWSSDS`.
fn ref_vpdpwssd(dst: [u8; 64], src1: [u8; 64], src2: [u8; 64], sat: bool, w: VecW) -> [u8; 64] {
    let d = zmm_to_u32(&dst);
    let a = zmm_to_u16(&src1);
    let b = zmm_to_u16(&src2);
    let mut out = [0u32; 16];
    for i in 0..(w.bytes() / 4) {
        let mut sum: i64 = (d[i] as i32) as i64;
        for j in 0..2 {
            sum += (a[2 * i + j] as i16 as i64) * (b[2 * i + j] as i16 as i64);
        }
        out[i] = if sat {
            sum.clamp(i32::MIN as i64, i32::MAX as i64) as i32 as u32
        } else {
            sum as i32 as u32
        };
    }
    zmm_from_u32(out)
}

/// Independent `VPERM*` single-table permute.
fn ref_vperm(elem: ElemSz, w: VecW, idx: [u8; 64], tbl: [u8; 64]) -> [u8; 64] {
    let mut out = [0u8; 64];
    let n = w.bytes() / elem.bytes();
    for j in 0..n {
        let sel = (read_lane_u64(&idx, elem, j) as usize) % n;
        write_lane_u64(&mut out, elem, j, read_lane_u64(&tbl, elem, sel));
    }
    out
}

/// Independent `VPERMT2*` (`idx_is_dst = false`) / `VPERMI2*` (`idx_is_dst = true`).
fn ref_vperm2(
    idx_is_dst: bool,
    elem: ElemSz,
    w: VecW,
    dst: [u8; 64],
    src1: [u8; 64],
    src2: [u8; 64],
) -> [u8; 64] {
    let mut out = [0u8; 64];
    let n = w.bytes() / elem.bytes();
    let idx = if idx_is_dst { &dst } else { &src1 };
    let t0 = if idx_is_dst { &src1 } else { &dst };
    let t1 = &src2;
    for j in 0..n {
        let raw = (read_lane_u64(idx, elem, j) as usize) % (2 * n);
        let val = if raw < n {
            read_lane_u64(t0, elem, raw)
        } else {
            read_lane_u64(t1, elem, raw - n)
        };
        write_lane_u64(&mut out, elem, j, val);
    }
    out
}

/// Independent `VALIGND` / `VALIGNQ`.
fn ref_valign(elem: ElemSz, w: VecW, src1: [u8; 64], src2: [u8; 64], imm8: u8) -> [u8; 64] {
    let mut out = [0u8; 64];
    let n = w.bytes() / elem.bytes();
    let shift = (imm8 as usize) % n;
    for j in 0..n {
        let idx = j + shift;
        let val = if idx < n {
            read_lane_u64(&src2, elem, idx)
        } else {
            read_lane_u64(&src1, elem, idx - n)
        };
        write_lane_u64(&mut out, elem, j, val);
    }
    out
}

/// Independent `VSHUFI32X4` / `VSHUFI64X2`.
fn ref_vshufi(w: VecW, src1: [u8; 64], src2: [u8; 64], imm8: u8) -> [u8; 64] {
    let mut out = [0u8; 64];
    match w {
        VecW::W256 => {
            let s0 = (imm8 & 1) as usize;
            let s1 = ((imm8 >> 1) & 1) as usize;
            out[0..16].copy_from_slice(&src1[s0 * 16..s0 * 16 + 16]);
            out[16..32].copy_from_slice(&src2[s1 * 16..s1 * 16 + 16]);
        }
        VecW::W512 => {
            for i in 0..2 {
                let sel = ((imm8 >> (2 * i)) & 3) as usize;
                out[i * 16..i * 16 + 16].copy_from_slice(&src1[sel * 16..sel * 16 + 16]);
            }
            for i in 0..2 {
                let sel = ((imm8 >> (4 + 2 * i)) & 3) as usize;
                out[(2 + i) * 16..(2 + i) * 16 + 16]
                    .copy_from_slice(&src2[sel * 16..sel * 16 + 16]);
            }
        }
        VecW::W128 => {}
    }
    out
}

/// Independent `VPCOMPRESS*` dense gather (returns `(reg_result, dense_bytes)`).
fn ref_vpcompress(
    elem: ElemSz,
    w: VecW,
    k_idx: usize,
    zeroing: bool,
    k_val: u64,
    old_dst: [u8; 64],
    src: [u8; 64],
) -> ([u8; 64], Vec<u8>) {
    let eb = elem.bytes();
    let n = w.bytes() / eb;
    let mut dense = Vec::new();
    for j in 0..n {
        if k_idx == 0 || ((k_val >> j) & 1) != 0 {
            dense.extend_from_slice(&src[j * eb..(j + 1) * eb]);
        }
    }
    let cnt = dense.len() / eb;
    let mut out = [0u8; 64];
    for i in 0..n {
        if i < cnt {
            out[i * eb..(i + 1) * eb].copy_from_slice(&dense[i * eb..(i + 1) * eb]);
        } else if !zeroing {
            out[i * eb..(i + 1) * eb].copy_from_slice(&old_dst[i * eb..(i + 1) * eb]);
        }
    }
    (out, dense)
}

/// Independent `VPEXPAND*` scatter from dense source bytes.
fn ref_vpexpand(
    elem: ElemSz,
    w: VecW,
    k_idx: usize,
    zeroing: bool,
    k_val: u64,
    old_dst: [u8; 64],
    dense_src: &[u8],
) -> [u8; 64] {
    let eb = elem.bytes();
    let n = w.bytes() / eb;
    let mut out = [0u8; 64];
    let mut k = 0usize;
    for j in 0..n {
        if k_idx == 0 || ((k_val >> j) & 1) != 0 {
            out[j * eb..(j + 1) * eb].copy_from_slice(&dense_src[k * eb..(k + 1) * eb]);
            k += 1;
        } else if !zeroing {
            out[j * eb..(j + 1) * eb].copy_from_slice(&old_dst[j * eb..(j + 1) * eb]);
        }
    }
    out
}

// ============================================================================
// Oracle 1 — Native Physical Silicon VEX vs EVEX 128/256-bit Cross-Check
// ============================================================================

/// Build the Oracle 1 VEX-vs-EVEX 128/256-bit cross-check suite (110+ cases spanning moves, ALU,
/// bitwise, multiplies, min/max/abs, shifts, unpack/pack/ext, shuffles/permutes/broadcasts,
/// `VAES`, and `VPCLMULQDQ`).
pub fn build_vex_evex_cross_cases() -> Vec<VexEvexCrossCase> {
    let mut out = Vec::with_capacity(140);
    let mem_src: Vec<u8> = (0..64u8)
        .map(|i| i.wrapping_mul(0x2d).wrapping_add(0x13) ^ 0x85)
        .collect();
    // Small shift/index-friendly memory vector for shifts/shuffles/permutes.
    let mem_idx: Vec<u8> = (0..64u8).map(|i| (i.wrapping_mul(3) ^ 0x05) & 0x0f).collect();
    let fips_mem_32 = {
        let mut v = Vec::with_capacity(32);
        v.extend_from_slice(&FIPS197_K1);
        v.extend_from_slice(&FIPS197_K2);
        v
    };

    let mut push_rr = |family: &'static str,
                       name: &str,
                       vex: &str,
                       evex: &str,
                       dst: Option<usize>,
                       init_fn: &dyn Fn(&mut X86FullState),
                       mem_data: &[(u64, Vec<u8>)],
                       disasm: &[&str]| {
        let mut st = wave3b_state();
        init_fn(&mut st);
        out.push(VexEvexCrossCase {
            name: name.to_string(),
            family,
            vex_asm: vex.to_string(),
            evex_asm: evex.to_string(),
            dst_zmm: dst,
            initial: st,
            mem: mem_data.to_vec(),
            watch: default_watch(),
            disasm_expect: disasm.iter().map(|s| (*s).to_string()).collect(),
        });
    };

    let rich_data = |st: &mut X86FullState| {
        let mut a = [0u8; 64];
        let mut b = [0u8; 64];
        for i in 0..64 {
            a[i] = (i as u8).wrapping_mul(0x37).wrapping_add(0x81);
            b[i] = (i as u8).wrapping_mul(0x53).wrapping_add(0x47);
        }
        // Plant signed/unsigned extremes in lane 0..15.
        a[0] = 0x80;
        b[0] = 0x7f;
        a[1] = 0xff;
        b[1] = 0x01;
        a[2] = 0x00;
        b[2] = 0x80;
        a[3] = 0x7f;
        b[3] = 0x7f;
        st.set_zmm_bytes(1, a);
        st.set_zmm_bytes(2, b);
        st.set_zmm_bytes(9, a);
        st.set_zmm_bytes(10, b);
    };

    // 1. Moves: VMOVDQU{32,64}, VMOVDQA{32,64}, VMOVD, VMOVQ
    let move_specs: &[(&str, &str, &str, Option<usize>, &str)] = &[
        ("vmovdqu32_128_rr", "vmovdqu xmm0, xmm1", "vmovdqu32 xmm0, xmm1", Some(0), "vmovdqu32"),
        ("vmovdqu64_256_rr", "vmovdqu ymm0, ymm1", "vmovdqu64 ymm0, ymm1", Some(0), "vmovdqu64"),
        ("vmovdqu32_128_ld", "vmovdqu xmm0, xmmword ptr [rsi + 3]", "vmovdqu32 xmm0, xmmword ptr [rsi + 3]", Some(0), "vmovdqu32"),
        ("vmovdqu64_256_ld", "vmovdqu ymm0, ymmword ptr [rsi + 5]", "vmovdqu64 ymm0, ymmword ptr [rsi + 5]", Some(0), "vmovdqu64"),
        ("vmovdqu32_128_st", "vmovdqu xmmword ptr [rdi + 1], xmm1", "vmovdqu32 xmmword ptr [rdi + 1], xmm1", None, "vmovdqu32"),
        ("vmovdqu64_256_st", "vmovdqu ymmword ptr [rdi + 3], ymm1", "vmovdqu64 ymmword ptr [rdi + 3], ymm1", None, "vmovdqu64"),
        ("vmovdqa32_128_ld", "vmovdqa xmm0, xmmword ptr [rsi]", "vmovdqa32 xmm0, xmmword ptr [rsi]", Some(0), "vmovdqa32"),
        ("vmovdqa64_256_ld", "vmovdqa ymm0, ymmword ptr [rsi]", "vmovdqa64 ymm0, ymmword ptr [rsi]", Some(0), "vmovdqa64"),
        ("vmovdqa32_128_st", "vmovdqa xmmword ptr [rdi], xmm1", "vmovdqa32 xmmword ptr [rdi], xmm1", None, "vmovdqa32"),
        ("vmovdqa64_256_st", "vmovdqa ymmword ptr [rdi], ymm1", "vmovdqa64 ymmword ptr [rdi], ymm1", None, "vmovdqa64"),
        ("vmovd_to_xmm", "vmovd xmm0, eax", "{evex} vmovd xmm0, eax", Some(0), "vmovd"),
        ("vmovd_from_xmm", "vmovd eax, xmm1", "{evex} vmovd eax, xmm1", None, "vmovd"),
        ("vmovq_to_xmm", "vmovq xmm0, rax", "{evex} vmovq xmm0, rax", Some(0), "vmovq"),
        ("vmovq_from_xmm", "vmovq rax, xmm1", "{evex} vmovq rax, xmm1", None, "vmovq"),
        ("vmovq_xmm_rr", "vmovq xmm0, xmm1", "{evex} vmovq xmm0, xmm1", Some(0), "vmovq"),
        ("vmovq_xmm_ld", "vmovq xmm0, qword ptr [rsi + 8]", "{evex} vmovq xmm0, qword ptr [rsi + 8]", Some(0), "vmovq"),
        ("vmovq_xmm_st", "vmovq qword ptr [rdi + 8], xmm1", "{evex} vmovq qword ptr [rdi + 8], xmm1", None, "vmovq"),
    ];
    for &(name, vex, evex, dst, mnem) in move_specs {
        push_rr("wave3b_vex_evex_moves", name, vex, evex, dst, &rich_data, &[(SRC_ADDR, mem_src.clone())], &[mnem]);
    }

    // 2. Binary integer ALU (128 & 256)
    let bin_ops: &[&str] = &[
        "vpaddb", "vpaddw", "vpaddd", "vpaddq",
        "vpsubb", "vpsubw", "vpsubd", "vpsubq",
        "vpaddsb", "vpaddsw", "vpaddusb", "vpaddusw",
        "vpsubsb", "vpsubsw", "vpsubusb", "vpsubusw",
        "vpavgb", "vpavgw",
        "vpmullw", "vpmulld", "vpmulhw", "vpmulhuw", "vpmulhrsw",
        "vpmuldq", "vpmuludq", "vpmaddwd", "vpmaddubsw", "vpsadbw",
        "vpminsb", "vpminsw", "vpminsd", "vpminub", "vpminuw", "vpminud",
        "vpmaxsb", "vpmaxsw", "vpmaxsd", "vpmaxub", "vpmaxuw", "vpmaxud",
        "vpunpcklbw", "vpunpcklwd", "vpunpckldq", "vpunpcklqdq",
        "vpunpckhbw", "vpunpckhwd", "vpunpckhdq", "vpunpckhqdq",
        "vpacksswb", "vpackssdw", "vpackuswb", "vpackusdw",
        "vpshufb",
    ];
    for &op in bin_ops {
        for &(wtag, reg0, reg1, reg2) in &[("128", "xmm0", "xmm1", "xmm2"), ("256", "ymm8", "ymm9", "ymm10")] {
            let dst = if wtag == "128" { 0 } else { 8 };
            push_rr(
                "wave3b_vex_evex_alu",
                &format!("{op}_{wtag}"),
                &format!("{op} {reg0}, {reg1}, {reg2}"),
                &format!("{{evex}} {op} {reg0}, {reg1}, {reg2}"),
                Some(dst),
                &rich_data,
                &[],
                &[op],
            );
        }
    }

    // 3. Bitwise logic: VEX VPAND/VPANDN/VPOR/VPXOR vs EVEX VPANDD/Q, VPANDND/Q, VPORD/Q, VPXORD/Q
    for &(vex_op, evex_d, evex_q) in &[
        ("vpand", "vpandd", "vpandq"),
        ("vpandn", "vpandnd", "vpandnq"),
        ("vpor", "vpord", "vporq"),
        ("vpxor", "vpxord", "vpxorq"),
    ] {
        push_rr(
            "wave3b_vex_evex_logic",
            &format!("{evex_d}_128"),
            &format!("{vex_op} xmm0, xmm1, xmm2"),
            &format!("{evex_d} xmm0, xmm1, xmm2"),
            Some(0),
            &rich_data,
            &[],
            &[evex_d],
        );
        push_rr(
            "wave3b_vex_evex_logic",
            &format!("{evex_q}_256"),
            &format!("{vex_op} ymm8, ymm9, ymm10"),
            &format!("{evex_q} ymm8, ymm9, ymm10"),
            Some(8),
            &rich_data,
            &[],
            &[evex_q],
        );
    }

    // 4. Unary ops: VPABS*, VPMOVZX*, VPMOVSX*, VPSHUF*
    for &op in &["vpabsb", "vpabsw", "vpabsd"] {
        push_rr(
            "wave3b_vex_evex_unary",
            &format!("{op}_256"),
            &format!("{op} ymm0, ymm1"),
            &format!("{{evex}} {op} ymm0, ymm1"),
            Some(0),
            &rich_data,
            &[],
            &[op],
        );
    }
    for &op in &[
        "vpmovzxbw", "vpmovzxbd", "vpmovzxbq", "vpmovzxwd", "vpmovzxwq", "vpmovzxdq",
        "vpmovsxbw", "vpmovsxbd", "vpmovsxbq", "vpmovsxwd", "vpmovsxwq", "vpmovsxdq",
    ] {
        push_rr(
            "wave3b_vex_evex_ext",
            &format!("{op}_256"),
            &format!("{op} ymm0, xmm1"),
            &format!("{{evex}} {op} ymm0, xmm1"),
            Some(0),
            &rich_data,
            &[],
            &[op],
        );
    }
    for &(op, imm) in &[("vpshufd", "0x1b"), ("vpshufhw", "0xb4"), ("vpshuflw", "0x4e")] {
        push_rr(
            "wave3b_vex_evex_shuf",
            &format!("{op}_256"),
            &format!("{op} ymm0, ymm1, {imm}"),
            &format!("{{evex}} {op} ymm0, ymm1, {imm}"),
            Some(0),
            &rich_data,
            &[],
            &[op],
        );
    }

    // 5. Shifts (imm, reg-count, var) + VPALIGNR + VPERMD/VPERMQ + VPBROADCAST*
    let shift_imm_ops: &[(&str, &str)] = &[
        ("vpsllw", "5"), ("vpsrlw", "7"), ("vpsraw", "3"),
        ("vpslld", "13"), ("vpsrld", "19"), ("vpsrad", "11"),
        ("vpsllq", "37"), ("vpsrlq", "41"),
        ("vpslldq", "5"), ("vpsrldq", "7"),
    ];
    for &(op, cnt) in shift_imm_ops {
        push_rr(
            "wave3b_vex_evex_shift",
            &format!("{op}_imm_256"),
            &format!("{op} ymm0, ymm1, {cnt}"),
            &format!("{{evex}} {op} ymm0, ymm1, {cnt}"),
            Some(0),
            &rich_data,
            &[],
            &[op],
        );
    }
    let shift_reg_init = |st: &mut X86FullState| {
        rich_data(st);
        st.set_zmm_u64(2, [5, 0, 0, 0, 0, 0, 0, 0]);
    };
    for &op in &["vpsllw", "vpsrlw", "vpsraw", "vpslld", "vpsrld", "vpsrad", "vpsllq", "vpsrlq"] {
        push_rr(
            "wave3b_vex_evex_shift",
            &format!("{op}_reg_256"),
            &format!("{op} ymm0, ymm1, xmm2"),
            &format!("{{evex}} {op} ymm0, ymm1, xmm2"),
            Some(0),
            &shift_reg_init,
            &[],
            &[op],
        );
    }
    let var_shift_init = |st: &mut X86FullState| {
        rich_data(st);
        st.set_zmm_u64(2, [0x0000_0005_0000_0003, 0x0000_0025_0000_001f, 0x0000_0007_0000_0000, 0x0000_0040_0000_000d, 0, 0, 0, 0]);
    };
    for &op in &["vpsllvd", "vpsrlvd", "vpsravd", "vpsllvq", "vpsrlvq"] {
        push_rr(
            "wave3b_vex_evex_shift",
            &format!("{op}_256"),
            &format!("{op} ymm0, ymm1, ymm2"),
            &format!("{{evex}} {op} ymm0, ymm1, ymm2"),
            Some(0),
            &var_shift_init,
            &[],
            &[op],
        );
    }

    push_rr(
        "wave3b_vex_evex_shuf",
        "vpalignr_256",
        "vpalignr ymm0, ymm1, ymm2, 7",
        "{evex} vpalignr ymm0, ymm1, ymm2, 7",
        Some(0),
        &rich_data,
        &[],
        &["vpalignr"],
    );
    let perm_init = |st: &mut X86FullState| {
        rich_data(st);
        st.set_zmm_bytes(1, {
            let mut b = [0u8; 64];
            for i in 0..16 {
                b[4 * i..4 * i + 4].copy_from_slice(&(((i * 3 + 1) & 7) as u32).to_le_bytes());
            }
            b
        });
    };
    push_rr(
        "wave3b_vex_evex_perm",
        "vpermd_256",
        "vpermd ymm0, ymm1, ymm2",
        "{evex} vpermd ymm0, ymm1, ymm2",
        Some(0),
        &perm_init,
        &[(SRC_ADDR, mem_idx.clone())],
        &["vpermd"],
    );
    push_rr(
        "wave3b_vex_evex_perm",
        "vpermq_imm_256",
        "vpermq ymm0, ymm1, 0x93",
        "{evex} vpermq ymm0, ymm1, 0x93",
        Some(0),
        &rich_data,
        &[],
        &["vpermq"],
    );
    for &(op, mem_ty) in &[
        ("vpbroadcastb", "byte ptr [rsi + 1]"),
        ("vpbroadcastw", "word ptr [rsi + 2]"),
        ("vpbroadcastd", "dword ptr [rsi + 4]"),
        ("vpbroadcastq", "qword ptr [rsi + 8]"),
    ] {
        push_rr(
            "wave3b_vex_evex_bcast",
            &format!("{op}_reg_256"),
            &format!("{op} ymm0, xmm1"),
            &format!("{{evex}} {op} ymm0, xmm1"),
            Some(0),
            &rich_data,
            &[],
            &[op],
        );
        push_rr(
            "wave3b_vex_evex_bcast",
            &format!("{op}_mem_256"),
            &format!("{op} ymm0, {mem_ty}"),
            &format!("{{evex}} {op} ymm0, {mem_ty}"),
            Some(0),
            &rich_data,
            &[(SRC_ADDR, mem_src.clone())],
            &[op],
        );
    }

    // 6. Crypto (128 & 256): VAESENC/ENCLAST/DEC/DECLAST, VPCLMULQDQ
    let fips_init = |st: &mut X86FullState| {
        let mut a = [0u8; 64];
        let mut b = [0u8; 64];
        a[0..16].copy_from_slice(&FIPS197_S0);
        a[16..32].copy_from_slice(&FIPS197_S1);
        b[0..16].copy_from_slice(&FIPS197_K1);
        b[16..32].copy_from_slice(&FIPS197_K2);
        st.set_zmm_bytes(1, a);
        st.set_zmm_bytes(2, b);
    };
    for &op in &["vaesenc", "vaesenclast", "vaesdec", "vaesdeclast"] {
        push_rr(
            "wave3b_vex_evex_crypto",
            &format!("{op}_128_rr"),
            &format!("{op} xmm0, xmm1, xmm2"),
            &format!("{{evex}} {op} xmm0, xmm1, xmm2"),
            Some(0),
            &fips_init,
            &[],
            &[op],
        );
        push_rr(
            "wave3b_vex_evex_crypto",
            &format!("{op}_256_rm"),
            &format!("{op} ymm0, ymm1, ymmword ptr [rsi]"),
            &format!("{{evex}} {op} ymm0, ymm1, ymmword ptr [rsi]"),
            Some(0),
            &fips_init,
            &[(SRC_ADDR, fips_mem_32.clone())],
            &[op],
        );
    }
    for &(itag, imm) in &[("00", "0x00"), ("01", "0x01"), ("10", "0x10"), ("11", "0x11")] {
        push_rr(
            "wave3b_vex_evex_crypto",
            &format!("vpclmulqdq_256_{itag}"),
            &format!("vpclmulqdq ymm0, ymm1, ymm2, {imm}"),
            &format!("{{evex}} vpclmulqdq ymm0, ymm1, ymm2, {imm}"),
            Some(0),
            &rich_data,
            &[],
            &["vpclmul"],
        );
    }
    push_rr(
        "wave3b_vex_evex_crypto",
        "vpclmulqdq_128_rm",
        "vpclmulqdq xmm0, xmm1, xmmword ptr [rsi], 0x10",
        "{evex} vpclmulqdq xmm0, xmm1, xmmword ptr [rsi], 0x10",
        Some(0),
        &rich_data,
        &[(SRC_ADDR, mem_src)],
        &["vpclmul"],
    );

    out
}

// ============================================================================
// Oracle 2 — Disassembler Encoding Verification (`/usr/bin/objdump`)
// ============================================================================

/// Result of running Oracle 2 (`/usr/bin/objdump -D -b binary -m i386:x86-64`).
#[derive(Debug, Default)]
pub struct ObjdumpVerifyReport {
    pub skipped: bool,
    pub total_checked: usize,
    pub failures: Vec<String>,
}

/// Verify every `(name, bytes, expected_tokens)` entry decodes cleanly as a single instruction via
/// `/usr/bin/objdump -D -b binary -m i386:x86-64 --insn-width=15`. Gracefully skips if `objdump`
/// is unavailable.
pub fn verify_encodings_with_objdump(
    items: &[(String, Vec<u8>, Vec<String>)],
) -> Result<ObjdumpVerifyReport> {
    let objdump = Path::new("/usr/bin/objdump");
    let objdump_path = if objdump.is_file() {
        objdump.to_path_buf()
    } else if let Ok(p) = which::which("objdump") {
        p
    } else {
        return Ok(ObjdumpVerifyReport {
            skipped: true,
            ..Default::default()
        });
    };

    if items.is_empty() {
        return Ok(ObjdumpVerifyReport::default());
    }

    // Place each instruction at 16-byte stride (x86-64 max instruction length is 15 bytes),
    // padded with 0x90 (NOP), so one `objdump` invocation verifies all cases with exact boundaries.
    const STRIDE: usize = 16;
    let mut blob = vec![0x90u8; items.len() * STRIDE];
    for (i, (name, bytes, _)) in items.iter().enumerate() {
        if bytes.is_empty() || bytes.len() > 15 {
            bail!("invalid x86-64 instruction length {} for `{name}`", bytes.len());
        }
        blob[i * STRIDE..i * STRIDE + bytes.len()].copy_from_slice(bytes);
    }

    let tmp = tempfile::tempdir().context("create tempdir for objdump")?;
    let bin_path = tmp.path().join("wave3b_insns.bin");
    fs::write(&bin_path, &blob).context("write wave3b_insns.bin")?;

    let out = Command::new(&objdump_path)
        .args([
            "-D",
            "-b",
            "binary",
            "-m",
            "i386:x86-64",
            "--insn-width=15",
        ])
        .arg(&bin_path)
        .output()
        .with_context(|| format!("run {}", objdump_path.display()))?;
    if !out.status.success() {
        bail!(
            "objdump failed ({}): {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // Parse offset -> (decoded_bytes, disasm_text) from objdump output.
    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut decoded: BTreeMap<usize, (Vec<u8>, String)> = BTreeMap::new();
    for line in stdout.lines() {
        let Some((addr_part, rest)) = line.split_once(':') else {
            continue;
        };
        let addr_str = addr_part.trim();
        let Ok(offset) = usize::from_str_radix(addr_str, 16) else {
            continue;
        };
        let rest = rest.trim_start_matches('\t');
        let (hex_part, asm_part) = match rest.split_once('\t') {
            Some((h, a)) => (h, a.trim()),
            None => (rest, ""),
        };
        let mut bs = Vec::new();
        let mut ok = true;
        for tok in hex_part.split_whitespace() {
            if tok.len() == 2
                && let Ok(b) = u8::from_str_radix(tok, 16)
            {
                bs.push(b);
            } else {
                ok = false;
                break;
            }
        }
        if ok && !bs.is_empty() {
            decoded.insert(offset, (bs, asm_part.to_string()));
        }
    }

    let mut report = ObjdumpVerifyReport {
        skipped: false,
        total_checked: items.len(),
        failures: Vec::new(),
    };

    for (i, (name, bytes, expect_tokens)) in items.iter().enumerate() {
        let base = i * STRIDE;
        let Some((dec_bytes, disasm)) = decoded.get(&base) else {
            report.failures.push(format!(
                "`{name}` (bytes={}): missing disassembly entry at offset 0x{base:x}",
                format_hex(bytes)
            ));
            continue;
        };
        if dec_bytes != bytes {
            report.failures.push(format!(
                "`{name}`: byte length/content mismatch — expected {} got {} (disasm=`{disasm}`)",
                format_hex(bytes),
                format_hex(dec_bytes)
            ));
            continue;
        }
        if disasm.is_empty() || disasm.contains("(bad)") || disasm.starts_with(".byte") {
            report.failures.push(format!(
                "`{name}` (bytes={}): objdump rejected encoding (`{disasm}`)",
                format_hex(bytes)
            ));
            continue;
        }
        let disasm_lc = disasm.to_ascii_lowercase();
        for tok in expect_tokens {
            let tok_lc = tok.to_ascii_lowercase();
            if !disasm_lc.contains(&tok_lc) {
                report.failures.push(format!(
                    "`{name}` (bytes={}): objdump `{disasm}` missing expected token `{tok}`",
                    format_hex(bytes)
                ));
            }
        }
    }

    Ok(report)
}

// ============================================================================
// Oracle 3 — Independent Pure-Rust Intel SDM Rev. 093 Reference Cases
// ============================================================================

/// Build all Oracle 3 independent SDM Rev. 093 reference test cases across every Wave 3B
/// instruction family (opmasks, EVEX moves & fault suppression, EVEX ALU + compressed `disp8*N`,
/// `VPTERNLOG`/`VPBLENDM`, compare/test/mask-cvt, permutes/rotates/lane-xfer/broadcast/compress/
/// expand, `CD`/`IFMA`/`VBMI2`/`BITALG`/`VPOPCNTDQ`/`VNNI`, and 512-bit `VAES`/`VPCLMULQDQ`/
/// `GFNI`).
pub fn build_wave3b_sdm_ref_cases() -> Vec<Wave3bRefCase> {
    let mut cases = Vec::with_capacity(320);
    add_opmask_ref_cases(&mut cases);
    add_evex_move_and_fault_ref_cases(&mut cases);
    add_evex_alu_and_disp8_ref_cases(&mut cases);
    add_ternlog_blend_ref_cases(&mut cases);
    add_cmp_and_mask_cvt_ref_cases(&mut cases);
    add_perm_rotate_ce_ref_cases(&mut cases);
    add_subext_and_crypto_ref_cases(&mut cases);
    cases
}

fn push_ok_case(
    cases: &mut Vec<Wave3bRefCase>,
    family: &'static str,
    name: impl Into<String>,
    asm: impl Into<String>,
    initial: X86FullState,
    mem: Vec<(u64, Vec<u8>)>,
    watch: Vec<(u64, usize)>,
    mut expected: X86FullState,
    mem_writes: &[(u64, Vec<u8>)],
    disasm: &[&str],
    expect_len: Option<usize>,
) {
    seed_watched_mem(&mut expected, &mem, &watch);
    for (addr, data) in mem_writes {
        write_watched_bytes(&mut expected, *addr, data);
    }
    let mut tc = Wave3bRefCase::asm(family, name, asm, initial, Wave3bExpected::Ok(Box::new(expected)))
        .with_disasm(disasm);
    tc.mem = mem;
    tc.watch = watch;
    tc.expect_len = expect_len;
    cases.push(tc);
}

// ----------------------------------------------------------------------------
// 3a. VEX Opmask Instructions (`KMOV*`, `KAND*`, `KANDN*`, `KOR*`, `KXNOR*`,
//     `KXOR*`, `KADD*`, `KNOT*`, `KSHIFT{L,R}*`, `KORTEST*`, `KTEST*`)
// ----------------------------------------------------------------------------
fn add_opmask_ref_cases(cases: &mut Vec<Wave3bRefCase>) {
    let fam = "wave3b_opmask";
    let w = default_watch();
    let mem_k = vec![(SRC_ADDR, 0x89ab_cdef_1234_5678u64.to_le_bytes().to_vec())];

    let widths: &[(&str, &str, u64, usize, &str, &str)] = &[
        ("b", "byte ptr", 0xff, 8, "eax", "kmovb"),
        ("w", "word ptr", 0xffff, 16, "eax", "kmovw"),
        ("d", "dword ptr", 0xffff_ffff, 32, "eax", "kmovd"),
        ("q", "qword ptr", u64::MAX, 64, "rax", "kmovq"),
    ];

    for &(sfx, ptr_ty, mask, bits, gpr_name, mnem) in widths {
        // KMOV k2, k6 (reg-reg, verifies upper-bit zeroing!)
        {
            let st = wave3b_state();
            let mut exp = st.clone();
            exp.set_k(2, st.get_k(6) & mask);
            push_ok_case(
                cases, fam, format!("kmov{sfx}_kk"), format!("kmov{sfx} k2, k6"),
                st, vec![], w.clone(), exp, &[], &[mnem, "%k6", "%k2"], None,
            );
        }
        // KMOV k3, [rsi] (mem -> k)
        {
            let st = wave3b_state();
            let mut exp = st.clone();
            exp.set_k(3, 0x89ab_cdef_1234_5678u64 & mask);
            push_ok_case(
                cases, fam, format!("kmov{sfx}_km"), format!("kmov{sfx} k3, {ptr_ty} [rsi]"),
                st, mem_k.clone(), w.clone(), exp, &[], &[mnem, "%k3"], None,
            );
        }
        // KMOV [rdi], k6 (k -> mem)
        {
            let st = wave3b_state();
            let val = st.get_k(6) & mask;
            let nbytes = bits / 8;
            let written = val.to_le_bytes()[..nbytes].to_vec();
            let exp = st.clone();
            push_ok_case(
                cases, fam, format!("kmov{sfx}_mk"), format!("kmov{sfx} {ptr_ty} [rdi], k6"),
                st, vec![], w.clone(), exp, &[(DST_ADDR, written)], &[mnem, "%k6"], None,
            );
        }
        // KMOV k4, r32/r64 (gpr -> k, high GPR R12/R12D too!)
        {
            let st = wave3b_state();
            let mut exp = st.clone();
            exp.set_k(4, st.base.gpr(reg::RAX) & mask);
            push_ok_case(
                cases, fam, format!("kmov{sfx}_kr"), format!("kmov{sfx} k4, {gpr_name}"),
                st, vec![], w.clone(), exp, &[], &[mnem, "%k4"], None,
            );
        }
        // KMOV r32/r64, k6 (k -> gpr, MUST zero-extend full 64-bit GPR!)
        {
            let st = wave3b_state();
            let mut exp = st.clone();
            let gpr_dst = if sfx == "q" { "r12" } else { "r12d" };
            exp.base.set_gpr(reg::R12, st.get_k(6) & mask);
            push_ok_case(
                cases, fam, format!("kmov{sfx}_rk_zext"), format!("kmov{sfx} {gpr_dst}, k6"),
                st, vec![], w.clone(), exp, &[], &[mnem, "%k6"], None,
            );
        }

        // Binary opmask ALU: KAND, KANDN, KOR, KXNOR, KXOR, KADD
        let a_val = 0xf0ca_1234_5a5a_a55au64;
        let b_val = 0x0f35_8765_3c3c_c3c3u64;
        let a = a_val & mask;
        let b = b_val & mask;
        let bin_specs: &[(&str, u64)] = &[
            ("kand", a & b),
            ("kandn", (!a) & b & mask),
            ("kor", a | b),
            ("kxnor", (!(a ^ b)) & mask),
            ("kxor", a ^ b),
            ("kadd", a.wrapping_add(b) & mask),
        ];
        for &(op, res) in bin_specs {
            let mut st = wave3b_state();
            st.set_k(1, a_val);
            st.set_k(2, b_val);
            let mut exp = st.clone();
            exp.set_k(5, res);
            let mn = format!("{op}{sfx}");
            push_ok_case(
                cases, fam, format!("{mn}_rrr"), format!("{mn} k5, k1, k2"),
                st, vec![], w.clone(), exp, &[], &[&mn, "%k5"], None,
            );
        }

        // KNOT
        {
            let mut st = wave3b_state();
            st.set_k(1, a_val);
            let mut exp = st.clone();
            exp.set_k(5, (!a) & mask);
            let mn = format!("knot{sfx}");
            push_ok_case(
                cases, fam, format!("{mn}_rr"), format!("{mn} k5, k1"),
                st, vec![], w.clone(), exp, &[], &[&mn, "%k5"], None,
            );
        }

        // KSHIFTL / KSHIFTR (cnt = 0, 3, width-1, width -> 0, 255 -> 0)
        for &cnt in &[0usize, 3, bits - 1, bits, 255] {
            let mut st = wave3b_state();
            st.set_k(1, a_val);
            let mut exp_l = st.clone();
            let res_l = if cnt >= bits { 0 } else { (a << cnt) & mask };
            exp_l.set_k(5, res_l);
            let mnl = format!("kshiftl{sfx}");
            push_ok_case(
                cases, fam, format!("{mnl}_cnt{cnt}"), format!("{mnl} k5, k1, {cnt}"),
                st.clone(), vec![], w.clone(), exp_l, &[], &[&mnl], None,
            );

            let mut exp_r = st.clone();
            let res_r = if cnt >= bits { 0 } else { a >> cnt };
            exp_r.set_k(5, res_r);
            let mnr = format!("kshiftr{sfx}");
            push_ok_case(
                cases, fam, format!("{mnr}_cnt{cnt}"), format!("{mnr} k5, k1, {cnt}"),
                st, vec![], w.clone(), exp_r, &[], &[&mnr], None,
            );
        }

        // KORTEST: zero (ZF=1,CF=0), all-ones (ZF=0,CF=1), partial (ZF=0,CF=0), DF preserved!
        let kortest_vecs: &[(&str, u64, u64, bool, bool, bool)] = &[
            ("zero", 0, 0, true, false, true),
            ("allones", 0x5555_5555_5555_5555, 0xaaaa_aaaa_aaaa_aaaa, false, true, false),
            ("partial", 0x01, 0x02, false, false, true),
        ];
        for &(tag, k1v, k2v, zf, cf, df) in kortest_vecs {
            let mut st = wave3b_state();
            // Put non-zero upper bits above width to verify width masking!
            st.set_k(1, k1v | (!mask));
            st.set_k(2, k2v | (!mask));
            st.base.rflags = RFLAGS_DEFAULT | RFLAGS_OF | RFLAGS_SF | RFLAGS_AF | RFLAGS_PF
                | if df { RFLAGS_DF } else { 0 };
            let mut exp = st.clone();
            exp.base.rflags = RFLAGS_DEFAULT
                | if df { RFLAGS_DF } else { 0 }
                | if zf { RFLAGS_ZF } else { 0 }
                | if cf { RFLAGS_CF } else { 0 };
            let mn = format!("kortest{sfx}");
            push_ok_case(
                cases, fam, format!("{mn}_{tag}"), format!("{mn} k1, k2"),
                st, vec![], w.clone(), exp, &[], &[&mn], None,
            );
        }

        // KTEST: test all 4 (ZF,CF) combinations + asymmetric CF operand order (`k2 & ~k1 == 0`)!
        let ktest_vecs: &[(&str, u64, u64, bool, bool)] = &[
            ("both_zero", 0x00, 0x00, true, true),
            ("disjoint", 0x0f, 0x30, true, false),
            ("k2_subset_k1", 0x3f, 0x0f, false, true),  // k2 & k1 != 0, k2 & ~k1 == 0 -> ZF=0, CF=1
            ("k1_subset_k2", 0x0f, 0x3f, false, false), // k2 & k1 != 0, k2 & ~k1 != 0 -> ZF=0, CF=0
        ];
        for &(tag, k1v, k2v, zf, cf) in ktest_vecs {
            let mut st = wave3b_state();
            st.set_k(1, k1v | (!mask));
            st.set_k(2, k2v | (!mask));
            st.base.rflags = RFLAGS_DEFAULT | RFLAGS_OF | RFLAGS_SF | RFLAGS_AF | RFLAGS_PF | RFLAGS_DF;
            let mut exp = st.clone();
            exp.base.rflags = RFLAGS_DEFAULT | RFLAGS_DF
                | if zf { RFLAGS_ZF } else { 0 }
                | if cf { RFLAGS_CF } else { 0 };
            let mn = format!("ktest{sfx}");
            push_ok_case(
                cases, fam, format!("{mn}_{tag}"), format!("{mn} k1, k2"),
                st, vec![], w.clone(), exp, &[], &[&mn], None,
            );
        }
    }

    // KMOV memory #PF checks (read & write at X86_DATA_END)
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, X86_DATA_END);
        cases.push(
            Wave3bRefCase::asm(fam, "kmovq_load_pf", "kmovq k1, qword ptr [rsi]", st, Wave3bExpected::Fault(X86FaultKind::Unmapped))
                .with_disasm(&["kmovq"]),
        );
    }
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RDI, X86_DATA_END);
        cases.push(
            Wave3bRefCase::asm(fam, "kmovw_store_pf", "kmovw word ptr [rdi], k1", st, Wave3bExpected::Fault(X86FaultKind::Unmapped))
                .with_disasm(&["kmovw"]),
        );
    }
}

// ----------------------------------------------------------------------------
// 3b. EVEX Moves (`VMOVDQU{8,16,32,64}`, `VMOVDQA{32,64}`, `VMOVD`, `VMOVQ`),
//     Alignment `#GP`, and `#PF` Fault Suppression vs Non-Suppression
// ----------------------------------------------------------------------------
fn add_evex_move_and_fault_ref_cases(cases: &mut Vec<Wave3bRefCase>) {
    let fam = "wave3b_evex_moves";
    let w = default_watch();
    let payload: Vec<u8> = (0..64u8).map(|i| i.wrapping_mul(0x1d).wrapping_add(0x41)).collect();
    let payload_arr: [u8; 64] = payload.clone().try_into().unwrap();
    let mem_src = vec![(SRC_ADDR, payload.clone())];

    // 512-bit VMOVDQU{8,16,32,64} & VMOVDQA{32,64} with {k1} merging, {k1}{z} zeroing, zmm16..31
    for &(mnem, elem, aligned) in &[
        ("vmovdqu8", ElemSz::B8, false),
        ("vmovdqu16", ElemSz::W16, false),
        ("vmovdqu32", ElemSz::D32, false),
        ("vmovdqu64", ElemSz::Q64, false),
        ("vmovdqa32", ElemSz::D32, true),
        ("vmovdqa64", ElemSz::Q64, true),
    ] {
        // Masked load merge {k1} into zmm20
        {
            let st = wave3b_state();
            let mut exp = st.clone();
            let res = ref_apply_evex_mask(VecW::W512, elem, 1, false, st.get_k(1), st.get_zmm_bytes(20), payload_arr);
            exp.set_zmm_bytes(20, res);
            let off_expr = if aligned { "[rsi]" } else { "[rsi]" };
            push_ok_case(
                cases, fam, format!("{mnem}_512_ld_merge"),
                format!("{mnem} zmm20{{k1}}, zmmword ptr {off_expr}"),
                st, mem_src.clone(), w.clone(), exp, &[], &[mnem, "%zmm20{%k1}"], None,
            );
        }
        // Masked load zeroing {k2}{z} into zmm21
        {
            let st = wave3b_state();
            let mut exp = st.clone();
            let res = ref_apply_evex_mask(VecW::W512, elem, 2, true, st.get_k(2), st.get_zmm_bytes(21), payload_arr);
            exp.set_zmm_bytes(21, res);
            push_ok_case(
                cases, fam, format!("{mnem}_512_ld_zero"),
                format!("{mnem} zmm21{{k2}}{{z}}, zmmword ptr [rsi]"),
                st, mem_src.clone(), w.clone(), exp, &[], &[mnem, "%zmm21{%k2}{z}"], None,
            );
        }
        // Masked store {k1} from zmm24 to [rdi] (pre-seed [rdi] with 0xCC to verify inactive lanes untouched!)
        {
            let st = wave3b_state();
            let init_dst = vec![0xccu8; 64];
            let src_bytes = st.get_zmm_bytes(24);
            let mut expected_dst = init_dst.clone();
            let eb = elem.bytes();
            let k1 = st.get_k(1);
            for i in 0..(64 / eb) {
                if ((k1 >> i) & 1) != 0 {
                    expected_dst[i * eb..(i + 1) * eb].copy_from_slice(&src_bytes[i * eb..(i + 1) * eb]);
                }
            }
            let exp = st.clone();
            push_ok_case(
                cases, fam, format!("{mnem}_512_st_mask"),
                format!("{mnem} zmmword ptr [rdi]{{k1}}, zmm24"),
                st, vec![(DST_ADDR, init_dst)], w.clone(), exp, &[(DST_ADDR, expected_dst)],
                &[mnem, "%zmm24", "{%k1}"], None,
            );
        }
    }

    // 128-bit & 256-bit EVEX zero-extension above VL on zmm16..31 (e.g. vmovdqu32 xmm18{k1}, zmmword -> xmm19)
    {
        let st = wave3b_state();
        let mut exp = st.clone();
        let res = ref_apply_evex_mask(VecW::W128, ElemSz::D32, 1, false, st.get_k(1), st.get_zmm_bytes(18), st.get_zmm_bytes(29));
        exp.set_zmm_bytes(18, res);
        push_ok_case(
            cases, fam, "vmovdqu32_128_zmm18_merge_zeros_hi",
            "vmovdqu32 xmm18{k1}, xmm29",
            st, vec![], w.clone(), exp, &[], &["vmovdqu32", "%xmm29", "%xmm18{%k1}"], None,
        );
    }

    // Alignment #GP checks for VMOVDQA32/64 (128/256/512) — even when k1 == 0!
    for &(name, asm, off, k1_val) in &[
        ("vmovdqa32_512_unaligned_ld_gp", "vmovdqa32 zmm0, zmmword ptr [rsi + 32]", 32u64, 0xffffu64),
        ("vmovdqa64_512_unaligned_ld_k0mask_gp", "vmovdqa64 zmm0{k1}, zmmword ptr [rsi + 8]", 8, 0),
        ("vmovdqa32_512_unaligned_st_gp", "vmovdqa32 zmmword ptr [rdi + 16]{k1}, zmm0", 16, 0),
        ("vmovdqa64_256_unaligned_ld_gp", "vmovdqa64 ymm0, ymmword ptr [rsi + 16]", 16, 0xff),
        ("vmovdqa32_128_unaligned_ld_gp", "vmovdqa32 xmm0, xmmword ptr [rsi + 4]", 4, 0xf),
    ] {
        let _ = off;
        let mut st = wave3b_state();
        st.set_k(1, k1_val);
        cases.push(
            Wave3bRefCase::asm(fam, name, asm, st, Wave3bExpected::Fault(X86FaultKind::Other))
                .with_disasm(&["vmovdqa"]),
        );
    }

    // Masked #PF fault suppression vs non-suppression right at the page boundary `X86_DATA_END`!
    // Put 32 mapped bytes at `[X86_DATA_END - 32 .. X86_DATA_END)`.
    let boundary_addr = X86_DATA_END - 32;
    let boundary_watch = vec![(boundary_addr, 32)];
    let boundary_bytes: Vec<u8> = (0..32u8).map(|i| 0x90u8.wrapping_add(i)).collect();

    // 1) Masked load across page boundary: k1 = 0x00FF (low 8 dwords mapped) -> MUST SUCCEED!
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, boundary_addr);
        st.set_k(1, 0x00ff);
        let mut loaded = [0u8; 64];
        loaded[..32].copy_from_slice(&boundary_bytes);
        let mut exp = st.clone();
        let res = ref_apply_evex_mask(VecW::W512, ElemSz::D32, 1, false, 0x00ff, st.get_zmm_bytes(16), loaded);
        exp.set_zmm_bytes(16, res);
        push_ok_case(
            cases, fam, "vmovdqu32_512_masked_ld_fault_suppress_ok",
            "vmovdqu32 zmm16{k1}, zmmword ptr [rsi]",
            st, vec![(boundary_addr, boundary_bytes.clone())], boundary_watch.clone(), exp, &[],
            &["vmovdqu32", "%zmm16{%k1}"], None,
        );
    }
    // 2) Masked load across page boundary: k1 = 0x0100 (lane 8 at X86_DATA_END unmapped!) -> MUST #PF!
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, boundary_addr);
        st.set_k(1, 0x0100);
        cases.push(
            Wave3bRefCase::asm(
                fam, "vmovdqu32_512_masked_ld_active_unmapped_pf",
                "vmovdqu32 zmm16{k1}, zmmword ptr [rsi]",
                st, Wave3bExpected::Fault(X86FaultKind::Unmapped),
            )
            .with_disasm(&["vmovdqu32"]),
        );
    }
    // 3) Masked zeroing load at completely unmapped X86_DATA_END with k1 = 0 -> MUST SUCCEED (all 0)!
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, X86_DATA_END);
        st.set_k(1, 0);
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, [0u8; 64]);
        push_ok_case(
            cases, fam, "vmovdqu32_512_masked_ld_zero_k0_fault_suppress_ok",
            "vmovdqu32 zmm16{k1}{z}, zmmword ptr [rsi]",
            st, vec![], w.clone(), exp, &[], &["vmovdqu32", "{z}"], None,
        );
    }
    // 4) Masked store across page boundary: k1 = 0x0055 (even lanes in low 8 mapped) -> MUST SUCCEED!
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RDI, boundary_addr);
        st.set_k(1, 0x0055);
        let src = st.get_zmm_bytes(17);
        let mut expected_mem = boundary_bytes.clone();
        for i in 0..8 {
            if ((0x0055u64 >> i) & 1) != 0 {
                expected_mem[4 * i..4 * i + 4].copy_from_slice(&src[4 * i..4 * i + 4]);
            }
        }
        let exp = st.clone();
        push_ok_case(
            cases, fam, "vmovdqu32_512_masked_st_fault_suppress_ok",
            "vmovdqu32 zmmword ptr [rdi]{k1}, zmm17",
            st, vec![(boundary_addr, boundary_bytes.clone())], boundary_watch.clone(), exp,
            &[(boundary_addr, expected_mem)], &["vmovdqu32", "{%k1}"], None,
        );
    }
    // 5) Masked store across page boundary with active unmapped lane (k1 = 0x0100) -> MUST #PF!
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RDI, boundary_addr);
        st.set_k(1, 0x0100);
        cases.push(
            Wave3bRefCase::asm(
                fam, "vmovdqu32_512_masked_st_active_unmapped_pf",
                "vmovdqu32 zmmword ptr [rdi]{k1}, zmm17",
                st, Wave3bExpected::Fault(X86FaultKind::Unmapped),
            )
            .with_disasm(&["vmovdqu32"]),
        );
    }
    // 6) Broadcast fault suppression (Full op, k1 = 0 at unmapped X86_DATA_END -> MUST SUCCEED; k1 = 1 -> MUST #PF!)
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, X86_DATA_END);
        st.set_k(1, 0);
        let exp = st.clone();
        push_ok_case(
            cases, fam, "vpaddd_512_bcst_k0_fault_suppress_ok",
            "vpaddd zmm16{k1}, zmm17, dword ptr [rsi]{1to16}",
            st, vec![], w.clone(), exp, &[], &["vpaddd", "{1to16}"], None,
        );
    }
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, X86_DATA_END);
        st.set_k(1, 1);
        cases.push(
            Wave3bRefCase::asm(
                fam, "vpaddd_512_bcst_k1_unmapped_pf",
                "vpaddd zmm16{k1}, zmm17, dword ptr [rsi]{1to16}",
                st, Wave3bExpected::Fault(X86FaultKind::Unmapped),
            )
            .with_disasm(&["vpaddd", "{1to16}"]),
        );
    }
    // 7a) Non-fault-suppressing op: Type E6NF `VEXTRACTI*` masked store to unwritable memory MUST #PF
    //     even when `k1 == 0` (no fault suppression per Intel SDM Vol. 2A Table 2-45 / Vol. 2C)!
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RDI, X86_DATA_END);
        st.set_k(1, 0);
        cases.push(
            Wave3bRefCase::asm(
                fam,
                "vextracti64x2_512_mem_k0_no_fault_suppress_pf",
                "vextracti64x2 xmmword ptr [rdi]{k1}, zmm17, 3",
                st.clone(),
                Wave3bExpected::Fault(X86FaultKind::Unmapped),
            )
            .with_disasm(&["vextracti64x2"]),
        );
        cases.push(
            Wave3bRefCase::asm(
                fam,
                "vextracti32x4_512_mem_k0_no_fault_suppress_pf",
                "vextracti32x4 xmmword ptr [rdi]{k1}, zmm17, 2",
                st,
                Wave3bExpected::Fault(X86FaultKind::Unmapped),
            )
            .with_disasm(&["vextracti32x4"]),
        );
    }
    // 7b) Type E4.nb `VPAVGB`/`VPAVGW`: masked load from unreadable memory suppresses `#PF` when
    //     masked off (`k1 == 0`), and faults `#PF` when active (`k1 != 0`).
    for &(mnem, tag) in &[("vpavgb", "vpavgb"), ("vpavgw", "vpavgw")] {
        let mut st0 = wave3b_state();
        st0.base.set_gpr(reg::RSI, X86_DATA_END);
        st0.set_k(1, 0);
        let exp0 = st0.clone();
        push_ok_case(
            cases,
            fam,
            format!("{tag}_512_k0_fault_suppress_ok"),
            format!("{mnem} zmm16{{k1}}, zmm17, zmmword ptr [rsi]"),
            st0,
            vec![],
            w.clone(),
            exp0,
            &[],
            &[mnem],
            None,
        );

        let mut st1 = wave3b_state();
        st1.base.set_gpr(reg::RSI, X86_DATA_END);
        st1.set_k(1, 1);
        cases.push(
            Wave3bRefCase::asm(
                fam,
                format!("{tag}_512_k1_unmapped_pf"),
                format!("{mnem} zmm16{{k1}}, zmm17, zmmword ptr [rsi]"),
                st1,
                Wave3bExpected::Fault(X86FaultKind::Unmapped),
            )
            .with_disasm(&[mnem]),
        );
    }
    // 7c) Type E6 `VPBROADCAST*`/`VBROADCASTI*` (OR-folded copy mask fault suppression):
    //     suppresses `#PF` when all destination lanes reading a source element are masked off,
    //     and faults `#PF` when ANY replicated copy lane reading that element is active!
    {
        // VPBROADCASTD k1=0 at unmapped X86_DATA_END -> MUST SUCCEED; k1=(1<<15) -> MUST #PF!
        let mut st0 = wave3b_state();
        st0.base.set_gpr(reg::RSI, X86_DATA_END);
        st0.set_k(1, 0);
        let exp0 = st0.clone();
        push_ok_case(
            cases,
            fam,
            "vpbroadcastd_512_k0_fault_suppress_ok",
            "vpbroadcastd zmm16{k1}, dword ptr [rsi]",
            st0,
            vec![],
            w.clone(),
            exp0,
            &[],
            &["vpbroadcastd"],
            None,
        );

        let mut st1 = wave3b_state();
        st1.base.set_gpr(reg::RSI, X86_DATA_END);
        st1.set_k(1, 1u64 << 15);
        cases.push(
            Wave3bRefCase::asm(
                fam,
                "vpbroadcastd_512_k_hi_copy_active_pf",
                "vpbroadcastd zmm16{k1}, dword ptr [rsi]",
                st1,
                Wave3bExpected::Fault(X86FaultKind::Unmapped),
            )
            .with_disasm(&["vpbroadcastd"]),
        );

        // VBROADCASTI32X4 straddling page end: [X86_DATA_END - 8 .. X86_DATA_END) mapped (elems 0,1),
        // [X86_DATA_END .. X86_DATA_END + 8) unmapped (elems 2,3).
        // k1 = 0x3333 activates lanes {0,1, 4,5, 8,9, 12,13} -> only elems 0,1 read -> SUCCEEDS!
        let mut st_straddle = wave3b_state();
        st_straddle.base.set_gpr(reg::RSI, X86_DATA_END - 8);
        st_straddle.set_k(1, 0x3333);
        let mapped_chunk = [0x11u8, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88];
        let mut raw_bcast = [0u8; 64];
        for copy in 0..4 {
            raw_bcast[copy * 16..copy * 16 + 8].copy_from_slice(&mapped_chunk);
        }
        let exp_z16 = ref_apply_evex_mask(
            VecW::W512,
            ElemSz::D32,
            1,
            false,
            0x3333,
            st_straddle.get_zmm_bytes(16),
            raw_bcast,
        );
        let mut exp_straddle = st_straddle.clone();
        exp_straddle.set_zmm_bytes(16, exp_z16);
        push_ok_case(
            cases,
            fam,
            "vbroadcasti32x4_512_straddle_or_mask_suppress_ok",
            "vbroadcasti32x4 zmm16{k1}, xmmword ptr [rsi]",
            st_straddle,
            vec![(X86_DATA_END - 8, mapped_chunk.to_vec())],
            w.clone(),
            exp_straddle,
            &[],
            &["vbroadcasti32x4"],
            None,
        );

        // Same straddling address, but k1 = (1 << 14) activates copy 3 elem 2 (unmapped!) -> #PF!
        let mut st_straddle_pf = wave3b_state();
        st_straddle_pf.base.set_gpr(reg::RSI, X86_DATA_END - 8);
        st_straddle_pf.set_k(1, 1u64 << 14);
        cases.push(
            Wave3bRefCase::asm(
                fam,
                "vbroadcasti32x4_512_straddle_copy3_elem2_pf",
                "vbroadcasti32x4 zmm16{k1}, xmmword ptr [rsi]",
                st_straddle_pf,
                Wave3bExpected::Fault(X86FaultKind::Unmapped),
            )
            .with_disasm(&["vbroadcasti32x4"]),
        );

        // VBROADCASTI64X2 k1=0 at unmapped -> SUCCEEDS; k1=(1<<7) -> #PF!
        let mut st_q0 = wave3b_state();
        st_q0.base.set_gpr(reg::RSI, X86_DATA_END);
        st_q0.set_k(1, 0);
        let exp_q0 = st_q0.clone();
        push_ok_case(
            cases,
            fam,
            "vbroadcasti64x2_512_k0_fault_suppress_ok",
            "vbroadcasti64x2 zmm16{k1}, xmmword ptr [rsi]",
            st_q0,
            vec![],
            w.clone(),
            exp_q0,
            &[],
            &["vbroadcasti64x2"],
            None,
        );
        let mut st_q1 = wave3b_state();
        st_q1.base.set_gpr(reg::RSI, X86_DATA_END);
        st_q1.set_k(1, 1u64 << 7);
        cases.push(
            Wave3bRefCase::asm(
                fam,
                "vbroadcasti64x2_512_k_hi_copy_active_pf",
                "vbroadcasti64x2 zmm16{k1}, xmmword ptr [rsi]",
                st_q1,
                Wave3bExpected::Fault(X86FaultKind::Unmapped),
            )
            .with_disasm(&["vbroadcasti64x2"]),
        );
    }

    // EVEX VMOVD / VMOVQ on high register XMM16..31 (verifies bits [511:32] / [511:64] zeroed!)
    {
        let st = wave3b_state();
        let mut exp = st.clone();
        exp.set_zmm_u64(16, [st.base.gpr(reg::RAX) & 0xffff_ffff, 0, 0, 0, 0, 0, 0, 0]);
        push_ok_case(
            cases, fam, "evex_vmovd_xmm16_eax", "vmovd xmm16, eax",
            st, vec![], w.clone(), exp, &[], &["vmovd", "%xmm16"], None,
        );
    }
    {
        let st = wave3b_state();
        let mut exp = st.clone();
        exp.base.set_gpr(reg::R12, st.get_zmm_u64(19)[0] & 0xffff_ffff);
        push_ok_case(
            cases, fam, "evex_vmovd_r12d_xmm19", "vmovd r12d, xmm19",
            st, vec![], w.clone(), exp, &[], &["vmovd", "%xmm19"], None,
        );
    }
    {
        let st = wave3b_state();
        let mut exp = st.clone();
        exp.set_zmm_u64(22, [st.base.gpr(reg::R12), 0, 0, 0, 0, 0, 0, 0]);
        push_ok_case(
            cases, fam, "evex_vmovq_xmm22_r12", "vmovq xmm22, r12",
            st, vec![], w.clone(), exp, &[], &["vmovq", "%xmm22"], None,
        );
    }
    {
        let st = wave3b_state();
        let mut exp = st.clone();
        exp.set_zmm_u64(23, [st.get_zmm_u64(24)[0], 0, 0, 0, 0, 0, 0, 0]);
        push_ok_case(
            cases, fam, "evex_vmovq_xmm23_xmm24", "vmovq xmm23, xmm24",
            st, vec![], w.clone(), exp, &[], &["vmovq", "%xmm23", "%xmm24"], None,
        );
    }
}

// ----------------------------------------------------------------------------
// 3c. EVEX 128/256/512 Integer ALU + `{k1}{z}` + `{1toN}` + `zmm16..31` +
//     ALL 10 Compressed `disp8*N` Tuple Types (`mod = 01`)
// ----------------------------------------------------------------------------
fn add_evex_alu_and_disp8_ref_cases(cases: &mut Vec<Wave3bRefCase>) {
    let fam = "wave3b_evex_alu";
    let w = default_watch();

    // Rich 512-bit operands in zmm16 (dst), zmm17 (src1), zmm18 (src2).
    let mut a_d = [0u32; 16];
    let mut b_d = [0u32; 16];
    for i in 0..16 {
        a_d[i] = 0x7fff_fff8u32.wrapping_add((i as u32).wrapping_mul(0x1357_9bdf));
        b_d[i] = 0x8000_0003u32.wrapping_add((i as u32).wrapping_mul(0x2468_ace1));
    }
    let a_bytes = zmm_from_u32(a_d);
    let b_bytes = zmm_from_u32(b_d);
    let a_q = zmm_to_u64(&a_bytes);

    // 512-bit VPADDD with {k1}{z} + zmm16/zmm17/zmm18
    {
        let mut st = wave3b_state();
        st.set_zmm_bytes(17, a_bytes);
        st.set_zmm_bytes(18, b_bytes);
        let mut raw = [0u32; 16];
        for i in 0..16 {
            raw[i] = a_d[i].wrapping_add(b_d[i]);
        }
        let res = ref_apply_evex_mask(VecW::W512, ElemSz::D32, 1, true, st.get_k(1), st.get_zmm_bytes(16), zmm_from_u32(raw));
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, res);
        push_ok_case(
            cases, fam, "vpaddd_512_zmm16_17_18_k1z",
            "vpaddd zmm16{k1}{z}, zmm17, zmm18",
            st, vec![], w.clone(), exp, &[], &["vpaddd", "%zmm18", "%zmm17", "%zmm16{%k1}{z}"], None,
        );
    }

    // 512-bit VPMULLQ (AVX512DQ) with {k2} merging and {1to8} broadcast
    {
        let mut st = wave3b_state();
        st.set_zmm_bytes(17, a_bytes);
        let bcst_q = 0x0000_0003_89ab_cdefu64;
        let mut raw = [0u64; 8];
        for i in 0..8 {
            raw[i] = a_q[i].wrapping_mul(bcst_q);
        }
        let res = ref_apply_evex_mask(VecW::W512, ElemSz::Q64, 2, false, st.get_k(2), st.get_zmm_bytes(16), zmm_from_u64(raw));
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, res);
        push_ok_case(
            cases, fam, "vpmullq_512_bcst_1to8_k2",
            "vpmullq zmm16{k2}, zmm17, qword ptr [rsi]{1to8}",
            st, vec![(SRC_ADDR, bcst_q.to_le_bytes().to_vec())], w.clone(), exp, &[],
            &["vpmullq", "{1to8}", "%zmm16{%k2}"], None,
        );
    }

    // 512-bit VPMINSQ / VPMAXSQ / VPMINUQ / VPMAXUQ / VPABSQ / VPSRAQ (AVX-512 new 64-bit ops!)
    {
        let mut st = wave3b_state();
        let qa = [0u64, 1, u64::MAX, i64::MIN as u64, i64::MAX as u64, 0x8000_0000_0000_0001, 0x7fff_ffff_ffff_fffe, 0x1234_5678_9abc_def0];
        let qb = [1u64, 0, 0, i64::MAX as u64, i64::MIN as u64, u64::MAX, 0, 0xfedc_ba98_7654_3210];
        st.set_zmm_u64(17, qa);
        st.set_zmm_u64(18, qb);

        let min_s: [u64; 8] = std::array::from_fn(|i| if (qa[i] as i64) < (qb[i] as i64) { qa[i] } else { qb[i] });
        let max_s: [u64; 8] = std::array::from_fn(|i| if (qa[i] as i64) > (qb[i] as i64) { qa[i] } else { qb[i] });
        let min_u: [u64; 8] = std::array::from_fn(|i| qa[i].min(qb[i]));
        let max_u: [u64; 8] = std::array::from_fn(|i| qa[i].max(qb[i]));
        let abs_q: [u64; 8] = std::array::from_fn(|i| (qa[i] as i64).wrapping_abs() as u64);
        let sra_q_imm: [u64; 8] = std::array::from_fn(|i| ((qa[i] as i64) >> 13) as u64);
        let sra_q_big: [u64; 8] = std::array::from_fn(|i| if (qa[i] as i64) < 0 { u64::MAX } else { 0 });

        for &(name, asm, raw, mnem) in &[
            ("vpminsq_512", "vpminsq zmm16, zmm17, zmm18", min_s, "vpminsq"),
            ("vpmaxsq_512", "vpmaxsq zmm16, zmm17, zmm18", max_s, "vpmaxsq"),
            ("vpminuq_512", "vpminuq zmm16, zmm17, zmm18", min_u, "vpminuq"),
            ("vpmaxuq_512", "vpmaxuq zmm16, zmm17, zmm18", max_u, "vpmaxuq"),
            ("vpabsq_512", "vpabsq zmm16, zmm17", abs_q, "vpabsq"),
            ("vpsraq_512_imm13", "vpsraq zmm16, zmm17, 13", sra_q_imm, "vpsraq"),
            ("vpsraq_512_imm64", "vpsraq zmm16, zmm17, 64", sra_q_big, "vpsraq"),
        ] {
            let mut exp = st.clone();
            exp.set_zmm_u64(16, raw);
            push_ok_case(cases, fam, name, asm, st.clone(), vec![], w.clone(), exp, &[], &[mnem], None);
        }

        // VPSRAVQ (variable 64-bit arithmetic right shift)
        let cnts = [0u64, 1, 63, 64, 100, 7, 31, 65];
        let mut st_v = st.clone();
        st_v.set_zmm_u64(18, cnts);
        let srav_q: [u64; 8] = std::array::from_fn(|i| {
            if cnts[i] >= 64 {
                if (qa[i] as i64) < 0 { u64::MAX } else { 0 }
            } else {
                ((qa[i] as i64) >> cnts[i]) as u64
            }
        });
        let mut exp_v = st_v.clone();
        exp_v.set_zmm_u64(16, srav_q);
        push_ok_case(
            cases, fam, "vpsravq_512", "vpsravq zmm16, zmm17, zmm18",
            st_v, vec![], w.clone(), exp_v, &[], &["vpsravq"], None,
        );
    }

    // 512-bit VPSLLVW / VPSRLVW / VPSRAVW (AVX512BW variable word shifts)
    {
        let mut st = wave3b_state();
        let wa: [u16; 32] = std::array::from_fn(|i| 0x8001u16.wrapping_add((i as u16).wrapping_mul(0x1337)));
        let wc: [u16; 32] = std::array::from_fn(|i| (i as u16) % 20); // includes >= 16!
        st.set_zmm_bytes(17, zmm_from_u16(wa));
        st.set_zmm_bytes(18, zmm_from_u16(wc));
        let sll: [u16; 32] = std::array::from_fn(|i| if wc[i] >= 16 { 0 } else { wa[i] << wc[i] });
        let srl: [u16; 32] = std::array::from_fn(|i| if wc[i] >= 16 { 0 } else { wa[i] >> wc[i] });
        let sra: [u16; 32] = std::array::from_fn(|i| if wc[i] >= 16 { if (wa[i] as i16) < 0 { u16::MAX } else { 0 } } else { ((wa[i] as i16) >> wc[i]) as u16 });
        for &(name, asm, raw, mnem) in &[
            ("vpsllvw_512", "vpsllvw zmm16, zmm17, zmm18", sll, "vpsllvw"),
            ("vpsrlvw_512", "vpsrlvw zmm16, zmm17, zmm18", srl, "vpsrlvw"),
            ("vpsravw_512", "vpsravw zmm16, zmm17, zmm18", sra, "vpsravw"),
        ] {
            let mut exp = st.clone();
            exp.set_zmm_bytes(16, zmm_from_u16(raw));
            push_ok_case(cases, fam, name, asm, st.clone(), vec![], w.clone(), exp, &[], &[mnem], None);
        }
    }

    // 512-bit VPANDD/Q, VPANDND/Q, VPORD/Q, VPXORD/Q with {k1}{z} + {1to16}/{1to8}
    {
        let mut st = wave3b_state();
        st.set_zmm_bytes(17, a_bytes);
        let bcst_d = 0xa5a5_5a5au32;
        let mut raw = [0u32; 16];
        for i in 0..16 {
            raw[i] = (!a_d[i]) & bcst_d;
        }
        let res = ref_apply_evex_mask(VecW::W512, ElemSz::D32, 1, true, st.get_k(1), st.get_zmm_bytes(16), zmm_from_u32(raw));
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, res);
        push_ok_case(
            cases, fam, "vpandnd_512_bcst_k1z",
            "vpandnd zmm16{k1}{z}, zmm17, dword ptr [rsi]{1to16}",
            st, vec![(SRC_ADDR, bcst_d.to_le_bytes().to_vec())], w.clone(), exp, &[],
            &["vpandnd", "{1to16}", "{z}"], None,
        );
    }

    // 512-bit VPADDB / VPSUBW with {k1} merging on 64-byte / 32-word lanes
    {
        let mut st = wave3b_state();
        st.set_zmm_bytes(17, a_bytes);
        st.set_zmm_bytes(18, b_bytes);
        let raw_b: [u8; 64] = std::array::from_fn(|i| a_bytes[i].wrapping_add(b_bytes[i]));
        let res = ref_apply_evex_mask(VecW::W512, ElemSz::B8, 1, false, st.get_k(1), st.get_zmm_bytes(16), raw_b);
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, res);
        push_ok_case(
            cases, fam, "vpaddb_512_k1_merge",
            "vpaddb zmm16{k1}, zmm17, zmm18",
            st, vec![], w.clone(), exp, &[], &["vpaddb", "%zmm16{%k1}"], None,
        );
    }

    // ---- Comprehensive Compressed `disp8*N` Scaling Matrix (mod = 01, ALL 10 Tuple Types!) ----
    // Fill `[X86_DATA_BASE .. X86_DATA_BASE + 0x200)` with unique position-dependent bytes so any
    // wrong disp8*N multiplier reads completely different bytes!
    let base_disp = X86_DATA_BASE + 0x80; // allows negative `-64` (`0x40`) and positive `+64` (`0xC0`)!
    let disp_mem_bytes: Vec<u8> = (0..0x180usize)
        .map(|i| ((i as u8).wrapping_mul(0x3b).wrapping_add(0x17)) ^ ((i >> 3) as u8))
        .collect();
    let disp_mem = vec![(X86_DATA_BASE, disp_mem_bytes.clone())];
    let slice_at = |va: u64, n: usize| -> &[u8] {
        let off = (va - X86_DATA_BASE) as usize;
        &disp_mem_bytes[off..off + n]
    };

    // 1. Full (non-bcst, N=64 for 512, N=32 for 256, N=16 for 128) -> 7 bytes (4 EVEX + 1 op + 1 modrm + 1 disp8)!
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, base_disp);
        st.set_zmm_bytes(17, a_bytes);
        let m64: [u8; 64] = slice_at(base_disp + 64, 64).try_into().unwrap();
        let md = zmm_to_u32(&m64);
        let raw: [u32; 16] = std::array::from_fn(|i| a_d[i].wrapping_add(md[i]));
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, zmm_from_u32(raw));
        push_ok_case(
            cases, "wave3b_disp8", "disp8_full_512_pos64",
            "vpaddd zmm16, zmm17, zmmword ptr [rsi + 64]",
            st, disp_mem.clone(), w.clone(), exp, &[], &["vpaddd", "0x40(%rsi)"], Some(7),
        );
    }
    // 2. Full (bcst, N=4 for D32, N=8 for Q64) -> 7 bytes!
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, base_disp);
        st.set_zmm_bytes(17, a_bytes);
        let dval = u32::from_le_bytes(slice_at(base_disp + 4, 4).try_into().unwrap());
        let raw: [u32; 16] = std::array::from_fn(|i| a_d[i].wrapping_add(dval));
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, zmm_from_u32(raw));
        push_ok_case(
            cases, "wave3b_disp8", "disp8_full_bcst_d32_pos4",
            "vpaddd zmm16, zmm17, dword ptr [rsi + 4]{1to16}",
            st, disp_mem.clone(), w.clone(), exp, &[], &["vpaddd", "0x4(%rsi){1to16}"], Some(7),
        );
    }
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, base_disp);
        st.set_zmm_bytes(17, a_bytes);
        let qval = u64::from_le_bytes(slice_at(base_disp - 8, 8).try_into().unwrap());
        let raw: [u64; 8] = std::array::from_fn(|i| a_q[i].wrapping_add(qval));
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, zmm_from_u64(raw));
        push_ok_case(
            cases, "wave3b_disp8", "disp8_full_bcst_q64_neg8",
            "vpaddq zmm16, zmm17, qword ptr [rsi - 8]{1to8}",
            st, disp_mem.clone(), w.clone(), exp, &[], &["vpaddq", "-0x8(%rsi){1to8}"], Some(7),
        );
    }
    // 3. Full Mem (negative disp8 = -1 -> -64 bytes!) -> 7 bytes!
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, base_disp);
        let m64: [u8; 64] = slice_at(base_disp - 64, 64).try_into().unwrap();
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, m64);
        push_ok_case(
            cases, "wave3b_disp8", "disp8_fullmem_512_neg64",
            "vmovdqu32 zmm16, zmmword ptr [rsi - 64]",
            st, disp_mem.clone(), w.clone(), exp, &[], &["vmovdqu32", "-0x40(%rsi)"], Some(7),
        );
    }
    // 4. Half Mem (VPMOVZXBW 512: N = 32) -> 7 bytes!
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, base_disp);
        let m32 = slice_at(base_disp + 32, 32);
        let raw: [u16; 32] = std::array::from_fn(|i| m32[i] as u16);
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, zmm_from_u16(raw));
        push_ok_case(
            cases, "wave3b_disp8", "disp8_halfmem_512_pos32",
            "vpmovzxbw zmm16, ymmword ptr [rsi + 32]",
            st, disp_mem.clone(), w.clone(), exp, &[], &["vpmovzxbw", "0x20(%rsi)"], Some(7),
        );
    }
    // 5. Quarter Mem (VPMOVSXBD 512: N = 16) -> 7 bytes!
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, base_disp);
        let m16 = slice_at(base_disp + 16, 16);
        let raw: [u32; 16] = std::array::from_fn(|i| (m16[i] as i8) as i32 as u32);
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, zmm_from_u32(raw));
        push_ok_case(
            cases, "wave3b_disp8", "disp8_quartermem_512_pos16",
            "vpmovsxbd zmm16, xmmword ptr [rsi + 16]",
            st, disp_mem.clone(), w.clone(), exp, &[], &["vpmovsxbd", "0x10(%rsi)"], Some(7),
        );
    }
    // 6. Eighth Mem (VPMOVSXBQ 512: N = 8) -> 7 bytes!
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, base_disp);
        let m8 = slice_at(base_disp + 8, 8);
        let raw: [u64; 8] = std::array::from_fn(|i| (m8[i] as i8) as i64 as u64);
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, zmm_from_u64(raw));
        push_ok_case(
            cases, "wave3b_disp8", "disp8_eighthmem_512_pos8",
            "vpmovsxbq zmm16, qword ptr [rsi + 8]",
            st, disp_mem.clone(), w.clone(), exp, &[], &["vpmovsxbq", "0x8(%rsi)"], Some(7),
        );
    }
    // 7. Tuple1 Scalar (VPBROADCASTB/W/D/Q: N = 1, 2, 4, 8) -> 7 bytes!
    for &(name, asm, elem, off, disp_tok) in &[
        ("disp8_tuple1_b_pos1", "vpbroadcastb zmm16, byte ptr [rsi + 1]", ElemSz::B8, 1u64, "0x1(%rsi)"),
        ("disp8_tuple1_w_pos2", "vpbroadcastw zmm16, word ptr [rsi + 2]", ElemSz::W16, 2, "0x2(%rsi)"),
        ("disp8_tuple1_d_pos4", "vpbroadcastd zmm16, dword ptr [rsi + 4]", ElemSz::D32, 4, "0x4(%rsi)"),
        ("disp8_tuple1_q_pos8", "vpbroadcastq zmm16, qword ptr [rsi + 8]", ElemSz::Q64, 8, "0x8(%rsi)"),
    ] {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, base_disp);
        let chunk = slice_at(base_disp + off, elem.bytes());
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, ref_broadcast_chunk(chunk, VecW::W512));
        push_ok_case(
            cases, "wave3b_disp8", name, asm,
            st, disp_mem.clone(), w.clone(), exp, &[], &["vpbroadcast", disp_tok], Some(7),
        );
    }
    // 8. Tuple2 (VBROADCASTI32X2 N=8, VBROADCASTI64X2 N=16) -> 7 bytes!
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, base_disp);
        let chunk = slice_at(base_disp + 8, 8);
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, ref_broadcast_chunk(chunk, VecW::W512));
        push_ok_case(
            cases, "wave3b_disp8", "disp8_tuple2_i32x2_pos8",
            "vbroadcasti32x2 zmm16, qword ptr [rsi + 8]",
            st, disp_mem.clone(), w.clone(), exp, &[], &["vbroadcasti32x2", "0x8(%rsi)"], Some(7),
        );
    }
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, base_disp);
        let chunk = slice_at(base_disp + 16, 16);
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, ref_broadcast_chunk(chunk, VecW::W512));
        push_ok_case(
            cases, "wave3b_disp8", "disp8_tuple2_i64x2_pos16",
            "vbroadcasti64x2 zmm16, xmmword ptr [rsi + 16]",
            st, disp_mem.clone(), w.clone(), exp, &[], &["vbroadcasti64x2", "0x10(%rsi)"], Some(7),
        );
    }
    // 9. Tuple4 (VBROADCASTI32X4 N=16, VBROADCASTI64X4 N=32) & Tuple8 (VBROADCASTI32X8 N=32) -> 7 bytes!
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, base_disp);
        let chunk = slice_at(base_disp + 16, 16);
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, ref_broadcast_chunk(chunk, VecW::W512));
        push_ok_case(
            cases, "wave3b_disp8", "disp8_tuple4_i32x4_pos16",
            "vbroadcasti32x4 zmm16, xmmword ptr [rsi + 16]",
            st, disp_mem.clone(), w.clone(), exp, &[], &["vbroadcasti32x4", "0x10(%rsi)"], Some(7),
        );
    }
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, base_disp);
        let chunk = slice_at(base_disp + 32, 32);
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, ref_broadcast_chunk(chunk, VecW::W512));
        push_ok_case(
            cases, "wave3b_disp8", "disp8_tuple8_i32x8_pos32",
            "vbroadcasti32x8 zmm16, ymmword ptr [rsi + 32]",
            st, disp_mem.clone(), w.clone(), exp, &[], &["vbroadcasti32x8", "0x20(%rsi)"], Some(7),
        );
    }
    // 10. Mem128 (VPSLLD 512 with xmmword ptr [rsi + 16]: N = 16 even at VL=512!) -> 7 bytes!
    {
        let mut st = wave3b_state();
        st.base.set_gpr(reg::RSI, base_disp);
        st.set_zmm_bytes(17, a_bytes);
        let mut m_shift = disp_mem_bytes.clone();
        // Write shift count = 5 at base_disp + 16 (offset 0x90).
        let off = (base_disp + 16 - X86_DATA_BASE) as usize;
        m_shift[off..off + 8].copy_from_slice(&5u64.to_le_bytes());
        let raw: [u32; 16] = std::array::from_fn(|i| a_d[i] << 5);
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, zmm_from_u32(raw));
        push_ok_case(
            cases, "wave3b_disp8", "disp8_mem128_vpslld_512_pos16",
            "vpslld zmm16, zmm17, xmmword ptr [rsi + 16]",
            st, vec![(X86_DATA_BASE, m_shift)], w.clone(), exp, &[],
            &["vpslld", "0x10(%rsi)"], Some(7),
        );
    }
}

// ----------------------------------------------------------------------------
// 3d. `VPTERNLOGD/Q` & `VPBLENDMB/W/D/Q`
// ----------------------------------------------------------------------------
fn add_ternlog_blend_ref_cases(cases: &mut Vec<Wave3bRefCase>) {
    let fam = "wave3b_ternlog_blend";
    let w = default_watch();

    // VPTERNLOGD & VPTERNLOGQ across 7 truth tables + {k1}{z} + {1to16}/{1to8}
    let tern_imms: &[(&str, u8)] = &[
        ("zero_00", 0x00),
        ("ones_ff", 0xff),
        ("xor3_96", 0x96),
        ("mux_ca", 0xca),
        ("maj_e8", 0xe8),
        ("chi_d2", 0xd2),
        ("notc_55", 0x55),
    ];
    for &(tag, imm) in tern_imms {
        let st = wave3b_state();
        let raw = ref_vpternlog(st.get_zmm_bytes(20), st.get_zmm_bytes(21), st.get_zmm_bytes(22), imm, VecW::W512);
        let mut exp = st.clone();
        exp.set_zmm_bytes(20, raw);
        push_ok_case(
            cases, fam, format!("vpternlogd_512_{tag}"),
            format!("vpternlogd zmm20, zmm21, zmm22, 0x{imm:02x}"),
            st, vec![], w.clone(), exp, &[], &["vpternlogd"], None,
        );
    }
    // VPTERNLOGQ with {k1}{z} and {1to8} broadcast!
    {
        let st = wave3b_state();
        let bcst_q = 0xdead_beef_cafe_1234u64;
        let b_vec = ref_broadcast_elem(ElemSz::Q64, bcst_q, VecW::W512);
        let raw = ref_vpternlog(st.get_zmm_bytes(20), st.get_zmm_bytes(21), b_vec, 0x96, VecW::W512);
        let res = ref_apply_evex_mask(VecW::W512, ElemSz::Q64, 1, true, st.get_k(1), st.get_zmm_bytes(20), raw);
        let mut exp = st.clone();
        exp.set_zmm_bytes(20, res);
        push_ok_case(
            cases, fam, "vpternlogq_512_bcst_k1z_96",
            "vpternlogq zmm20{k1}{z}, zmm21, qword ptr [rsi]{1to8}, 0x96",
            st, vec![(SRC_ADDR, bcst_q.to_le_bytes().to_vec())], w.clone(), exp, &[],
            &["vpternlogq", "{1to8}", "{z}"], None,
        );
    }
    // VPTERNLOGD 128-bit & 256-bit (upper bits zeroed)
    {
        let st = wave3b_state();
        let raw = ref_vpternlog(st.get_zmm_bytes(20), st.get_zmm_bytes(21), st.get_zmm_bytes(22), 0xe8, VecW::W256);
        let res = ref_apply_evex_mask(VecW::W256, ElemSz::D32, 2, false, st.get_k(2), st.get_zmm_bytes(20), raw);
        let mut exp = st.clone();
        exp.set_zmm_bytes(20, res);
        push_ok_case(
            cases, fam, "vpternlogd_256_k2_merge",
            "vpternlogd ymm20{k2}, ymm21, ymm22, 0xe8",
            st, vec![], w.clone(), exp, &[], &["vpternlogd", "%ymm20{%k2}"], None,
        );
    }

    // VPBLENDM{B,W,D,Q}: MUST merge from SRC1 (zmm21), NOT old dst (zmm20), on inactive lanes!
    for &(mnem, elem) in &[
        ("vpblendmb", ElemSz::B8),
        ("vpblendmw", ElemSz::W16),
        ("vpblendmd", ElemSz::D32),
        ("vpblendmq", ElemSz::Q64),
    ] {
        // Merging {k1} -> inactive lanes come from SRC1 (zmm21), NOT old dst (zmm20)!
        {
            let st = wave3b_state();
            let res = ref_apply_evex_mask(
                VecW::W512, elem, 1, false, st.get_k(1),
                st.get_zmm_bytes(21), // SRC1!
                st.get_zmm_bytes(22), // SRC2!
            );
            let mut exp = st.clone();
            exp.set_zmm_bytes(20, res);
            push_ok_case(
                cases, fam, format!("{mnem}_512_k1_merge_from_src1"),
                format!("{mnem} zmm20{{k1}}, zmm21, zmm22"),
                st, vec![], w.clone(), exp, &[], &[mnem, "%zmm20{%k1}"], None,
            );
        }
        // Zeroing {k2}{z} -> inactive lanes become 0!
        {
            let st = wave3b_state();
            let res = ref_apply_evex_mask(
                VecW::W512, elem, 2, true, st.get_k(2),
                st.get_zmm_bytes(21),
                st.get_zmm_bytes(22),
            );
            let mut exp = st.clone();
            exp.set_zmm_bytes(20, res);
            push_ok_case(
                cases, fam, format!("{mnem}_512_k2z"),
                format!("{mnem} zmm20{{k2}}{{z}}, zmm21, zmm22"),
                st, vec![], w.clone(), exp, &[], &[mnem, "{z}"], None,
            );
        }
        // Unmasked (k0) -> selects SRC2!
        {
            let st = wave3b_state();
            let mut exp = st.clone();
            exp.set_zmm_bytes(20, st.get_zmm_bytes(22));
            push_ok_case(
                cases, fam, format!("{mnem}_512_unmasked"),
                format!("{mnem} zmm20, zmm21, zmm22"),
                st, vec![], w.clone(), exp, &[], &[mnem], None,
            );
        }
    }
    // VPBLENDMD with {1to16} broadcast
    {
        let st = wave3b_state();
        let bcst_d = 0x1234_5678u32;
        let b_vec = ref_broadcast_elem(ElemSz::D32, bcst_d as u64, VecW::W512);
        let res = ref_apply_evex_mask(VecW::W512, ElemSz::D32, 1, false, st.get_k(1), st.get_zmm_bytes(21), b_vec);
        let mut exp = st.clone();
        exp.set_zmm_bytes(20, res);
        push_ok_case(
            cases, fam, "vpblendmd_512_bcst_k1",
            "vpblendmd zmm20{k1}, zmm21, dword ptr [rsi]{1to16}",
            st, vec![(SRC_ADDR, bcst_d.to_le_bytes().to_vec())], w.clone(), exp, &[],
            &["vpblendmd", "{1to16}"], None,
        );
    }
}

// ----------------------------------------------------------------------------
// 3e. Compare / Test / Vector↔Mask Conversions
// ----------------------------------------------------------------------------
fn add_cmp_and_mask_cvt_ref_cases(cases: &mut Vec<Wave3bRefCase>) {
    let fam = "wave3b_cmp_mask";
    let w = default_watch();

    // Construct boundary-rich 512-bit vectors (signed/unsigned min/max, equal, lt, gt, 0, all-1s).
    let mut v1 = [0u8; 64];
    let mut v2 = [0u8; 64];
    let pat_a: [u8; 8] = [0x00, 0x01, 0x7f, 0x80, 0xff, 0x55, 0xaa, 0x80];
    let pat_b: [u8; 8] = [0x00, 0x02, 0x80, 0x7f, 0x00, 0xaa, 0x55, 0x80];
    for i in 0..64 {
        v1[i] = pat_a[i % 8] ^ ((i / 8) as u8);
        v2[i] = pat_b[i % 8] ^ ((i / 8) as u8);
    }

    // VPCMP{B,UB,W,UW,D,UD,Q,UQ} across all 8 predicates (0..8) + {k2} source masking + upper-bit zeroing!
    let cmp_types: &[(&str, ElemSz, bool)] = &[
        ("vpcmpb", ElemSz::B8, false),
        ("vpcmpub", ElemSz::B8, true),
        ("vpcmpw", ElemSz::W16, false),
        ("vpcmpuw", ElemSz::W16, true),
        ("vpcmpd", ElemSz::D32, false),
        ("vpcmpud", ElemSz::D32, true),
        ("vpcmpq", ElemSz::Q64, false),
        ("vpcmpuq", ElemSz::Q64, true),
    ];
    for &(mnem, elem, unsigned) in cmp_types {
        for imm in 0u8..8 {
            // Test all 8 predicates at 512-bit; also test {k2} source mask on odd predicates.
            let use_k2 = (imm & 1) == 1;
            let mut st = wave3b_state();
            st.set_zmm_bytes(17, v1);
            st.set_zmm_bytes(18, v2);
            st.set_k(3, u64::MAX); // canary: upper bits [63:KL] MUST be zeroed!
            let k2 = st.get_k(2);
            let n_lanes = 64 / elem.bytes();
            let mut out_k = 0u64;
            for i in 0..n_lanes {
                if use_k2 && ((k2 >> i) & 1) == 0 {
                    continue;
                }
                let hit = if unsigned {
                    ref_cmp_pred_u64(read_lane_u64(&v1, elem, i), read_lane_u64(&v2, elem, i), imm)
                } else {
                    ref_cmp_pred_i64(read_lane_i64(&v1, elem, i), read_lane_i64(&v2, elem, i), imm)
                };
                if hit {
                    out_k |= 1u64 << i;
                }
            }
            let mut exp = st.clone();
            exp.set_k(3, out_k);
            let asm = if use_k2 {
                format!("{mnem} k3{{k2}}, zmm17, zmm18, {imm}")
            } else {
                format!("{mnem} k3, zmm17, zmm18, {imm}")
            };
            push_ok_case(
                cases, fam, format!("{mnem}_512_imm{imm}"), asm,
                st, vec![], w.clone(), exp, &[], &["vpcmp"], None,
            );
        }
    }

    // VPCMPEQ{B,W,D,Q} & VPCMPGT{B,W,D,Q} (including 128-bit upper-opmask zeroing!)
    for &(sfx, elem) in &[("b", ElemSz::B8), ("w", ElemSz::W16), ("d", ElemSz::D32), ("q", ElemSz::Q64)] {
        for &(is_gt, vec_w, r1, r2) in &[
            (false, VecW::W512, "zmm17", "zmm18"),
            (true, VecW::W512, "zmm17", "zmm18"),
            (false, VecW::W128, "xmm17", "xmm18"),
            (true, VecW::W256, "ymm17", "ymm18"),
        ] {
            let mut st = wave3b_state();
            st.set_zmm_bytes(17, v1);
            st.set_zmm_bytes(18, v2);
            st.set_k(3, u64::MAX);
            let k2 = st.get_k(2);
            let n = vec_w.bytes() / elem.bytes();
            let mut out_k = 0u64;
            for i in 0..n {
                if ((k2 >> i) & 1) == 0 {
                    continue;
                }
                let hit = if is_gt {
                    read_lane_i64(&v1, elem, i) > read_lane_i64(&v2, elem, i)
                } else {
                    read_lane_u64(&v1, elem, i) == read_lane_u64(&v2, elem, i)
                };
                if hit {
                    out_k |= 1u64 << i;
                }
            }
            let mut exp = st.clone();
            exp.set_k(3, out_k);
            let mn = format!("{}{sfx}", if is_gt { "vpcmpgt" } else { "vpcmpeq" });
            push_ok_case(
                cases, fam, format!("{mn}_{}_k2", vec_w.bytes() * 8),
                format!("{mn} k3{{k2}}, {r1}, {r2}"),
                st, vec![], w.clone(), exp, &[], &[&mn, "%k3{%k2}"], None,
            );
        }
    }

    // VPTESTM{B,W,D,Q} & VPTESTNM{B,W,D,Q} with {k2} source masking
    for &(sfx, elem) in &[("b", ElemSz::B8), ("w", ElemSz::W16), ("d", ElemSz::D32), ("q", ElemSz::Q64)] {
        for &is_nm in &[false, true] {
            let mut st = wave3b_state();
            st.set_zmm_bytes(17, v1);
            st.set_zmm_bytes(18, v2);
            st.set_k(4, u64::MAX);
            let k2 = st.get_k(2);
            let n = 64 / elem.bytes();
            let mut out_k = 0u64;
            for i in 0..n {
                if ((k2 >> i) & 1) == 0 {
                    continue;
                }
                let and_nz = (read_lane_u64(&v1, elem, i) & read_lane_u64(&v2, elem, i)) != 0;
                if if is_nm { !and_nz } else { and_nz } {
                    out_k |= 1u64 << i;
                }
            }
            let mut exp = st.clone();
            exp.set_k(4, out_k);
            let mn = format!("{}{sfx}", if is_nm { "vptestnm" } else { "vptestm" });
            push_ok_case(
                cases, fam, format!("{mn}_512_k2"),
                format!("{mn} k4{{k2}}, zmm17, zmm18"),
                st, vec![], w.clone(), exp, &[], &[&mn, "%k4{%k2}"], None,
            );
        }
    }

    // VPMOV{B,W,D,Q}2M and VPMOVM2{B,W,D,Q} (512-bit + 128-bit upper-bit zeroing!)
    for &(sfx, elem) in &[("b", ElemSz::B8), ("w", ElemSz::W16), ("d", ElemSz::D32), ("q", ElemSz::Q64)] {
        for &(vec_w, rname) in &[(VecW::W512, "zmm25"), (VecW::W128, "xmm25")] {
            // VPMOV*2M k5, zmm/xmm25
            {
                let mut st = wave3b_state();
                st.set_zmm_bytes(25, v1);
                st.set_k(5, u64::MAX);
                let n = vec_w.bytes() / elem.bytes();
                let mut out_k = 0u64;
                for i in 0..n {
                    let msb = (read_lane_u64(&v1, elem, i) >> (elem.bits() - 1)) & 1;
                    if msb != 0 {
                        out_k |= 1u64 << i;
                    }
                }
                let mut exp = st.clone();
                exp.set_k(5, out_k);
                let mn = format!("vpmov{sfx}2m");
                push_ok_case(
                    cases, fam, format!("{mn}_{}", vec_w.bytes() * 8),
                    format!("{mn} k5, {rname}"),
                    st, vec![], w.clone(), exp, &[], &[&mn, "%k5"], None,
                );
            }
            // VPMOVM2* zmm/xmm25, k1
            {
                let st = wave3b_state();
                let k1 = st.get_k(1);
                let n = vec_w.bytes() / elem.bytes();
                let mut raw = [0u8; 64];
                for i in 0..n {
                    if ((k1 >> i) & 1) != 0 {
                        write_lane_u64(&mut raw, elem, i, u64::MAX);
                    }
                }
                let mut exp = st.clone();
                exp.set_zmm_bytes(25, raw);
                let mn = format!("vpmovm2{sfx}");
                push_ok_case(
                    cases, fam, format!("{mn}_{}", vec_w.bytes() * 8),
                    format!("{mn} {rname}, k1"),
                    st, vec![], w.clone(), exp, &[], &[&mn, "%k1"], None,
                );
            }
        }
    }
}

// ----------------------------------------------------------------------------
// 3f. Permutes, Rotates, Lane-Xfer, Broadcasts, Compress / Expand
// ----------------------------------------------------------------------------
fn add_perm_rotate_ce_ref_cases(cases: &mut Vec<Wave3bRefCase>) {
    let fam = "wave3b_perm_ce";
    let w = default_watch();

    // Rich table / index vectors for 512-bit permutes (includes out-of-range high bits to test modulo!).
    let tbl0: [u8; 64] = std::array::from_fn(|i| (i as u8).wrapping_mul(3).wrapping_add(0x11));
    let tbl1: [u8; 64] = std::array::from_fn(|i| (i as u8).wrapping_mul(5).wrapping_add(0x83));
    let idx_vec: [u8; 64] = std::array::from_fn(|i| (i as u8).wrapping_mul(7).wrapping_add(0xc5));

    // Single-table VPERM{B,W,D,Q} + VPERMQ imm8
    for &(mnem, elem) in &[
        ("vpermb", ElemSz::B8),
        ("vpermw", ElemSz::W16),
        ("vpermd", ElemSz::D32),
        ("vpermq", ElemSz::Q64),
    ] {
        let mut st = wave3b_state();
        st.set_zmm_bytes(17, idx_vec);
        st.set_zmm_bytes(18, tbl0);
        let raw = ref_vperm(elem, VecW::W512, idx_vec, tbl0);
        let res = ref_apply_evex_mask(VecW::W512, elem, 1, true, st.get_k(1), st.get_zmm_bytes(16), raw);
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, res);
        push_ok_case(
            cases, fam, format!("{mnem}_512_k1z"),
            format!("{mnem} zmm16{{k1}}{{z}}, zmm17, zmm18"),
            st, vec![], w.clone(), exp, &[], &[mnem, "{z}"], None,
        );
    }
    // VPERMQ 512-bit imm8 (independent per 256-bit lane!)
    {
        let mut st = wave3b_state();
        st.set_zmm_bytes(17, tbl0);
        let q = zmm_to_u64(&tbl0);
        let imm = 0x39u8; // [1, 2, 3, 0] per 256-bit lane
        let mut out_q = [0u64; 8];
        for half in 0..2 {
            for j in 0..4 {
                let sel = ((imm >> (2 * j)) & 3) as usize;
                out_q[half * 4 + j] = q[half * 4 + sel];
            }
        }
        let mut exp = st.clone();
        exp.set_zmm_u64(16, out_q);
        push_ok_case(
            cases, fam, "vpermq_512_imm_39",
            "vpermq zmm16, zmm17, 0x39",
            st, vec![], w.clone(), exp, &[], &["vpermq"], None,
        );
    }

    // Two-table VPERMT2{B,W,D,Q} and VPERMI2{B,W,D,Q}
    for &(sfx, elem) in &[("b", ElemSz::B8), ("w", ElemSz::W16), ("d", ElemSz::D32), ("q", ElemSz::Q64)] {
        for &is_i2 in &[false, true] {
            let mut st = wave3b_state();
            if is_i2 {
                // dst = indices, src1 = tbl0, src2 = tbl1
                st.set_zmm_bytes(16, idx_vec);
                st.set_zmm_bytes(17, tbl0);
                st.set_zmm_bytes(18, tbl1);
            } else {
                // dst = tbl0, src1 = indices, src2 = tbl1
                st.set_zmm_bytes(16, tbl0);
                st.set_zmm_bytes(17, idx_vec);
                st.set_zmm_bytes(18, tbl1);
            }
            let raw = ref_vperm2(is_i2, elem, VecW::W512, st.get_zmm_bytes(16), st.get_zmm_bytes(17), st.get_zmm_bytes(18));
            let res = ref_apply_evex_mask(VecW::W512, elem, 2, false, st.get_k(2), st.get_zmm_bytes(16), raw);
            let mut exp = st.clone();
            exp.set_zmm_bytes(16, res);
            let mn = format!("{}{sfx}", if is_i2 { "vpermi2" } else { "vpermt2" });
            push_ok_case(
                cases, fam, format!("{mn}_512_k2_merge"),
                format!("{mn} zmm16{{k2}}, zmm17, zmm18"),
                st, vec![], w.clone(), exp, &[], &[&mn, "%zmm16{%k2}"], None,
            );
        }
    }

    // Rotates: VPROLD/Q, VPRORD/Q (imm8 incl. >= width!), VPROLVD/Q, VPRORVD/Q
    {
        let mut st = wave3b_state();
        st.set_zmm_bytes(17, tbl0);
        let d_in = zmm_to_u32(&tbl0);
        let q_in = zmm_to_u64(&tbl0);
        for &(name, asm, raw, mnem) in &[
            ("vprold_512_imm37", "vprold zmm16, zmm17, 37", zmm_from_u32(std::array::from_fn(|i| d_in[i].rotate_left(37))), "vprold"),
            ("vprord_512_imm13", "vprord zmm16, zmm17, 13", zmm_from_u32(std::array::from_fn(|i| d_in[i].rotate_right(13))), "vprord"),
            ("vprolq_512_imm67", "vprolq zmm16, zmm17, 67", zmm_from_u64(std::array::from_fn(|i| q_in[i].rotate_left(67))), "vprolq"),
            ("vprorq_512_imm29", "vprorq zmm16, zmm17, 29", zmm_from_u64(std::array::from_fn(|i| q_in[i].rotate_right(29))), "vprorq"),
        ] {
            let mut exp = st.clone();
            exp.set_zmm_bytes(16, raw);
            push_ok_case(cases, fam, name, asm, st.clone(), vec![], w.clone(), exp, &[], &[mnem], None);
        }

        // Variable rotates VPROLVD/Q, VPRORVD/Q
        let cnt_d: [u32; 16] = std::array::from_fn(|i| (i as u32) * 5 + 3);
        let cnt_q: [u64; 8] = std::array::from_fn(|i| (i as u64) * 11 + 7);
        let mut st_d = st.clone();
        st_d.set_zmm_bytes(18, zmm_from_u32(cnt_d));
        let mut exp_ld = st_d.clone();
        exp_ld.set_zmm_bytes(16, zmm_from_u32(std::array::from_fn(|i| d_in[i].rotate_left(cnt_d[i]))));
        push_ok_case(cases, fam, "vprolvd_512", "vprolvd zmm16, zmm17, zmm18", st_d.clone(), vec![], w.clone(), exp_ld, &[], &["vprolvd"], None);
        let mut exp_rd = st_d.clone();
        exp_rd.set_zmm_bytes(16, zmm_from_u32(std::array::from_fn(|i| d_in[i].rotate_right(cnt_d[i]))));
        push_ok_case(cases, fam, "vprorvd_512", "vprorvd zmm16, zmm17, zmm18", st_d, vec![], w.clone(), exp_rd, &[], &["vprorvd"], None);

        let mut st_q = st.clone();
        st_q.set_zmm_bytes(18, zmm_from_u64(cnt_q));
        let mut exp_lq = st_q.clone();
        exp_lq.set_zmm_bytes(16, zmm_from_u64(std::array::from_fn(|i| q_in[i].rotate_left(cnt_q[i] as u32))));
        push_ok_case(cases, fam, "vprolvq_512", "vprolvq zmm16, zmm17, zmm18", st_q.clone(), vec![], w.clone(), exp_lq, &[], &["vprolvq"], None);
        let mut exp_rq = st_q.clone();
        exp_rq.set_zmm_bytes(16, zmm_from_u64(std::array::from_fn(|i| q_in[i].rotate_right(cnt_q[i] as u32))));
        push_ok_case(cases, fam, "vprorvq_512", "vprorvq zmm16, zmm17, zmm18", st_q, vec![], w.clone(), exp_rq, &[], &["vprorvq"], None);
    }

    // VSHUFI32X4 / VSHUFI64X2 (256 & 512) & VALIGND / VALIGNQ (512 & 256)
    {
        let mut st = wave3b_state();
        st.set_zmm_bytes(17, tbl0);
        st.set_zmm_bytes(18, tbl1);
        let sh512 = ref_vshufi(VecW::W512, tbl0, tbl1, 0x4e);
        let mut exp1 = st.clone();
        exp1.set_zmm_bytes(16, sh512);
        push_ok_case(cases, fam, "vshufi32x4_512", "vshufi32x4 zmm16, zmm17, zmm18, 0x4e", st.clone(), vec![], w.clone(), exp1, &[], &["vshufi32x4"], None);

        let sh256 = ref_vshufi(VecW::W256, tbl0, tbl1, 0x01);
        let mut exp2 = st.clone();
        exp2.set_zmm_bytes(16, sh256);
        push_ok_case(cases, fam, "vshufi64x2_256", "vshufi64x2 ymm16, ymm17, ymm18, 0x01", st.clone(), vec![], w.clone(), exp2, &[], &["vshufi64x2"], None);

        let al_d = ref_valign(ElemSz::D32, VecW::W512, tbl0, tbl1, 19); // 19 % 16 = 3
        let res_d = ref_apply_evex_mask(VecW::W512, ElemSz::D32, 1, true, st.get_k(1), st.get_zmm_bytes(16), al_d);
        let mut exp3 = st.clone();
        exp3.set_zmm_bytes(16, res_d);
        push_ok_case(cases, fam, "valignd_512_k1z_19", "valignd zmm16{k1}{z}, zmm17, zmm18, 19", st.clone(), vec![], w.clone(), exp3, &[], &["valignd", "{z}"], None);

        let al_q = ref_valign(ElemSz::Q64, VecW::W512, tbl0, tbl1, 5);
        let mut exp4 = st.clone();
        exp4.set_zmm_bytes(16, al_q);
        push_ok_case(cases, fam, "valignq_512_5", "valignq zmm16, zmm17, zmm18, 5", st, vec![], w.clone(), exp4, &[], &["valignq"], None);
    }

    // VEXTRACTI{32x4,64x2,32x8,64x4} & VINSERTI{32x4,64x2,32x8,64x4}
    {
        let mut st = wave3b_state();
        st.set_zmm_bytes(17, tbl0);
        st.set_zmm_bytes(18, tbl1);

        // VEXTRACTI32X4 xmm16{k1}{z}, zmm17, 2 -> extracts bytes [32..48]
        let mut ext16 = [0u8; 64];
        ext16[0..16].copy_from_slice(&tbl0[32..48]);
        let res = ref_apply_evex_mask(VecW::W128, ElemSz::D32, 1, true, st.get_k(1), st.get_zmm_bytes(16), ext16);
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, res);
        push_ok_case(cases, fam, "vextracti32x4_512_reg_k1z", "vextracti32x4 xmm16{k1}{z}, zmm17, 2", st.clone(), vec![], w.clone(), exp, &[], &["vextracti32x4", "{z}"], None);

        // VEXTRACTI64X4 ymm16, zmm17, 1 -> extracts bytes [32..64]
        let mut ext32 = [0u8; 64];
        ext32[0..32].copy_from_slice(&tbl0[32..64]);
        let mut exp2 = st.clone();
        exp2.set_zmm_bytes(16, ext32);
        push_ok_case(cases, fam, "vextracti64x4_512_reg", "vextracti64x4 ymm16, zmm17, 1", st.clone(), vec![], w.clone(), exp2, &[], &["vextracti64x4"], None);

        // VEXTRACTI64X2 [rdi]{k1}, zmm17, 3 -> masked 16-byte store of bytes [48..64]
        let init_dst = vec![0xeeu8; 16];
        let mut exp_mem = init_dst.clone();
        let k1 = st.get_k(1);
        for i in 0..2 {
            if ((k1 >> i) & 1) != 0 {
                exp_mem[8 * i..8 * i + 8].copy_from_slice(&tbl0[48 + 8 * i..48 + 8 * i + 8]);
            }
        }
        push_ok_case(
            cases, fam, "vextracti64x2_512_mem_k1", "vextracti64x2 xmmword ptr [rdi]{k1}, zmm17, 3",
            st.clone(), vec![(DST_ADDR, init_dst)], w.clone(), st.clone(), &[(DST_ADDR, exp_mem)],
            &["vextracti64x2", "{%k1}"], None,
        );

        // VINSERTI32X4 zmm16{k1}, zmm17, xmm18, 2 -> replaces bytes [32..48] with tbl1[0..16]
        let mut ins = tbl0;
        ins[32..48].copy_from_slice(&tbl1[0..16]);
        let res_i = ref_apply_evex_mask(VecW::W512, ElemSz::D32, 1, false, st.get_k(1), st.get_zmm_bytes(16), ins);
        let mut exp3 = st.clone();
        exp3.set_zmm_bytes(16, res_i);
        push_ok_case(cases, fam, "vinserti32x4_512_k1", "vinserti32x4 zmm16{k1}, zmm17, xmm18, 2", st.clone(), vec![], w.clone(), exp3, &[], &["vinserti32x4"], None);

        // VINSERTI64X4 zmm16, zmm17, ymmword ptr [rsi], 1 -> replaces bytes [32..64]
        let mut ins2 = tbl0;
        ins2[32..64].copy_from_slice(&tbl1[0..32]);
        let mut exp4 = st.clone();
        exp4.set_zmm_bytes(16, ins2);
        push_ok_case(
            cases, fam, "vinserti64x4_512_mem", "vinserti64x4 zmm16, zmm17, ymmword ptr [rsi], 1",
            st, vec![(SRC_ADDR, tbl1[0..32].to_vec())], w.clone(), exp4, &[], &["vinserti64x4"], None,
        );
    }

    // VPBROADCAST{B,W,D,Q} from GPR (eax / r12d / r12) with {k1}{z}!
    for &(mnem, elem, gpr_str, gpr_idx) in &[
        ("vpbroadcastb", ElemSz::B8, "eax", reg::RAX),
        ("vpbroadcastw", ElemSz::W16, "r12d", reg::R12),
        ("vpbroadcastd", ElemSz::D32, "r12d", reg::R12),
        ("vpbroadcastq", ElemSz::Q64, "r12", reg::R12),
    ] {
        let st = wave3b_state();
        let raw = ref_broadcast_elem(elem, st.base.gpr(gpr_idx), VecW::W512);
        let res = ref_apply_evex_mask(VecW::W512, elem, 1, true, st.get_k(1), st.get_zmm_bytes(16), raw);
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, res);
        push_ok_case(
            cases, fam, format!("{mnem}_gpr_512_k1z"),
            format!("{mnem} zmm16{{k1}}{{z}}, {gpr_str}"),
            st, vec![], w.clone(), exp, &[], &[mnem, "{z}"], None,
        );
    }

    // VPCOMPRESS{B,W,D,Q} & VPEXPAND{B,W,D,Q}: reg (merge + zero) + mem dense write/read + fault suppression!
    for &(sfx, elem) in &[("b", ElemSz::B8), ("w", ElemSz::W16), ("d", ElemSz::D32), ("q", ElemSz::Q64)] {
        let k_mask = 0b1011_0101u64; // popcount = 5 active elements!
        let n_active = 5usize;
        let dense_bytes_len = n_active * elem.bytes();

        // VPCOMPRESS* reg merge {k1} & zero {k1}{z}
        {
            let mut st = wave3b_state();
            st.set_k(1, k_mask);
            st.set_zmm_bytes(17, tbl0);
            let (out_m, dense) = ref_vpcompress(elem, VecW::W512, 1, false, k_mask, st.get_zmm_bytes(16), tbl0);
            let mut exp_m = st.clone();
            exp_m.set_zmm_bytes(16, out_m);
            let mn = format!("vpcompress{sfx}");
            push_ok_case(
                cases, fam, format!("{mn}_512_reg_merge"), format!("{mn} zmm16{{k1}}, zmm17"),
                st.clone(), vec![], w.clone(), exp_m, &[], &[&mn, "%zmm16{%k1}"], None,
            );

            let (out_z, _) = ref_vpcompress(elem, VecW::W512, 1, true, k_mask, st.get_zmm_bytes(16), tbl0);
            let mut exp_z = st.clone();
            exp_z.set_zmm_bytes(16, out_z);
            push_ok_case(
                cases, fam, format!("{mn}_512_reg_zero"), format!("{mn} zmm16{{k1}}{{z}}, zmm17"),
                st.clone(), vec![], w.clone(), exp_z, &[], &[&mn, "{z}"], None,
            );

            // VPCOMPRESS* mem dense write right at page boundary `X86_DATA_END - dense_bytes_len`!
            // Proves ONLY `popcount(k1) * elem_bytes` bytes are written (fault-suppressed past dense end)!
            let b_addr = X86_DATA_END - dense_bytes_len as u64;
            let mut st_b = st.clone();
            st_b.base.set_gpr(reg::RDI, b_addr);
            let init_b = vec![0x77u8; dense_bytes_len];
            let bw = vec![(b_addr, dense_bytes_len)];
            push_ok_case(
                cases, fam, format!("{mn}_512_mem_dense_boundary_ok"),
                format!("{mn} zmmword ptr [rdi]{{k1}}, zmm17"),
                st_b, vec![(b_addr, init_b)], bw, st.clone(), &[(b_addr, dense.clone())],
                &[&mn, "{%k1}"], None,
            );
            // Make `exp`'s RDI match `b_addr`!
            if let Some(last) = cases.last_mut()
                && let Wave3bExpected::Ok(ref mut exp_st) = last.expected
            {
                exp_st.base.set_gpr(reg::RDI, b_addr);
            }
        }

        // VPEXPAND* reg merge {k1}, reg zero {k1}{z}, and mem dense read at page boundary!
        {
            let mut st = wave3b_state();
            st.set_k(1, k_mask);
            st.set_zmm_bytes(17, tbl1);
            let out_m = ref_vpexpand(elem, VecW::W512, 1, false, k_mask, st.get_zmm_bytes(16), &tbl1);
            let mut exp_m = st.clone();
            exp_m.set_zmm_bytes(16, out_m);
            let mn = format!("vpexpand{sfx}");
            push_ok_case(
                cases, fam, format!("{mn}_512_reg_merge"), format!("{mn} zmm16{{k1}}, zmm17"),
                st.clone(), vec![], w.clone(), exp_m, &[], &[&mn, "%zmm16{%k1}"], None,
            );

            let out_z = ref_vpexpand(elem, VecW::W512, 1, true, k_mask, st.get_zmm_bytes(16), &tbl1);
            let mut exp_z = st.clone();
            exp_z.set_zmm_bytes(16, out_z);
            push_ok_case(
                cases, fam, format!("{mn}_512_reg_zero"), format!("{mn} zmm16{{k1}}{{z}}, zmm17"),
                st.clone(), vec![], w.clone(), exp_z, &[], &[&mn, "{z}"], None,
            );

            // Dense memory read at exact boundary `X86_DATA_END - dense_bytes_len` -> MUST SUCCEED!
            let b_addr = X86_DATA_END - dense_bytes_len as u64;
            let dense_src = tbl1[..dense_bytes_len].to_vec();
            let mut st_b = st.clone();
            st_b.base.set_gpr(reg::RSI, b_addr);
            let out_mb = ref_vpexpand(elem, VecW::W512, 1, true, k_mask, st_b.get_zmm_bytes(16), &dense_src);
            let mut exp_mb = st_b.clone();
            exp_mb.set_zmm_bytes(16, out_mb);
            push_ok_case(
                cases, fam, format!("{mn}_512_mem_dense_boundary_ok"),
                format!("{mn} zmm16{{k1}}{{z}}, zmmword ptr [rsi]"),
                st_b, vec![(b_addr, dense_src)], vec![(b_addr, dense_bytes_len)], exp_mb, &[],
                &[&mn, "{z}"], None,
            );
        }
    }
}

// ----------------------------------------------------------------------------
// 3g. Sub-Extensions (`CD`, `IFMA`, `VBMI2`, `BITALG`, `VPOPCNTDQ`, `VNNI`) &
//     EVEX 128/256/512 `VAES`, `VPCLMULQDQ`, `GFNI`
// ----------------------------------------------------------------------------
fn add_subext_and_crypto_ref_cases(cases: &mut Vec<Wave3bRefCase>) {
    let fam = "wave3b_ext_crypto";
    let w = default_watch();

    // 1. CD: VPLZCNTD / VPLZCNTQ
    {
        let mut st = wave3b_state();
        let d_in: [u32; 16] = [
            0, 1, 2, 0x8000_0000, 0x7fff_ffff, 0x0001_0000, 0xffff_ffff, 0x0000_0080,
            0x0000_0100, 0x0010_0000, 0x4000_0000, 0x0000_8000, 0x0000_0008, 0x0000_0004, 0x0000_0010, 0x0100_0000,
        ];
        let d_out: [u32; 16] = std::array::from_fn(|i| d_in[i].leading_zeros());
        st.set_zmm_bytes(17, zmm_from_u32(d_in));
        let res = ref_apply_evex_mask(VecW::W512, ElemSz::D32, 1, true, st.get_k(1), st.get_zmm_bytes(16), zmm_from_u32(d_out));
        let mut exp = st.clone();
        exp.set_zmm_bytes(16, res);
        push_ok_case(cases, fam, "vplzcntd_512_k1z", "vplzcntd zmm16{k1}{z}, zmm17", st.clone(), vec![], w.clone(), exp, &[], &["vplzcntd", "{z}"], None);

        let q_in: [u64; 8] = [0, 1, 0x8000_0000_0000_0000, 0x0000_0001_0000_0000, 0x0000_0000_8000_0000, u64::MAX, 0x00ff_0000_0000_0000, 0x100];
        let q_out: [u64; 8] = std::array::from_fn(|i| q_in[i].leading_zeros() as u64);
        st.set_zmm_u64(17, q_in);
        let mut exp_q = st.clone();
        exp_q.set_zmm_u64(16, q_out);
        push_ok_case(cases, fam, "vplzcntq_512", "vplzcntq zmm16, zmm17", st, vec![], w.clone(), exp_q, &[], &["vplzcntq"], None);
    }

    // 2. IFMA: VPMADD52LUQ / VPMADD52HUQ (verifying upper 12 bits [63:52] of inputs are IGNORED + 64b wraparound!)
    {
        let mut st = wave3b_state();
        let acc = [0u64, u64::MAX - 5, 0x1234_5678_9abc_def0, 0xffff_ffff_ffff_ffff, 1, 0x000f_ffff_ffff_ffff, 0x8000_0000_0000_0000, 42];
        // Deliberately set noisy upper 12 bits [63:52] = 0xfff / 0xabc on src1 & src2!
        let s1 = [
            0xfff0_0000_0000_0000u64,        // low 52 bits = 0!
            0xabc0_0000_0000_0003u64,        // low 52 bits = 3
            0xfff_ffff_ffff_ffffu64,         // low 52 bits = 2^52 - 1
            0xdef8_0000_0000_0001u64,        // low 52 bits = 0x8_0000_0000_0001
            0x1234_5678_9abc_def1u64,
            0x987f_ffff_ffff_ffffu64,
            0x5555_5555_5555_5555u64,
            0xaaaa_aaaa_aaaa_aaaau64,
        ];
        let s2 = [
            0xfff0_0000_0000_0007u64,
            0x7770_0000_0000_0005u64,
            0xfff_ffff_ffff_ffffu64,
            0x3210_0000_0000_0002u64,
            0xfedc_ba98_7654_3210u64,
            0x111f_ffff_ffff_ffffu64,
            0x3333_3333_3333_3333u64,
            0xcccc_cccc_cccc_ccccu64,
        ];
        st.set_zmm_u64(16, acc);
        st.set_zmm_u64(17, s1);
        st.set_zmm_u64(18, s2);

        let raw_lo = ref_vpmadd52(st.get_zmm_bytes(16), st.get_zmm_bytes(17), st.get_zmm_bytes(18), false, VecW::W512);
        let mut exp_lo = st.clone();
        exp_lo.set_zmm_bytes(16, raw_lo);
        push_ok_case(cases, fam, "vpmadd52luq_512", "vpmadd52luq zmm16, zmm17, zmm18", st.clone(), vec![], w.clone(), exp_lo, &[], &["vpmadd52luq"], None);

        let raw_hi = ref_vpmadd52(st.get_zmm_bytes(16), st.get_zmm_bytes(17), st.get_zmm_bytes(18), true, VecW::W512);
        let res_hi = ref_apply_evex_mask(VecW::W512, ElemSz::Q64, 1, true, st.get_k(1), st.get_zmm_bytes(16), raw_hi);
        let mut exp_hi = st.clone();
        exp_hi.set_zmm_bytes(16, res_hi);
        push_ok_case(cases, fam, "vpmadd52huq_512_k1z", "vpmadd52huq zmm16{k1}{z}, zmm17, zmm18", st, vec![], w.clone(), exp_hi, &[], &["vpmadd52huq", "{z}"], None);
    }

    // 3. VBMI2: VPSHLD{W,D,Q}, VPSHRD{W,D,Q}, VPSHLDV{W,D,Q}, VPSHRDV{W,D,Q}
    {
        let st = wave3b_state();
        let a = st.get_zmm_bytes(17);
        let b = st.get_zmm_bytes(18);
        let d = st.get_zmm_bytes(16);
        for &(sfx, elem, imm) in &[("w", ElemSz::W16, 5u8), ("d", ElemSz::D32, 19u8), ("q", ElemSz::Q64, 71u8)] {
            let n = 64 / elem.bytes();
            let mut out_l = [0u8; 64];
            let mut out_r = [0u8; 64];
            let mut out_lv = [0u8; 64];
            let mut out_rv = [0u8; 64];
            for i in 0..n {
                let va = read_lane_u64(&a, elem, i);
                let vb = read_lane_u64(&b, elem, i);
                let vd = read_lane_u64(&d, elem, i);
                write_lane_u64(&mut out_l, elem, i, ref_concat_shift(true, elem, va, vb, imm as usize));
                write_lane_u64(&mut out_r, elem, i, ref_concat_shift(false, elem, vb, va, imm as usize));
                write_lane_u64(&mut out_lv, elem, i, ref_concat_shift(true, elem, vd, va, vb as usize));
                write_lane_u64(&mut out_rv, elem, i, ref_concat_shift(false, elem, va, vd, vb as usize));
            }
            for (mn, asm, raw) in [
                (format!("vpshld{sfx}"), format!("vpshld{sfx} zmm16, zmm17, zmm18, {imm}"), out_l),
                (format!("vpshrd{sfx}"), format!("vpshrd{sfx} zmm16, zmm17, zmm18, {imm}"), out_r),
                (format!("vpshldv{sfx}"), format!("vpshldv{sfx} zmm16, zmm17, zmm18"), out_lv),
                (format!("vpshrdv{sfx}"), format!("vpshrdv{sfx} zmm16, zmm17, zmm18"), out_rv),
            ] {
                let mut exp = st.clone();
                exp.set_zmm_bytes(16, raw);
                push_ok_case(cases, fam, format!("{mn}_512"), asm, st.clone(), vec![], w.clone(), exp, &[], &[&mn], None);
            }
        }
    }

    // 4. BITALG (`VPOPCNTB/W`, `VPSHUFBITQMB`) & VPOPCNTDQ (`VPOPCNTD/Q`)
    {
        let mut st = wave3b_state();
        let src_b: [u8; 64] = std::array::from_fn(|i| match i {
            0 => 0x00,
            1 => 0xff,
            2 => 0x55,
            3 => 0xaa,
            _ => (i as u8).wrapping_mul(0x3d),
        });
        st.set_zmm_bytes(17, src_b);

        for &(mnem, elem) in &[
            ("vpopcntb", ElemSz::B8),
            ("vpopcntw", ElemSz::W16),
            ("vpopcntd", ElemSz::D32),
            ("vpopcntq", ElemSz::Q64),
        ] {
            let n = 64 / elem.bytes();
            let mut raw = [0u8; 64];
            for i in 0..n {
                write_lane_u64(&mut raw, elem, i, read_lane_u64(&src_b, elem, i).count_ones() as u64);
            }
            let res = ref_apply_evex_mask(VecW::W512, elem, 1, true, st.get_k(1), st.get_zmm_bytes(16), raw);
            let mut exp = st.clone();
            exp.set_zmm_bytes(16, res);
            push_ok_case(cases, fam, format!("{mnem}_512_k1z"), format!("{mnem} zmm16{{k1}}{{z}}, zmm17"), st.clone(), vec![], w.clone(), exp, &[], &[mnem, "{z}"], None);
        }

        // VPSHUFBITQMB k3{k2}, zmm17, zmm18 (indices include >= 64 to verify & 0x3f masking!)
        let ctrl_b: [u8; 64] = std::array::from_fn(|i| (i as u8).wrapping_mul(11).wrapping_add(0xc0));
        st.set_zmm_bytes(18, ctrl_b);
        st.set_k(3, u64::MAX);
        let q1 = zmm_to_u64(&src_b);
        let k2 = st.get_k(2);
        let mut out_k = 0u64;
        for i in 0..64 {
            if ((k2 >> i) & 1) != 0 {
                let bit_idx = (ctrl_b[i] & 0x3f) as u32;
                if ((q1[i / 8] >> bit_idx) & 1) != 0 {
                    out_k |= 1u64 << i;
                }
            }
        }
        let mut exp_s = st.clone();
        exp_s.set_k(3, out_k);
        push_ok_case(cases, fam, "vpshufbitqmb_512_k2", "vpshufbitqmb k3{k2}, zmm17, zmm18", st, vec![], w.clone(), exp_s, &[], &["vpshufbitqmb", "%k3{%k2}"], None);
    }

    // 5. VNNI: VPDPBUSD, VPDPBUSDS, VPDPWSSD, VPDPWSSDS (explicit positive & negative saturation!)
    {
        let mut st = wave3b_state();
        let mut acc_d = [0u32; 16];
        let mut s1_b = [0u8; 64];
        let mut s2_b = [0u8; 64];
        // Lane 0: positive saturation (acc = i32::MAX - 10, + 4 * (255 * 127) -> clamps on BUSDS, wraps on BUSD!)
        acc_d[0] = (i32::MAX - 10) as u32;
        s1_b[0..4].copy_from_slice(&[255, 255, 255, 255]);
        s2_b[0..4].copy_from_slice(&[127, 127, 127, 127]);
        // Lane 1: negative saturation (acc = i32::MIN + 10, + 4 * (255 * -128) -> clamps to i32::MIN on BUSDS!)
        acc_d[1] = (i32::MIN + 10) as u32;
        s1_b[4..8].copy_from_slice(&[255, 255, 255, 255]);
        s2_b[4..8].copy_from_slice(&[0x80, 0x80, 0x80, 0x80]);
        // Lane 2..15: mixed values
        for i in 2..16 {
            acc_d[i] = (i as u32).wrapping_mul(0x1000_0001);
            for j in 0..4 {
                s1_b[4 * i + j] = ((i * 17 + j * 53) & 0xff) as u8;
                s2_b[4 * i + j] = ((i * 29 + j * 97) & 0xff) as u8;
            }
        }
        st.set_zmm_bytes(16, zmm_from_u32(acc_d));
        st.set_zmm_bytes(17, s1_b);
        st.set_zmm_bytes(18, s2_b);

        for &(mn, sat) in &[("vpdpbusd", false), ("vpdpbusds", true)] {
            let raw = ref_vpdpbusd(st.get_zmm_bytes(16), s1_b, s2_b, sat, VecW::W512);
            let mut exp = st.clone();
            exp.set_zmm_bytes(16, raw);
            push_ok_case(cases, fam, format!("{mn}_512_sat"), format!("{mn} zmm16, zmm17, zmm18"), st.clone(), vec![], w.clone(), exp, &[], &[mn], None);
        }

        // VPDPWSSD / VPDPWSSDS: Lane 0 tests (-32768)*(-32768) + (-32768)*(-32768) = +2^31 (overflows i32::MAX!)
        let mut w1 = [0u16; 32];
        let mut w2 = [0u16; 32];
        acc_d[0] = 0;
        w1[0] = 0x8000; w2[0] = 0x8000;
        w1[1] = 0x8000; w2[1] = 0x8000;
        // Lane 1: negative saturation
        acc_d[1] = (i32::MIN + 5) as u32;
        w1[2] = 0x8000; w2[2] = 0x7fff;
        w1[3] = 0x8000; w2[3] = 0x7fff;
        for i in 2..16 {
            w1[2 * i] = (i as u16).wrapping_mul(0x1234);
            w2[2 * i] = (i as u16).wrapping_mul(0xfedc);
            w1[2 * i + 1] = 0x8001u16.wrapping_add(i as u16);
            w2[2 * i + 1] = 0x0013u16.wrapping_add(i as u16);
        }
        st.set_zmm_bytes(16, zmm_from_u32(acc_d));
        st.set_zmm_bytes(17, zmm_from_u16(w1));
        st.set_zmm_bytes(18, zmm_from_u16(w2));
        for &(mn, sat) in &[("vpdpwssd", false), ("vpdpwssds", true)] {
            let raw = ref_vpdpwssd(st.get_zmm_bytes(16), st.get_zmm_bytes(17), st.get_zmm_bytes(18), sat, VecW::W512);
            let mut exp = st.clone();
            exp.set_zmm_bytes(16, raw);
            push_ok_case(cases, fam, format!("{mn}_512_sat"), format!("{mn} zmm16, zmm17, zmm18"), st.clone(), vec![], w.clone(), exp, &[], &[mn], None);
        }
    }

    // 6. 512-bit EVEX VAES (`VAESENC`, `VAESENCLAST`, `VAESDEC`, `VAESDECLAST`) with 4 NIST FIPS-197 lanes!
    {
        let mut st = wave3b_state();
        let mut s_vec = [0u8; 64];
        let mut k_vec = [0u8; 64];
        s_vec[0..16].copy_from_slice(&FIPS197_S0);
        s_vec[16..32].copy_from_slice(&FIPS197_S1);
        s_vec[32..48].copy_from_slice(&FIPS197_S9);
        s_vec[48..64].copy_from_slice(&FIPS197_CT);
        k_vec[0..16].copy_from_slice(&FIPS197_K1);
        k_vec[16..32].copy_from_slice(&FIPS197_K2);
        k_vec[32..48].copy_from_slice(&FIPS197_K10);
        k_vec[48..64].copy_from_slice(&FIPS197_K0);
        st.set_zmm_bytes(17, s_vec);
        st.set_zmm_bytes(18, k_vec);
        for &(mn, dec, last) in &[
            ("vaesenc", false, false),
            ("vaesenclast", false, true),
            ("vaesdec", true, false),
            ("vaesdeclast", true, true),
        ] {
            let raw = ref_vaes_zmm(s_vec, k_vec, dec, last, VecW::W512);
            let mut exp = st.clone();
            exp.set_zmm_bytes(16, raw);
            push_ok_case(cases, fam, format!("{mn}_512_fips"), format!("{mn} zmm16, zmm17, zmm18"), st.clone(), vec![], w.clone(), exp, &[], &[mn], None);
        }
    }

    // 7. 512-bit EVEX VPCLMULQDQ (4 independent 128-bit lanes, imm 0x00 & 0x11)
    {
        let mut st = wave3b_state();
        let a_q = [1u64 << 63, 0x1234_5678_9abc_def1, 0xffff_ffff_ffff_ffff, 0x0102_0304_0506_0708,
                   0x8000_0000_0000_0001, 0xdead_beef_cafe_babe, 0x5555_5555_5555_5555, 0xaaaa_aaaa_aaaa_aaaa];
        let b_q = [1u64 << 63, 0xfedc_ba98_7654_3210, 0x0000_0000_0000_0003, 0x8000_0000_0000_0000,
                   0x0000_0000_0000_0007, 0x0123_4567_89ab_cdef, 0x3333_3333_3333_3333, 0x0000_0000_0000_0001];
        st.set_zmm_u64(17, a_q);
        st.set_zmm_u64(18, b_q);
        for &(tag, imm) in &[("00", 0x00u8), ("11", 0x11u8)] {
            let raw = ref_vpclmulqdq_zmm(st.get_zmm_bytes(17), st.get_zmm_bytes(18), imm, VecW::W512);
            let mut exp = st.clone();
            exp.set_zmm_bytes(16, raw);
            push_ok_case(
                cases, fam, format!("vpclmulqdq_512_{tag}"),
                format!("vpclmulqdq zmm16, zmm17, zmm18, 0x{imm:02x}"),
                st.clone(), vec![], w.clone(), exp, &[], &["vpclmul"], None,
            );
        }
    }

    // 8. EVEX 128/256/512 GFNI (`VGF2P8MULB`, `VGF2P8AFFINEQB`, `VGF2P8AFFINEINVQB` incl. `{1toN}` broadcast!)
    {
        let mut st = wave3b_state();
        let mut a = [0u8; 64];
        let mut b = [0u8; 64];
        for i in 0..64 {
            a[i] = (i as u8).wrapping_mul(4);
            b[i] = (i as u8).wrapping_mul(7).wrapping_add(1);
        }
        a[0] = 0x57; b[0] = 0x83; // 0x57 * 0x83 = 0xc1 in GF(2^8)
        a[1] = 0x00; a[2] = 0x01; a[3] = 0x53; a[4] = 0xff; // SBox(0x00)=0x63, SBox(0x53)=0xed, SBox(0xff)=0x16
        st.set_zmm_bytes(17, a);
        st.set_zmm_bytes(18, b);

        // VGF2P8MULB 512 with {k1}{z}
        let raw_mul = ref_gf2p8_mul_zmm(a, b, VecW::W512);
        let res_mul = ref_apply_evex_mask(VecW::W512, ElemSz::B8, 1, true, st.get_k(1), st.get_zmm_bytes(16), raw_mul);
        let mut exp_mul = st.clone();
        exp_mul.set_zmm_bytes(16, res_mul);
        push_ok_case(cases, fam, "vgf2p8mulb_512_k1z", "vgf2p8mulb zmm16{k1}{z}, zmm17, zmm18", st.clone(), vec![], w.clone(), exp_mul, &[], &["vgf2p8mulb", "{z}"], None);

        // VGF2P8AFFINEINVQB 512 with {1to8} AES S-Box matrix broadcast!
        let sbox_bcst = ref_broadcast_elem(ElemSz::Q64, GFNI_AES_SBOX_MAT, VecW::W512);
        let raw_sbox = ref_gf2p8_affine_zmm(a, sbox_bcst, 0x63, true, VecW::W512);
        let mut exp_sbox = st.clone();
        exp_sbox.set_zmm_bytes(16, raw_sbox);
        push_ok_case(
            cases, fam, "vgf2p8affineinvqb_512_bcst_sbox",
            "vgf2p8affineinvqb zmm16, zmm17, qword ptr [rsi]{1to8}, 0x63",
            st.clone(), vec![(SRC_ADDR, GFNI_AES_SBOX_MAT.to_le_bytes().to_vec())], w.clone(), exp_sbox, &[],
            &["vgf2p8affineinvqb", "{1to8}"], None,
        );

        // VGF2P8AFFINEQB 256 with {k1} merging and {1to4} bit-reversal matrix broadcast!
        let rev_bcst = ref_broadcast_elem(ElemSz::Q64, GFNI_BITREV_MAT, VecW::W256);
        let raw_rev = ref_gf2p8_affine_zmm(a, rev_bcst, 0x00, false, VecW::W256);
        let res_rev = ref_apply_evex_mask(VecW::W256, ElemSz::B8, 1, false, st.get_k(1), st.get_zmm_bytes(16), raw_rev);
        let mut exp_rev = st.clone();
        exp_rev.set_zmm_bytes(16, res_rev);
        push_ok_case(
            cases, fam, "vgf2p8affineqb_256_bcst_bitrev_k1",
            "vgf2p8affineqb ymm16{k1}, ymm17, qword ptr [rsi]{1to4}, 0x00",
            st.clone(), vec![(SRC_ADDR, GFNI_BITREV_MAT.to_le_bytes().to_vec())], w.clone(), exp_rev, &[],
            &["vgf2p8affineqb", "{1to4}", "%ymm16{%k1}"], None,
        );

        // VGF2P8AFFINEQB 128-bit reg-reg (upper 384 bits zeroed!)
        st.set_zmm_u64(18, [GFNI_AES_INV_MAT, GFNI_BITREV_MAT, 0, 0, 0, 0, 0, 0]);
        let raw_128 = ref_gf2p8_affine_zmm(a, st.get_zmm_bytes(18), 0x05, false, VecW::W128);
        let mut exp_128 = st.clone();
        exp_128.set_zmm_bytes(16, raw_128);
        push_ok_case(
            cases, fam, "vgf2p8affineqb_128_rr",
            "vgf2p8affineqb xmm16, xmm17, xmm18, 0x05",
            st, vec![], w.clone(), exp_128, &[], &["vgf2p8affineqb"], None,
        );
    }
}

// ============================================================================
// Oracle 4 — `CpuProfile` Fail-Closed `#UD` & Illegal-EVEX `#UD` Matrix
// ============================================================================

/// Build all Oracle 4 cases:
/// - Individual toggle of every one of the 15 AVX-512 feature flags (`flag=false` -> `#UD`,
///   `flag=true` -> `Ok`), plus `VMOVD`/`VMOVQ` succeeding with `avx512f=true, avx512vl=false`.
/// - All illegal EVEX encodings (`z=1` with `k0`, `z=1` on store/compare, `b=1` on register or
///   non-broadcast op, `L'L=3`, invalid fixed bits, non-zero unused `V'vvvv`, forbidden `REX`/`66`/
///   `F2`/`F3`/`LOCK` prefixes, illegal vector widths).
pub fn build_wave3b_profile_and_illegal_cases() -> Vec<Wave3bRefCase> {
    let mut cases = Vec::with_capacity(96);
    let fam_prof = "wave3b_cpu_profile";
    let fam_ill = "wave3b_illegal_evex";
    let st = wave3b_state();

    // 1. Individual bool-override toggles for all 15 AVX-512 / Wave 3B feature flags
    let flag_probes: &[(&str, &str, &str)] = &[
        ("avx512f", "vpaddd_512", "vpaddd zmm0, zmm1, zmm2"),
        ("avx512f", "kmovw", "kmovw k1, eax"),
        ("avx512vl", "vpaddd_128", "{evex} vpaddd xmm0, xmm1, xmm2"),
        ("avx512vl", "vpaddd_256", "{evex} vpaddd ymm0, ymm1, ymm2"),
        ("avx512bw", "vpaddb_512", "vpaddb zmm0, zmm1, zmm2"),
        ("avx512bw", "kmovq", "kmovq k1, rax"),
        ("avx512dq", "vpmullq_512", "vpmullq zmm0, zmm1, zmm2"),
        ("avx512dq", "kmovb", "kmovb k1, eax"),
        ("avx512dq", "ktestw", "ktestw k1, k2"),
        ("avx512dq", "vpmovd2m_512", "vpmovd2m k1, zmm0"),
        ("avx512cd", "vplzcntd_512", "vplzcntd zmm0, zmm1"),
        ("avx512ifma", "vpmadd52luq_512", "vpmadd52luq zmm0, zmm1, zmm2"),
        ("avx512vbmi", "vpermb_512", "vpermb zmm0, zmm1, zmm2"),
        ("avx512vbmi2", "vpshldd_512", "vpshldd zmm0, zmm1, zmm2, 3"),
        ("avx512vbmi2", "vpcompressb_512", "vpcompressb zmm0{k1}, zmm1"),
        ("avx512vnni", "vpdpbusd_512", "vpdpbusd zmm0, zmm1, zmm2"),
        ("avx512bitalg", "vpopcntb_512", "vpopcntb zmm0, zmm1"),
        ("avx512bitalg", "vpshufbitqmb_512", "vpshufbitqmb k1, zmm0, zmm1"),
        ("avx512vpopcntdq", "vpopcntd_512", "vpopcntd zmm0, zmm1"),
        ("os_avx512", "vpaddd_512", "vpaddd zmm0, zmm1, zmm2"),
        ("os_avx512", "kmovw", "kmovw k1, eax"),
        ("vaes", "vaesenc_512", "vaesenc zmm0, zmm1, zmm2"),
        ("vpclmulqdq", "vpclmulqdq_512", "vpclmulqdq zmm0, zmm1, zmm2, 0x00"),
        ("gfni", "vgf2p8mulb_512", "vgf2p8mulb zmm0, zmm1, zmm2"),
        ("gfni", "vgf2p8affineqb_512", "vgf2p8affineqb zmm0, zmm1, zmm2, 0x63"),
    ];

    for &(flag, tag, asm) in flag_probes {
        // Disabled -> MUST #UD!
        cases.push(
            Wave3bRefCase::asm(
                fam_prof,
                format!("gate_{flag}_off_{tag}_ud"),
                asm,
                st.clone(),
                Wave3bExpected::Fault(X86FaultKind::Undefined),
            )
            .with_profile(cpu_profile_override("x86_64_v4_crypto", &[(flag, false)])),
        );
        // Enabled -> MUST succeed!
        cases.push(
            Wave3bRefCase::asm(
                fam_prof,
                format!("gate_{flag}_on_{tag}_ok"),
                asm,
                st.clone(),
                Wave3bExpected::AnyOk,
            )
            .with_profile(cpu_profile_override("x86_64_v4_crypto", &[(flag, true)])),
        );
    }

    // Special SDM rule: EVEX 128-bit `VMOVD` / `VMOVQ` require ONLY `AVX512F` (NOT `AVX512VL`)!
    let no_vl = cpu_profile_override("x86_64_v4_crypto", &[("avx512vl", false)]);
    for &(tag, asm) in &[
        ("vmovd_to_xmm16", "vmovd xmm16, eax"),
        ("vmovd_from_xmm16", "vmovd eax, xmm16"),
        ("vmovq_to_xmm16", "vmovq xmm16, rax"),
        ("vmovq_xmm16_xmm17", "vmovq xmm16, xmm17"),
    ] {
        cases.push(
            Wave3bRefCase::asm(fam_prof, format!("no_vl_{tag}_ok"), asm, st.clone(), Wave3bExpected::AnyOk)
                .with_profile(no_vl.clone()),
        );
        cases.push(
            Wave3bRefCase::asm(
                fam_prof,
                format!("no_f_{tag}_ud"),
                asm,
                st.clone(),
                Wave3bExpected::Fault(X86FaultKind::Undefined),
            )
            .with_profile(cpu_profile_override("x86_64_v4_crypto", &[("avx512f", false)])),
        );
    }

    // Preset `x86_64_v3_crypto` MUST #UD on AVX-512 ops!
    cases.push(
        Wave3bRefCase::asm(
            fam_prof,
            "preset_v3_crypto_vpaddd_512_ud",
            "vpaddd zmm0, zmm1, zmm2",
            st.clone(),
            Wave3bExpected::Fault(X86FaultKind::Undefined),
        )
        .with_profile(json!("x86_64_v3_crypto")),
    );

    // 2. Illegal EVEX Encodings (raw bytes -> decoder MUST fail closed!)
    // Baseline valid 512-bit `vpaddd zmm0, zmm1, zmm2`: `62 f1 75 48 fe c2`
    //   p0 = 0xF1 (R=1,X=1,B=1,R'=1, 00, mm=01)
    //   p1 = 0x75 (W=0, vvvv=1110 (~1), 1, pp=01)
    //   p2 = 0x48 (z=0, L'L=10 [512], b=0, V'=1, aaa=000)
    let illegal_raw: &[(&str, &[u8])] = &[
        // z=1 with k0 (aaa=0) -> p2 = 0xC8
        ("z1_with_k0_vpaddd", &[0x62, 0xf1, 0x75, 0xc8, 0xfe, 0xc2]),
        // z=1 on memory store `vmovdqu32 [rsi]{k1}{z}, zmm0` -> p2 = 0xC9
        ("z1_on_store_vmovdqu32", &[0x62, 0xf1, 0x7e, 0xc9, 0x7f, 0x06]),
        // z=1 on memory compress `vpcompressd [rsi]{k1}{z}, zmm0`
        ("z1_on_store_vpcompressd", &[0x62, 0xf2, 0x7d, 0xc9, 0x8b, 0x06]),
        // z=1 on compare-to-mask `vpcmpeqd k1{k2}{z}, zmm0, zmm1` -> p2 = 0xCA
        ("z1_on_cmp_vpcmpeqd", &[0x62, 0xf1, 0x7d, 0xca, 0x76, 0xc9]),
        // b=1 on register-register `vpaddd zmm0, zmm1, zmm2` -> p2 = 0x58
        ("b1_on_reg_vpaddd", &[0x62, 0xf1, 0x75, 0x58, 0xfe, 0xc2]),
        // b=1 on non-broadcast memory move `vmovdqu32 zmm0, [rsi]` -> p2 = 0x58
        ("b1_on_nonbcst_vmovdqu32", &[0x62, 0xf1, 0x7e, 0x58, 0x6f, 0x06]),
        // b=1 on non-broadcast byte op `vpaddb zmm0, zmm1, [rsi]` -> p2 = 0x58
        ("b1_on_nonbcst_vpaddb", &[0x62, 0xf1, 0x75, 0x58, 0xfc, 0x06]),
        // L'L = 3 (11b) -> p2 = 0x68
        ("ll_eq_3_vpaddd", &[0x62, 0xf1, 0x75, 0x68, 0xfe, 0xc2]),
        // Fixed EVEX bits violated: p0[3:2] != 0, mm == 0, p1[2] == 0
        ("fixed_p0_bits32_nonzero", &[0x62, 0xf5, 0x75, 0x48, 0xfe, 0xc2]),
        ("fixed_p0_mm_zero", &[0x62, 0xf0, 0x75, 0x48, 0xfe, 0xc2]),
        ("fixed_p1_bit2_zero", &[0x62, 0xf1, 0x71, 0x48, 0xfe, 0xc2]),
        // Unused V'vvvv != 0 on move (`vmovdqu32` with vvvv=1 or V'=1)
        ("unused_vvvv_nonzero_move", &[0x62, 0xf1, 0x76, 0x48, 0x6f, 0xc1]),
        ("unused_vprime_nonzero_move", &[0x62, 0xf1, 0x7e, 0x40, 0x6f, 0xc1]),
        // Non-zero mask on no-mask crypto/move op (`vaesenc`, `vpclmulqdq`, `vmovd`)
        ("mask_on_vaesenc", &[0x62, 0xf2, 0x75, 0x49, 0xdc, 0xc2]),
        ("mask_on_vpclmulqdq", &[0x62, 0xf3, 0x75, 0x49, 0x44, 0xc2, 0x00]),
        ("mask_on_vmovd", &[0x62, 0xf1, 0x7d, 0x09, 0x6e, 0xc0]),
        // Forbidden preceding prefixes before EVEX `0x62`: REX, 66, F2, F3, LOCK
        ("pfx_rex40_before_evex", &[0x40, 0x62, 0xf1, 0x75, 0x48, 0xfe, 0xc2]),
        ("pfx_rex48_before_evex", &[0x48, 0x62, 0xf1, 0x75, 0x48, 0xfe, 0xc2]),
        ("pfx_66_before_evex", &[0x66, 0x62, 0xf1, 0x75, 0x48, 0xfe, 0xc2]),
        ("pfx_f2_before_evex", &[0xf2, 0x62, 0xf1, 0x75, 0x48, 0xfe, 0xc2]),
        ("pfx_f3_before_evex", &[0xf3, 0x62, 0xf1, 0x75, 0x48, 0xfe, 0xc2]),
        ("pfx_lock_before_evex", &[0xf0, 0x62, 0xf1, 0x75, 0x48, 0xfe, 0xc2]),
        // Illegal vector width: 128-bit VPERMD (`L'L=0`) & 256-bit VBROADCASTI32X8 (`L'L=1`)
        ("vpermd_128_illegal", &[0x62, 0xf2, 0x75, 0x08, 0x36, 0xc2]),
        ("vbroadcasti32x8_256_illegal", &[0x62, 0xf2, 0x7d, 0x28, 0x5b, 0x06]),
        // VEX.R = 0 (`~R = 0` on wire, i.e. p0 bit 7 cleared) on opmask instructions where ModRM.reg
        // encodes a k-register (`k0..k7` only — SDM requires `VEX.R = 1` on wire):
        ("kmovw_vex_r0_illegal", &[0xc5, 0x78, 0x90, 0xca]),
        ("kandw_vex_r0_illegal", &[0xc5, 0x6c, 0x41, 0xcb]),
        ("knotw_vex_r0_illegal", &[0xc5, 0x78, 0x44, 0xca]),
        ("kortestw_vex_r0_illegal", &[0xc5, 0x78, 0x98, 0xca]),
        ("kshiftlw_vex_r0_illegal", &[0xc4, 0x63, 0xf9, 0x32, 0xca, 0x03]),
        // EVEX.R = 0 (`~R = 0` on wire, p0 bit 7 cleared) on EVEX compare / `VPMOV*2M` where
        // ModRM.reg encodes a k-register (SDM Table 2-41 requires `EVEX.R = 1` & `EVEX.R' = 1`):
        ("vpcmpd_evex_r0_illegal", &[0x62, 0x73, 0x7d, 0x48, 0x1f, 0xc9, 0x00]),
        ("vptestmd_evex_r0_illegal", &[0x62, 0x72, 0x7d, 0x48, 0x27, 0xc9]),
        ("vpmovd2m_evex_r0_illegal", &[0x62, 0x72, 0x7e, 0x48, 0x39, 0xc9]),
    ];

    for &(name, bytes) in illegal_raw {
        cases.push(Wave3bRefCase::bytes(
            fam_ill,
            name,
            bytes.to_vec(),
            st.clone(),
            Wave3bExpected::DecodeReject,
        ));
    }

    cases
}

// ============================================================================
// Top-Level 4-Oracle Runner (Wired Into `run-x86-trusted-tests` & `#[test]`)
// ============================================================================

/// Execute all 4 Wave 3B validation oracles against `LeanX86Oracle` (plus optional native physical
/// silicon `NativeX86Oracle` for Oracle 1 and `/usr/bin/objdump` for Oracle 2), returning a
/// standard [`X86CampaignReport`].
pub fn run_x86_wave3b_suite(
    lean: &mut LeanX86Oracle,
    native: Option<&mut NativeX86Oracle>,
    asm: &X86Assembler,
    filter: Option<&str>,
) -> Result<X86CampaignReport> {
    let start = Instant::now();
    let matches_filter = |family: &str, name: &str| match filter {
        Some(f) => name.contains(f) || family.contains(f),
        None => true,
    };

    let mut report = X86CampaignReport {
        oracle_mode: "Wave3B(NativeVEX+Objdump+SdmRef+CpuProfile)".to_string(),
        ..Default::default()
    };

    let cross_all = build_vex_evex_cross_cases();
    let cross_cases: Vec<&VexEvexCrossCase> = cross_all
        .iter()
        .filter(|c| matches_filter(c.family, &c.name))
        .collect();

    let mut ref_all = build_wave3b_sdm_ref_cases();
    ref_all.extend(build_wave3b_profile_and_illegal_cases());
    let ref_cases: Vec<&Wave3bRefCase> = ref_all
        .iter()
        .filter(|c| matches_filter(c.family, &c.name))
        .collect();

    // Batch-assemble all VEX + EVEX + Oracle 3/4 snippets in ONE `llvm-mc` invocation!
    let mut snippets = Vec::with_capacity(cross_cases.len() * 2 + ref_cases.len());
    for c in &cross_cases {
        snippets.push(c.vex_asm.clone());
        snippets.push(c.evex_asm.clone());
    }
    let ref_asm_base = snippets.len();
    let mut ref_asm_slots = Vec::new();
    for (idx, c) in ref_cases.iter().enumerate() {
        if let X86Code::Asm(s) = &c.code {
            ref_asm_slots.push(idx);
            snippets.push(s.clone());
        }
    }
    let assembled = asm.assemble_batch(&snippets)?;

    let mut cross_vex_bytes = Vec::with_capacity(cross_cases.len());
    let mut cross_evex_bytes = Vec::with_capacity(cross_cases.len());
    for i in 0..cross_cases.len() {
        cross_vex_bytes.push(assembled[2 * i].clone());
        cross_evex_bytes.push(assembled[2 * i + 1].clone());
    }
    let mut ref_bytes: Vec<Vec<u8>> = vec![Vec::new(); ref_cases.len()];
    for (i, c) in ref_cases.iter().enumerate() {
        if let X86Code::Bytes(b) = &c.code {
            ref_bytes[i] = b.clone();
        }
    }
    for (k, &slot) in ref_asm_slots.iter().enumerate() {
        ref_bytes[slot] = assembled[ref_asm_base + k].clone();
    }

    // ---- Oracle 2: `/usr/bin/objdump` encoding verification across ALL valid Wave 3B cases ----
    let mut objdump_items: Vec<(String, Vec<u8>, Vec<String>)> = Vec::new();
    for (i, c) in cross_cases.iter().enumerate() {
        objdump_items.push((
            format!("cross_evex_{}", c.name),
            cross_evex_bytes[i].clone(),
            c.disasm_expect.clone(),
        ));
    }
    for (i, c) in ref_cases.iter().enumerate() {
        if !matches!(c.expected, Wave3bExpected::DecodeReject) {
            if let Some(elen) = c.expect_len
                && ref_bytes[i].len() != elen
            {
                report.mismatches.push(X86CaseMismatch {
                    family: c.family.to_string(),
                    case_name: c.name.clone(),
                    bytes_hex: format_hex(&ref_bytes[i]),
                    step_index: None,
                    lean_outcome: "encoding_len_check".to_string(),
                    sail_outcome: None,
                    unicorn_outcome: None,
                    native_outcome: None,
                    oracle_name: "EncodingLen".to_string(),
                    diffs: vec![format!(
                        "expected assembled length {elen} (compressed disp8), got {}",
                        ref_bytes[i].len()
                    )],
                });
            }
            objdump_items.push((c.name.clone(), ref_bytes[i].clone(), c.disasm_expect.clone()));
        }
    }
    let obj_rep = verify_encodings_with_objdump(&objdump_items)?;
    if !obj_rep.skipped {
        for err in obj_rep.failures {
            report.mismatches.push(X86CaseMismatch {
                family: "wave3b_objdump".to_string(),
                case_name: "objdump_verify".to_string(),
                bytes_hex: String::new(),
                step_index: None,
                lean_outcome: "objdump".to_string(),
                sail_outcome: None,
                unicorn_outcome: None,
                native_outcome: None,
                oracle_name: "Objdump".to_string(),
                diffs: vec![err],
            });
        }
    }

    // ---- Oracle 1: Native Physical Silicon VEX vs Lean EVEX 128/256-bit Cross-Check ----
    if let Some(nat) = native
        && !cross_cases.is_empty()
    {
        let vex_inputs: Vec<X86TestInput> = cross_cases
            .iter()
            .zip(cross_vex_bytes.iter())
            .map(|(c, bs)| X86TestInput {
                code: vec![(X86_CODE_BASE, bs.clone())],
                mem: c.mem.clone(),
                mapped: vec![
                    (X86_CODE_BASE, 0x1000, PERM_RX),
                    (X86_DATA_BASE, X86_DATA_LEN, PERM_RW),
                ],
                watch: c.watch.clone(),
                initial: c.initial.base.clone(),
                exit_rip: X86_NO_EXIT_RIP,
                max_steps: 1,
                cpu_profile: None,
            })
            .collect();
        let evex_inputs: Vec<X86FullTestInput> = cross_cases
            .iter()
            .zip(cross_evex_bytes.iter())
            .map(|(c, bs)| {
                build_full_input(bs.clone(), &c.mem, &c.watch, &c.initial, json!("x86_64_v4_crypto"))
            })
            .collect();

        let nat_outs = nat.run_batch(&vex_inputs);
        let lean_outs = lean.run_full_batch(&evex_inputs);

        for (i, c) in cross_cases.iter().enumerate() {
            report.counts.total_cases += 1;
            *report.family_counts.entry(c.family.to_string()).or_insert(0) += 1;
            let n = &nat_outs[i];
            let l = &lean_outs[i];
            match (n, l) {
                (X86Outcome::Ok(no), X86FullOutcome::Ok(lo)) => {
                    // Build expected full state from Native VEX post-state + EVEX upper-256 zeroing rule!
                    let mut exp = X86FullState {
                        base: no.state.clone(),
                        avx512: c.initial.avx512.clone(),
                    };
                    exp.base.rip = X86_CODE_BASE + cross_evex_bytes[i].len() as u64;
                    if let Some(dst) = c.dst_zmm {
                        exp.avx512.zmm_hi[dst] = [0u64; 4];
                    }
                    let diffs = exp.diff_full(
                        &lo.state,
                        lo.undef_flags_mask,
                        lo.undef_gpr_mask,
                        lo.undef_gpr_hi32_mask,
                    );
                    if diffs.is_empty() {
                        report.counts.executed_compared += 1;
                    } else {
                        report.mismatches.push(X86CaseMismatch {
                            family: c.family.to_string(),
                            case_name: c.name.clone(),
                            bytes_hex: format_hex(&cross_evex_bytes[i]),
                            step_index: None,
                            lean_outcome: l.summary(),
                            sail_outcome: None,
                            unicorn_outcome: None,
                            native_outcome: Some(n.summary()),
                            oracle_name: "NativeVEX_vs_LeanEVEX".to_string(),
                            diffs,
                        });
                    }
                }
                _ => {
                    report.mismatches.push(X86CaseMismatch {
                        family: c.family.to_string(),
                        case_name: c.name.clone(),
                        bytes_hex: format_hex(&cross_evex_bytes[i]),
                        step_index: None,
                        lean_outcome: l.summary(),
                        sail_outcome: None,
                        unicorn_outcome: None,
                        native_outcome: Some(n.summary()),
                        oracle_name: "NativeVEX_vs_LeanEVEX".to_string(),
                        diffs: vec![format!(
                            "outcome kind mismatch: native_vex={} vs lean_evex={}",
                            n.summary(),
                            l.summary()
                        )],
                    });
                }
            }
        }
    }

    // ---- Oracles 3 & 4: SDM Reference Evaluator + CpuProfile & Illegal-EVEX Matrix ----
    if !ref_cases.is_empty() {
        let full_inputs: Vec<X86FullTestInput> = ref_cases
            .iter()
            .zip(ref_bytes.iter())
            .map(|(c, bs)| build_full_input(bs.clone(), &c.mem, &c.watch, &c.initial, c.cpu_profile.clone()))
            .collect();
        let lean_outs = lean.run_full_batch(&full_inputs);

        for (i, c) in ref_cases.iter().enumerate() {
            report.counts.total_cases += 1;
            *report.family_counts.entry(c.family.to_string()).or_insert(0) += 1;
            let l = &lean_outs[i];
            match (&c.expected, l) {
                (Wave3bExpected::Ok(exp_template), X86FullOutcome::Ok(lo)) => {
                    let mut exp = (**exp_template).clone();
                    exp.base.rip = X86_CODE_BASE + ref_bytes[i].len() as u64;
                    let diffs = exp.diff_full(
                        &lo.state,
                        lo.undef_flags_mask,
                        lo.undef_gpr_mask,
                        lo.undef_gpr_hi32_mask,
                    );
                    if diffs.is_empty() {
                        report.counts.executed_compared += 1;
                    } else {
                        report.mismatches.push(X86CaseMismatch {
                            family: c.family.to_string(),
                            case_name: c.name.clone(),
                            bytes_hex: format_hex(&ref_bytes[i]),
                            step_index: None,
                            lean_outcome: l.summary(),
                            sail_outcome: None,
                            unicorn_outcome: None,
                            native_outcome: None,
                            oracle_name: "SdmRef".to_string(),
                            diffs,
                        });
                    }
                }
                (Wave3bExpected::AnyOk, X86FullOutcome::Ok(_)) => {
                    report.counts.executed_compared += 1;
                }
                (Wave3bExpected::Fault(exp_kind), X86FullOutcome::Fault(got_kind, _))
                    if exp_kind == got_kind =>
                {
                    report.counts.fault_compared += 1;
                }
                (
                    Wave3bExpected::DecodeReject,
                    X86FullOutcome::Unmodeled(_) | X86FullOutcome::Fault(X86FaultKind::Undefined, _),
                ) => {
                    // Also confirm `decode` RPC returns None for illegal encodings.
                    match lean.decode(&ref_bytes[i]) {
                        Ok(None) => report.counts.fault_compared += 1,
                        other => report.mismatches.push(X86CaseMismatch {
                            family: c.family.to_string(),
                            case_name: c.name.clone(),
                            bytes_hex: format_hex(&ref_bytes[i]),
                            step_index: None,
                            lean_outcome: l.summary(),
                            sail_outcome: None,
                            unicorn_outcome: None,
                            native_outcome: None,
                            oracle_name: "IllegalEvexDecode".to_string(),
                            diffs: vec![format!("expected decode=None, got {other:?}")],
                        }),
                    }
                }
                _ => {
                    let exp_desc = match &c.expected {
                        Wave3bExpected::Ok(_) => "Ok(exact_state)".to_string(),
                        Wave3bExpected::AnyOk => "Ok(_)".to_string(),
                        Wave3bExpected::Fault(k) => format!("Fault({k:?})"),
                        Wave3bExpected::DecodeReject => "DecodeReject(Unmodeled/#UD)".to_string(),
                    };
                    report.mismatches.push(X86CaseMismatch {
                        family: c.family.to_string(),
                        case_name: c.name.clone(),
                        bytes_hex: format_hex(&ref_bytes[i]),
                        step_index: None,
                        lean_outcome: l.summary(),
                        sail_outcome: None,
                        unicorn_outcome: None,
                        native_outcome: None,
                        oracle_name: "Wave3bRef".to_string(),
                        diffs: vec![format!("expected {exp_desc}, got {}", l.summary())],
                    });
                }
            }
        }
    }

    report.elapsed_secs = start.elapsed().as_secs_f64();
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::x86_lean::ensure_x86_diff_eval_bin;

    /// Pure-Rust offline validation (zero dependency on `x86_diff_eval` build):
    /// 1. Self-checks the independent Intel SDM Rev. 093 reference math (FIPS-197 AES-128 full
    ///    10-round identities, `GF(2^8)` invertibility & S-Box identities, `PCLMULQDQ`, `VPMADD52`,
    ///    `VPTERNLOG`, `VPDP*` saturation, `VPCOMPRESS`/`VPEXPAND` round-trip).
    /// 2. Assembles ALL Wave 3B instructions via `llvm-mc` and verifies EVERY valid encoding with
    ///    Oracle 2 (`/usr/bin/objdump -D -b binary -m i386:x86-64 --insn-width=15`).
    /// 3. Smoke-tests all Oracle 1 VEX baselines natively on physical x86-64 silicon!
    #[test]
    fn test_x86_wave3b_offline_oracles_objdump_and_native_vex() {
        // 1. Algebraic & NIST FIPS-197 self-checks on our pure-Rust SDM reference kernels.
        assert_eq!(ref_aes_round_128(FIPS197_S0, FIPS197_K1, false, false), FIPS197_S1);
        assert_eq!(ref_aes_round_128(FIPS197_S1, FIPS197_K2, false, false), FIPS197_S2);
        assert_eq!(ref_aes_round_128(FIPS197_S9, FIPS197_K10, false, true), FIPS197_CT);
        assert_eq!(ref_gf2p8_mul(0x57, 0x83), 0xc1);
        assert_eq!(ref_aes_sbox(0x00), 0x63);
        assert_eq!(ref_aes_sbox(0x53), 0xed);
        assert_eq!(ref_aes_sbox(0xff), 0x16);
        for x in 0u8..=255 {
            assert_eq!(ref_aes_inv_sbox(ref_aes_sbox(x)), x, "AES SBox round-trip {x:#x}");
            if x != 0 {
                assert_eq!(ref_gf2p8_mul(x, ref_gf2p8_inv(x)), 1, "GF(2^8) inv {x:#x}");
            }
        }
        assert_eq!(ref_clmul64(1u64 << 63, 1u64 << 63), 1u128 << 126);
        assert_eq!(ref_concat_shift(true, ElemSz::W16, 0x1234, 0xabcd, 4), 0x234a);
        assert_eq!(ref_concat_shift(false, ElemSz::W16, 0xabcd, 0x1234, 4), 0xd123);

        // 2. Assemble all Oracle 1, 3, and 4 snippets and verify every encoding with Oracle 2 (objdump).
        let asm = X86Assembler::discover().expect("discover llvm-mc");
        let cross = build_vex_evex_cross_cases();
        let mut refs = build_wave3b_sdm_ref_cases();
        let prof_ill = build_wave3b_profile_and_illegal_cases();
        let ref_count = refs.len();
        let prof_ill_count = prof_ill.len();
        refs.extend(prof_ill);

        let mut snippets = Vec::new();
        for c in &cross {
            snippets.push(c.vex_asm.clone());
            snippets.push(c.evex_asm.clone());
        }
        let ref_base = snippets.len();
        let mut ref_slots = Vec::new();
        for (i, c) in refs.iter().enumerate() {
            if let X86Code::Asm(s) = &c.code {
                ref_slots.push(i);
                snippets.push(s.clone());
            }
        }
        let assembled = asm.assemble_batch(&snippets).expect("assemble all Wave 3B cases");

        let mut objdump_items = Vec::new();
        for (i, c) in cross.iter().enumerate() {
            let evex_bs = &assembled[2 * i + 1];
            assert_eq!(evex_bs[0], 0x62, "Oracle 1 `{}` EVEX must start with 0x62", c.name);
            objdump_items.push((format!("cross_{}", c.name), evex_bs.clone(), c.disasm_expect.clone()));
        }
        for (k, &slot) in ref_slots.iter().enumerate() {
            let bs = &assembled[ref_base + k];
            let c = &refs[slot];
            if let Some(elen) = c.expect_len {
                assert_eq!(
                    bs.len(),
                    elen,
                    "compressed disp8 length mismatch on `{}` (bytes={})",
                    c.name,
                    format_hex(bs)
                );
            }
            if !matches!(c.expected, Wave3bExpected::DecodeReject) {
                objdump_items.push((c.name.clone(), bs.clone(), c.disasm_expect.clone()));
            }
        }

        let obj_rep = verify_encodings_with_objdump(&objdump_items).expect("objdump verify");
        assert!(
            obj_rep.failures.is_empty(),
            "Oracle 2 objdump failures ({}):\n{}",
            obj_rep.failures.len(),
            obj_rep.failures.iter().take(25).cloned().collect::<Vec<_>>().join("\n")
        );

        // 3. Execute all Oracle 1 VEX baselines natively on physical host silicon!
        let mut native = NativeX86Oracle::new().expect("init NativeX86Oracle");
        let vex_inputs: Vec<X86TestInput> = cross
            .iter()
            .enumerate()
            .map(|(i, c)| X86TestInput {
                code: vec![(X86_CODE_BASE, assembled[2 * i].clone())],
                mem: c.mem.clone(),
                mapped: vec![
                    (X86_CODE_BASE, 0x1000, PERM_RX),
                    (X86_DATA_BASE, X86_DATA_LEN, PERM_RW),
                ],
                watch: c.watch.clone(),
                initial: c.initial.base.clone(),
                exit_rip: X86_NO_EXIT_RIP,
                max_steps: 1,
                cpu_profile: None,
            })
            .collect();
        let nat_outs = native.run_batch(&vex_inputs);
        let mut nat_failures = Vec::new();
        for (i, c) in cross.iter().enumerate() {
            if !matches!(nat_outs[i], X86Outcome::Ok(_)) {
                nat_failures.push(format!("{}: {}", c.name, nat_outs[i].summary()));
            }
        }
        assert!(
            nat_failures.is_empty(),
            "Oracle 1 Native VEX baseline failures:\n{}",
            nat_failures.join("\n")
        );

        eprintln!(
            "Wave 3B offline oracles passed: Oracle1_NativeVEX={} | Oracle2_Objdump={} (skipped={}) | Oracle3_SdmRef={} | Oracle4_ProfileAndIllegal={}",
            cross.len(),
            obj_rep.total_checked,
            obj_rep.skipped,
            ref_count,
            prof_ill_count,
        );
    }

    /// Full 4-oracle Wave 3B validation against Lean `x86_diff_eval`:
    /// Oracle 1 (Native Silicon VEX vs Lean EVEX 128/256), Oracle 2 (`objdump`),
    /// Oracle 3 (Independent SDM Rev. 093 Reference Evaluator), and Oracle 4 (`CpuProfile` &
    /// Illegal-EVEX `#UD` Matrix).
    #[test]
    fn test_x86_wave3b() {
        let repo_root = crate::default_repo_root();
        let bin = ensure_x86_diff_eval_bin(&repo_root, None).expect("x86_diff_eval bin");
        let mut lean = LeanX86Oracle::spawn(&bin).expect("spawn LeanX86Oracle");
        let mut native = NativeX86Oracle::new().ok();
        let asm = X86Assembler::discover().expect("discover llvm-mc");

        let rep = run_x86_wave3b_suite(&mut lean, native.as_mut(), &asm, None)
            .expect("run_x86_wave3b_suite");
        eprintln!(
            "Wave 3B 4-oracle Lean validation: total={} (exec={} fault={}) | mismatches={} | families={:?} | {:.2}s",
            rep.counts.total_cases,
            rep.counts.executed_compared,
            rep.counts.fault_compared,
            rep.mismatches.len(),
            rep.family_counts,
            rep.elapsed_secs
        );
        assert!(
            rep.mismatches.is_empty(),
            "Wave 3B mismatches ({}):\n{:#?}",
            rep.mismatches.len(),
            rep.mismatches.iter().take(20).collect::<Vec<_>>()
        );
    }
}
