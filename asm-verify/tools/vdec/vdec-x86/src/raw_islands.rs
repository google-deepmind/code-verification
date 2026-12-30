// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Pure-only `X86RawId` island table with `.classicCt` `RawTiming` classification.
//!
//! Indices `0..=2` match `ProofLib.X86.V4.Arch` (`rawPxor = 0`, `rawBsf64 = 1`, `rawAddsd = 2`)
//! 1-to-1 (`RawEffect`, `RawTiming`, `arg_tys`, `ret_tys`) so emitted Lean `V4Fn`s pass
//! `V4Fn.wf x86RawTable ... = true` directly.
//!
//! Mirrors `X86/Trusted/Linux/Effects.lean`'s vendor-neutral `.classicCt` classification:
//! - `RawTiming::DitSafe`: crypto (`aesenc`, `aesenclast`, `aesdec`, `aesdeclast`, `pclmulqdq`,
//!   `sha256rnds2`, `sha256msg1`, `sha256msg2`), integer SIMD (`pshufb`, `pxor`, `pand`, `por`,
//!   `pandn`, `pcmpeq*`, `pcmpgt*`, `pmovmskb`, `padd*`, `psub*`, `pminub`, `pmaxub`, `pavgb`,
//!   `pmuludq`, `packuswb`, `punpck*`, `pshuf*`, immediate-count `psll*`/`psrl*`/`psra*`,
//!   `pextrw`, `pinsrw`), and scalar-XMM lane conversions (`zext64_to_v128`, `trunc_v128_to_64`).
//! - `RawTiming::LeakInputs`: bit-scan / population-count instructions (`bsf`, `bsr`, `tzcnt`,
//!   `lzcnt`, `popcnt`) and register/memory-count SSE2 packed shifts (`PslldqReg..=PsradReg`).
//! - `RawTiming::VarTime`: rotate-through-carry (`rcl`/`rcr`), scalar IEEE-754 floating-point
//!   instructions (`addss/sd`, `subss/sd`, `mulss/sd`, `divss/sd`, `sqrtss/sd`, `minss/sd`,
//!   `maxss/sd`, `ucomiss/sd`, `comiss/sd`, `cvt*`) and MXCSR operations (`stmxcsr`/`ldmxcsr`),
//!   admissible under `LeakModel::Erased` and fail-closed under `LeakModel::Traced`.

use vdec_core::ir::{RawEffect, RawId, RawOpSpec, RawTiming, Ty, W};

/// Canonical `RawId` numbering for pure-only x86-64 islands.
///
/// `0 = Pxor` (`rawPxor`), `1 = Bsf64` (`rawBsf64`), and `2 = Addsd` (`rawAddsd`) match
/// `ProofLib.X86.V4.Arch.x86RawTable` verbatim.
#[repr(u32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum X86RawId {
    // ── Landed `ProofLib.X86.V4.Arch.x86RawTable` entries (`0..=2`) ──────────────────────────
    Pxor = 0,
    Bsf64 = 1,
    Addsd = 2,

    // ── Constant-time (`RawTiming::DitSafe`) crypto & core bitwise SIMD islands (`3..=13`) ──
    Aesenc = 3,
    Aesenclast = 4,
    Aesdec = 5,
    Aesdeclast = 6,
    Pclmulqdq = 7,
    Sha256rnds2 = 8,
    Sha256msg1 = 9,
    Sha256msg2 = 10,
    Pshufb = 11,
    Pand = 12,
    Por = 13,

    // ── Integer bit-scan / popcnt (`RawTiming::LeakInputs`, `14..=17`) ──────────────────────
    Bsr64 = 14,
    Tzcnt64 = 15,
    Lzcnt64 = 16,
    Popcnt64 = 17,

    // ── Core scalar double FP (`RawTiming::VarTime`, `18..=21`) ─────────────────────────────
    Subsd = 18,
    Mulsd = 19,
    Divsd = 20,
    Sqrtsd = 21,

    // ── Scalar <-> XMM lane helpers & `pandn` (`RawTiming::DitSafe`, `22..=24`) ─────────────
    Zext64ToV128 = 22,
    TruncV128To64 = 23,
    Pandn = 24,

    // ── SSE2 packed integer compares & byte-MSB mask (`RawTiming::DitSafe`, `25..=31`) ──────
    Pcmpeqb = 25,
    Pcmpeqw = 26,
    Pcmpeqd = 27,
    Pcmpgtb = 28,
    Pcmpgtw = 29,
    Pcmpgtd = 30,
    Pmovmskb = 31,

    // ── SSE2 packed integer arithmetic, min/max/avg, mul, pack (`DitSafe`, `32..=44`) ───────
    Paddb = 32,
    Paddw = 33,
    Paddd = 34,
    Paddq = 35,
    Psubb = 36,
    Psubw = 37,
    Psubd = 38,
    Psubq = 39,
    Pminub = 40,
    Pmaxub = 41,
    Pavgb = 42,
    Pmuludq = 43,
    Packuswb = 44,

    // ── SSE2 packed unpack (`RawTiming::DitSafe`, `45..=52`) ────────────────────────────────
    Punpcklbw = 45,
    Punpckhbw = 46,
    Punpcklwd = 47,
    Punpckhwd = 48,
    Punpckldq = 49,
    Punpckhdq = 50,
    Punpcklqdq = 51,
    Punpckhqdq = 52,

    // ── SSE2 packed shuffles, shifts, extract/insert (`RawTiming::DitSafe`, `53..=67`) ──────
    Pshufd = 53,
    Pshufhw = 54,
    Pshuflw = 55,
    Pslldq = 56,
    Psrldq = 57,
    Psllw = 58,
    Pslld = 59,
    Psllq = 60,
    Psrlw = 61,
    Psrld = 62,
    Psrlq = 63,
    Psraw = 64,
    Psrad = 65,
    Pextrw = 66,
    Pinsrw = 67,

    // ── Scalar single/double FP arithmetic, min/max (`RawTiming::VarTime`, `68..=76`) ───────
    Addss = 68,
    Subss = 69,
    Mulss = 70,
    Divss = 71,
    Sqrtss = 72,
    Minss = 73,
    Maxss = 74,
    Minsd = 75,
    Maxsd = 76,

    // ── Scalar FP unordered/ordered compares (`RawTiming::VarTime`, `77..=80`) ──────────────
    Ucomiss = 77,
    Ucomisd = 78,
    Comiss = 79,
    Comisd = 80,

    // ── Scalar FP <-> integer & precision conversions (`RawTiming::VarTime`, `81..=94`) ─────
    Cvtsi2ss32 = 81,
    Cvtsi2ss64 = 82,
    Cvtsi2sd32 = 83,
    Cvtsi2sd64 = 84,
    Cvttss2si32 = 85,
    Cvttss2si64 = 86,
    Cvttsd2si32 = 87,
    Cvttsd2si64 = 88,
    Cvtss2si32 = 89,
    Cvtss2si64 = 90,
    Cvtsd2si32 = 91,
    Cvtsd2si64 = 92,
    Cvtss2sd = 93,
    Cvtsd2ss = 94,

    // ── MXCSR helpers for `stmxcsr` / `ldmxcsr` (`RawTiming::VarTime`, `95..=96`) ───────────
    ReadMxcsr = 95,
    ValidateMxcsr = 96,

    // ── Scalar FP predicate mask compares (`cmpss`/`cmpsd`, `RawTiming::VarTime`, `97..=98`) ──
    Cmpss = 97,
    Cmpsd = 98,

    // ── Register/memory-count SSE2 packed shifts (`RawTiming::LeakInputs`, `99..=108`) ──────
    PslldqReg = 99,
    PsrldqReg = 100,
    PsllwReg = 101,
    PslldReg = 102,
    PsllqReg = 103,
    PsrlwReg = 104,
    PsrldReg = 105,
    PsrlqReg = 106,
    PsrawReg = 107,
    PsradReg = 108,

    // ── Rotate-through-carry `rcl`/`rcr` (`RawTiming::VarTime`, `109..=110`) ────────────────
    Rcl = 109,
    Rcr = 110,

    // ── SSSE3 / SSE2-ext / AVX2 packed integer, blend, broadcast, permute, test (`DitSafe`, `111..=123`) ──
    Pmulhuw = 111,
    Pmullw = 112,
    Psubusb = 113,
    Pmaddubsw = 114,
    Pmaddwd = 115,
    Pblendw = 116,
    Pblendd = 117,
    BroadcastB = 118,
    BroadcastW = 119,
    BroadcastD = 120,
    AvxVpermd = 121,
    AvxVpermq = 122,
    AvxVptest256 = 123,
}

impl X86RawId {
    /// Complete ordered list of all `X86RawId` variants (`0..=110`), matching their `u32` IDs.
    pub const ALL: &'static [X86RawId] = &[
        X86RawId::Pxor,
        X86RawId::Bsf64,
        X86RawId::Addsd,
        X86RawId::Aesenc,
        X86RawId::Aesenclast,
        X86RawId::Aesdec,
        X86RawId::Aesdeclast,
        X86RawId::Pclmulqdq,
        X86RawId::Sha256rnds2,
        X86RawId::Sha256msg1,
        X86RawId::Sha256msg2,
        X86RawId::Pshufb,
        X86RawId::Pand,
        X86RawId::Por,
        X86RawId::Bsr64,
        X86RawId::Tzcnt64,
        X86RawId::Lzcnt64,
        X86RawId::Popcnt64,
        X86RawId::Subsd,
        X86RawId::Mulsd,
        X86RawId::Divsd,
        X86RawId::Sqrtsd,
        X86RawId::Zext64ToV128,
        X86RawId::TruncV128To64,
        X86RawId::Pandn,
        X86RawId::Pcmpeqb,
        X86RawId::Pcmpeqw,
        X86RawId::Pcmpeqd,
        X86RawId::Pcmpgtb,
        X86RawId::Pcmpgtw,
        X86RawId::Pcmpgtd,
        X86RawId::Pmovmskb,
        X86RawId::Paddb,
        X86RawId::Paddw,
        X86RawId::Paddd,
        X86RawId::Paddq,
        X86RawId::Psubb,
        X86RawId::Psubw,
        X86RawId::Psubd,
        X86RawId::Psubq,
        X86RawId::Pminub,
        X86RawId::Pmaxub,
        X86RawId::Pavgb,
        X86RawId::Pmuludq,
        X86RawId::Packuswb,
        X86RawId::Punpcklbw,
        X86RawId::Punpckhbw,
        X86RawId::Punpcklwd,
        X86RawId::Punpckhwd,
        X86RawId::Punpckldq,
        X86RawId::Punpckhdq,
        X86RawId::Punpcklqdq,
        X86RawId::Punpckhqdq,
        X86RawId::Pshufd,
        X86RawId::Pshufhw,
        X86RawId::Pshuflw,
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
        X86RawId::Cvtsi2ss64,
        X86RawId::Cvtsi2sd32,
        X86RawId::Cvtsi2sd64,
        X86RawId::Cvttss2si32,
        X86RawId::Cvttss2si64,
        X86RawId::Cvttsd2si32,
        X86RawId::Cvttsd2si64,
        X86RawId::Cvtss2si32,
        X86RawId::Cvtss2si64,
        X86RawId::Cvtsd2si32,
        X86RawId::Cvtsd2si64,
        X86RawId::Cvtss2sd,
        X86RawId::Cvtsd2ss,
        X86RawId::ReadMxcsr,
        X86RawId::ValidateMxcsr,
        X86RawId::Cmpss,
        X86RawId::Cmpsd,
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
        X86RawId::Rcl,
        X86RawId::Rcr,
        X86RawId::Pmulhuw,
        X86RawId::Pmullw,
        X86RawId::Psubusb,
        X86RawId::Pmaddubsw,
        X86RawId::Pmaddwd,
        X86RawId::Pblendw,
        X86RawId::Pblendd,
        X86RawId::BroadcastB,
        X86RawId::BroadcastW,
        X86RawId::BroadcastD,
        X86RawId::AvxVpermd,
        X86RawId::AvxVpermq,
        X86RawId::AvxVptest256,
    ];

    pub const fn id(self) -> RawId {
        self as RawId
    }

    pub const fn name(self) -> &'static str {
        match self {
            X86RawId::Pxor => "x86.pxor",
            X86RawId::Bsf64 => "x86.bsf64",
            X86RawId::Addsd => "x86.addsd",
            X86RawId::Aesenc => "x86.aesenc",
            X86RawId::Aesenclast => "x86.aesenclast",
            X86RawId::Aesdec => "x86.aesdec",
            X86RawId::Aesdeclast => "x86.aesdeclast",
            X86RawId::Pclmulqdq => "x86.pclmulqdq",
            X86RawId::Sha256rnds2 => "x86.sha256rnds2",
            X86RawId::Sha256msg1 => "x86.sha256msg1",
            X86RawId::Sha256msg2 => "x86.sha256msg2",
            X86RawId::Pshufb => "x86.pshufb",
            X86RawId::Pand => "x86.pand",
            X86RawId::Por => "x86.por",
            X86RawId::Bsr64 => "x86.bsr64",
            X86RawId::Tzcnt64 => "x86.tzcnt64",
            X86RawId::Lzcnt64 => "x86.lzcnt64",
            X86RawId::Popcnt64 => "x86.popcnt64",
            X86RawId::Subsd => "x86.subsd",
            X86RawId::Mulsd => "x86.mulsd",
            X86RawId::Divsd => "x86.divsd",
            X86RawId::Sqrtsd => "x86.sqrtsd",
            X86RawId::Zext64ToV128 => "x86.zext64_to_v128",
            X86RawId::TruncV128To64 => "x86.trunc_v128_to_64",
            X86RawId::Pandn => "x86.pandn",
            X86RawId::Pcmpeqb => "x86.pcmpeqb",
            X86RawId::Pcmpeqw => "x86.pcmpeqw",
            X86RawId::Pcmpeqd => "x86.pcmpeqd",
            X86RawId::Pcmpgtb => "x86.pcmpgtb",
            X86RawId::Pcmpgtw => "x86.pcmpgtw",
            X86RawId::Pcmpgtd => "x86.pcmpgtd",
            X86RawId::Pmovmskb => "x86.pmovmskb",
            X86RawId::Paddb => "x86.paddb",
            X86RawId::Paddw => "x86.paddw",
            X86RawId::Paddd => "x86.paddd",
            X86RawId::Paddq => "x86.paddq",
            X86RawId::Psubb => "x86.psubb",
            X86RawId::Psubw => "x86.psubw",
            X86RawId::Psubd => "x86.psubd",
            X86RawId::Psubq => "x86.psubq",
            X86RawId::Pminub => "x86.pminub",
            X86RawId::Pmaxub => "x86.pmaxub",
            X86RawId::Pavgb => "x86.pavgb",
            X86RawId::Pmuludq => "x86.pmuludq",
            X86RawId::Packuswb => "x86.packuswb",
            X86RawId::Punpcklbw => "x86.punpcklbw",
            X86RawId::Punpckhbw => "x86.punpckhbw",
            X86RawId::Punpcklwd => "x86.punpcklwd",
            X86RawId::Punpckhwd => "x86.punpckhwd",
            X86RawId::Punpckldq => "x86.punpckldq",
            X86RawId::Punpckhdq => "x86.punpckhdq",
            X86RawId::Punpcklqdq => "x86.punpcklqdq",
            X86RawId::Punpckhqdq => "x86.punpckhqdq",
            X86RawId::Pshufd => "x86.pshufd",
            X86RawId::Pshufhw => "x86.pshufhw",
            X86RawId::Pshuflw => "x86.pshuflw",
            X86RawId::Pslldq => "x86.pslldq",
            X86RawId::Psrldq => "x86.psrldq",
            X86RawId::Psllw => "x86.psllw",
            X86RawId::Pslld => "x86.pslld",
            X86RawId::Psllq => "x86.psllq",
            X86RawId::Psrlw => "x86.psrlw",
            X86RawId::Psrld => "x86.psrld",
            X86RawId::Psrlq => "x86.psrlq",
            X86RawId::Psraw => "x86.psraw",
            X86RawId::Psrad => "x86.psrad",
            X86RawId::Pextrw => "x86.pextrw",
            X86RawId::Pinsrw => "x86.pinsrw",
            X86RawId::Addss => "x86.addss",
            X86RawId::Subss => "x86.subss",
            X86RawId::Mulss => "x86.mulss",
            X86RawId::Divss => "x86.divss",
            X86RawId::Sqrtss => "x86.sqrtss",
            X86RawId::Minss => "x86.minss",
            X86RawId::Maxss => "x86.maxss",
            X86RawId::Minsd => "x86.minsd",
            X86RawId::Maxsd => "x86.maxsd",
            X86RawId::Ucomiss => "x86.ucomiss",
            X86RawId::Ucomisd => "x86.ucomisd",
            X86RawId::Comiss => "x86.comiss",
            X86RawId::Comisd => "x86.comisd",
            X86RawId::Cvtsi2ss32 => "x86.cvtsi2ss32",
            X86RawId::Cvtsi2ss64 => "x86.cvtsi2ss64",
            X86RawId::Cvtsi2sd32 => "x86.cvtsi2sd32",
            X86RawId::Cvtsi2sd64 => "x86.cvtsi2sd64",
            X86RawId::Cvttss2si32 => "x86.cvttss2si32",
            X86RawId::Cvttss2si64 => "x86.cvttss2si64",
            X86RawId::Cvttsd2si32 => "x86.cvttsd2si32",
            X86RawId::Cvttsd2si64 => "x86.cvttsd2si64",
            X86RawId::Cvtss2si32 => "x86.cvtss2si32",
            X86RawId::Cvtss2si64 => "x86.cvtss2si64",
            X86RawId::Cvtsd2si32 => "x86.cvtsd2si32",
            X86RawId::Cvtsd2si64 => "x86.cvtsd2si64",
            X86RawId::Cvtss2sd => "x86.cvtss2sd",
            X86RawId::Cvtsd2ss => "x86.cvtsd2ss",
            X86RawId::ReadMxcsr => "x86.read_mxcsr",
            X86RawId::ValidateMxcsr => "x86.validate_mxcsr",
            X86RawId::Cmpss => "x86.cmpss",
            X86RawId::Cmpsd => "x86.cmpsd",
            X86RawId::PslldqReg => "x86.pslldq_reg",
            X86RawId::PsrldqReg => "x86.psrldq_reg",
            X86RawId::PsllwReg => "x86.psllw_reg",
            X86RawId::PslldReg => "x86.pslld_reg",
            X86RawId::PsllqReg => "x86.psllq_reg",
            X86RawId::PsrlwReg => "x86.psrlw_reg",
            X86RawId::PsrldReg => "x86.psrld_reg",
            X86RawId::PsrlqReg => "x86.psrlq_reg",
            X86RawId::PsrawReg => "x86.psraw_reg",
            X86RawId::PsradReg => "x86.psrad_reg",
            X86RawId::Rcl => "x86.rcl",
            X86RawId::Rcr => "x86.rcr",
            X86RawId::Pmulhuw => "x86.pmulhuw",
            X86RawId::Pmullw => "x86.pmullw",
            X86RawId::Psubusb => "x86.psubusb",
            X86RawId::Pmaddubsw => "x86.pmaddubsw",
            X86RawId::Pmaddwd => "x86.pmaddwd",
            X86RawId::Pblendw => "x86.pblendw",
            X86RawId::Pblendd => "x86.pblendd",
            X86RawId::BroadcastB => "x86.broadcast_b",
            X86RawId::BroadcastW => "x86.broadcast_w",
            X86RawId::BroadcastD => "x86.broadcast_d",
            X86RawId::AvxVpermd => "x86.avx_vpermd",
            X86RawId::AvxVpermq => "x86.avx_vpermq",
            X86RawId::AvxVptest256 => "x86.avx_vptest256",
        }
    }

    pub const fn effect(self) -> RawEffect {
        match self {
            X86RawId::Bsf64 | X86RawId::ReadMxcsr | X86RawId::Rcl | X86RawId::Rcr => {
                RawEffect::PureUndef
            }
            _ => RawEffect::PureDet,
        }
    }

    pub const fn timing(self) -> RawTiming {
        match self {
            X86RawId::Pxor
            | X86RawId::Aesenc
            | X86RawId::Aesenclast
            | X86RawId::Aesdec
            | X86RawId::Aesdeclast
            | X86RawId::Pclmulqdq
            | X86RawId::Sha256rnds2
            | X86RawId::Sha256msg1
            | X86RawId::Sha256msg2
            | X86RawId::Pshufb
            | X86RawId::Pand
            | X86RawId::Por
            | X86RawId::Zext64ToV128
            | X86RawId::TruncV128To64
            | X86RawId::Pandn
            | X86RawId::Pcmpeqb
            | X86RawId::Pcmpeqw
            | X86RawId::Pcmpeqd
            | X86RawId::Pcmpgtb
            | X86RawId::Pcmpgtw
            | X86RawId::Pcmpgtd
            | X86RawId::Pmovmskb
            | X86RawId::Paddb
            | X86RawId::Paddw
            | X86RawId::Paddd
            | X86RawId::Paddq
            | X86RawId::Psubb
            | X86RawId::Psubw
            | X86RawId::Psubd
            | X86RawId::Psubq
            | X86RawId::Pminub
            | X86RawId::Pmaxub
            | X86RawId::Pavgb
            | X86RawId::Pmuludq
            | X86RawId::Packuswb
            | X86RawId::Punpcklbw
            | X86RawId::Punpckhbw
            | X86RawId::Punpcklwd
            | X86RawId::Punpckhwd
            | X86RawId::Punpckldq
            | X86RawId::Punpckhdq
            | X86RawId::Punpcklqdq
            | X86RawId::Punpckhqdq
            | X86RawId::Pshufd
            | X86RawId::Pshufhw
            | X86RawId::Pshuflw
            | X86RawId::Pslldq
            | X86RawId::Psrldq
            | X86RawId::Psllw
            | X86RawId::Pslld
            | X86RawId::Psllq
            | X86RawId::Psrlw
            | X86RawId::Psrld
            | X86RawId::Psrlq
            | X86RawId::Psraw
            | X86RawId::Psrad
            | X86RawId::Pextrw
            | X86RawId::Pinsrw
            | X86RawId::Pmulhuw
            | X86RawId::Pmullw
            | X86RawId::Psubusb
            | X86RawId::Pmaddubsw
            | X86RawId::Pmaddwd
            | X86RawId::Pblendw
            | X86RawId::Pblendd
            | X86RawId::BroadcastB
            | X86RawId::BroadcastW
            | X86RawId::BroadcastD
            | X86RawId::AvxVpermd
            | X86RawId::AvxVpermq
            | X86RawId::AvxVptest256 => RawTiming::DitSafe,

            X86RawId::Bsf64
            | X86RawId::Bsr64
            | X86RawId::Tzcnt64
            | X86RawId::Lzcnt64
            | X86RawId::Popcnt64
            | X86RawId::PslldqReg
            | X86RawId::PsrldqReg
            | X86RawId::PsllwReg
            | X86RawId::PslldReg
            | X86RawId::PsllqReg
            | X86RawId::PsrlwReg
            | X86RawId::PsrldReg
            | X86RawId::PsrlqReg
            | X86RawId::PsrawReg
            | X86RawId::PsradReg => RawTiming::LeakInputs,

            X86RawId::Addsd
            | X86RawId::Subsd
            | X86RawId::Mulsd
            | X86RawId::Divsd
            | X86RawId::Sqrtsd
            | X86RawId::Addss
            | X86RawId::Subss
            | X86RawId::Mulss
            | X86RawId::Divss
            | X86RawId::Sqrtss
            | X86RawId::Minss
            | X86RawId::Maxss
            | X86RawId::Minsd
            | X86RawId::Maxsd
            | X86RawId::Ucomiss
            | X86RawId::Ucomisd
            | X86RawId::Comiss
            | X86RawId::Comisd
            | X86RawId::Cvtsi2ss32
            | X86RawId::Cvtsi2ss64
            | X86RawId::Cvtsi2sd32
            | X86RawId::Cvtsi2sd64
            | X86RawId::Cvttss2si32
            | X86RawId::Cvttss2si64
            | X86RawId::Cvttsd2si32
            | X86RawId::Cvttsd2si64
            | X86RawId::Cvtss2si32
            | X86RawId::Cvtss2si64
            | X86RawId::Cvtsd2si32
            | X86RawId::Cvtsd2si64
            | X86RawId::Cvtss2sd
            | X86RawId::Cvtsd2ss
            | X86RawId::ReadMxcsr
            | X86RawId::ValidateMxcsr
            | X86RawId::Cmpss
            | X86RawId::Cmpsd
            | X86RawId::Rcl
            | X86RawId::Rcr => RawTiming::VarTime,
        }
    }

    /// Construct the [`RawOpSpec`] signature for this `X86RawId`.
    pub fn spec(self) -> RawOpSpec {
        let (arg_tys, ret_tys) = match self {
            X86RawId::Bsf64 => (
                vec![Ty::Int(W::W64), Ty::Int(W::W64)],
                vec![
                    Ty::Int(W::W64),
                    Ty::Bool,
                    Ty::Bool,
                    Ty::Bool,
                    Ty::Bool,
                    Ty::Bool,
                    Ty::Bool,
                ],
            ),
            X86RawId::Pclmulqdq | X86RawId::Cmpss | X86RawId::Cmpsd => {
                (vec![Ty::V128, Ty::V128, Ty::Int(W::W8)], vec![Ty::V128])
            }
            X86RawId::Sha256rnds2 => (vec![Ty::V128, Ty::V128, Ty::V128], vec![Ty::V128]),
            X86RawId::Bsr64 | X86RawId::Tzcnt64 | X86RawId::Lzcnt64 | X86RawId::Popcnt64 => {
                (vec![Ty::Int(W::W64)], vec![Ty::Int(W::W64)])
            }
            X86RawId::Zext64ToV128 => (vec![Ty::Int(W::W64)], vec![Ty::V128]),
            X86RawId::TruncV128To64 | X86RawId::Pmovmskb => {
                (vec![Ty::V128], vec![Ty::Int(W::W64)])
            }
            X86RawId::Pshufd | X86RawId::Pshufhw | X86RawId::Pshuflw => {
                (vec![Ty::V128, Ty::Int(W::W8)], vec![Ty::V128])
            }
            X86RawId::Pslldq
            | X86RawId::Psrldq
            | X86RawId::Psllw
            | X86RawId::Pslld
            | X86RawId::Psllq
            | X86RawId::Psrlw
            | X86RawId::Psrld
            | X86RawId::Psrlq
            | X86RawId::Psraw
            | X86RawId::Psrad
            | X86RawId::PslldqReg
            | X86RawId::PsrldqReg
            | X86RawId::PsllwReg
            | X86RawId::PslldReg
            | X86RawId::PsllqReg
            | X86RawId::PsrlwReg
            | X86RawId::PsrldReg
            | X86RawId::PsrlqReg
            | X86RawId::PsrawReg
            | X86RawId::PsradReg => (vec![Ty::V128, Ty::Int(W::W64)], vec![Ty::V128]),
            X86RawId::Rcl | X86RawId::Rcr => (
                vec![
                    Ty::Int(W::W64),
                    Ty::Int(W::W64),
                    Ty::Bool,
                    Ty::Bool,
                    Ty::Int(W::W8),
                ],
                vec![Ty::Int(W::W64), Ty::Bool, Ty::Bool],
            ),
            X86RawId::Pextrw => (vec![Ty::V128, Ty::Int(W::W8)], vec![Ty::Int(W::W64)]),
            X86RawId::Pinsrw => (
                vec![Ty::V128, Ty::Int(W::W16), Ty::Int(W::W8)],
                vec![Ty::V128],
            ),
            X86RawId::Ucomiss | X86RawId::Ucomisd | X86RawId::Comiss | X86RawId::Comisd => (
                vec![Ty::V128, Ty::V128],
                vec![Ty::Bool, Ty::Bool, Ty::Bool],
            ),
            X86RawId::Cvtsi2ss32 | X86RawId::Cvtsi2sd32 => {
                (vec![Ty::V128, Ty::Int(W::W32)], vec![Ty::V128])
            }
            X86RawId::Cvtsi2ss64 | X86RawId::Cvtsi2sd64 => {
                (vec![Ty::V128, Ty::Int(W::W64)], vec![Ty::V128])
            }
            X86RawId::Cvttss2si32
            | X86RawId::Cvttsd2si32
            | X86RawId::Cvtss2si32
            | X86RawId::Cvtsd2si32 => (vec![Ty::V128], vec![Ty::Int(W::W32)]),
            X86RawId::Cvttss2si64
            | X86RawId::Cvttsd2si64
            | X86RawId::Cvtss2si64
            | X86RawId::Cvtsd2si64 => (vec![Ty::V128], vec![Ty::Int(W::W64)]),
            X86RawId::ReadMxcsr => (vec![], vec![Ty::Int(W::W32)]),
            X86RawId::ValidateMxcsr => (vec![Ty::Int(W::W32)], vec![Ty::Bool]),
            X86RawId::Pblendw | X86RawId::Pblendd => (
                vec![Ty::V128, Ty::V128, Ty::Int(W::W64)],
                vec![Ty::V128],
            ),
            X86RawId::BroadcastB | X86RawId::BroadcastW | X86RawId::BroadcastD => {
                (vec![Ty::Int(W::W64)], vec![Ty::V128])
            }
            X86RawId::AvxVpermd => (
                vec![Ty::V128, Ty::V128, Ty::V128, Ty::V128],
                vec![Ty::V128, Ty::V128],
            ),
            X86RawId::AvxVpermq => (
                vec![Ty::V128, Ty::V128, Ty::Int(W::W64)],
                vec![Ty::V128, Ty::V128],
            ),
            X86RawId::AvxVptest256 => (
                vec![Ty::V128, Ty::V128, Ty::V128, Ty::V128],
                vec![Ty::Bool, Ty::Bool],
            ),
            // All remaining 2-operand `V128 -> V128` SIMD / scalar-FP operations.
            X86RawId::Pxor
            | X86RawId::Addsd
            | X86RawId::Aesenc
            | X86RawId::Aesenclast
            | X86RawId::Aesdec
            | X86RawId::Aesdeclast
            | X86RawId::Sha256msg1
            | X86RawId::Sha256msg2
            | X86RawId::Pshufb
            | X86RawId::Pand
            | X86RawId::Por
            | X86RawId::Pmulhuw
            | X86RawId::Pmullw
            | X86RawId::Psubusb
            | X86RawId::Pmaddubsw
            | X86RawId::Pmaddwd
            | X86RawId::Subsd
            | X86RawId::Mulsd
            | X86RawId::Divsd
            | X86RawId::Sqrtsd
            | X86RawId::Pandn
            | X86RawId::Pcmpeqb
            | X86RawId::Pcmpeqw
            | X86RawId::Pcmpeqd
            | X86RawId::Pcmpgtb
            | X86RawId::Pcmpgtw
            | X86RawId::Pcmpgtd
            | X86RawId::Paddb
            | X86RawId::Paddw
            | X86RawId::Paddd
            | X86RawId::Paddq
            | X86RawId::Psubb
            | X86RawId::Psubw
            | X86RawId::Psubd
            | X86RawId::Psubq
            | X86RawId::Pminub
            | X86RawId::Pmaxub
            | X86RawId::Pavgb
            | X86RawId::Pmuludq
            | X86RawId::Packuswb
            | X86RawId::Punpcklbw
            | X86RawId::Punpckhbw
            | X86RawId::Punpcklwd
            | X86RawId::Punpckhwd
            | X86RawId::Punpckldq
            | X86RawId::Punpckhdq
            | X86RawId::Punpcklqdq
            | X86RawId::Punpckhqdq
            | X86RawId::Addss
            | X86RawId::Subss
            | X86RawId::Mulss
            | X86RawId::Divss
            | X86RawId::Sqrtss
            | X86RawId::Minss
            | X86RawId::Maxss
            | X86RawId::Minsd
            | X86RawId::Maxsd
            | X86RawId::Cvtss2sd
            | X86RawId::Cvtsd2ss => (vec![Ty::V128, Ty::V128], vec![Ty::V128]),
        };
        RawOpSpec {
            id: self.id(),
            name: self.name().to_string(),
            effect: self.effect(),
            timing: self.timing(),
            arg_tys,
            ret_tys,
        }
    }
}

/// Complete pure-only `X86RawId` island table matching `ProofLib.X86.V4.x86RawTable` on `0..=2`.
pub fn x86_raw_island_table() -> Vec<RawOpSpec> {
    X86RawId::ALL.iter().map(|&id| id.spec()).collect()
}

/// Return a compact `(RawId, name, RawEffect, RawTiming)` listing of the entire `X86RawId` table.
pub fn x86_raw_island_entries() -> Vec<(RawId, &'static str, RawEffect, RawTiming)> {
    X86RawId::ALL
        .iter()
        .map(|&r| (r.id(), r.name(), r.effect(), r.timing()))
        .collect()
}
