// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` x86-64 architectural locations (`X86Loc`) with exploded `bool` flags.
//!
//! Covers all 16 general-purpose 64-bit registers (`Rax`..`R15`), all 16 128-bit XMM registers
//! (`Xmm0`..`Xmm15`), and the 7 modeled `RFLAGS` bits exploded into independent `Ty::Bool`
//! locations (`Cf`, `Pf`, `Af`, `Zf`, `Sf`, `Of`, `Df`).

use serde::{Deserialize, Serialize};
use vdec_core::ir::{Ty, W};

/// Tracked x86-64 architectural state locations for ProofLib V4.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum X86Loc {
    // 16 64-bit GPRs (in architectural encoding order 0..=15)
    Rax,
    Rcx,
    Rdx,
    Rbx,
    Rsp,
    Rbp,
    Rsi,
    Rdi,
    R8,
    R9,
    R10,
    R11,
    R12,
    R13,
    R14,
    R15,
    // 16 128-bit XMM registers
    Xmm0,
    Xmm1,
    Xmm2,
    Xmm3,
    Xmm4,
    Xmm5,
    Xmm6,
    Xmm7,
    Xmm8,
    Xmm9,
    Xmm10,
    Xmm11,
    Xmm12,
    Xmm13,
    Xmm14,
    Xmm15,
    // Exploded RFLAGS bits (`Ty::Bool`)
    Cf,
    Pf,
    Af,
    Zf,
    Sf,
    Of,
    Df,
    // Upper 128-bit lanes (`[255:128]`) of YMM0..YMM15 (indices 39..=54)
    YmmHi0,
    YmmHi1,
    YmmHi2,
    YmmHi3,
    YmmHi4,
    YmmHi5,
    YmmHi6,
    YmmHi7,
    YmmHi8,
    YmmHi9,
    YmmHi10,
    YmmHi11,
    YmmHi12,
    YmmHi13,
    YmmHi14,
    YmmHi15,
}

impl X86Loc {
    /// All 16 GPRs in architectural encoding order (`0..=15`).
    pub const ALL_GPRS: [X86Loc; 16] = [
        X86Loc::Rax,
        X86Loc::Rcx,
        X86Loc::Rdx,
        X86Loc::Rbx,
        X86Loc::Rsp,
        X86Loc::Rbp,
        X86Loc::Rsi,
        X86Loc::Rdi,
        X86Loc::R8,
        X86Loc::R9,
        X86Loc::R10,
        X86Loc::R11,
        X86Loc::R12,
        X86Loc::R13,
        X86Loc::R14,
        X86Loc::R15,
    ];

    /// All 16 XMM registers (`0..=15`).
    pub const ALL_XMMS: [X86Loc; 16] = [
        X86Loc::Xmm0,
        X86Loc::Xmm1,
        X86Loc::Xmm2,
        X86Loc::Xmm3,
        X86Loc::Xmm4,
        X86Loc::Xmm5,
        X86Loc::Xmm6,
        X86Loc::Xmm7,
        X86Loc::Xmm8,
        X86Loc::Xmm9,
        X86Loc::Xmm10,
        X86Loc::Xmm11,
        X86Loc::Xmm12,
        X86Loc::Xmm13,
        X86Loc::Xmm14,
        X86Loc::Xmm15,
    ];

    /// The 6 arithmetic status flags (`CF`, `PF`, `AF`, `ZF`, `SF`, `OF`), excluding `DF`.
    pub const ARITH_FLAGS: [X86Loc; 6] = [
        X86Loc::Cf,
        X86Loc::Pf,
        X86Loc::Af,
        X86Loc::Zf,
        X86Loc::Sf,
        X86Loc::Of,
    ];

    /// All 7 modeled exploded `RFLAGS` bits (`CF`, `PF`, `AF`, `ZF`, `SF`, `OF`, `DF`).
    pub const ALL_FLAGS: [X86Loc; 7] = [
        X86Loc::Cf,
        X86Loc::Pf,
        X86Loc::Af,
        X86Loc::Zf,
        X86Loc::Sf,
        X86Loc::Of,
        X86Loc::Df,
    ];

    /// All 16 upper-128-bit YMM lane locations (`ymm0[255:128]`..`ymm15[255:128]`, indices `39..=54`).
    pub const ALL_YMM_HIS: [X86Loc; 16] = [
        X86Loc::YmmHi0,
        X86Loc::YmmHi1,
        X86Loc::YmmHi2,
        X86Loc::YmmHi3,
        X86Loc::YmmHi4,
        X86Loc::YmmHi5,
        X86Loc::YmmHi6,
        X86Loc::YmmHi7,
        X86Loc::YmmHi8,
        X86Loc::YmmHi9,
        X86Loc::YmmHi10,
        X86Loc::YmmHi11,
        X86Loc::YmmHi12,
        X86Loc::YmmHi13,
        X86Loc::YmmHi14,
        X86Loc::YmmHi15,
    ];

    /// Look up a 64-bit GPR location from its 4-bit x86-64 register index (`0..=15`).
    pub const fn gpr(idx: u8) -> X86Loc {
        Self::ALL_GPRS[(idx & 0x0f) as usize]
    }

    /// Look up a 128-bit XMM location from its 4-bit register index (`0..=15`).
    pub const fn xmm(idx: u8) -> X86Loc {
        Self::ALL_XMMS[(idx & 0x0f) as usize]
    }

    /// Look up an upper-128-bit YMM lane location (`ymm[255:128]`) from its 4-bit register index (`0..=15`).
    pub const fn ymm_hi(idx: u8) -> X86Loc {
        Self::ALL_YMM_HIS[(idx & 0x0f) as usize]
    }

    /// Core V4 SSA type of this location.
    pub const fn ty(self) -> Ty {
        match self {
            X86Loc::Rax
            | X86Loc::Rcx
            | X86Loc::Rdx
            | X86Loc::Rbx
            | X86Loc::Rsp
            | X86Loc::Rbp
            | X86Loc::Rsi
            | X86Loc::Rdi
            | X86Loc::R8
            | X86Loc::R9
            | X86Loc::R10
            | X86Loc::R11
            | X86Loc::R12
            | X86Loc::R13
            | X86Loc::R14
            | X86Loc::R15 => Ty::Int(W::W64),
            X86Loc::Xmm0
            | X86Loc::Xmm1
            | X86Loc::Xmm2
            | X86Loc::Xmm3
            | X86Loc::Xmm4
            | X86Loc::Xmm5
            | X86Loc::Xmm6
            | X86Loc::Xmm7
            | X86Loc::Xmm8
            | X86Loc::Xmm9
            | X86Loc::Xmm10
            | X86Loc::Xmm11
            | X86Loc::Xmm12
            | X86Loc::Xmm13
            | X86Loc::Xmm14
            | X86Loc::Xmm15
            | X86Loc::YmmHi0
            | X86Loc::YmmHi1
            | X86Loc::YmmHi2
            | X86Loc::YmmHi3
            | X86Loc::YmmHi4
            | X86Loc::YmmHi5
            | X86Loc::YmmHi6
            | X86Loc::YmmHi7
            | X86Loc::YmmHi8
            | X86Loc::YmmHi9
            | X86Loc::YmmHi10
            | X86Loc::YmmHi11
            | X86Loc::YmmHi12
            | X86Loc::YmmHi13
            | X86Loc::YmmHi14
            | X86Loc::YmmHi15 => Ty::V128,
            X86Loc::Cf
            | X86Loc::Pf
            | X86Loc::Af
            | X86Loc::Zf
            | X86Loc::Sf
            | X86Loc::Of
            | X86Loc::Df => Ty::Bool,
        }
    }

    /// Lean constructor suffix matching `ProofLib.X86.V4.X86Loc`
    /// (`X86Loc.gpr .rax`, `X86Loc.xmm .xmm0`, `X86Loc.flag .cf`).
    pub fn lean_name(self) -> String {
        match self {
            X86Loc::Rax => "gpr .rax",
            X86Loc::Rcx => "gpr .rcx",
            X86Loc::Rdx => "gpr .rdx",
            X86Loc::Rbx => "gpr .rbx",
            X86Loc::Rsp => "gpr .rsp",
            X86Loc::Rbp => "gpr .rbp",
            X86Loc::Rsi => "gpr .rsi",
            X86Loc::Rdi => "gpr .rdi",
            X86Loc::R8 => "gpr .r8",
            X86Loc::R9 => "gpr .r9",
            X86Loc::R10 => "gpr .r10",
            X86Loc::R11 => "gpr .r11",
            X86Loc::R12 => "gpr .r12",
            X86Loc::R13 => "gpr .r13",
            X86Loc::R14 => "gpr .r14",
            X86Loc::R15 => "gpr .r15",
            X86Loc::Xmm0 => "xmm .xmm0",
            X86Loc::Xmm1 => "xmm .xmm1",
            X86Loc::Xmm2 => "xmm .xmm2",
            X86Loc::Xmm3 => "xmm .xmm3",
            X86Loc::Xmm4 => "xmm .xmm4",
            X86Loc::Xmm5 => "xmm .xmm5",
            X86Loc::Xmm6 => "xmm .xmm6",
            X86Loc::Xmm7 => "xmm .xmm7",
            X86Loc::Xmm8 => "xmm .xmm8",
            X86Loc::Xmm9 => "xmm .xmm9",
            X86Loc::Xmm10 => "xmm .xmm10",
            X86Loc::Xmm11 => "xmm .xmm11",
            X86Loc::Xmm12 => "xmm .xmm12",
            X86Loc::Xmm13 => "xmm .xmm13",
            X86Loc::Xmm14 => "xmm .xmm14",
            X86Loc::Xmm15 => "xmm .xmm15",
            X86Loc::Cf => "flag .cf",
            X86Loc::Pf => "flag .pf",
            X86Loc::Af => "flag .af",
            X86Loc::Zf => "flag .zf",
            X86Loc::Sf => "flag .sf",
            X86Loc::Of => "flag .of",
            X86Loc::Df => "flag .df",
            X86Loc::YmmHi0 => "ymmHi .xmm0",
            X86Loc::YmmHi1 => "ymmHi .xmm1",
            X86Loc::YmmHi2 => "ymmHi .xmm2",
            X86Loc::YmmHi3 => "ymmHi .xmm3",
            X86Loc::YmmHi4 => "ymmHi .xmm4",
            X86Loc::YmmHi5 => "ymmHi .xmm5",
            X86Loc::YmmHi6 => "ymmHi .xmm6",
            X86Loc::YmmHi7 => "ymmHi .xmm7",
            X86Loc::YmmHi8 => "ymmHi .xmm8",
            X86Loc::YmmHi9 => "ymmHi .xmm9",
            X86Loc::YmmHi10 => "ymmHi .xmm10",
            X86Loc::YmmHi11 => "ymmHi .xmm11",
            X86Loc::YmmHi12 => "ymmHi .xmm12",
            X86Loc::YmmHi13 => "ymmHi .xmm13",
            X86Loc::YmmHi14 => "ymmHi .xmm14",
            X86Loc::YmmHi15 => "ymmHi .xmm15",
        }
        .to_string()
    }

    /// All architectural locations tracked by ProofLib V4
    /// (16 GPRs + 16 XMMs + 7 flags + 16 YmmHi = 55; indices `39..=54` are `YmmHi0..=YmmHi15`).
    pub fn all_tracked() -> Vec<X86Loc> {
        let mut out = Vec::with_capacity(55);
        out.extend_from_slice(&Self::ALL_GPRS);
        out.extend_from_slice(&Self::ALL_XMMS);
        out.extend_from_slice(&Self::ALL_FLAGS);
        out.extend_from_slice(&Self::ALL_YMM_HIS);
        out
    }

    /// System V AMD64 callee-preserved locations (`rbx`, `rbp`, `r12..r15`, `rsp`).
    pub fn sysv_preserved() -> Vec<X86Loc> {
        vec![
            X86Loc::Rbx,
            X86Loc::Rbp,
            X86Loc::R12,
            X86Loc::R13,
            X86Loc::R14,
            X86Loc::R15,
            X86Loc::Rsp,
        ]
    }

    /// System V AMD64 caller-saved GPRs (`rax`, `rcx`, `rdx`, `rsi`, `rdi`, `r8..r11`).
    pub const SYSV_CALLER_SAVED_GPRS: [X86Loc; 9] = [
        X86Loc::Rax,
        X86Loc::Rcx,
        X86Loc::Rdx,
        X86Loc::Rsi,
        X86Loc::Rdi,
        X86Loc::R8,
        X86Loc::R9,
        X86Loc::R10,
        X86Loc::R11,
    ];
}
