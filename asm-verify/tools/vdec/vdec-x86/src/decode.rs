// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Self-contained x86-64 machine-code instruction decoder (`1..=15` bytes).
//!
//! Mirrors `X86/Trusted/ISA/{DecodePrefix,Decode,DecodeSse}.lean` across core ALU, `mov`
//! (8/16/32/64-bit incl. `al`/`ah`/`bl`), `movzx`/`movsx`/`movsxd`, `lea`, `inc`/`dec`/`not`/`neg`,
//! `imul`/`mul`/`div`/`idiv`, `bsf`/`bsr`/`tzcnt`/`lzcnt`/`popcnt`, `shl`/`shr`/`sar`/`rol`/`ror`,
//! string ops (`rep movsb`/`rep movsq`/`rep stosq`/`cmps`/`scas`), stack & control flow
//! (`push`/`pop`/`call`/`ret`/`jmp`/`jcc`/`cmovcc`/`setcc`), SSE/SSE2/crypto/scalar-FP
//! (`movaps`/`movups`/`movdqa`/`movdqu`/`pxor`/`pand`/`por`/`addsd`/`subsd`/`mulsd`/`divsd`/
//! `sqrtsd`/`aesenc`/`aesenclast`/`aesdec`/`aesdeclast`/`pclmulqdq`/`sha256*`/`pshufb`), and
//! `syscall` (`0F 05`).

use crate::loc::X86Loc;
use anyhow::{Result, bail};
use vdec_core::ir::{MemW, W};

/// Architectural maximum byte length of an x86-64 instruction (`15` bytes).
pub const MAX_INSTR_LEN: usize = 15;

/// 64-bit general-purpose register identifier (`0..=15`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Reg64 {
    Rax = 0,
    Rcx = 1,
    Rdx = 2,
    Rbx = 3,
    Rsp = 4,
    Rbp = 5,
    Rsi = 6,
    Rdi = 7,
    R8 = 8,
    R9 = 9,
    R10 = 10,
    R11 = 11,
    R12 = 12,
    R13 = 13,
    R14 = 14,
    R15 = 15,
}

impl Reg64 {
    pub const fn from_rex_bits(rex_ext: bool, bits3: u8) -> Self {
        let idx = ((rex_ext as u8) << 3) | (bits3 & 0x07);
        match idx {
            0 => Reg64::Rax,
            1 => Reg64::Rcx,
            2 => Reg64::Rdx,
            3 => Reg64::Rbx,
            4 => Reg64::Rsp,
            5 => Reg64::Rbp,
            6 => Reg64::Rsi,
            7 => Reg64::Rdi,
            8 => Reg64::R8,
            9 => Reg64::R9,
            10 => Reg64::R10,
            11 => Reg64::R11,
            12 => Reg64::R12,
            13 => Reg64::R13,
            14 => Reg64::R14,
            _ => Reg64::R15,
        }
    }

    pub const fn to_loc(self) -> X86Loc {
        X86Loc::gpr(self as u8)
    }
}

/// 8-bit general-purpose register (`al..r15b` low byte or legacy high byte `ah`/`ch`/`dh`/`bh`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Reg8 {
    Low(Reg64),
    Ah,
    Ch,
    Dh,
    Bh,
}

impl Reg8 {
    pub const fn from_bits(has_rex: bool, rex_ext: bool, bits3: u8) -> Self {
        let lo = bits3 & 0x07;
        if !has_rex {
            match lo {
                4 => Reg8::Ah,
                5 => Reg8::Ch,
                6 => Reg8::Dh,
                7 => Reg8::Bh,
                _ => Reg8::Low(Reg64::from_rex_bits(false, lo)),
            }
        } else {
            Reg8::Low(Reg64::from_rex_bits(rex_ext, lo))
        }
    }

    pub const fn parent(self) -> Reg64 {
        match self {
            Reg8::Low(r) => r,
            Reg8::Ah => Reg64::Rax,
            Reg8::Ch => Reg64::Rcx,
            Reg8::Dh => Reg64::Rdx,
            Reg8::Bh => Reg64::Rbx,
        }
    }

    pub const fn bit_offset(self) -> u32 {
        match self {
            Reg8::Low(_) => 0,
            Reg8::Ah | Reg8::Ch | Reg8::Dh | Reg8::Bh => 8,
        }
    }

    pub const fn to_loc(self) -> X86Loc {
        self.parent().to_loc()
    }
}

/// 128-bit XMM register (`0..=15`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct XmmReg(pub u8);

impl XmmReg {
    pub const fn from_rex_bits(rex_ext: bool, bits3: u8) -> Self {
        Self(((rex_ext as u8) << 3) | (bits3 & 0x07))
    }

    pub const fn to_loc(self) -> X86Loc {
        X86Loc::xmm(self.0)
    }

    pub const fn to_ymm_hi_loc(self) -> X86Loc {
        X86Loc::ymm_hi(self.0)
    }
}

/// General-purpose operand width.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OpSize {
    B8,
    W16,
    D32,
    Q64,
}

impl OpSize {
    pub const fn to_w(self) -> W {
        match self {
            OpSize::B8 => W::W8,
            OpSize::W16 => W::W16,
            OpSize::D32 => W::W32,
            OpSize::Q64 => W::W64,
        }
    }

    pub const fn to_mem_w(self) -> MemW {
        self.to_w().to_mem_w()
    }

    pub const fn bytes(self) -> u32 {
        self.to_w().bytes()
    }

    pub const fn bits(self) -> u32 {
        self.to_w().bits()
    }
}

/// Segment override prefix.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SegReg {
    None,
    Fs,
    Gs,
}

/// String repeat prefix (`F3` = `REP`/`REPE`, `F2` = `REPNE`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RepPrefix {
    None,
    Rep,
    Repne,
}

/// SIB index scale factor (`1`, `2`, `4`, `8`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Scale {
    S1 = 1,
    S2 = 2,
    S4 = 4,
    S8 = 8,
}

impl Scale {
    pub const fn from_bits2(b: u8) -> Self {
        match b & 0x03 {
            0 => Scale::S1,
            1 => Scale::S2,
            2 => Scale::S4,
            _ => Scale::S8,
        }
    }

    pub const fn shift(self) -> u32 {
        match self {
            Scale::S1 => 0,
            Scale::S2 => 1,
            Scale::S4 => 2,
            Scale::S8 => 3,
        }
    }
}

/// Effective memory address (`seg: [base + index*scale + disp]` or `[rip + disp]`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct MemAddr {
    pub seg: SegReg,
    pub base: Option<Reg64>,
    pub index: Option<(Reg64, Scale)>,
    pub disp: i64,
    pub rip_rel: bool,
    pub addr32: bool,
}

/// Register-or-memory GP operand.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RmOperand {
    Reg64(Reg64),
    Reg8(Reg8),
    Mem(MemAddr),
}

/// General-purpose source operand (`r/m` or immediate).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Operand {
    Rm(RmOperand),
    Imm(u64),
}

/// XMM register-or-memory operand.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum XmmRm {
    Xmm(XmmReg),
    Mem(MemAddr),
}

/// Standard 8 two-operand ALU operations (`00..3D`, Group 1 `80`/`81`/`83`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AluOp {
    Add,
    Or,
    Adc,
    Sbb,
    And,
    Sub,
    Xor,
    Cmp,
}

impl AluOp {
    pub const fn from_bits3(b: u8) -> Self {
        match b & 0x07 {
            0 => AluOp::Add,
            1 => AluOp::Or,
            2 => AluOp::Adc,
            3 => AluOp::Sbb,
            4 => AluOp::And,
            5 => AluOp::Sub,
            6 => AluOp::Xor,
            _ => AluOp::Cmp,
        }
    }
}

/// Unary GP operations (`INC`, `DEC`, `NOT`, `NEG`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    Inc,
    Dec,
    Not,
    Neg,
}

/// Single-operand multiply/divide group (`F6`/`F7` `/4..7`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MulDivOp {
    Mul,
    Imul1,
    Div,
    Idiv,
}

/// Group 2 shift/rotate operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ShiftOp {
    Rol,
    Ror,
    Rcl,
    Rcr,
    Shl,
    Shr,
    Sar,
}

impl ShiftOp {
    pub const fn from_bits3(b: u8) -> Option<Self> {
        match b & 0x07 {
            0 => Some(ShiftOp::Rol),
            1 => Some(ShiftOp::Ror),
            2 => Some(ShiftOp::Rcl),
            3 => Some(ShiftOp::Rcr),
            4 => Some(ShiftOp::Shl),
            5 => Some(ShiftOp::Shr),
            7 => Some(ShiftOp::Sar),
            _ => None,
        }
    }
}

/// Shift/rotate count operand.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ShiftCount {
    One,
    Imm(u8),
    Cl,
}

/// x86-64 condition code (`0x0..0xF`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum CondCode {
    O = 0x0,
    No = 0x1,
    B = 0x2,
    Ae = 0x3,
    E = 0x4,
    Ne = 0x5,
    Be = 0x6,
    A = 0x7,
    S = 0x8,
    Ns = 0x9,
    P = 0xA,
    Np = 0xB,
    L = 0xC,
    Ge = 0xD,
    Le = 0xE,
    G = 0xF,
}

impl CondCode {
    pub const fn from_bits4(b: u8) -> Self {
        match b & 0x0f {
            0x0 => CondCode::O,
            0x1 => CondCode::No,
            0x2 => CondCode::B,
            0x3 => CondCode::Ae,
            0x4 => CondCode::E,
            0x5 => CondCode::Ne,
            0x6 => CondCode::Be,
            0x7 => CondCode::A,
            0x8 => CondCode::S,
            0x9 => CondCode::Ns,
            0xA => CondCode::P,
            0xB => CondCode::Np,
            0xC => CondCode::L,
            0xD => CondCode::Ge,
            0xE => CondCode::Le,
            _ => CondCode::G,
        }
    }
}

/// 128-bit SSE move variant (`movaps`/`movdqa` require 16-byte alignment; `movups`/`movdqu` do not).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SseMoveKind {
    Movaps,
    Movups,
    Movdqa,
    Movdqu,
}

impl SseMoveKind {
    pub const fn requires_align16(self) -> bool {
        matches!(self, SseMoveKind::Movaps | SseMoveKind::Movdqa)
    }
}

/// Bit-test family operations (`BT`, `BTS`, `BTR`, `BTC`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BitTestOp {
    Bt,
    Bts,
    Btr,
    Btc,
}

/// Scalar IEEE-754 floating-point operand width (`SS` = 32-bit, `SD` = 64-bit).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SseScalarWidth {
    F32,
    F64,
}

impl SseScalarWidth {
    pub const fn bytes(self) -> u32 {
        match self {
            SseScalarWidth::F32 => 4,
            SseScalarWidth::F64 => 8,
        }
    }

    pub const fn to_w(self) -> W {
        match self {
            SseScalarWidth::F32 => W::W32,
            SseScalarWidth::F64 => W::W64,
        }
    }

    pub const fn to_mem_w(self) -> MemW {
        match self {
            SseScalarWidth::F32 => MemW::W32,
            SseScalarWidth::F64 => MemW::W64,
        }
    }
}

/// Bitwise packed 128-bit SSE/SSE2 operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SseBitwiseOp {
    Pxor,
    Pand,
    Por,
    Pandn,
    Xorps,
    Xorpd,
    Orps,
    Orpd,
    Andps,
    Andpd,
    Andnps,
    Andnpd,
}

/// Packed integer element size (`8`, `16`, `32`, or `64` bits).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SseElemSize {
    B8,
    W16,
    D32,
    Q64,
}

/// Packed integer binary SSE2/SSSE3/AVX2 operations (`xmm/ymm`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SsePackedIntOp {
    Padd(SseElemSize),
    Psub(SseElemSize),
    Pcmpeq(SseElemSize),
    Pcmpgt(SseElemSize),
    Punpckl(SseElemSize),
    Punpckh(SseElemSize),
    Pminub,
    Pmaxub,
    Pavgb,
    Pmuludq,
    Packuswb,
    Pshufb,
    Pmulhuw,
    Pmullw,
    Psubusb,
    Pmaddubsw,
    Pmaddwd,
}

/// VEX vector width (`VEX.L = 0` → 128-bit `xmm`, `VEX.L = 1` → 256-bit `ymm`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum VexWidth {
    W128,
    W256,
}

/// VEX 128/256-bit integer move variant (`vmovdqa` requires natural 16/32-byte alignment).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum VexMoveKind {
    Vmovdqa,
    Vmovdqu,
}

impl VexMoveKind {
    pub const fn requires_align(self) -> bool {
        matches!(self, VexMoveKind::Vmovdqa)
    }
}

/// VEX immediate blend operation (`vpblendw`, `vpblendd`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum VexBlendImmOp {
    Vpblendw,
    Vpblendd,
}

/// VEX integer broadcast operation (`vpbroadcastb`, `vpbroadcastw`, `vpbroadcastd`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum VexBroadcastOp {
    Vpbroadcastb,
    Vpbroadcastw,
    Vpbroadcastd,
}

/// VEX 256-bit cross-lane permute operation (`vpermd`, `vpermq`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum VexPermOp {
    Vpermd,
    Vpermq,
}

/// Packed integer shuffle operations with 8-bit immediate (`PSHUFD`, `PSHUFLW`, `PSHUFHW`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SseShuffleOp {
    Pshufd,
    Pshuflw,
    Pshufhw,
}

/// Packed integer shift operations (`PSLL*`, `PSRL*`, `PSRA*`, `PSLLDQ`, `PSRLDQ`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SseShiftOp {
    Psll(SseElemSize),
    Psrl(SseElemSize),
    Psra(SseElemSize),
    Pslldq,
    Psrldq,
}

/// Scalar SSE/SSE2 binary FP operations (`VarTime`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SseFpBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Min,
    Max,
}

/// Pure crypto/SIMD island opcode decoded directly from `0F 38` / `0F 3A`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum X86CryptoOp {
    Aesenc,
    Aesenclast,
    Aesdec,
    Aesdeclast,
    Pshufb,
    Sha256rnds2,
    Sha256msg1,
    Sha256msg2,
    Pclmulqdq(u8),
}

/// Sign-extension opcode (`CBW`/`CWDE`/`CDQE`, `CWD`/`CDQ`/`CQO`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SignExtOp {
    Cbw,
    Cwde,
    Cdqe,
    Cwd,
    Cdq,
    Cqo,
}

/// Decoded x86-64 instruction AST.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum X86Instr {
    Alu {
        op: AluOp,
        sz: OpSize,
        dst: RmOperand,
        src: Operand,
    },
    Test {
        sz: OpSize,
        lhs: RmOperand,
        rhs: Operand,
    },
    Mov {
        sz: OpSize,
        dst: RmOperand,
        src: Operand,
    },
    Movabs {
        dst: Reg64,
        imm: u64,
    },
    Movzx {
        dst_sz: OpSize,
        src_sz: OpSize,
        dst: Reg64,
        src: RmOperand,
    },
    Movsx {
        dst_sz: OpSize,
        src_sz: OpSize,
        dst: Reg64,
        src: RmOperand,
    },
    Lea {
        sz: OpSize,
        dst: Reg64,
        addr: MemAddr,
    },
    Unary {
        op: UnaryOp,
        sz: OpSize,
        dst: RmOperand,
    },
    Imul2 {
        sz: OpSize,
        dst: Reg64,
        src: RmOperand,
    },
    Imul3 {
        sz: OpSize,
        dst: Reg64,
        src: RmOperand,
        imm: i64,
    },
    MulDiv {
        op: MulDivOp,
        sz: OpSize,
        src: RmOperand,
    },
    Bsf {
        sz: OpSize,
        dst: Reg64,
        src: RmOperand,
    },
    Bsr {
        sz: OpSize,
        dst: Reg64,
        src: RmOperand,
    },
    Tzcnt {
        sz: OpSize,
        dst: Reg64,
        src: RmOperand,
    },
    Lzcnt {
        sz: OpSize,
        dst: Reg64,
        src: RmOperand,
    },
    Popcnt {
        sz: OpSize,
        dst: Reg64,
        src: RmOperand,
    },
    Shift {
        op: ShiftOp,
        sz: OpSize,
        dst: RmOperand,
        cnt: ShiftCount,
    },
    Shld {
        sz: OpSize,
        dst: RmOperand,
        src: Reg64,
        cnt: ShiftCount,
    },
    Shrd {
        sz: OpSize,
        dst: RmOperand,
        src: Reg64,
        cnt: ShiftCount,
    },
    BitTest {
        op: BitTestOp,
        sz: OpSize,
        dst: RmOperand,
        bit: Operand,
        lock: bool,
    },
    Xchg {
        sz: OpSize,
        dst: RmOperand,
        src: RmOperand,
    },
    XchgMem {
        sz: OpSize,
        addr: MemAddr,
        reg: RmOperand,
    },
    Cmpxchg {
        sz: OpSize,
        dst: RmOperand,
        src: RmOperand,
        lock: bool,
    },
    Xadd {
        sz: OpSize,
        dst: RmOperand,
        src: RmOperand,
        lock: bool,
    },
    LockAlu {
        op: AluOp,
        sz: OpSize,
        addr: MemAddr,
        src: Operand,
    },
    LockIncDec {
        op: UnaryOp,
        sz: OpSize,
        addr: MemAddr,
    },
    SignExt(SignExtOp),
    Bswap {
        sz: OpSize,
        dst: Reg64,
    },
    Movs {
        sz: OpSize,
        rep: RepPrefix,
    },
    Stos {
        sz: OpSize,
        rep: RepPrefix,
    },
    Scas {
        sz: OpSize,
        rep: RepPrefix,
    },
    Cmps {
        sz: OpSize,
        rep: RepPrefix,
    },
    Push {
        sz: OpSize,
        src: Operand,
    },
    Pop {
        sz: OpSize,
        dst: RmOperand,
    },
    CallRel {
        disp: i64,
    },
    CallInd {
        target: RmOperand,
    },
    Ret {
        imm16: u16,
    },
    JmpRel {
        disp: i64,
    },
    JmpInd {
        target: RmOperand,
    },
    JccRel {
        cc: CondCode,
        disp: i64,
    },
    Cmovcc {
        cc: CondCode,
        sz: OpSize,
        dst: Reg64,
        src: RmOperand,
    },
    Setcc {
        cc: CondCode,
        dst: RmOperand,
    },
    SseMove128 {
        kind: SseMoveKind,
        dst: XmmRm,
        src: XmmRm,
    },
    Movss {
        dst: XmmRm,
        src: XmmRm,
    },
    Movsd {
        dst: XmmRm,
        src: XmmRm,
    },
    MovdToXmm {
        dst: XmmReg,
        src: RmOperand,
    },
    MovdFromXmm {
        dst: RmOperand,
        src: XmmReg,
    },
    MovqToXmm {
        dst: XmmReg,
        src: RmOperand,
    },
    MovqFromXmm {
        dst: RmOperand,
        src: XmmReg,
    },
    MovqXmm {
        dst: XmmRm,
        src: XmmRm,
    },
    SseBitwise {
        op: SseBitwiseOp,
        dst: XmmReg,
        src: XmmRm,
    },
    SsePackedInt {
        op: SsePackedIntOp,
        dst: XmmReg,
        src: XmmRm,
    },
    Pmovmskb {
        dst: Reg64,
        src: XmmReg,
    },
    SseShuffle {
        op: SseShuffleOp,
        dst: XmmReg,
        src: XmmRm,
        imm: u8,
    },
    SseShiftImm {
        op: SseShiftOp,
        dst: XmmReg,
        imm: u8,
    },
    SseShiftReg {
        op: SseShiftOp,
        dst: XmmReg,
        src: XmmRm,
    },
    Pextrw {
        dst: Reg64,
        src: XmmReg,
        imm: u8,
    },
    Pinsrw {
        dst: XmmReg,
        src: RmOperand,
        imm: u8,
    },
    SseFpBin {
        op: SseFpBinOp,
        w: SseScalarWidth,
        dst: XmmReg,
        src: XmmRm,
    },
    SseFpSqrt {
        w: SseScalarWidth,
        dst: XmmReg,
        src: XmmRm,
    },
    SseFpCmp {
        ordered: bool,
        w: SseScalarWidth,
        lhs: XmmReg,
        rhs: XmmRm,
    },
    SseFpCmpMask {
        w: SseScalarWidth,
        dst: XmmReg,
        src: XmmRm,
        imm: u8,
    },
    Cvtsi2s {
        w: SseScalarWidth,
        src_sz: OpSize,
        dst: XmmReg,
        src: RmOperand,
    },
    Cvtts2si {
        w: SseScalarWidth,
        dst_sz: OpSize,
        dst: Reg64,
        src: XmmRm,
    },
    Cvts2si {
        w: SseScalarWidth,
        dst_sz: OpSize,
        dst: Reg64,
        src: XmmRm,
    },
    Cvtss2sd {
        dst: XmmReg,
        src: XmmRm,
    },
    Cvtsd2ss {
        dst: XmmReg,
        src: XmmRm,
    },
    Stmxcsr {
        dst: MemAddr,
    },
    Ldmxcsr {
        src: MemAddr,
    },
    CryptoIsland {
        op: X86CryptoOp,
        dst: XmmReg,
        src: XmmRm,
    },
    Vzeroupper,
    VexMoveLoad {
        w: VexWidth,
        kind: VexMoveKind,
        dst: XmmReg,
        src: XmmRm,
    },
    VexMoveStore {
        w: VexWidth,
        kind: VexMoveKind,
        addr: MemAddr,
        src: XmmReg,
    },
    VexBitwise {
        w: VexWidth,
        op: SseBitwiseOp,
        dst: XmmReg,
        src1: XmmReg,
        src2: XmmRm,
    },
    VexPackedInt {
        w: VexWidth,
        op: SsePackedIntOp,
        dst: XmmReg,
        src1: XmmReg,
        src2: XmmRm,
    },
    VexShiftImm {
        w: VexWidth,
        op: SseShiftOp,
        dst: XmmReg,
        src: XmmReg,
        imm: u8,
    },
    VexBlendImm {
        w: VexWidth,
        op: VexBlendImmOp,
        dst: XmmReg,
        src1: XmmReg,
        src2: XmmRm,
        imm: u8,
    },
    VexBroadcast {
        w: VexWidth,
        op: VexBroadcastOp,
        dst: XmmReg,
        src: XmmRm,
    },
    VexPerm {
        op: VexPermOp,
        dst: XmmReg,
        src1: XmmReg,
        src2: XmmRm,
        imm: u8,
    },
    VexTest {
        w: VexWidth,
        dst: XmmReg,
        src: XmmRm,
    },
    Syscall,
    Cld,
    Std,
    Nop,
    Trap,
}

impl X86Instr {
    /// True if this instruction terminates a basic block in L0 `MachCfg`.
    pub const fn is_terminator(&self) -> bool {
        matches!(
            self,
            X86Instr::Ret { .. }
                | X86Instr::JmpRel { .. }
                | X86Instr::JmpInd { .. }
                | X86Instr::JccRel { .. }
                | X86Instr::Trap
        ) || self.is_self_loop()
    }

    /// True if this instruction expands into a 1-block self-loop (`rep movs*`/`stos*`/`scas*`/`cmps*`).
    pub const fn is_self_loop(&self) -> bool {
        matches!(
            self,
            X86Instr::Movs {
                rep: RepPrefix::Rep | RepPrefix::Repne,
                ..
            } | X86Instr::Stos {
                rep: RepPrefix::Rep | RepPrefix::Repne,
                ..
            } | X86Instr::Scas {
                rep: RepPrefix::Rep | RepPrefix::Repne,
                ..
            } | X86Instr::Cmps {
                rep: RepPrefix::Rep | RepPrefix::Repne,
                ..
            }
        )
    }
}

/// Decoded x86-64 instruction annotated with its byte offset and length.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedX86Insn {
    pub off: u64,
    pub len: u8,
    pub bytes: Vec<u8>,
    pub instr: X86Instr,
}

impl DecodedX86Insn {
    pub const fn next_off(&self) -> u64 {
        self.off + self.len as u64
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SsePfx {
    None,
    P66,
    PF3,
    PF2,
}

#[derive(Debug, Clone, Copy)]
struct Prefixes {
    has_lock: bool,
    has_66: bool,
    has_67: bool,
    rep: RepPrefix,
    seg: SegReg,
    ambiguous_seg: bool,
    rex: Option<u8>,
}

impl Default for Prefixes {
    fn default() -> Self {
        Self {
            has_lock: false,
            has_66: false,
            has_67: false,
            rep: RepPrefix::None,
            seg: SegReg::None,
            ambiguous_seg: false,
            rex: None,
        }
    }
}

impl Prefixes {
    const fn has_rex(self) -> bool {
        self.rex.is_some()
    }

    const fn rex_w(self) -> bool {
        match self.rex {
            Some(b) => (b & 0x08) != 0,
            None => false,
        }
    }

    const fn rex_r(self) -> bool {
        match self.rex {
            Some(b) => (b & 0x04) != 0,
            None => false,
        }
    }

    const fn rex_x(self) -> bool {
        match self.rex {
            Some(b) => (b & 0x02) != 0,
            None => false,
        }
    }

    const fn rex_b(self) -> bool {
        match self.rex {
            Some(b) => (b & 0x01) != 0,
            None => false,
        }
    }

    const fn gp_op_size(self) -> OpSize {
        if self.rex_w() {
            OpSize::Q64
        } else if self.has_66 {
            OpSize::W16
        } else {
            OpSize::D32
        }
    }

    const fn stack_op_size(self) -> OpSize {
        if self.has_66 && !self.rex_w() {
            OpSize::W16
        } else {
            OpSize::Q64
        }
    }

    const fn sse_pfx(self) -> SsePfx {
        match self.rep {
            RepPrefix::Rep => SsePfx::PF3,
            RepPrefix::Repne => SsePfx::PF2,
            RepPrefix::None => {
                if self.has_66 {
                    SsePfx::P66
                } else {
                    SsePfx::None
                }
            }
        }
    }
}

struct Cursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn peek(&self) -> Option<u8> {
        if self.pos < MAX_INSTR_LEN && self.pos < self.bytes.len() {
            Some(self.bytes[self.pos])
        } else {
            None
        }
    }

    fn read_u8(&mut self) -> Result<u8> {
        if self.pos + 1 > MAX_INSTR_LEN || self.pos + 1 > self.bytes.len() {
            bail!("x86-64 decode truncated or exceeded 15-byte limit");
        }
        let b = self.bytes[self.pos];
        self.pos += 1;
        Ok(b)
    }

    fn read_u16(&mut self) -> Result<u16> {
        let b0 = self.read_u8()?;
        let b1 = self.read_u8()?;
        Ok(u16::from_le_bytes([b0, b1]))
    }

    fn read_u32(&mut self) -> Result<u32> {
        let b0 = self.read_u8()?;
        let b1 = self.read_u8()?;
        let b2 = self.read_u8()?;
        let b3 = self.read_u8()?;
        Ok(u32::from_le_bytes([b0, b1, b2, b3]))
    }

    fn read_u64(&mut self) -> Result<u64> {
        let lo = self.read_u32()? as u64;
        let hi = self.read_u32()? as u64;
        Ok((hi << 32) | lo)
    }

    fn read_i8_as_i64(&mut self) -> Result<i64> {
        Ok(self.read_u8()? as i8 as i64)
    }

    fn read_i16_as_i64(&mut self) -> Result<i64> {
        Ok(self.read_u16()? as i16 as i64)
    }

    fn read_i32_as_i64(&mut self) -> Result<i64> {
        Ok(self.read_u32()? as i32 as i64)
    }

    fn read_gp_imm(&mut self, sz: OpSize) -> Result<u64> {
        match sz {
            OpSize::B8 => Ok(self.read_u8()? as u64),
            OpSize::W16 => Ok(self.read_u16()? as u64),
            OpSize::D32 | OpSize::Q64 => Ok(self.read_i32_as_i64()? as u64),
        }
    }
}

struct DecodedModRm {
    reg_bits: u8,
    rm_bits: u8,
    mem: Option<MemAddr>,
}

impl DecodedModRm {
    const fn is_reg(&self) -> bool {
        self.mem.is_none()
    }

    const fn reg64(&self, pfx: Prefixes) -> Reg64 {
        Reg64::from_rex_bits(pfx.rex_r(), self.reg_bits)
    }

    const fn reg8(&self, pfx: Prefixes) -> Reg8 {
        Reg8::from_bits(pfx.has_rex(), pfx.rex_r(), self.reg_bits)
    }

    const fn xmm_reg(&self, pfx: Prefixes) -> XmmReg {
        XmmReg::from_rex_bits(pfx.rex_r(), self.reg_bits)
    }

    const fn rm_op(&self, pfx: Prefixes, is_byte: bool) -> RmOperand {
        match self.mem {
            Some(addr) => RmOperand::Mem(addr),
            None => {
                if is_byte {
                    RmOperand::Reg8(Reg8::from_bits(pfx.has_rex(), pfx.rex_b(), self.rm_bits))
                } else {
                    RmOperand::Reg64(Reg64::from_rex_bits(pfx.rex_b(), self.rm_bits))
                }
            }
        }
    }

    const fn xmm_rm(&self, pfx: Prefixes) -> XmmRm {
        match self.mem {
            Some(addr) => XmmRm::Mem(addr),
            None => XmmRm::Xmm(XmmReg::from_rex_bits(pfx.rex_b(), self.rm_bits)),
        }
    }
}

fn parse_prefixes(c: &mut Cursor<'_>) -> Prefixes {
    let mut pfx = Prefixes::default();
    while let Some(b) = c.peek() {
        match b {
            0xF0 => {
                c.pos += 1;
                pfx.has_lock = true;
                pfx.rex = None;
            }
            0xF2 => {
                c.pos += 1;
                pfx.rep = RepPrefix::Repne;
                pfx.rex = None;
            }
            0xF3 => {
                c.pos += 1;
                pfx.rep = RepPrefix::Rep;
                pfx.rex = None;
            }
            0x66 => {
                c.pos += 1;
                pfx.has_66 = true;
                pfx.rex = None;
            }
            0x67 => {
                c.pos += 1;
                pfx.has_67 = true;
                pfx.rex = None;
            }
            0x64 => {
                c.pos += 1;
                pfx.seg = SegReg::Fs;
                pfx.rex = None;
            }
            0x65 => {
                c.pos += 1;
                pfx.seg = SegReg::Gs;
                pfx.rex = None;
            }
            0x2E | 0x3E | 0x26 | 0x36 => {
                c.pos += 1;
                pfx.ambiguous_seg |= pfx.seg != SegReg::None;
                pfx.rex = None;
            }
            0x40..=0x4F => {
                c.pos += 1;
                pfx.rex = Some(b);
            }
            _ => break,
        }
    }
    pfx
}

fn decode_modrm(pfx: Prefixes, c: &mut Cursor<'_>) -> Result<DecodedModRm> {
    let modrm = c.read_u8()?;
    let mod_bits = (modrm >> 6) & 0x03;
    let reg_bits = (modrm >> 3) & 0x07;
    let rm_bits = modrm & 0x07;

    if mod_bits == 3 {
        return Ok(DecodedModRm {
            reg_bits,
            rm_bits,
            mem: None,
        });
    }

    if rm_bits == 4 {
        // SIB byte follows
        let sib = c.read_u8()?;
        let scale = Scale::from_bits2((sib >> 6) & 0x03);
        let idx_bits = (sib >> 3) & 0x07;
        let base_bits = sib & 0x07;
        let index = if idx_bits == 4 && !pfx.rex_x() {
            None
        } else {
            Some((Reg64::from_rex_bits(pfx.rex_x(), idx_bits), scale))
        };
        if mod_bits == 0 && base_bits == 5 {
            let disp = c.read_i32_as_i64()?;
            return Ok(DecodedModRm {
                reg_bits,
                rm_bits,
                mem: Some(MemAddr {
                    seg: pfx.seg,
                    base: None,
                    index,
                    disp,
                    rip_rel: false,
                    addr32: pfx.has_67,
                }),
            });
        }
        let base = Some(Reg64::from_rex_bits(pfx.rex_b(), base_bits));
        let disp = match mod_bits {
            0 => 0,
            1 => c.read_i8_as_i64()?,
            _ => c.read_i32_as_i64()?,
        };
        return Ok(DecodedModRm {
            reg_bits,
            rm_bits,
            mem: Some(MemAddr {
                seg: pfx.seg,
                base,
                index,
                disp,
                rip_rel: false,
                addr32: pfx.has_67,
            }),
        });
    }

    if mod_bits == 0 && rm_bits == 5 {
        let disp = c.read_i32_as_i64()?;
        return Ok(DecodedModRm {
            reg_bits,
            rm_bits,
            mem: Some(MemAddr {
                seg: pfx.seg,
                base: None,
                index: None,
                disp,
                rip_rel: true,
                addr32: pfx.has_67,
            }),
        });
    }

    let base = Some(Reg64::from_rex_bits(pfx.rex_b(), rm_bits));
    let disp = match mod_bits {
        0 => 0,
        1 => c.read_i8_as_i64()?,
        _ => c.read_i32_as_i64()?,
    };
    Ok(DecodedModRm {
        reg_bits,
        rm_bits,
        mem: Some(MemAddr {
            seg: pfx.seg,
            base,
            index: None,
            disp,
            rip_rel: false,
            addr32: pfx.has_67,
        }),
    })
}

fn decode_0f38(pfx: Prefixes, c: &mut Cursor<'_>) -> Result<X86Instr> {
    let op3 = c.read_u8()?;
    let sp = pfx.sse_pfx();
    let m = decode_modrm(pfx, c)?;
    let dst = m.xmm_reg(pfx);
    let src = m.xmm_rm(pfx);
    match (sp, op3) {
        (SsePfx::P66, 0x00) => Ok(X86Instr::SsePackedInt {
            op: SsePackedIntOp::Pshufb,
            dst,
            src,
        }),
        (SsePfx::P66, 0x04) => Ok(X86Instr::SsePackedInt {
            op: SsePackedIntOp::Pmaddubsw,
            dst,
            src,
        }),
        (SsePfx::None, 0xCB) => Ok(X86Instr::CryptoIsland {
            op: X86CryptoOp::Sha256rnds2,
            dst,
            src,
        }),
        (SsePfx::None, 0xCC) => Ok(X86Instr::CryptoIsland {
            op: X86CryptoOp::Sha256msg1,
            dst,
            src,
        }),
        (SsePfx::None, 0xCD) => Ok(X86Instr::CryptoIsland {
            op: X86CryptoOp::Sha256msg2,
            dst,
            src,
        }),
        (SsePfx::P66, 0xDC) => Ok(X86Instr::CryptoIsland {
            op: X86CryptoOp::Aesenc,
            dst,
            src,
        }),
        (SsePfx::P66, 0xDD) => Ok(X86Instr::CryptoIsland {
            op: X86CryptoOp::Aesenclast,
            dst,
            src,
        }),
        (SsePfx::P66, 0xDE) => Ok(X86Instr::CryptoIsland {
            op: X86CryptoOp::Aesdec,
            dst,
            src,
        }),
        (SsePfx::P66, 0xDF) => Ok(X86Instr::CryptoIsland {
            op: X86CryptoOp::Aesdeclast,
            dst,
            src,
        }),
        _ => bail!("unsupported x86-64 0F 38 opcode 0x{:02x}", op3),
    }
}

fn decode_0f3a(pfx: Prefixes, c: &mut Cursor<'_>) -> Result<X86Instr> {
    let op3 = c.read_u8()?;
    let sp = pfx.sse_pfx();
    if sp == SsePfx::P66 && op3 == 0x44 {
        let m = decode_modrm(pfx, c)?;
        let imm = c.read_u8()?;
        return Ok(X86Instr::CryptoIsland {
            op: X86CryptoOp::Pclmulqdq(imm),
            dst: m.xmm_reg(pfx),
            src: m.xmm_rm(pfx),
        });
    }
    bail!("unsupported x86-64 0F 3A opcode 0x{:02x}", op3);
}

fn mk_alu(pfx: Prefixes, op: AluOp, sz: OpSize, dst: RmOperand, src: Operand) -> Result<X86Instr> {
    if pfx.has_lock {
        match dst {
            RmOperand::Mem(addr) if op != AluOp::Cmp => Ok(X86Instr::LockAlu { op, sz, addr, src }),
            _ => bail!("illegal LOCK prefix on ALU {:?}", op),
        }
    } else {
        Ok(X86Instr::Alu { op, sz, dst, src })
    }
}

fn mk_unary(pfx: Prefixes, op: UnaryOp, sz: OpSize, dst: RmOperand) -> Result<X86Instr> {
    if pfx.has_lock {
        match dst {
            RmOperand::Mem(addr) => Ok(X86Instr::LockIncDec { op, sz, addr }),
            _ => bail!("illegal LOCK prefix on unary {:?}", op),
        }
    } else {
        Ok(X86Instr::Unary { op, sz, dst })
    }
}

fn mk_bit_test(
    pfx: Prefixes,
    op: BitTestOp,
    sz: OpSize,
    dst: RmOperand,
    bit: Operand,
) -> Result<X86Instr> {
    if pfx.has_lock {
        match dst {
            RmOperand::Mem(_) if op != BitTestOp::Bt => Ok(X86Instr::BitTest {
                op,
                sz,
                dst,
                bit,
                lock: true,
            }),
            _ => bail!("illegal LOCK prefix on bit-test {:?}", op),
        }
    } else {
        Ok(X86Instr::BitTest {
            op,
            sz,
            dst,
            bit,
            lock: false,
        })
    }
}

fn decode_packed_66(pfx: Prefixes, c: &mut Cursor<'_>, op: SsePackedIntOp) -> Result<X86Instr> {
    if pfx.sse_pfx() != SsePfx::P66 {
        bail!("packed integer op {:?} requires 0x66 prefix", op);
    }
    let m = decode_modrm(pfx, c)?;
    Ok(X86Instr::SsePackedInt {
        op,
        dst: m.xmm_reg(pfx),
        src: m.xmm_rm(pfx),
    })
}

fn decode_scalar_fp_bin(pfx: Prefixes, c: &mut Cursor<'_>, op: SseFpBinOp) -> Result<X86Instr> {
    let w = match pfx.sse_pfx() {
        SsePfx::PF3 => SseScalarWidth::F32,
        SsePfx::PF2 => SseScalarWidth::F64,
        sp => bail!("unsupported scalar FP {:?} prefix {:?}", op, sp),
    };
    let m = decode_modrm(pfx, c)?;
    Ok(X86Instr::SseFpBin {
        op,
        w,
        dst: m.xmm_reg(pfx),
        src: m.xmm_rm(pfx),
    })
}

fn decode_sse_0f(pfx: Prefixes, op2: u8, c: &mut Cursor<'_>) -> Result<X86Instr> {
    let sp = pfx.sse_pfx();
    match op2 {
        // MOVUPS / MOVUPD / MOVSS / MOVSD (load / reg-reg)
        0x10 => {
            let m = decode_modrm(pfx, c)?;
            let dst = XmmRm::Xmm(m.xmm_reg(pfx));
            let src = m.xmm_rm(pfx);
            match sp {
                SsePfx::None | SsePfx::P66 => Ok(X86Instr::SseMove128 {
                    kind: SseMoveKind::Movups,
                    dst,
                    src,
                }),
                SsePfx::PF3 => Ok(X86Instr::Movss { dst, src }),
                SsePfx::PF2 => Ok(X86Instr::Movsd { dst, src }),
            }
        }
        // MOVUPS / MOVUPD / MOVSS / MOVSD (store / reg-reg)
        0x11 => {
            let m = decode_modrm(pfx, c)?;
            let dst = m.xmm_rm(pfx);
            let src = XmmRm::Xmm(m.xmm_reg(pfx));
            match sp {
                SsePfx::None | SsePfx::P66 => Ok(X86Instr::SseMove128 {
                    kind: SseMoveKind::Movups,
                    dst,
                    src,
                }),
                SsePfx::PF3 => Ok(X86Instr::Movss { dst, src }),
                SsePfx::PF2 => Ok(X86Instr::Movsd { dst, src }),
            }
        }
        // MOVAPS / MOVAPD (load / reg-reg)
        0x28 => {
            let m = decode_modrm(pfx, c)?;
            match sp {
                SsePfx::None | SsePfx::P66 => Ok(X86Instr::SseMove128 {
                    kind: SseMoveKind::Movaps,
                    dst: XmmRm::Xmm(m.xmm_reg(pfx)),
                    src: m.xmm_rm(pfx),
                }),
                _ => bail!("unsupported 0F 28 SSE prefix {:?}", sp),
            }
        }
        // MOVAPS / MOVAPD (store / reg-reg)
        0x29 => {
            let m = decode_modrm(pfx, c)?;
            match sp {
                SsePfx::None | SsePfx::P66 => Ok(X86Instr::SseMove128 {
                    kind: SseMoveKind::Movaps,
                    dst: m.xmm_rm(pfx),
                    src: XmmRm::Xmm(m.xmm_reg(pfx)),
                }),
                _ => bail!("unsupported 0F 29 SSE prefix {:?}", sp),
            }
        }
        // CVTSI2SS / CVTSI2SD
        0x2A => {
            let src_sz = if pfx.rex_w() { OpSize::Q64 } else { OpSize::D32 };
            let w = match sp {
                SsePfx::PF3 => SseScalarWidth::F32,
                SsePfx::PF2 => SseScalarWidth::F64,
                _ => bail!("unsupported 0F 2A SSE prefix {:?}", sp),
            };
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::Cvtsi2s {
                w,
                src_sz,
                dst: m.xmm_reg(pfx),
                src: m.rm_op(pfx, false),
            })
        }
        // CVTTSS2SI / CVTTSD2SI
        0x2C => {
            let dst_sz = if pfx.rex_w() { OpSize::Q64 } else { OpSize::D32 };
            let w = match sp {
                SsePfx::PF3 => SseScalarWidth::F32,
                SsePfx::PF2 => SseScalarWidth::F64,
                _ => bail!("unsupported 0F 2C SSE prefix {:?}", sp),
            };
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::Cvtts2si {
                w,
                dst_sz,
                dst: m.reg64(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        // CVTSS2SI / CVTSD2SI
        0x2D => {
            let dst_sz = if pfx.rex_w() { OpSize::Q64 } else { OpSize::D32 };
            let w = match sp {
                SsePfx::PF3 => SseScalarWidth::F32,
                SsePfx::PF2 => SseScalarWidth::F64,
                _ => bail!("unsupported 0F 2D SSE prefix {:?}", sp),
            };
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::Cvts2si {
                w,
                dst_sz,
                dst: m.reg64(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        // UCOMISS / UCOMISD
        0x2E => {
            let w = match sp {
                SsePfx::None => SseScalarWidth::F32,
                SsePfx::P66 => SseScalarWidth::F64,
                _ => bail!("unsupported 0F 2E SSE prefix {:?}", sp),
            };
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseFpCmp {
                ordered: false,
                w,
                lhs: m.xmm_reg(pfx),
                rhs: m.xmm_rm(pfx),
            })
        }
        // COMISS / COMISD
        0x2F => {
            let w = match sp {
                SsePfx::None => SseScalarWidth::F32,
                SsePfx::P66 => SseScalarWidth::F64,
                _ => bail!("unsupported 0F 2F SSE prefix {:?}", sp),
            };
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseFpCmp {
                ordered: true,
                w,
                lhs: m.xmm_reg(pfx),
                rhs: m.xmm_rm(pfx),
            })
        }
        // SQRTSS / SQRTSD
        0x51 => {
            let w = match sp {
                SsePfx::PF3 => SseScalarWidth::F32,
                SsePfx::PF2 => SseScalarWidth::F64,
                _ => bail!("unsupported 0F 51 SSE prefix {:?}", sp),
            };
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseFpSqrt {
                w,
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        // ANDPS / ANDPD
        0x54 => {
            let op = match sp {
                SsePfx::None => SseBitwiseOp::Andps,
                SsePfx::P66 => SseBitwiseOp::Andpd,
                _ => bail!("unsupported 0F 54 SSE prefix {:?}", sp),
            };
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseBitwise {
                op,
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        // ANDNPS / ANDNPD
        0x55 => {
            let op = match sp {
                SsePfx::None => SseBitwiseOp::Andnps,
                SsePfx::P66 => SseBitwiseOp::Andnpd,
                _ => bail!("unsupported 0F 55 SSE prefix {:?}", sp),
            };
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseBitwise {
                op,
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        // ORPS / ORPD
        0x56 => {
            let op = match sp {
                SsePfx::None => SseBitwiseOp::Orps,
                SsePfx::P66 => SseBitwiseOp::Orpd,
                _ => bail!("unsupported 0F 56 SSE prefix {:?}", sp),
            };
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseBitwise {
                op,
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        // XORPS / XORPD
        0x57 => {
            let op = match sp {
                SsePfx::None => SseBitwiseOp::Xorps,
                SsePfx::P66 => SseBitwiseOp::Xorpd,
                _ => bail!("unsupported 0F 57 SSE prefix {:?}", sp),
            };
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseBitwise {
                op,
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        // Scalar FP binary ops & precision conversions
        0x58 => decode_scalar_fp_bin(pfx, c, SseFpBinOp::Add),
        0x59 => decode_scalar_fp_bin(pfx, c, SseFpBinOp::Mul),
        0x5A => {
            let m = decode_modrm(pfx, c)?;
            match sp {
                SsePfx::PF3 => Ok(X86Instr::Cvtss2sd {
                    dst: m.xmm_reg(pfx),
                    src: m.xmm_rm(pfx),
                }),
                SsePfx::PF2 => Ok(X86Instr::Cvtsd2ss {
                    dst: m.xmm_reg(pfx),
                    src: m.xmm_rm(pfx),
                }),
                _ => bail!("unsupported 0F 5A SSE prefix {:?}", sp),
            }
        }
        0x5C => decode_scalar_fp_bin(pfx, c, SseFpBinOp::Sub),
        0x5D => decode_scalar_fp_bin(pfx, c, SseFpBinOp::Min),
        0x5E => decode_scalar_fp_bin(pfx, c, SseFpBinOp::Div),
        0x5F => decode_scalar_fp_bin(pfx, c, SseFpBinOp::Max),
        // Packed integer unpack, compare, pack
        0x60 => decode_packed_66(pfx, c, SsePackedIntOp::Punpckl(SseElemSize::B8)),
        0x61 => decode_packed_66(pfx, c, SsePackedIntOp::Punpckl(SseElemSize::W16)),
        0x62 => decode_packed_66(pfx, c, SsePackedIntOp::Punpckl(SseElemSize::D32)),
        0x64 => decode_packed_66(pfx, c, SsePackedIntOp::Pcmpgt(SseElemSize::B8)),
        0x65 => decode_packed_66(pfx, c, SsePackedIntOp::Pcmpgt(SseElemSize::W16)),
        0x66 => decode_packed_66(pfx, c, SsePackedIntOp::Pcmpgt(SseElemSize::D32)),
        0x67 => decode_packed_66(pfx, c, SsePackedIntOp::Packuswb),
        0x68 => decode_packed_66(pfx, c, SsePackedIntOp::Punpckh(SseElemSize::B8)),
        0x69 => decode_packed_66(pfx, c, SsePackedIntOp::Punpckh(SseElemSize::W16)),
        0x6A => decode_packed_66(pfx, c, SsePackedIntOp::Punpckh(SseElemSize::D32)),
        0x6C => decode_packed_66(pfx, c, SsePackedIntOp::Punpckl(SseElemSize::Q64)),
        0x6D => decode_packed_66(pfx, c, SsePackedIntOp::Punpckh(SseElemSize::Q64)),
        // MOVD / MOVQ (GP/mem -> XMM)
        0x6E if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            if pfx.rex_w() {
                Ok(X86Instr::MovqToXmm {
                    dst: m.xmm_reg(pfx),
                    src: m.rm_op(pfx, false),
                })
            } else {
                Ok(X86Instr::MovdToXmm {
                    dst: m.xmm_reg(pfx),
                    src: m.rm_op(pfx, false),
                })
            }
        }
        // MOVDQA / MOVDQU (load / reg-reg)
        0x6F => {
            let m = decode_modrm(pfx, c)?;
            let kind = match sp {
                SsePfx::P66 => SseMoveKind::Movdqa,
                SsePfx::PF3 => SseMoveKind::Movdqu,
                _ => bail!("unsupported 0F 6F SSE prefix {:?}", sp),
            };
            Ok(X86Instr::SseMove128 {
                kind,
                dst: XmmRm::Xmm(m.xmm_reg(pfx)),
                src: m.xmm_rm(pfx),
            })
        }
        // PSHUFD / PSHUFLW / PSHUFHW
        0x70 => {
            let op = match sp {
                SsePfx::P66 => SseShuffleOp::Pshufd,
                SsePfx::PF2 => SseShuffleOp::Pshuflw,
                SsePfx::PF3 => SseShuffleOp::Pshufhw,
                SsePfx::None => bail!("unsupported unprefixed 0F 70"),
            };
            let m = decode_modrm(pfx, c)?;
            let imm = c.read_u8()?;
            Ok(X86Instr::SseShuffle {
                op,
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
                imm,
            })
        }
        // Packed integer immediate shifts (Group 12/13/14: 66 0F 71/72/73, mod == 3)
        0x71 if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            if !m.is_reg() {
                bail!("illegal memory operand on 66 0F 71");
            }
            let op = match m.reg_bits {
                2 => SseShiftOp::Psrl(SseElemSize::W16),
                4 => SseShiftOp::Psra(SseElemSize::W16),
                6 => SseShiftOp::Psll(SseElemSize::W16),
                _ => bail!("unsupported 66 0F 71 /{}", m.reg_bits),
            };
            let imm = c.read_u8()?;
            Ok(X86Instr::SseShiftImm {
                op,
                dst: XmmReg::from_rex_bits(pfx.rex_b(), m.rm_bits),
                imm,
            })
        }
        0x72 if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            if !m.is_reg() {
                bail!("illegal memory operand on 66 0F 72");
            }
            let op = match m.reg_bits {
                2 => SseShiftOp::Psrl(SseElemSize::D32),
                4 => SseShiftOp::Psra(SseElemSize::D32),
                6 => SseShiftOp::Psll(SseElemSize::D32),
                _ => bail!("unsupported 66 0F 72 /{}", m.reg_bits),
            };
            let imm = c.read_u8()?;
            Ok(X86Instr::SseShiftImm {
                op,
                dst: XmmReg::from_rex_bits(pfx.rex_b(), m.rm_bits),
                imm,
            })
        }
        0x73 if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            if !m.is_reg() {
                bail!("illegal memory operand on 66 0F 73");
            }
            let op = match m.reg_bits {
                2 => SseShiftOp::Psrl(SseElemSize::Q64),
                3 => SseShiftOp::Psrldq,
                6 => SseShiftOp::Psll(SseElemSize::Q64),
                7 => SseShiftOp::Pslldq,
                _ => bail!("unsupported 66 0F 73 /{}", m.reg_bits),
            };
            let imm = c.read_u8()?;
            Ok(X86Instr::SseShiftImm {
                op,
                dst: XmmReg::from_rex_bits(pfx.rex_b(), m.rm_bits),
                imm,
            })
        }
        // PCMPEQB / PCMPEQW / PCMPEQD
        0x74 => decode_packed_66(pfx, c, SsePackedIntOp::Pcmpeq(SseElemSize::B8)),
        0x75 => decode_packed_66(pfx, c, SsePackedIntOp::Pcmpeq(SseElemSize::W16)),
        0x76 => decode_packed_66(pfx, c, SsePackedIntOp::Pcmpeq(SseElemSize::D32)),
        // MOVD/MOVQ (XMM -> GP/mem) or MOVQ (xmm/m64 -> xmm)
        0x7E => match sp {
            SsePfx::P66 => {
                let m = decode_modrm(pfx, c)?;
                if pfx.rex_w() {
                    Ok(X86Instr::MovqFromXmm {
                        dst: m.rm_op(pfx, false),
                        src: m.xmm_reg(pfx),
                    })
                } else {
                    Ok(X86Instr::MovdFromXmm {
                        dst: m.rm_op(pfx, false),
                        src: m.xmm_reg(pfx),
                    })
                }
            }
            SsePfx::PF3 => {
                let m = decode_modrm(pfx, c)?;
                Ok(X86Instr::MovqXmm {
                    dst: XmmRm::Xmm(m.xmm_reg(pfx)),
                    src: m.xmm_rm(pfx),
                })
            }
            _ => bail!("unsupported 0F 7E SSE prefix {:?}", sp),
        },
        // MOVDQA / MOVDQU (store / reg-reg)
        0x7F => {
            let m = decode_modrm(pfx, c)?;
            let kind = match sp {
                SsePfx::P66 => SseMoveKind::Movdqa,
                SsePfx::PF3 => SseMoveKind::Movdqu,
                _ => bail!("unsupported 0F 7F SSE prefix {:?}", sp),
            };
            Ok(X86Instr::SseMove128 {
                kind,
                dst: m.xmm_rm(pfx),
                src: XmmRm::Xmm(m.xmm_reg(pfx)),
            })
        }
        // CMPSS (F3 0F C2) / CMPSD (F2 0F C2)
        0xC2 => {
            let w = match sp {
                SsePfx::PF3 => SseScalarWidth::F32,
                SsePfx::PF2 => SseScalarWidth::F64,
                _ => bail!("unsupported 0F C2 SSE prefix {:?}", sp),
            };
            let m = decode_modrm(pfx, c)?;
            let imm = c.read_u8()?;
            Ok(X86Instr::SseFpCmpMask {
                w,
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
                imm,
            })
        }
        // PINSRW (66 0F C4)
        0xC4 if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            let imm = c.read_u8()?;
            Ok(X86Instr::Pinsrw {
                dst: m.xmm_reg(pfx),
                src: m.rm_op(pfx, false),
                imm,
            })
        }
        // PEXTRW (66 0F C5, mod == 3)
        0xC5 if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            if !m.is_reg() {
                bail!("illegal memory operand on PEXTRW");
            }
            let imm = c.read_u8()?;
            Ok(X86Instr::Pextrw {
                dst: m.reg64(pfx),
                src: XmmReg::from_rex_bits(pfx.rex_b(), m.rm_bits),
                imm,
            })
        }
        // Packed integer register shifts & arithmetic/logic
        0xD1 if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseShiftReg {
                op: SseShiftOp::Psrl(SseElemSize::W16),
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        0xD2 if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseShiftReg {
                op: SseShiftOp::Psrl(SseElemSize::D32),
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        0xD3 if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseShiftReg {
                op: SseShiftOp::Psrl(SseElemSize::Q64),
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        0xD4 => decode_packed_66(pfx, c, SsePackedIntOp::Padd(SseElemSize::Q64)),
        0xD5 => decode_packed_66(pfx, c, SsePackedIntOp::Pmullw),
        // MOVQ (66 0F D6: xmm -> xmm/m64)
        0xD6 if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::MovqXmm {
                dst: m.xmm_rm(pfx),
                src: XmmRm::Xmm(m.xmm_reg(pfx)),
            })
        }
        // PMOVMSKB (66 0F D7, mod == 3)
        0xD7 if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            if !m.is_reg() {
                bail!("illegal memory operand on PMOVMSKB");
            }
            Ok(X86Instr::Pmovmskb {
                dst: m.reg64(pfx),
                src: XmmReg::from_rex_bits(pfx.rex_b(), m.rm_bits),
            })
        }
        0xD8 => decode_packed_66(pfx, c, SsePackedIntOp::Psubusb),
        0xDA => decode_packed_66(pfx, c, SsePackedIntOp::Pminub),
        0xDB if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseBitwise {
                op: SseBitwiseOp::Pand,
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        0xDE => decode_packed_66(pfx, c, SsePackedIntOp::Pmaxub),
        0xDF if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseBitwise {
                op: SseBitwiseOp::Pandn,
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        0xE0 => decode_packed_66(pfx, c, SsePackedIntOp::Pavgb),
        0xE1 if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseShiftReg {
                op: SseShiftOp::Psra(SseElemSize::W16),
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        0xE2 if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseShiftReg {
                op: SseShiftOp::Psra(SseElemSize::D32),
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        0xE4 => decode_packed_66(pfx, c, SsePackedIntOp::Pmulhuw),
        0xEB if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseBitwise {
                op: SseBitwiseOp::Por,
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        0xEF if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseBitwise {
                op: SseBitwiseOp::Pxor,
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        0xF1 if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseShiftReg {
                op: SseShiftOp::Psll(SseElemSize::W16),
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        0xF2 if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseShiftReg {
                op: SseShiftOp::Psll(SseElemSize::D32),
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        0xF3 if sp == SsePfx::P66 => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::SseShiftReg {
                op: SseShiftOp::Psll(SseElemSize::Q64),
                dst: m.xmm_reg(pfx),
                src: m.xmm_rm(pfx),
            })
        }
        0xF4 => decode_packed_66(pfx, c, SsePackedIntOp::Pmuludq),
        0xF5 => decode_packed_66(pfx, c, SsePackedIntOp::Pmaddwd),
        0xF8 => decode_packed_66(pfx, c, SsePackedIntOp::Psub(SseElemSize::B8)),
        0xF9 => decode_packed_66(pfx, c, SsePackedIntOp::Psub(SseElemSize::W16)),
        0xFA => decode_packed_66(pfx, c, SsePackedIntOp::Psub(SseElemSize::D32)),
        0xFB => decode_packed_66(pfx, c, SsePackedIntOp::Psub(SseElemSize::Q64)),
        0xFC => decode_packed_66(pfx, c, SsePackedIntOp::Padd(SseElemSize::B8)),
        0xFD => decode_packed_66(pfx, c, SsePackedIntOp::Padd(SseElemSize::W16)),
        0xFE => decode_packed_66(pfx, c, SsePackedIntOp::Padd(SseElemSize::D32)),
        _ => bail!("unsupported x86-64 0F opcode 0x{:02x}", op2),
    }
}

fn decode_0f(pfx: Prefixes, c: &mut Cursor<'_>) -> Result<X86Instr> {
    let op2 = c.read_u8()?;
    let sz = pfx.gp_op_size();
    let sp = pfx.sse_pfx();

    // Lockable 0F opcodes: BTS/BTR/BTC, Group 8 (0F BA), CMPXCHG, XADD
    match op2 {
        0xAB | 0xB3 | 0xBB => {
            let bt_op = match op2 {
                0xAB => BitTestOp::Bts,
                0xB3 => BitTestOp::Btr,
                _ => BitTestOp::Btc,
            };
            let m = decode_modrm(pfx, c)?;
            return mk_bit_test(
                pfx,
                bt_op,
                sz,
                m.rm_op(pfx, false),
                Operand::Rm(RmOperand::Reg64(m.reg64(pfx))),
            );
        }
        0xBA => {
            let m = decode_modrm(pfx, c)?;
            let bt_op = match m.reg_bits {
                4 => BitTestOp::Bt,
                5 => BitTestOp::Bts,
                6 => BitTestOp::Btr,
                7 => BitTestOp::Btc,
                _ => bail!("unsupported 0F BA /{}", m.reg_bits),
            };
            let imm = c.read_u8()? as u64;
            return mk_bit_test(pfx, bt_op, sz, m.rm_op(pfx, false), Operand::Imm(imm));
        }
        0xB0 | 0xB1 => {
            let is_byte = op2 == 0xB0;
            let op_sz = if is_byte { OpSize::B8 } else { sz };
            let m = decode_modrm(pfx, c)?;
            let dst = m.rm_op(pfx, is_byte);
            let src = if is_byte {
                RmOperand::Reg8(m.reg8(pfx))
            } else {
                RmOperand::Reg64(m.reg64(pfx))
            };
            if pfx.has_lock && !matches!(dst, RmOperand::Mem(_)) {
                bail!("illegal LOCK prefix on register CMPXCHG");
            }
            return Ok(X86Instr::Cmpxchg {
                sz: op_sz,
                dst,
                src,
                lock: pfx.has_lock,
            });
        }
        0xC0 | 0xC1 => {
            let is_byte = op2 == 0xC0;
            let op_sz = if is_byte { OpSize::B8 } else { sz };
            let m = decode_modrm(pfx, c)?;
            let dst = m.rm_op(pfx, is_byte);
            let src = if is_byte {
                RmOperand::Reg8(m.reg8(pfx))
            } else {
                RmOperand::Reg64(m.reg64(pfx))
            };
            if pfx.has_lock && !matches!(dst, RmOperand::Mem(_)) {
                bail!("illegal LOCK prefix on register XADD");
            }
            return Ok(X86Instr::Xadd {
                sz: op_sz,
                dst,
                src,
                lock: pfx.has_lock,
            });
        }
        _ => {}
    }

    if pfx.has_lock {
        bail!("unsupported LOCK prefix on 0F 0x{:02x}", op2);
    }

    match op2 {
        0x05 => Ok(X86Instr::Syscall),
        0x0B => Ok(X86Instr::Trap),
        0x1E if pfx.rep == RepPrefix::Rep => {
            let modrm = c.read_u8()?;
            if modrm == 0xFA || modrm == 0xFB {
                Ok(X86Instr::Nop)
            } else {
                bail!("unsupported F3 0F 1E 0x{:02x}", modrm);
            }
        }
        0x1F => {
            let _ = decode_modrm(pfx, c)?;
            Ok(X86Instr::Nop)
        }
        0x38 => decode_0f38(pfx, c),
        0x3A => decode_0f3a(pfx, c),
        0x40..=0x4F => {
            let cc = CondCode::from_bits4(op2);
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::Cmovcc {
                cc,
                sz,
                dst: m.reg64(pfx),
                src: m.rm_op(pfx, false),
            })
        }
        0x80..=0x8F => {
            if pfx.has_66 {
                bail!("unsupported 66-prefixed near Jcc 0F 0x{:02x}", op2);
            }
            let cc = CondCode::from_bits4(op2);
            let disp = c.read_i32_as_i64()?;
            Ok(X86Instr::JccRel { cc, disp })
        }
        0x90..=0x9F => {
            let cc = CondCode::from_bits4(op2);
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::Setcc {
                cc,
                dst: m.rm_op(pfx, true),
            })
        }
        0xA3 => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::BitTest {
                op: BitTestOp::Bt,
                sz,
                dst: m.rm_op(pfx, false),
                bit: Operand::Rm(RmOperand::Reg64(m.reg64(pfx))),
                lock: false,
            })
        }
        0xA4 => {
            let m = decode_modrm(pfx, c)?;
            let imm = c.read_u8()?;
            Ok(X86Instr::Shld {
                sz,
                dst: m.rm_op(pfx, false),
                src: m.reg64(pfx),
                cnt: ShiftCount::Imm(imm),
            })
        }
        0xA5 => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::Shld {
                sz,
                dst: m.rm_op(pfx, false),
                src: m.reg64(pfx),
                cnt: ShiftCount::Cl,
            })
        }
        0xAC => {
            let m = decode_modrm(pfx, c)?;
            let imm = c.read_u8()?;
            Ok(X86Instr::Shrd {
                sz,
                dst: m.rm_op(pfx, false),
                src: m.reg64(pfx),
                cnt: ShiftCount::Imm(imm),
            })
        }
        0xAD => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::Shrd {
                sz,
                dst: m.rm_op(pfx, false),
                src: m.reg64(pfx),
                cnt: ShiftCount::Cl,
            })
        }
        0xAE => {
            if sp != SsePfx::None {
                bail!("unsupported prefix {:?} on 0F AE", sp);
            }
            let m = decode_modrm(pfx, c)?;
            match (m.mem, m.reg_bits) {
                (Some(addr), 2) => Ok(X86Instr::Ldmxcsr { src: addr }),
                (Some(addr), 3) => Ok(X86Instr::Stmxcsr { dst: addr }),
                (None, 5..=7) => Ok(X86Instr::Nop), // LFENCE / MFENCE / SFENCE
                _ => bail!("unsupported 0F AE /{}", m.reg_bits),
            }
        }
        0xAF => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::Imul2 {
                sz,
                dst: m.reg64(pfx),
                src: m.rm_op(pfx, false),
            })
        }
        0xB6 | 0xB7 => {
            let src_sz = if op2 == 0xB6 { OpSize::B8 } else { OpSize::W16 };
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::Movzx {
                dst_sz: sz,
                src_sz,
                dst: m.reg64(pfx),
                src: m.rm_op(pfx, op2 == 0xB6),
            })
        }
        0xB8 if pfx.rep == RepPrefix::Rep => {
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::Popcnt {
                sz,
                dst: m.reg64(pfx),
                src: m.rm_op(pfx, false),
            })
        }
        0xBC => {
            let m = decode_modrm(pfx, c)?;
            if pfx.rep == RepPrefix::Rep {
                Ok(X86Instr::Tzcnt {
                    sz,
                    dst: m.reg64(pfx),
                    src: m.rm_op(pfx, false),
                })
            } else {
                Ok(X86Instr::Bsf {
                    sz,
                    dst: m.reg64(pfx),
                    src: m.rm_op(pfx, false),
                })
            }
        }
        0xBD => {
            let m = decode_modrm(pfx, c)?;
            if pfx.rep == RepPrefix::Rep {
                Ok(X86Instr::Lzcnt {
                    sz,
                    dst: m.reg64(pfx),
                    src: m.rm_op(pfx, false),
                })
            } else {
                Ok(X86Instr::Bsr {
                    sz,
                    dst: m.reg64(pfx),
                    src: m.rm_op(pfx, false),
                })
            }
        }
        0xBE | 0xBF => {
            let src_sz = if op2 == 0xBE { OpSize::B8 } else { OpSize::W16 };
            let m = decode_modrm(pfx, c)?;
            Ok(X86Instr::Movsx {
                dst_sz: sz,
                src_sz,
                dst: m.reg64(pfx),
                src: m.rm_op(pfx, op2 == 0xBE),
            })
        }
        0xC8..=0xCF => {
            if pfx.has_66 && !pfx.rex_w() {
                bail!("unsupported 16-bit BSWAP");
            }
            let bswap_sz = if pfx.rex_w() { OpSize::Q64 } else { OpSize::D32 };
            Ok(X86Instr::Bswap {
                sz: bswap_sz,
                dst: Reg64::from_rex_bits(pfx.rex_b(), op2 & 0x07),
            })
        }
        _ => decode_sse_0f(pfx, op2, c),
    }
}

/// Decoded VEX (`0xC4`/`0xC5`) prefix fields with `R`/`X`/`B`/`vvvv` uninverted.
#[derive(Debug, Clone, Copy)]
pub(crate) struct VexPrefix {
    pub r: bool,
    pub x: bool,
    pub b: bool,
    pub mmmmm: u8,
    pub w: bool,
    pub vvvv: u8,
    pub l: bool,
    pub pp: u8,
}

impl VexPrefix {
    pub(crate) const fn width(self) -> VexWidth {
        if self.l {
            VexWidth::W256
        } else {
            VexWidth::W128
        }
    }

    pub(crate) const fn vvvv_xmm(self) -> XmmReg {
        XmmReg(self.vvvv & 0x0f)
    }

    fn to_modrm_prefixes(self, pfx: Prefixes) -> Prefixes {
        let rex = 0x40
            | if self.w { 0x08 } else { 0 }
            | if self.r { 0x04 } else { 0 }
            | if self.x { 0x02 } else { 0 }
            | if self.b { 0x01 } else { 0 };
        Prefixes {
            has_lock: false,
            has_66: false,
            has_67: pfx.has_67,
            rep: RepPrefix::None,
            seg: pfx.seg,
            ambiguous_seg: false,
            rex: Some(rex),
        }
    }
}

fn decode_vex(pfx: Prefixes, is_3byte: bool, c: &mut Cursor<'_>, off: u64) -> Result<X86Instr> {
    if pfx.has_lock || pfx.has_66 || pfx.rep != RepPrefix::None || pfx.has_rex() {
        bail!(
            "illegal legacy/REX prefix before VEX {} at 0x{:x}",
            if is_3byte { "0xC4" } else { "0xC5" },
            off
        );
    }
    let vex = if is_3byte {
        let b1 = c.read_u8()?;
        let b2 = c.read_u8()?;
        VexPrefix {
            r: (b1 & 0x80) == 0,
            x: (b1 & 0x40) == 0,
            b: (b1 & 0x20) == 0,
            mmmmm: b1 & 0x1F,
            w: (b2 & 0x80) != 0,
            vvvv: (!(b2 >> 3)) & 0x0F,
            l: (b2 & 0x04) != 0,
            pp: b2 & 0x03,
        }
    } else {
        let b1 = c.read_u8()?;
        VexPrefix {
            r: (b1 & 0x80) == 0,
            x: false,
            b: false,
            mmmmm: 1,
            w: false,
            vvvv: (!(b1 >> 3)) & 0x0F,
            l: (b1 & 0x04) != 0,
            pp: b1 & 0x03,
        }
    };
    let op = c.read_u8()?;
    let vpfx = vex.to_modrm_prefixes(pfx);
    let w = vex.width();
    let no_vvvv = vex.vvvv == 0;

    match (vex.mmmmm, vex.pp, op) {
        // ── Map 0F (mmmmm = 1) ──────────────────────────────────────────────────────────────
        // VZEROUPPER: VEX.128.0F.WIG 77 (L=0, pp=0, vvvv=0, no ModRM)
        (1, 0, 0x77) if !vex.l && no_vvvv => Ok(X86Instr::Vzeroupper),

        // VMOVDQA (pp=1) / VMOVDQU (pp=2) load or reg-reg (0x6F, vvvv=0)
        (1, 1 | 2, 0x6F) if no_vvvv => {
            let m = decode_modrm(vpfx, c)?;
            let kind = if vex.pp == 1 {
                VexMoveKind::Vmovdqa
            } else {
                VexMoveKind::Vmovdqu
            };
            Ok(X86Instr::VexMoveLoad {
                w,
                kind,
                dst: m.xmm_reg(vpfx),
                src: m.xmm_rm(vpfx),
            })
        }
        // VMOVDQA (pp=1) / VMOVDQU (pp=2) store or reg-reg (0x7F, vvvv=0)
        (1, 1 | 2, 0x7F) if no_vvvv => {
            let m = decode_modrm(vpfx, c)?;
            let kind = if vex.pp == 1 {
                VexMoveKind::Vmovdqa
            } else {
                VexMoveKind::Vmovdqu
            };
            let reg = m.xmm_reg(vpfx);
            match m.mem {
                Some(addr) => Ok(X86Instr::VexMoveStore {
                    w,
                    kind,
                    addr,
                    src: reg,
                }),
                None => Ok(X86Instr::VexMoveLoad {
                    w,
                    kind,
                    dst: XmmReg::from_rex_bits(vpfx.rex_b(), m.rm_bits),
                    src: XmmRm::Xmm(reg),
                }),
            }
        }

        // VEX packed bitwise ops: VPAND (DB), VPANDN (DF), VPOR (EB), VPXOR (EF)
        (1, 1, 0xDB | 0xDF | 0xEB | 0xEF) => {
            let m = decode_modrm(vpfx, c)?;
            let bop = match op {
                0xDB => SseBitwiseOp::Pand,
                0xDF => SseBitwiseOp::Pandn,
                0xEB => SseBitwiseOp::Por,
                _ => SseBitwiseOp::Pxor,
            };
            Ok(X86Instr::VexBitwise {
                w,
                op: bop,
                dst: m.xmm_reg(vpfx),
                src1: vex.vvvv_xmm(),
                src2: m.xmm_rm(vpfx),
            })
        }

        // VEX packed integer immediate shifts (0x71 / 0x72 / 0x73, mod=3, dst=VEX.vvvv, src=ModRM:rm)
        (1, 1, 0x71) => {
            let m = decode_modrm(vpfx, c)?;
            if !m.is_reg() {
                bail!("illegal memory operand on VEX 66 0F 71 at 0x{:x}", off);
            }
            let sop = match m.reg_bits {
                2 => SseShiftOp::Psrl(SseElemSize::W16),
                4 => SseShiftOp::Psra(SseElemSize::W16),
                6 => SseShiftOp::Psll(SseElemSize::W16),
                _ => bail!("unsupported VEX 66 0F 71 /{} at 0x{:x}", m.reg_bits, off),
            };
            let imm = c.read_u8()?;
            Ok(X86Instr::VexShiftImm {
                w,
                op: sop,
                dst: vex.vvvv_xmm(),
                src: XmmReg::from_rex_bits(vpfx.rex_b(), m.rm_bits),
                imm,
            })
        }
        (1, 1, 0x72) => {
            let m = decode_modrm(vpfx, c)?;
            if !m.is_reg() {
                bail!("illegal memory operand on VEX 66 0F 72 at 0x{:x}", off);
            }
            let sop = match m.reg_bits {
                2 => SseShiftOp::Psrl(SseElemSize::D32),
                4 => SseShiftOp::Psra(SseElemSize::D32),
                6 => SseShiftOp::Psll(SseElemSize::D32),
                _ => bail!("unsupported VEX 66 0F 72 /{} at 0x{:x}", m.reg_bits, off),
            };
            let imm = c.read_u8()?;
            Ok(X86Instr::VexShiftImm {
                w,
                op: sop,
                dst: vex.vvvv_xmm(),
                src: XmmReg::from_rex_bits(vpfx.rex_b(), m.rm_bits),
                imm,
            })
        }
        (1, 1, 0x73) => {
            let m = decode_modrm(vpfx, c)?;
            if !m.is_reg() {
                bail!("illegal memory operand on VEX 66 0F 73 at 0x{:x}", off);
            }
            let sop = match m.reg_bits {
                2 => SseShiftOp::Psrl(SseElemSize::Q64),
                3 => SseShiftOp::Psrldq,
                6 => SseShiftOp::Psll(SseElemSize::Q64),
                7 => SseShiftOp::Pslldq,
                _ => bail!("unsupported VEX 66 0F 73 /{} at 0x{:x}", m.reg_bits, off),
            };
            let imm = c.read_u8()?;
            Ok(X86Instr::VexShiftImm {
                w,
                op: sop,
                dst: vex.vvvv_xmm(),
                src: XmmReg::from_rex_bits(vpfx.rex_b(), m.rm_bits),
                imm,
            })
        }

        // VEX packed integer binary ops on Map 0F (pp=1)
        (1, 1, 0x60 | 0x61 | 0x62 | 0x64 | 0x65 | 0x66 | 0x67 | 0x68 | 0x69 | 0x6A | 0x6C
            | 0x6D | 0x74 | 0x75 | 0x76 | 0xD4 | 0xD5 | 0xD8 | 0xDA | 0xDE | 0xE0 | 0xE4
            | 0xF4 | 0xF5 | 0xF8 | 0xF9 | 0xFA | 0xFB | 0xFC | 0xFD | 0xFE) =>
        {
            let m = decode_modrm(vpfx, c)?;
            let pop = match op {
                0x60 => SsePackedIntOp::Punpckl(SseElemSize::B8),
                0x61 => SsePackedIntOp::Punpckl(SseElemSize::W16),
                0x62 => SsePackedIntOp::Punpckl(SseElemSize::D32),
                0x64 => SsePackedIntOp::Pcmpgt(SseElemSize::B8),
                0x65 => SsePackedIntOp::Pcmpgt(SseElemSize::W16),
                0x66 => SsePackedIntOp::Pcmpgt(SseElemSize::D32),
                0x67 => SsePackedIntOp::Packuswb,
                0x68 => SsePackedIntOp::Punpckh(SseElemSize::B8),
                0x69 => SsePackedIntOp::Punpckh(SseElemSize::W16),
                0x6A => SsePackedIntOp::Punpckh(SseElemSize::D32),
                0x6C => SsePackedIntOp::Punpckl(SseElemSize::Q64),
                0x6D => SsePackedIntOp::Punpckh(SseElemSize::Q64),
                0x74 => SsePackedIntOp::Pcmpeq(SseElemSize::B8),
                0x75 => SsePackedIntOp::Pcmpeq(SseElemSize::W16),
                0x76 => SsePackedIntOp::Pcmpeq(SseElemSize::D32),
                0xD4 => SsePackedIntOp::Padd(SseElemSize::Q64),
                0xD5 => SsePackedIntOp::Pmullw,
                0xD8 => SsePackedIntOp::Psubusb,
                0xDA => SsePackedIntOp::Pminub,
                0xDE => SsePackedIntOp::Pmaxub,
                0xE0 => SsePackedIntOp::Pavgb,
                0xE4 => SsePackedIntOp::Pmulhuw,
                0xF4 => SsePackedIntOp::Pmuludq,
                0xF5 => SsePackedIntOp::Pmaddwd,
                0xF8 => SsePackedIntOp::Psub(SseElemSize::B8),
                0xF9 => SsePackedIntOp::Psub(SseElemSize::W16),
                0xFA => SsePackedIntOp::Psub(SseElemSize::D32),
                0xFB => SsePackedIntOp::Psub(SseElemSize::Q64),
                0xFC => SsePackedIntOp::Padd(SseElemSize::B8),
                0xFD => SsePackedIntOp::Padd(SseElemSize::W16),
                _ => SsePackedIntOp::Padd(SseElemSize::D32),
            };
            Ok(X86Instr::VexPackedInt {
                w,
                op: pop,
                dst: m.xmm_reg(vpfx),
                src1: vex.vvvv_xmm(),
                src2: m.xmm_rm(vpfx),
            })
        }

        // ── Map 0F38 (mmmmm = 2) ────────────────────────────────────────────────────────────
        // VPSHUFB (00) / VPMADDUBSW (04)
        (2, 1, 0x00 | 0x04) => {
            let m = decode_modrm(vpfx, c)?;
            let pop = if op == 0x00 {
                SsePackedIntOp::Pshufb
            } else {
                SsePackedIntOp::Pmaddubsw
            };
            Ok(X86Instr::VexPackedInt {
                w,
                op: pop,
                dst: m.xmm_reg(vpfx),
                src1: vex.vvvv_xmm(),
                src2: m.xmm_rm(vpfx),
            })
        }
        // VPTEST (17, vvvv=0)
        (2, 1, 0x17) if no_vvvv => {
            let m = decode_modrm(vpfx, c)?;
            Ok(X86Instr::VexTest {
                w,
                dst: m.xmm_reg(vpfx),
                src: m.xmm_rm(vpfx),
            })
        }
        // VPERMD (36, L=1, W=0)
        (2, 1, 0x36) if vex.l && !vex.w => {
            let m = decode_modrm(vpfx, c)?;
            Ok(X86Instr::VexPerm {
                op: VexPermOp::Vpermd,
                dst: m.xmm_reg(vpfx),
                src1: vex.vvvv_xmm(),
                src2: m.xmm_rm(vpfx),
                imm: 0,
            })
        }
        // VPBROADCASTD (58) / VPBROADCASTB (78) / VPBROADCASTW (79) (vvvv=0, W=0)
        (2, 1, 0x58 | 0x78 | 0x79) if no_vvvv && !vex.w => {
            let m = decode_modrm(vpfx, c)?;
            let bop = match op {
                0x58 => VexBroadcastOp::Vpbroadcastd,
                0x78 => VexBroadcastOp::Vpbroadcastb,
                _ => VexBroadcastOp::Vpbroadcastw,
            };
            Ok(X86Instr::VexBroadcast {
                w,
                op: bop,
                dst: m.xmm_reg(vpfx),
                src: m.xmm_rm(vpfx),
            })
        }

        // ── Map 0F3A (mmmmm = 3) ────────────────────────────────────────────────────────────
        // VPERMQ (00, L=1, W=1, vvvv=0)
        (3, 1, 0x00) if vex.l && vex.w && no_vvvv => {
            let m = decode_modrm(vpfx, c)?;
            let imm = c.read_u8()?;
            Ok(X86Instr::VexPerm {
                op: VexPermOp::Vpermq,
                dst: m.xmm_reg(vpfx),
                src1: XmmReg(0),
                src2: m.xmm_rm(vpfx),
                imm,
            })
        }
        // VPBLENDD (02, W=0) / VPBLENDW (0E)
        (3, 1, 0x02) if !vex.w => {
            let m = decode_modrm(vpfx, c)?;
            let imm = c.read_u8()?;
            Ok(X86Instr::VexBlendImm {
                w,
                op: VexBlendImmOp::Vpblendd,
                dst: m.xmm_reg(vpfx),
                src1: vex.vvvv_xmm(),
                src2: m.xmm_rm(vpfx),
                imm,
            })
        }
        (3, 1, 0x0E) => {
            let m = decode_modrm(vpfx, c)?;
            let imm = c.read_u8()?;
            Ok(X86Instr::VexBlendImm {
                w,
                op: VexBlendImmOp::Vpblendw,
                dst: m.xmm_reg(vpfx),
                src1: vex.vvvv_xmm(),
                src2: m.xmm_rm(vpfx),
                imm,
            })
        }

        _ => bail!(
            "unsupported VEX instruction (m={}, pp={}, L={}, W={}, op=0x{:02x}) at 0x{:x}",
            vex.mmmmm,
            vex.pp,
            vex.l as u8,
            vex.w as u8,
            op,
            off
        ),
    }
}

/// Decode one x86-64 instruction (`1..=15` bytes) starting at `bytes[0]` with byte offset `off`.
pub fn decode_x86_insn(bytes: &[u8], off: u64) -> Result<DecodedX86Insn> {
    if bytes.is_empty() {
        bail!("empty x86-64 instruction buffer at 0x{:x}", off);
    }
    let mut c = Cursor::new(bytes);
    let pfx = parse_prefixes(&mut c);
    if pfx.ambiguous_seg {
        bail!("ambiguous x86-64 segment prefix sequence at 0x{:x}", off);
    }
    let op = c.read_u8()?;
    let sz = pfx.gp_op_size();

    let instr = if op == 0x0F {
        decode_0f(pfx, &mut c)?
    } else if op == 0xC4 || op == 0xC5 {
        decode_vex(pfx, op == 0xC4, &mut c, off)?
    } else if op < 0x40 && (op % 8) < 6 {
        let alu_op = AluOp::from_bits3(op >> 3);
        match op % 8 {
            0 => {
                let m = decode_modrm(pfx, &mut c)?;
                mk_alu(
                    pfx,
                    alu_op,
                    OpSize::B8,
                    m.rm_op(pfx, true),
                    Operand::Rm(RmOperand::Reg8(m.reg8(pfx))),
                )?
            }
            1 => {
                let m = decode_modrm(pfx, &mut c)?;
                mk_alu(
                    pfx,
                    alu_op,
                    sz,
                    m.rm_op(pfx, false),
                    Operand::Rm(RmOperand::Reg64(m.reg64(pfx))),
                )?
            }
            2 => {
                if pfx.has_lock {
                    bail!("illegal LOCK prefix on 0x{:02x} at 0x{:x}", op, off);
                }
                let m = decode_modrm(pfx, &mut c)?;
                X86Instr::Alu {
                    op: alu_op,
                    sz: OpSize::B8,
                    dst: RmOperand::Reg8(m.reg8(pfx)),
                    src: Operand::Rm(m.rm_op(pfx, true)),
                }
            }
            3 => {
                if pfx.has_lock {
                    bail!("illegal LOCK prefix on 0x{:02x} at 0x{:x}", op, off);
                }
                let m = decode_modrm(pfx, &mut c)?;
                X86Instr::Alu {
                    op: alu_op,
                    sz,
                    dst: RmOperand::Reg64(m.reg64(pfx)),
                    src: Operand::Rm(m.rm_op(pfx, false)),
                }
            }
            4 => {
                if pfx.has_lock {
                    bail!("illegal LOCK prefix on 0x{:02x} at 0x{:x}", op, off);
                }
                let imm = c.read_gp_imm(OpSize::B8)?;
                X86Instr::Alu {
                    op: alu_op,
                    sz: OpSize::B8,
                    dst: RmOperand::Reg8(Reg8::Low(Reg64::Rax)),
                    src: Operand::Imm(imm),
                }
            }
            _ => {
                if pfx.has_lock {
                    bail!("illegal LOCK prefix on 0x{:02x} at 0x{:x}", op, off);
                }
                let imm = c.read_gp_imm(sz)?;
                X86Instr::Alu {
                    op: alu_op,
                    sz,
                    dst: RmOperand::Reg64(Reg64::Rax),
                    src: Operand::Imm(imm),
                }
            }
        }
    } else if matches!(op, 0x80 | 0x81 | 0x83) {
        let is_byte = op == 0x80;
        let op_sz = if is_byte { OpSize::B8 } else { sz };
        let m = decode_modrm(pfx, &mut c)?;
        let alu_op = AluOp::from_bits3(m.reg_bits);
        let imm = if op == 0x83 {
            c.read_i8_as_i64()? as u64
        } else {
            c.read_gp_imm(op_sz)?
        };
        mk_alu(pfx, alu_op, op_sz, m.rm_op(pfx, is_byte), Operand::Imm(imm))?
    } else if matches!(op, 0x86 | 0x87) {
        let is_byte = op == 0x86;
        let op_sz = if is_byte { OpSize::B8 } else { sz };
        let m = decode_modrm(pfx, &mut c)?;
        let r_op = if is_byte {
            RmOperand::Reg8(m.reg8(pfx))
        } else {
            RmOperand::Reg64(m.reg64(pfx))
        };
        match m.mem {
            Some(addr) => X86Instr::XchgMem {
                sz: op_sz,
                addr,
                reg: r_op,
            },
            None => {
                if pfx.has_lock {
                    bail!("illegal LOCK prefix on register XCHG at 0x{:x}", off);
                }
                X86Instr::Xchg {
                    sz: op_sz,
                    dst: m.rm_op(pfx, is_byte),
                    src: r_op,
                }
            }
        }
    } else if matches!(op, 0xF6 | 0xF7) {
        let is_byte = op == 0xF6;
        let op_sz = if is_byte { OpSize::B8 } else { sz };
        let m = decode_modrm(pfx, &mut c)?;
        let rm = m.rm_op(pfx, is_byte);
        match m.reg_bits {
            0 | 1 => {
                if pfx.has_lock {
                    bail!("illegal LOCK prefix on TEST at 0x{:x}", off);
                }
                let imm = c.read_gp_imm(op_sz)?;
                X86Instr::Test {
                    sz: op_sz,
                    lhs: rm,
                    rhs: Operand::Imm(imm),
                }
            }
            2 => mk_unary(pfx, UnaryOp::Not, op_sz, rm)?,
            3 => mk_unary(pfx, UnaryOp::Neg, op_sz, rm)?,
            4 => {
                if pfx.has_lock {
                    bail!("illegal LOCK prefix on MUL at 0x{:x}", off);
                }
                X86Instr::MulDiv {
                    op: MulDivOp::Mul,
                    sz: op_sz,
                    src: rm,
                }
            }
            5 => {
                if pfx.has_lock {
                    bail!("illegal LOCK prefix on IMUL at 0x{:x}", off);
                }
                X86Instr::MulDiv {
                    op: MulDivOp::Imul1,
                    sz: op_sz,
                    src: rm,
                }
            }
            6 => {
                if pfx.has_lock {
                    bail!("illegal LOCK prefix on DIV at 0x{:x}", off);
                }
                X86Instr::MulDiv {
                    op: MulDivOp::Div,
                    sz: op_sz,
                    src: rm,
                }
            }
            _ => {
                if pfx.has_lock {
                    bail!("illegal LOCK prefix on IDIV at 0x{:x}", off);
                }
                X86Instr::MulDiv {
                    op: MulDivOp::Idiv,
                    sz: op_sz,
                    src: rm,
                }
            }
        }
    } else if op == 0xFE {
        let m = decode_modrm(pfx, &mut c)?;
        let rm = m.rm_op(pfx, true);
        match m.reg_bits {
            0 => mk_unary(pfx, UnaryOp::Inc, OpSize::B8, rm)?,
            1 => mk_unary(pfx, UnaryOp::Dec, OpSize::B8, rm)?,
            _ => bail!("unsupported FE /{} at 0x{:x}", m.reg_bits, off),
        }
    } else if op == 0xFF {
        let m = decode_modrm(pfx, &mut c)?;
        match m.reg_bits {
            0 => mk_unary(pfx, UnaryOp::Inc, sz, m.rm_op(pfx, false))?,
            1 => mk_unary(pfx, UnaryOp::Dec, sz, m.rm_op(pfx, false))?,
            2 => {
                if pfx.has_lock || pfx.has_66 {
                    bail!("illegal prefix on CALL r/m at 0x{:x}", off);
                }
                X86Instr::CallInd {
                    target: m.rm_op(pfx, false),
                }
            }
            4 => {
                if pfx.has_lock || pfx.has_66 {
                    bail!("illegal prefix on JMP r/m at 0x{:x}", off);
                }
                X86Instr::JmpInd {
                    target: m.rm_op(pfx, false),
                }
            }
            6 => {
                if pfx.has_lock {
                    bail!("illegal LOCK prefix on PUSH r/m at 0x{:x}", off);
                }
                X86Instr::Push {
                    sz: pfx.stack_op_size(),
                    src: Operand::Rm(m.rm_op(pfx, false)),
                }
            }
            _ => bail!("unsupported FF /{} at 0x{:x}", m.reg_bits, off),
        }
    } else if pfx.has_lock {
        bail!("unsupported LOCK prefix on opcode 0x{:02x} at 0x{:x}", op, off);
    } else {
        match op {
            0x50..=0x57 => X86Instr::Push {
                sz: pfx.stack_op_size(),
                src: Operand::Rm(RmOperand::Reg64(Reg64::from_rex_bits(
                    pfx.rex_b(),
                    op & 0x07,
                ))),
            },
            0x58..=0x5F => X86Instr::Pop {
                sz: pfx.stack_op_size(),
                dst: RmOperand::Reg64(Reg64::from_rex_bits(pfx.rex_b(), op & 0x07)),
            },
            0x63 => {
                let m = decode_modrm(pfx, &mut c)?;
                let src_sz = if sz == OpSize::W16 {
                    OpSize::W16
                } else {
                    OpSize::D32
                };
                X86Instr::Movsx {
                    dst_sz: sz,
                    src_sz,
                    dst: m.reg64(pfx),
                    src: m.rm_op(pfx, false),
                }
            }
            0x68 => {
                let push_sz = pfx.stack_op_size();
                let imm = if push_sz == OpSize::W16 {
                    c.read_i16_as_i64()? as u64
                } else {
                    c.read_i32_as_i64()? as u64
                };
                X86Instr::Push {
                    sz: push_sz,
                    src: Operand::Imm(imm),
                }
            }
            0x69 => {
                let m = decode_modrm(pfx, &mut c)?;
                let imm = c.read_gp_imm(sz)? as i64;
                X86Instr::Imul3 {
                    sz,
                    dst: m.reg64(pfx),
                    src: m.rm_op(pfx, false),
                    imm,
                }
            }
            0x6A => {
                let imm = c.read_i8_as_i64()? as u64;
                X86Instr::Push {
                    sz: pfx.stack_op_size(),
                    src: Operand::Imm(imm),
                }
            }
            0x6B => {
                let m = decode_modrm(pfx, &mut c)?;
                let imm = c.read_i8_as_i64()?;
                X86Instr::Imul3 {
                    sz,
                    dst: m.reg64(pfx),
                    src: m.rm_op(pfx, false),
                    imm,
                }
            }
            0x70..=0x7F => {
                if pfx.has_66 {
                    bail!("unsupported 66-prefixed Jcc rel8 at 0x{:x}", off);
                }
                let cc = CondCode::from_bits4(op);
                let disp = c.read_i8_as_i64()?;
                X86Instr::JccRel { cc, disp }
            }
            0x84 => {
                let m = decode_modrm(pfx, &mut c)?;
                X86Instr::Test {
                    sz: OpSize::B8,
                    lhs: m.rm_op(pfx, true),
                    rhs: Operand::Rm(RmOperand::Reg8(m.reg8(pfx))),
                }
            }
            0x85 => {
                let m = decode_modrm(pfx, &mut c)?;
                X86Instr::Test {
                    sz,
                    lhs: m.rm_op(pfx, false),
                    rhs: Operand::Rm(RmOperand::Reg64(m.reg64(pfx))),
                }
            }
            0x88 => {
                let m = decode_modrm(pfx, &mut c)?;
                X86Instr::Mov {
                    sz: OpSize::B8,
                    dst: m.rm_op(pfx, true),
                    src: Operand::Rm(RmOperand::Reg8(m.reg8(pfx))),
                }
            }
            0x89 => {
                let m = decode_modrm(pfx, &mut c)?;
                X86Instr::Mov {
                    sz,
                    dst: m.rm_op(pfx, false),
                    src: Operand::Rm(RmOperand::Reg64(m.reg64(pfx))),
                }
            }
            0x8A => {
                let m = decode_modrm(pfx, &mut c)?;
                X86Instr::Mov {
                    sz: OpSize::B8,
                    dst: RmOperand::Reg8(m.reg8(pfx)),
                    src: Operand::Rm(m.rm_op(pfx, true)),
                }
            }
            0x8B => {
                let m = decode_modrm(pfx, &mut c)?;
                X86Instr::Mov {
                    sz,
                    dst: RmOperand::Reg64(m.reg64(pfx)),
                    src: Operand::Rm(m.rm_op(pfx, false)),
                }
            }
            0x8D => {
                let m = decode_modrm(pfx, &mut c)?;
                let Some(addr) = m.mem else {
                    bail!("illegal LEA with register source at 0x{:x}", off);
                };
                X86Instr::Lea {
                    sz,
                    dst: m.reg64(pfx),
                    addr,
                }
            }
            0x8F => {
                let m = decode_modrm(pfx, &mut c)?;
                if m.reg_bits != 0 {
                    bail!("unsupported 8F /{} at 0x{:x}", m.reg_bits, off);
                }
                X86Instr::Pop {
                    sz: pfx.stack_op_size(),
                    dst: m.rm_op(pfx, false),
                }
            }
            0x90 => {
                if !pfx.rex_b() {
                    X86Instr::Nop // NOP or PAUSE (F3 90)
                } else {
                    X86Instr::Xchg {
                        sz,
                        dst: RmOperand::Reg64(Reg64::Rax),
                        src: RmOperand::Reg64(Reg64::R8),
                    }
                }
            }
            0x91..=0x97 => {
                let r = Reg64::from_rex_bits(pfx.rex_b(), op & 0x07);
                X86Instr::Xchg {
                    sz,
                    dst: RmOperand::Reg64(Reg64::Rax),
                    src: RmOperand::Reg64(r),
                }
            }
            0x98 => {
                let s_op = match sz {
                    OpSize::W16 => SignExtOp::Cbw,
                    OpSize::D32 => SignExtOp::Cwde,
                    _ => SignExtOp::Cdqe,
                };
                X86Instr::SignExt(s_op)
            }
            0x99 => {
                let s_op = match sz {
                    OpSize::W16 => SignExtOp::Cwd,
                    OpSize::D32 => SignExtOp::Cdq,
                    _ => SignExtOp::Cqo,
                };
                X86Instr::SignExt(s_op)
            }
            0xA0..=0xA3 => {
                let disp = if pfx.has_67 {
                    c.read_u32()? as u64 as i64
                } else {
                    c.read_u64()? as i64
                };
                let addr = MemAddr {
                    seg: pfx.seg,
                    base: None,
                    index: None,
                    disp,
                    rip_rel: false,
                    addr32: pfx.has_67,
                };
                match op {
                    0xA0 => X86Instr::Mov {
                        sz: OpSize::B8,
                        dst: RmOperand::Reg8(Reg8::Low(Reg64::Rax)),
                        src: Operand::Rm(RmOperand::Mem(addr)),
                    },
                    0xA1 => X86Instr::Mov {
                        sz,
                        dst: RmOperand::Reg64(Reg64::Rax),
                        src: Operand::Rm(RmOperand::Mem(addr)),
                    },
                    0xA2 => X86Instr::Mov {
                        sz: OpSize::B8,
                        dst: RmOperand::Mem(addr),
                        src: Operand::Rm(RmOperand::Reg8(Reg8::Low(Reg64::Rax))),
                    },
                    _ => X86Instr::Mov {
                        sz,
                        dst: RmOperand::Mem(addr),
                        src: Operand::Rm(RmOperand::Reg64(Reg64::Rax)),
                    },
                }
            }
            0xA4 | 0xA5 => {
                if pfx.has_67 || pfx.seg != SegReg::None {
                    bail!("unsupported prefix on MOVS at 0x{:x}", off);
                }
                X86Instr::Movs {
                    sz: if op == 0xA4 { OpSize::B8 } else { sz },
                    rep: pfx.rep,
                }
            }
            0xA6 | 0xA7 => {
                if pfx.has_67 || pfx.seg != SegReg::None {
                    bail!("unsupported prefix on CMPS at 0x{:x}", off);
                }
                X86Instr::Cmps {
                    sz: if op == 0xA6 { OpSize::B8 } else { sz },
                    rep: pfx.rep,
                }
            }
            0xA8 => {
                let imm = c.read_gp_imm(OpSize::B8)?;
                X86Instr::Test {
                    sz: OpSize::B8,
                    lhs: RmOperand::Reg8(Reg8::Low(Reg64::Rax)),
                    rhs: Operand::Imm(imm),
                }
            }
            0xA9 => {
                let imm = c.read_gp_imm(sz)?;
                X86Instr::Test {
                    sz,
                    lhs: RmOperand::Reg64(Reg64::Rax),
                    rhs: Operand::Imm(imm),
                }
            }
            0xAA | 0xAB => {
                if pfx.has_67 || pfx.seg != SegReg::None {
                    bail!("unsupported prefix on STOS at 0x{:x}", off);
                }
                X86Instr::Stos {
                    sz: if op == 0xAA { OpSize::B8 } else { sz },
                    rep: pfx.rep,
                }
            }
            0xAE | 0xAF => {
                if pfx.has_67 || pfx.seg != SegReg::None {
                    bail!("unsupported prefix on SCAS at 0x{:x}", off);
                }
                X86Instr::Scas {
                    sz: if op == 0xAE { OpSize::B8 } else { sz },
                    rep: pfx.rep,
                }
            }
            0xB0..=0xB7 => {
                let r = Reg8::from_bits(pfx.has_rex(), pfx.rex_b(), op & 0x07);
                let imm = c.read_u8()? as u64;
                X86Instr::Mov {
                    sz: OpSize::B8,
                    dst: RmOperand::Reg8(r),
                    src: Operand::Imm(imm),
                }
            }
            0xB8..=0xBF => {
                let r = Reg64::from_rex_bits(pfx.rex_b(), op & 0x07);
                if pfx.rex_w() {
                    let imm = c.read_u64()?;
                    X86Instr::Movabs { dst: r, imm }
                } else if pfx.has_66 {
                    let imm = c.read_u16()? as u64;
                    X86Instr::Mov {
                        sz: OpSize::W16,
                        dst: RmOperand::Reg64(r),
                        src: Operand::Imm(imm),
                    }
                } else {
                    let imm = c.read_u32()? as u64;
                    X86Instr::Mov {
                        sz: OpSize::D32,
                        dst: RmOperand::Reg64(r),
                        src: Operand::Imm(imm),
                    }
                }
            }
            0xC0 | 0xC1 => {
                let is_byte = op == 0xC0;
                let op_sz = if is_byte { OpSize::B8 } else { sz };
                let m = decode_modrm(pfx, &mut c)?;
                let Some(s_op) = ShiftOp::from_bits3(m.reg_bits) else {
                    bail!("invalid shift opcode /{} at 0x{:x}", m.reg_bits, off);
                };
                let imm = c.read_u8()?;
                X86Instr::Shift {
                    op: s_op,
                    sz: op_sz,
                    dst: m.rm_op(pfx, is_byte),
                    cnt: ShiftCount::Imm(imm),
                }
            }
            0xC2 => {
                if pfx.has_66 {
                    bail!("unsupported 66-prefixed RET imm16 at 0x{:x}", off);
                }
                let imm16 = c.read_u16()?;
                X86Instr::Ret { imm16 }
            }
            0xC3 => {
                if pfx.has_66 {
                    bail!("unsupported 66-prefixed RET at 0x{:x}", off);
                }
                X86Instr::Ret { imm16: 0 }
            }
            0xC6 => {
                let m = decode_modrm(pfx, &mut c)?;
                if m.reg_bits != 0 {
                    bail!("unsupported C6 /{} at 0x{:x}", m.reg_bits, off);
                }
                let imm = c.read_gp_imm(OpSize::B8)?;
                X86Instr::Mov {
                    sz: OpSize::B8,
                    dst: m.rm_op(pfx, true),
                    src: Operand::Imm(imm),
                }
            }
            0xC7 => {
                let m = decode_modrm(pfx, &mut c)?;
                if m.reg_bits != 0 {
                    bail!("unsupported C7 /{} at 0x{:x}", m.reg_bits, off);
                }
                let imm = c.read_gp_imm(sz)?;
                X86Instr::Mov {
                    sz,
                    dst: m.rm_op(pfx, false),
                    src: Operand::Imm(imm),
                }
            }
            0xCC | 0xF4 => X86Instr::Trap,
            0xD0 | 0xD1 => {
                let is_byte = op == 0xD0;
                let op_sz = if is_byte { OpSize::B8 } else { sz };
                let m = decode_modrm(pfx, &mut c)?;
                let Some(s_op) = ShiftOp::from_bits3(m.reg_bits) else {
                    bail!("invalid shift opcode /{} at 0x{:x}", m.reg_bits, off);
                };
                X86Instr::Shift {
                    op: s_op,
                    sz: op_sz,
                    dst: m.rm_op(pfx, is_byte),
                    cnt: ShiftCount::One,
                }
            }
            0xD2 | 0xD3 => {
                let is_byte = op == 0xD2;
                let op_sz = if is_byte { OpSize::B8 } else { sz };
                let m = decode_modrm(pfx, &mut c)?;
                let Some(s_op) = ShiftOp::from_bits3(m.reg_bits) else {
                    bail!("invalid shift opcode /{} at 0x{:x}", m.reg_bits, off);
                };
                X86Instr::Shift {
                    op: s_op,
                    sz: op_sz,
                    dst: m.rm_op(pfx, is_byte),
                    cnt: ShiftCount::Cl,
                }
            }
            0xE8 => {
                if pfx.has_66 {
                    bail!("unsupported 66-prefixed CALL rel32 at 0x{:x}", off);
                }
                let disp = c.read_i32_as_i64()?;
                X86Instr::CallRel { disp }
            }
            0xE9 => {
                if pfx.has_66 {
                    bail!("unsupported 66-prefixed JMP rel32 at 0x{:x}", off);
                }
                let disp = c.read_i32_as_i64()?;
                X86Instr::JmpRel { disp }
            }
            0xEB => {
                if pfx.has_66 {
                    bail!("unsupported 66-prefixed JMP rel8 at 0x{:x}", off);
                }
                let disp = c.read_i8_as_i64()?;
                X86Instr::JmpRel { disp }
            }
            0xFC => X86Instr::Cld,
            0xFD => X86Instr::Std,
            _ => bail!("unsupported x86-64 opcode 0x{:02x} at 0x{:x}", op, off),
        }
    };

    Ok(DecodedX86Insn {
        off,
        len: c.pos as u8,
        bytes: bytes[..c.pos].to_vec(),
        instr,
    })
}

/// Linearly decode all instructions in `bytes` starting at byte offset `0`.
pub fn decode_x86_stream(bytes: &[u8]) -> Result<Vec<DecodedX86Insn>> {
    let mut out = Vec::new();
    let mut off = 0usize;
    while off < bytes.len() {
        let insn = decode_x86_insn(&bytes[off..], off as u64)?;
        let len = insn.len as usize;
        if len == 0 {
            bail!("zero-length x86-64 decode at 0x{:x}", off);
        }
        off += len;
        out.push(insn);
    }
    Ok(out)
}
