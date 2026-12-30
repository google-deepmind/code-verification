// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Relocation prefix parsers and SIMD/RMW mapping helpers mirroring
//! `ProofLib/X86/Lowering/{CertReloc,CertSimd,CertMemAlu}.lean` 1-to-1.

use crate::decode::{
    AluOp, MemAddr, OpSize, Reg64, Reg8, Scale, SegReg, SseBitwiseOp, SseElemSize, SsePackedIntOp,
    SseShiftOp, SseShuffleOp, VexBlendImmOp, VexBroadcastOp, VexMoveKind, VexPermOp, VexWidth,
    XmmReg,
};

/// Mirror of `ProofLib.X86.Lowering.Disp32ExtOp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Disp32ExtOp {
    MovStore64,
    MovStore32,
    MovStore16,
    MovStore8,
    Mov8,
    Mov16,
    SseMovdquLoad,
    SseMovdquStore,
    SseMovdqaLoad,
    SseMovdqaStore,
    SseMovapsStore,
    SseMovupsStore,
    SseMovqLoad,
    SseBitwiseMem(SseBitwiseOp),
    SsePackedIntMem(SsePackedIntOp),
    VexMoveLoad(VexWidth, VexMoveKind),
    VexMoveStore(VexWidth, VexMoveKind),
    VexBitwiseMem(VexWidth, SseBitwiseOp),
    VexPackedIntMem(VexWidth, SsePackedIntOp),
    VexBlendImmMem(VexWidth, VexBlendImmOp, u8),
    VexBroadcastMem(VexWidth, VexBroadcastOp),
    VexPermMem(VexPermOp, u8),
    VexTestMem(VexWidth),
    AluRegMem(AluOp, OpSize),
    AluMemReg(AluOp, OpSize, bool),
    CmpxchgMem(OpSize, bool),
    MovMemImm(OpSize, u64),
    AluMemImm(AluOp, OpSize, u64, bool),
}

/// Mirror of `ProofLib.X86.Lowering.Disp32ExtInfo`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Disp32ExtInfo {
    pub op: Disp32ExtOp,
    pub reg_gpr: Reg64,
    pub reg_xmm: XmmReg,
    pub src1_xmm: XmmReg,
    pub base: Option<Reg64>,
    pub index: Option<(Reg64, Scale)>,
    pub rip_rel: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RepPfx {
    None,
    Repz,
    Repnz,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SsePfx {
    None,
    P66,
    PF3,
    PF2,
}

#[derive(Debug, Clone, Copy)]
struct ParsedPrefixes {
    has_lock: bool,
    has_66: bool,
    has_67: bool,
    seg: SegReg,
    ambiguous_seg: bool,
    rep: RepPfx,
    rex: Option<u8>,
}

impl ParsedPrefixes {
    fn has_rex(&self) -> bool {
        self.rex.is_some()
    }
    fn rex_w(&self) -> bool {
        self.rex.is_some_and(|r| (r & 0x08) != 0)
    }
    fn rex_r(&self) -> bool {
        self.rex.is_some_and(|r| (r & 0x04) != 0)
    }
    fn rex_x(&self) -> bool {
        self.rex.is_some_and(|r| (r & 0x02) != 0)
    }
    fn rex_b(&self) -> bool {
        self.rex.is_some_and(|r| (r & 0x01) != 0)
    }
    fn gp_op_size(&self) -> OpSize {
        if self.rex_w() {
            OpSize::Q64
        } else if self.has_66 {
            OpSize::W16
        } else {
            OpSize::D32
        }
    }
    fn sse_pfx(&self) -> SsePfx {
        match self.rep {
            RepPfx::Repz => SsePfx::PF3,
            RepPfx::Repnz => SsePfx::PF2,
            RepPfx::None => {
                if self.has_66 {
                    SsePfx::P66
                } else {
                    SsePfx::None
                }
            }
        }
    }
}

fn parse_prefixes(bytes: &[u8]) -> (ParsedPrefixes, &[u8]) {
    let mut p = ParsedPrefixes {
        has_lock: false,
        has_66: false,
        has_67: false,
        seg: SegReg::None,
        ambiguous_seg: false,
        rep: RepPfx::None,
        rex: None,
    };
    let mut pos = 0usize;
    while pos < bytes.len() && pos < 15 {
        let b = bytes[pos];
        match b {
            0xF0 => p.has_lock = true,
            0xF2 => p.rep = RepPfx::Repnz,
            0xF3 => p.rep = RepPfx::Repz,
            0x66 => p.has_66 = true,
            0x67 => p.has_67 = true,
            0x64 => {
                if p.seg != SegReg::None && p.seg != SegReg::Fs {
                    p.ambiguous_seg = true;
                }
                p.seg = SegReg::Fs;
            }
            0x65 => {
                if p.seg != SegReg::None && p.seg != SegReg::Gs {
                    p.ambiguous_seg = true;
                }
                p.seg = SegReg::Gs;
            }
            0x2E | 0x3E | 0x26 | 0x36 => {}
            0x40..=0x4F => {
                p.rex = Some(b);
                pos += 1;
                break;
            }
            _ => break,
        }
        pos += 1;
    }
    (p, &bytes[pos..])
}

fn alu_op_of_bits3(bits3: u8) -> AluOp {
    match bits3 & 0x07 {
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

fn read_s8_as_64(suf: &[u8]) -> Option<u64> {
    if suf.len() == 1 {
        Some((suf[0] as i8) as i64 as u64)
    } else {
        None
    }
}

fn read_gp_imm(sz: OpSize, suf: &[u8]) -> Option<u64> {
    match sz {
        OpSize::B8 => (suf.len() == 1).then(|| suf[0] as u64),
        OpSize::W16 => {
            (suf.len() == 2).then(|| u16::from_le_bytes([suf[0], suf[1]]) as u64)
        }
        OpSize::D32 | OpSize::Q64 => (suf.len() == 4)
            .then(|| i32::from_le_bytes([suf[0], suf[1], suf[2], suf[3]]) as i64 as u64),
    }
}

type ModrmSibTuple = (u8, Option<Reg64>, Option<(Reg64, Scale)>);

fn parse_disp32_modrm_sib_rel(
    rex_x: bool,
    rex_b: bool,
    is_rip_rel: bool,
    tail: &[u8],
) -> Option<ModrmSibTuple> {
    match tail {
        [modrm] => {
            let mod_bits = (modrm >> 6) & 0x03;
            let reg_bits = (modrm >> 3) & 0x07;
            let rm_bits = modrm & 0x07;
            if is_rip_rel {
                if mod_bits == 0 && rm_bits == 5 {
                    Some((reg_bits, None, None))
                } else {
                    None
                }
            } else if mod_bits == 2 && rm_bits != 4 {
                Some((reg_bits, Some(Reg64::from_rex_bits(rex_b, rm_bits)), None))
            } else {
                None
            }
        }
        [modrm, sib] => {
            if is_rip_rel {
                return None;
            }
            let mod_bits = (modrm >> 6) & 0x03;
            let reg_bits = (modrm >> 3) & 0x07;
            let rm_bits = modrm & 0x07;
            let scale = Scale::from_bits2((sib >> 6) & 0x03);
            let idx_bits = (sib >> 3) & 0x07;
            let base_bits = sib & 0x07;
            let idx = if idx_bits == 4 && !rex_x {
                None
            } else {
                Some((Reg64::from_rex_bits(rex_x, idx_bits), scale))
            };
            if rm_bits == 4 && mod_bits == 0 && base_bits == 5 {
                Some((reg_bits, None, idx))
            } else if rm_bits == 4 && mod_bits == 2 {
                Some((reg_bits, Some(Reg64::from_rex_bits(rex_b, base_bits)), idx))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Mirror of `ProofLib.X86.Lowering.parseDisp32Ext?`.
pub(crate) fn parse_disp32_ext(pfx: &[u8], suf: &[u8], is_rip_rel: bool) -> Option<Disp32ExtInfo> {
    let (p, rem) = parse_prefixes(pfx);
    if p.seg != SegReg::None || p.ambiguous_seg || p.has_67 || pfx.len() + 4 + suf.len() > 15 {
        return None;
    }
    let (&op, tail) = rem.split_first()?;
    if op == 0xC4 || op == 0xC5 {
        if p.has_lock || p.has_66 || p.rep != RepPfx::None || p.has_rex() {
            return None;
        }
        let (vex_r, vex_x, vex_b, mmmmm, vex_w, vvvv, vex_l, pp, after_vex) = if op == 0xC4 {
            let (&b1, t1) = tail.split_first()?;
            let (&b2, t2) = t1.split_first()?;
            (
                (b1 & 0x80) == 0,
                (b1 & 0x40) == 0,
                (b1 & 0x20) == 0,
                b1 & 0x1F,
                (b2 & 0x80) != 0,
                (!(b2 >> 3)) & 0x0F,
                (b2 & 0x04) != 0,
                b2 & 0x03,
                t2,
            )
        } else {
            let (&b1, t1) = tail.split_first()?;
            (
                (b1 & 0x80) == 0,
                false,
                false,
                1u8,
                false,
                (!(b1 >> 3)) & 0x0F,
                (b1 & 0x04) != 0,
                b1 & 0x03,
                t1,
            )
        };
        let (&vop, mod_tail) = after_vex.split_first()?;
        let (reg_bits, base, index) =
            parse_disp32_modrm_sib_rel(vex_x, vex_b, is_rip_rel, mod_tail)?;
        let w = if vex_l {
            VexWidth::W256
        } else {
            VexWidth::W128
        };
        let dst_xmm = XmmReg::from_rex_bits(vex_r, reg_bits);
        let src1_xmm = XmmReg(vvvv);
        let no_vvvv = vvvv == 0;
        let ext_op = match (mmmmm, pp, vop) {
            (1, 1, 0x6F) if no_vvvv && suf.is_empty() => {
                Disp32ExtOp::VexMoveLoad(w, VexMoveKind::Vmovdqa)
            }
            (1, 2, 0x6F) if no_vvvv && suf.is_empty() => {
                Disp32ExtOp::VexMoveLoad(w, VexMoveKind::Vmovdqu)
            }
            (1, 1, 0x7F) if no_vvvv && suf.is_empty() => {
                Disp32ExtOp::VexMoveStore(w, VexMoveKind::Vmovdqa)
            }
            (1, 2, 0x7F) if no_vvvv && suf.is_empty() => {
                Disp32ExtOp::VexMoveStore(w, VexMoveKind::Vmovdqu)
            }
            (1, 1, 0xDB) if suf.is_empty() => Disp32ExtOp::VexBitwiseMem(w, SseBitwiseOp::Pand),
            (1, 1, 0xDF) if suf.is_empty() => Disp32ExtOp::VexBitwiseMem(w, SseBitwiseOp::Pandn),
            (1, 1, 0xEB) if suf.is_empty() => Disp32ExtOp::VexBitwiseMem(w, SseBitwiseOp::Por),
            (1, 1, 0xEF) if suf.is_empty() => Disp32ExtOp::VexBitwiseMem(w, SseBitwiseOp::Pxor),
            (1, 1, _) if suf.is_empty() => {
                let pop = match vop {
                    0x60 => SsePackedIntOp::Punpckl(SseElemSize::B8),
                    0x61 => SsePackedIntOp::Punpckl(SseElemSize::W16),
                    0x62 => SsePackedIntOp::Punpckl(SseElemSize::D32),
                    0x64 => SsePackedIntOp::Pcmpgt(SseElemSize::B8),
                    0x65 => SsePackedIntOp::Pcmpgt(SseElemSize::W16),
                    0x66 => SsePackedIntOp::Pcmpgt(SseElemSize::D32),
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
                    0xF5 => SsePackedIntOp::Pmaddwd,
                    0xF8 => SsePackedIntOp::Psub(SseElemSize::B8),
                    0xF9 => SsePackedIntOp::Psub(SseElemSize::W16),
                    0xFA => SsePackedIntOp::Psub(SseElemSize::D32),
                    0xFB => SsePackedIntOp::Psub(SseElemSize::Q64),
                    0xFC => SsePackedIntOp::Padd(SseElemSize::B8),
                    0xFD => SsePackedIntOp::Padd(SseElemSize::W16),
                    0xFE => SsePackedIntOp::Padd(SseElemSize::D32),
                    _ => return None,
                };
                Disp32ExtOp::VexPackedIntMem(w, pop)
            }
            (2, 1, 0x00) if suf.is_empty() => {
                Disp32ExtOp::VexPackedIntMem(w, SsePackedIntOp::Pshufb)
            }
            (2, 1, 0x04) if suf.is_empty() => {
                Disp32ExtOp::VexPackedIntMem(w, SsePackedIntOp::Pmaddubsw)
            }
            (2, 1, 0x17) if no_vvvv && suf.is_empty() => Disp32ExtOp::VexTestMem(w),
            (2, 1, 0x36) if vex_l && !vex_w && suf.is_empty() => {
                Disp32ExtOp::VexPermMem(VexPermOp::Vpermd, 0)
            }
            (2, 1, 0x58) if no_vvvv && !vex_w && suf.is_empty() => {
                Disp32ExtOp::VexBroadcastMem(w, VexBroadcastOp::Vpbroadcastd)
            }
            (2, 1, 0x78) if no_vvvv && !vex_w && suf.is_empty() => {
                Disp32ExtOp::VexBroadcastMem(w, VexBroadcastOp::Vpbroadcastb)
            }
            (2, 1, 0x79) if no_vvvv && !vex_w && suf.is_empty() => {
                Disp32ExtOp::VexBroadcastMem(w, VexBroadcastOp::Vpbroadcastw)
            }
            (3, 1, 0x00) if vex_l && vex_w && no_vvvv && suf.len() == 1 => {
                Disp32ExtOp::VexPermMem(VexPermOp::Vpermq, suf[0])
            }
            (3, 1, 0x02) if !vex_w && suf.len() == 1 => {
                Disp32ExtOp::VexBlendImmMem(w, VexBlendImmOp::Vpblendd, suf[0])
            }
            (3, 1, 0x0E) if suf.len() == 1 => {
                Disp32ExtOp::VexBlendImmMem(w, VexBlendImmOp::Vpblendw, suf[0])
            }
            _ => return None,
        };
        return Some(Disp32ExtInfo {
            op: ext_op,
            reg_gpr: Reg64::Rax,
            reg_xmm: dst_xmm,
            src1_xmm,
            base,
            index,
            rip_rel: is_rip_rel,
        });
    }
    if op == 0x0F {
        if !suf.is_empty() {
            return None;
        }
        let (&op2, mod_tail) = tail.split_first()?;
        if op2 == 0x38 {
            if p.has_lock || p.sse_pfx() != SsePfx::P66 {
                return None;
            }
            let (&op3, m_tail) = mod_tail.split_first()?;
            let (reg_bits, base, index) =
                parse_disp32_modrm_sib_rel(p.rex_x(), p.rex_b(), is_rip_rel, m_tail)?;
            let pop = match op3 {
                0x00 => SsePackedIntOp::Pshufb,
                0x04 => SsePackedIntOp::Pmaddubsw,
                _ => return None,
            };
            return Some(Disp32ExtInfo {
                op: Disp32ExtOp::SsePackedIntMem(pop),
                reg_gpr: Reg64::Rax,
                reg_xmm: XmmReg::from_rex_bits(p.rex_r(), reg_bits),
                src1_xmm: XmmReg(0),
                base,
                index,
                rip_rel: is_rip_rel,
            });
        }
        let (reg_bits, base, index) =
            parse_disp32_modrm_sib_rel(p.rex_x(), p.rex_b(), is_rip_rel, mod_tail)?;
        if op2 == 0xB0 || op2 == 0xB1 {
            let is_byte = op2 == 0xB0;
            let r8 = Reg8::from_bits(p.has_rex(), p.rex_r(), reg_bits);
            let r64 = Reg64::from_rex_bits(p.rex_r(), reg_bits);
            if (is_byte && r8.bit_offset() != 0) || p.rep != RepPfx::None {
                return None;
            }
            let op_sz = if is_byte { OpSize::B8 } else { p.gp_op_size() };
            return Some(Disp32ExtInfo {
                op: Disp32ExtOp::CmpxchgMem(op_sz, p.has_lock),
                reg_gpr: if is_byte { r8.parent() } else { r64 },
                reg_xmm: XmmReg(0),
                src1_xmm: XmmReg(0),
                base,
                index,
                rip_rel: is_rip_rel,
            });
        }
        if p.has_lock {
            return None;
        }
        let x = XmmReg::from_rex_bits(p.rex_r(), reg_bits);
        let ext_op = match (op2, p.sse_pfx()) {
            (0x6F, SsePfx::PF3) => Disp32ExtOp::SseMovdquLoad,
            (0x7F, SsePfx::PF3) => Disp32ExtOp::SseMovdquStore,
            (0x6F, SsePfx::P66) => Disp32ExtOp::SseMovdqaLoad,
            (0x7F, SsePfx::P66) => Disp32ExtOp::SseMovdqaStore,
            (0x7E, SsePfx::PF3) => Disp32ExtOp::SseMovqLoad,
            (0x29, SsePfx::None | SsePfx::P66) => Disp32ExtOp::SseMovapsStore,
            (0x11, SsePfx::None | SsePfx::P66) => Disp32ExtOp::SseMovupsStore,
            (0xDB, SsePfx::P66) => Disp32ExtOp::SseBitwiseMem(SseBitwiseOp::Pand),
            (0xDF, SsePfx::P66) => Disp32ExtOp::SseBitwiseMem(SseBitwiseOp::Pandn),
            (0xEB, SsePfx::P66) => Disp32ExtOp::SseBitwiseMem(SseBitwiseOp::Por),
            (0xEF, SsePfx::P66) => Disp32ExtOp::SseBitwiseMem(SseBitwiseOp::Pxor),
            (0x60, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Punpckl(SseElemSize::B8)),
            (0x61, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Punpckl(SseElemSize::W16)),
            (0x62, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Punpckl(SseElemSize::D32)),
            (0x64, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Pcmpgt(SseElemSize::B8)),
            (0x65, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Pcmpgt(SseElemSize::W16)),
            (0x66, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Pcmpgt(SseElemSize::D32)),
            (0x68, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Punpckh(SseElemSize::B8)),
            (0x69, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Punpckh(SseElemSize::W16)),
            (0x6A, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Punpckh(SseElemSize::D32)),
            (0x6C, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Punpckl(SseElemSize::Q64)),
            (0x6D, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Punpckh(SseElemSize::Q64)),
            (0x74, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Pcmpeq(SseElemSize::B8)),
            (0x75, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Pcmpeq(SseElemSize::W16)),
            (0x76, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Pcmpeq(SseElemSize::D32)),
            (0xD4, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Padd(SseElemSize::Q64)),
            (0xD5, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Pmullw),
            (0xD8, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Psubusb),
            (0xDA, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Pminub),
            (0xDE, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Pmaxub),
            (0xE0, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Pavgb),
            (0xE4, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Pmulhuw),
            (0xF5, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Pmaddwd),
            (0xF8, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Psub(SseElemSize::B8)),
            (0xF9, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Psub(SseElemSize::W16)),
            (0xFA, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Psub(SseElemSize::D32)),
            (0xFB, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Psub(SseElemSize::Q64)),
            (0xFC, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Padd(SseElemSize::B8)),
            (0xFD, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Padd(SseElemSize::W16)),
            (0xFE, SsePfx::P66) => Disp32ExtOp::SsePackedIntMem(SsePackedIntOp::Padd(SseElemSize::D32)),
            _ => return None,
        };
        return Some(Disp32ExtInfo {
            op: ext_op,
            reg_gpr: Reg64::Rax,
            reg_xmm: x,
            src1_xmm: XmmReg(0),
            base,
            index,
            rip_rel: is_rip_rel,
        });
    }

    if p.rep != RepPfx::None {
        return None;
    }
    let (reg_bits, base, index) =
        parse_disp32_modrm_sib_rel(p.rex_x(), p.rex_b(), is_rip_rel, tail)?;
    let sz = p.gp_op_size();
    let r64 = Reg64::from_rex_bits(p.rex_r(), reg_bits);
    let r8 = Reg8::from_bits(p.has_rex(), p.rex_r(), reg_bits);
    let mk = |ext_op, reg_gpr| Disp32ExtInfo {
        op: ext_op,
        reg_gpr,
        reg_xmm: XmmReg(0),
        src1_xmm: XmmReg(0),
        base,
        index,
        rip_rel: is_rip_rel,
    };

    if op < 0x40 && (op % 8) < 4 {
        if !suf.is_empty() {
            return None;
        }
        let alu_op = alu_op_of_bits3((op >> 3) & 0x07);
        return match op % 8 {
            0 => {
                if r8.bit_offset() != 0 || (p.has_lock && alu_op == AluOp::Cmp) {
                    None
                } else {
                    Some(mk(
                        Disp32ExtOp::AluMemReg(alu_op, OpSize::B8, p.has_lock),
                        r8.parent(),
                    ))
                }
            }
            1 => {
                if p.has_lock && alu_op == AluOp::Cmp {
                    None
                } else {
                    Some(mk(Disp32ExtOp::AluMemReg(alu_op, sz, p.has_lock), r64))
                }
            }
            2 => {
                if p.has_lock || r8.bit_offset() != 0 || r8.parent() == Reg64::Rsp {
                    None
                } else {
                    Some(mk(Disp32ExtOp::AluRegMem(alu_op, OpSize::B8), r8.parent()))
                }
            }
            _ => {
                if p.has_lock || r64 == Reg64::Rsp {
                    None
                } else {
                    Some(mk(Disp32ExtOp::AluRegMem(alu_op, sz), r64))
                }
            }
        };
    }
    if op == 0x80 || op == 0x81 || op == 0x83 {
        let alu_op = alu_op_of_bits3(reg_bits);
        let op_sz = if op == 0x80 { OpSize::B8 } else { sz };
        if p.has_lock && alu_op == AluOp::Cmp {
            return None;
        }
        let imm = if op == 0x83 {
            read_s8_as_64(suf)?
        } else {
            read_gp_imm(op_sz, suf)?
        };
        return Some(mk(
            Disp32ExtOp::AluMemImm(alu_op, op_sz, imm, p.has_lock),
            Reg64::Rax,
        ));
    }
    if p.has_lock {
        return None;
    }
    if op == 0x88 && suf.is_empty() {
        if r8.bit_offset() != 0 {
            return None;
        }
        return Some(mk(Disp32ExtOp::MovStore8, r8.parent()));
    }
    if op == 0x89 && suf.is_empty() {
        let mop = match sz {
            OpSize::Q64 => Disp32ExtOp::MovStore64,
            OpSize::W16 => Disp32ExtOp::MovStore16,
            _ => Disp32ExtOp::MovStore32,
        };
        return Some(mk(mop, r64));
    }
    if op == 0x8A && suf.is_empty() {
        if r8.bit_offset() != 0 || r8.parent() == Reg64::Rsp {
            return None;
        }
        return Some(mk(Disp32ExtOp::Mov8, r8.parent()));
    }
    if op == 0x8B && suf.is_empty() && sz == OpSize::W16 {
        if r64 == Reg64::Rsp {
            return None;
        }
        return Some(mk(Disp32ExtOp::Mov16, r64));
    }
    if (op == 0xC6 || op == 0xC7) && reg_bits == 0 {
        let op_sz = if op == 0xC6 { OpSize::B8 } else { sz };
        let imm = read_gp_imm(op_sz, suf)?;
        return Some(mk(Disp32ExtOp::MovMemImm(op_sz, imm), Reg64::Rax));
    }
    None
}

/// Mirror of `ProofLib.X86.Lowering.parseAbs32sMovMemImm?`.
pub(crate) fn parse_abs32s_mov_mem_imm(pfx: &[u8]) -> Option<(OpSize, MemAddr)> {
    let (p, rem) = parse_prefixes(pfx);
    if p.has_lock
        || p.has_66
        || p.has_67
        || p.seg != SegReg::None
        || p.ambiguous_seg
        || p.rep != RepPfx::None
        || pfx.len() + 4 > 15
    {
        return None;
    }
    let (&0xC7, tail) = rem.split_first()? else {
        return None;
    };
    let (&modrm, rest) = tail.split_first()?;
    let mod_bits = (modrm >> 6) & 0x03;
    let reg_bits = (modrm >> 3) & 0x07;
    let rm_bits = modrm & 0x07;
    if reg_bits != 0 || mod_bits == 3 {
        return None;
    }
    let (base, index, disp_bytes) = if rm_bits == 4 {
        let (&sib, drest) = rest.split_first()?;
        let scale = Scale::from_bits2((sib >> 6) & 0x03);
        let idx_bits = (sib >> 3) & 0x07;
        let base_bits = sib & 0x07;
        let idx = if idx_bits == 4 && !p.rex_x() {
            None
        } else {
            Some((Reg64::from_rex_bits(p.rex_x(), idx_bits), scale))
        };
        if mod_bits == 0 && base_bits == 5 {
            (None, idx, drest)
        } else {
            (Some(Reg64::from_rex_bits(p.rex_b(), base_bits)), idx, drest)
        }
    } else if mod_bits == 0 && rm_bits == 5 {
        return None;
    } else {
        (Some(Reg64::from_rex_bits(p.rex_b(), rm_bits)), None, rest)
    };
    let disp = match (mod_bits, rm_bits, base) {
        (0, 4, None) => {
            if disp_bytes.len() != 4 {
                return None;
            }
            i32::from_le_bytes([disp_bytes[0], disp_bytes[1], disp_bytes[2], disp_bytes[3]]) as i64
        }
        (0, _, _) => {
            if !disp_bytes.is_empty() {
                return None;
            }
            0
        }
        (1, _, _) => {
            if disp_bytes.len() != 1 {
                return None;
            }
            (disp_bytes[0] as i8) as i64
        }
        (2, _, _) => {
            if disp_bytes.len() != 4 {
                return None;
            }
            i32::from_le_bytes([disp_bytes[0], disp_bytes[1], disp_bytes[2], disp_bytes[3]]) as i64
        }
        _ => return None,
    };
    let sz = if p.rex_w() { OpSize::Q64 } else { OpSize::D32 };
    Some((
        sz,
        MemAddr {
            seg: SegReg::None,
            base,
            index,
            disp,
            rip_rel: false,
            addr32: false,
        },
    ))
}

/// Mirror of `ProofLib.X86.Lowering.parseJmpIndTablePfx?`.
pub(crate) fn parse_jmp_ind_table_pfx(pfx: &[u8]) -> Option<Reg64> {
    let (p, rem) = parse_prefixes(pfx);
    if p.has_lock
        || p.has_66
        || p.has_67
        || p.seg != SegReg::None
        || p.ambiguous_seg
        || p.rep != RepPfx::None
        || pfx.len() + 4 > 15
    {
        return None;
    }
    match rem {
        [0xFF, 0x24, sib] => {
            let scale = (sib >> 6) & 0x03;
            let idx_bits = (sib >> 3) & 0x07;
            let base_bits = sib & 0x07;
            if scale == 3 && base_bits == 5 && !(idx_bits == 4 && !p.rex_x()) {
                let idx = Reg64::from_rex_bits(p.rex_x(), idx_bits);
                if idx == Reg64::Rsp { None } else { Some(idx) }
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Mirror of `ProofLib.X86.Lowering.parseCallIndDisp32?`.
pub(crate) fn parse_call_ind_disp32(
    pfx: &[u8],
    is_rip_rel: bool,
) -> Option<(Option<Reg64>, Option<(Reg64, Scale)>)> {
    let (p, rem) = parse_prefixes(pfx);
    if p.has_lock
        || p.has_66
        || p.has_67
        || p.seg != SegReg::None
        || p.ambiguous_seg
        || p.rep != RepPfx::None
        || pfx.len() + 4 > 15
    {
        return None;
    }
    let (&0xFF, tail) = rem.split_first()? else {
        return None;
    };
    let (reg_bits, base, index) =
        parse_disp32_modrm_sib_rel(p.rex_x(), p.rex_b(), is_rip_rel, tail)?;
    if reg_bits != 2 {
        return None;
    }
    Some((base, index))
}

/// Mirror of `ProofLib.X86.Lowering.aluOpToRmw?`.
pub(crate) fn alu_op_to_rmw_lean(op: AluOp) -> Option<&'static str> {
    match op {
        AluOp::Add => Some(".add"),
        AluOp::Sub => Some(".sub"),
        AluOp::And => Some(".and"),
        AluOp::Or => Some(".or"),
        AluOp::Xor => Some(".xor"),
        _ => None,
    }
}

/// Mirror of `ProofLib.X86.Lowering.sseBitRawIdV4`.
pub(crate) fn sse_bit_raw_name(op: SseBitwiseOp) -> &'static str {
    match op {
        SseBitwiseOp::Pand | SseBitwiseOp::Andps | SseBitwiseOp::Andpd => "rawSsePand",
        SseBitwiseOp::Por | SseBitwiseOp::Orps | SseBitwiseOp::Orpd => "rawSsePor",
        SseBitwiseOp::Pxor | SseBitwiseOp::Xorps | SseBitwiseOp::Xorpd => "rawPxor",
        SseBitwiseOp::Pandn | SseBitwiseOp::Andnps | SseBitwiseOp::Andnpd => "rawSsePandn",
    }
}

/// Mirror of `ProofLib.X86.Lowering.ssePackedRawIdV4?`.
pub(crate) fn sse_packed_raw_name(op: SsePackedIntOp) -> Option<&'static str> {
    match op {
        SsePackedIntOp::Pcmpeq(SseElemSize::B8) => Some("rawSsePcmpeqb"),
        SsePackedIntOp::Pcmpeq(SseElemSize::W16) => Some("rawSsePcmpeqw"),
        SsePackedIntOp::Pcmpeq(SseElemSize::D32) => Some("rawSsePcmpeqd"),
        SsePackedIntOp::Pcmpgt(SseElemSize::B8) => Some("rawSsePcmpgtb"),
        SsePackedIntOp::Pcmpgt(SseElemSize::W16) => Some("rawSsePcmpgtw"),
        SsePackedIntOp::Pcmpgt(SseElemSize::D32) => Some("rawSsePcmpgtd"),
        SsePackedIntOp::Padd(SseElemSize::B8) => Some("rawSsePaddb"),
        SsePackedIntOp::Padd(SseElemSize::W16) => Some("rawSsePaddw"),
        SsePackedIntOp::Padd(SseElemSize::D32) => Some("rawSsePaddd"),
        SsePackedIntOp::Padd(SseElemSize::Q64) => Some("rawSsePaddq"),
        SsePackedIntOp::Psub(SseElemSize::B8) => Some("rawSsePsubb"),
        SsePackedIntOp::Psub(SseElemSize::W16) => Some("rawSsePsubw"),
        SsePackedIntOp::Psub(SseElemSize::D32) => Some("rawSsePsubd"),
        SsePackedIntOp::Psub(SseElemSize::Q64) => Some("rawSsePsubq"),
        SsePackedIntOp::Pminub => Some("rawSsePminub"),
        SsePackedIntOp::Pmaxub => Some("rawSsePmaxub"),
        SsePackedIntOp::Pavgb => Some("rawSsePavgb"),
        SsePackedIntOp::Punpckl(SseElemSize::B8) => Some("rawSsePunpcklbw"),
        SsePackedIntOp::Punpckh(SseElemSize::B8) => Some("rawSsePunpckhbw"),
        SsePackedIntOp::Punpckl(SseElemSize::W16) => Some("rawSsePunpcklwd"),
        SsePackedIntOp::Punpckh(SseElemSize::W16) => Some("rawSsePunpckhwd"),
        SsePackedIntOp::Punpckl(SseElemSize::D32) => Some("rawSsePunpckldq"),
        SsePackedIntOp::Punpckh(SseElemSize::D32) => Some("rawSsePunpckhdq"),
        SsePackedIntOp::Punpckl(SseElemSize::Q64) => Some("rawSsePunpcklqdq"),
        SsePackedIntOp::Punpckh(SseElemSize::Q64) => Some("rawSsePunpckhqdq"),
        SsePackedIntOp::Pshufb => Some("rawSsePshufb"),
        SsePackedIntOp::Pmulhuw => Some("rawSsePmulhuw"),
        SsePackedIntOp::Pmullw => Some("rawSsePmullw"),
        SsePackedIntOp::Psubusb => Some("rawSsePsubusb"),
        SsePackedIntOp::Pmaddubsw => Some("rawSsePmaddubsw"),
        SsePackedIntOp::Pmaddwd => Some("rawSsePmaddwd"),
        _ => None,
    }
}

/// Lean `RawId` constant name for `VexBlendImmOp`.
pub(crate) fn vex_blend_raw_name(op: VexBlendImmOp) -> &'static str {
    match op {
        VexBlendImmOp::Vpblendw => "rawSsePblendw",
        VexBlendImmOp::Vpblendd => "rawSsePblendd",
    }
}

/// Lean `RawId` constant name for `VexBroadcastOp`.
pub(crate) fn vex_broadcast_raw_name(op: VexBroadcastOp) -> &'static str {
    match op {
        VexBroadcastOp::Vpbroadcastb => "rawBroadcastB",
        VexBroadcastOp::Vpbroadcastw => "rawBroadcastW",
        VexBroadcastOp::Vpbroadcastd => "rawBroadcastD",
    }
}

/// Mirror of `ProofLib.X86.Lowering.sseShuffleRawIdV4`.
pub(crate) fn sse_shuffle_raw_name(op: SseShuffleOp) -> &'static str {
    match op {
        SseShuffleOp::Pshufd => "rawSsePshufd",
        SseShuffleOp::Pshufhw => "rawSsePshufhw",
        SseShuffleOp::Pshuflw => "rawSsePshuflw",
    }
}

/// Mirror of `ProofLib.X86.Lowering.sseShiftRawIdV4?`.
pub(crate) fn sse_shift_raw_name(op: SseShiftOp) -> Option<&'static str> {
    match op {
        SseShiftOp::Pslldq => Some("rawSsePslldq"),
        SseShiftOp::Psrldq => Some("rawSsePsrldq"),
        SseShiftOp::Psll(SseElemSize::W16) => Some("rawSsePsllw"),
        SseShiftOp::Psll(SseElemSize::D32) => Some("rawSsePslld"),
        SseShiftOp::Psll(SseElemSize::Q64) => Some("rawSsePsllq"),
        SseShiftOp::Psrl(SseElemSize::W16) => Some("rawSsePsrlw"),
        SseShiftOp::Psrl(SseElemSize::D32) => Some("rawSsePsrld"),
        SseShiftOp::Psrl(SseElemSize::Q64) => Some("rawSsePsrlq"),
        SseShiftOp::Psra(SseElemSize::W16) => Some("rawSsePsraw"),
        SseShiftOp::Psra(SseElemSize::D32) => Some("rawSsePsrad"),
        _ => None,
    }
}

/// Lean `retTys` expression for a `.ditSafe` x86-64 `RawId` constant name.
pub(crate) fn raw_ret_tys_lean(raw_name: &str) -> &'static str {
    match raw_name {
        "rawTruncV128To64" | "rawSsePmovmskb" => "[.int .w64]",
        "rawAvxVpermd" | "rawAvxVpermq" => "[.v128, .v128]",
        "rawAvxVptest256" => "[.bool, .bool]",
        _ => "[.v128]",
    }
}
