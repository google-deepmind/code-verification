// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Lean 4 pretty-printer emitting `MachCFG`, `LeafHints`, `IRFn`, and `decide +kernel` certificates.

use crate::cfg::{IrTy, LeafHints, MachCfg};
use crate::decode::{
    AddrMode, AddSubOp, AtomicOp, BitfieldOp, CondCode, CondSelectOp, DataProc1Op, DataProc2Op,
    DataProc3Op, ExtendType, Instr, LogicalOp, MemWidth, MoveWideOp, Reg, RegWidth, ShiftType,
    SimdMemSize,
};
use crate::fn_lift::{
    FnHints, FnMachCfg, FnMachInst, FrameRegion, Loc, RelocExpect, SymVal,
};
use crate::lift::{Cond, IrFn, Op, ParamTy, PureOp, Term};
use anyhow::Result;
use std::fmt::Write;

fn fmt_reg(r: Reg) -> String {
    match r {
        Reg::Gpr(i) => format!(".gpr {}#5", i),
        Reg::Sp => ".sp".to_string(),
        Reg::Xzr => ".xzr".to_string(),
    }
}

fn fmt_reg_width(w: RegWidth) -> &'static str {
    match w {
        RegWidth::W32 => ".W32",
        RegWidth::W64 => ".W64",
    }
}

pub(crate) fn fmt_mem_width(w: MemWidth) -> &'static str {
    match w {
        MemWidth::B8 => ".B8",
        MemWidth::H16 => ".H16",
        MemWidth::W32 => ".W32",
        MemWidth::X64 => ".X64",
    }
}

pub(crate) fn fmt_atomic_op(op: AtomicOp) -> &'static str {
    match op {
        AtomicOp::ADD => ".ADD",
        AtomicOp::CLR => ".CLR",
        AtomicOp::EOR => ".EOR",
        AtomicOp::SET => ".SET",
        AtomicOp::SMAX => ".SMAX",
        AtomicOp::SMIN => ".SMIN",
        AtomicOp::UMAX => ".UMAX",
        AtomicOp::UMIN => ".UMIN",
        AtomicOp::SWP => ".SWP",
    }
}

pub(crate) fn fmt_cond(c: CondCode) -> &'static str {
    match c {
        CondCode::EQ => ".EQ",
        CondCode::NE => ".NE",
        CondCode::CS => ".CS",
        CondCode::CC => ".CC",
        CondCode::MI => ".MI",
        CondCode::PL => ".PL",
        CondCode::VS => ".VS",
        CondCode::VC => ".VC",
        CondCode::HI => ".HI",
        CondCode::LS => ".LS",
        CondCode::GE => ".GE",
        CondCode::LT => ".LT",
        CondCode::GT => ".GT",
        CondCode::LE => ".LE",
        CondCode::AL => ".AL",
        CondCode::NV => ".NV",
    }
}

fn fmt_shift(s: ShiftType) -> &'static str {
    match s {
        ShiftType::LSL => ".LSL",
        ShiftType::LSR => ".LSR",
        ShiftType::ASR => ".ASR",
        ShiftType::ROR => ".ROR",
    }
}

fn fmt_addsub(op: AddSubOp) -> &'static str {
    match op {
        AddSubOp::ADD => ".ADD",
        AddSubOp::ADDS => ".ADDS",
        AddSubOp::SUB => ".SUB",
        AddSubOp::SUBS => ".SUBS",
    }
}

fn fmt_logical(op: LogicalOp) -> &'static str {
    match op {
        LogicalOp::AND => ".AND",
        LogicalOp::ORR => ".ORR",
        LogicalOp::EOR => ".EOR",
        LogicalOp::ANDS => ".ANDS",
        LogicalOp::BIC => ".BIC",
        LogicalOp::ORN => ".ORN",
        LogicalOp::EON => ".EON",
        LogicalOp::BICS => ".BICS",
    }
}

fn fmt_movewide(op: MoveWideOp) -> &'static str {
    match op {
        MoveWideOp::MOVN => ".MOVN",
        MoveWideOp::MOVZ => ".MOVZ",
        MoveWideOp::MOVK => ".MOVK",
    }
}

fn fmt_csel(op: CondSelectOp) -> &'static str {
    match op {
        CondSelectOp::CSEL => ".CSEL",
        CondSelectOp::CSINC => ".CSINC",
        CondSelectOp::CSINV => ".CSINV",
        CondSelectOp::CSNEG => ".CSNEG",
    }
}

fn fmt_extend(e: ExtendType) -> &'static str {
    match e {
        ExtendType::UXTB => ".UXTB",
        ExtendType::UXTH => ".UXTH",
        ExtendType::UXTW => ".UXTW",
        ExtendType::UXTX => ".UXTX",
        ExtendType::SXTB => ".SXTB",
        ExtendType::SXTH => ".SXTH",
        ExtendType::SXTW => ".SXTW",
        ExtendType::SXTX => ".SXTX",
    }
}

fn fmt_dp1(op: DataProc1Op) -> &'static str {
    match op {
        DataProc1Op::RBIT => ".RBIT",
        DataProc1Op::REV16 => ".REV16",
        DataProc1Op::REV32 => ".REV32",
        DataProc1Op::REV => ".REV",
        DataProc1Op::CLZ => ".CLZ",
        DataProc1Op::CLS => ".CLS",
    }
}

fn fmt_dp2(op: DataProc2Op) -> &'static str {
    match op {
        DataProc2Op::UDIV => ".UDIV",
        DataProc2Op::SDIV => ".SDIV",
        DataProc2Op::LSLV => ".LSLV",
        DataProc2Op::LSRV => ".LSRV",
        DataProc2Op::ASRV => ".ASRV",
        DataProc2Op::RORV => ".RORV",
    }
}

fn fmt_dp3(op: DataProc3Op) -> &'static str {
    match op {
        DataProc3Op::MADD => ".MADD",
        DataProc3Op::MSUB => ".MSUB",
        DataProc3Op::SMADDL => ".SMADDL",
        DataProc3Op::SMSUBL => ".SMSUBL",
        DataProc3Op::UMADDL => ".UMADDL",
        DataProc3Op::UMSUBL => ".UMSUBL",
        DataProc3Op::SMULH => ".SMULH",
        DataProc3Op::UMULH => ".UMULH",
    }
}

fn fmt_bf(op: BitfieldOp) -> &'static str {
    match op {
        BitfieldOp::SBFM => ".SBFM",
        BitfieldOp::BFM => ".BFM",
        BitfieldOp::UBFM => ".UBFM",
    }
}

fn fmt_simd_mem_size(sz: SimdMemSize) -> &'static str {
    match sz {
        SimdMemSize::B8 => ".B8",
        SimdMemSize::H16 => ".H16",
        SimdMemSize::S32 => ".S32",
        SimdMemSize::D64 => ".D64",
        SimdMemSize::Q128 => ".Q128",
    }
}

fn fmt_addr(a: AddrMode) -> String {
    match a {
        AddrMode::Offset(rn, imm) => format!("(.Offset ({}) 0x{:x}#64)", fmt_reg(rn), imm),
        AddrMode::UnscaledOffset(rn, imm) => {
            format!("(.UnscaledOffset ({}) 0x{:x}#64)", fmt_reg(rn), imm)
        }
        AddrMode::PreIndex(rn, imm) => format!("(.PreIndex ({}) 0x{:x}#64)", fmt_reg(rn), imm),
        AddrMode::PostIndex(rn, imm) => format!("(.PostIndex ({}) 0x{:x}#64)", fmt_reg(rn), imm),
        AddrMode::RegOffset(rn, rm, ext, amt) => format!(
            "(.RegOffset ({}) ({}) {} {})",
            fmt_reg(rn),
            fmt_reg(rm),
            fmt_extend(ext),
            amt
        ),
    }
}

fn fmt_instr(inst: Instr) -> String {
    match inst {
        Instr::Nop => ".nop".to_string(),
        Instr::Adr { is_page, rd, imm } => {
            format!(".adr {} ({}) 0x{:x}#64", is_page, fmt_reg(rd), imm as u64)
        }
        Instr::AddSubImm {
            w,
            op,
            rd,
            rn,
            imm12,
            shift12,
        } => format!(
            ".addSubImm {} {} ({}) ({}) {}#12 {}",
            fmt_reg_width(w),
            fmt_addsub(op),
            fmt_reg(rd),
            fmt_reg(rn),
            imm12,
            shift12
        ),
        Instr::AddSubShift {
            w,
            op,
            rd,
            rn,
            rm,
            sh,
            amt,
        } => format!(
            ".addSubShift {} {} ({}) ({}) ({}) {} {}",
            fmt_reg_width(w),
            fmt_addsub(op),
            fmt_reg(rd),
            fmt_reg(rn),
            fmt_reg(rm),
            fmt_shift(sh),
            amt
        ),
        Instr::AddSubExt {
            w,
            op,
            set_flags: _,
            rd,
            rn,
            rm,
            ext,
            shift,
        } => format!(
            ".addSubExt {} {} ({}) ({}) ({}) {} {}",
            fmt_reg_width(w),
            fmt_addsub(op),
            fmt_reg(rd),
            fmt_reg(rn),
            fmt_reg(rm),
            fmt_extend(ext),
            shift
        ),
        Instr::AddSubCarry { w, op, rd, rn, rm } => format!(
            ".addSubCarry {} {} ({}) ({}) ({})",
            fmt_reg_width(w),
            fmt_addsub(op),
            fmt_reg(rd),
            fmt_reg(rn),
            fmt_reg(rm)
        ),
        Instr::LogicalImm { w, op, rd, rn, mask } => format!(
            ".logicalImm {} {} ({}) ({}) 0x{:x}#64",
            fmt_reg_width(w),
            fmt_logical(op),
            fmt_reg(rd),
            fmt_reg(rn),
            mask
        ),
        Instr::LogicalShift {
            w,
            op,
            rd,
            rn,
            rm,
            sh,
            amt,
        } => format!(
            ".logicalShift {} {} ({}) ({}) ({}) {} {}",
            fmt_reg_width(w),
            fmt_logical(op),
            fmt_reg(rd),
            fmt_reg(rn),
            fmt_reg(rm),
            fmt_shift(sh),
            amt
        ),
        Instr::MoveWide {
            w,
            op,
            rd,
            imm16,
            hw,
        } => format!(
            ".moveWide {} {} ({}) 0x{:x}#16 {}",
            fmt_reg_width(w),
            fmt_movewide(op),
            fmt_reg(rd),
            imm16,
            hw
        ),
        Instr::CondSelect {
            w,
            op,
            rd,
            rn,
            rm,
            cond,
        } => format!(
            ".condSelect {} {} ({}) ({}) ({}) {}",
            fmt_reg_width(w),
            fmt_csel(op),
            fmt_reg(rd),
            fmt_reg(rn),
            fmt_reg(rm),
            fmt_cond(cond)
        ),
        Instr::CondCompareReg {
            w,
            is_sub,
            rn,
            rm,
            nzcv,
            cond,
        } => format!(
            ".condCompareReg {} {} ({}) ({}) {}#4 {}",
            fmt_reg_width(w),
            is_sub,
            fmt_reg(rn),
            fmt_reg(rm),
            nzcv,
            fmt_cond(cond)
        ),
        Instr::CondCompareImm {
            w,
            is_sub,
            rn,
            imm5,
            nzcv,
            cond,
        } => format!(
            ".condCompareImm {} {} ({}) {}#5 {}#4 {}",
            fmt_reg_width(w),
            is_sub,
            fmt_reg(rn),
            imm5,
            nzcv,
            fmt_cond(cond)
        ),
        Instr::Ldr {
            rw,
            mw,
            signed,
            rt,
            addr,
        } => format!(
            ".ldr {} {} {} ({}) {}",
            fmt_reg_width(rw),
            fmt_mem_width(mw),
            signed,
            fmt_reg(rt),
            fmt_addr(addr)
        ),
        Instr::Str { mw, rt, addr } => format!(
            ".str {} ({}) {}",
            fmt_mem_width(mw),
            fmt_reg(rt),
            fmt_addr(addr)
        ),
        Instr::Stp { w, rt1, rt2, addr } => format!(
            ".stp {} ({}) ({}) {}",
            fmt_reg_width(w),
            fmt_reg(rt1),
            fmt_reg(rt2),
            fmt_addr(addr)
        ),
        Instr::Ldp {
            w,
            signed,
            rt1,
            rt2,
            addr,
        } => format!(
            ".ldp {} {} ({}) ({}) {}",
            fmt_reg_width(w),
            signed,
            fmt_reg(rt1),
            fmt_reg(rt2),
            fmt_addr(addr)
        ),
        Instr::DataProc1 { w, op, rd, rn } => format!(
            ".dataProc1 {} {} ({}) ({})",
            fmt_reg_width(w),
            fmt_dp1(op),
            fmt_reg(rd),
            fmt_reg(rn)
        ),
        Instr::DataProc2 { w, op, rd, rn, rm } => format!(
            ".dataProc2 {} {} ({}) ({}) ({})",
            fmt_reg_width(w),
            fmt_dp2(op),
            fmt_reg(rd),
            fmt_reg(rn),
            fmt_reg(rm)
        ),
        Instr::DataProc3 {
            w,
            op,
            rd,
            rn,
            rm,
            ra,
        } => format!(
            ".dataProc3 {} {} ({}) ({}) ({}) ({})",
            fmt_reg_width(w),
            fmt_dp3(op),
            fmt_reg(rd),
            fmt_reg(rn),
            fmt_reg(rm),
            fmt_reg(ra)
        ),
        Instr::Bitfield {
            w,
            op,
            rd,
            rn,
            immr,
            imms,
        } => format!(
            ".bitfield {} {} ({}) ({}) {} {}",
            fmt_reg_width(w),
            fmt_bf(op),
            fmt_reg(rd),
            fmt_reg(rn),
            immr,
            imms
        ),
        Instr::Extr { w, rd, rn, rm, lsb } => format!(
            ".extr {} ({}) ({}) ({}) {}",
            fmt_reg_width(w),
            fmt_reg(rd),
            fmt_reg(rn),
            fmt_reg(rm),
            lsb
        ),
        Instr::LdrSimd { sz, vt, addr } => format!(
            ".ldrSimd {} {}#5 {}",
            fmt_simd_mem_size(sz),
            vt,
            fmt_addr(addr)
        ),
        Instr::StrSimd { sz, vt, addr } => format!(
            ".strSimd {} {}#5 {}",
            fmt_simd_mem_size(sz),
            vt,
            fmt_addr(addr)
        ),
        Instr::LdpSimd { sz, vt1, vt2, addr } => format!(
            ".ldpSimd {} {}#5 {}#5 {}",
            fmt_simd_mem_size(sz),
            vt1,
            vt2,
            fmt_addr(addr)
        ),
        Instr::StpSimd { sz, vt1, vt2, addr } => format!(
            ".stpSimd {} {}#5 {}#5 {}",
            fmt_simd_mem_size(sz),
            vt1,
            vt2,
            fmt_addr(addr)
        ),
        Instr::St1SinglePost {
            q,
            rm,
            opcode,
            s_bit,
            size,
            rn,
            vt,
        } => format!(
            ".st1SinglePost {} {}#5 {}#3 {} {}#2 ({}) {}#5",
            q,
            rm,
            opcode,
            s_bit,
            size,
            fmt_reg(rn),
            vt
        ),
        Instr::SimdLdSt1Single {
            is_load,
            q,
            post_idx,
            rm,
            opcode,
            s_bit,
            size,
            rn,
            vt,
        } => format!(
            ".simdLdSt1Single {} {} {} {}#5 {}#3 {} {}#2 ({}) {}#5",
            is_load,
            q,
            post_idx,
            rm,
            opcode,
            s_bit,
            size,
            fmt_reg(rn),
            vt
        ),
        Instr::SimdLdSt1Multi {
            is_load,
            q,
            size,
            nregs,
            rn,
            post_idx,
            rm,
            vt,
        } => format!(
            ".simdLdSt1Multi {} {} {}#2 {} ({}) {} {}#5 {}#5",
            is_load,
            q,
            size,
            nregs,
            fmt_reg(rn),
            post_idx,
            rm,
            vt
        ),
        Instr::SimdLdStMulti {
            is_load,
            q,
            size,
            selem,
            rn,
            post_idx,
            rm,
            vt,
        } => format!(
            ".simdLdStMulti {} {} {}#2 {} ({}) {} {}#5 {}#5",
            is_load,
            q,
            size,
            selem,
            fmt_reg(rn),
            post_idx,
            rm,
            vt
        ),
        Instr::SimdLd1r {
            q,
            size,
            rn,
            post_idx,
            rm,
            vt,
        } => format!(
            ".simdLd1r {} {}#2 ({}) {} {}#5 {}#5",
            q,
            size,
            fmt_reg(rn),
            post_idx,
            rm,
            vt
        ),
        Instr::SimdLd4r {
            q,
            size,
            rn,
            post_idx,
            rm,
            vt,
        } => format!(
            ".simdLd4r {} {}#2 ({}) {} {}#5 {}#5",
            q,
            size,
            fmt_reg(rn),
            post_idx,
            rm,
            vt
        ),
        Instr::Prfm { prfop, addr } => format!(".prfm {}#5 {}", prfop, fmt_addr(addr)),
        Instr::PrfmLit { prfop, offset } => format!(".prfmLit {}#5 0x{:x}#64", prfop, offset),
        Instr::FmovGprVec {
            sf,
            ftype,
            rmode,
            opcode,
            rn,
            rd,
        } => format!(
            ".fmovGprVec {} {}#2 {}#2 {}#3 {}#5 {}#5",
            sf, ftype, rmode, opcode, rn, rd
        ),
        Instr::SimdImmShift {
            q,
            op,
            immh,
            immb,
            opcode,
            rn,
            rd,
        } => format!(
            ".simdImmShift {} {} {}#4 {}#3 {}#5 {}#5 {}#5",
            q, op, immh, immb, opcode, rn, rd
        ),
        Instr::SimdInsDup {
            q,
            op,
            imm5,
            imm4,
            rn,
            rd,
        } => format!(
            ".simdInsDup {} {} {}#5 {}#4 {}#5 {}#5",
            q, op, imm5, imm4, rn, rd
        ),
        Instr::SimdThreeSame {
            q,
            u,
            size,
            rm,
            opcode,
            rn,
            rd,
        } => format!(
            ".simdThreeSame {} {} {}#2 {}#5 {}#5 {}#5 {}#5",
            q, u, size, rm, opcode, rn, rd
        ),
        Instr::SimdTwoRegMisc {
            q,
            u,
            size,
            opcode,
            rn,
            rd,
        } => format!(
            ".simdTwoRegMisc {} {} {}#2 {}#5 {}#5 {}#5",
            q, u, size, opcode, rn, rd
        ),
        Instr::SimdAcrossLanes {
            q,
            u,
            size,
            opcode,
            rn,
            rd,
        } => format!(
            ".simdAcrossLanes {} {} {}#2 {}#5 {}#5 {}#5",
            q, u, size, opcode, rn, rd
        ),
        Instr::SimdPermute {
            q,
            size,
            rm,
            opcode,
            rn,
            rd,
        } => format!(
            ".simdPermute {} {}#2 {}#5 {}#3 {}#5 {}#5",
            q, size, rm, opcode, rn, rd
        ),
        Instr::SimdExt {
            q,
            rm,
            imm4,
            rn,
            rd,
        } => format!(".simdExt {} {}#5 {}#4 {}#5 {}#5", q, rm, imm4, rn, rd),
        Instr::SimdTbl {
            q,
            rm,
            len,
            is_tbx,
            rn,
            rd,
        } => format!(
            ".simdTbl {} {}#5 {}#2 {} {}#5 {}#5",
            q, rm, len, is_tbx, rn, rd
        ),
        Instr::SimdAddpScalar { rn, rd } => format!(".simdAddpScalar {}#5 {}#5", rn, rd),
        Instr::SimdDupScalar { imm5, rn, rd } => {
            format!(".simdDupScalar {}#5 {}#5 {}#5", imm5, rn, rd)
        }
        Instr::SimdShlScalar { shift, rn, rd } => {
            format!(".simdShlScalar {}#6 {}#5 {}#5", shift, rn, rd)
        }
        Instr::SimdPmull {
            q,
            is64,
            rm,
            rn,
            rd,
        } => format!(".simdPmull {} {} {}#5 {}#5 {}#5", q, is64, rm, rn, rd),
        Instr::SimdThreeDiff {
            q,
            u,
            size,
            rm,
            opcode,
            rn,
            rd,
        } => format!(
            ".simdThreeDiff {} {} {}#2 {}#5 {}#4 {}#5 {}#5",
            q, u, size, rm, opcode, rn, rd
        ),
        Instr::Hint { imm } => format!(".hint 0x{:x}#7", imm),
        Instr::Barrier { crm, op2 } => format!(".barrier 0x{:x}#4 0x{:x}#3", crm, op2),
        Instr::LdarStlr {
            sz,
            is_load,
            rn,
            rt,
        } => format!(
            ".ldarStlr {} {} ({}) ({})",
            fmt_mem_width(sz),
            is_load,
            fmt_reg(rn),
            fmt_reg(rt)
        ),
        Instr::Ldapr { sz, rn, rt } => {
            format!(".ldapr {} ({}) ({})", fmt_mem_width(sz), fmt_reg(rn), fmt_reg(rt))
        }
        Instr::Ldxr { sz, acq, rn, rt } => format!(
            ".ldxr {} {} ({}) ({})",
            fmt_mem_width(sz),
            acq,
            fmt_reg(rn),
            fmt_reg(rt)
        ),
        Instr::Stxr {
            sz,
            rel,
            rs,
            rn,
            rt,
        } => format!(
            ".stxr {} {} ({}) ({}) ({})",
            fmt_mem_width(sz),
            rel,
            fmt_reg(rs),
            fmt_reg(rn),
            fmt_reg(rt)
        ),
        Instr::AtomicRmw {
            op,
            sz,
            acq,
            rel,
            rs,
            rn,
            rt,
        } => format!(
            ".atomicRmw {} {} {} {} ({}) ({}) ({})",
            fmt_atomic_op(op),
            fmt_mem_width(sz),
            acq,
            rel,
            fmt_reg(rs),
            fmt_reg(rn),
            fmt_reg(rt)
        ),
        Instr::Cas {
            sz,
            acq,
            rel,
            rs,
            rn,
            rt,
        } => format!(
            ".cas {} {} {} ({}) ({}) ({})",
            fmt_mem_width(sz),
            acq,
            rel,
            fmt_reg(rs),
            fmt_reg(rn),
            fmt_reg(rt)
        ),
        Instr::Ret(rn) => format!(".ret ({})", fmt_reg(rn)),
        Instr::Br(rn) => format!(".br ({})", fmt_reg(rn)),
        Instr::Blr(rn) => format!(".blr ({})", fmt_reg(rn)),
        Instr::B(imm) => format!(".b 0x{:x}#64", imm),
        Instr::Bl(imm) => format!(".bl 0x{:x}#64", imm),
        Instr::BCond(c, imm) => format!(".bCond {} 0x{:x}#64", fmt_cond(c), imm),
        Instr::Cbz { w, is_nz, rt, imm } => format!(
            ".cbz {} {} ({}) 0x{:x}#64",
            fmt_reg_width(w),
            is_nz,
            fmt_reg(rt),
            imm
        ),
        Instr::Tbz {
            w,
            is_nz,
            rt,
            bit,
            imm,
        } => format!(
            ".tbz {} {} ({}) {} 0x{:x}#64",
            fmt_reg_width(w),
            is_nz,
            fmt_reg(rt),
            bit,
            imm
        ),
    }
}

fn fmt_ir_ty(ty: IrTy) -> &'static str {
    match ty {
        IrTy::I32 => ".i32",
        IrTy::I64 => ".i64",
        IrTy::V128 => ".v128",
    }
}

fn fmt_param_ty(ty: ParamTy) -> &'static str {
    match ty {
        ParamTy::I32 => ".i32",
        ParamTy::I64 => ".i64",
        ParamTy::V128 => ".v128",
        ParamTy::Flags => ".flags",
    }
}

pub(crate) fn fmt_pure_op(op: &PureOp) -> String {
    match *op {
        PureOp::Const32(v) => format!("(.const32 0x{:x}#32)", v),
        PureOp::Const64(v) => format!("(.const64 0x{:x}#64)", v),
        PureOp::Const128(v) => format!("(.const128 0x{:x}#128)", v),
        PureOp::AllocaAddr(slot, off) => {
            if off < 0 {
                format!("(.allocaAddr {} ({}))", slot, off)
            } else {
                format!("(.allocaAddr {} {})", slot, off)
            }
        }
        PureOp::SymAddr(sym, addend) => {
            if addend < 0 {
                format!("(.symAddr {} ({}))", sym, addend)
            } else {
                format!("(.symAddr {} {})", sym, addend)
            }
        }
        PureOp::Add32 => ".add32".into(),
        PureOp::Add64 => ".add64".into(),
        PureOp::Sub32 => ".sub32".into(),
        PureOp::Sub64 => ".sub64".into(),
        PureOp::Adc32 => ".adc32".into(),
        PureOp::Adc64 => ".adc64".into(),
        PureOp::Sbc32 => ".sbc32".into(),
        PureOp::Sbc64 => ".sbc64".into(),
        PureOp::Mul32 => ".mul32".into(),
        PureOp::Mul64 => ".mul64".into(),
        PureOp::Madd32 => ".madd32".into(),
        PureOp::Madd64 => ".madd64".into(),
        PureOp::Msub32 => ".msub32".into(),
        PureOp::Msub64 => ".msub64".into(),
        PureOp::Umaddl => ".umaddl".into(),
        PureOp::Umsubl => ".umsubl".into(),
        PureOp::Smaddl => ".smaddl".into(),
        PureOp::Smsubl => ".smsubl".into(),
        PureOp::Umulh => ".umulh".into(),
        PureOp::Smulh => ".smulh".into(),
        PureOp::Udiv32 => ".udiv32".into(),
        PureOp::Udiv64 => ".udiv64".into(),
        PureOp::Sdiv32 => ".sdiv32".into(),
        PureOp::Sdiv64 => ".sdiv64".into(),
        PureOp::AddFlags32 => ".addFlags32".into(),
        PureOp::AddFlags64 => ".addFlags64".into(),
        PureOp::SubFlags32 => ".subFlags32".into(),
        PureOp::SubFlags64 => ".subFlags64".into(),
        PureOp::AdcFlags32 => ".adcFlags32".into(),
        PureOp::AdcFlags64 => ".adcFlags64".into(),
        PureOp::SbcFlags32 => ".sbcFlags32".into(),
        PureOp::SbcFlags64 => ".sbcFlags64".into(),
        PureOp::And32 => ".and32".into(),
        PureOp::And64 => ".and64".into(),
        PureOp::Or32 => ".or32".into(),
        PureOp::Or64 => ".or64".into(),
        PureOp::Xor32 => ".xor32".into(),
        PureOp::Xor64 => ".xor64".into(),
        PureOp::Bic32 => ".bic32".into(),
        PureOp::Bic64 => ".bic64".into(),
        PureOp::Orn32 => ".orn32".into(),
        PureOp::Orn64 => ".orn64".into(),
        PureOp::Eon32 => ".eon32".into(),
        PureOp::Eon64 => ".eon64".into(),
        PureOp::Not32 => ".not32".into(),
        PureOp::Not64 => ".not64".into(),
        PureOp::AndFlags32 => ".andFlags32".into(),
        PureOp::AndFlags64 => ".andFlags64".into(),
        PureOp::Shl32 => ".shl32".into(),
        PureOp::Shl64 => ".shl64".into(),
        PureOp::Lsr32 => ".lsr32".into(),
        PureOp::Lsr64 => ".lsr64".into(),
        PureOp::Asr32 => ".asr32".into(),
        PureOp::Asr64 => ".asr64".into(),
        PureOp::Ror32 => ".ror32".into(),
        PureOp::Ror64 => ".ror64".into(),
        PureOp::Shl32Imm(n) => format!("(.shl32Imm {})", n),
        PureOp::Shl64Imm(n) => format!("(.shl64Imm {})", n),
        PureOp::Lsr32Imm(n) => format!("(.lsr32Imm {})", n),
        PureOp::Lsr64Imm(n) => format!("(.lsr64Imm {})", n),
        PureOp::Asr32Imm(n) => format!("(.asr32Imm {})", n),
        PureOp::Asr64Imm(n) => format!("(.asr64Imm {})", n),
        PureOp::Ubfm32(immr, imms) => format!("(.ubfm32 {} {})", immr, imms),
        PureOp::Ubfm64(immr, imms) => format!("(.ubfm64 {} {})", immr, imms),
        PureOp::Sbfm32(immr, imms) => format!("(.sbfm32 {} {})", immr, imms),
        PureOp::Sbfm64(immr, imms) => format!("(.sbfm64 {} {})", immr, imms),
        PureOp::Bfm32(immr, imms) => format!("(.bfm32 {} {})", immr, imms),
        PureOp::Bfm64(immr, imms) => format!("(.bfm64 {} {})", immr, imms),
        PureOp::Extr32(lsb) => format!("(.extr32 {})", lsb),
        PureOp::Extr64(lsb) => format!("(.extr64 {})", lsb),
        PureOp::Rbit32 => ".rbit32".into(),
        PureOp::Rbit64 => ".rbit64".into(),
        PureOp::Rev32 => ".rev32".into(),
        PureOp::Rev64 => ".rev64".into(),
        PureOp::Rev16_32 => ".rev16_32".into(),
        PureOp::Rev16_64 => ".rev16_64".into(),
        PureOp::Rev32_64 => ".rev32_64".into(),
        PureOp::Clz32 => ".clz32".into(),
        PureOp::Clz64 => ".clz64".into(),
        PureOp::Cls32 => ".cls32".into(),
        PureOp::Cls64 => ".cls64".into(),
        PureOp::Zext32to64 => ".zext32to64".into(),
        PureOp::Sext32to64 => ".sext32to64".into(),
        PureOp::Trunc64to32 => ".trunc64to32".into(),
        PureOp::Zext8to32 => ".zext8to32".into(),
        PureOp::Zext16to32 => ".zext16to32".into(),
        PureOp::Sext8to32 => ".sext8to32".into(),
        PureOp::Sext16to32 => ".sext16to32".into(),
        PureOp::Zext8to64 => ".zext8to64".into(),
        PureOp::Zext16to64 => ".zext16to64".into(),
        PureOp::Sext8to64 => ".sext8to64".into(),
        PureOp::Sext16to64 => ".sext16to64".into(),
        PureOp::Csel32(c) => format!("(.csel32 {})", fmt_cond(c)),
        PureOp::Csel64(c) => format!("(.csel64 {})", fmt_cond(c)),
        PureOp::Csinc32(c) => format!("(.csinc32 {})", fmt_cond(c)),
        PureOp::Csinc64(c) => format!("(.csinc64 {})", fmt_cond(c)),
        PureOp::Csinv32(c) => format!("(.csinv32 {})", fmt_cond(c)),
        PureOp::Csinv64(c) => format!("(.csinv64 {})", fmt_cond(c)),
        PureOp::Csneg32(c) => format!("(.csneg32 {})", fmt_cond(c)),
        PureOp::Csneg64(c) => format!("(.csneg64 {})", fmt_cond(c)),
        PureOp::Ccmp32(c, nzcv) => format!("(.ccmp32 {} {}#4)", fmt_cond(c), nzcv),
        PureOp::Ccmp64(c, nzcv) => format!("(.ccmp64 {} {}#4)", fmt_cond(c), nzcv),
        PureOp::Ccmn32(c, nzcv) => format!("(.ccmn32 {} {}#4)", fmt_cond(c), nzcv),
        PureOp::Ccmn64(c, nzcv) => format!("(.ccmn64 {} {}#4)", fmt_cond(c), nzcv),
        PureOp::Dup8b => ".dup8b".into(),
        PureOp::Cmeq8b => ".cmeq8b".into(),
        PureOp::CmltZero8b => ".cmltZero8b".into(),
        PureOp::Umaxv8b => ".umaxv8b".into(),
        PureOp::Fmov64FromD => ".fmov64FromD".into(),
        PureOp::Fmov32FromS => ".fmov32FromS".into(),
        PureOp::FmovDFrom64 => ".fmovDFrom64".into(),
        PureOp::FmovSFrom32 => ".fmovSFrom32".into(),
        PureOp::Fmov64FromHiD => ".fmov64FromHiD".into(),
        PureOp::FmovHiDFrom64 => ".fmovHiDFrom64".into(),
        PureOp::SimdThreeSame { q, u, size, opc } => {
            format!("(.simdThreeSame {} {} {}#2 {}#5)", q, u, size, opc)
        }
        PureOp::SimdTwoRegMisc { q, u, size, opc } => {
            format!("(.simdTwoRegMisc {} {} {}#2 {}#5)", q, u, size, opc)
        }
        PureOp::SimdImmShift {
            q,
            op,
            immh,
            immb,
            opc,
        } => format!(
            "(.simdImmShift {} {} {}#4 {}#3 {}#5)",
            q, op, immh, immb, opc
        ),
        PureOp::SimdModImmRmw {
            q,
            op,
            immb,
            opc,
            rn,
        } => format!(
            "(.simdModImmRmw {} {} {}#3 {}#5 {}#5)",
            q, op, immb, opc, rn
        ),
        PureOp::SimdInsDup { q, op, imm5, imm4 } => {
            format!("(.simdInsDup {} {} {}#5 {}#4)", q, op, imm5, imm4)
        }
        PureOp::SimdAcrossLanes { q, u, size, opc } => {
            format!("(.simdAcrossLanes {} {} {}#2 {}#5)", q, u, size, opc)
        }
        PureOp::SimdPermute { q, size, opc } => {
            format!("(.simdPermute {} {}#2 {}#3)", q, size, opc)
        }
        PureOp::SimdExt { q, imm4 } => format!("(.simdExt {} {}#4)", q, imm4),
        PureOp::SimdTbl { q, len, is_tbx } => {
            format!("(.simdTbl {} {}#2 {})", q, len, is_tbx)
        }
        PureOp::SimdThreeDiff { q, u, size, opc } => {
            format!("(.simdThreeDiff {} {} {}#2 {}#4)", q, u, size, opc)
        }
        PureOp::SimdDupScalar { imm5 } => format!("(.simdDupScalar {}#5)", imm5),
        PureOp::SimdAddpScalar => ".simdAddpScalar".into(),
        PureOp::SimdShlScalar { shift } => format!("(.simdShlScalar {}#6)", shift),
        PureOp::SimdPmull { q, is64 } => format!("(.simdPmull {} {})", q, is64),
        PureOp::SimdReplicate { q, w } => {
            format!("(.simdReplicate {} {})", q, fmt_mem_width(w))
        }
        PureOp::SimdSetLane { esize, idx } => format!("(.simdSetLane {} {})", esize, idx),
        PureOp::SimdGetLane { esize, idx } => format!("(.simdGetLane {} {})", esize, idx),
        PureOp::SimdDeinterleave {
            q,
            size,
            selem,
            s_idx,
        } => format!("(.simdDeinterleave {} {}#2 {} {})", q, size, selem, s_idx),
        PureOp::SimdInterleave { q, size, selem, k } => {
            format!("(.simdInterleave {} {}#2 {} {})", q, size, selem, k)
        }
        PureOp::SimdLd4rLane { q, size, s } => {
            format!("(.simdLd4rLane {} {}#2 {})", q, size, s)
        }
    }
}

fn fmt_nat_list(xs: &[usize]) -> String {
    format!(
        "[{}]",
        xs.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(", ")
    )
}

fn fmt_op(op: &Op) -> String {
    match op {
        Op::Pure(p, args) => format!(".pure {} {}", fmt_pure_op(p), fmt_nat_list(args)),
        Op::Undef64 => ".undef64".to_string(),
        Op::Load {
            width,
            signed,
            out64,
            addr,
        } => format!(".load {} {} {} {}", fmt_mem_width(*width), signed, out64, addr),
        Op::LoadD { addr } => format!(".loadD {}", addr),
        Op::LoadQ { addr } => format!(".loadQ {}", addr),
        Op::LoadPair64 { addr } => format!(".loadPair64 {}", addr),
        Op::LoadPairQ { addr } => format!(".loadPairQ {}", addr),
        Op::LoadVecN { q, n, addr } => format!(".loadVecN {} {} {}", q, n, addr),
        Op::Store { width, addr, val } => format!(".store {} {} {}", fmt_mem_width(*width), addr, val),
        Op::StoreD { addr, val } => format!(".storeD {} {}", addr, val),
        Op::StoreQ { addr, val } => format!(".storeQ {} {}", addr, val),
        Op::StorePair64 { addr, val1, val2 } => format!(".storePair64 {} {} {}", addr, val1, val2),
        Op::StorePairQ { addr, val1, val2 } => format!(".storePairQ {} {} {}", addr, val1, val2),
        Op::StoreVecN { q, addr, vals } => {
            format!(".storeVecN {} {} {}", q, addr, fmt_nat_list(vals))
        }
        Op::LoadAtomic { width, out64, addr } => {
            format!(".loadAtomic {} {} {}", fmt_mem_width(*width), out64, addr)
        }
        Op::StoreAtomic { width, addr, val } => {
            format!(".storeAtomic {} {} {}", fmt_mem_width(*width), addr, val)
        }
        Op::AtomicRmw {
            op,
            width,
            out64,
            addr,
            val,
        } => format!(
            ".atomicRmw {} {} {} {} {}",
            fmt_atomic_op(*op),
            fmt_mem_width(*width),
            out64,
            addr,
            val
        ),
        Op::Cas {
            width,
            out64,
            addr,
            cmp,
            new_val,
        } => format!(
            ".cas {} {} {} {} {}",
            fmt_mem_width(*width),
            out64,
            addr,
            cmp,
            new_val
        ),
        Op::Stxr { width, addr, val } => {
            format!(".stxr {} {} {}", fmt_mem_width(*width), addr, val)
        }
        Op::Call {
            sym,
            args,
            ret_count,
        } => format!(".call {} {} {}", sym, fmt_nat_list(args), ret_count),
        Op::CallIndirect {
            target,
            args,
            ret_count,
        } => format!(
            ".callIndirect {} {} {}",
            target,
            fmt_nat_list(args),
            ret_count
        ),
    }
}

fn fmt_ir_cond(c: &Cond) -> String {
    match *c {
        Cond::Flags(cc, id) => format!("(.flags {} {})", fmt_cond(cc), id),
        Cond::EqZero32(id) => format!("(.eqZero32 {})", id),
        Cond::NeZero32(id) => format!("(.neZero32 {})", id),
        Cond::EqZero64(id) => format!("(.eqZero64 {})", id),
        Cond::NeZero64(id) => format!("(.neZero64 {})", id),
        Cond::BitZero64(id, bit) => format!("(.bitZero64 {} {})", id, bit),
        Cond::BitOne64(id, bit) => format!("(.bitOne64 {} {})", id, bit),
    }
}

fn fmt_term(t: &Term) -> String {
    match t {
        Term::Jump { target, args } => format!(".jump {} {}", target, fmt_nat_list(args)),
        Term::CondBr {
            cond,
            t_bid,
            t_args,
            f_bid,
            f_args,
        } => format!(
            ".condBr {} {} {} {} {}",
            fmt_ir_cond(cond),
            t_bid,
            fmt_nat_list(t_args),
            f_bid,
            fmt_nat_list(f_args)
        ),
        Term::Ret(vals) => format!(".ret {}", fmt_nat_list(vals)),
        Term::TailCall { sym_id, args } => format!(".tailCall {} {}", sym_id, fmt_nat_list(args)),
        Term::CallNoRet { sym, args } => format!(".callNoRet {} {}", sym, fmt_nat_list(args)),
        Term::TailCallIndirect { target, args } => {
            format!(".tailCallIndirect {} {}", target, fmt_nat_list(args))
        }
        Term::Switch { scrut, cases } => {
            let arms: Vec<String> = cases
                .iter()
                .map(|(k, bid, args)| format!("(0x{:x}#64, {}, {})", k, bid, fmt_nat_list(args)))
                .collect();
            format!(".switch {} [{}]", scrut, arms.join(", "))
        }
        Term::Unreachable => ".unreachable".to_string(),
    }
}

pub struct EmitConfig<'a> {
    pub namespace: &'a str,
    pub fn_name: &'a str,
    pub atom_import: &'a str,
    pub atom_expr: &'a str,
    pub debug_name: &'a str,
    pub extra_imports: &'a [String],
    pub extra_opens: &'a [String],
}

/// Emit a complete, standalone Lean 4 module with `MachCFG`, `LeafHints`, `IRFn`, and
/// `checkLeafDecompiled ... = true := by decide +kernel`.
pub fn emit_lean_module(
    cfg_emit: &EmitConfig<'_>,
    mach: &MachCfg,
    hints: &LeafHints,
    ir: &IrFn,
) -> String {
    let mut s = String::new();
    let mut seen_imps: Vec<&str> = vec![
        "ProofLib.VDec.Lift.LeafSound",
        cfg_emit.atom_import.trim(),
    ];
    let mut extra_imp_block = String::new();
    for imp in cfg_emit.extra_imports {
        let trimmed = imp.trim();
        if !trimmed.is_empty() && !seen_imps.contains(&trimmed) {
            seen_imps.push(trimmed);
            writeln!(extra_imp_block, "public import {}", trimmed).unwrap();
        }
    }
    let mut opens: Vec<&str> = vec!["Arm64", "Carbon", "Carbon.ObjLink", "VDec.IR", "VDec.Lift"];
    for ns in cfg_emit.extra_opens {
        let trimmed = ns.trim();
        if !trimmed.is_empty() && !opens.contains(&trimmed) {
            opens.push(trimmed);
        }
    }
    let open_line = opens.join(" ");

    writeln!(
        s,
        r#"/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.LeafSound
public import {atom_import}
{extra_imp_block}
/-!
# Decompiled `LowIR` + Translation Certificate for `{fn_name}` (`{debug_name}`)

Auto-generated deterministically by `tools/arm64-decompile`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkLeafDecompiled` and composes with `VDec.Lift.liftLeafAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace {ns}

open {open_line}
"#,
        atom_import = cfg_emit.atom_import,
        extra_imp_block = extra_imp_block,
        fn_name = cfg_emit.fn_name,
        debug_name = cfg_emit.debug_name,
        ns = cfg_emit.namespace,
        open_line = open_line,
    )
    .unwrap();

    // 1. MachCFG
    writeln!(s, "@[expose] def {}MachCFG : MachCFG :=", cfg_emit.fn_name).unwrap();
    writeln!(s, "  {{ entry := {},", mach.entry).unwrap();
    writeln!(s, "    blocks := [").unwrap();
    for (bi, b) in mach.blocks.iter().enumerate() {
        writeln!(s, "      -- Block {} (+0x{:x})", bi, b.start_off).unwrap();
        writeln!(s, "      {{ startOff := {},", b.start_off).unwrap();
        writeln!(s, "        insts := [").unwrap();
        for (ii, inst) in b.insts.iter().enumerate() {
            let comma = if ii + 1 < b.insts.len() { "," } else { "" };
            writeln!(s, "          {}{}", fmt_instr(*inst), comma).unwrap();
        }
        writeln!(s, "        ],").unwrap();
        writeln!(s, "        term := {} }}", fmt_instr(b.term)).unwrap();
        if bi + 1 < mach.blocks.len() {
            s.pop(); // newline
            writeln!(s, ",").unwrap();
        }
    }
    writeln!(s, "    ] }}\n").unwrap();

    // 2. LeafHints
    writeln!(s, "@[expose] def {}Hints : LeafHints :=", cfg_emit.fn_name).unwrap();
    writeln!(s, "  {{ blockIns := [").unwrap();
    for (bi, bin) in hints.block_ins.iter().enumerate() {
        let regs_str = bin
            .regs
            .iter()
            .map(|(r, ty)| format!("({}, {})", fmt_reg(*r), fmt_ir_ty(*ty)))
            .collect::<Vec<_>>()
            .join(", ");
        let comma = if bi + 1 < hints.block_ins.len() { "," } else { "" };
        writeln!(
            s,
            "      {{ regs := [{}], hasFlags := {} }}{}",
            regs_str, bin.has_flags, comma
        )
        .unwrap();
    }
    let ret_str = hints
        .ret_regs
        .iter()
        .map(|(r, ty)| format!("({}, {})", fmt_reg(*r), fmt_ir_ty(*ty)))
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(s, "    ],").unwrap();
    writeln!(s, "    retRegs := [{}] }}\n", ret_str).unwrap();

    // 3. IRFn (with SSA comments!)
    writeln!(s, "@[expose] def {}IR : IRFn :=", cfg_emit.fn_name).unwrap();
    writeln!(s, "  {{ name := \"{}\",", "").unwrap();
    writeln!(s, "    entry := {},", ir.entry).unwrap();
    writeln!(
        s,
        "    params := [{}],",
        ir.params
            .iter()
            .map(|t| fmt_param_ty(*t))
            .collect::<Vec<_>>()
            .join(", ")
    )
    .unwrap();
    writeln!(
        s,
        "    retTys := [{}],",
        ir.ret_tys
            .iter()
            .map(|t| fmt_param_ty(*t))
            .collect::<Vec<_>>()
            .join(", ")
    )
    .unwrap();
    writeln!(s, "    allocas := [],").unwrap();
    writeln!(s, "    blocks := [").unwrap();
    for (bi, blk) in ir.blocks.iter().enumerate() {
        let bin = &hints.block_ins[bi];
        let param_comment = bin
            .regs
            .iter()
            .enumerate()
            .map(|(idx, (r, _))| {
                if let Reg::Gpr(g) = r {
                    format!("%{}=x{}", idx, g)
                } else {
                    format!("%{}", idx)
                }
            })
            .collect::<Vec<_>>()
            .join(", ");
        writeln!(
            s,
            "      -- Block {} ({})",
            blk.id,
            if param_comment.is_empty() {
                "no params".to_string()
            } else {
                param_comment
            }
        )
        .unwrap();
        writeln!(
            s,
            "      {{ params := [{}],",
            blk.params
                .iter()
                .map(|t| fmt_param_ty(*t))
                .collect::<Vec<_>>()
                .join(", ")
        )
        .unwrap();
        writeln!(s, "        ops := [").unwrap();
        let mut ssa_id = blk.params.len();
        for (oi, op) in blk.ops.iter().enumerate() {
            let comma = if oi + 1 < blk.ops.len() { "," } else { "" };
            let tag = match op {
                Op::Store { .. } => "-- effect".to_string(),
                _ => {
                    let cur = ssa_id;
                    ssa_id += 1;
                    format!("-- %{}", cur)
                }
            };
            writeln!(s, "          {}{}  {}", fmt_op(op), comma, tag).unwrap();
        }
        writeln!(s, "        ],").unwrap();
        writeln!(s, "        term := {} }}", fmt_term(&blk.term)).unwrap();
        if bi + 1 < ir.blocks.len() {
            s.pop();
            writeln!(s, ",").unwrap();
        }
    }
    writeln!(s, "    ] }}\n").unwrap();

    // 4. Kernel-checked translation & allBlockIn64 certificates!
    writeln!(
        s,
        "theorem {}_decompiled :\n    checkLeafDecompiled {} {}MachCFG {}Hints {}IR = true := by\n  decide +kernel\n",
        cfg_emit.fn_name, cfg_emit.atom_expr, cfg_emit.fn_name, cfg_emit.fn_name, cfg_emit.fn_name
    )
    .unwrap();
    writeln!(
        s,
        "theorem {}_all64 : {}Hints.allBlockIn64 = true := by\n  decide +kernel\n",
        cfg_emit.fn_name, cfg_emit.fn_name
    )
    .unwrap();
    writeln!(s, "end {}", cfg_emit.namespace).unwrap();
    s
}

pub(crate) fn fmt_int(v: i64) -> String {
    if v < 0 {
        format!("({})", v)
    } else {
        v.to_string()
    }
}

fn fmt_loc(loc: Loc) -> String {
    match loc {
        Loc::Gpr(i) => format!(".gpr {}#5", i),
        Loc::Vreg(i) => format!(".vreg {}#5", i),
        Loc::Slot(id) => format!(".slot {}", id),
    }
}

fn fmt_sym_val(sv: &SymVal) -> String {
    match sv {
        SymVal::EntrySp(off) => format!(".entrySp {}", fmt_int(*off)),
        SymVal::SavedCallee(c) => format!(".savedCallee {}", c.lean_name()),
        SymVal::SavedD(k) => format!(".savedD .d{}", k + 8),
        SymVal::Ssa(id, ty) => format!(".ssa {} {}", id, fmt_ir_ty(*ty)),
        SymVal::SymPage {
            sym_id,
            target,
            addend,
        } => format!(
            ".symPage {} ({}) ({})",
            sym_id,
            target.to_lean(),
            addend
        ),
        SymVal::GotPage { sym_id, target } => format!(".gotPage {} ({})", sym_id, target.to_lean()),
        SymVal::CodeAnchor { anchor_off } => format!(".codeAnchor {}", anchor_off),
        SymVal::CodeTarget {
            anchor_off,
            off_id,
            shift,
        } => format!(".codeTarget {} {} {}", anchor_off, off_id, shift),
    }
}

fn fmt_reloc(r: &RelocExpect) -> String {
    match r {
        RelocExpect::None => ".none".to_string(),
        RelocExpect::Call26 {
            sym_id,
            target,
            arg_count,
            ret_count,
            preserve_d_mask,
            addend,
        } => {
            if *addend != 0 {
                format!(
                    ".call26 {} ({}) {} {} {:#x}#8 {}",
                    sym_id,
                    target.to_lean(),
                    arg_count,
                    ret_count,
                    preserve_d_mask,
                    fmt_int(*addend)
                )
            } else if *preserve_d_mask != 0 {
                format!(
                    ".call26 {} ({}) {} {} {:#x}#8",
                    sym_id,
                    target.to_lean(),
                    arg_count,
                    ret_count,
                    preserve_d_mask
                )
            } else {
                format!(
                    ".call26 {} ({}) {} {}",
                    sym_id,
                    target.to_lean(),
                    arg_count,
                    ret_count
                )
            }
        }
        RelocExpect::Call26Sret {
            sym_id,
            target,
            arg_count,
            ret_count,
            preserve_d_mask,
            addend,
        } => {
            if *addend != 0 {
                format!(
                    ".call26Sret {} ({}) {} {} {:#x}#8 {}",
                    sym_id,
                    target.to_lean(),
                    arg_count,
                    ret_count,
                    preserve_d_mask,
                    fmt_int(*addend)
                )
            } else if *preserve_d_mask != 0 {
                format!(
                    ".call26Sret {} ({}) {} {} {:#x}#8",
                    sym_id,
                    target.to_lean(),
                    arg_count,
                    ret_count,
                    preserve_d_mask
                )
            } else {
                format!(
                    ".call26Sret {} ({}) {} {}",
                    sym_id,
                    target.to_lean(),
                    arg_count,
                    ret_count
                )
            }
        }
        RelocExpect::Jump26 {
            sym_id,
            target,
            arg_count,
            addend,
        } => {
            if *addend != 0 {
                format!(
                    ".jump26 {} ({}) {} {}",
                    sym_id,
                    target.to_lean(),
                    arg_count,
                    fmt_int(*addend)
                )
            } else {
                format!(".jump26 {} ({}) {}", sym_id, target.to_lean(), arg_count)
            }
        }
        RelocExpect::Jump26Sret {
            sym_id,
            target,
            arg_count,
            addend,
        } => {
            if *addend != 0 {
                format!(
                    ".jump26Sret {} ({}) {} {}",
                    sym_id,
                    target.to_lean(),
                    arg_count,
                    fmt_int(*addend)
                )
            } else {
                format!(
                    ".jump26Sret {} ({}) {}",
                    sym_id,
                    target.to_lean(),
                    arg_count
                )
            }
        }
        RelocExpect::AdrpAdd {
            sym_id,
            target,
            addend,
            rd,
        } => format!(
            ".adrpAdd {} ({}) {} ({})",
            sym_id,
            target.to_lean(),
            fmt_int(*addend),
            fmt_reg(Reg::Gpr(*rd))
        ),
        RelocExpect::AdrpPage {
            sym_id,
            target,
            addend,
            rd,
        } => format!(
            ".adrpPage {} ({}) ({}) ({})",
            sym_id,
            target.to_lean(),
            addend,
            fmt_reg(*rd)
        ),
        RelocExpect::AddLo12 {
            sym_id,
            target,
            addend,
            rd,
            rn,
        } => format!(
            ".addLo12 {} ({}) ({}) ({}) ({})",
            sym_id,
            target.to_lean(),
            addend,
            fmt_reg(*rd),
            fmt_reg(*rn)
        ),
        RelocExpect::LdstLo12 {
            sym_id,
            target,
            addend,
            kind,
        } => format!(
            ".ldstLo12 {} ({}) ({}) {}",
            sym_id,
            target.to_lean(),
            addend,
            kind.to_lean().unwrap_or(".unknown")
        ),
        RelocExpect::GotPair { sym_id, target, rd } => format!(
            ".gotPair {} ({}) ({})",
            sym_id,
            target.to_lean(),
            fmt_reg(Reg::Gpr(*rd))
        ),
        RelocExpect::AdrGotPage { sym_id, target, rd } => format!(
            ".adrGotPage {} ({}) ({})",
            sym_id,
            target.to_lean(),
            fmt_reg(*rd)
        ),
        RelocExpect::Ld64GotLo12 {
            sym_id,
            target,
            rt,
            rn,
        } => format!(
            ".ld64GotLo12 {} ({}) ({}) ({})",
            sym_id,
            target.to_lean(),
            fmt_reg(*rt),
            fmt_reg(*rn)
        ),
        RelocExpect::Blr {
            arg_count,
            ret_count,
            preserve_d_mask,
        } => {
            if *preserve_d_mask != 0 {
                format!(".blr {} {} {:#x}#8", arg_count, ret_count, preserve_d_mask)
            } else {
                format!(".blr {} {}", arg_count, ret_count)
            }
        }
        RelocExpect::TailBr { arg_count } => format!(".tailBr {}", arg_count),
        RelocExpect::AdrAnchor { anchor_off } => format!(".adrAnchor {}", anchor_off),
        RelocExpect::JumpTable { cases } => {
            let entries: Vec<String> = cases
                .iter()
                .map(|(k, off)| format!("(0x{:x}#64, {})", k, off))
                .collect();
            format!(".jumpTable [{}]", entries.join(", "))
        }
        RelocExpect::SelfCall {
            sym_id,
            arg_count,
            ret_count,
            is_sret,
            preserve_d_mask,
        } => {
            if *preserve_d_mask != 0 {
                format!(
                    ".selfCall {} {} {} {} {:#x}#8",
                    sym_id, arg_count, ret_count, is_sret, preserve_d_mask
                )
            } else if *is_sret {
                format!(".selfCall {} {} {} true", sym_id, arg_count, ret_count)
            } else {
                format!(".selfCall {} {} {}", sym_id, arg_count, ret_count)
            }
        }
        RelocExpect::SelfTailCall {
            sym_id,
            arg_count,
            is_sret,
        } => {
            if *is_sret {
                format!(".selfTailCall {} {} true", sym_id, arg_count)
            } else {
                format!(".selfTailCall {} {}", sym_id, arg_count)
            }
        }
        RelocExpect::StackProbeLoop {
            lim_reg,
            step_pages,
            str_before_cmp,
        } => {
            format!(
                ".stackProbeLoop {}#5 {}#12 {}",
                lim_reg, step_pages, str_before_cmp
            )
        }
    }
}

fn fmt_fn_mach_inst(mi: &FnMachInst) -> String {
    match &mi.reloc {
        RelocExpect::None => format!("{{ inst := {} }}", fmt_instr(mi.inst)),
        r => format!("{{ inst := {}, reloc := {} }}", fmt_instr(mi.inst), fmt_reloc(r)),
    }
}

fn fmt_frame_region(r: &FrameRegion) -> String {
    match *r {
        FrameRegion::Alloca { id, off, sz } => format!(".alloca {} {} {}", id, off, sz),
        FrameRegion::Slot { id, off, width } => format!(".slot {} {} {}", id, off, width),
        FrameRegion::Pad { off, sz } => format!(".pad {} {}", off, sz),
    }
}

fn fmt_byte_list(bs: &[u8]) -> String {
    let parts: Vec<String> = bs.iter().map(|b| format!("0x{:02x}#8", b)).collect();
    format!("[{}]", parts.join(", "))
}

/// Emit a complete, standalone Lean 4 module for `--mode fn` with per-block `FnMachBlock` /
/// `BasicBlock` / byte-chunk definitions and `O(N)` per-block `decide +kernel` certificates
/// composed via `VDec.Lift.checkFnDecompiled_of_perBlock`.
///
/// When `emit_pure` is `true`, validates that `ir` is a pure, read-only, or state-passing
/// read-write function (acyclic or cyclic, with zero allocas and no calls) and appends readable
/// shallow Lean 4 definitions (`<fn>PureBlk*`/`<fn>Pure` for acyclic, or fuel-indexed `mutual`
/// `<fn>PureFuelBlk*`/`<fn>PureFuel` for cyclic) together with O(N) translation-validation
/// theorems.
/// Optional high-level / lens emission settings layered above `--mode fn` / `--emit-pure`.
/// When all optional flags are `false`, output is 100% byte-identical to Wave 3–6 `--emit-pure`.
#[derive(Debug, Clone, Default)]
pub struct FnEmitOptions<'a> {
    pub emit_pure: bool,
    pub emit_monadic: bool,
    pub emit_high: bool,
    pub emit_lenses: bool,
    pub dwarf_hints: Option<&'a crate::dwarf_hints::DwarfHints>,
    pub rodata: Option<&'a crate::atoms::RodataStore>,
    pub atom_relocs: Option<&'a [crate::atoms::ParsedReloc]>,
}

fn fmt_parsed_reloc_list(relocs: &[crate::atoms::ParsedReloc]) -> Option<String> {
    if relocs.is_empty() {
        return Some("[]".to_string());
    }
    let mut parts = Vec::with_capacity(relocs.len());
    for r in relocs {
        let tgt = r.target.as_ref()?;
        let kind = match &r.kind {
            crate::atoms::RelocKind::Other(k) => format!(".{}", k),
            other => other.to_lean()?.to_string(),
        };
        parts.push(format!(
            "{{ offset := {:#x}, kind := {}, target := {}, addend := {} }}",
            r.offset,
            kind,
            tgt.to_lean(),
            fmt_int(r.addend)
        ));
    }
    Some(format!("[{}]", parts.join(", ")))
}

/// Emit a complete standalone Lean 4 module for `--mode fn`.
#[allow(dead_code)]
pub fn emit_fn_lean_module(
    cfg_emit: &EmitConfig<'_>,
    bytes: &[u8],
    mach: &FnMachCfg,
    hints: &FnHints,
    ir: &IrFn,
    emit_pure: bool,
) -> Result<String> {
    emit_fn_lean_module_with_options(
        cfg_emit,
        bytes,
        mach,
        hints,
        ir,
        &FnEmitOptions {
            emit_pure,
            ..Default::default()
        },
    )
}

/// Emit a complete standalone Lean 4 module for `--mode fn` with optional `--emit-pure`,
/// `--emit-high`, and `--emit-lenses` layers.
pub fn emit_fn_lean_module_with_options(
    cfg_emit: &EmitConfig<'_>,
    bytes: &[u8],
    mach: &FnMachCfg,
    hints: &FnHints,
    ir: &IrFn,
    opts: &FnEmitOptions<'_>,
) -> Result<String> {
    let emit_pure = opts.emit_pure;
    if opts.emit_high && !emit_pure {
        anyhow::bail!("--emit-high requires --emit-pure");
    }
    let pure_output = if emit_pure {
        Some(crate::pure_emit::emit_pure_section(cfg_emit.fn_name, ir)?)
    } else {
        None
    };
    let default_hints = crate::dwarf_hints::DwarfHints::default();
    let dwarf_hints = opts.dwarf_hints.unwrap_or(&default_hints);
    let monadic_output = if opts.emit_monadic {
        Some(crate::monadic_emit::emit_monadic_section(
            cfg_emit.fn_name,
            ir,
            dwarf_hints,
        )?)
    } else {
        None
    };
    let lenses_section = if opts.emit_lenses {
        crate::lens_emit::emit_lenses_section(dwarf_hints)
    } else {
        String::new()
    };
    let high_section = if opts.emit_high {
        let high_opts = crate::high_emit::HighEmitOptions {
            hints: dwarf_hints,
            emit_lenses: opts.emit_lenses,
            rodata: opts.rodata.map(|r| (r, mach.sym_sigs.as_slice())),
        };
        crate::high_emit::emit_high_section(cfg_emit.fn_name, ir, &high_opts)?
    } else {
        String::new()
    };

    let mut s = String::new();
    let mut seen_imps: Vec<&str> = vec![
        "ProofLib.VDec.Lift.FnSound",
        "ProofLib.VDec.Lift.FnCert",
        cfg_emit.atom_import.trim(),
    ];
    if let Some(ref po) = pure_output {
        seen_imps.push(po.import_module);
    }
    let mut extra_imp_block = String::new();
    if let Some(ref mo) = monadic_output {
        if !seen_imps.contains(&mo.import_module) {
            seen_imps.push(mo.import_module);
            writeln!(extra_imp_block, "public import {}", mo.import_module).unwrap();
        }
    }
    if opts.emit_high {
        for imp in [
            "ProofLib.VDec.High.Fuse",
            "ProofLib.VDec.High.Norm",
            "ProofLib.VDec.High.Control",
        ] {
            if !seen_imps.contains(&imp) {
                seen_imps.push(imp);
                writeln!(extra_imp_block, "public import {}", imp).unwrap();
            }
        }
        for imp in crate::high_emit::required_high_imports(&high_section) {
            if !seen_imps.contains(&imp) {
                seen_imps.push(imp);
                writeln!(extra_imp_block, "public import {}", imp).unwrap();
            }
        }
    }
    if opts.emit_lenses {
        let imp = "ProofLib.VDec.High.Lens";
        if !seen_imps.contains(&imp) {
            seen_imps.push(imp);
            writeln!(extra_imp_block, "public import {}", imp).unwrap();
        }
    }
    for imp in cfg_emit.extra_imports {
        let trimmed = imp.trim();
        if !trimmed.is_empty() && !seen_imps.contains(&trimmed) {
            seen_imps.push(trimmed);
            writeln!(extra_imp_block, "public import {}", trimmed).unwrap();
        }
    }
    let pure_imp_line = match &pure_output {
        Some(po) => format!("public import {}\n", po.import_module),
        None => String::new(),
    };
    let mut opens: Vec<&str> = vec!["Arm64", "Carbon", "Carbon.ObjLink", "VDec.IR", "VDec.Lift"];
    if emit_pure || opts.emit_monadic {
        opens.push("VDec.Extract");
    }
    if opts.emit_high || opts.emit_lenses {
        opens.push("VDec.High");
    }
    for ns in cfg_emit.extra_opens {
        let trimmed = ns.trim();
        if !trimmed.is_empty() && !opens.contains(&trimmed) {
            opens.push(trimmed);
        }
    }
    let open_line = opens.join(" ");

    writeln!(
        s,
        r#"/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
{pure_imp_line}public import {atom_import}
{extra_imp_block}
/-!
# Decompiled `LowIR` + Translation Certificate for `{fn_name}` (`{debug_name}`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

namespace {ns}

open {open_line}
"#,
        pure_imp_line = pure_imp_line,
        atom_import = cfg_emit.atom_import,
        extra_imp_block = extra_imp_block,
        fn_name = cfg_emit.fn_name,
        debug_name = cfg_emit.debug_name,
        ns = cfg_emit.namespace,
        open_line = open_line,
    )
    .unwrap();

    if !mach.sym_sigs.is_empty() {
        for sig in &mach.sym_sigs {
            writeln!(
                s,
                "-- SymId {}: {} ({} args -> {} rets)",
                sig.sym_id, sig.target, sig.arg_count, sig.ret_count
            )
            .unwrap();
        }
        writeln!(s).unwrap();
    }

    // 1. Per-block byte chunks & FnMachBlock definitions
    let mut cursor = 0usize;
    let mut chunk_entries: Vec<(Vec<u8>, usize)> = Vec::with_capacity(mach.blocks.len());
    for (bi, b) in mach.blocks.iter().enumerate() {
        let gap = if b.start_off > cursor {
            bytes[cursor..b.start_off].to_vec()
        } else {
            Vec::new()
        };
        let blk_end = b.start_off + b.total_byte_len();
        let blk_bytes = &bytes[b.start_off..blk_end];
        cursor = blk_end;
        chunk_entries.push((gap, bi));

        writeln!(
            s,
            "private def {}_blkBytes_{} : List (BitVec 8) :=\n  {}\n",
            cfg_emit.fn_name,
            bi,
            fmt_byte_list(blk_bytes)
        )
        .unwrap();

        writeln!(
            s,
            "@[expose] def {}_blk_{} : FnMachBlock :=",
            cfg_emit.fn_name, bi
        )
        .unwrap();
        writeln!(s, "  {{ startOff := {},", b.start_off).unwrap();
        writeln!(s, "    insts := [").unwrap();
        for (ii, mi) in b.insts.iter().enumerate() {
            let comma = if ii + 1 < b.insts.len() { "," } else { "" };
            writeln!(s, "      {}{}", fmt_fn_mach_inst(mi), comma).unwrap();
        }
        writeln!(s, "    ],").unwrap();
        match (&b.term, b.is_unreachable) {
            (None, true) => writeln!(s, "    term := none,\n    isUnreachable := true }}\n").unwrap(),
            (None, false) => writeln!(s, "    term := none }}\n").unwrap(),
            (Some(t), _) => writeln!(s, "    term := some {} }}\n", fmt_fn_mach_inst(t)).unwrap(),
        }
    }
    let tail_bytes = if cursor < bytes.len() {
        &bytes[cursor..]
    } else {
        &[]
    };

    // 2. FnMachCFG
    writeln!(s, "@[expose] def {}MachCFG : FnMachCFG :=", cfg_emit.fn_name).unwrap();
    writeln!(s, "  {{ entry := {},", mach.entry).unwrap();
    if mach.entry_off != 0 {
        writeln!(s, "    entryOff := {},", mach.entry_off).unwrap();
    }
    let sig_strs: Vec<String> = mach
        .sym_sigs
        .iter()
        .map(|cs| format!("({}, {}, {})", cs.target.to_lean(), cs.arg_count, cs.ret_count))
        .collect();
    writeln!(s, "    symSigs := [{}],", sig_strs.join(", ")).unwrap();
    if !mach.sret_syms.is_empty() {
        let sret_strs: Vec<String> = mach.sret_syms.iter().map(|id| id.to_string()).collect();
        writeln!(s, "    sretSyms := [{}],", sret_strs.join(", ")).unwrap();
    }
    let blk_names: Vec<String> = (0..mach.blocks.len())
        .map(|bi| format!("{}_blk_{}", cfg_emit.fn_name, bi))
        .collect();
    writeln!(s, "    blocks := [{}] }}\n", blk_names.join(", ")).unwrap();

    // 2. FnHints
    writeln!(s, "@[expose] def {}Hints : FnHints :=", cfg_emit.fn_name).unwrap();
    writeln!(s, "  {{ layout := {{").unwrap();
    writeln!(s, "      frameSize := {},", hints.layout.frame_size).unwrap();
    writeln!(s, "      maxCalleeStack := {},", hints.layout.max_callee_stack).unwrap();
    let reg_strs: Vec<String> = hints.layout.regions.iter().map(fmt_frame_region).collect();
    writeln!(s, "      regions := [{}] }},", reg_strs.join(", ")).unwrap();
    writeln!(s, "    blockIns := [").unwrap();
    for (bi, bin) in hints.block_ins.iter().enumerate() {
        let sym_str = bin
            .sym_locs
            .iter()
            .map(|(l, sv)| format!("({}, {})", fmt_loc(*l), fmt_sym_val(sv)))
            .collect::<Vec<_>>()
            .join(", ");
        let ssa_str = bin
            .ssa_locs
            .iter()
            .map(|(l, ty)| format!("({}, {})", fmt_loc(*l), fmt_ir_ty(*ty)))
            .collect::<Vec<_>>()
            .join(", ");
        let comma = if bi + 1 < hints.block_ins.len() { "," } else { "" };
        let d_saved_str = if bin.d_saved == 0xff {
            String::new()
        } else {
            format!(", dSaved := 0x{:02x}#8", bin.d_saved)
        };
        writeln!(
            s,
            "      {{ spOff := {}, symLocs := [{}], ssaLocs := [{}], hasFlags := {}{} }}{}",
            fmt_int(bin.sp_off),
            sym_str,
            ssa_str,
            bin.has_flags,
            d_saved_str,
            comma
        )
        .unwrap();
    }
    let ret_str = hints
        .ret_regs
        .iter()
        .map(|(r, ty)| format!("({}, {})", fmt_reg(*r), fmt_ir_ty(*ty)))
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(s, "    ],").unwrap();
    writeln!(s, "    retRegs := [{}] }}\n", ret_str).unwrap();

    // 4. Per-block BasicBlock definitions & IRFn
    for (bi, blk) in ir.blocks.iter().enumerate() {
        let bin = &hints.block_ins[bi];
        let mut param_parts: Vec<String> = bin
            .ssa_locs
            .iter()
            .enumerate()
            .map(|(idx, (l, _))| match l {
                Loc::Gpr(g) => format!("%{}=x{}", idx, g),
                Loc::Vreg(v) => format!("%{}=v{}", idx, v),
                Loc::Slot(sid) => format!("%{}=slot{}", idx, sid),
            })
            .collect();
        if bin.has_flags {
            param_parts.push(format!("%{}=flags", bin.ssa_locs.len()));
        }
        writeln!(
            s,
            "-- Block {} ({})",
            blk.id,
            if param_parts.is_empty() {
                "no params".to_string()
            } else {
                param_parts.join(", ")
            }
        )
        .unwrap();
        writeln!(
            s,
            "@[expose] def {}_ir_{} : BasicBlock :=",
            cfg_emit.fn_name, bi
        )
        .unwrap();
        writeln!(
            s,
            "  {{ params := [{}],",
            blk.params
                .iter()
                .map(|t| fmt_param_ty(*t))
                .collect::<Vec<_>>()
                .join(", ")
        )
        .unwrap();
        writeln!(s, "    ops := [").unwrap();
        let mut ssa_id = blk.params.len();
        for (oi, op) in blk.ops.iter().enumerate() {
            let comma = if oi + 1 < blk.ops.len() { "," } else { "" };
            let tag = match op {
                Op::Store { .. }
                | Op::StoreD { .. }
                | Op::StoreQ { .. }
                | Op::StorePair64 { .. }
                | Op::StorePairQ { .. }
                | Op::StoreAtomic { .. } => "-- effect".to_string(),
                Op::LoadPair64 { .. } | Op::LoadPairQ { .. } => {
                    let lo = ssa_id;
                    ssa_id += 2;
                    format!("-- %{}..%{}", lo, ssa_id - 1)
                }
                Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => {
                    if *ret_count == 0 {
                        "-- call (void)".to_string()
                    } else if *ret_count == 1 {
                        let cur = ssa_id;
                        ssa_id += 1;
                        format!("-- %{}", cur)
                    } else {
                        let lo = ssa_id;
                        ssa_id += *ret_count;
                        format!("-- %{}..%{}", lo, ssa_id - 1)
                    }
                }
                _ => {
                    let cur = ssa_id;
                    ssa_id += 1;
                    format!("-- %{}", cur)
                }
            };
            writeln!(s, "      {}{}  {}", fmt_op(op), comma, tag).unwrap();
        }
        writeln!(s, "    ],").unwrap();
        writeln!(s, "    term := {} }}\n", fmt_term(&blk.term)).unwrap();
    }

    writeln!(s, "@[expose] def {}IR : IRFn :=", cfg_emit.fn_name).unwrap();
    writeln!(s, "  {{ name := \"\",").unwrap();
    writeln!(s, "    entry := {},", ir.entry).unwrap();
    writeln!(
        s,
        "    params := [{}],",
        ir.params
            .iter()
            .map(|t| fmt_param_ty(*t))
            .collect::<Vec<_>>()
            .join(", ")
    )
    .unwrap();
    writeln!(
        s,
        "    retTys := [{}],",
        ir.ret_tys
            .iter()
            .map(|t| fmt_param_ty(*t))
            .collect::<Vec<_>>()
            .join(", ")
    )
    .unwrap();
    writeln!(s, "    allocas := {},", fmt_nat_list(&ir.allocas)).unwrap();
    let ir_names: Vec<String> = (0..ir.blocks.len())
        .map(|bi| format!("{}_ir_{}", cfg_emit.fn_name, bi))
        .collect();
    writeln!(s, "    blocks := [{}] }}\n", ir_names.join(", ")).unwrap();

    // 5. Compact certificate metadata + per-block decide +kernel certificates
    let offs_str = mach
        .blocks
        .iter()
        .map(|b| b.start_off.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(
        s,
        "private def {}BlockOffs : List Nat := [{}]\n",
        cfg_emit.fn_name, offs_str
    )
    .unwrap();
    let chunk_strs: Vec<String> = chunk_entries
        .iter()
        .map(|(gap, bi)| format!("({}, {}_blkBytes_{})", fmt_byte_list(gap), cfg_emit.fn_name, bi))
        .collect();
    writeln!(
        s,
        "private def {}Chunks : List (List (BitVec 8) × List (BitVec 8)) :=\n  [{}]\n",
        cfg_emit.fn_name,
        chunk_strs.join(", ")
    )
    .unwrap();
    writeln!(
        s,
        "private def {}Tail : List (BitVec 8) := {}\n",
        cfg_emit.fn_name,
        fmt_byte_list(tail_bytes)
    )
    .unwrap();
    writeln!(
        s,
        "private theorem {}_meta_ok :\n    checkFnCertMeta {} {}MachCFG {}Hints {}IR {}Chunks {}Tail {}BlockOffs = true := by\n  decide +kernel\n",
        cfg_emit.fn_name,
        cfg_emit.atom_expr,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        cfg_emit.fn_name
    )
    .unwrap();
    for bi in 0..mach.blocks.len() {
        writeln!(
            s,
            "private theorem {}_blk{}_mach :\n    checkFnMachBlockBytes {}.relocs {}_blkBytes_{} {}_blk_{} = true := by\n  decide +kernel",
            cfg_emit.fn_name,
            bi,
            cfg_emit.atom_expr,
            cfg_emit.fn_name,
            bi,
            cfg_emit.fn_name,
            bi
        )
        .unwrap();
        writeln!(
            s,
            "private theorem {}_blk{}_lift :\n    (liftFnBlockFast {}BlockOffs {}Hints {} {}_blk_{} == some {}_ir_{}) = true := by\n  decide +kernel",
            cfg_emit.fn_name,
            bi,
            cfg_emit.fn_name,
            cfg_emit.fn_name,
            bi,
            cfg_emit.fn_name,
            bi,
            cfg_emit.fn_name,
            bi
        )
        .unwrap();
    }
    writeln!(s).unwrap();

    let mut mach_chain = ".nil".to_string();
    let mut lift_chain = ".nil".to_string();
    for bi in (0..mach.blocks.len()).rev() {
        mach_chain = format!("(.cons {}_blk{}_mach {})", cfg_emit.fn_name, bi, mach_chain);
        lift_chain = format!("(.cons {}_blk{}_lift {})", cfg_emit.fn_name, bi, lift_chain);
    }
    let (chk_fn, chk_pb) = match (mach.has_got_relocs(), mach.entry_off != 0) {
        (true, false) => ("checkFnDecompiledGot", "checkFnDecompiledGot_of_perBlock"),
        (false, false) => ("checkFnDecompiled", "checkFnDecompiled_of_perBlock"),
        (true, true) => ("checkFnDecompiledGotAt", "checkFnDecompiledGotAtFor_of_perBlock .sysv"),
        (false, true) => ("checkFnDecompiledAt", "checkFnDecompiledAt_of_perBlock"),
    };
    writeln!(
        s,
        "theorem {}_decompiled :\n    {} {} {}MachCFG {}Hints {}IR = true :=\n  {} {}Chunks {}Tail {}BlockOffs {}_meta_ok\n    {}\n    {}\n",
        cfg_emit.fn_name,
        chk_fn,
        cfg_emit.atom_expr,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        chk_pb,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        mach_chain,
        lift_chain
    )
    .unwrap();
    writeln!(
        s,
        "theorem {}_all64 : {}Hints.allBlockIn64 = true := by\n  decide +kernel\n",
        cfg_emit.fn_name, cfg_emit.fn_name
    )
    .unwrap();
    if let Some(relocs) = opts.atom_relocs {
        if let Some(relocs_lean) = fmt_parsed_reloc_list(relocs) {
            writeln!(
                s,
                "theorem {}_relocs_eq : {}.relocs = {} := rfl\n",
                cfg_emit.fn_name, cfg_emit.atom_expr, relocs_lean
            )
            .unwrap();
        }
    }
    if let Some(po) = pure_output {
        s.push_str(&po.code);
    }
    if let Some(mo) = monadic_output {
        s.push_str(&mo.code);
    }
    if !lenses_section.is_empty() {
        s.push_str(&lenses_section);
    }
    if !high_section.is_empty() {
        s.push_str(&high_section);
    }
    writeln!(s, "end {}", cfg_emit.namespace).unwrap();
    Ok(s)
}

/// Output of `emit_fn_lean_sharded`: a tiny metadata module, independent parallel per-block
/// shards, and the top-level assembler module exposing the exact same public API as
/// `emit_fn_lean_module`.
pub struct ShardedLeanOutput {
    pub meta: String,
    pub shards: Vec<String>,
    pub top: String,
}

fn partition_blocks_balanced(mach: &FnMachCfg, num_shards: usize) -> Vec<Vec<usize>> {
    let n = mach.blocks.len();
    if n == 0 || num_shards <= 1 {
        return vec![(0..n).collect()];
    }
    let k = num_shards.min(n);
    let weights: Vec<usize> = mach.blocks.iter().map(|b| b.insts.len() + 1).collect();
    let total: usize = weights.iter().sum();
    let mut shards: Vec<Vec<usize>> = Vec::with_capacity(k);
    let mut bi = 0usize;
    let mut rem_weight = total;
    for s_idx in 0..k {
        let rem_shards = k - s_idx;
        let target = rem_weight.div_ceil(rem_shards);
        let mut cur = Vec::new();
        let mut cur_w = 0usize;
        while bi < n {
            let rem_blocks = n - bi;
            if !cur.is_empty() && rem_shards > 1 && (cur_w >= target || rem_blocks < rem_shards) {
                break;
            }
            cur.push(bi);
            cur_w += weights[bi];
            bi += 1;
            if rem_shards > 1 && n - bi < rem_shards - 1 {
                break;
            }
        }
        rem_weight = rem_weight.saturating_sub(cur_w);
        if !cur.is_empty() {
            shards.push(cur);
        }
    }
    while bi < n {
        if let Some(last) = shards.last_mut() {
            last.push(bi);
        }
        bi += 1;
    }
    shards
}

fn emit_fn_hints_def(s: &mut String, fn_name: &str, hints: &FnHints) {
    writeln!(s, "@[expose] def {}Hints : FnHints :=", fn_name).unwrap();
    writeln!(s, "  {{ layout := {{").unwrap();
    writeln!(s, "      frameSize := {},", hints.layout.frame_size).unwrap();
    writeln!(s, "      maxCalleeStack := {},", hints.layout.max_callee_stack).unwrap();
    let reg_strs: Vec<String> = hints.layout.regions.iter().map(fmt_frame_region).collect();
    writeln!(s, "      regions := [{}] }},", reg_strs.join(", ")).unwrap();
    writeln!(s, "    blockIns := [").unwrap();
    for (bi, bin) in hints.block_ins.iter().enumerate() {
        let sym_str = bin
            .sym_locs
            .iter()
            .map(|(l, sv)| format!("({}, {})", fmt_loc(*l), fmt_sym_val(sv)))
            .collect::<Vec<_>>()
            .join(", ");
        let ssa_str = bin
            .ssa_locs
            .iter()
            .map(|(l, ty)| format!("({}, {})", fmt_loc(*l), fmt_ir_ty(*ty)))
            .collect::<Vec<_>>()
            .join(", ");
        let comma = if bi + 1 < hints.block_ins.len() { "," } else { "" };
        let d_saved_str = if bin.d_saved == 0xff {
            String::new()
        } else {
            format!(", dSaved := 0x{:02x}#8", bin.d_saved)
        };
        writeln!(
            s,
            "      {{ spOff := {}, symLocs := [{}], ssaLocs := [{}], hasFlags := {}{} }}{}",
            fmt_int(bin.sp_off),
            sym_str,
            ssa_str,
            bin.has_flags,
            d_saved_str,
            comma
        )
        .unwrap();
    }
    let ret_str = hints
        .ret_regs
        .iter()
        .map(|(r, ty)| format!("({}, {})", fmt_reg(*r), fmt_ir_ty(*ty)))
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(s, "    ],").unwrap();
    writeln!(s, "    retRegs := [{}] }}\n", ret_str).unwrap();
}

fn emit_fn_block_ir_def(
    s: &mut String,
    fn_name: &str,
    bi: usize,
    bin: &crate::fn_lift::FnBlockInHint,
    blk: &crate::lift::BasicBlock,
) {
    let mut param_parts: Vec<String> = bin
        .ssa_locs
        .iter()
        .enumerate()
        .map(|(idx, (l, _))| match l {
            Loc::Gpr(g) => format!("%{}=x{}", idx, g),
            Loc::Vreg(v) => format!("%{}=v{}", idx, v),
            Loc::Slot(sid) => format!("%{}=slot{}", idx, sid),
        })
        .collect();
    if bin.has_flags {
        param_parts.push(format!("%{}=flags", bin.ssa_locs.len()));
    }
    writeln!(
        s,
        "-- Block {} ({})",
        blk.id,
        if param_parts.is_empty() {
            "no params".to_string()
        } else {
            param_parts.join(", ")
        }
    )
    .unwrap();
    writeln!(s, "@[expose] def {}_ir_{} : BasicBlock :=", fn_name, bi).unwrap();
    writeln!(
        s,
        "  {{ params := [{}],",
        blk.params
            .iter()
            .map(|t| fmt_param_ty(*t))
            .collect::<Vec<_>>()
            .join(", ")
    )
    .unwrap();
    writeln!(s, "    ops := [").unwrap();
    let mut ssa_id = blk.params.len();
    for (oi, op) in blk.ops.iter().enumerate() {
        let comma = if oi + 1 < blk.ops.len() { "," } else { "" };
        let tag = match op {
            Op::Store { .. }
            | Op::StoreD { .. }
            | Op::StoreQ { .. }
            | Op::StorePair64 { .. }
            | Op::StorePairQ { .. }
            | Op::StoreAtomic { .. } => "-- effect".to_string(),
            Op::LoadPair64 { .. } | Op::LoadPairQ { .. } => {
                let lo = ssa_id;
                ssa_id += 2;
                format!("-- %{}..%{}", lo, ssa_id - 1)
            }
            Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => {
                if *ret_count == 0 {
                    "-- call (void)".to_string()
                } else if *ret_count == 1 {
                    let cur = ssa_id;
                    ssa_id += 1;
                    format!("-- %{}", cur)
                } else {
                    let lo = ssa_id;
                    ssa_id += *ret_count;
                    format!("-- %{}..%{}", lo, ssa_id - 1)
                }
            }
            _ => {
                let cur = ssa_id;
                ssa_id += 1;
                format!("-- %{}", cur)
            }
        };
        writeln!(s, "      {}{}  {}", fmt_op(op), comma, tag).unwrap();
    }
    writeln!(s, "    ],").unwrap();
    writeln!(s, "    term := {} }}\n", fmt_term(&blk.term)).unwrap();
}

/// Emit a parallel-buildable multi-module sharded Lean 4 certificate (`Meta.lean`,
/// `Shard0.lean`..`Shard{K-1}.lean`, and top-level `<Out>.lean`) so large straight-line or
/// loop-heavy functions build in parallel across Lake workers with bounded per-process RSS.
#[allow(dead_code)]
pub fn emit_fn_lean_sharded(
    cfg_emit: &EmitConfig<'_>,
    bytes: &[u8],
    mach: &FnMachCfg,
    hints: &FnHints,
    ir: &IrFn,
    emit_pure: bool,
    num_shards: usize,
) -> Result<ShardedLeanOutput> {
    emit_fn_lean_sharded_with_options(
        cfg_emit,
        bytes,
        mach,
        hints,
        ir,
        &FnEmitOptions {
            emit_pure,
            ..Default::default()
        },
        num_shards,
    )
}

/// Same as `emit_fn_lean_sharded`, supporting optional `--emit-high` and `--emit-lenses` layers.
pub fn emit_fn_lean_sharded_with_options(
    cfg_emit: &EmitConfig<'_>,
    bytes: &[u8],
    mach: &FnMachCfg,
    hints: &FnHints,
    ir: &IrFn,
    opts: &FnEmitOptions<'_>,
    num_shards: usize,
) -> Result<ShardedLeanOutput> {
    emit_fn_lean_sharded_with_module(
        cfg_emit,
        cfg_emit.namespace,
        bytes,
        mach,
        hints,
        ir,
        opts,
        num_shards,
    )
}

/// Same as `emit_fn_lean_sharded_with_options`, allowing the Lean module prefix of the emitted
/// `.Meta` / `.Shard{k}` files (`shard_mod_prefix`) to differ from `cfg_emit.namespace`.
pub fn emit_fn_lean_sharded_with_module(
    cfg_emit: &EmitConfig<'_>,
    shard_mod_prefix: &str,
    bytes: &[u8],
    mach: &FnMachCfg,
    hints: &FnHints,
    ir: &IrFn,
    opts: &FnEmitOptions<'_>,
    num_shards: usize,
) -> Result<ShardedLeanOutput> {
    let emit_pure = opts.emit_pure;
    if opts.emit_high && !emit_pure {
        anyhow::bail!("--emit-high requires --emit-pure");
    }
    let pure_output = if emit_pure {
        Some(crate::pure_emit::emit_pure_section_with_sharding(
            cfg_emit.fn_name,
            ir,
            true,
        )?)
    } else {
        None
    };
    let default_hints = crate::dwarf_hints::DwarfHints::default();
    let dwarf_hints = opts.dwarf_hints.unwrap_or(&default_hints);
    let monadic_output = if opts.emit_monadic {
        Some(crate::monadic_emit::emit_monadic_section_with_sharding(
            cfg_emit.fn_name,
            ir,
            dwarf_hints,
            true,
        )?)
    } else {
        None
    };
    let lenses_section = if opts.emit_lenses {
        crate::lens_emit::emit_lenses_section(dwarf_hints)
    } else {
        String::new()
    };
    let high_section = if opts.emit_high {
        let high_opts = crate::high_emit::HighEmitOptions {
            hints: dwarf_hints,
            emit_lenses: opts.emit_lenses,
            rodata: opts.rodata.map(|r| (r, mach.sym_sigs.as_slice())),
        };
        crate::high_emit::emit_high_section(cfg_emit.fn_name, ir, &high_opts)?
    } else {
        String::new()
    };

    let license = r#"/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/"#;

    let mut opens: Vec<&str> = vec!["Arm64", "Carbon", "Carbon.ObjLink", "VDec.IR", "VDec.Lift"];
    if emit_pure || opts.emit_monadic {
        opens.push("VDec.Extract");
    }
    if opts.emit_high || opts.emit_lenses {
        opens.push("VDec.High");
    }
    for ns in cfg_emit.extra_opens {
        let trimmed = ns.trim();
        if !trimmed.is_empty() && !opens.contains(&trimmed) {
            opens.push(trimmed);
        }
    }
    let open_line = opens.join(" ");

    let pure_imp_line = match &pure_output {
        Some(po) => format!("public import {}\n", po.import_module),
        None => String::new(),
    };
    let mut seen_imps: Vec<&str> = vec![
        "ProofLib.VDec.Lift.FnSound",
        "ProofLib.VDec.Lift.FnCert",
        cfg_emit.atom_import.trim(),
    ];
    if let Some(ref po) = pure_output {
        seen_imps.push(po.import_module);
    }
    let mut extra_imp_block = String::new();
    if let Some(ref mo) = monadic_output {
        if !seen_imps.contains(&mo.import_module) {
            seen_imps.push(mo.import_module);
            writeln!(extra_imp_block, "public import {}", mo.import_module).unwrap();
        }
    }
    if opts.emit_high {
        for imp in [
            "ProofLib.VDec.High.Fuse",
            "ProofLib.VDec.High.Norm",
            "ProofLib.VDec.High.Control",
        ] {
            if !seen_imps.contains(&imp) {
                seen_imps.push(imp);
                writeln!(extra_imp_block, "public import {}", imp).unwrap();
            }
        }
        for imp in crate::high_emit::required_high_imports(&high_section) {
            if !seen_imps.contains(&imp) {
                seen_imps.push(imp);
                writeln!(extra_imp_block, "public import {}", imp).unwrap();
            }
        }
    }
    if opts.emit_lenses {
        let imp = "ProofLib.VDec.High.Lens";
        if !seen_imps.contains(&imp) {
            seen_imps.push(imp);
            writeln!(extra_imp_block, "public import {}", imp).unwrap();
        }
    }
    for imp in cfg_emit.extra_imports {
        let trimmed = imp.trim();
        if !trimmed.is_empty() && !seen_imps.contains(&trimmed) {
            seen_imps.push(trimmed);
            writeln!(extra_imp_block, "public import {}", trimmed).unwrap();
        }
    }

    // Precompute per-block byte slices and inter-block gaps.
    let mut cursor = 0usize;
    let mut chunk_entries: Vec<(Vec<u8>, usize)> = Vec::with_capacity(mach.blocks.len());
    let mut blk_byte_slices: Vec<&[u8]> = Vec::with_capacity(mach.blocks.len());
    for (bi, b) in mach.blocks.iter().enumerate() {
        let gap = if b.start_off > cursor {
            bytes[cursor..b.start_off].to_vec()
        } else {
            Vec::new()
        };
        let blk_end = b.start_off + b.total_byte_len();
        blk_byte_slices.push(&bytes[b.start_off..blk_end]);
        cursor = blk_end;
        chunk_entries.push((gap, bi));
    }
    let tail_bytes = if cursor < bytes.len() {
        &bytes[cursor..]
    } else {
        &[]
    };

    // 1. Meta module (`<ns>.Meta`): offsets and lifting hints only.
    let mut meta = String::new();
    writeln!(
        meta,
        "{}\n\nmodule\n\npublic import ProofLib.VDec.Lift.FnCert\n\npublic section\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\n\nnamespace {}\n\nopen Arm64 Carbon Carbon.ObjLink VDec.IR VDec.Lift\n",
        license, cfg_emit.namespace
    )
    .unwrap();
    let offs_str = mach
        .blocks
        .iter()
        .map(|b| b.start_off.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(
        meta,
        "@[expose] def {}BlockOffs : List Nat := [{}]\n",
        cfg_emit.fn_name, offs_str
    )
    .unwrap();
    emit_fn_hints_def(&mut meta, cfg_emit.fn_name, hints);
    writeln!(meta, "end {}", cfg_emit.namespace).unwrap();

    // 2. Parallel shard modules (`<ns>.Shard0` .. `<ns>.Shard{K-1}`).
    let shard_ranges = partition_blocks_balanced(mach, num_shards);
    let mut shards: Vec<String> = Vec::with_capacity(shard_ranges.len());
    for (si, block_ids) in shard_ranges.iter().enumerate() {
        let mut sh = String::new();
        writeln!(
            sh,
            "{}\n\nmodule\n\npublic import ProofLib.VDec.Lift.FnCert\n{}public import {}\n{}public import {}.Meta\n\npublic section\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\n\nnamespace {}\n\nopen {}\n",
            license,
            pure_imp_line,
            cfg_emit.atom_import,
            extra_imp_block,
            shard_mod_prefix,
            cfg_emit.namespace,
            open_line
        )
        .unwrap();
        for &bi in block_ids {
            let b = &mach.blocks[bi];
            writeln!(
                sh,
                "@[expose] def {}_blkBytes_{} : List (BitVec 8) :=\n  {}\n",
                cfg_emit.fn_name,
                bi,
                fmt_byte_list(blk_byte_slices[bi])
            )
            .unwrap();
            writeln!(
                sh,
                "@[expose] def {}_blk_{} : FnMachBlock :=",
                cfg_emit.fn_name, bi
            )
            .unwrap();
            writeln!(sh, "  {{ startOff := {},", b.start_off).unwrap();
            writeln!(sh, "    insts := [").unwrap();
            for (ii, mi) in b.insts.iter().enumerate() {
                let comma = if ii + 1 < b.insts.len() { "," } else { "" };
                writeln!(sh, "      {}{}", fmt_fn_mach_inst(mi), comma).unwrap();
            }
            writeln!(sh, "    ],").unwrap();
            match (&b.term, b.is_unreachable) {
                (None, true) => writeln!(sh, "    term := none,\n    isUnreachable := true }}\n").unwrap(),
                (None, false) => writeln!(sh, "    term := none }}\n").unwrap(),
                (Some(t), _) => writeln!(sh, "    term := some {} }}\n", fmt_fn_mach_inst(t)).unwrap(),
            }
            emit_fn_block_ir_def(&mut sh, cfg_emit.fn_name, bi, &hints.block_ins[bi], &ir.blocks[bi]);
            writeln!(
                sh,
                "theorem {}_blk{}_mach :\n    checkFnMachBlockBytes {}.relocs {}_blkBytes_{} {}_blk_{} = true := by\n  decide +kernel\n",
                cfg_emit.fn_name,
                bi,
                cfg_emit.atom_expr,
                cfg_emit.fn_name,
                bi,
                cfg_emit.fn_name,
                bi
            )
            .unwrap();
            writeln!(
                sh,
                "theorem {}_blk{}_lift :\n    (liftFnBlockFast {}BlockOffs {}Hints {} {}_blk_{} == some {}_ir_{}) = true := by\n  decide +kernel\n",
                cfg_emit.fn_name,
                bi,
                cfg_emit.fn_name,
                cfg_emit.fn_name,
                bi,
                cfg_emit.fn_name,
                bi,
                cfg_emit.fn_name,
                bi
            )
            .unwrap();
            if let Some(step_code) = pure_output.as_ref().and_then(|po| po.shard_blks.get(&bi)) {
                sh.push_str(step_code);
            }
            if let Some(mstep_code) = monadic_output
                .as_ref()
                .and_then(|mo| mo.shard_blks.get(&bi))
            {
                sh.push_str(mstep_code);
            }
        }
        // Per-shard `ListForall2` slices so the top-level umbrella composes them via balanced
        // `ListForall2.append` (`O(log shards)` depth instead of `O(blocks)` nested `.cons` that
        // overflows Lean's default `maxRecDepth` on 300+ block functions).
        let sh_chunks: Vec<String> = block_ids
            .iter()
            .map(|&bi| {
                let (ref gap, _) = chunk_entries[bi];
                format!("({}, {}_blkBytes_{})", fmt_byte_list(gap), cfg_emit.fn_name, bi)
            })
            .collect();
        let sh_blks: Vec<String> = block_ids
            .iter()
            .map(|&bi| format!("{}_blk_{}", cfg_emit.fn_name, bi))
            .collect();
        let sh_zip_blks: Vec<String> = block_ids
            .iter()
            .map(|&bi| format!("({}_blk_{}, {})", cfg_emit.fn_name, bi, bi))
            .collect();
        let sh_irs: Vec<String> = block_ids
            .iter()
            .map(|&bi| format!("{}_ir_{}", cfg_emit.fn_name, bi))
            .collect();
        let mut sh_mach_chain = ".nil".to_string();
        let mut sh_lift_chain = ".nil".to_string();
        for &bi in block_ids.iter().rev() {
            sh_mach_chain = format!("(.cons {}_blk{}_mach {})", cfg_emit.fn_name, bi, sh_mach_chain);
            sh_lift_chain = format!("(.cons {}_blk{}_lift {})", cfg_emit.fn_name, bi, sh_lift_chain);
        }
        writeln!(
            sh,
            "theorem {}_shard{}_mach :\n    ListForall2 (fun (p : List (BitVec 8) × List (BitVec 8)) (b : FnMachBlock) => checkFnMachBlockBytes {}.relocs p.2 b = true)\n      [{}] [{}] :=\n  {}\n",
            cfg_emit.fn_name,
            si,
            cfg_emit.atom_expr,
            sh_chunks.join(", "),
            sh_blks.join(", "),
            sh_mach_chain
        )
        .unwrap();
        writeln!(
            sh,
            "theorem {}_shard{}_lift :\n    ListForall2 (fun (p : FnMachBlock × Nat) (ir : BasicBlock) => (liftFnBlockFast {}BlockOffs {}Hints p.2 p.1 .sysv == some ir) = true)\n      [{}] [{}] :=\n  {}\n",
            cfg_emit.fn_name,
            si,
            cfg_emit.fn_name,
            cfg_emit.fn_name,
            sh_zip_blks.join(", "),
            sh_irs.join(", "),
            sh_lift_chain
        )
        .unwrap();
        writeln!(sh, "end {}", cfg_emit.namespace).unwrap();
        shards.push(sh);
    }

    // 3. Top-level assembler module (`<shard_mod_prefix>`).
    let mut shard_imps = format!("public import {}.Meta\n", shard_mod_prefix);
    for si in 0..shards.len() {
        writeln!(shard_imps, "public import {}.Shard{}", shard_mod_prefix, si).unwrap();
    }
    let mut top = String::new();
    writeln!(
        top,
        "{}\n\nmodule\n\npublic import ProofLib.VDec.Lift.FnSound\npublic import ProofLib.VDec.Lift.FnCert\n{}public import {}\n{}{}\n/-!\n# Decompiled `LowIR` + Translation Certificate for `{}` (`{}`)\n\nAuto-generated deterministically by `tools/arm64-decompile --mode fn --shards {}`.\nTranslation soundness is certified by the Lean kernel via `decide +kernel`\nagainst `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.\n-/\n\npublic section\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\n\nnamespace {}\n\nopen {}\n",
        license,
        pure_imp_line,
        cfg_emit.atom_import,
        extra_imp_block,
        shard_imps,
        cfg_emit.fn_name,
        cfg_emit.debug_name,
        shards.len(),
        cfg_emit.namespace,
        open_line
    )
    .unwrap();

    if !mach.sym_sigs.is_empty() {
        for sig in &mach.sym_sigs {
            writeln!(
                top,
                "-- SymId {}: {} ({} args -> {} rets)",
                sig.sym_id, sig.target, sig.arg_count, sig.ret_count
            )
            .unwrap();
        }
        writeln!(top).unwrap();
    }

    writeln!(top, "@[expose] def {}MachCFG : FnMachCFG :=", cfg_emit.fn_name).unwrap();
    writeln!(top, "  {{ entry := {},", mach.entry).unwrap();
    if mach.entry_off != 0 {
        writeln!(top, "    entryOff := {},", mach.entry_off).unwrap();
    }
    let sig_strs: Vec<String> = mach
        .sym_sigs
        .iter()
        .map(|cs| format!("({}, {}, {})", cs.target.to_lean(), cs.arg_count, cs.ret_count))
        .collect();
    writeln!(top, "    symSigs := [{}],", sig_strs.join(", ")).unwrap();
    if !mach.sret_syms.is_empty() {
        let sret_strs: Vec<String> = mach.sret_syms.iter().map(|id| id.to_string()).collect();
        writeln!(top, "    sretSyms := [{}],", sret_strs.join(", ")).unwrap();
    }
    let blk_names: Vec<String> = (0..mach.blocks.len())
        .map(|bi| format!("{}_blk_{}", cfg_emit.fn_name, bi))
        .collect();
    writeln!(top, "    blocks := [{}] }}\n", blk_names.join(", ")).unwrap();

    writeln!(top, "@[expose] def {}IR : IRFn :=", cfg_emit.fn_name).unwrap();
    writeln!(top, "  {{ name := \"\",").unwrap();
    writeln!(top, "    entry := {},", ir.entry).unwrap();
    writeln!(
        top,
        "    params := [{}],",
        ir.params
            .iter()
            .map(|t| fmt_param_ty(*t))
            .collect::<Vec<_>>()
            .join(", ")
    )
    .unwrap();
    writeln!(
        top,
        "    retTys := [{}],",
        ir.ret_tys
            .iter()
            .map(|t| fmt_param_ty(*t))
            .collect::<Vec<_>>()
            .join(", ")
    )
    .unwrap();
    writeln!(top, "    allocas := {},", fmt_nat_list(&ir.allocas)).unwrap();
    let ir_names: Vec<String> = (0..ir.blocks.len())
        .map(|bi| format!("{}_ir_{}", cfg_emit.fn_name, bi))
        .collect();
    writeln!(top, "    blocks := [{}] }}\n", ir_names.join(", ")).unwrap();

    let chunk_strs: Vec<String> = chunk_entries
        .iter()
        .map(|(gap, bi)| format!("({}, {}_blkBytes_{})", fmt_byte_list(gap), cfg_emit.fn_name, bi))
        .collect();
    writeln!(
        top,
        "private def {}Chunks : List (List (BitVec 8) × List (BitVec 8)) :=\n  [{}]\n",
        cfg_emit.fn_name,
        chunk_strs.join(", ")
    )
    .unwrap();
    writeln!(
        top,
        "private def {}Tail : List (BitVec 8) := {}\n",
        cfg_emit.fn_name,
        fmt_byte_list(tail_bytes)
    )
    .unwrap();
    writeln!(
        top,
        "private theorem {}_meta_ok :\n    checkFnCertMeta {} {}MachCFG {}Hints {}IR {}Chunks {}Tail {}BlockOffs = true := by\n  decide +kernel\n",
        cfg_emit.fn_name,
        cfg_emit.atom_expr,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        cfg_emit.fn_name
    )
    .unwrap();

    fn fold_forall2_append(items: &[String]) -> String {
        match items.len() {
            0 => ".nil".to_string(),
            1 => items[0].clone(),
            n => {
                let mid = n / 2;
                format!(
                    "(ListForall2.append {} {})",
                    fold_forall2_append(&items[..mid]),
                    fold_forall2_append(&items[mid..])
                )
            }
        }
    }
    let shard_mach_names: Vec<String> = (0..shards.len())
        .map(|si| format!("{}_shard{}_mach", cfg_emit.fn_name, si))
        .collect();
    let shard_lift_names: Vec<String> = (0..shards.len())
        .map(|si| format!("{}_shard{}_lift", cfg_emit.fn_name, si))
        .collect();
    let mach_chain = fold_forall2_append(&shard_mach_names);
    let lift_chain = fold_forall2_append(&shard_lift_names);
    let (chk_fn, chk_pb) = match (mach.has_got_relocs(), mach.entry_off != 0) {
        (true, false) => ("checkFnDecompiledGot", "checkFnDecompiledGot_of_perBlock"),
        (false, false) => ("checkFnDecompiled", "checkFnDecompiled_of_perBlock"),
        (true, true) => ("checkFnDecompiledGotAt", "checkFnDecompiledGotAtFor_of_perBlock .sysv"),
        (false, true) => ("checkFnDecompiledAt", "checkFnDecompiledAt_of_perBlock"),
    };
    if mach.blocks.len() > 128 {
        writeln!(top, "set_option maxRecDepth 4096 in").unwrap();
    }
    writeln!(
        top,
        "theorem {}_decompiled :\n    {} {} {}MachCFG {}Hints {}IR = true :=\n  {} {}Chunks {}Tail {}BlockOffs {}_meta_ok\n    {}\n    {}\n",
        cfg_emit.fn_name,
        chk_fn,
        cfg_emit.atom_expr,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        chk_pb,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        cfg_emit.fn_name,
        mach_chain,
        lift_chain
    )
    .unwrap();
    writeln!(
        top,
        "theorem {}_all64 : {}Hints.allBlockIn64 = true := by\n  decide +kernel\n",
        cfg_emit.fn_name, cfg_emit.fn_name
    )
    .unwrap();
    if let Some(relocs) = opts.atom_relocs {
        if let Some(relocs_lean) = fmt_parsed_reloc_list(relocs) {
            writeln!(
                top,
                "theorem {}_relocs_eq : {}.relocs = {} := rfl\n",
                cfg_emit.fn_name, cfg_emit.atom_expr, relocs_lean
            )
            .unwrap();
        }
    }
    if let Some(po) = pure_output {
        top.push_str(&po.code);
    }
    if let Some(mo) = monadic_output {
        top.push_str(&mo.code);
    }
    if !lenses_section.is_empty() {
        top.push_str(&lenses_section);
    }
    if !high_section.is_empty() {
        top.push_str(&high_section);
    }
    writeln!(top, "end {}", cfg_emit.namespace).unwrap();

    Ok(ShardedLeanOutput { meta, shards, top })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decode::Instr;
    use crate::fn_lift::{FnBlockInHint, FnMachBlock, FnMachInst, FrameLayout, RelocExpect};
    use crate::lift::BasicBlock;

    #[test]
    fn shards_monadic_blocks_across_shards_2() {
        let blk0 = FnMachBlock {
            start_off: 0,
            insts: vec![FnMachInst {
                inst: Instr::Nop,
                reloc: RelocExpect::None,
            }],
            term: None,
            is_unreachable: false,
        };
        let blk1 = FnMachBlock {
            start_off: 4,
            insts: vec![FnMachInst {
                inst: Instr::Nop,
                reloc: RelocExpect::None,
            }],
            term: None,
            is_unreachable: false,
        };
        let mach = FnMachCfg {
            entry: 0,
            entry_off: 0,
            blocks: vec![blk0, blk1],
            sym_sigs: vec![],
            sret_syms: vec![],
        };
        let hints = FnHints {
            layout: FrameLayout {
                frame_size: 16,
                max_callee_stack: 0,
                regions: vec![],
            },
            block_ins: vec![
                FnBlockInHint {
                    sp_off: 0,
                    sym_locs: vec![],
                    ssa_locs: vec![(Loc::Gpr(0), IrTy::I64)],
                    has_flags: false,
                    d_saved: 0xff,
                },
                FnBlockInHint {
                    sp_off: 0,
                    sym_locs: vec![],
                    ssa_locs: vec![(Loc::Gpr(0), IrTy::I64)],
                    has_flags: false,
                    d_saved: 0xff,
                },
            ],
            ret_regs: vec![(Reg::Gpr(0), IrTy::I64)],
        };
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![8],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::AllocaAddr(0, 0), vec![]),
                        Op::Store {
                            width: MemWidth::X64,
                            addr: 0,
                            val: 1,
                        },
                    ],
                    term: Term::Jump {
                        target: 1,
                        args: vec![0],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![Op::Load {
                        width: MemWidth::X64,
                        signed: false,
                        out64: true,
                        addr: 0,
                    }],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let bytes = vec![0x1f, 0x20, 0x03, 0xd5, 0x1f, 0x20, 0x03, 0xd5];
        let cfg_emit = EmitConfig {
            namespace: "TestPkg.ShardedMonadic",
            atom_import: "TestPkg.Atoms",
            atom_expr: "testAtom",
            fn_name: "testFn",
            debug_name: ".text.testFn",
            extra_imports: &[],
            extra_opens: &[],
        };
        let sharded = emit_fn_lean_sharded_with_options(
            &cfg_emit,
            &bytes,
            &mach,
            &hints,
            &ir,
            &FnEmitOptions {
                emit_pure: false,
                emit_monadic: true,
                emit_high: false,
                emit_lenses: false,
                dwarf_hints: None,
                rodata: None,
                atom_relocs: None,
            },
            2,
        )
        .unwrap();

        assert_eq!(sharded.shards.len(), 2);
        assert!(sharded.shards[0].contains("public import ProofLib.VDec.Extract.MonadicBridge"));
        assert!(sharded.shards[0].contains("def testFnMonadicBlk0Step"));
        assert!(sharded.shards[0].contains("theorem testFnMonadicBlk0Step_eq (irFn : IRFn)"));
        assert!(sharded.shards[1].contains("def testFnMonadicBlk1Step"));
        assert!(sharded.shards[1].contains("theorem testFnMonadicBlk1Step_eq (irFn : IRFn)"));
        assert!(sharded.top.contains("def testFnMonadicBlk0"));
        assert!(sharded.top.contains("testFnMonadicBlk0Step_eq testFnIR rfl"));
        assert!(!sharded.top.contains("evalMonadicOps_load_step"));
        assert!(!sharded.top.contains("evalMonadicOps_store_step"));
    }

    #[test]
    fn high_emit_threads_rodata_and_adds_norm_and_conditional_imports() {
        use crate::atoms::{RodataStore, TargetRef};
        use crate::fn_lift::CallSig;

        let blk0 = FnMachBlock {
            start_off: 0,
            insts: vec![FnMachInst {
                inst: Instr::Nop,
                reloc: RelocExpect::None,
            }],
            term: None,
            is_unreachable: false,
        };
        let mach = FnMachCfg {
            entry: 0,
            entry_off: 0,
            blocks: vec![blk0],
            sym_sigs: vec![CallSig {
                sym_id: 0,
                target: TargetRef::Atom {
                    id_expr: "TestPkg.kConstAtomId".to_string(),
                    sec_off: 0,
                },
                arg_count: 0,
                ret_count: 0,
                uses_sret: false,
                sret_override: None,
            }],
            sret_syms: vec![],
        };
        let hints = FnHints {
            layout: FrameLayout {
                frame_size: 16,
                max_callee_stack: 0,
                regions: vec![],
            },
            block_ins: vec![FnBlockInHint {
                sp_off: 0,
                sym_locs: vec![],
                ssa_locs: vec![(Loc::Gpr(0), IrTy::I64)],
                has_flags: false,
                d_saved: 0xff,
            }],
            ret_regs: vec![(Reg::Gpr(0), IrTy::I64)],
        };
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![ParamTy::I64],
                ops: vec![
                    Op::Pure(PureOp::SymAddr(0, 0), vec![]),
                    Op::Load {
                        width: MemWidth::W32,
                        signed: false,
                        out64: true,
                        addr: 0,
                    },
                    Op::Pure(PureOp::Add64, vec![2, 0]),
                ],
                term: Term::Ret(vec![0]),
            }],
        };
        let bytes = vec![0x1f, 0x20, 0x03, 0xd5];
        let cfg_emit = EmitConfig {
            namespace: "TestPkg.HighImports",
            atom_import: "TestPkg.Atoms",
            atom_expr: "testAtom",
            fn_name: "roFn",
            debug_name: ".text.roFn",
            extra_imports: &[],
            extra_opens: &[],
        };

        let mut store = RodataStore::default();
        store.insert_rodata("kConst", vec![0x2a, 0x00, 0x00, 0x00]);

        // With rodata: Norm + Rodata imported, NatLoops/StoreCoalesce omitted.
        let unsharded_ro = emit_fn_lean_module_with_options(
            &cfg_emit,
            &bytes,
            &mach,
            &hints,
            &ir,
            &FnEmitOptions {
                emit_pure: true,
                emit_monadic: false,
                emit_high: true,
                emit_lenses: false,
                dwarf_hints: None,
                rodata: Some(&store),
                atom_relocs: None,
            },
        )
        .unwrap();
        assert!(unsharded_ro.contains("public import ProofLib.VDec.High.Norm"));
        assert!(unsharded_ro.contains("public import ProofLib.VDec.High.Rodata"));
        assert!(!unsharded_ro.contains("public import ProofLib.VDec.High.NatLoops"));
        assert!(!unsharded_ro.contains("public import ProofLib.VDec.High.StoreCoalesce"));
        assert!(unsharded_ro.contains("VDec.High.RodataTablesOk"));

        // Sharded path with rodata also threads rodata and emits conditional imports in top.
        let sharded_ro = emit_fn_lean_sharded_with_options(
            &cfg_emit,
            &bytes,
            &mach,
            &hints,
            &ir,
            &FnEmitOptions {
                emit_pure: true,
                emit_monadic: false,
                emit_high: true,
                emit_lenses: false,
                dwarf_hints: None,
                rodata: Some(&store),
                atom_relocs: None,
            },
            1,
        )
        .unwrap();
        assert!(sharded_ro.top.contains("public import ProofLib.VDec.High.Norm"));
        assert!(sharded_ro.top.contains("public import ProofLib.VDec.High.Rodata"));
        assert!(sharded_ro.top.contains("VDec.High.RodataTablesOk"));

        // Without rodata: Norm imported, Rodata omitted, zero RodataTablesOk.
        let unsharded_plain = emit_fn_lean_module_with_options(
            &cfg_emit,
            &bytes,
            &mach,
            &hints,
            &ir,
            &FnEmitOptions {
                emit_pure: true,
                emit_monadic: false,
                emit_high: true,
                emit_lenses: false,
                dwarf_hints: None,
                rodata: None,
                atom_relocs: None,
            },
        )
        .unwrap();
        assert!(unsharded_plain.contains("public import ProofLib.VDec.High.Norm"));
        assert!(!unsharded_plain.contains("public import ProofLib.VDec.High.Rodata"));
        assert!(!unsharded_plain.contains("RodataTablesOk"));
    }

    #[test]
    fn emits_relocs_eq_got_checker_and_sharded_append_tree() {
        use crate::atoms::{ParsedReloc, RelocKind, TargetRef};
        use crate::fn_lift::CallSig;

        let weak_sym = TargetRef::Sym {
            name: "weak_hook".to_string(),
            weak: true,
        };
        let relocs = vec![
            ParsedReloc {
                offset: 0,
                kind: RelocKind::AdrGotPage,
                target: Some(weak_sym.clone()),
                addend: 0,
            },
            ParsedReloc {
                offset: 4,
                kind: RelocKind::Ld64GotLo12Nc,
                target: Some(weak_sym.clone()),
                addend: 0,
            },
        ];
        let blk0 = FnMachBlock {
            start_off: 0,
            insts: vec![FnMachInst {
                inst: Instr::Nop,
                reloc: RelocExpect::GotPair {
                    rd: 8,
                    target: weak_sym.clone(),
                    sym_id: 0,
                },
            }],
            term: None,
            is_unreachable: false,
        };
        let mach = FnMachCfg {
            entry: 0,
            entry_off: 0,
            blocks: vec![blk0],
            sym_sigs: vec![CallSig {
                sym_id: 0,
                target: weak_sym,
                arg_count: 0,
                ret_count: 0,
                uses_sret: false,
                sret_override: None,
            }],
            sret_syms: vec![],
        };
        let empty_hint = FnBlockInHint {
            sp_off: 0,
            sym_locs: vec![],
            ssa_locs: vec![],
            has_flags: false,
            d_saved: 0xff,
        };
        let hints = FnHints {
            layout: FrameLayout {
                frame_size: 0,
                max_callee_stack: 0,
                regions: vec![],
            },
            block_ins: vec![empty_hint.clone()],
            ret_regs: vec![],
        };
        let ir = IrFn {
            entry: 0,
            params: vec![],
            ret_tys: vec![],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: vec![],
                ops: vec![Op::Pure(PureOp::SymAddr(0, 0), vec![])],
                term: Term::Ret(vec![]),
            }],
        };
        let cfg_emit = EmitConfig {
            namespace: "TestPkg.GotRelocs",
            atom_import: "TestPkg.Atoms",
            atom_expr: "gotAtom",
            fn_name: "gotFn",
            debug_name: ".text.gotFn",
            extra_imports: &[],
            extra_opens: &[],
        };
        let bytes = [0u8; 8];
        let code = emit_fn_lean_module_with_options(
            &cfg_emit,
            &bytes,
            &mach,
            &hints,
            &ir,
            &FnEmitOptions {
                emit_pure: false,
                emit_monadic: false,
                emit_high: false,
                emit_lenses: false,
                dwarf_hints: None,
                rodata: None,
                atom_relocs: Some(&relocs),
            },
        )
        .unwrap();
        assert!(code.contains("checkFnDecompiledGot gotAtom gotFnMachCFG gotFnHints gotFnIR = true"));
        assert!(code.contains("checkFnDecompiledGot_of_perBlock"));
        assert!(code.contains("theorem gotFn_relocs_eq : gotAtom.relocs ="));
        assert!(code.contains(".adrGotPage"));
        assert!(code.contains(".ld64GotLo12Nc"));

        // Sharded emit with >128 blocks emits per-shard ListForall2 + balanced ListForall2.append
        // + `set_option maxRecDepth 4096 in`.
        let n_blocks = 132usize;
        let big_mach = FnMachCfg {
            entry: 0,
            entry_off: 0,
            blocks: (0..n_blocks)
                .map(|i| FnMachBlock {
                    start_off: i * 4,
                    insts: vec![FnMachInst {
                        inst: Instr::Nop,
                        reloc: RelocExpect::None,
                    }],
                    term: None,
                    is_unreachable: false,
                })
                .collect(),
            sym_sigs: vec![],
            sret_syms: vec![],
        };
        let big_hints = FnHints {
            layout: FrameLayout {
                frame_size: 0,
                max_callee_stack: 0,
                regions: vec![],
            },
            block_ins: vec![empty_hint; n_blocks],
            ret_regs: vec![],
        };
        let big_ir = IrFn {
            entry: 0,
            params: vec![],
            ret_tys: vec![],
            allocas: vec![],
            blocks: (0..n_blocks)
                .map(|i| BasicBlock {
                    id: i,
                    params: vec![],
                    ops: vec![],
                    term: Term::Ret(vec![]),
                })
                .collect(),
        };
        let big_bytes = vec![0u8; n_blocks * 4];
        let sharded = emit_fn_lean_sharded_with_options(
            &cfg_emit,
            &big_bytes,
            &big_mach,
            &big_hints,
            &big_ir,
            &FnEmitOptions {
                emit_pure: false,
                emit_monadic: false,
                emit_high: false,
                emit_lenses: false,
                dwarf_hints: None,
                rodata: None,
                atom_relocs: Some(&[]),
            },
            4,
        )
        .unwrap();
        assert_eq!(sharded.shards.len(), 4);
        assert!(sharded.shards[0].contains("theorem gotFn_shard0_mach"));
        assert!(sharded.shards[0].contains("theorem gotFn_shard0_lift"));
        assert!(sharded.top.contains("ListForall2.append"));
        assert!(sharded.top.contains("set_option maxRecDepth 4096 in"));
        assert!(sharded.top.contains("theorem gotFn_relocs_eq : gotAtom.relocs = [] := rfl"));
    }
}
