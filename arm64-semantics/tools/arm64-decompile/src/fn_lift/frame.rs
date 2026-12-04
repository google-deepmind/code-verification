// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Automatic `FrameLayout` inference: prologue/epilogue SP tracking, private slot classification,
//! and escaped alloca detection.

use super::mach_cfg::build_succs;
use super::simd::{SimdInsDupKind, classify_simd_ins_dup, is_callee_saved_vreg_idx};
use super::{FnMachCfg, FrameLayout, FrameRegion, RelocExpect};
use crate::decode::{
    AddrMode, AddSubOp, Instr, LogicalOp, MemWidth, Reg, RegWidth, ShiftType, SimdMemSize,
};
use crate::dwarf::{DwarfStackLocal, StackBase};
use anyhow::{Result, bail};
use std::collections::BTreeSet;

pub(super) fn is_frame_base_reg(r: Reg) -> bool {
    matches!(r, Reg::Sp | Reg::Gpr(29))
}

fn read_sp_sym(sp_off: i64, gpr_sp: &[Option<i64>; 31], r: Reg) -> Option<i64> {
    match r {
        Reg::Sp => Some(sp_off),
        Reg::Gpr(idx) if idx < 31 => gpr_sp[idx as usize],
        _ => None,
    }
}

/// Automatically infer a total `FrameLayout` partition (allocas, 8-byte private slots, pads).
pub fn infer_frame_layout(
    cfg: &FnMachCfg,
    max_callee_stack: usize,
    user_allocas: &[(usize, usize)],
) -> Result<FrameLayout> {
    infer_frame_layout_with_dwarf(cfg, max_callee_stack, user_allocas, &[])
}

/// Automatically infer a total `FrameLayout` partition, optionally refining escaped alloca sizes
/// using DWARF stack-local variable metadata.
pub fn infer_frame_layout_with_dwarf(
    cfg: &FnMachCfg,
    max_callee_stack: usize,
    user_allocas: &[(usize, usize)],
    dwarf_locals: &[DwarfStackLocal],
) -> Result<FrameLayout> {
    let n = cfg.blocks.len();
    let succs = build_succs(cfg)?;

    #[derive(Clone, PartialEq, Eq)]
    struct SpState {
        sp_off: i64,
        gpr_sp: [Option<i64>; 31],
        gpr_callee: [bool; 31],
        d_callee: [bool; 8],
    }

    impl SpState {
        fn clobber_gpr(&mut self, r: Reg) {
            if let Reg::Gpr(d) = r {
                if d < 31 {
                    self.gpr_sp[d as usize] = None;
                    self.gpr_callee[d as usize] = false;
                }
            }
        }
        fn clobber_vreg(&mut self, v: u8) {
            if is_callee_saved_vreg_idx(v) {
                self.d_callee[(v - 8) as usize] = false;
            }
        }
        fn is_untouched_callee(&self, r: Reg) -> bool {
            match r {
                Reg::Gpr(d) if d < 31 => self.gpr_callee[d as usize],
                _ => false,
            }
        }
        fn is_untouched_d(&self, v: u8) -> bool {
            is_callee_saved_vreg_idx(v) && self.d_callee[(v - 8) as usize]
        }
    }

    let mut init_callee = [false; 31];
    for r in 19..=30 {
        init_callee[r] = true;
    }

    let mut in_states: Vec<Option<SpState>> = vec![None; n];
    in_states[cfg.entry] = Some(SpState {
        sp_off: 0,
        gpr_sp: [None; 31],
        gpr_callee: init_callee,
        d_callee: [true; 8],
    });

    // Forward fixpoint for sp_off, sp-derived registers, and untouched callee-saved registers.
    loop {
        let mut changed = false;
        for bid in 0..n {
            let Some(mut st) = in_states[bid].clone() else {
                continue;
            };
            for mi in &cfg.blocks[bid].insts {
                match mi.reloc {
                    RelocExpect::Call26 { .. }
                    | RelocExpect::Call26Sret { .. }
                    | RelocExpect::SelfCall { .. }
                    | RelocExpect::SelfTailCall { .. }
                    | RelocExpect::Jump26 { .. }
                    | RelocExpect::Jump26Sret { .. }
                    | RelocExpect::Blr { .. }
                    | RelocExpect::TailBr { .. } => {
                        for idx in 0..=18 {
                            st.gpr_sp[idx] = None;
                            st.gpr_callee[idx] = false;
                        }
                        st.gpr_sp[30] = None;
                        st.gpr_callee[30] = false;
                    }
                    RelocExpect::AdrpAdd { rd, .. } | RelocExpect::GotPair { rd, .. } => {
                        st.clobber_gpr(Reg::Gpr(rd));
                    }
                    RelocExpect::AdrpPage { rd, .. }
                    | RelocExpect::AddLo12 { rd, .. }
                    | RelocExpect::AdrGotPage { rd, .. }
                    | RelocExpect::Ld64GotLo12 { rt: rd, .. } => {
                        st.clobber_gpr(rd);
                    }
                    RelocExpect::LdstLo12 { .. } => match mi.inst {
                        Instr::Ldr { rt, .. } => {
                            st.clobber_gpr(rt);
                        }
                        Instr::LdrSimd { vt, .. } => {
                            st.clobber_vreg(vt);
                        }
                        _ => {}
                    },
                    RelocExpect::AdrAnchor { .. } => {
                        if let Instr::Adr { rd, .. } = mi.inst {
                            st.clobber_gpr(rd);
                        }
                    }
                    RelocExpect::JumpTable { .. } => {}
                    RelocExpect::StackProbeLoop {
                        lim_reg,
                        step_pages,
                        ..
                    } => {
                        if lim_reg < 31 && step_pages > 0 {
                            if let Some(lim_off) = st.gpr_sp[lim_reg as usize] {
                                let step_bytes = (step_pages as i64) * 4096;
                                let diff = st.sp_off - lim_off;
                                if diff > 0
                                    && diff % step_bytes == 0
                                    && lim_off <= 0
                                    && lim_off % 16 == 0
                                {
                                    st.sp_off = lim_off;
                                }
                            }
                        }
                    }
                    RelocExpect::None => match mi.inst {
                        Instr::AddSubImm {
                            w: RegWidth::W64,
                            op,
                            rd,
                            rn,
                            imm12,
                            shift12,
                        } => {
                            let imm_val = (imm12 as i64) * (if shift12 { 4096 } else { 1 });
                            if let Some(base_off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                match (op, rd) {
                                    (AddSubOp::SUB, Reg::Sp) => st.sp_off = base_off - imm_val,
                                    (AddSubOp::ADD, Reg::Sp) => st.sp_off = base_off + imm_val,
                                    (AddSubOp::ADD, Reg::Gpr(d)) if d < 31 => {
                                        st.gpr_sp[d as usize] = Some(base_off + imm_val);
                                        st.gpr_callee[d as usize] = false;
                                    }
                                    (AddSubOp::SUB, Reg::Gpr(d)) if d < 31 => {
                                        st.gpr_sp[d as usize] = Some(base_off - imm_val);
                                        st.gpr_callee[d as usize] = false;
                                    }
                                    _ => st.clobber_gpr(rd),
                                }
                            } else {
                                st.clobber_gpr(rd);
                            }
                        }
                        Instr::LogicalShift {
                            w: RegWidth::W64,
                            op: LogicalOp::ORR,
                            rd: Reg::Gpr(d),
                            rn: Reg::Xzr,
                            rm,
                            sh: ShiftType::LSL,
                            amt: 0,
                        } if d < 31 => {
                            st.gpr_sp[d as usize] = read_sp_sym(st.sp_off, &st.gpr_sp, rm);
                            st.gpr_callee[d as usize] = st.is_untouched_callee(rm);
                        }
                        Instr::Stp {
                            w: RegWidth::W64,
                            addr: AddrMode::PreIndex(Reg::Sp, imm),
                            ..
                        }
                        | Instr::Str {
                            mw: MemWidth::X64,
                            addr: AddrMode::PreIndex(Reg::Sp, imm),
                            ..
                        }
                        | Instr::Str {
                            mw: MemWidth::X64,
                            addr: AddrMode::PostIndex(Reg::Sp, imm),
                            ..
                        } => {
                            st.sp_off += imm as i64;
                        }
                        Instr::Ldp {
                            w: RegWidth::W64,
                            signed: false,
                            rt1,
                            rt2,
                            addr: AddrMode::PostIndex(Reg::Sp, imm),
                        } => {
                            st.sp_off += imm as i64;
                            st.clobber_gpr(rt1);
                            st.clobber_gpr(rt2);
                        }
                        Instr::Ldr {
                            rw: RegWidth::W64,
                            mw: MemWidth::X64,
                            signed: false,
                            rt,
                            addr: AddrMode::PostIndex(Reg::Sp, imm),
                        } => {
                            st.sp_off += imm as i64;
                            st.clobber_gpr(rt);
                        }
                        Instr::StpSimd {
                            sz: SimdMemSize::D64,
                            addr: AddrMode::PreIndex(Reg::Sp, imm),
                            ..
                        }
                        | Instr::StrSimd {
                            sz: SimdMemSize::D64,
                            addr: AddrMode::PreIndex(Reg::Sp, imm),
                            ..
                        }
                        | Instr::LdpSimd {
                            sz: SimdMemSize::D64,
                            addr: AddrMode::PostIndex(Reg::Sp, imm),
                            ..
                        }
                        | Instr::LdrSimd {
                            sz: SimdMemSize::D64,
                            addr: AddrMode::PostIndex(Reg::Sp, imm),
                            ..
                        } => {
                            st.sp_off += imm as i64;
                        }
                        other => match other {
                            Instr::Adr { rd, .. }
                            | Instr::AddSubImm { rd, .. }
                            | Instr::AddSubShift { rd, .. }
                            | Instr::AddSubExt { rd, .. }
                            | Instr::AddSubCarry { rd, .. }
                            | Instr::LogicalImm { rd, .. }
                            | Instr::LogicalShift { rd, .. }
                            | Instr::MoveWide { rd, .. }
                            | Instr::CondSelect { rd, .. }
                            | Instr::DataProc1 { rd, .. }
                            | Instr::DataProc2 { rd, .. }
                            | Instr::DataProc3 { rd, .. }
                            | Instr::Bitfield { rd, .. }
                            | Instr::Extr { rd, .. } => st.clobber_gpr(rd),
                            Instr::FmovGprVec { opcode, rd, .. } if opcode == 0b110 => {
                                st.clobber_gpr(Reg::from_zr(rd as u32));
                            }
                            Instr::FmovGprVec { opcode, rd, .. } if opcode == 0b111 => {
                                st.clobber_vreg(rd);
                            }
                            Instr::SimdInsDup {
                                q,
                                op,
                                imm5,
                                imm4,
                                rd,
                                ..
                            } => match classify_simd_ins_dup(q, op, imm5, imm4) {
                                Some(SimdInsDupKind::MoveToGpr { .. }) => {
                                    st.clobber_gpr(Reg::from_zr(rd as u32));
                                }
                                _ => {
                                    st.clobber_vreg(rd);
                                }
                            },
                            Instr::SimdImmShift { rd, .. }
                            | Instr::SimdThreeSame { rd, .. }
                            | Instr::SimdTwoRegMisc { rd, .. }
                            | Instr::SimdAcrossLanes { rd, .. }
                            | Instr::SimdPermute { rd, .. }
                            | Instr::SimdExt { rd, .. }
                            | Instr::SimdTbl { rd, .. }
                            | Instr::SimdAddpScalar { rd, .. }
                            | Instr::SimdDupScalar { rd, .. }
                            | Instr::SimdShlScalar { rd, .. }
                            | Instr::SimdPmull { rd, .. }
                            | Instr::SimdThreeDiff { rd, .. } => {
                                st.clobber_vreg(rd);
                            }
                            Instr::St1SinglePost { rn, .. } => {
                                st.clobber_gpr(rn);
                            }
                            Instr::SimdLdSt1Single {
                                is_load,
                                post_idx,
                                rn,
                                vt,
                                ..
                            } => {
                                if is_load {
                                    st.clobber_vreg(vt);
                                }
                                if post_idx {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::SimdLdSt1Multi {
                                is_load,
                                nregs,
                                rn,
                                post_idx,
                                vt,
                                ..
                            } => {
                                if is_load {
                                    for k in 0..nregs {
                                        st.clobber_vreg((vt + k as u8) & 31);
                                    }
                                }
                                if post_idx {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::SimdLdStMulti {
                                is_load,
                                selem,
                                rn,
                                post_idx,
                                vt,
                                ..
                            } => {
                                if is_load {
                                    for k in 0..selem {
                                        st.clobber_vreg((vt + k as u8) & 31);
                                    }
                                }
                                if post_idx {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::SimdLd1r {
                                rn, post_idx, vt, ..
                            } => {
                                st.clobber_vreg(vt);
                                if post_idx {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::SimdLd4r {
                                rn, post_idx, vt, ..
                            } => {
                                for k in 0..4u8 {
                                    st.clobber_vreg((vt + k) & 31);
                                }
                                if post_idx {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::Ldr { rt, addr, .. } => {
                                st.clobber_gpr(rt);
                                if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr
                                {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::LdrSimd { vt, addr, .. } => {
                                st.clobber_vreg(vt);
                                if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr
                                {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::LdpSimd { vt1, vt2, addr, .. } => {
                                st.clobber_vreg(vt1);
                                st.clobber_vreg(vt2);
                                if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr
                                {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::StrSimd { addr, .. }
                            | Instr::StpSimd { addr, .. }
                            | Instr::Str { addr, .. }
                            | Instr::Stp { addr, .. } => {
                                if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr
                                {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::Ldp { rt1, rt2, addr, .. } => {
                                st.clobber_gpr(rt1);
                                st.clobber_gpr(rt2);
                                if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr
                                {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::LdarStlr {
                                is_load: true, rt, ..
                            }
                            | Instr::Ldapr { rt, .. }
                            | Instr::Ldxr { rt, .. }
                            | Instr::AtomicRmw { rt, .. } => st.clobber_gpr(rt),
                            Instr::Stxr { rs, .. } | Instr::Cas { rs, .. } => st.clobber_gpr(rs),
                            _ => {}
                        },
                    },
                }
            }
            for &s in &succs[bid] {
                match &mut in_states[s] {
                    None => {
                        in_states[s] = Some(st.clone());
                        changed = true;
                    }
                    Some(prev) => {
                        if prev.sp_off != st.sp_off {
                            bail!(
                                "conflicting spOff at block {} (+{:#x}): {} vs {}",
                                s,
                                cfg.blocks[s].start_off,
                                prev.sp_off,
                                st.sp_off
                            );
                        }
                        for i in 0..31 {
                            if prev.gpr_sp[i] != st.gpr_sp[i] && prev.gpr_sp[i].is_some() {
                                prev.gpr_sp[i] = None;
                                changed = true;
                            }
                            if prev.gpr_callee[i] && !st.gpr_callee[i] {
                                prev.gpr_callee[i] = false;
                                changed = true;
                            }
                        }
                        for i in 0..8 {
                            if prev.d_callee[i] && !st.d_callee[i] {
                                prev.d_callee[i] = false;
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Collect min_sp_off, direct frame-slot accesses (relative to entrySp), callee-saved spill
    // slots, frame-pointer offset (if any), and escaped sp offsets.
    let mut min_sp_off: i64 = 0;
    let mut slot_entry_offs: BTreeSet<i64> = BTreeSet::new();
    let mut slot_pair_entry_offs: BTreeSet<i64> = BTreeSet::new();
    let mut callee_spill_offs: BTreeSet<i64> = BTreeSet::new();
    let mut d_load_cand_offs: Vec<i64> = Vec::new();
    let mut escaped_entry_offs: BTreeSet<i64> = BTreeSet::new();
    let mut fp_entry_off: Option<i64> = None;

    for bid in 0..n {
        let Some(mut st) = in_states[bid].clone() else {
            continue;
        };
        if st.sp_off < min_sp_off {
            min_sp_off = st.sp_off;
        }
        for mi in &cfg.blocks[bid].insts {
            match &mi.reloc {
                RelocExpect::Call26 { arg_count, .. }
                | RelocExpect::Call26Sret { arg_count, .. }
                | RelocExpect::SelfCall { arg_count, .. }
                | RelocExpect::SelfTailCall { arg_count, .. }
                | RelocExpect::Jump26 { arg_count, .. }
                | RelocExpect::Jump26Sret { arg_count, .. }
                | RelocExpect::Blr { arg_count, .. }
                | RelocExpect::TailBr { arg_count, .. } => {
                    for i in 0..*arg_count {
                        if let Some(off) = st.gpr_sp[i] {
                            escaped_entry_offs.insert(off);
                        }
                    }
                    // Also mark AAPCS64 indirect-result (`sret`) pointer in `x8` as escaped.
                    if let Some(off) = st.gpr_sp[8] {
                        escaped_entry_offs.insert(off);
                    }
                    for idx in 0..=18 {
                        st.gpr_sp[idx] = None;
                        st.gpr_callee[idx] = false;
                    }
                    st.gpr_sp[30] = None;
                    st.gpr_callee[30] = false;
                }
                RelocExpect::AdrpAdd { rd, .. } | RelocExpect::GotPair { rd, .. } => {
                    st.clobber_gpr(Reg::Gpr(*rd));
                }
                RelocExpect::AdrpPage { rd, .. }
                | RelocExpect::AddLo12 { rd, .. }
                | RelocExpect::AdrGotPage { rd, .. }
                | RelocExpect::Ld64GotLo12 { rt: rd, .. } => {
                    st.clobber_gpr(*rd);
                }
                RelocExpect::LdstLo12 { .. } => match mi.inst {
                    Instr::Ldr { rt, .. } => {
                        st.clobber_gpr(rt);
                    }
                    Instr::Str { rt, .. } => {
                        if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt) {
                            escaped_entry_offs.insert(off);
                        }
                    }
                    Instr::LdrSimd { vt, .. } => {
                        st.clobber_vreg(vt);
                    }
                    _ => {}
                },
                RelocExpect::AdrAnchor { .. } => {
                    if let Instr::Adr { rd, .. } = mi.inst {
                        st.clobber_gpr(rd);
                    }
                }
                RelocExpect::JumpTable { .. } => {}
                RelocExpect::StackProbeLoop {
                    lim_reg,
                    step_pages,
                    ..
                } => {
                    if *lim_reg < 31 && *step_pages > 0 {
                        if let Some(lim_off) = st.gpr_sp[*lim_reg as usize] {
                            let step_bytes = (*step_pages as i64) * 4096;
                            let diff = st.sp_off - lim_off;
                            if diff > 0
                                && diff % step_bytes == 0
                                && lim_off <= 0
                                && lim_off % 16 == 0
                            {
                                st.sp_off = lim_off;
                                if st.sp_off < min_sp_off {
                                    min_sp_off = st.sp_off;
                                }
                            }
                        }
                    }
                }
                RelocExpect::None => match mi.inst {
                    Instr::AddSubImm {
                        w: RegWidth::W64,
                        op,
                        rd,
                        rn,
                        imm12,
                        shift12,
                    } => {
                        let imm_val = (imm12 as i64) * (if shift12 { 4096 } else { 1 });
                        if let Some(base_off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                            match (op, rd) {
                                (AddSubOp::SUB, Reg::Sp) => {
                                    st.sp_off = base_off - imm_val;
                                    if st.sp_off < min_sp_off {
                                        min_sp_off = st.sp_off;
                                    }
                                }
                                (AddSubOp::ADD, Reg::Sp) => st.sp_off = base_off + imm_val,
                                (AddSubOp::ADD, Reg::Gpr(d)) if d < 31 => {
                                    let val = base_off + imm_val;
                                    st.gpr_sp[d as usize] = Some(val);
                                    st.gpr_callee[d as usize] = false;
                                    if d == 29 && fp_entry_off.is_none() {
                                        fp_entry_off = Some(val);
                                    }
                                }
                                (AddSubOp::SUB, Reg::Gpr(d)) if d < 31 => {
                                    st.gpr_sp[d as usize] = Some(base_off - imm_val);
                                    st.gpr_callee[d as usize] = false;
                                }
                                _ => {
                                    escaped_entry_offs.insert(base_off);
                                    st.clobber_gpr(rd);
                                }
                            }
                        } else {
                            st.clobber_gpr(rd);
                        }
                    }
                    Instr::AddSubShift { rd, rn, rm, .. }
                    | Instr::AddSubExt { rd, rn, rm, .. }
                    | Instr::AddSubCarry { rd, rn, rm, .. } => {
                        if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                            escaped_entry_offs.insert(off);
                        }
                        if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rm) {
                            escaped_entry_offs.insert(off);
                        }
                        st.clobber_gpr(rd);
                    }
                    Instr::LogicalShift {
                        w: RegWidth::W64,
                        op: LogicalOp::ORR,
                        rd: Reg::Gpr(d),
                        rn: Reg::Xzr,
                        rm,
                        sh: ShiftType::LSL,
                        amt: 0,
                    } if d < 31 => {
                        st.gpr_sp[d as usize] = read_sp_sym(st.sp_off, &st.gpr_sp, rm);
                        st.gpr_callee[d as usize] = st.is_untouched_callee(rm);
                    }
                    Instr::Stp {
                        w: RegWidth::W64,
                        rt1,
                        rt2,
                        addr: AddrMode::Offset(rn, imm),
                    } => {
                        if let Some(base_off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                            let eff = base_off.wrapping_add(imm as i64);
                            if is_frame_base_reg(rn) && eff % 8 == 0 {
                                slot_entry_offs.insert(eff);
                                slot_entry_offs.insert(eff + 8);
                                slot_pair_entry_offs.insert(eff);
                                if st.is_untouched_callee(rt1) {
                                    callee_spill_offs.insert(eff);
                                }
                                if st.is_untouched_callee(rt2) {
                                    callee_spill_offs.insert(eff + 8);
                                }
                                // If an SP-derived pointer value is stored into a non-callee slot,
                                // mark its target offset escaped in case this slot pair is promoted.
                                if !st.is_untouched_callee(rt1) {
                                    if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt1) {
                                        escaped_entry_offs.insert(off);
                                    }
                                }
                                if !st.is_untouched_callee(rt2) {
                                    if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt2) {
                                        escaped_entry_offs.insert(off);
                                    }
                                }
                            } else {
                                escaped_entry_offs.insert(eff);
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt1) {
                                    escaped_entry_offs.insert(off);
                                }
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt2) {
                                    escaped_entry_offs.insert(off);
                                }
                            }
                        } else {
                            if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt1) {
                                escaped_entry_offs.insert(off);
                            }
                            if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt2) {
                                escaped_entry_offs.insert(off);
                            }
                        }
                    }
                    Instr::Stp {
                        w: RegWidth::W64,
                        rt1,
                        rt2,
                        addr: AddrMode::PreIndex(Reg::Sp, imm),
                    } => {
                        st.sp_off += imm as i64;
                        if st.sp_off < min_sp_off {
                            min_sp_off = st.sp_off;
                        }
                        slot_entry_offs.insert(st.sp_off);
                        slot_entry_offs.insert(st.sp_off + 8);
                        if st.is_untouched_callee(rt1) {
                            callee_spill_offs.insert(st.sp_off);
                        }
                        if st.is_untouched_callee(rt2) {
                            callee_spill_offs.insert(st.sp_off + 8);
                        }
                    }
                    Instr::Str {
                        mw: MemWidth::X64,
                        rt,
                        addr: AddrMode::PreIndex(Reg::Sp, imm),
                    } => {
                        st.sp_off += imm as i64;
                        if st.sp_off < min_sp_off {
                            min_sp_off = st.sp_off;
                        }
                        slot_entry_offs.insert(st.sp_off);
                        if st.is_untouched_callee(rt) {
                            callee_spill_offs.insert(st.sp_off);
                        }
                    }
                    Instr::Str {
                        mw: MemWidth::X64,
                        rt,
                        addr: AddrMode::PostIndex(Reg::Sp, imm),
                    } => {
                        let eff = st.sp_off;
                        slot_entry_offs.insert(eff);
                        if st.is_untouched_callee(rt) {
                            callee_spill_offs.insert(eff);
                        }
                        st.sp_off += imm as i64;
                        if st.sp_off < min_sp_off {
                            min_sp_off = st.sp_off;
                        }
                    }
                    Instr::Ldp {
                        w: RegWidth::W64,
                        signed: false,
                        rt1,
                        rt2,
                        addr: AddrMode::Offset(rn, imm),
                    } => {
                        if let Some(base_off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                            let eff = base_off.wrapping_add(imm as i64);
                            if is_frame_base_reg(rn) && eff % 8 == 0 {
                                slot_entry_offs.insert(eff);
                                slot_entry_offs.insert(eff + 8);
                                slot_pair_entry_offs.insert(eff);
                            } else {
                                escaped_entry_offs.insert(eff);
                            }
                        }
                        st.clobber_gpr(rt1);
                        st.clobber_gpr(rt2);
                    }
                    Instr::Ldp {
                        w: RegWidth::W64,
                        signed: false,
                        rt1,
                        rt2,
                        addr: AddrMode::PostIndex(Reg::Sp, imm),
                    } => {
                        slot_entry_offs.insert(st.sp_off);
                        slot_entry_offs.insert(st.sp_off + 8);
                        st.sp_off += imm as i64;
                        st.clobber_gpr(rt1);
                        st.clobber_gpr(rt2);
                    }
                    Instr::Ldr {
                        rw: RegWidth::W64,
                        mw: MemWidth::X64,
                        signed: false,
                        rt,
                        addr: AddrMode::PostIndex(Reg::Sp, imm),
                    } => {
                        slot_entry_offs.insert(st.sp_off);
                        st.sp_off += imm as i64;
                        st.clobber_gpr(rt);
                    }
                    Instr::Str {
                        mw: MemWidth::X64,
                        rt,
                        addr: AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
                    } => {
                        if let Some(base_off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                            let eff = base_off.wrapping_add(imm as i64);
                            if is_frame_base_reg(rn) && eff % 8 == 0 {
                                slot_entry_offs.insert(eff);
                                if st.is_untouched_callee(rt) {
                                    callee_spill_offs.insert(eff);
                                } else if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt) {
                                    escaped_entry_offs.insert(off);
                                }
                            } else {
                                escaped_entry_offs.insert(eff);
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt) {
                                    escaped_entry_offs.insert(off);
                                }
                            }
                        } else if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt) {
                            escaped_entry_offs.insert(off);
                        }
                    }
                    Instr::Str {
                        mw: MemWidth::W32,
                        addr: AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
                        ..
                    } => {
                        if let Some(base_off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                            let eff = base_off.wrapping_add(imm as i64);
                            if is_frame_base_reg(rn) && eff % 8 == 0 {
                                slot_entry_offs.insert(eff);
                            } else {
                                escaped_entry_offs.insert(eff);
                            }
                        }
                    }
                    Instr::Ldr {
                        rw: RegWidth::W64,
                        mw: MemWidth::X64,
                        signed: false,
                        rt,
                        addr: AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
                    } => {
                        if let Some(base_off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                            let eff = base_off.wrapping_add(imm as i64);
                            if is_frame_base_reg(rn) && eff % 8 == 0 {
                                slot_entry_offs.insert(eff);
                            } else {
                                escaped_entry_offs.insert(eff);
                            }
                        }
                        st.clobber_gpr(rt);
                    }
                    Instr::Ldr {
                        rw: RegWidth::W32,
                        mw: MemWidth::W32,
                        signed: false,
                        rt,
                        addr: AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
                    } => {
                        if let Some(base_off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                            let eff = base_off.wrapping_add(imm as i64);
                            if is_frame_base_reg(rn) && eff % 8 == 0 {
                                slot_entry_offs.insert(eff);
                            } else {
                                escaped_entry_offs.insert(eff);
                            }
                        }
                        st.clobber_gpr(rt);
                    }
                    Instr::StpSimd {
                        sz: SimdMemSize::D64,
                        vt1,
                        vt2,
                        addr: AddrMode::PreIndex(Reg::Sp, imm),
                    } => {
                        st.sp_off += imm as i64;
                        if st.sp_off < min_sp_off {
                            min_sp_off = st.sp_off;
                        }
                        slot_entry_offs.insert(st.sp_off);
                        slot_entry_offs.insert(st.sp_off + 8);
                        if st.is_untouched_d(vt1) {
                            callee_spill_offs.insert(st.sp_off);
                        }
                        if st.is_untouched_d(vt2) {
                            callee_spill_offs.insert(st.sp_off + 8);
                        }
                    }
                    Instr::StrSimd {
                        sz: SimdMemSize::D64,
                        vt,
                        addr: AddrMode::PreIndex(Reg::Sp, imm),
                    } => {
                        st.sp_off += imm as i64;
                        if st.sp_off < min_sp_off {
                            min_sp_off = st.sp_off;
                        }
                        slot_entry_offs.insert(st.sp_off);
                        if st.is_untouched_d(vt) {
                            callee_spill_offs.insert(st.sp_off);
                        }
                    }
                    Instr::LdpSimd {
                        sz: SimdMemSize::D64,
                        addr: AddrMode::PostIndex(Reg::Sp, imm),
                        ..
                    } => {
                        slot_entry_offs.insert(st.sp_off);
                        slot_entry_offs.insert(st.sp_off + 8);
                        st.sp_off += imm as i64;
                    }
                    Instr::LdrSimd {
                        sz: SimdMemSize::D64,
                        addr: AddrMode::PostIndex(Reg::Sp, imm),
                        ..
                    } => {
                        slot_entry_offs.insert(st.sp_off);
                        st.sp_off += imm as i64;
                    }
                    Instr::StpSimd {
                        sz: SimdMemSize::D64,
                        vt1,
                        vt2,
                        addr: AddrMode::Offset(rn, imm),
                    } if st.is_untouched_d(vt1) && st.is_untouched_d(vt2) => {
                        if let Some(base_off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                            let eff = base_off.wrapping_add(imm as i64);
                            if is_frame_base_reg(rn) && eff % 8 == 0 {
                                slot_entry_offs.insert(eff);
                                slot_entry_offs.insert(eff + 8);
                                slot_pair_entry_offs.insert(eff);
                                callee_spill_offs.insert(eff);
                                callee_spill_offs.insert(eff + 8);
                            } else {
                                escaped_entry_offs.insert(eff);
                            }
                        }
                    }
                    Instr::StrSimd {
                        sz: SimdMemSize::D64,
                        vt,
                        addr: AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
                    } if st.is_untouched_d(vt) => {
                        if let Some(base_off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                            let eff = base_off.wrapping_add(imm as i64);
                            if is_frame_base_reg(rn) && eff % 8 == 0 {
                                slot_entry_offs.insert(eff);
                                callee_spill_offs.insert(eff);
                            } else {
                                escaped_entry_offs.insert(eff);
                            }
                        }
                    }
                    Instr::LdpSimd {
                        sz: SimdMemSize::D64,
                        vt1,
                        vt2,
                        addr: AddrMode::Offset(rn, imm),
                    } if is_callee_saved_vreg_idx(vt1) && is_callee_saved_vreg_idx(vt2) => {
                        if let Some(base_off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                            let eff = base_off.wrapping_add(imm as i64);
                            if is_frame_base_reg(rn) && eff % 8 == 0 {
                                d_load_cand_offs.push(eff);
                                d_load_cand_offs.push(eff + 8);
                            } else {
                                escaped_entry_offs.insert(eff);
                            }
                        }
                    }
                    Instr::LdrSimd {
                        sz: SimdMemSize::D64,
                        vt,
                        addr: AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm),
                    } if is_callee_saved_vreg_idx(vt) => {
                        if let Some(base_off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                            let eff = base_off.wrapping_add(imm as i64);
                            if is_frame_base_reg(rn) && eff % 8 == 0 {
                                d_load_cand_offs.push(eff);
                            } else {
                                escaped_entry_offs.insert(eff);
                            }
                        }
                    }
                    other => {
                        let record_addr = |escaped: &mut BTreeSet<i64>,
                                           sp_off: i64,
                                           gpr_sp: &[Option<i64>; 31],
                                           addr: AddrMode| {
                            match addr {
                                AddrMode::Offset(rn, imm) | AddrMode::UnscaledOffset(rn, imm) => {
                                    if let Some(base_off) = read_sp_sym(sp_off, gpr_sp, rn) {
                                        escaped.insert(base_off.wrapping_add(imm as i64));
                                    }
                                }
                                AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) => {
                                    if let Some(base_off) = read_sp_sym(sp_off, gpr_sp, rn) {
                                        escaped.insert(base_off);
                                    }
                                }
                                AddrMode::RegOffset(rn, rm, _, _) => {
                                    if let Some(base_off) = read_sp_sym(sp_off, gpr_sp, rn) {
                                        escaped.insert(base_off);
                                    }
                                    if let Some(base_off) = read_sp_sym(sp_off, gpr_sp, rm) {
                                        escaped.insert(base_off);
                                    }
                                }
                            }
                        };
                        match other {
                            Instr::Adr { rd, .. }
                            | Instr::AddSubImm { rd, .. }
                            | Instr::MoveWide { rd, .. } => st.clobber_gpr(rd),
                            Instr::DataProc1 { rd, rn, .. }
                            | Instr::Bitfield { rd, rn, .. } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                st.clobber_gpr(rd);
                            }
                            Instr::DataProc2 { rd, rn, rm, .. }
                            | Instr::Extr { rd, rn, rm, .. } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rm) {
                                    escaped_entry_offs.insert(off);
                                }
                                st.clobber_gpr(rd);
                            }
                            Instr::DataProc3 { rd, rn, rm, ra, .. } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rm) {
                                    escaped_entry_offs.insert(off);
                                }
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, ra) {
                                    escaped_entry_offs.insert(off);
                                }
                                st.clobber_gpr(rd);
                            }
                            Instr::LogicalImm { rd, rn, .. } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                st.clobber_gpr(rd);
                            }
                            Instr::LogicalShift { rd, rn, rm, .. }
                            | Instr::CondSelect { rd, rn, rm, .. } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rm) {
                                    escaped_entry_offs.insert(off);
                                }
                                st.clobber_gpr(rd);
                            }
                            Instr::CondCompareReg { rn, rm, .. } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rm) {
                                    escaped_entry_offs.insert(off);
                                }
                            }
                            Instr::CondCompareImm { rn, .. } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                            }
                            Instr::FmovGprVec { opcode, rd, .. } if opcode == 0b110 => {
                                st.clobber_gpr(Reg::from_zr(rd as u32));
                            }
                            Instr::FmovGprVec { opcode, rn, rd, .. } if opcode == 0b111 => {
                                if let Some(off) =
                                    read_sp_sym(st.sp_off, &st.gpr_sp, Reg::from_zr(rn as u32))
                                {
                                    escaped_entry_offs.insert(off);
                                }
                                st.clobber_vreg(rd);
                            }
                            Instr::SimdInsDup {
                                q,
                                op,
                                imm5,
                                imm4,
                                rn,
                                rd,
                            } => match classify_simd_ins_dup(q, op, imm5, imm4) {
                                Some(SimdInsDupKind::DupGpr | SimdInsDupKind::InsGpr) => {
                                    if let Some(off) =
                                        read_sp_sym(st.sp_off, &st.gpr_sp, Reg::from_zr(rn as u32))
                                    {
                                        escaped_entry_offs.insert(off);
                                    }
                                    st.clobber_vreg(rd);
                                }
                                Some(SimdInsDupKind::MoveToGpr { .. }) => {
                                    st.clobber_gpr(Reg::from_zr(rd as u32));
                                }
                                _ => {
                                    st.clobber_vreg(rd);
                                }
                            },
                            Instr::SimdImmShift { rd, .. }
                            | Instr::SimdThreeSame { rd, .. }
                            | Instr::SimdTwoRegMisc { rd, .. }
                            | Instr::SimdAcrossLanes { rd, .. }
                            | Instr::SimdPermute { rd, .. }
                            | Instr::SimdExt { rd, .. }
                            | Instr::SimdTbl { rd, .. }
                            | Instr::SimdAddpScalar { rd, .. }
                            | Instr::SimdDupScalar { rd, .. }
                            | Instr::SimdShlScalar { rd, .. }
                            | Instr::SimdPmull { rd, .. }
                            | Instr::SimdThreeDiff { rd, .. } => {
                                st.clobber_vreg(rd);
                            }
                            Instr::St1SinglePost { rm, rn, .. } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                if rm != 31 {
                                    if let Some(off) =
                                        read_sp_sym(st.sp_off, &st.gpr_sp, Reg::from_zr(rm as u32))
                                    {
                                        escaped_entry_offs.insert(off);
                                    }
                                }
                                st.clobber_gpr(rn);
                            }
                            Instr::SimdLdSt1Single {
                                is_load,
                                post_idx,
                                rm,
                                rn,
                                vt,
                                ..
                            } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                if post_idx && rm != 31 {
                                    if let Some(off) =
                                        read_sp_sym(st.sp_off, &st.gpr_sp, Reg::from_zr(rm as u32))
                                    {
                                        escaped_entry_offs.insert(off);
                                    }
                                }
                                if is_load {
                                    st.clobber_vreg(vt);
                                }
                                if post_idx {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::SimdLdSt1Multi {
                                is_load,
                                nregs,
                                rn,
                                post_idx,
                                rm,
                                vt,
                                ..
                            } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                if post_idx && rm != 31 {
                                    if let Some(off) =
                                        read_sp_sym(st.sp_off, &st.gpr_sp, Reg::from_zr(rm as u32))
                                    {
                                        escaped_entry_offs.insert(off);
                                    }
                                }
                                if is_load {
                                    for k in 0..nregs {
                                        st.clobber_vreg((vt + k as u8) & 31);
                                    }
                                }
                                if post_idx {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::SimdLdStMulti {
                                is_load,
                                selem,
                                rn,
                                post_idx,
                                rm,
                                vt,
                                ..
                            } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                if post_idx && rm != 31 {
                                    if let Some(off) =
                                        read_sp_sym(st.sp_off, &st.gpr_sp, Reg::from_zr(rm as u32))
                                    {
                                        escaped_entry_offs.insert(off);
                                    }
                                }
                                if is_load {
                                    for k in 0..selem {
                                        st.clobber_vreg((vt + k as u8) & 31);
                                    }
                                }
                                if post_idx {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::SimdLd1r {
                                rn,
                                post_idx,
                                rm,
                                vt,
                                ..
                            } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                if post_idx && rm != 31 {
                                    if let Some(off) =
                                        read_sp_sym(st.sp_off, &st.gpr_sp, Reg::from_zr(rm as u32))
                                    {
                                        escaped_entry_offs.insert(off);
                                    }
                                }
                                st.clobber_vreg(vt);
                                if post_idx {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::SimdLd4r {
                                rn,
                                post_idx,
                                rm,
                                vt,
                                ..
                            } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                if post_idx && rm != 31 {
                                    if let Some(off) =
                                        read_sp_sym(st.sp_off, &st.gpr_sp, Reg::from_zr(rm as u32))
                                    {
                                        escaped_entry_offs.insert(off);
                                    }
                                }
                                for k in 0..4u8 {
                                    st.clobber_vreg((vt + k) & 31);
                                }
                                if post_idx {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::Ldr { rt, addr, .. } => {
                                record_addr(&mut escaped_entry_offs, st.sp_off, &st.gpr_sp, addr);
                                if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr
                                {
                                    st.clobber_gpr(rn);
                                }
                                st.clobber_gpr(rt);
                            }
                            Instr::Ldp { rt1, rt2, addr, .. } => {
                                record_addr(&mut escaped_entry_offs, st.sp_off, &st.gpr_sp, addr);
                                if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr
                                {
                                    st.clobber_gpr(rn);
                                }
                                st.clobber_gpr(rt1);
                                st.clobber_gpr(rt2);
                            }
                            Instr::Str { rt, addr, .. } => {
                                record_addr(&mut escaped_entry_offs, st.sp_off, &st.gpr_sp, addr);
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt) {
                                    escaped_entry_offs.insert(off);
                                }
                                if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr
                                {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::Stp { rt1, rt2, addr, .. } => {
                                record_addr(&mut escaped_entry_offs, st.sp_off, &st.gpr_sp, addr);
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt1) {
                                    escaped_entry_offs.insert(off);
                                }
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt2) {
                                    escaped_entry_offs.insert(off);
                                }
                                if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr
                                {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::LdrSimd { vt, addr, .. } => {
                                record_addr(&mut escaped_entry_offs, st.sp_off, &st.gpr_sp, addr);
                                if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr
                                {
                                    st.clobber_gpr(rn);
                                }
                                st.clobber_vreg(vt);
                            }
                            Instr::LdpSimd { vt1, vt2, addr, .. } => {
                                record_addr(&mut escaped_entry_offs, st.sp_off, &st.gpr_sp, addr);
                                if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr
                                {
                                    st.clobber_gpr(rn);
                                }
                                st.clobber_vreg(vt1);
                                st.clobber_vreg(vt2);
                            }
                            Instr::StrSimd { addr, .. }
                            | Instr::StpSimd { addr, .. } => {
                                record_addr(&mut escaped_entry_offs, st.sp_off, &st.gpr_sp, addr);
                                if let AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) = addr
                                {
                                    st.clobber_gpr(rn);
                                }
                            }
                            Instr::LdarStlr {
                                is_load, rn, rt, ..
                            } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                if is_load {
                                    st.clobber_gpr(rt);
                                } else if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt) {
                                    escaped_entry_offs.insert(off);
                                }
                            }
                            Instr::Ldapr { rn, rt, .. } | Instr::Ldxr { rn, rt, .. } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                st.clobber_gpr(rt);
                            }
                            Instr::Stxr { rs, rn, rt, .. } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt) {
                                    escaped_entry_offs.insert(off);
                                }
                                st.clobber_gpr(rs);
                            }
                            Instr::AtomicRmw { rs, rn, rt, .. } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rs) {
                                    escaped_entry_offs.insert(off);
                                }
                                st.clobber_gpr(rt);
                            }
                            Instr::Cas { rs, rn, rt, .. } => {
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rn) {
                                    escaped_entry_offs.insert(off);
                                }
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rs) {
                                    escaped_entry_offs.insert(off);
                                }
                                if let Some(off) = read_sp_sym(st.sp_off, &st.gpr_sp, rt) {
                                    escaped_entry_offs.insert(off);
                                }
                                st.clobber_gpr(rs);
                            }
                            _ => {}
                        }
                    }
                },
            }
        }
        if let Some(term) = &cfg.blocks[bid].term {
            if let RelocExpect::Call26 { arg_count, .. }
            | RelocExpect::Call26Sret { arg_count, .. }
            | RelocExpect::Jump26 { arg_count, .. }
            | RelocExpect::Jump26Sret { arg_count, .. }
            | RelocExpect::SelfTailCall { arg_count, .. }
            | RelocExpect::TailBr { arg_count, .. } = &term.reloc
            {
                for i in 0..*arg_count {
                    if let Some(off) = st.gpr_sp[i] {
                        escaped_entry_offs.insert(off);
                    }
                }
                if let Some(off) = st.gpr_sp[8] {
                    escaped_entry_offs.insert(off);
                }
            }
        }
        // Any SP-derived register flowing into a successor where the joined state loses
        // or disagrees on that exact SP offset will be materialized as an `AllocaAddr`
        // phi argument on the CFG edge.
        for &s in &succs[bid] {
            if let Some(s_in) = &in_states[s] {
                for g in 0..31 {
                    if let Some(off) = st.gpr_sp[g] {
                        if s_in.gpr_sp[g] != Some(off) {
                            escaped_entry_offs.insert(off);
                        }
                    }
                }
            }
        }
    }
    for eff in d_load_cand_offs {
        if !callee_spill_offs.contains(&eff) {
            escaped_entry_offs.insert(eff);
        }
    }

    if min_sp_off > 0 || (-min_sp_off) % 16 != 0 {
        bail!("invalid inferred min_sp_off {}", min_sp_off);
    }
    let frame_size = (-min_sp_off) as usize;
    if frame_size > 1_048_576 {
        bail!("inferred frame_size {} exceeds 1048576", frame_size);
    }

    // Filter private slots against user_allocas.
    let in_user_alloca = |off: usize, width: usize| -> bool {
        user_allocas
            .iter()
            .any(|&(a_off, a_sz)| off < a_off + a_sz && a_off < off + width)
    };
    let mut slots: BTreeSet<usize> = BTreeSet::new();
    for eff in slot_entry_offs {
        let rel = frame_size as i64 + eff;
        if rel < 0 || (rel as usize) + 8 > frame_size {
            bail!("private slot at effOff {} outside frame [0..{})", eff, frame_size);
        }
        let rel_u = rel as usize;
        if !in_user_alloca(rel_u, 8) {
            slots.insert(rel_u);
        }
    }

    // Determine allocas: user-provided or auto-inferred from escaped sp offsets (+ DWARF sizes).
    let callee_spill_rel: BTreeSet<usize> = callee_spill_offs
        .iter()
        .filter_map(|&eff| {
            let r = frame_size as i64 + eff;
            if r >= 0 && (r as usize) < frame_size {
                Some(r as usize)
            } else {
                None
            }
        })
        .collect();

    let dwarf_size_at = |start: usize| -> Option<usize> {
        let mut best: Option<usize> = None;
        for loc in dwarf_locals {
            let mut cands: [Option<i64>; 3] = [None, None, None];
            match loc.base {
                StackBase::Sp => {
                    cands[0] = Some(loc.offset);
                }
                StackBase::Fp => {
                    if let Some(fp) = fp_entry_off {
                        cands[0] = Some(frame_size as i64 + fp + loc.offset);
                    }
                }
                StackBase::Fbreg => {
                    cands[0] = Some(frame_size as i64 + loc.offset);
                    if let Some(fp) = fp_entry_off {
                        cands[1] = Some(frame_size as i64 + fp + loc.offset);
                    }
                    if loc.offset >= 0 {
                        cands[2] = Some(loc.offset);
                    }
                }
            }
            if cands
                .into_iter()
                .flatten()
                .any(|c| c >= 0 && (c as usize) == start)
            {
                best = Some(best.map_or(loc.size, |b| b.max(loc.size)));
            }
        }
        best
    };

    let slot_pair_rel: BTreeSet<usize> = slot_pair_entry_offs
        .iter()
        .filter_map(|&eff| {
            let r = frame_size as i64 + eff;
            if r >= 0 && (r as usize) + 16 <= frame_size {
                Some(r as usize)
            } else {
                None
            }
        })
        .collect();

    let mut allocas: Vec<(usize, usize)> = user_allocas.to_vec();
    if allocas.is_empty() && !escaped_entry_offs.is_empty() {
        let mut rel_escaped: Vec<usize> = escaped_entry_offs
            .into_iter()
            .filter_map(|e| {
                let r = frame_size as i64 + e;
                if r >= 0 && (r as usize) < frame_size {
                    Some(r as usize)
                } else {
                    None
                }
            })
            .collect();
        rel_escaped.sort_unstable();
        rel_escaped.dedup();
        for &start in &rel_escaped {
            if callee_spill_rel
                .iter()
                .any(|&c| c <= start && start < c + 8)
            {
                continue;
            }
            if allocas
                .iter()
                .any(|&(a_off, a_sz)| a_off <= start && start < a_off + a_sz)
            {
                continue;
            }
            // Pull `eff_start` down over any earlier non-callee-spill slot or `stp`/`ldp` pair
            // that overlaps `eff_start` (`s_off < eff_start < s_off + 8`, or pair `[p, p+16)`
            // whose second half `[p+8, p+16)` overlaps `eff_start`), so promoting that slot/pair
            // leaves no unmapped gap.
            let mut eff_start = start;
            let mut pulled_end = start;
            loop {
                let mut pulled = false;
                if let Some(&prev_slot) = slots.range(..eff_start).next_back() {
                    if !callee_spill_rel.contains(&prev_slot) && prev_slot + 8 > eff_start {
                        eff_start = prev_slot;
                        pulled_end = pulled_end.max(prev_slot + 8);
                        pulled = true;
                    }
                }
                if !pulled {
                    if let Some(&prev_pair) = slot_pair_rel.range(..eff_start).next_back() {
                        if !callee_spill_rel.contains(&prev_pair)
                            && !callee_spill_rel.contains(&(prev_pair + 8))
                            && prev_pair + 16 > eff_start
                        {
                            eff_start = prev_pair;
                            pulled_end = pulled_end.max(prev_pair + 16);
                            pulled = true;
                        }
                    }
                }
                if !pulled {
                    break;
                }
            }
            let next_callee = callee_spill_rel
                .range((eff_start + 1)..)
                .next()
                .copied()
                .unwrap_or(frame_size);
            let hard_limit = next_callee.min(frame_size);

            let start_end = dwarf_size_at(start).map(|dsz| (start + dsz).min(hard_limit));
            let eff_end = dwarf_size_at(eff_start)
                .map(|dsz| (eff_start + dsz).min(hard_limit))
                .filter(|&e| e > start.min(hard_limit));
            let end = match (start_end, eff_end) {
                (None, None) => hard_limit,
                (a, b) => a
                    .unwrap_or(0)
                    .max(b.unwrap_or(0))
                    .max(pulled_end.min(hard_limit)),
            };
            if end > eff_start {
                if let Some(&mut (prev_off, ref mut prev_sz)) = allocas.last_mut() {
                    if eff_start <= prev_off + *prev_sz {
                        let merged_end = (prev_off + *prev_sz).max(end);
                        *prev_sz = merged_end - prev_off;
                        continue;
                    }
                }
                allocas.push((eff_start, end - eff_start));
            }
        }
        // Drop any non-callee-spill private slots now covered by inferred allocas.
        slots.retain(|&s_off| {
            callee_spill_rel.contains(&s_off)
                || !allocas
                    .iter()
                    .any(|&(a_off, a_sz)| s_off < a_off + a_sz && a_off < s_off + 8)
        });
    }
    allocas.sort_unstable();

    // Assemble sorted non-overlapping intervals and fill gaps with pads.
    #[derive(Clone, Copy)]
    enum RawRegion {
        Alloca(usize, usize),
        Slot(usize, usize),
    }
    let mut items: Vec<(usize, usize, RawRegion)> = Vec::new();
    for &(off, sz) in &allocas {
        items.push((off, sz, RawRegion::Alloca(off, sz)));
    }
    for &off in &slots {
        items.push((off, 8, RawRegion::Slot(off, 8)));
    }
    items.sort_by_key(|&(off, _, _)| off);

    let mut regions = Vec::new();
    let mut cur = 0usize;
    let mut next_alloca = 0usize;
    let mut next_slot = 0usize;
    for (off, sz, raw) in items {
        if off < cur {
            bail!(
                "overlapping frame region at offset {} (cursor at {})",
                off,
                cur
            );
        }
        if off > cur {
            regions.push(FrameRegion::Pad {
                off: cur,
                sz: off - cur,
            });
        }
        match raw {
            RawRegion::Alloca(a_off, a_sz) => {
                regions.push(FrameRegion::Alloca {
                    id: next_alloca,
                    off: a_off,
                    sz: a_sz,
                });
                next_alloca += 1;
            }
            RawRegion::Slot(s_off, s_w) => {
                regions.push(FrameRegion::Slot {
                    id: next_slot,
                    off: s_off,
                    width: s_w,
                });
                next_slot += 1;
            }
        }
        cur = off + sz;
    }
    if cur < frame_size {
        regions.push(FrameRegion::Pad {
            off: cur,
            sz: frame_size - cur,
        });
    }

    Ok(FrameLayout {
        frame_size,
        max_callee_stack,
        regions,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::atoms::{ParsedReloc, RelocKind, TargetRef};
    use crate::dwarf::StackBase;
    use crate::fn_lift::{CallSig, IndirectSigs};
    use crate::fn_lift::mach_cfg::build_fn_mach_cfg;

    #[test]
    fn pulled_eff_start_still_covers_escaped_start_and_pulled_slot_span() {
        // `sub sp, sp, #32; str x0, [sp, #16]; add x0, sp, #20; bl helper; add sp, sp, #32; ret`
        // Slot at sp+16 (`[16, 24)`) overlaps escaped `start = 20`. Even when DWARF annotates
        // only a 4-byte local at `eff_start = 16` (`[16, 20)`), the inferred alloca must cover
        // `start = 20` and the promoted slot extent (`[16, 24)` or `hard_limit`).
        let words: &[u32] = &[
            0xd100_83ff, // 0x00: sub sp, sp, #32
            0xf900_0be0, // 0x04: str x0, [sp, #16]
            0x9100_53e0, // 0x08: add x0, sp, #20
            0x9400_0000, // 0x0c: bl helper (reloc)
            0x9100_83ff, // 0x10: add sp, sp, #32
            0xd65f_03c0, // 0x14: ret
        ];
        let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let target = TargetRef::Sym {
            name: "helper".to_string(),
            weak: false,
        };
        let relocs = vec![ParsedReloc {
            offset: 0x0c,
            kind: RelocKind::Call26,
            target: Some(target.clone()),
            addend: 0,
        }];
        let call_sigs = vec![CallSig {
            sym_id: 0,
            target,
            arg_count: 1,
            ret_count: 0,
            uses_sret: false,
            sret_override: None,
        }];
        let cfg = build_fn_mach_cfg(&bytes, &relocs, &call_sigs, &IndirectSigs::default())
            .expect("cfg");

        // Case 1: DWARF has 4B at [16, 20) and 4B at [20, 24) -> alloca covers [16, 24).
        let dwarf_both = vec![
            DwarfStackLocal {
                name: "a".to_string(),
                base: StackBase::Fbreg,
                offset: -16,
                size: 4,
            },
            DwarfStackLocal {
                name: "b".to_string(),
                base: StackBase::Fbreg,
                offset: -12,
                size: 4,
            },
        ];
        let layout1 = infer_frame_layout_with_dwarf(&cfg, 0, &[], &dwarf_both).expect("layout1");
        assert!(
            layout1
                .regions
                .iter()
                .any(|r| matches!(r, FrameRegion::Alloca { off: 16, sz, .. } if *sz >= 8)),
            "alloca must cover [16, 24) when start=20 has 4B DWARF local: {:?}",
            layout1.regions
        );

        // Case 2: DWARF has ONLY 4B at [16, 20) (start=20 unannotated) -> must NOT shrink to [16, 20).
        let dwarf_only_eff = vec![DwarfStackLocal {
            name: "a".to_string(),
            base: StackBase::Fbreg,
            offset: -16,
            size: 4,
        }];
        let layout2 =
            infer_frame_layout_with_dwarf(&cfg, 0, &[], &dwarf_only_eff).expect("layout2");
        assert!(
            layout2
                .regions
                .iter()
                .any(|r| matches!(r, FrameRegion::Alloca { off: 16, sz, .. } if *sz >= 16)),
            "alloca must fall back to hard_limit (covering start=20..32) when eff_start DWARF ends at start: {:?}",
            layout2.regions
        );

        // Case 3: DWARF has 2B at [20, 22) inside promoted 8B slot [16, 24) -> must cover pulled_end=24.
        let dwarf_small_start = vec![DwarfStackLocal {
            name: "b".to_string(),
            base: StackBase::Fbreg,
            offset: -12,
            size: 2,
        }];
        let layout3 =
            infer_frame_layout_with_dwarf(&cfg, 0, &[], &dwarf_small_start).expect("layout3");
        assert!(
            layout3
                .regions
                .iter()
                .any(|r| matches!(r, FrameRegion::Alloca { off: 16, sz, .. } if *sz >= 8)),
            "alloca must cover promoted slot extent [16, 24): {:?}",
            layout3.regions
        );
    }
}
