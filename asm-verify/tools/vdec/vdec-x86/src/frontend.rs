// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Thin x86-64 [`IsaFrontend`] implementation lifting concrete x86-64 machine
//! bytes into ProofLib V4 Core IR (`vdec_core`).
//!
//! Explicitly lowers all 8 mandatory adversarial x86-64 lifting shapes:
//! 1. Multi-effect single step (`add [rdi], eax` -> `Load` + `Add` + `Store` + exploded flags).
//! 2. Partial-register writes (`mov al, bl` / `mov ah, bl` -> `InsertBits`, folded by L2).
//! 3. Flag tri-state (`inc` preserves `cf`; `imul`/`bsf` kill undefined flags; `shl cl`
//!    conditionally preserves flags when `cl & mask == 0`).
//! 4. Self-looping string ops (`rep movsb`/`rep movsq`/`rep stosq` -> 1-block self-loop).
//! 5. Implicit-stack ops (`push`/`pop`/`call`/`ret` updating `rsp` and `[rsp]`).
//! 6. Faulting 128-by-64 `div`/`idiv` (`Op::Assert` + division op + undef flags).
//! 7. Aligned 128-bit SSE loads/stores (`movaps`/`movdqa` -> `Op::Assert ((addr & 15) == 0)`).
//! 8. Linux x86-64 `syscall` (`Op::Syscall` 6 args -> `rax` + explicit kills of `rcx`, `r11`).

use crate::call_conv::{
    LINUX_SYSCALL_ARGS, SYSV_GPR_ARGS, SYSV_XMM_ARGS, scan_x86_prologue, sysv_c_abi, sysv_default,
};
use crate::decode::{
    AluOp, BitTestOp, CondCode, DecodedX86Insn, MemAddr, MulDivOp, OpSize, Operand, Reg64, Reg8,
    RepPrefix, RmOperand, SegReg, ShiftCount, ShiftOp, SignExtOp, SseBitwiseOp, SseElemSize,
    SseFpBinOp, SsePackedIntOp, SseScalarWidth, SseShiftOp, SseShuffleOp, UnaryOp, VexBlendImmOp,
    VexBroadcastOp, VexPermOp, VexWidth, X86CryptoOp, X86Instr, XmmRm, decode_x86_insn,
    decode_x86_stream,
};
use crate::loc::X86Loc;
use crate::raw_islands::{X86RawId, x86_raw_island_table};
use anyhow::{Result, bail};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use vdec_core::call_conv::{CallConv, CallConvRegistry, CallConvSource, InferredCallConv};
use vdec_core::ir::{
    AllocaId, AllocaSlot, BinOp, BlockId, CmpPred, CorePureOp, MemOrder, MemW, Op, OvfPred,
    RawOpSpec, RawTiming, RmwOp, Term, Ty, UnOp, VarId, W,
};
use vdec_core::isa::{
    BlockCert1Hint, FaultKind, FrameChunkSpec, InsnEffect, IsaFrontend, IsaKind, LowerCtx,
    MachBlock, MachCfg, RelocInfo, RelocKind, SpillSlotDesc,
};

/// Dense jump-table dispatch metadata attached to an x86-64 `jmp r/m64` instruction for `Term::Switch`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86SwitchTable {
    /// Architectural location holding the dense `0..arms.len()-1` switch selector at the `jmp`.
    pub idx_loc: X86Loc,
    /// Ordered target byte offsets within the function (`arms[k]` is the destination for index `k`).
    pub arms: Vec<u64>,
}

/// Optional per-offset and default GPR arity overrides for indirect calls (`call r/m64`) and
/// indirect tail calls (`jmp r/m64`) in [`X86Frontend`].
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct X86IndirectSigs {
    /// Per-offset `call r/m64` `(n_args, n_rets)` GPR arities keyed by instruction byte offset.
    pub call_ind_by_off: BTreeMap<u64, (usize, usize)>,
    /// Default `call r/m64` `(n_args, n_rets)` GPR arity when an offset is not in `call_ind_by_off`.
    pub call_ind_default: Option<(usize, usize)>,
    /// Per-offset `jmp r/m64` indirect tail-call `n_args` GPR arity keyed by instruction byte offset.
    pub tail_jmp_by_off: BTreeMap<u64, usize>,
    /// Default `jmp r/m64` indirect tail-call `n_args` GPR arity when an offset is not in `tail_jmp_by_off`.
    pub tail_jmp_default: Option<usize>,
}

impl X86IndirectSigs {
    pub fn lookup_call_ind(&self, off: u64) -> Option<(usize, usize)> {
        self.call_ind_by_off
            .get(&off)
            .copied()
            .or(self.call_ind_default)
    }

    pub fn lookup_tail_jmp(&self, off: u64) -> Option<usize> {
        self.tail_jmp_by_off
            .get(&off)
            .copied()
            .or(self.tail_jmp_default)
    }
}

/// Thin x86-64 V4 ISA frontend.
#[derive(Debug, Default, Clone)]
pub struct X86Frontend {
    jump_tables: BTreeMap<u64, X86SwitchTable>,
    /// Byte offsets marked as unreachable cold blocks (`dead := true`, `insnsLen := 0`).
    dead_offsets: BTreeSet<u64>,
    /// Optional indirect call (`call r/m64`) and indirect tail-call (`jmp r/m64`) arity overrides.
    indirect_sigs: X86IndirectSigs,
}

impl X86Frontend {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_jump_tables(jump_tables: BTreeMap<u64, X86SwitchTable>) -> Self {
        Self {
            jump_tables,
            dead_offsets: BTreeSet::new(),
            indirect_sigs: X86IndirectSigs::default(),
        }
    }

    pub fn with_dead_offsets(mut self, dead_offsets: BTreeSet<u64>) -> Self {
        self.dead_offsets = dead_offsets;
        self
    }

    pub fn with_indirect_sigs(mut self, indirect_sigs: X86IndirectSigs) -> Self {
        self.indirect_sigs = indirect_sigs;
        self
    }

    fn resolve_call_ind_call_conv(&self, off: u64) -> CallConv<X86Loc> {
        if let Some((n_args, n_rets)) = self.indirect_sigs.lookup_call_ind(off) {
            sysv_c_abi(format!("sysv_ind_{n_args}_{n_rets}"), n_args, n_rets, 0, 0)
        } else {
            sysv_default()
        }
    }

    fn resolve_tail_jmp_call_conv(
        &self,
        off: u64,
        entry_cc: &CallConv<X86Loc>,
    ) -> CallConv<X86Loc> {
        if let Some(n_args) = self.indirect_sigs.lookup_tail_jmp(off) {
            let arg_locs: Vec<X86Loc> = SYSV_GPR_ARGS[..n_args.min(6)].to_vec();
            CallConv {
                name: format!("sysv_tail_ind_{}_{}", arg_locs.len(), entry_cc.ret_locs.len()),
                arg_locs,
                ret_locs: entry_cc.ret_locs.clone(),
                preserved_locs: entry_cc.preserved_locs.clone(),
                sret_loc: entry_cc.sret_loc,
            }
        } else {
            entry_cc.clone()
        }
    }

    /// Reachability-only CFG discovery from `entry_off`, stopping at configured `dead_offsets`
    /// (emitted as empty cold blocks with `insns = []` and `dead = true`) and pruning unreachable
    /// code/padding.
    fn decode_cfg_reachable(
        &self,
        fn_name: &str,
        bytes: &[u8],
        entry_off: u64,
        relocs: &[RelocInfo],
        reloc_by_off: &BTreeMap<u64, &RelocInfo>,
        cc_registry: &CallConvRegistry<X86Loc>,
    ) -> Result<MachCfg<DecodedX86Insn, X86Loc>> {
        let total_len = bytes.len() as u64;
        if entry_off >= total_len {
            bail!(
                "x86-64 function `{}` entry offset 0x{:x} is out of bounds (len 0x{:x})",
                fn_name,
                entry_off,
                total_len
            );
        }
        let is_noreturn_call = |ins: &DecodedX86Insn| -> bool {
            let sym_name = find_reloc_in_range(reloc_by_off, ins.off, ins.next_off())
                .map(|r| r.sym_name.as_str())
                .unwrap_or("");
            if sym_name.is_empty() {
                false
            } else {
                resolve_x86_call_conv(sym_name, sysv_default(), cc_registry).is_noreturn
            }
        };

        let mut decoded_map: BTreeMap<u64, DecodedX86Insn> = BTreeMap::new();
        let mut leaders: BTreeSet<u64> = BTreeSet::new();
        leaders.insert(entry_off);
        let mut visited: BTreeSet<u64> = BTreeSet::new();
        let mut work: VecDeque<u64> = VecDeque::from([entry_off]);

        while let Some(off) = work.pop_front() {
            if self.dead_offsets.contains(&off) {
                leaders.insert(off);
                continue;
            }
            if !visited.insert(off) {
                continue;
            }
            if off >= total_len {
                bail!(
                    "x86-64 function `{}` out-of-bounds offset 0x{:x} (len 0x{:x})",
                    fn_name,
                    off,
                    total_len
                );
            }
            let ins = decode_x86_insn(&bytes[off as usize..], off)?;
            let next_off = ins.next_off();
            if ins.instr.is_self_loop() {
                leaders.insert(ins.off);
                if next_off < total_len {
                    leaders.insert(next_off);
                    work.push_back(next_off);
                }
            } else {
                match ins.instr {
                    X86Instr::JmpRel { disp } => {
                        if find_reloc_in_range(reloc_by_off, ins.off, next_off).is_none() {
                            let target = (next_off as i64).wrapping_add(disp) as u64;
                            if target < total_len {
                                leaders.insert(target);
                                work.push_back(target);
                            }
                        }
                    }
                    X86Instr::JccRel { disp, .. } => {
                        let target = (next_off as i64).wrapping_add(disp) as u64;
                        if target < total_len {
                            leaders.insert(target);
                            work.push_back(target);
                        }
                        if next_off < total_len {
                            leaders.insert(next_off);
                            work.push_back(next_off);
                        }
                    }
                    X86Instr::JmpInd { .. } => {
                        if let Some(jt) = self.jump_tables.get(&ins.off) {
                            for &tgt in &jt.arms {
                                if tgt < total_len {
                                    leaders.insert(tgt);
                                    work.push_back(tgt);
                                }
                            }
                        }
                    }
                    X86Instr::Ret { .. } | X86Instr::Trap => {}
                    X86Instr::CallRel { .. } => {
                        if !is_noreturn_call(&ins) && next_off < total_len {
                            work.push_back(next_off);
                        }
                    }
                    _ => {
                        if next_off < total_len {
                            work.push_back(next_off);
                        }
                    }
                }
            }
            decoded_map.insert(off, ins);
        }

        let leader_vec: Vec<u64> = leaders.into_iter().collect();
        let off_to_blk: BTreeMap<u64, BlockId> = leader_vec
            .iter()
            .enumerate()
            .map(|(i, &off)| (off, i as BlockId))
            .collect();

        let mut blocks = Vec::with_capacity(leader_vec.len());
        let mut synthetic_exit: Option<BlockId> = None;

        for (bi, &start_off) in leader_vec.iter().enumerate() {
            let blk_id = bi as BlockId;
            if self.dead_offsets.contains(&start_off) {
                blocks.push(MachBlock {
                    id: blk_id,
                    start_off,
                    insns: Vec::new(),
                    succs: Vec::new(),
                    is_exit: false,
                    is_cold: true,
                    static_pcs: Vec::new(),
                });
                continue;
            }
            let end_off = leader_vec.get(bi + 1).copied().unwrap_or(total_len);
            let mut insns = Vec::new();
            let mut static_pcs = Vec::new();
            let mut cur = start_off;
            while cur < end_off {
                let Some(ins) = decoded_map.get(&cur) else {
                    break;
                };
                static_pcs.push(cur);
                let is_nr =
                    matches!(ins.instr, X86Instr::CallRel { .. }) && is_noreturn_call(ins);
                let is_term = ins.instr.is_terminator() || is_nr;
                let next = ins.next_off();
                insns.push(ins.clone());
                if is_term || next <= cur {
                    break;
                }
                cur = next;
            }

            let mut succs = Vec::new();
            let mut is_exit = false;
            let mut is_cold = false;
            if let Some(last) = insns.last() {
                let fallthrough = last.next_off();
                if last.instr.is_self_loop() {
                    let exit_blk = if let Some(&fb) = off_to_blk.get(&fallthrough) {
                        fb
                    } else {
                        *synthetic_exit.get_or_insert(leader_vec.len() as BlockId)
                    };
                    succs.push(blk_id);
                    if exit_blk != blk_id {
                        succs.push(exit_blk);
                    }
                } else {
                    match last.instr {
                        X86Instr::Trap => {
                            is_cold = true;
                        }
                        X86Instr::CallRel { .. } if is_noreturn_call(last) => {
                            is_cold = true;
                        }
                        X86Instr::Ret { .. } => {
                            is_exit = true;
                        }
                        X86Instr::JmpInd { .. } => {
                            if let Some(jt) = self.jump_tables.get(&last.off) {
                                for &tgt in &jt.arms {
                                    if let Some(&tb) = off_to_blk.get(&tgt)
                                        && !succs.contains(&tb)
                                    {
                                        succs.push(tb);
                                    }
                                }
                            } else {
                                is_exit = true;
                            }
                        }
                        X86Instr::JmpRel { disp } => {
                            if find_reloc_in_range(reloc_by_off, last.off, fallthrough).is_some() {
                                is_exit = true;
                            } else {
                                let target = (fallthrough as i64).wrapping_add(disp) as u64;
                                if let Some(&tb) = off_to_blk.get(&target) {
                                    succs.push(tb);
                                } else {
                                    is_exit = true;
                                }
                            }
                        }
                        X86Instr::JccRel { disp, .. } => {
                            let target = (fallthrough as i64).wrapping_add(disp) as u64;
                            if let Some(&tb) = off_to_blk.get(&target) {
                                succs.push(tb);
                            }
                            if let Some(&fb) = off_to_blk.get(&fallthrough)
                                && !succs.contains(&fb)
                            {
                                succs.push(fb);
                            }
                        }
                        _ => {
                            if let Some(&fb) = off_to_blk.get(&fallthrough) {
                                succs.push(fb);
                            } else {
                                is_exit = true;
                            }
                        }
                    }
                }
            } else {
                is_cold = true;
            }

            blocks.push(MachBlock {
                id: blk_id,
                start_off,
                insns,
                succs,
                is_exit,
                is_cold,
                static_pcs,
            });
        }

        if let Some(syn_id) = synthetic_exit {
            blocks.push(MachBlock {
                id: syn_id,
                start_off: total_len,
                insns: vec![DecodedX86Insn {
                    off: total_len,
                    len: 0,
                    bytes: vec![],
                    instr: X86Instr::Ret { imm16: 0 },
                }],
                succs: vec![],
                is_exit: true,
                is_cold: false,
                static_pcs: vec![total_len],
            });
        }

        let entry = off_to_blk[&entry_off];
        let entry_instrs: Vec<X86Instr> = blocks[entry as usize]
            .insns
            .iter()
            .map(|d| d.instr.clone())
            .collect();
        let prologue = scan_x86_prologue(&entry_instrs);

        Ok(MachCfg {
            name: fn_name.to_string(),
            entry,
            blocks,
            prologue,
            allocas: Vec::new(),
            relocs: relocs.to_vec(),
        })
    }
}

/// Look up the relocation whose ELF patch offset falls inside `[ins_off, next_off)`.
fn find_reloc_in_range<'a>(
    reloc_by_off: &BTreeMap<u64, &'a RelocInfo>,
    ins_off: u64,
    next_off: u64,
) -> Option<&'a RelocInfo> {
    if next_off <= ins_off {
        return None;
    }
    reloc_by_off
        .range(ins_off..next_off)
        .next()
        .map(|(_, &r)| r)
}

/// Slice variant of [`find_reloc_in_range`] for `cfg.relocs`.
fn find_reloc_slice_in_range(
    relocs: &[RelocInfo],
    ins_off: u64,
    next_off: u64,
) -> Option<&RelocInfo> {
    relocs
        .iter()
        .find(|r| r.offset >= ins_off && r.offset < next_off)
}

fn push_mem_reads(addr: &MemAddr, reads: &mut Vec<X86Loc>) {
    if let Some(b) = addr.base {
        reads.push(b.to_loc());
    }
    if let Some((idx, _)) = addr.index {
        reads.push(idx.to_loc());
    }
}

fn push_rm_reads(rm: RmOperand, reads: &mut Vec<X86Loc>) {
    match rm {
        RmOperand::Reg64(r) => reads.push(r.to_loc()),
        RmOperand::Reg8(r) => reads.push(r.to_loc()),
        RmOperand::Mem(addr) => push_mem_reads(&addr, reads),
    }
}

fn push_op_reads(op: Operand, reads: &mut Vec<X86Loc>) {
    if let Operand::Rm(rm) = op {
        push_rm_reads(rm, reads);
    }
}

fn push_xmm_rm_reads(rm: XmmRm, reads: &mut Vec<X86Loc>) {
    match rm {
        XmmRm::Xmm(x) => reads.push(x.to_loc()),
        XmmRm::Mem(addr) => push_mem_reads(&addr, reads),
    }
}

/// Record reads/writes when overwriting `dst` at width `sz`.
/// 8-bit and 16-bit GPR writes preserve the upper bits, so they also read the parent GPR.
fn push_rm_write_only(sz: OpSize, dst: RmOperand, reads: &mut Vec<X86Loc>, writes: &mut Vec<X86Loc>) {
    match dst {
        RmOperand::Reg64(r) => {
            if matches!(sz, OpSize::B8 | OpSize::W16) {
                reads.push(r.to_loc());
            }
            writes.push(r.to_loc());
        }
        RmOperand::Reg8(r) => {
            reads.push(r.to_loc());
            writes.push(r.to_loc());
        }
        RmOperand::Mem(addr) => push_mem_reads(&addr, reads),
    }
}

fn push_cc_reads(cc: CondCode, reads: &mut Vec<X86Loc>) {
    match cc {
        CondCode::O | CondCode::No => reads.push(X86Loc::Of),
        CondCode::B | CondCode::Ae => reads.push(X86Loc::Cf),
        CondCode::E | CondCode::Ne => reads.push(X86Loc::Zf),
        CondCode::Be | CondCode::A => reads.extend([X86Loc::Cf, X86Loc::Zf]),
        CondCode::S | CondCode::Ns => reads.push(X86Loc::Sf),
        CondCode::P | CondCode::Np => reads.push(X86Loc::Pf),
        CondCode::L | CondCode::Ge => reads.extend([X86Loc::Sf, X86Loc::Of]),
        CondCode::Le | CondCode::G => reads.extend([X86Loc::Zf, X86Loc::Sf, X86Loc::Of]),
    }
}

fn lower_cond(cc: CondCode, ctx: &mut LowerCtx<X86Loc>) -> VarId {
    match cc {
        CondCode::O => ctx.read_loc(X86Loc::Of),
        CondCode::No => {
            let v = ctx.read_loc(X86Loc::Of);
            ctx.emit_pure(CorePureOp::BoolNot, vec![v])
        }
        CondCode::B => ctx.read_loc(X86Loc::Cf),
        CondCode::Ae => {
            let v = ctx.read_loc(X86Loc::Cf);
            ctx.emit_pure(CorePureOp::BoolNot, vec![v])
        }
        CondCode::E => ctx.read_loc(X86Loc::Zf),
        CondCode::Ne => {
            let v = ctx.read_loc(X86Loc::Zf);
            ctx.emit_pure(CorePureOp::BoolNot, vec![v])
        }
        CondCode::Be => {
            let cf = ctx.read_loc(X86Loc::Cf);
            let zf = ctx.read_loc(X86Loc::Zf);
            ctx.emit_pure(CorePureOp::BoolOr, vec![cf, zf])
        }
        CondCode::A => {
            let cf = ctx.read_loc(X86Loc::Cf);
            let zf = ctx.read_loc(X86Loc::Zf);
            let or = ctx.emit_pure(CorePureOp::BoolOr, vec![cf, zf]);
            ctx.emit_pure(CorePureOp::BoolNot, vec![or])
        }
        CondCode::S => ctx.read_loc(X86Loc::Sf),
        CondCode::Ns => {
            let v = ctx.read_loc(X86Loc::Sf);
            ctx.emit_pure(CorePureOp::BoolNot, vec![v])
        }
        CondCode::P => ctx.read_loc(X86Loc::Pf),
        CondCode::Np => {
            let v = ctx.read_loc(X86Loc::Pf);
            ctx.emit_pure(CorePureOp::BoolNot, vec![v])
        }
        CondCode::L => {
            let sf = ctx.read_loc(X86Loc::Sf);
            let of = ctx.read_loc(X86Loc::Of);
            ctx.emit_pure(CorePureOp::BoolXor, vec![sf, of])
        }
        CondCode::Ge => {
            let sf = ctx.read_loc(X86Loc::Sf);
            let of = ctx.read_loc(X86Loc::Of);
            let l = ctx.emit_pure(CorePureOp::BoolXor, vec![sf, of]);
            ctx.emit_pure(CorePureOp::BoolNot, vec![l])
        }
        CondCode::Le => {
            let zf = ctx.read_loc(X86Loc::Zf);
            let sf = ctx.read_loc(X86Loc::Sf);
            let of = ctx.read_loc(X86Loc::Of);
            let l = ctx.emit_pure(CorePureOp::BoolXor, vec![sf, of]);
            ctx.emit_pure(CorePureOp::BoolOr, vec![zf, l])
        }
        CondCode::G => {
            let zf = ctx.read_loc(X86Loc::Zf);
            let sf = ctx.read_loc(X86Loc::Sf);
            let of = ctx.read_loc(X86Loc::Of);
            let l = ctx.emit_pure(CorePureOp::BoolXor, vec![sf, of]);
            let le = ctx.emit_pure(CorePureOp::BoolOr, vec![zf, l]);
            ctx.emit_pure(CorePureOp::BoolNot, vec![le])
        }
    }
}

fn lower_mem_addr(
    addr: &MemAddr,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    is_lea: bool,
    ctx: &mut LowerCtx<X86Loc>,
) -> VarId {
    if addr.rip_rel {
        if let Some(rel) = reloc {
            let sym_addend = rel.kind.x86_sym_addend(rel.offset, next_off, rel.addend);
            let sym = ctx.intern_sym(rel.sym_name.clone(), rel.is_local_atom);
            if is_lea {
                ctx.record_sym_site(sym, rel.sym_name.clone(), rel.offset, sym_addend);
            }
            ctx.record_data_ref_site(
                sym,
                rel.sym_name.clone(),
                rel.offset,
                sym_addend,
                sym_addend,
            );
            return ctx.emit_pure(
                CorePureOp::SymAddr {
                    sym,
                    addend: sym_addend,
                },
                vec![],
            );
        }
        let target = (next_off as i64).wrapping_add(addr.disp) as u64;
        return ctx.emit_pure(CorePureOp::Const(W::W64, target), vec![]);
    }

    let mut acc: Option<VarId> = match addr.seg {
        SegReg::Fs | SegReg::Gs => Some(ctx.emit_pure(CorePureOp::TlsBase, vec![])),
        SegReg::None => None,
    };

    if let Some(base) = addr.base {
        let bv = ctx.read_loc(base.to_loc());
        acc = Some(match acc {
            Some(a) => ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![a, bv]),
            None => bv,
        });
    }

    if let Some((idx, scale)) = addr.index {
        let iv = ctx.read_loc(idx.to_loc());
        let scaled = if scale.shift() == 0 {
            iv
        } else {
            let sh = ctx.emit_pure(CorePureOp::Const(W::W64, scale.shift() as u64), vec![]);
            ctx.emit_pure(CorePureOp::Bin(BinOp::Shl, W::W64), vec![iv, sh])
        };
        acc = Some(match acc {
            Some(a) => ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![a, scaled]),
            None => scaled,
        });
    }

    if let Some(rel) = reloc
        && matches!(rel.kind, RelocKind::Abs32 | RelocKind::Abs64)
    {
        let sym_addend = rel.kind.x86_sym_addend(rel.offset, next_off, rel.addend);
        let sym = ctx.intern_sym(rel.sym_name.clone(), rel.is_local_atom);
        if is_lea {
            ctx.record_sym_site(sym, rel.sym_name.clone(), rel.offset, sym_addend);
        }
        ctx.record_data_ref_site(
            sym,
            rel.sym_name.clone(),
            rel.offset,
            sym_addend,
            sym_addend,
        );
        let sym_v = ctx.emit_pure(
            CorePureOp::SymAddr {
                sym,
                addend: sym_addend,
            },
            vec![],
        );
        acc = Some(match acc {
            Some(a) => ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![a, sym_v]),
            None => sym_v,
        });
    } else if addr.disp != 0 || acc.is_none() {
        let dv = ctx.emit_pure(CorePureOp::Const(W::W64, addr.disp as u64), vec![]);
        acc = Some(match acc {
            Some(a) => ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![a, dv]),
            None => dv,
        });
    }

    let mut ea = acc.unwrap();
    if addr.addr32 {
        let lo32 = ctx.emit_pure(
            CorePureOp::Trunc {
                src: W::W64,
                dst: W::W32,
            },
            vec![ea],
        );
        ea = ctx.emit_pure(
            CorePureOp::Zext {
                src: W::W32,
                dst: W::W64,
            },
            vec![lo32],
        );
    }
    ea
}

fn trunc_from_64(val64: VarId, dst: W, ctx: &mut LowerCtx<X86Loc>) -> VarId {
    if dst == W::W64 {
        val64
    } else {
        ctx.emit_pure(CorePureOp::Trunc { src: W::W64, dst }, vec![val64])
    }
}

fn zext_to_64(val: VarId, src: W, ctx: &mut LowerCtx<X86Loc>) -> VarId {
    if src == W::W64 {
        val
    } else {
        ctx.emit_pure(CorePureOp::Zext { src, dst: W::W64 }, vec![val])
    }
}

fn read_reg8(r: Reg8, ctx: &mut LowerCtx<X86Loc>) -> VarId {
    let v64 = ctx.read_loc(r.to_loc());
    if r.bit_offset() == 0 {
        ctx.emit_pure(
            CorePureOp::Trunc {
                src: W::W64,
                dst: W::W8,
            },
            vec![v64],
        )
    } else {
        let sh = ctx.emit_pure(CorePureOp::Const(W::W64, r.bit_offset() as u64), vec![]);
        let shifted = ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, W::W64), vec![v64, sh]);
        ctx.emit_pure(
            CorePureOp::Trunc {
                src: W::W64,
                dst: W::W8,
            },
            vec![shifted],
        )
    }
}

fn write_reg8(r: Reg8, val8: VarId, ctx: &mut LowerCtx<X86Loc>) {
    let base = ctx.read_loc(r.to_loc());
    let val64 = zext_to_64(val8, W::W8, ctx);
    let updated = ctx.emit_pure(
        CorePureOp::InsertBits {
            w: W::W64,
            lo: r.bit_offset(),
            width: 8,
        },
        vec![base, val64],
    );
    ctx.write_loc(r.to_loc(), updated);
}

fn write_gpr_sized(r: Reg64, sz: OpSize, val: VarId, ctx: &mut LowerCtx<X86Loc>) {
    match sz {
        OpSize::B8 => write_reg8(Reg8::Low(r), val, ctx),
        OpSize::W16 => {
            let base = ctx.read_loc(r.to_loc());
            let val64 = zext_to_64(val, W::W16, ctx);
            let updated = ctx.emit_pure(
                CorePureOp::InsertBits {
                    w: W::W64,
                    lo: 0,
                    width: 16,
                },
                vec![base, val64],
            );
            ctx.write_loc(r.to_loc(), updated);
        }
        OpSize::D32 => {
            // 32-bit GPR writes zero-extend into the full 64-bit architectural register.
            let z = ctx.emit_pure(
                CorePureOp::Zext {
                    src: W::W32,
                    dst: W::W64,
                },
                vec![val],
            );
            ctx.write_loc(r.to_loc(), z);
        }
        OpSize::Q64 => ctx.write_loc(r.to_loc(), val),
    }
}

fn read_rm(
    sz: OpSize,
    rm: RmOperand,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) -> (VarId, Option<VarId>) {
    match rm {
        RmOperand::Reg64(r) => {
            let v64 = ctx.read_loc(r.to_loc());
            (trunc_from_64(v64, sz.to_w(), ctx), None)
        }
        RmOperand::Reg8(r) => (read_reg8(r, ctx), None),
        RmOperand::Mem(addr) => {
            let ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
            let loaded = ctx.emit_op(
                vec![Ty::Int(sz.to_w())],
                Op::Load {
                    w: sz.to_mem_w(),
                    addr: ea,
                },
            )[0];
            (loaded, Some(ea))
        }
    }
}

fn write_rm(
    sz: OpSize,
    rm: RmOperand,
    val: VarId,
    cached_ea: Option<VarId>,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) {
    match rm {
        RmOperand::Reg64(r) => write_gpr_sized(r, sz, val, ctx),
        RmOperand::Reg8(r) => write_reg8(r, val, ctx),
        RmOperand::Mem(addr) => {
            let ea =
                cached_ea.unwrap_or_else(|| lower_mem_addr(&addr, next_off, reloc, false, ctx));
            ctx.emit_op(
                vec![],
                Op::Store {
                    w: sz.to_mem_w(),
                    addr: ea,
                    val,
                },
            );
        }
    }
}

fn read_operand(
    sz: OpSize,
    op: Operand,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) -> VarId {
    match op {
        Operand::Rm(rm) => read_rm(sz, rm, next_off, reloc, ctx).0,
        Operand::Imm(imm) => ctx.emit_pure(CorePureOp::Const(sz.to_w(), imm), vec![]),
    }
}

fn emit_align16_assert(addr: VarId, ctx: &mut LowerCtx<X86Loc>) {
    let mask15 = ctx.emit_pure(CorePureOp::Const(W::W64, 15), vec![]);
    let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
    let rem = ctx.emit_pure(CorePureOp::Bin(BinOp::And, W::W64), vec![addr, mask15]);
    let aligned = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![rem, zero]);
    ctx.emit_assert(aligned);
}

fn emit_align32_assert(addr: VarId, ctx: &mut LowerCtx<X86Loc>) {
    let mask31 = ctx.emit_pure(CorePureOp::Const(W::W64, 31), vec![]);
    let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
    let rem = ctx.emit_pure(CorePureOp::Bin(BinOp::And, W::W64), vec![addr, mask31]);
    let aligned = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![rem, zero]);
    ctx.emit_assert(aligned);
}

fn read_ymm_rm256(
    rm: XmmRm,
    align32: bool,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) -> (VarId, VarId) {
    match rm {
        XmmRm::Xmm(x) => (ctx.read_loc(x.to_loc()), ctx.read_loc(x.to_ymm_hi_loc())),
        XmmRm::Mem(addr) => {
            let ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
            if align32 {
                emit_align32_assert(ea, ctx);
            }
            let lo = ctx.emit_op(
                vec![Ty::V128],
                Op::Load {
                    w: MemW::W128,
                    addr: ea,
                },
            )[0];
            let sixteen = ctx.emit_pure(CorePureOp::Const(W::W64, 16), vec![]);
            let ea_hi = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![ea, sixteen]);
            let hi = ctx.emit_op(
                vec![Ty::V128],
                Op::Load {
                    w: MemW::W128,
                    addr: ea_hi,
                },
            )[0];
            (lo, hi)
        }
    }
}

fn sse_bitwise_raw_id(op: SseBitwiseOp) -> u32 {
    match op {
        SseBitwiseOp::Pxor | SseBitwiseOp::Xorps | SseBitwiseOp::Xorpd => X86RawId::Pxor.id(),
        SseBitwiseOp::Pand | SseBitwiseOp::Andps | SseBitwiseOp::Andpd => X86RawId::Pand.id(),
        SseBitwiseOp::Por | SseBitwiseOp::Orps | SseBitwiseOp::Orpd => X86RawId::Por.id(),
        SseBitwiseOp::Pandn | SseBitwiseOp::Andnps | SseBitwiseOp::Andnpd => X86RawId::Pandn.id(),
    }
}

fn sse_packed_raw_id(op: SsePackedIntOp) -> u32 {
    match op {
        SsePackedIntOp::Padd(SseElemSize::B8) => X86RawId::Paddb,
        SsePackedIntOp::Padd(SseElemSize::W16) => X86RawId::Paddw,
        SsePackedIntOp::Padd(SseElemSize::D32) => X86RawId::Paddd,
        SsePackedIntOp::Padd(SseElemSize::Q64) => X86RawId::Paddq,
        SsePackedIntOp::Psub(SseElemSize::B8) => X86RawId::Psubb,
        SsePackedIntOp::Psub(SseElemSize::W16) => X86RawId::Psubw,
        SsePackedIntOp::Psub(SseElemSize::D32) => X86RawId::Psubd,
        SsePackedIntOp::Psub(SseElemSize::Q64) => X86RawId::Psubq,
        SsePackedIntOp::Pcmpeq(SseElemSize::B8) => X86RawId::Pcmpeqb,
        SsePackedIntOp::Pcmpeq(SseElemSize::W16) => X86RawId::Pcmpeqw,
        SsePackedIntOp::Pcmpeq(SseElemSize::D32) => X86RawId::Pcmpeqd,
        SsePackedIntOp::Pcmpeq(SseElemSize::Q64) => X86RawId::Pcmpeqd,
        SsePackedIntOp::Pcmpgt(SseElemSize::B8) => X86RawId::Pcmpgtb,
        SsePackedIntOp::Pcmpgt(SseElemSize::W16) => X86RawId::Pcmpgtw,
        SsePackedIntOp::Pcmpgt(SseElemSize::D32) => X86RawId::Pcmpgtd,
        SsePackedIntOp::Pcmpgt(SseElemSize::Q64) => X86RawId::Pcmpgtd,
        SsePackedIntOp::Punpckl(SseElemSize::B8) => X86RawId::Punpcklbw,
        SsePackedIntOp::Punpckl(SseElemSize::W16) => X86RawId::Punpcklwd,
        SsePackedIntOp::Punpckl(SseElemSize::D32) => X86RawId::Punpckldq,
        SsePackedIntOp::Punpckl(SseElemSize::Q64) => X86RawId::Punpcklqdq,
        SsePackedIntOp::Punpckh(SseElemSize::B8) => X86RawId::Punpckhbw,
        SsePackedIntOp::Punpckh(SseElemSize::W16) => X86RawId::Punpckhwd,
        SsePackedIntOp::Punpckh(SseElemSize::D32) => X86RawId::Punpckhdq,
        SsePackedIntOp::Punpckh(SseElemSize::Q64) => X86RawId::Punpckhqdq,
        SsePackedIntOp::Pminub => X86RawId::Pminub,
        SsePackedIntOp::Pmaxub => X86RawId::Pmaxub,
        SsePackedIntOp::Pavgb => X86RawId::Pavgb,
        SsePackedIntOp::Pmuludq => X86RawId::Pmuludq,
        SsePackedIntOp::Packuswb => X86RawId::Packuswb,
        SsePackedIntOp::Pshufb => X86RawId::Pshufb,
        SsePackedIntOp::Pmulhuw => X86RawId::Pmulhuw,
        SsePackedIntOp::Pmullw => X86RawId::Pmullw,
        SsePackedIntOp::Psubusb => X86RawId::Psubusb,
        SsePackedIntOp::Pmaddubsw => X86RawId::Pmaddubsw,
        SsePackedIntOp::Pmaddwd => X86RawId::Pmaddwd,
    }
    .id()
}

fn sse_shift_imm_raw_id(op: SseShiftOp) -> u32 {
    match op {
        SseShiftOp::Pslldq => X86RawId::Pslldq,
        SseShiftOp::Psrldq => X86RawId::Psrldq,
        SseShiftOp::Psll(SseElemSize::W16) => X86RawId::Psllw,
        SseShiftOp::Psll(SseElemSize::D32) => X86RawId::Pslld,
        SseShiftOp::Psll(SseElemSize::Q64 | SseElemSize::B8) => X86RawId::Psllq,
        SseShiftOp::Psrl(SseElemSize::W16) => X86RawId::Psrlw,
        SseShiftOp::Psrl(SseElemSize::D32) => X86RawId::Psrld,
        SseShiftOp::Psrl(SseElemSize::Q64 | SseElemSize::B8) => X86RawId::Psrlq,
        SseShiftOp::Psra(SseElemSize::W16) => X86RawId::Psraw,
        SseShiftOp::Psra(SseElemSize::D32 | SseElemSize::Q64 | SseElemSize::B8) => X86RawId::Psrad,
    }
    .id()
}

fn read_xmm_rm128(
    rm: XmmRm,
    align16: bool,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) -> VarId {
    match rm {
        XmmRm::Xmm(x) => ctx.read_loc(x.to_loc()),
        XmmRm::Mem(addr) => {
            let ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
            if align16 {
                emit_align16_assert(ea, ctx);
            }
            ctx.emit_op(
                vec![Ty::V128],
                Op::Load {
                    w: MemW::W128,
                    addr: ea,
                },
            )[0]
        }
    }
}

fn zext_64_to_v128(lo64: VarId, ctx: &mut LowerCtx<X86Loc>) -> VarId {
    ctx.emit_op(
        vec![Ty::V128],
        Op::IsaRaw {
            id: X86RawId::Zext64ToV128.id(),
            args: vec![lo64],
        },
    )[0]
}

fn trunc_v128_to_64(v128: VarId, ctx: &mut LowerCtx<X86Loc>) -> VarId {
    ctx.emit_op(
        vec![Ty::Int(W::W64)],
        Op::IsaRaw {
            id: X86RawId::TruncV128To64.id(),
            args: vec![v128],
        },
    )[0]
}

fn read_xmm_rm64_into_v128(
    rm: XmmRm,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) -> VarId {
    match rm {
        XmmRm::Xmm(x) => ctx.read_loc(x.to_loc()),
        XmmRm::Mem(addr) => {
            let ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
            let lo = ctx.emit_op(
                vec![Ty::Int(W::W64)],
                Op::Load {
                    w: MemW::W64,
                    addr: ea,
                },
            )[0];
            zext_64_to_v128(lo, ctx)
        }
    }
}

fn read_xmm_rm32_into_v128(
    rm: XmmRm,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) -> VarId {
    match rm {
        XmmRm::Xmm(x) => ctx.read_loc(x.to_loc()),
        XmmRm::Mem(addr) => {
            let ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
            let lo32 = ctx.emit_op(
                vec![Ty::Int(W::W32)],
                Op::Load {
                    w: MemW::W32,
                    addr: ea,
                },
            )[0];
            let lo64 = zext_to_64(lo32, W::W32, ctx);
            zext_64_to_v128(lo64, ctx)
        }
    }
}

fn read_xmm_rm_scalar_into_v128(
    w: SseScalarWidth,
    rm: XmmRm,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) -> VarId {
    match w {
        SseScalarWidth::F32 => read_xmm_rm32_into_v128(rm, next_off, reloc, ctx),
        SseScalarWidth::F64 => read_xmm_rm64_into_v128(rm, next_off, reloc, ctx),
    }
}

fn emit_zf_sf_pf(w: W, res: VarId, ctx: &mut LowerCtx<X86Loc>) -> (VarId, VarId, VarId) {
    let zero = ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
    let zf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![res, zero]);
    let sf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![res, zero]);
    let lo8 = if w == W::W8 {
        res
    } else {
        ctx.emit_pure(
            CorePureOp::Trunc {
                src: w,
                dst: W::W8,
            },
            vec![res],
        )
    };
    let pf = ctx.emit_pure(CorePureOp::Parity8, vec![lo8]);
    (zf, sf, pf)
}

fn emit_af_half_carry(w: W, lhs: VarId, rhs: VarId, res: VarId, ctx: &mut LowerCtx<X86Loc>) -> VarId {
    let x1 = ctx.emit_pure(CorePureOp::Bin(BinOp::Xor, w), vec![lhs, rhs]);
    let x2 = ctx.emit_pure(CorePureOp::Bin(BinOp::Xor, w), vec![x1, res]);
    let bit4 = ctx.emit_pure(CorePureOp::Const(w, 0x10), vec![]);
    let masked = ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![x2, bit4]);
    let zero = ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
    ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ne, w), vec![masked, zero])
}

fn emit_logic_flags(w: W, res: VarId, ctx: &mut LowerCtx<X86Loc>) {
    let (zf, sf, pf) = emit_zf_sf_pf(w, res, ctx);
    let fls = ctx.emit_pure(CorePureOp::ConstBool(false), vec![]);
    ctx.write_loc(X86Loc::Zf, zf);
    ctx.write_loc(X86Loc::Sf, sf);
    ctx.write_loc(X86Loc::Pf, pf);
    ctx.write_loc(X86Loc::Cf, fls);
    ctx.write_loc(X86Loc::Of, fls);
    ctx.kill_loc(X86Loc::Af);
}

fn lower_alu(
    op: AluOp,
    sz: OpSize,
    dst: RmOperand,
    src: Operand,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) {
    let w = sz.to_w();
    let (lhs, cached_ea) = read_rm(sz, dst, next_off, reloc, ctx);
    let rhs = read_operand(sz, src, next_off, reloc, ctx);

    match op {
        AluOp::Add => {
            let res = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, w), vec![lhs, rhs]);
            write_rm(sz, dst, res, cached_ea, next_off, reloc, ctx);
            let (zf, sf, pf) = emit_zf_sf_pf(w, res, ctx);
            let cf = ctx.emit_pure(CorePureOp::Ovf(OvfPred::AddUnsigned, w), vec![lhs, rhs]);
            let of = ctx.emit_pure(CorePureOp::Ovf(OvfPred::AddSigned, w), vec![lhs, rhs]);
            let af = emit_af_half_carry(w, lhs, rhs, res, ctx);
            ctx.write_loc(X86Loc::Zf, zf);
            ctx.write_loc(X86Loc::Sf, sf);
            ctx.write_loc(X86Loc::Pf, pf);
            ctx.write_loc(X86Loc::Cf, cf);
            ctx.write_loc(X86Loc::Of, of);
            ctx.write_loc(X86Loc::Af, af);
        }
        AluOp::Sub | AluOp::Cmp => {
            let res = ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, w), vec![lhs, rhs]);
            if op == AluOp::Sub {
                write_rm(sz, dst, res, cached_ea, next_off, reloc, ctx);
            }
            let (zf, sf, pf) = emit_zf_sf_pf(w, res, ctx);
            let cf = ctx.emit_pure(CorePureOp::Ovf(OvfPred::SubUnsigned, w), vec![lhs, rhs]);
            let of = ctx.emit_pure(CorePureOp::Ovf(OvfPred::SubSigned, w), vec![lhs, rhs]);
            let af = emit_af_half_carry(w, lhs, rhs, res, ctx);
            ctx.write_loc(X86Loc::Zf, zf);
            ctx.write_loc(X86Loc::Sf, sf);
            ctx.write_loc(X86Loc::Pf, pf);
            ctx.write_loc(X86Loc::Cf, cf);
            ctx.write_loc(X86Loc::Of, of);
            ctx.write_loc(X86Loc::Af, af);
        }
        AluOp::Adc => {
            let cin = ctx.read_loc(X86Loc::Cf);
            let res = ctx.emit_pure(CorePureOp::Adc(w), vec![lhs, rhs, cin]);
            let cf = ctx.emit_pure(CorePureOp::AdcCarry(w), vec![lhs, rhs, cin]);
            let of = ctx.emit_pure(CorePureOp::AdcOvf(w), vec![lhs, rhs, cin]);
            write_rm(sz, dst, res, cached_ea, next_off, reloc, ctx);
            let (zf, sf, pf) = emit_zf_sf_pf(w, res, ctx);
            let af = emit_af_half_carry(w, lhs, rhs, res, ctx);
            ctx.write_loc(X86Loc::Zf, zf);
            ctx.write_loc(X86Loc::Sf, sf);
            ctx.write_loc(X86Loc::Pf, pf);
            ctx.write_loc(X86Loc::Cf, cf);
            ctx.write_loc(X86Loc::Of, of);
            ctx.write_loc(X86Loc::Af, af);
        }
        AluOp::Sbb => {
            let bin = ctx.read_loc(X86Loc::Cf);
            let res = ctx.emit_pure(CorePureOp::Sbb(w), vec![lhs, rhs, bin]);
            let cf = ctx.emit_pure(CorePureOp::SbbBorrow(w), vec![lhs, rhs, bin]);
            let of = ctx.emit_pure(CorePureOp::SbbOvf(w), vec![lhs, rhs, bin]);
            write_rm(sz, dst, res, cached_ea, next_off, reloc, ctx);
            let (zf, sf, pf) = emit_zf_sf_pf(w, res, ctx);
            let af = emit_af_half_carry(w, lhs, rhs, res, ctx);
            ctx.write_loc(X86Loc::Zf, zf);
            ctx.write_loc(X86Loc::Sf, sf);
            ctx.write_loc(X86Loc::Pf, pf);
            ctx.write_loc(X86Loc::Cf, cf);
            ctx.write_loc(X86Loc::Of, of);
            ctx.write_loc(X86Loc::Af, af);
        }
        AluOp::And | AluOp::Or | AluOp::Xor => {
            let bin = match op {
                AluOp::And => BinOp::And,
                AluOp::Or => BinOp::Or,
                _ => BinOp::Xor,
            };
            let res = ctx.emit_pure(CorePureOp::Bin(bin, w), vec![lhs, rhs]);
            write_rm(sz, dst, res, cached_ea, next_off, reloc, ctx);
            emit_logic_flags(w, res, ctx);
        }
    }
}

fn lower_shift(
    op: ShiftOp,
    sz: OpSize,
    dst: RmOperand,
    cnt: ShiftCount,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) {
    let w = sz.to_w();
    let count_mask: u64 = if sz == OpSize::Q64 { 63 } else { 31 };
    let (lhs, cached_ea) = read_rm(sz, dst, next_off, reloc, ctx);

    // `RCL`/`RCR` are microcoded variable-time rotate-through-carry operations (`RawTiming::VarTime`)
    // matching `X86/Trusted/Linux/Effects.lean`. Always emit the `VarTime` island (even for count 0).
    if matches!(op, ShiftOp::Rcl | ShiftOp::Rcr) {
        let lhs64 = zext_to_64(lhs, w, ctx);
        let cnt64 = match cnt {
            ShiftCount::One => ctx.emit_pure(CorePureOp::Const(W::W64, 1 & count_mask), vec![]),
            ShiftCount::Imm(k) => {
                ctx.emit_pure(CorePureOp::Const(W::W64, (k as u64) & count_mask), vec![])
            }
            ShiftCount::Cl => {
                let rcx64 = ctx.read_loc(X86Loc::Rcx);
                let mask64 = ctx.emit_pure(CorePureOp::Const(W::W64, count_mask), vec![]);
                ctx.emit_pure(CorePureOp::Bin(BinOp::And, W::W64), vec![rcx64, mask64])
            }
        };
        let old_cf = ctx.read_loc(X86Loc::Cf);
        let old_of = ctx.read_loc(X86Loc::Of);
        let w_bits = ctx.emit_pure(CorePureOp::Const(W::W8, w.bits() as u64), vec![]);
        let raw_id = if op == ShiftOp::Rcl {
            X86RawId::Rcl.id()
        } else {
            X86RawId::Rcr.id()
        };
        let outs = ctx.emit_op(
            vec![Ty::Int(W::W64), Ty::Bool, Ty::Bool],
            Op::IsaRaw {
                id: raw_id,
                args: vec![lhs64, cnt64, old_cf, old_of, w_bits],
            },
        );
        let res_w = trunc_from_64(outs[0], w, ctx);
        write_rm(sz, dst, res_w, cached_ea, next_off, reloc, ctx);
        ctx.write_loc(X86Loc::Cf, outs[1]);
        ctx.write_loc(X86Loc::Of, outs[2]);
        return;
    }

    let bin = match op {
        ShiftOp::Shl => BinOp::Shl,
        ShiftOp::Shr => BinOp::LShr,
        ShiftOp::Sar => BinOp::AShr,
        ShiftOp::Rol => BinOp::RotL,
        ShiftOp::Ror => BinOp::RotR,
        ShiftOp::Rcl | ShiftOp::Rcr => unreachable!(),
    };

    match cnt {
        ShiftCount::One | ShiftCount::Imm(_) => {
            let raw = match cnt {
                ShiftCount::One => 1u64,
                ShiftCount::Imm(k) => k as u64,
                ShiftCount::Cl => unreachable!(),
            };
            let masked = raw & count_mask;
            if masked == 0 {
                // Zero shift count: result and all flags preserved!
                return;
            }
            let c_var = ctx.emit_pure(CorePureOp::Const(w, masked), vec![]);
            let res = ctx.emit_pure(CorePureOp::Bin(bin, w), vec![lhs, c_var]);
            write_rm(sz, dst, res, cached_ea, next_off, reloc, ctx);

            let (zf, sf, pf) = emit_zf_sf_pf(w, res, ctx);
            let zero = ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
            let one = ctx.emit_pure(CorePureOp::Const(w, 1), vec![]);
            let cf = match op {
                ShiftOp::Shl => {
                    let sh = ctx.emit_pure(
                        CorePureOp::Const(w, (w.bits() as u64).saturating_sub(masked)),
                        vec![],
                    );
                    let shifted = ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, w), vec![lhs, sh]);
                    let bit = ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![shifted, one]);
                    ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ne, w), vec![bit, zero])
                }
                ShiftOp::Shr | ShiftOp::Sar => {
                    let sh = ctx.emit_pure(CorePureOp::Const(w, masked - 1), vec![]);
                    let shifted = ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, w), vec![lhs, sh]);
                    let bit = ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![shifted, one]);
                    ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ne, w), vec![bit, zero])
                }
                ShiftOp::Rol => {
                    let bit = ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![res, one]);
                    ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ne, w), vec![bit, zero])
                }
                ShiftOp::Ror => {
                    ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![res, zero])
                }
                ShiftOp::Rcl | ShiftOp::Rcr => unreachable!(),
            };
            ctx.write_loc(X86Loc::Cf, cf);
            if matches!(op, ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar) {
                ctx.write_loc(X86Loc::Zf, zf);
                ctx.write_loc(X86Loc::Sf, sf);
                ctx.write_loc(X86Loc::Pf, pf);
                ctx.kill_loc(X86Loc::Af);
            }
            if masked == 1 {
                let of1 = match op {
                    ShiftOp::Shl | ShiftOp::Rol => {
                        let msb_res = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![res, zero]);
                        ctx.emit_pure(CorePureOp::BoolXor, vec![msb_res, cf])
                    }
                    ShiftOp::Shr => {
                        ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![lhs, zero])
                    }
                    ShiftOp::Sar => ctx.emit_pure(CorePureOp::ConstBool(false), vec![]),
                    ShiftOp::Ror => {
                        let msb_lhs = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![lhs, zero]);
                        let msb_res = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![res, zero]);
                        ctx.emit_pure(CorePureOp::BoolXor, vec![msb_lhs, msb_res])
                    }
                    ShiftOp::Rcl | ShiftOp::Rcr => unreachable!(),
                };
                ctx.write_loc(X86Loc::Of, of1);
            } else {
                ctx.kill_loc(X86Loc::Of);
            }
        }
        ShiftCount::Cl => {
            // Dynamic shift count `cl & mask`:
            // - When count == 0: ALL flags are preserved!
            // - When count != 0: CF/ZF/SF/PF are updated, AF becomes undef, and OF is defined
            //   iff count == 1 (undef when count > 1).
            let rcx64 = ctx.read_loc(X86Loc::Rcx);
            let cl_w = trunc_from_64(rcx64, w, ctx);
            let mask_v = ctx.emit_pure(CorePureOp::Const(w, count_mask), vec![]);
            let cnt_v = ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![cl_w, mask_v]);
            let zero = ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
            let one = ctx.emit_pure(CorePureOp::Const(w, 1), vec![]);
            let is_zero = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![cnt_v, zero]);
            let is_one = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![cnt_v, one]);

            let shifted = ctx.emit_pure(CorePureOp::Bin(bin, w), vec![lhs, cnt_v]);
            let res = ctx.emit_pure(CorePureOp::Select(Ty::Int(w)), vec![is_zero, lhs, shifted]);
            write_rm(sz, dst, res, cached_ea, next_off, reloc, ctx);

            let old_cf = ctx.read_loc(X86Loc::Cf);
            let old_zf = ctx.read_loc(X86Loc::Zf);
            let old_sf = ctx.read_loc(X86Loc::Sf);
            let old_pf = ctx.read_loc(X86Loc::Pf);
            let old_of = ctx.read_loc(X86Loc::Of);
            let old_af = ctx.read_loc(X86Loc::Af);

            let (new_zf, new_sf, new_pf) = emit_zf_sf_pf(w, res, ctx);
            let new_cf = match op {
                ShiftOp::Shl => {
                    let w_bits = ctx.emit_pure(CorePureOp::Const(w, w.bits() as u64), vec![]);
                    let sh = ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, w), vec![w_bits, cnt_v]);
                    let s = ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, w), vec![lhs, sh]);
                    let bit = ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![s, one]);
                    ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ne, w), vec![bit, zero])
                }
                ShiftOp::Shr | ShiftOp::Sar => {
                    let sh = ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, w), vec![cnt_v, one]);
                    let s = ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, w), vec![lhs, sh]);
                    let bit = ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![s, one]);
                    ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ne, w), vec![bit, zero])
                }
                ShiftOp::Rol => {
                    let bit = ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![res, one]);
                    ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ne, w), vec![bit, zero])
                }
                ShiftOp::Ror => {
                    ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![res, zero])
                }
                ShiftOp::Rcl | ShiftOp::Rcr => unreachable!(),
            };
            let of1 = match op {
                ShiftOp::Shl | ShiftOp::Rol => {
                    let msb_res = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![res, zero]);
                    ctx.emit_pure(CorePureOp::BoolXor, vec![msb_res, new_cf])
                }
                ShiftOp::Shr => ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![lhs, zero]),
                ShiftOp::Sar => ctx.emit_pure(CorePureOp::ConstBool(false), vec![]),
                ShiftOp::Ror => {
                    let msb_lhs = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![lhs, zero]);
                    let msb_res = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![res, zero]);
                    ctx.emit_pure(CorePureOp::BoolXor, vec![msb_lhs, msb_res])
                }
                ShiftOp::Rcl | ShiftOp::Rcr => unreachable!(),
            };

            let undef_of = ctx.emit_op(vec![Ty::Bool], Op::Undef(Ty::Bool))[0];
            let undef_af = ctx.emit_op(vec![Ty::Bool], Op::Undef(Ty::Bool))[0];
            let of_nz = ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![is_one, of1, undef_of]);

            let final_cf = ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![is_zero, old_cf, new_cf]);
            let final_of = ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![is_zero, old_of, of_nz]);
            ctx.write_loc(X86Loc::Cf, final_cf);
            ctx.write_loc(X86Loc::Of, final_of);

            if matches!(op, ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar) {
                let final_zf =
                    ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![is_zero, old_zf, new_zf]);
                let final_sf =
                    ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![is_zero, old_sf, new_sf]);
                let final_pf =
                    ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![is_zero, old_pf, new_pf]);
                let final_af =
                    ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![is_zero, old_af, undef_af]);
                ctx.write_loc(X86Loc::Zf, final_zf);
                ctx.write_loc(X86Loc::Sf, final_sf);
                ctx.write_loc(X86Loc::Pf, final_pf);
                ctx.write_loc(X86Loc::Af, final_af);
            }
        }
    }
}

fn emit_add_flags_write(w: W, lhs: VarId, rhs: VarId, res: VarId, ctx: &mut LowerCtx<X86Loc>) {
    let (zf, sf, pf) = emit_zf_sf_pf(w, res, ctx);
    let cf = ctx.emit_pure(CorePureOp::Ovf(OvfPred::AddUnsigned, w), vec![lhs, rhs]);
    let of = ctx.emit_pure(CorePureOp::Ovf(OvfPred::AddSigned, w), vec![lhs, rhs]);
    let af = emit_af_half_carry(w, lhs, rhs, res, ctx);
    ctx.write_loc(X86Loc::Zf, zf);
    ctx.write_loc(X86Loc::Sf, sf);
    ctx.write_loc(X86Loc::Pf, pf);
    ctx.write_loc(X86Loc::Cf, cf);
    ctx.write_loc(X86Loc::Of, of);
    ctx.write_loc(X86Loc::Af, af);
}

fn emit_sub_flags(
    w: W,
    lhs: VarId,
    rhs: VarId,
    ctx: &mut LowerCtx<X86Loc>,
) -> (VarId, VarId, VarId, VarId, VarId, VarId, VarId) {
    let res = ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, w), vec![lhs, rhs]);
    let (zf, sf, pf) = emit_zf_sf_pf(w, res, ctx);
    let cf = ctx.emit_pure(CorePureOp::Ovf(OvfPred::SubUnsigned, w), vec![lhs, rhs]);
    let of = ctx.emit_pure(CorePureOp::Ovf(OvfPred::SubSigned, w), vec![lhs, rhs]);
    let af = emit_af_half_carry(w, lhs, rhs, res, ctx);
    (res, zf, sf, pf, cf, of, af)
}

#[allow(clippy::too_many_arguments)]
fn lower_shld_shrd(
    is_left: bool,
    sz: OpSize,
    dst: RmOperand,
    src: Reg64,
    cnt: ShiftCount,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) {
    let w = sz.to_w();
    let count_mask: u64 = if sz == OpSize::Q64 { 63 } else { 31 };
    let (lhs, cached_ea) = read_rm(sz, dst, next_off, reloc, ctx);
    let src_val = trunc_from_64(ctx.read_loc(src.to_loc()), w, ctx);
    let zero = ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
    let one = ctx.emit_pure(CorePureOp::Const(w, 1), vec![]);

    match cnt {
        ShiftCount::One | ShiftCount::Imm(_) => {
            let raw = match cnt {
                ShiftCount::One => 1u64,
                ShiftCount::Imm(k) => k as u64,
                ShiftCount::Cl => unreachable!(),
            };
            let masked = raw & count_mask;
            if masked == 0 {
                write_rm(sz, dst, lhs, cached_ea, next_off, reloc, ctx);
                return;
            }
            if masked > w.bits() as u64 {
                if matches!(dst, RmOperand::Mem(_)) {
                    let fls = ctx.emit_pure(CorePureOp::ConstBool(false), vec![]);
                    ctx.emit_assert(fls);
                } else {
                    let undef = ctx.emit_op(vec![Ty::Int(w)], Op::Undef(Ty::Int(w)))[0];
                    write_rm(sz, dst, undef, cached_ea, next_off, reloc, ctx);
                    for f in X86Loc::ARITH_FLAGS {
                        ctx.kill_loc(f);
                    }
                }
                return;
            }
            let res = if masked == w.bits() as u64 {
                src_val
            } else {
                let c_var = ctx.emit_pure(CorePureOp::Const(w, masked), vec![]);
                let r_var = ctx.emit_pure(CorePureOp::Const(w, (w.bits() as u64) - masked), vec![]);
                if is_left {
                    let hi = ctx.emit_pure(CorePureOp::Bin(BinOp::Shl, w), vec![lhs, c_var]);
                    let lo = ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, w), vec![src_val, r_var]);
                    ctx.emit_pure(CorePureOp::Bin(BinOp::Or, w), vec![hi, lo])
                } else {
                    let lo = ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, w), vec![lhs, c_var]);
                    let hi = ctx.emit_pure(CorePureOp::Bin(BinOp::Shl, w), vec![src_val, r_var]);
                    ctx.emit_pure(CorePureOp::Bin(BinOp::Or, w), vec![lo, hi])
                }
            };
            write_rm(sz, dst, res, cached_ea, next_off, reloc, ctx);

            let cf_sh = if is_left {
                (w.bits() as u64) - masked
            } else {
                masked - 1
            };
            let cf_sh_v = ctx.emit_pure(CorePureOp::Const(w, cf_sh), vec![]);
            let cf_shifted = ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, w), vec![lhs, cf_sh_v]);
            let cf_bit = ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![cf_shifted, one]);
            let cf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ne, w), vec![cf_bit, zero]);

            let (zf, sf, pf) = emit_zf_sf_pf(w, res, ctx);
            ctx.write_loc(X86Loc::Cf, cf);
            ctx.write_loc(X86Loc::Zf, zf);
            ctx.write_loc(X86Loc::Sf, sf);
            ctx.write_loc(X86Loc::Pf, pf);
            ctx.kill_loc(X86Loc::Af);
            if masked == 1 {
                let msb_lhs = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![lhs, zero]);
                let msb_res = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![res, zero]);
                let of1 = ctx.emit_pure(CorePureOp::BoolXor, vec![msb_res, msb_lhs]);
                ctx.write_loc(X86Loc::Of, of1);
            } else {
                ctx.kill_loc(X86Loc::Of);
            }
        }
        ShiftCount::Cl => {
            let rcx64 = ctx.read_loc(X86Loc::Rcx);
            let cl_w = trunc_from_64(rcx64, w, ctx);
            let mask_v = ctx.emit_pure(CorePureOp::Const(w, count_mask), vec![]);
            let cnt_v = ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![cl_w, mask_v]);
            let w_bits = ctx.emit_pure(CorePureOp::Const(w, w.bits() as u64), vec![]);
            let is_zero = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![cnt_v, zero]);
            let is_one = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![cnt_v, one]);
            let is_w = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![cnt_v, w_bits]);

            let rem = ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, w), vec![w_bits, cnt_v]);
            let shifted = if is_left {
                let hi = ctx.emit_pure(CorePureOp::Bin(BinOp::Shl, w), vec![lhs, cnt_v]);
                let lo = ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, w), vec![src_val, rem]);
                ctx.emit_pure(CorePureOp::Bin(BinOp::Or, w), vec![hi, lo])
            } else {
                let lo = ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, w), vec![lhs, cnt_v]);
                let hi = ctx.emit_pure(CorePureOp::Bin(BinOp::Shl, w), vec![src_val, rem]);
                ctx.emit_pure(CorePureOp::Bin(BinOp::Or, w), vec![lo, hi])
            };
            let res_nz = ctx.emit_pure(CorePureOp::Select(Ty::Int(w)), vec![is_w, src_val, shifted]);
            let res = ctx.emit_pure(CorePureOp::Select(Ty::Int(w)), vec![is_zero, lhs, res_nz]);
            write_rm(sz, dst, res, cached_ea, next_off, reloc, ctx);

            let old_cf = ctx.read_loc(X86Loc::Cf);
            let old_zf = ctx.read_loc(X86Loc::Zf);
            let old_sf = ctx.read_loc(X86Loc::Sf);
            let old_pf = ctx.read_loc(X86Loc::Pf);
            let old_of = ctx.read_loc(X86Loc::Of);
            let old_af = ctx.read_loc(X86Loc::Af);

            let cf_sh = if is_left {
                rem
            } else {
                ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, w), vec![cnt_v, one])
            };
            let cf_s = ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, w), vec![lhs, cf_sh]);
            let cf_bit = ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![cf_s, one]);
            let new_cf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ne, w), vec![cf_bit, zero]);
            let (new_zf, new_sf, new_pf) = emit_zf_sf_pf(w, res, ctx);
            let msb_lhs = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![lhs, zero]);
            let msb_res = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![res, zero]);
            let of1 = ctx.emit_pure(CorePureOp::BoolXor, vec![msb_res, msb_lhs]);
            let undef_of = ctx.emit_op(vec![Ty::Bool], Op::Undef(Ty::Bool))[0];
            let undef_af = ctx.emit_op(vec![Ty::Bool], Op::Undef(Ty::Bool))[0];
            let of_nz = ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![is_one, of1, undef_of]);

            let final_cf = ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![is_zero, old_cf, new_cf]);
            let final_zf = ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![is_zero, old_zf, new_zf]);
            let final_sf = ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![is_zero, old_sf, new_sf]);
            let final_pf = ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![is_zero, old_pf, new_pf]);
            let final_of = ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![is_zero, old_of, of_nz]);
            let final_af = ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![is_zero, old_af, undef_af]);
            ctx.write_loc(X86Loc::Cf, final_cf);
            ctx.write_loc(X86Loc::Zf, final_zf);
            ctx.write_loc(X86Loc::Sf, final_sf);
            ctx.write_loc(X86Loc::Pf, final_pf);
            ctx.write_loc(X86Loc::Of, final_of);
            ctx.write_loc(X86Loc::Af, final_af);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_bit_test(
    op: BitTestOp,
    sz: OpSize,
    dst: RmOperand,
    bit: Operand,
    lock: bool,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) {
    let w = sz.to_w();
    let mask_val = (w.bits() - 1) as u64;
    let zero = ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
    let one = ctx.emit_pure(CorePureOp::Const(w, 1), vec![]);
    let mask_v = ctx.emit_pure(CorePureOp::Const(w, mask_val), vec![]);

    let (old_val, bit_idx) = match dst {
        RmOperand::Reg64(_) | RmOperand::Reg8(_) => {
            let (old_v, _) = read_rm(sz, dst, next_off, reloc, ctx);
            let bv = read_operand(sz, bit, next_off, reloc, ctx);
            let idx = ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![bv, mask_v]);
            let bmask = ctx.emit_pure(CorePureOp::Bin(BinOp::Shl, w), vec![one, idx]);
            if op != BitTestOp::Bt {
                let new_v = match op {
                    BitTestOp::Bts => ctx.emit_pure(CorePureOp::Bin(BinOp::Or, w), vec![old_v, bmask]),
                    BitTestOp::Btr => {
                        let inv = ctx.emit_pure(CorePureOp::Un(UnOp::Not, w), vec![bmask]);
                        ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![old_v, inv])
                    }
                    BitTestOp::Btc => ctx.emit_pure(CorePureOp::Bin(BinOp::Xor, w), vec![old_v, bmask]),
                    BitTestOp::Bt => unreachable!(),
                };
                write_rm(sz, dst, new_v, None, next_off, reloc, ctx);
            }
            (old_v, idx)
        }
        RmOperand::Mem(addr) => {
            let base_ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
            let (ea, idx) = match bit {
                Operand::Imm(imm) => {
                    let idx = ctx.emit_pure(CorePureOp::Const(w, imm & mask_val), vec![]);
                    (base_ea, idx)
                }
                Operand::Rm(RmOperand::Reg64(r_bit)) => {
                    let raw_w = trunc_from_64(ctx.read_loc(r_bit.to_loc()), w, ctx);
                    let idx = ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![raw_w, mask_v]);
                    let raw64 = if w == W::W64 {
                        raw_w
                    } else {
                        ctx.emit_pure(
                            CorePureOp::Sext {
                                src: w,
                                dst: W::W64,
                            },
                            vec![raw_w],
                        )
                    };
                    let (log_bits, log_bytes) = match sz {
                        OpSize::B8 => (3u64, 0u64),
                        OpSize::W16 => (4u64, 1u64),
                        OpSize::D32 => (5u64, 2u64),
                        OpSize::Q64 => (6u64, 3u64),
                    };
                    let sh_bits = ctx.emit_pure(CorePureOp::Const(W::W64, log_bits), vec![]);
                    let word_off =
                        ctx.emit_pure(CorePureOp::Bin(BinOp::AShr, W::W64), vec![raw64, sh_bits]);
                    let byte_off = if log_bytes == 0 {
                        word_off
                    } else {
                        let sh_bytes = ctx.emit_pure(CorePureOp::Const(W::W64, log_bytes), vec![]);
                        ctx.emit_pure(CorePureOp::Bin(BinOp::Shl, W::W64), vec![word_off, sh_bytes])
                    };
                    let adj_ea =
                        ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![base_ea, byte_off]);
                    (adj_ea, idx)
                }
                _ => (base_ea, zero),
            };
            let bmask = ctx.emit_pure(CorePureOp::Bin(BinOp::Shl, w), vec![one, idx]);
            let old_v = if lock && op != BitTestOp::Bt {
                let (rmw_op, val) = match op {
                    BitTestOp::Bts => (RmwOp::Or, bmask),
                    BitTestOp::Btr => (
                        RmwOp::And,
                        ctx.emit_pure(CorePureOp::Un(UnOp::Not, w), vec![bmask]),
                    ),
                    BitTestOp::Btc => (RmwOp::Xor, bmask),
                    BitTestOp::Bt => unreachable!(),
                };
                ctx.emit_op(
                    vec![Ty::Int(w)],
                    Op::RmwAtm {
                        op: rmw_op,
                        w: sz.to_mem_w(),
                        order: MemOrder::SeqCst,
                        addr: ea,
                        val,
                    },
                )[0]
            } else {
                let old_v = ctx.emit_op(
                    vec![Ty::Int(w)],
                    Op::Load {
                        w: sz.to_mem_w(),
                        addr: ea,
                    },
                )[0];
                if op != BitTestOp::Bt {
                    let new_v = match op {
                        BitTestOp::Bts => {
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Or, w), vec![old_v, bmask])
                        }
                        BitTestOp::Btr => {
                            let inv = ctx.emit_pure(CorePureOp::Un(UnOp::Not, w), vec![bmask]);
                            ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![old_v, inv])
                        }
                        BitTestOp::Btc => {
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Xor, w), vec![old_v, bmask])
                        }
                        BitTestOp::Bt => unreachable!(),
                    };
                    ctx.emit_op(
                        vec![],
                        Op::Store {
                            w: sz.to_mem_w(),
                            addr: ea,
                            val: new_v,
                        },
                    );
                }
                old_v
            };
            (old_v, idx)
        }
    };

    let shifted = ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, w), vec![old_val, bit_idx]);
    let bit_v = ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![shifted, one]);
    let cf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ne, w), vec![bit_v, zero]);
    ctx.write_loc(X86Loc::Cf, cf);
    ctx.kill_loc(X86Loc::Of);
    ctx.kill_loc(X86Loc::Sf);
    ctx.kill_loc(X86Loc::Af);
    ctx.kill_loc(X86Loc::Pf);
}

fn lower_lock_alu(
    op: AluOp,
    sz: OpSize,
    addr: MemAddr,
    src: Operand,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) {
    let w = sz.to_w();
    let ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
    let rhs = read_operand(sz, src, next_off, reloc, ctx);
    match op {
        AluOp::Add => {
            let lhs = ctx.emit_op(
                vec![Ty::Int(w)],
                Op::RmwAtm {
                    op: RmwOp::Add,
                    w: sz.to_mem_w(),
                    order: MemOrder::SeqCst,
                    addr: ea,
                    val: rhs,
                },
            )[0];
            let res = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, w), vec![lhs, rhs]);
            emit_add_flags_write(w, lhs, rhs, res, ctx);
        }
        AluOp::Sub => {
            let lhs = ctx.emit_op(
                vec![Ty::Int(w)],
                Op::RmwAtm {
                    op: RmwOp::Sub,
                    w: sz.to_mem_w(),
                    order: MemOrder::SeqCst,
                    addr: ea,
                    val: rhs,
                },
            )[0];
            let (_, zf, sf, pf, cf, of, af) = emit_sub_flags(w, lhs, rhs, ctx);
            ctx.write_loc(X86Loc::Zf, zf);
            ctx.write_loc(X86Loc::Sf, sf);
            ctx.write_loc(X86Loc::Pf, pf);
            ctx.write_loc(X86Loc::Cf, cf);
            ctx.write_loc(X86Loc::Of, of);
            ctx.write_loc(X86Loc::Af, af);
        }
        AluOp::And | AluOp::Or | AluOp::Xor => {
            let (rmw_op, bin) = match op {
                AluOp::And => (RmwOp::And, BinOp::And),
                AluOp::Or => (RmwOp::Or, BinOp::Or),
                _ => (RmwOp::Xor, BinOp::Xor),
            };
            let lhs = ctx.emit_op(
                vec![Ty::Int(w)],
                Op::RmwAtm {
                    op: rmw_op,
                    w: sz.to_mem_w(),
                    order: MemOrder::SeqCst,
                    addr: ea,
                    val: rhs,
                },
            )[0];
            let res = ctx.emit_pure(CorePureOp::Bin(bin, w), vec![lhs, rhs]);
            emit_logic_flags(w, res, ctx);
        }
        AluOp::Adc | AluOp::Sbb | AluOp::Cmp => {
            lower_alu(op, sz, RmOperand::Mem(addr), src, next_off, reloc, ctx);
        }
    }
}

fn lower_lock_inc_dec(
    op: UnaryOp,
    sz: OpSize,
    addr: MemAddr,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) {
    let w = sz.to_w();
    let ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
    match op {
        UnaryOp::Inc => {
            let one = ctx.emit_pure(CorePureOp::Const(w, 1), vec![]);
            let old = ctx.emit_op(
                vec![Ty::Int(w)],
                Op::RmwAtm {
                    op: RmwOp::Add,
                    w: sz.to_mem_w(),
                    order: MemOrder::SeqCst,
                    addr: ea,
                    val: one,
                },
            )[0];
            let res = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, w), vec![old, one]);
            let (zf, sf, pf) = emit_zf_sf_pf(w, res, ctx);
            let of = ctx.emit_pure(CorePureOp::Ovf(OvfPred::AddSigned, w), vec![old, one]);
            let af = emit_af_half_carry(w, old, one, res, ctx);
            ctx.write_loc(X86Loc::Zf, zf);
            ctx.write_loc(X86Loc::Sf, sf);
            ctx.write_loc(X86Loc::Pf, pf);
            ctx.write_loc(X86Loc::Of, of);
            ctx.write_loc(X86Loc::Af, af);
        }
        UnaryOp::Dec => {
            let one = ctx.emit_pure(CorePureOp::Const(w, 1), vec![]);
            let old = ctx.emit_op(
                vec![Ty::Int(w)],
                Op::RmwAtm {
                    op: RmwOp::Sub,
                    w: sz.to_mem_w(),
                    order: MemOrder::SeqCst,
                    addr: ea,
                    val: one,
                },
            )[0];
            let res = ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, w), vec![old, one]);
            let (zf, sf, pf) = emit_zf_sf_pf(w, res, ctx);
            let of = ctx.emit_pure(CorePureOp::Ovf(OvfPred::SubSigned, w), vec![old, one]);
            let af = emit_af_half_carry(w, old, one, res, ctx);
            ctx.write_loc(X86Loc::Zf, zf);
            ctx.write_loc(X86Loc::Sf, sf);
            ctx.write_loc(X86Loc::Pf, pf);
            ctx.write_loc(X86Loc::Of, of);
            ctx.write_loc(X86Loc::Af, af);
        }
        UnaryOp::Not => {
            let ones = ctx.emit_pure(CorePureOp::Const(w, w.mask()), vec![]);
            let _ = ctx.emit_op(
                vec![Ty::Int(w)],
                Op::RmwAtm {
                    op: RmwOp::Xor,
                    w: sz.to_mem_w(),
                    order: MemOrder::SeqCst,
                    addr: ea,
                    val: ones,
                },
            );
        }
        UnaryOp::Neg => {
            let old = ctx.emit_op(
                vec![Ty::Int(w)],
                Op::Load {
                    w: sz.to_mem_w(),
                    addr: ea,
                },
            )[0];
            let zero = ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
            let res = ctx.emit_pure(CorePureOp::Un(UnOp::Neg, w), vec![old]);
            ctx.emit_op(
                vec![],
                Op::Store {
                    w: sz.to_mem_w(),
                    addr: ea,
                    val: res,
                },
            );
            let (zf, sf, pf) = emit_zf_sf_pf(w, res, ctx);
            let cf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ne, w), vec![old, zero]);
            let of = ctx.emit_pure(CorePureOp::Ovf(OvfPred::NegSigned, w), vec![old]);
            let af = emit_af_half_carry(w, zero, old, res, ctx);
            ctx.write_loc(X86Loc::Zf, zf);
            ctx.write_loc(X86Loc::Sf, sf);
            ctx.write_loc(X86Loc::Pf, pf);
            ctx.write_loc(X86Loc::Cf, cf);
            ctx.write_loc(X86Loc::Of, of);
            ctx.write_loc(X86Loc::Af, af);
        }
    }
}

fn lower_cmpxchg(
    sz: OpSize,
    dst: RmOperand,
    src: RmOperand,
    lock: bool,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) {
    let w = sz.to_w();
    let old_rax64 = ctx.read_loc(X86Loc::Rax);
    let acc = trunc_from_64(old_rax64, w, ctx);
    let (desired, _) = read_rm(sz, src, next_off, reloc, ctx);

    let old_dst = match dst {
        RmOperand::Mem(addr) if lock => {
            let ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
            ctx.emit_op(
                vec![Ty::Int(w)],
                Op::CasAtm {
                    w: sz.to_mem_w(),
                    order: MemOrder::SeqCst,
                    fail_order: MemOrder::SeqCst,
                    addr: ea,
                    expected: acc,
                    desired,
                },
            )[0]
        }
        RmOperand::Mem(addr) => {
            let ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
            let loaded = ctx.emit_op(
                vec![Ty::Int(w)],
                Op::Load {
                    w: sz.to_mem_w(),
                    addr: ea,
                },
            )[0];
            let eq = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![acc, loaded]);
            let to_store =
                ctx.emit_pure(CorePureOp::Select(Ty::Int(w)), vec![eq, desired, loaded]);
            ctx.emit_op(
                vec![],
                Op::Store {
                    w: sz.to_mem_w(),
                    addr: ea,
                    val: to_store,
                },
            );
            loaded
        }
        _ => {
            let (loaded, _) = read_rm(sz, dst, next_off, reloc, ctx);
            let eq = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![acc, loaded]);
            let chosen =
                ctx.emit_pure(CorePureOp::Select(Ty::Int(w)), vec![eq, desired, loaded]);
            write_rm(sz, dst, chosen, None, next_off, reloc, ctx);
            loaded
        }
    };

    let (_, zf, sf, pf, cf, of, af) = emit_sub_flags(w, acc, old_dst, ctx);
    ctx.write_loc(X86Loc::Zf, zf);
    ctx.write_loc(X86Loc::Sf, sf);
    ctx.write_loc(X86Loc::Pf, pf);
    ctx.write_loc(X86Loc::Cf, cf);
    ctx.write_loc(X86Loc::Of, of);
    ctx.write_loc(X86Loc::Af, af);

    let rax_on_miss = match sz {
        OpSize::B8 => {
            let ext = zext_to_64(old_dst, W::W8, ctx);
            ctx.emit_pure(
                CorePureOp::InsertBits {
                    w: W::W64,
                    lo: 0,
                    width: 8,
                },
                vec![old_rax64, ext],
            )
        }
        OpSize::W16 => {
            let ext = zext_to_64(old_dst, W::W16, ctx);
            ctx.emit_pure(
                CorePureOp::InsertBits {
                    w: W::W64,
                    lo: 0,
                    width: 16,
                },
                vec![old_rax64, ext],
            )
        }
        OpSize::D32 => zext_to_64(old_dst, W::W32, ctx),
        OpSize::Q64 => old_dst,
    };
    let final_rax =
        ctx.emit_pure(CorePureOp::Select(Ty::Int(W::W64)), vec![zf, old_rax64, rax_on_miss]);
    ctx.write_loc(X86Loc::Rax, final_rax);
}

fn lower_xadd(
    sz: OpSize,
    dst: RmOperand,
    src: RmOperand,
    lock: bool,
    next_off: u64,
    reloc: Option<&RelocInfo>,
    ctx: &mut LowerCtx<X86Loc>,
) {
    let w = sz.to_w();
    let (src_val, _) = read_rm(sz, src, next_off, reloc, ctx);
    let (old_dst, sum) = match dst {
        RmOperand::Mem(addr) if lock => {
            let ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
            let old = ctx.emit_op(
                vec![Ty::Int(w)],
                Op::RmwAtm {
                    op: RmwOp::Add,
                    w: sz.to_mem_w(),
                    order: MemOrder::SeqCst,
                    addr: ea,
                    val: src_val,
                },
            )[0];
            let sum = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, w), vec![old, src_val]);
            write_rm(sz, src, old, None, next_off, reloc, ctx);
            (old, sum)
        }
        RmOperand::Mem(addr) => {
            let ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
            let old = ctx.emit_op(
                vec![Ty::Int(w)],
                Op::Load {
                    w: sz.to_mem_w(),
                    addr: ea,
                },
            )[0];
            let sum = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, w), vec![old, src_val]);
            ctx.emit_op(
                vec![],
                Op::Store {
                    w: sz.to_mem_w(),
                    addr: ea,
                    val: sum,
                },
            );
            write_rm(sz, src, old, None, next_off, reloc, ctx);
            (old, sum)
        }
        _ => {
            let (old, _) = read_rm(sz, dst, next_off, reloc, ctx);
            let sum = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, w), vec![old, src_val]);
            write_rm(sz, src, old, None, next_off, reloc, ctx);
            write_rm(sz, dst, sum, None, next_off, reloc, ctx);
            (old, sum)
        }
    };
    emit_add_flags_write(w, old_dst, src_val, sum, ctx);
}

fn resolve_x86_call_conv(
    sym_name: &str,
    default_cc: CallConv<X86Loc>,
    cc_registry: &CallConvRegistry<X86Loc>,
) -> InferredCallConv<X86Loc> {
    cc_registry.resolve(sym_name, |builtin| match builtin {
        Some((g_args, g_rets, is_noreturn)) => InferredCallConv {
            cc: sysv_c_abi(format!("sysv_libc_{sym_name}"), g_args, g_rets, 0, 0),
            source: CallConvSource::BuiltinLibc,
            is_noreturn,
        },
        None => InferredCallConv {
            cc: default_cc,
            source: CallConvSource::DefaultAbi,
            is_noreturn: false,
        },
    })
}

fn lower_call(
    ins_off: u64,
    sym_or_target: Result<(String, bool, Option<&RelocInfo>), VarId>,
    next_off: u64,
    ind_cc_override: Option<CallConv<X86Loc>>,
    cc_registry: &CallConvRegistry<X86Loc>,
    ctx: &mut LowerCtx<X86Loc>,
) -> bool {
    // Implicit-stack push of return address into `[rsp - 8]`.
    let old_sp = ctx.read_loc(X86Loc::Rsp);
    let eight = ctx.emit_pure(CorePureOp::Const(W::W64, 8), vec![]);
    let call_sp = ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, W::W64), vec![old_sp, eight]);
    let ret_pc = ctx.emit_pure(CorePureOp::Const(W::W64, next_off), vec![]);
    ctx.emit_op(
        vec![],
        Op::Store {
            w: MemW::W64,
            addr: call_sp,
            val: ret_pc,
        },
    );
    ctx.write_loc(X86Loc::Rsp, call_sp);

    let inferred: InferredCallConv<X86Loc> = match &sym_or_target {
        Ok((name, _, _)) => resolve_x86_call_conv(name, sysv_default(), cc_registry),
        Err(_) => InferredCallConv {
            cc: ind_cc_override.unwrap_or_else(sysv_default),
            source: CallConvSource::DefaultAbi,
            is_noreturn: false,
        },
    };
    let mut cc_spec = inferred.cc.to_spec(0, |l| l.lean_name(), |l| l.ty());
    cc_spec.caller_return_slot = true;
    let cc_id = ctx.intern_call_conv(cc_spec);
    let args: Vec<VarId> = inferred
        .cc
        .arg_locs
        .iter()
        .map(|&loc| ctx.read_loc(loc))
        .collect();
    let ret_tys: Vec<Ty> = inferred.cc.ret_locs.iter().map(|l| l.ty()).collect();

    let results = match sym_or_target {
        Ok((name, is_local, reloc)) => {
            let sym = ctx.intern_sym(name, is_local);
            let rets = ctx.emit_op(
                ret_tys,
                Op::Call {
                    sym,
                    cc: cc_id,
                    args,
                },
            );
            if let Some(rel) = reloc {
                let sym_addend = rel.kind.x86_sym_addend(rel.offset, next_off, rel.addend);
                ctx.record_callee_site(
                    sym,
                    rel.sym_name.clone(),
                    rel.offset,
                    sym_addend,
                    cc_id,
                    false,
                );
            }
            rets
        }
        Err(target) => {
            let rets = ctx.emit_op(
                ret_tys,
                Op::CallInd {
                    target,
                    cc: cc_id,
                    args,
                },
            );
            ctx.record_ind_call_site(ins_off, cc_id, false);
            rets
        }
    };

    if inferred.is_noreturn {
        return true;
    }

    // Callee's `ret` pops the 8-byte return-address slot.
    let post_sp = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![call_sp, eight]);
    ctx.write_loc(X86Loc::Rsp, post_sp);

    // Kill non-preserved caller-saved GPRs, XMMs, and arithmetic flags before writing returns.
    let preserved: BTreeSet<X86Loc> = inferred.cc.preserved_locs.iter().copied().collect();
    for loc in X86Loc::SYSV_CALLER_SAVED_GPRS
        .iter()
        .chain(X86Loc::ALL_XMMS.iter())
        .chain(X86Loc::ALL_YMM_HIS.iter())
        .chain(X86Loc::ARITH_FLAGS.iter())
    {
        if !preserved.contains(loc) {
            ctx.kill_loc(*loc);
        }
    }
    for (&ret_loc, res) in inferred.cc.ret_locs.iter().zip(results) {
        ctx.write_loc(ret_loc, res);
    }
    false
}

impl IsaFrontend for X86Frontend {
    type Loc = X86Loc;
    type Insn = DecodedX86Insn;
    type CfgAnalysis = ();

    fn prepare_cfg_analysis(
        &self,
        _cfg: &MachCfg<Self::Insn, Self::Loc>,
        _entry_cc: &CallConv<Self::Loc>,
    ) -> Self::CfgAnalysis {
    }

    fn isa_kind(&self) -> IsaKind {
        IsaKind::X86_64
    }

    fn lean_arch_module(&self) -> &'static str {
        "ProofLib.X86.V4.Arch"
    }

    fn lean_arch_instance(&self) -> &'static str {
        "x86V4Arch"
    }

    fn lean_insn_type(&self) -> &'static str {
        "List (BitVec 8)"
    }

    fn insn_to_lean(&self, insn: &Self::Insn) -> String {
        let bs: Vec<String> = insn.bytes.iter().map(|b| format!("0x{:02x}#8", b)).collect();
        format!("[{}]", bs.join(", "))
    }

    fn loc_ty(&self, loc: Self::Loc) -> Ty {
        loc.ty()
    }

    fn loc_lean_name(&self, loc: Self::Loc) -> String {
        loc.lean_name()
    }

    fn all_tracked_locs(&self) -> Vec<Self::Loc> {
        X86Loc::all_tracked()
    }

    fn default_call_conv(&self) -> CallConv<Self::Loc> {
        sysv_default()
    }

    fn raw_island_table(&self) -> Vec<RawOpSpec> {
        x86_raw_island_table()
    }

    fn decode_cfg(
        &self,
        fn_name: &str,
        bytes: &[u8],
        entry_off: u64,
        relocs: &[RelocInfo],
    ) -> Result<MachCfg<Self::Insn, Self::Loc>> {
        self.decode_cfg_with_cc(fn_name, bytes, entry_off, relocs, &CallConvRegistry::new())
    }

    fn decode_cfg_with_cc(
        &self,
        fn_name: &str,
        bytes: &[u8],
        entry_off: u64,
        relocs: &[RelocInfo],
        cc_registry: &CallConvRegistry<Self::Loc>,
    ) -> Result<MachCfg<Self::Insn, Self::Loc>> {
        if bytes.is_empty() {
            bail!("x86-64 function `{}` byte slice is empty", fn_name);
        }
        let reloc_by_off: BTreeMap<u64, &RelocInfo> =
            relocs.iter().map(|r| (r.offset, r)).collect();
        if !self.dead_offsets.is_empty() {
            return self.decode_cfg_reachable(
                fn_name,
                bytes,
                entry_off,
                relocs,
                &reloc_by_off,
                cc_registry,
            );
        }

        let is_noreturn_call = |ins: &DecodedX86Insn| -> bool {
            let sym_name = find_reloc_in_range(&reloc_by_off, ins.off, ins.next_off())
                .map(|r| r.sym_name.as_str())
                .unwrap_or("");
            if sym_name.is_empty() {
                false
            } else {
                resolve_x86_call_conv(sym_name, sysv_default(), cc_registry).is_noreturn
            }
        };
        let decoded = decode_x86_stream(bytes)?;
        let total_len = bytes.len() as u64;
        if !decoded.iter().any(|ins| ins.off == entry_off) {
            bail!(
                "x86-64 function `{}` entry offset 0x{:x} is not an instruction boundary",
                fn_name,
                entry_off
            );
        }

        // Collect basic-block leaders.
        let mut leaders: BTreeSet<u64> = BTreeSet::new();
        leaders.insert(entry_off);

        for ins in &decoded {
            let next_off = ins.next_off();
            if ins.instr.is_self_loop() {
                // Self-looping string op (`rep movsq`/`stosq`) gets its own dedicated 1-block self-loop.
                leaders.insert(ins.off);
                if next_off < total_len {
                    leaders.insert(next_off);
                }
                continue;
            }
            match ins.instr {
                X86Instr::JmpRel { disp } => {
                    if find_reloc_in_range(&reloc_by_off, ins.off, next_off).is_none() {
                        let target = (next_off as i64).wrapping_add(disp) as u64;
                        if target < total_len {
                            leaders.insert(target);
                        }
                    }
                    if next_off < total_len {
                        leaders.insert(next_off);
                    }
                }
                X86Instr::JccRel { disp, .. } => {
                    let target = (next_off as i64).wrapping_add(disp) as u64;
                    if target < total_len {
                        leaders.insert(target);
                    }
                    if next_off < total_len {
                        leaders.insert(next_off);
                    }
                }
                X86Instr::JmpInd { .. } => {
                    if let Some(jt) = self.jump_tables.get(&ins.off) {
                        for &tgt in &jt.arms {
                            if tgt < total_len {
                                leaders.insert(tgt);
                            }
                        }
                    }
                    if next_off < total_len {
                        leaders.insert(next_off);
                    }
                }
                X86Instr::Ret { .. } | X86Instr::Trap if next_off < total_len => {
                    leaders.insert(next_off);
                }
                X86Instr::CallRel { .. } if is_noreturn_call(ins) && next_off < total_len => {
                    leaders.insert(next_off);
                }
                _ => {}
            }
        }

        let leader_vec: Vec<u64> = leaders.into_iter().collect();
        let off_to_blk: BTreeMap<u64, BlockId> = leader_vec
            .iter()
            .enumerate()
            .map(|(i, &off)| (off, i as BlockId))
            .collect();

        let mut blocks = Vec::with_capacity(leader_vec.len());
        let mut synthetic_exit: Option<BlockId> = None;

        for (bi, &start_off) in leader_vec.iter().enumerate() {
            let end_off = leader_vec.get(bi + 1).copied().unwrap_or(total_len);
            let blk_id = bi as BlockId;
            let mut insns = Vec::new();
            let mut static_pcs = Vec::new();
            for ins in &decoded {
                if ins.off >= start_off && ins.off < end_off {
                    static_pcs.push(ins.off);
                    let is_nr = matches!(ins.instr, X86Instr::CallRel { .. })
                        && is_noreturn_call(ins);
                    let is_term = ins.instr.is_terminator() || is_nr;
                    insns.push(ins.clone());
                    if is_term {
                        break;
                    }
                }
            }

            let mut succs = Vec::new();
            let mut is_exit = false;
            let mut is_cold = false;
            if let Some(last) = insns.last() {
                let fallthrough = last.next_off();
                if last.instr.is_self_loop() {
                    let exit_blk = if let Some(&fb) = off_to_blk.get(&fallthrough) {
                        fb
                    } else {
                        *synthetic_exit.get_or_insert(leader_vec.len() as BlockId)
                    };
                    succs.push(blk_id);
                    if exit_blk != blk_id {
                        succs.push(exit_blk);
                    }
                } else {
                    match last.instr {
                        X86Instr::Trap => {
                            is_cold = true;
                        }
                        X86Instr::CallRel { .. } if is_noreturn_call(last) => {
                            is_cold = true;
                        }
                        X86Instr::Ret { .. } => {
                            is_exit = true;
                        }
                        X86Instr::JmpInd { .. } => {
                            if let Some(jt) = self.jump_tables.get(&last.off) {
                                for &tgt in &jt.arms {
                                    if let Some(&tb) = off_to_blk.get(&tgt)
                                        && !succs.contains(&tb)
                                    {
                                        succs.push(tb);
                                    }
                                }
                            } else {
                                is_exit = true;
                            }
                        }
                        X86Instr::JmpRel { disp } => {
                            if find_reloc_in_range(&reloc_by_off, last.off, fallthrough).is_some() {
                                is_exit = true;
                            } else {
                                let target = (fallthrough as i64).wrapping_add(disp) as u64;
                                if let Some(&tb) = off_to_blk.get(&target) {
                                    succs.push(tb);
                                } else {
                                    is_exit = true;
                                }
                            }
                        }
                        X86Instr::JccRel { disp, .. } => {
                            let target = (fallthrough as i64).wrapping_add(disp) as u64;
                            if let Some(&tb) = off_to_blk.get(&target) {
                                succs.push(tb);
                            }
                            if let Some(&fb) = off_to_blk.get(&fallthrough)
                                && !succs.contains(&fb)
                            {
                                succs.push(fb);
                            }
                        }
                        _ => {
                            if let Some(&fb) = off_to_blk.get(&fallthrough) {
                                succs.push(fb);
                            } else {
                                is_exit = true;
                            }
                        }
                    }
                }
            } else {
                is_cold = true;
            }

            blocks.push(MachBlock {
                id: blk_id,
                start_off,
                insns,
                succs,
                is_exit,
                is_cold,
                static_pcs,
            });
        }

        if let Some(syn_id) = synthetic_exit {
            blocks.push(MachBlock {
                id: syn_id,
                start_off: total_len,
                insns: vec![DecodedX86Insn {
                    off: total_len,
                    len: 0,
                    bytes: vec![],
                    instr: X86Instr::Ret { imm16: 0 },
                }],
                succs: vec![],
                is_exit: true,
                is_cold: false,
                static_pcs: vec![total_len],
            });
        }

        let entry = off_to_blk[&entry_off];
        let entry_instrs: Vec<X86Instr> = blocks[entry as usize]
            .insns
            .iter()
            .map(|d| d.instr.clone())
            .collect();
        let prologue = scan_x86_prologue(&entry_instrs);

        Ok(MachCfg {
            name: fn_name.to_string(),
            entry,
            blocks,
            prologue,
            allocas: Vec::new(),
            relocs: relocs.to_vec(),
        })
    }

    fn insn_effect(&self, insn: &Self::Insn) -> InsnEffect<Self::Loc> {
        let mut eff = InsnEffect::default();
        match &insn.instr {
            X86Instr::Alu { op, sz, dst, src } => {
                push_rm_reads(*dst, &mut eff.reads);
                push_op_reads(*src, &mut eff.reads);
                if matches!(op, AluOp::Adc | AluOp::Sbb) {
                    eff.reads.push(X86Loc::Cf);
                }
                if *op != AluOp::Cmp {
                    match dst {
                        RmOperand::Reg64(r) => eff.writes.push(r.to_loc()),
                        RmOperand::Reg8(r) => eff.writes.push(r.to_loc()),
                        RmOperand::Mem(_) => eff.split_micro_ops = 4,
                    }
                }
                match op {
                    AluOp::And | AluOp::Or | AluOp::Xor => {
                        eff.writes.extend([
                            X86Loc::Cf,
                            X86Loc::Pf,
                            X86Loc::Zf,
                            X86Loc::Sf,
                            X86Loc::Of,
                        ]);
                        eff.kills.push(X86Loc::Af);
                    }
                    _ => {
                        let _ = sz;
                        eff.writes.extend_from_slice(&X86Loc::ARITH_FLAGS);
                    }
                }
            }
            X86Instr::Test { lhs, rhs, .. } => {
                push_rm_reads(*lhs, &mut eff.reads);
                push_op_reads(*rhs, &mut eff.reads);
                eff.writes.extend([
                    X86Loc::Cf,
                    X86Loc::Pf,
                    X86Loc::Zf,
                    X86Loc::Sf,
                    X86Loc::Of,
                ]);
                eff.kills.push(X86Loc::Af);
            }
            X86Instr::Mov { sz, dst, src } => {
                push_op_reads(*src, &mut eff.reads);
                push_rm_write_only(*sz, *dst, &mut eff.reads, &mut eff.writes);
            }
            X86Instr::Movabs { dst, .. } => {
                eff.writes.push(dst.to_loc());
            }
            X86Instr::Movzx {
                dst_sz, dst, src, ..
            }
            | X86Instr::Movsx {
                dst_sz, dst, src, ..
            } => {
                push_rm_reads(*src, &mut eff.reads);
                push_rm_write_only(*dst_sz, RmOperand::Reg64(*dst), &mut eff.reads, &mut eff.writes);
            }
            X86Instr::Lea { sz, dst, addr } => {
                push_mem_reads(addr, &mut eff.reads);
                push_rm_write_only(*sz, RmOperand::Reg64(*dst), &mut eff.reads, &mut eff.writes);
            }
            X86Instr::Unary { op, dst, .. } => {
                push_rm_reads(*dst, &mut eff.reads);
                match dst {
                    RmOperand::Reg64(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Reg8(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Mem(_) => eff.split_micro_ops = 3,
                }
                match op {
                    UnaryOp::Inc | UnaryOp::Dec => {
                        // Preserves CF!
                        eff.writes.extend([
                            X86Loc::Pf,
                            X86Loc::Af,
                            X86Loc::Zf,
                            X86Loc::Sf,
                            X86Loc::Of,
                        ]);
                    }
                    UnaryOp::Neg => {
                        eff.writes.extend_from_slice(&X86Loc::ARITH_FLAGS);
                    }
                    UnaryOp::Not => {}
                }
            }
            X86Instr::Imul2 { dst, src, .. } => {
                eff.reads.push(dst.to_loc());
                push_rm_reads(*src, &mut eff.reads);
                eff.writes.extend([dst.to_loc(), X86Loc::Cf, X86Loc::Of]);
                eff.kills
                    .extend([X86Loc::Pf, X86Loc::Af, X86Loc::Zf, X86Loc::Sf]);
            }
            X86Instr::Imul3 { sz, dst, src, .. } => {
                push_rm_reads(*src, &mut eff.reads);
                push_rm_write_only(*sz, RmOperand::Reg64(*dst), &mut eff.reads, &mut eff.writes);
                eff.writes.extend([X86Loc::Cf, X86Loc::Of]);
                eff.kills
                    .extend([X86Loc::Pf, X86Loc::Af, X86Loc::Zf, X86Loc::Sf]);
            }
            X86Instr::MulDiv { op, sz, src } => {
                eff.reads.push(X86Loc::Rax);
                push_rm_reads(*src, &mut eff.reads);
                match op {
                    MulDivOp::Mul | MulDivOp::Imul1 => {
                        eff.writes.push(X86Loc::Rax);
                        if *sz != OpSize::B8 {
                            eff.writes.push(X86Loc::Rdx);
                        }
                        eff.writes.extend([X86Loc::Cf, X86Loc::Of]);
                        eff.kills
                            .extend([X86Loc::Pf, X86Loc::Af, X86Loc::Zf, X86Loc::Sf]);
                    }
                    MulDivOp::Div | MulDivOp::Idiv => {
                        if *sz != OpSize::B8 {
                            eff.reads.push(X86Loc::Rdx);
                            eff.writes.push(X86Loc::Rdx);
                        }
                        eff.writes.push(X86Loc::Rax);
                        eff.kills.extend_from_slice(&X86Loc::ARITH_FLAGS);
                        eff.fault_asserts
                            .extend([FaultKind::DivByZero, FaultKind::DivOverflow128By64]);
                    }
                }
            }
            X86Instr::Bsf { dst, src, .. } | X86Instr::Bsr { dst, src, .. } => {
                // Preserves `dst` when `src == 0`.
                eff.reads.push(dst.to_loc());
                push_rm_reads(*src, &mut eff.reads);
                eff.writes.extend([dst.to_loc(), X86Loc::Zf]);
                eff.kills.extend([
                    X86Loc::Cf,
                    X86Loc::Pf,
                    X86Loc::Af,
                    X86Loc::Sf,
                    X86Loc::Of,
                ]);
                eff.raw_timing = Some(RawTiming::LeakInputs);
            }
            X86Instr::Tzcnt { dst, src, .. } | X86Instr::Lzcnt { dst, src, .. } => {
                push_rm_reads(*src, &mut eff.reads);
                eff.writes.extend([dst.to_loc(), X86Loc::Cf, X86Loc::Zf]);
                eff.kills
                    .extend([X86Loc::Pf, X86Loc::Af, X86Loc::Sf, X86Loc::Of]);
                eff.raw_timing = Some(RawTiming::LeakInputs);
            }
            X86Instr::Popcnt { dst, src, .. } => {
                push_rm_reads(*src, &mut eff.reads);
                eff.writes.push(dst.to_loc());
                eff.writes.extend_from_slice(&X86Loc::ARITH_FLAGS);
                eff.raw_timing = Some(RawTiming::LeakInputs);
            }
            X86Instr::Shift { op, sz, dst, cnt } => {
                push_rm_reads(*dst, &mut eff.reads);
                match dst {
                    RmOperand::Reg64(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Reg8(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Mem(_) => eff.split_micro_ops = 3,
                }
                if matches!(op, ShiftOp::Rcl | ShiftOp::Rcr) {
                    if matches!(cnt, ShiftCount::Cl) {
                        eff.reads.push(X86Loc::Rcx);
                    }
                    eff.reads.extend([X86Loc::Cf, X86Loc::Of]);
                    eff.writes.extend([X86Loc::Cf, X86Loc::Of]);
                    eff.raw_timing = Some(RawTiming::VarTime);
                } else {
                    let mask = if *sz == OpSize::Q64 { 63 } else { 31 };
                    match *cnt {
                        ShiftCount::Cl => {
                            eff.reads.push(X86Loc::Rcx);
                            // Conditionally preserves flags when `cl & mask == 0`.
                            eff.reads.extend_from_slice(&X86Loc::ARITH_FLAGS);
                            eff.writes.extend_from_slice(&X86Loc::ARITH_FLAGS);
                        }
                        ShiftCount::One | ShiftCount::Imm(_) => {
                            let k = match *cnt {
                                ShiftCount::One => 1u8,
                                ShiftCount::Imm(v) => v,
                                ShiftCount::Cl => unreachable!(),
                            } & mask;
                            if k != 0 {
                                eff.writes.push(X86Loc::Cf);
                                if matches!(op, ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar) {
                                    eff.writes.extend([X86Loc::Zf, X86Loc::Sf, X86Loc::Pf]);
                                    eff.kills.push(X86Loc::Af);
                                }
                                if k == 1 {
                                    eff.writes.push(X86Loc::Of);
                                } else {
                                    eff.kills.push(X86Loc::Of);
                                }
                            }
                        }
                    }
                }
            }
            X86Instr::Shld { sz, dst, src, cnt } | X86Instr::Shrd { sz, dst, src, cnt } => {
                push_rm_reads(*dst, &mut eff.reads);
                eff.reads.push(src.to_loc());
                match dst {
                    RmOperand::Reg64(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Reg8(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Mem(_) => eff.split_micro_ops = 4,
                }
                let mask = if *sz == OpSize::Q64 { 63 } else { 31 };
                match *cnt {
                    ShiftCount::Cl => {
                        eff.reads.push(X86Loc::Rcx);
                        eff.reads.extend_from_slice(&X86Loc::ARITH_FLAGS);
                        eff.writes.extend_from_slice(&X86Loc::ARITH_FLAGS);
                    }
                    ShiftCount::One | ShiftCount::Imm(_) => {
                        let k = match *cnt {
                            ShiftCount::One => 1u8,
                            ShiftCount::Imm(v) => v,
                            ShiftCount::Cl => unreachable!(),
                        } & mask;
                        if k != 0 {
                            if (k as u32) > sz.bits() {
                                eff.kills.extend_from_slice(&X86Loc::ARITH_FLAGS);
                            } else {
                                eff.writes.extend([
                                    X86Loc::Cf,
                                    X86Loc::Zf,
                                    X86Loc::Sf,
                                    X86Loc::Pf,
                                ]);
                                eff.kills.push(X86Loc::Af);
                                if k == 1 {
                                    eff.writes.push(X86Loc::Of);
                                } else {
                                    eff.kills.push(X86Loc::Of);
                                }
                            }
                        }
                    }
                }
            }
            X86Instr::BitTest { op, dst, bit, .. } => {
                push_rm_reads(*dst, &mut eff.reads);
                push_op_reads(*bit, &mut eff.reads);
                if *op != BitTestOp::Bt {
                    match dst {
                        RmOperand::Reg64(r) => eff.writes.push(r.to_loc()),
                        RmOperand::Reg8(r) => eff.writes.push(r.to_loc()),
                        RmOperand::Mem(_) => eff.split_micro_ops = 3,
                    }
                }
                eff.writes.push(X86Loc::Cf);
                eff.kills
                    .extend([X86Loc::Of, X86Loc::Sf, X86Loc::Af, X86Loc::Pf]);
            }
            X86Instr::Xchg { dst, src, .. } => {
                push_rm_reads(*dst, &mut eff.reads);
                push_rm_reads(*src, &mut eff.reads);
                match dst {
                    RmOperand::Reg64(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Reg8(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Mem(_) => {}
                }
                match src {
                    RmOperand::Reg64(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Reg8(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Mem(_) => {}
                }
            }
            X86Instr::XchgMem { addr, reg, .. } => {
                push_mem_reads(addr, &mut eff.reads);
                push_rm_reads(*reg, &mut eff.reads);
                match reg {
                    RmOperand::Reg64(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Reg8(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Mem(_) => {}
                }
                eff.split_micro_ops = 2;
            }
            X86Instr::Cmpxchg { dst, src, .. } => {
                eff.reads.push(X86Loc::Rax);
                push_rm_reads(*dst, &mut eff.reads);
                push_rm_reads(*src, &mut eff.reads);
                eff.writes.push(X86Loc::Rax);
                match dst {
                    RmOperand::Reg64(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Reg8(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Mem(_) => eff.split_micro_ops = 4,
                }
                eff.writes.extend_from_slice(&X86Loc::ARITH_FLAGS);
            }
            X86Instr::Xadd { dst, src, .. } => {
                push_rm_reads(*dst, &mut eff.reads);
                push_rm_reads(*src, &mut eff.reads);
                match src {
                    RmOperand::Reg64(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Reg8(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Mem(_) => {}
                }
                match dst {
                    RmOperand::Reg64(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Reg8(r) => eff.writes.push(r.to_loc()),
                    RmOperand::Mem(_) => eff.split_micro_ops = 4,
                }
                eff.writes.extend_from_slice(&X86Loc::ARITH_FLAGS);
            }
            X86Instr::LockAlu { op, addr, src, .. } => {
                push_mem_reads(addr, &mut eff.reads);
                push_op_reads(*src, &mut eff.reads);
                if matches!(op, AluOp::Adc | AluOp::Sbb) {
                    eff.reads.push(X86Loc::Cf);
                }
                match op {
                    AluOp::And | AluOp::Or | AluOp::Xor => {
                        eff.writes.extend([
                            X86Loc::Cf,
                            X86Loc::Pf,
                            X86Loc::Zf,
                            X86Loc::Sf,
                            X86Loc::Of,
                        ]);
                        eff.kills.push(X86Loc::Af);
                    }
                    _ => eff.writes.extend_from_slice(&X86Loc::ARITH_FLAGS),
                }
                eff.split_micro_ops = 4;
            }
            X86Instr::LockIncDec { op, addr, .. } => {
                push_mem_reads(addr, &mut eff.reads);
                match op {
                    UnaryOp::Inc | UnaryOp::Dec => {
                        eff.writes.extend([
                            X86Loc::Pf,
                            X86Loc::Af,
                            X86Loc::Zf,
                            X86Loc::Sf,
                            X86Loc::Of,
                        ]);
                    }
                    UnaryOp::Neg => eff.writes.extend_from_slice(&X86Loc::ARITH_FLAGS),
                    UnaryOp::Not => {}
                }
                eff.split_micro_ops = 3;
            }
            X86Instr::SignExt(op) => {
                eff.reads.push(X86Loc::Rax);
                match op {
                    SignExtOp::Cbw | SignExtOp::Cwde | SignExtOp::Cdqe => {
                        eff.writes.push(X86Loc::Rax);
                    }
                    SignExtOp::Cwd | SignExtOp::Cdq | SignExtOp::Cqo => {
                        eff.writes.push(X86Loc::Rdx);
                    }
                }
            }
            X86Instr::Bswap { dst, .. } => {
                eff.reads.push(dst.to_loc());
                eff.writes.push(dst.to_loc());
            }
            X86Instr::Movs { rep, .. } => {
                eff.reads.extend([X86Loc::Rdi, X86Loc::Rsi, X86Loc::Df]);
                eff.writes.extend([X86Loc::Rdi, X86Loc::Rsi]);
                if *rep != RepPrefix::None {
                    eff.reads.push(X86Loc::Rcx);
                    eff.writes.push(X86Loc::Rcx);
                    eff.is_self_loop = true;
                }
                eff.split_micro_ops = 5;
            }
            X86Instr::Stos { rep, .. } => {
                eff.reads.extend([X86Loc::Rdi, X86Loc::Rax, X86Loc::Df]);
                eff.writes.push(X86Loc::Rdi);
                if *rep != RepPrefix::None {
                    eff.reads.push(X86Loc::Rcx);
                    eff.writes.push(X86Loc::Rcx);
                    eff.is_self_loop = true;
                }
                eff.split_micro_ops = 4;
            }
            X86Instr::Scas { rep, .. } => {
                eff.reads.extend([X86Loc::Rdi, X86Loc::Rax, X86Loc::Df]);
                eff.writes.push(X86Loc::Rdi);
                eff.writes.extend_from_slice(&X86Loc::ARITH_FLAGS);
                if *rep != RepPrefix::None {
                    eff.reads.push(X86Loc::Rcx);
                    eff.reads.extend_from_slice(&X86Loc::ARITH_FLAGS);
                    eff.writes.push(X86Loc::Rcx);
                    eff.is_self_loop = true;
                }
                eff.split_micro_ops = 5;
            }
            X86Instr::Cmps { rep, .. } => {
                eff.reads.extend([X86Loc::Rsi, X86Loc::Rdi, X86Loc::Df]);
                eff.writes.extend([X86Loc::Rsi, X86Loc::Rdi]);
                eff.writes.extend_from_slice(&X86Loc::ARITH_FLAGS);
                if *rep != RepPrefix::None {
                    eff.reads.push(X86Loc::Rcx);
                    eff.reads.extend_from_slice(&X86Loc::ARITH_FLAGS);
                    eff.writes.push(X86Loc::Rcx);
                    eff.is_self_loop = true;
                }
                eff.split_micro_ops = 6;
            }
            X86Instr::Push { src, .. } => {
                eff.reads.push(X86Loc::Rsp);
                push_op_reads(*src, &mut eff.reads);
                eff.writes.push(X86Loc::Rsp);
                eff.split_micro_ops = 2;
            }
            X86Instr::Pop { sz, dst } => {
                eff.reads.push(X86Loc::Rsp);
                push_rm_write_only(*sz, *dst, &mut eff.reads, &mut eff.writes);
                eff.writes.push(X86Loc::Rsp);
                eff.split_micro_ops = 2;
            }
            X86Instr::CallRel { .. } | X86Instr::CallInd { .. } => {
                eff.reads.push(X86Loc::Rsp);
                if let X86Instr::CallInd { target } = &insn.instr {
                    push_rm_reads(*target, &mut eff.reads);
                }
                eff.reads.extend_from_slice(&SYSV_GPR_ARGS);
                eff.reads.extend_from_slice(&SYSV_XMM_ARGS);
                eff.writes.extend([X86Loc::Rax, X86Loc::Rdx, X86Loc::Rsp]);
                for loc in X86Loc::SYSV_CALLER_SAVED_GPRS
                    .iter()
                    .chain(X86Loc::ALL_XMMS.iter())
                    .chain(X86Loc::ALL_YMM_HIS.iter())
                    .chain(X86Loc::ARITH_FLAGS.iter())
                {
                    if *loc != X86Loc::Rax && *loc != X86Loc::Rdx {
                        eff.kills.push(*loc);
                    }
                }
                eff.split_micro_ops = 3;
            }
            X86Instr::Ret { .. } => {
                eff.reads.push(X86Loc::Rsp);
                eff.writes.push(X86Loc::Rsp);
                eff.split_micro_ops = 2;
            }
            X86Instr::JmpRel { .. } => {}
            X86Instr::JmpInd { target } => push_rm_reads(*target, &mut eff.reads),
            X86Instr::JccRel { cc, .. } => push_cc_reads(*cc, &mut eff.reads),
            X86Instr::Cmovcc { cc, dst, src, .. } => {
                push_cc_reads(*cc, &mut eff.reads);
                eff.reads.push(dst.to_loc());
                push_rm_reads(*src, &mut eff.reads);
                eff.writes.push(dst.to_loc());
            }
            X86Instr::Setcc { cc, dst } => {
                push_cc_reads(*cc, &mut eff.reads);
                push_rm_write_only(OpSize::B8, *dst, &mut eff.reads, &mut eff.writes);
            }
            X86Instr::SseMove128 { kind, dst, src } => {
                push_xmm_rm_reads(*src, &mut eff.reads);
                match dst {
                    XmmRm::Xmm(x) => eff.writes.push(x.to_loc()),
                    XmmRm::Mem(addr) => push_mem_reads(addr, &mut eff.reads),
                }
                if kind.requires_align16()
                    && (matches!(dst, XmmRm::Mem(_)) || matches!(src, XmmRm::Mem(_)))
                {
                    eff.fault_asserts.push(FaultKind::Align16);
                }
            }
            X86Instr::Movss { dst, src } | X86Instr::Movsd { dst, src } => {
                push_xmm_rm_reads(*src, &mut eff.reads);
                match dst {
                    XmmRm::Xmm(x) => {
                        // XMM-to-XMM preserves upper bits of `dst`; Mem-to-XMM zeroes them.
                        if matches!(src, XmmRm::Xmm(_)) {
                            eff.reads.push(x.to_loc());
                        }
                        eff.writes.push(x.to_loc());
                    }
                    XmmRm::Mem(addr) => push_mem_reads(addr, &mut eff.reads),
                }
            }
            X86Instr::MovdToXmm { dst, src } | X86Instr::MovqToXmm { dst, src } => {
                push_rm_reads(*src, &mut eff.reads);
                eff.writes.push(dst.to_loc());
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            X86Instr::MovdFromXmm { dst, src } => {
                eff.reads.push(src.to_loc());
                push_rm_write_only(OpSize::D32, *dst, &mut eff.reads, &mut eff.writes);
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            X86Instr::MovqFromXmm { dst, src } => {
                eff.reads.push(src.to_loc());
                push_rm_write_only(OpSize::Q64, *dst, &mut eff.reads, &mut eff.writes);
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            X86Instr::MovqXmm { dst, src } => {
                push_xmm_rm_reads(*src, &mut eff.reads);
                match dst {
                    XmmRm::Xmm(x) => eff.writes.push(x.to_loc()),
                    XmmRm::Mem(addr) => push_mem_reads(addr, &mut eff.reads),
                }
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            X86Instr::SseBitwise { dst, src, .. }
            | X86Instr::SsePackedInt { dst, src, .. } => {
                eff.reads.push(dst.to_loc());
                push_xmm_rm_reads(*src, &mut eff.reads);
                eff.writes.push(dst.to_loc());
                if matches!(src, XmmRm::Mem(_)) {
                    eff.fault_asserts.push(FaultKind::Align16);
                }
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            X86Instr::SseShiftReg { dst, src, .. } => {
                eff.reads.push(dst.to_loc());
                push_xmm_rm_reads(*src, &mut eff.reads);
                eff.writes.push(dst.to_loc());
                if matches!(src, XmmRm::Mem(_)) {
                    eff.fault_asserts.push(FaultKind::Align16);
                }
                eff.raw_timing = Some(RawTiming::LeakInputs);
            }
            X86Instr::Pmovmskb { dst, src } | X86Instr::Pextrw { dst, src, .. } => {
                eff.reads.push(src.to_loc());
                eff.writes.push(dst.to_loc());
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            X86Instr::SseShuffle { dst, src, .. } => {
                push_xmm_rm_reads(*src, &mut eff.reads);
                eff.writes.push(dst.to_loc());
                if matches!(src, XmmRm::Mem(_)) {
                    eff.fault_asserts.push(FaultKind::Align16);
                }
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            X86Instr::SseShiftImm { dst, .. } => {
                eff.reads.push(dst.to_loc());
                eff.writes.push(dst.to_loc());
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            X86Instr::Pinsrw { dst, src, .. } => {
                eff.reads.push(dst.to_loc());
                push_rm_reads(*src, &mut eff.reads);
                eff.writes.push(dst.to_loc());
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            X86Instr::SseFpBin { dst, src, .. }
            | X86Instr::SseFpSqrt { dst, src, .. }
            | X86Instr::SseFpCmpMask { dst, src, .. }
            | X86Instr::Cvtss2sd { dst, src }
            | X86Instr::Cvtsd2ss { dst, src } => {
                eff.reads.push(dst.to_loc());
                push_xmm_rm_reads(*src, &mut eff.reads);
                eff.writes.push(dst.to_loc());
                eff.raw_timing = Some(RawTiming::VarTime);
            }
            X86Instr::SseFpCmp { lhs, rhs, .. } => {
                eff.reads.push(lhs.to_loc());
                push_xmm_rm_reads(*rhs, &mut eff.reads);
                eff.writes.extend_from_slice(&X86Loc::ARITH_FLAGS);
                eff.raw_timing = Some(RawTiming::VarTime);
            }
            X86Instr::Cvtsi2s { dst, src, .. } => {
                eff.reads.push(dst.to_loc());
                push_rm_reads(*src, &mut eff.reads);
                eff.writes.push(dst.to_loc());
                eff.raw_timing = Some(RawTiming::VarTime);
            }
            X86Instr::Cvtts2si { dst, src, .. } | X86Instr::Cvts2si { dst, src, .. } => {
                push_xmm_rm_reads(*src, &mut eff.reads);
                eff.writes.push(dst.to_loc());
                eff.raw_timing = Some(RawTiming::VarTime);
            }
            X86Instr::Stmxcsr { dst } => {
                push_mem_reads(dst, &mut eff.reads);
                eff.raw_timing = Some(RawTiming::VarTime);
            }
            X86Instr::Ldmxcsr { src } => {
                push_mem_reads(src, &mut eff.reads);
                eff.raw_timing = Some(RawTiming::VarTime);
            }
            X86Instr::CryptoIsland { op, dst, src } => {
                eff.reads.push(dst.to_loc());
                push_xmm_rm_reads(*src, &mut eff.reads);
                if matches!(op, X86CryptoOp::Sha256rnds2) {
                    eff.reads.push(X86Loc::Xmm0);
                }
                eff.writes.push(dst.to_loc());
                if matches!(src, XmmRm::Mem(_)) {
                    eff.fault_asserts.push(FaultKind::Align16);
                }
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            X86Instr::Vzeroupper => {
                eff.writes.extend_from_slice(&X86Loc::ALL_YMM_HIS);
            }
            X86Instr::VexMoveLoad { w, kind, dst, src } => {
                match src {
                    XmmRm::Xmm(x) => {
                        eff.reads.push(x.to_loc());
                        if *w == VexWidth::W256 {
                            eff.reads.push(x.to_ymm_hi_loc());
                        }
                    }
                    XmmRm::Mem(addr) => {
                        push_mem_reads(addr, &mut eff.reads);
                        if kind.requires_align() {
                            eff.fault_asserts.push(FaultKind::Align16);
                        }
                    }
                }
                eff.writes.push(dst.to_loc());
                eff.writes.push(dst.to_ymm_hi_loc());
            }
            X86Instr::VexMoveStore { w, kind, addr, src } => {
                push_mem_reads(addr, &mut eff.reads);
                eff.reads.push(src.to_loc());
                if *w == VexWidth::W256 {
                    eff.reads.push(src.to_ymm_hi_loc());
                }
                if kind.requires_align() {
                    eff.fault_asserts.push(FaultKind::Align16);
                }
            }
            X86Instr::VexBitwise {
                w,
                op,
                dst,
                src1,
                src2,
            } => {
                let is_zero_idiom = matches!(
                    op,
                    SseBitwiseOp::Pxor | SseBitwiseOp::Xorps | SseBitwiseOp::Xorpd
                ) && matches!(src2, XmmRm::Xmm(s2) if *src1 == *s2);
                if !is_zero_idiom {
                    eff.reads.push(src1.to_loc());
                    if *w == VexWidth::W256 {
                        eff.reads.push(src1.to_ymm_hi_loc());
                    }
                    match src2 {
                        XmmRm::Xmm(s2) => {
                            eff.reads.push(s2.to_loc());
                            if *w == VexWidth::W256 {
                                eff.reads.push(s2.to_ymm_hi_loc());
                            }
                        }
                        XmmRm::Mem(addr) => push_mem_reads(addr, &mut eff.reads),
                    }
                    eff.raw_timing = Some(RawTiming::DitSafe);
                }
                eff.writes.push(dst.to_loc());
                eff.writes.push(dst.to_ymm_hi_loc());
            }
            X86Instr::VexPackedInt {
                w,
                dst,
                src1,
                src2,
                ..
            }
            | X86Instr::VexBlendImm {
                w,
                dst,
                src1,
                src2,
                ..
            } => {
                eff.reads.push(src1.to_loc());
                if *w == VexWidth::W256 {
                    eff.reads.push(src1.to_ymm_hi_loc());
                }
                match src2 {
                    XmmRm::Xmm(s2) => {
                        eff.reads.push(s2.to_loc());
                        if *w == VexWidth::W256 {
                            eff.reads.push(s2.to_ymm_hi_loc());
                        }
                    }
                    XmmRm::Mem(addr) => push_mem_reads(addr, &mut eff.reads),
                }
                eff.writes.push(dst.to_loc());
                eff.writes.push(dst.to_ymm_hi_loc());
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            X86Instr::VexShiftImm { w, dst, src, .. } => {
                eff.reads.push(src.to_loc());
                if *w == VexWidth::W256 {
                    eff.reads.push(src.to_ymm_hi_loc());
                }
                eff.writes.push(dst.to_loc());
                eff.writes.push(dst.to_ymm_hi_loc());
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            X86Instr::VexBroadcast { dst, src, .. } => {
                push_xmm_rm_reads(*src, &mut eff.reads);
                eff.writes.push(dst.to_loc());
                eff.writes.push(dst.to_ymm_hi_loc());
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            X86Instr::VexPerm {
                op,
                dst,
                src1,
                src2,
                ..
            } => {
                if *op == VexPermOp::Vpermd {
                    eff.reads.push(src1.to_loc());
                    eff.reads.push(src1.to_ymm_hi_loc());
                }
                match src2 {
                    XmmRm::Xmm(s2) => {
                        eff.reads.push(s2.to_loc());
                        eff.reads.push(s2.to_ymm_hi_loc());
                    }
                    XmmRm::Mem(addr) => push_mem_reads(addr, &mut eff.reads),
                }
                eff.writes.push(dst.to_loc());
                eff.writes.push(dst.to_ymm_hi_loc());
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            X86Instr::VexTest { w, dst, src } => {
                eff.reads.push(dst.to_loc());
                if *w == VexWidth::W256 {
                    eff.reads.push(dst.to_ymm_hi_loc());
                }
                match src {
                    XmmRm::Xmm(s) => {
                        eff.reads.push(s.to_loc());
                        if *w == VexWidth::W256 {
                            eff.reads.push(s.to_ymm_hi_loc());
                        }
                    }
                    XmmRm::Mem(addr) => push_mem_reads(addr, &mut eff.reads),
                }
                eff.writes.extend_from_slice(&X86Loc::ARITH_FLAGS);
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            X86Instr::Syscall => {
                eff.reads.push(X86Loc::Rax);
                eff.reads.extend_from_slice(&LINUX_SYSCALL_ARGS);
                eff.writes.push(X86Loc::Rax);
                eff.kills.extend([X86Loc::Rcx, X86Loc::R11]);
            }
            X86Instr::Cld | X86Instr::Std => {
                eff.writes.push(X86Loc::Df);
            }
            X86Instr::Nop | X86Instr::Trap => {}
        }
        eff
    }

    fn insn_effect_in_cfg(
        &self,
        insn: &Self::Insn,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        cc_registry: &CallConvRegistry<Self::Loc>,
    ) -> InsnEffect<Self::Loc> {
        match &insn.instr {
            X86Instr::CallRel { disp } => {
                let sym_name = find_reloc_slice_in_range(&cfg.relocs, insn.off, insn.next_off())
                    .map(|r| r.sym_name.clone())
                    .unwrap_or_else(|| {
                        let target = (insn.next_off() as i64).wrapping_add(*disp) as u64;
                        format!("fn_0x{:x}", target)
                    });
                let inferred = resolve_x86_call_conv(&sym_name, sysv_default(), cc_registry);
                let mut eff = InsnEffect::default();
                eff.reads.push(X86Loc::Rsp);
                eff.reads.extend(inferred.cc.arg_locs.iter().copied());
                eff.writes.push(X86Loc::Rsp);
                eff.writes.extend(inferred.cc.ret_locs.iter().copied());
                let preserved: BTreeSet<X86Loc> =
                    inferred.cc.preserved_locs.iter().copied().collect();
                for loc in X86Loc::SYSV_CALLER_SAVED_GPRS
                    .iter()
                    .chain(X86Loc::ALL_XMMS.iter())
                    .chain(X86Loc::ALL_YMM_HIS.iter())
                    .chain(X86Loc::ARITH_FLAGS.iter())
                {
                    if !preserved.contains(loc) && !inferred.cc.ret_locs.contains(loc) {
                        eff.kills.push(*loc);
                    }
                }
                eff.split_micro_ops = 3;
                eff
            }
            X86Instr::CallInd { target } => {
                let cc = self.resolve_call_ind_call_conv(insn.off);
                let mut eff = InsnEffect::default();
                eff.reads.push(X86Loc::Rsp);
                push_rm_reads(*target, &mut eff.reads);
                eff.reads.extend(cc.arg_locs.iter().copied());
                eff.writes.push(X86Loc::Rsp);
                eff.writes.extend(cc.ret_locs.iter().copied());
                let preserved: BTreeSet<X86Loc> = cc.preserved_locs.iter().copied().collect();
                for loc in X86Loc::SYSV_CALLER_SAVED_GPRS
                    .iter()
                    .chain(X86Loc::ALL_XMMS.iter())
                    .chain(X86Loc::ALL_YMM_HIS.iter())
                    .chain(X86Loc::ARITH_FLAGS.iter())
                {
                    if !preserved.contains(loc) && !cc.ret_locs.contains(loc) {
                        eff.kills.push(*loc);
                    }
                }
                eff.split_micro_ops = 3;
                eff
            }
            X86Instr::JmpRel { disp } => {
                let mut eff = InsnEffect::default();
                if let Some(r) = find_reloc_slice_in_range(&cfg.relocs, insn.off, insn.next_off()) {
                    let inferred =
                        resolve_x86_call_conv(&r.sym_name, entry_cc.clone(), cc_registry);
                    eff.reads.extend(inferred.cc.arg_locs.iter().copied());
                } else {
                    let target = (insn.next_off() as i64).wrapping_add(*disp) as u64;
                    if !cfg.blocks.iter().any(|b| b.start_off == target) {
                        eff.reads.extend(entry_cc.arg_locs.iter().copied());
                    }
                }
                eff
            }
            X86Instr::JmpInd { target } => {
                let mut eff = InsnEffect::default();
                if let Some(jt) = self.jump_tables.get(&insn.off) {
                    eff.reads.push(jt.idx_loc);
                } else {
                    push_rm_reads(*target, &mut eff.reads);
                    let callee_cc = self.resolve_tail_jmp_call_conv(insn.off, entry_cc);
                    eff.reads.extend(callee_cc.arg_locs.iter().copied());
                }
                eff
            }
            _ => self.insn_effect(insn),
        }
    }

    fn exit_live_out(
        &self,
        blk: &MachBlock<Self::Insn>,
        _cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
    ) -> Vec<Self::Loc> {
        if !blk.is_exit || blk.is_cold {
            return Vec::new();
        }
        // Tail-call exits (`jmp reloc` / out-of-range `jmp` / `jmp rm`) already report their
        // argument reads via `insn_effect_in_cfg`; normal `ret` / fallthrough exits consume `ret_locs`.
        match blk.insns.last().map(|i| &i.instr) {
            Some(X86Instr::JmpRel { .. } | X86Instr::JmpInd { .. }) => Vec::new(),
            _ => entry_cc.ret_locs.clone(),
        }
    }

    fn lower_block(
        &self,
        blk: &MachBlock<Self::Insn>,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        cc_registry: &CallConvRegistry<Self::Loc>,
        ctx: &mut LowerCtx<Self::Loc>,
    ) -> Result<Term> {
        let off_to_blk: BTreeMap<u64, BlockId> =
            cfg.blocks.iter().map(|b| (b.start_off, b.id)).collect();
        let reloc_by_off: BTreeMap<u64, &RelocInfo> =
            cfg.relocs.iter().map(|r| (r.offset, r)).collect();

        for ins in &blk.insns {
            let next_off = ins.next_off();
            let reloc = find_reloc_in_range(&reloc_by_off, ins.off, next_off);

            match &ins.instr {
                X86Instr::Alu { op, sz, dst, src } => {
                    lower_alu(*op, *sz, *dst, *src, next_off, reloc, ctx);
                }
                X86Instr::Test { sz, lhs, rhs } => {
                    let w = sz.to_w();
                    let (a, _) = read_rm(*sz, *lhs, next_off, reloc, ctx);
                    let b = read_operand(*sz, *rhs, next_off, reloc, ctx);
                    let res = ctx.emit_pure(CorePureOp::Bin(BinOp::And, w), vec![a, b]);
                    emit_logic_flags(w, res, ctx);
                }
                X86Instr::Mov { sz, dst, src } => {
                    let val = if !matches!(dst, RmOperand::Mem(_))
                        && matches!(src, Operand::Imm(_))
                        && let Some(rel) = reloc
                        && matches!(rel.kind, RelocKind::Abs32 | RelocKind::Abs64)
                    {
                        let sym_addend = rel.kind.x86_sym_addend(rel.offset, next_off, rel.addend);
                        let sym = ctx.intern_sym(rel.sym_name.clone(), rel.is_local_atom);
                        ctx.record_sym_site(sym, rel.sym_name.clone(), rel.offset, sym_addend);
                        ctx.record_data_ref_site(
                            sym,
                            rel.sym_name.clone(),
                            rel.offset,
                            sym_addend,
                            sym_addend,
                        );
                        let addr = ctx.emit_pure(
                            CorePureOp::SymAddr {
                                sym,
                                addend: sym_addend,
                            },
                            vec![],
                        );
                        trunc_from_64(addr, sz.to_w(), ctx)
                    } else {
                        read_operand(*sz, *src, next_off, reloc, ctx)
                    };
                    write_rm(*sz, *dst, val, None, next_off, reloc, ctx);
                }
                X86Instr::Movabs { dst, imm } => {
                    let v = if let Some(rel) = reloc {
                        let sym_addend = rel.kind.x86_sym_addend(rel.offset, next_off, rel.addend);
                        let sym = ctx.intern_sym(rel.sym_name.clone(), rel.is_local_atom);
                        ctx.record_sym_site(sym, rel.sym_name.clone(), rel.offset, sym_addend);
                        ctx.record_data_ref_site(
                            sym,
                            rel.sym_name.clone(),
                            rel.offset,
                            sym_addend,
                            sym_addend,
                        );
                        ctx.emit_pure(
                            CorePureOp::SymAddr {
                                sym,
                                addend: sym_addend,
                            },
                            vec![],
                        )
                    } else {
                        ctx.emit_pure(CorePureOp::Const(W::W64, *imm), vec![])
                    };
                    ctx.write_loc(dst.to_loc(), v);
                }
                X86Instr::Movzx {
                    dst_sz,
                    src_sz,
                    dst,
                    src,
                } => {
                    let (s_val, _) = read_rm(*src_sz, *src, next_off, reloc, ctx);
                    let target_w = if *dst_sz == OpSize::D32 || *dst_sz == OpSize::Q64 {
                        W::W64
                    } else {
                        dst_sz.to_w()
                    };
                    let z = if src_sz.to_w() == target_w {
                        s_val
                    } else {
                        ctx.emit_pure(
                            CorePureOp::Zext {
                                src: src_sz.to_w(),
                                dst: target_w,
                            },
                            vec![s_val],
                        )
                    };
                    if *dst_sz == OpSize::D32 {
                        ctx.write_loc(dst.to_loc(), z);
                    } else {
                        write_gpr_sized(*dst, *dst_sz, z, ctx);
                    }
                }
                X86Instr::Movsx {
                    dst_sz,
                    src_sz,
                    dst,
                    src,
                } => {
                    let (s_val, _) = read_rm(*src_sz, *src, next_off, reloc, ctx);
                    let ext = if src_sz.to_w() == dst_sz.to_w() {
                        s_val
                    } else {
                        ctx.emit_pure(
                            CorePureOp::Sext {
                                src: src_sz.to_w(),
                                dst: dst_sz.to_w(),
                            },
                            vec![s_val],
                        )
                    };
                    write_gpr_sized(*dst, *dst_sz, ext, ctx);
                }
                X86Instr::Lea { sz, dst, addr } => {
                    let ea = lower_mem_addr(addr, next_off, reloc, true, ctx);
                    let sized = trunc_from_64(ea, sz.to_w(), ctx);
                    write_gpr_sized(*dst, *sz, sized, ctx);
                }
                X86Instr::Unary { op, sz, dst } => {
                    let w = sz.to_w();
                    let (lhs, cached_ea) = read_rm(*sz, *dst, next_off, reloc, ctx);
                    match op {
                        UnaryOp::Inc => {
                            let one = ctx.emit_pure(CorePureOp::Const(w, 1), vec![]);
                            let res = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, w), vec![lhs, one]);
                            write_rm(*sz, *dst, res, cached_ea, next_off, reloc, ctx);
                            let (zf, sf, pf) = emit_zf_sf_pf(w, res, ctx);
                            let of = ctx.emit_pure(
                                CorePureOp::Ovf(OvfPred::AddSigned, w),
                                vec![lhs, one],
                            );
                            let af = emit_af_half_carry(w, lhs, one, res, ctx);
                            ctx.write_loc(X86Loc::Zf, zf);
                            ctx.write_loc(X86Loc::Sf, sf);
                            ctx.write_loc(X86Loc::Pf, pf);
                            ctx.write_loc(X86Loc::Of, of);
                            ctx.write_loc(X86Loc::Af, af);
                            // CF intentionally preserved!
                        }
                        UnaryOp::Dec => {
                            let one = ctx.emit_pure(CorePureOp::Const(w, 1), vec![]);
                            let res = ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, w), vec![lhs, one]);
                            write_rm(*sz, *dst, res, cached_ea, next_off, reloc, ctx);
                            let (zf, sf, pf) = emit_zf_sf_pf(w, res, ctx);
                            let of = ctx.emit_pure(
                                CorePureOp::Ovf(OvfPred::SubSigned, w),
                                vec![lhs, one],
                            );
                            let af = emit_af_half_carry(w, lhs, one, res, ctx);
                            ctx.write_loc(X86Loc::Zf, zf);
                            ctx.write_loc(X86Loc::Sf, sf);
                            ctx.write_loc(X86Loc::Pf, pf);
                            ctx.write_loc(X86Loc::Of, of);
                            ctx.write_loc(X86Loc::Af, af);
                            // CF intentionally preserved!
                        }
                        UnaryOp::Not => {
                            let res = ctx.emit_pure(CorePureOp::Un(UnOp::Not, w), vec![lhs]);
                            write_rm(*sz, *dst, res, cached_ea, next_off, reloc, ctx);
                        }
                        UnaryOp::Neg => {
                            let zero = ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
                            let res = ctx.emit_pure(CorePureOp::Un(UnOp::Neg, w), vec![lhs]);
                            write_rm(*sz, *dst, res, cached_ea, next_off, reloc, ctx);
                            let (zf, sf, pf) = emit_zf_sf_pf(w, res, ctx);
                            let cf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ne, w), vec![lhs, zero]);
                            let of = ctx.emit_pure(
                                CorePureOp::Ovf(OvfPred::SubSigned, w),
                                vec![zero, lhs],
                            );
                            let af = emit_af_half_carry(w, zero, lhs, res, ctx);
                            ctx.write_loc(X86Loc::Cf, cf);
                            ctx.write_loc(X86Loc::Zf, zf);
                            ctx.write_loc(X86Loc::Sf, sf);
                            ctx.write_loc(X86Loc::Pf, pf);
                            ctx.write_loc(X86Loc::Of, of);
                            ctx.write_loc(X86Loc::Af, af);
                        }
                    }
                }
                X86Instr::Imul2 { sz, dst, src } => {
                    let w = sz.to_w();
                    let lhs = trunc_from_64(ctx.read_loc(dst.to_loc()), w, ctx);
                    let (rhs, _) = read_rm(*sz, *src, next_off, reloc, ctx);
                    let res = ctx.emit_pure(CorePureOp::Bin(BinOp::Mul, w), vec![lhs, rhs]);
                    let ovf = ctx.emit_pure(CorePureOp::Ovf(OvfPred::MulSigned, w), vec![lhs, rhs]);
                    write_gpr_sized(*dst, *sz, res, ctx);
                    ctx.write_loc(X86Loc::Cf, ovf);
                    ctx.write_loc(X86Loc::Of, ovf);
                    ctx.kill_loc(X86Loc::Pf);
                    ctx.kill_loc(X86Loc::Af);
                    ctx.kill_loc(X86Loc::Zf);
                    ctx.kill_loc(X86Loc::Sf);
                }
                X86Instr::Imul3 { sz, dst, src, imm } => {
                    let w = sz.to_w();
                    let (lhs, _) = read_rm(*sz, *src, next_off, reloc, ctx);
                    let rhs = ctx.emit_pure(CorePureOp::Const(w, *imm as u64), vec![]);
                    let res = ctx.emit_pure(CorePureOp::Bin(BinOp::Mul, w), vec![lhs, rhs]);
                    let ovf = ctx.emit_pure(CorePureOp::Ovf(OvfPred::MulSigned, w), vec![lhs, rhs]);
                    write_gpr_sized(*dst, *sz, res, ctx);
                    ctx.write_loc(X86Loc::Cf, ovf);
                    ctx.write_loc(X86Loc::Of, ovf);
                    ctx.kill_loc(X86Loc::Pf);
                    ctx.kill_loc(X86Loc::Af);
                    ctx.kill_loc(X86Loc::Zf);
                    ctx.kill_loc(X86Loc::Sf);
                }
                X86Instr::MulDiv { op, sz, src } => {
                    let w = sz.to_w();
                    let (rhs, _) = read_rm(*sz, *src, next_off, reloc, ctx);
                    match op {
                        MulDivOp::Mul | MulDivOp::Imul1 => {
                            let lhs = trunc_from_64(ctx.read_loc(X86Loc::Rax), w, ctx);
                            let res = ctx.emit_pure(CorePureOp::Bin(BinOp::Mul, w), vec![lhs, rhs]);
                            let pred = if *op == MulDivOp::Mul {
                                OvfPred::MulUnsigned
                            } else {
                                OvfPred::MulSigned
                            };
                            let ovf = ctx.emit_pure(CorePureOp::Ovf(pred, w), vec![lhs, rhs]);
                            let hi = ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
                            write_gpr_sized(Reg64::Rax, *sz, res, ctx);
                            if *sz != OpSize::B8 {
                                write_gpr_sized(Reg64::Rdx, *sz, hi, ctx);
                            }
                            ctx.write_loc(X86Loc::Cf, ovf);
                            ctx.write_loc(X86Loc::Of, ovf);
                            ctx.kill_loc(X86Loc::Pf);
                            ctx.kill_loc(X86Loc::Af);
                            ctx.kill_loc(X86Loc::Zf);
                            ctx.kill_loc(X86Loc::Sf);
                        }
                        MulDivOp::Div | MulDivOp::Idiv => {
                            let lo = trunc_from_64(ctx.read_loc(X86Loc::Rax), w, ctx);
                            let zero = ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
                            let nz = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ne, w), vec![rhs, zero]);
                            if *sz != OpSize::B8 {
                                let hi = trunc_from_64(ctx.read_loc(X86Loc::Rdx), w, ctx);
                                let fits = if *op == MulDivOp::Div {
                                    // Unsigned 2W-by-W quotient fits in W bits iff `hi <u divisor`.
                                    ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ult, w), vec![hi, rhs])
                                } else {
                                    // Signed overflow guard: `!(lo == MIN && rhs == -1)` (and sign-extended hi).
                                    let min_v = ctx.emit_pure(
                                        CorePureOp::Const(w, 1u64 << (w.bits() - 1)),
                                        vec![],
                                    );
                                    let neg1 = ctx.emit_pure(CorePureOp::Const(w, u64::MAX), vec![]);
                                    let is_min =
                                        ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![lo, min_v]);
                                    let is_m1 =
                                        ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![rhs, neg1]);
                                    let bad = ctx.emit_pure(CorePureOp::BoolAnd, vec![is_min, is_m1]);
                                    ctx.emit_pure(CorePureOp::BoolNot, vec![bad])
                                };
                                let safe = ctx.emit_pure(CorePureOp::BoolAnd, vec![nz, fits]);
                                ctx.emit_assert(safe);
                            } else {
                                ctx.emit_assert(nz);
                            }
                            let (div_op, rem_op) = if *op == MulDivOp::Div {
                                (BinOp::UDiv, BinOp::URem)
                            } else {
                                (BinOp::SDiv, BinOp::SRem)
                            };
                            let q = ctx.emit_pure(CorePureOp::Bin(div_op, w), vec![lo, rhs]);
                            let r = ctx.emit_pure(CorePureOp::Bin(rem_op, w), vec![lo, rhs]);
                            write_gpr_sized(Reg64::Rax, *sz, q, ctx);
                            if *sz != OpSize::B8 {
                                write_gpr_sized(Reg64::Rdx, *sz, r, ctx);
                            }
                            for f in X86Loc::ARITH_FLAGS {
                                ctx.kill_loc(f);
                            }
                        }
                    }
                }
                X86Instr::Bsf { sz, dst, src } => {
                    let w = sz.to_w();
                    let (sv, _) = read_rm(*sz, *src, next_off, reloc, ctx);
                    let sv64 = zext_to_64(sv, w, ctx);
                    let old_dst64 = ctx.read_loc(dst.to_loc());
                    // Matches `ProofLib.X86.V4.Arch.x86RawTable` (`rawBsf64 = 1`, `.pureUndef`,
                    // `.leakInputs`, 2 args `[oldDst, src]` -> 7 rets `[dst, zf, cf, pf, af, sf, of]`).
                    let raw_res = ctx.emit_op(
                        vec![
                            Ty::Int(W::W64),
                            Ty::Bool,
                            Ty::Bool,
                            Ty::Bool,
                            Ty::Bool,
                            Ty::Bool,
                            Ty::Bool,
                        ],
                        Op::IsaRaw {
                            id: X86RawId::Bsf64.id(),
                            args: vec![old_dst64, sv64],
                        },
                    );
                    let res64 = raw_res[0];
                    let zf = raw_res[1];
                    if *sz == OpSize::Q64 {
                        ctx.write_loc(dst.to_loc(), res64);
                    } else {
                        let idx_w = trunc_from_64(res64, w, ctx);
                        let old_dst = trunc_from_64(old_dst64, w, ctx);
                        let chosen = ctx.emit_pure(
                            CorePureOp::Select(Ty::Int(w)),
                            vec![zf, old_dst, idx_w],
                        );
                        write_gpr_sized(*dst, *sz, chosen, ctx);
                    }
                    ctx.write_loc(X86Loc::Zf, zf);
                    ctx.kill_loc(X86Loc::Cf);
                    ctx.kill_loc(X86Loc::Pf);
                    ctx.kill_loc(X86Loc::Af);
                    ctx.kill_loc(X86Loc::Sf);
                    ctx.kill_loc(X86Loc::Of);
                }
                X86Instr::Bsr { sz, dst, src } => {
                    let w = sz.to_w();
                    let (sv, _) = read_rm(*sz, *src, next_off, reloc, ctx);
                    let zero = ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
                    let zf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![sv, zero]);
                    let sv64 = zext_to_64(sv, w, ctx);
                    let idx64 = ctx.emit_op(
                        vec![Ty::Int(W::W64)],
                        Op::IsaRaw {
                            id: X86RawId::Bsr64.id(),
                            args: vec![sv64],
                        },
                    )[0];
                    let idx_w = trunc_from_64(idx64, w, ctx);
                    let old_dst = trunc_from_64(ctx.read_loc(dst.to_loc()), w, ctx);
                    // When `src == 0`, x86-64 `BSR` preserves `dst`.
                    let chosen = ctx.emit_pure(
                        CorePureOp::Select(Ty::Int(w)),
                        vec![zf, old_dst, idx_w],
                    );
                    write_gpr_sized(*dst, *sz, chosen, ctx);
                    ctx.write_loc(X86Loc::Zf, zf);
                    ctx.kill_loc(X86Loc::Cf);
                    ctx.kill_loc(X86Loc::Pf);
                    ctx.kill_loc(X86Loc::Af);
                    ctx.kill_loc(X86Loc::Sf);
                    ctx.kill_loc(X86Loc::Of);
                }
                X86Instr::Tzcnt { sz, dst, src } | X86Instr::Lzcnt { sz, dst, src } => {
                    let w = sz.to_w();
                    let (sv, _) = read_rm(*sz, *src, next_off, reloc, ctx);
                    let zero = ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
                    let cf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![sv, zero]);
                    let sv64 = zext_to_64(sv, w, ctx);
                    let raw_id = if matches!(ins.instr, X86Instr::Tzcnt { .. }) {
                        X86RawId::Tzcnt64.id()
                    } else {
                        X86RawId::Lzcnt64.id()
                    };
                    let res64 = ctx.emit_op(
                        vec![Ty::Int(W::W64)],
                        Op::IsaRaw {
                            id: raw_id,
                            args: vec![sv64],
                        },
                    )[0];
                    let res = trunc_from_64(res64, w, ctx);
                    let zf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![res, zero]);
                    write_gpr_sized(*dst, *sz, res, ctx);
                    ctx.write_loc(X86Loc::Cf, cf);
                    ctx.write_loc(X86Loc::Zf, zf);
                    ctx.kill_loc(X86Loc::Pf);
                    ctx.kill_loc(X86Loc::Af);
                    ctx.kill_loc(X86Loc::Sf);
                    ctx.kill_loc(X86Loc::Of);
                }
                X86Instr::Popcnt { sz, dst, src } => {
                    let w = sz.to_w();
                    let (sv, _) = read_rm(*sz, *src, next_off, reloc, ctx);
                    let zero = ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
                    let zf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![sv, zero]);
                    let sv64 = zext_to_64(sv, w, ctx);
                    let cnt64 = ctx.emit_op(
                        vec![Ty::Int(W::W64)],
                        Op::IsaRaw {
                            id: X86RawId::Popcnt64.id(),
                            args: vec![sv64],
                        },
                    )[0];
                    let cnt = trunc_from_64(cnt64, w, ctx);
                    write_gpr_sized(*dst, *sz, cnt, ctx);
                    let fls = ctx.emit_pure(CorePureOp::ConstBool(false), vec![]);
                    ctx.write_loc(X86Loc::Zf, zf);
                    ctx.write_loc(X86Loc::Cf, fls);
                    ctx.write_loc(X86Loc::Pf, fls);
                    ctx.write_loc(X86Loc::Af, fls);
                    ctx.write_loc(X86Loc::Sf, fls);
                    ctx.write_loc(X86Loc::Of, fls);
                }
                X86Instr::Shift { op, sz, dst, cnt } => {
                    lower_shift(*op, *sz, *dst, *cnt, next_off, reloc, ctx);
                }
                X86Instr::Shld { sz, dst, src, cnt } => {
                    lower_shld_shrd(true, *sz, *dst, *src, *cnt, next_off, reloc, ctx);
                }
                X86Instr::Shrd { sz, dst, src, cnt } => {
                    lower_shld_shrd(false, *sz, *dst, *src, *cnt, next_off, reloc, ctx);
                }
                X86Instr::BitTest {
                    op,
                    sz,
                    dst,
                    bit,
                    lock,
                } => {
                    lower_bit_test(*op, *sz, *dst, *bit, *lock, next_off, reloc, ctx);
                }
                X86Instr::Xchg { sz, dst, src } => {
                    let (v_dst, ea_dst) = read_rm(*sz, *dst, next_off, reloc, ctx);
                    let (v_src, ea_src) = read_rm(*sz, *src, next_off, reloc, ctx);
                    write_rm(*sz, *dst, v_src, ea_dst, next_off, reloc, ctx);
                    write_rm(*sz, *src, v_dst, ea_src, next_off, reloc, ctx);
                }
                X86Instr::XchgMem { sz, addr, reg } => {
                    let ea = lower_mem_addr(addr, next_off, reloc, false, ctx);
                    let (v_reg, _) = read_rm(*sz, *reg, next_off, reloc, ctx);
                    let old_mem = ctx.emit_op(
                        vec![Ty::Int(sz.to_w())],
                        Op::RmwAtm {
                            op: RmwOp::Xchg,
                            w: sz.to_mem_w(),
                            order: MemOrder::SeqCst,
                            addr: ea,
                            val: v_reg,
                        },
                    )[0];
                    write_rm(*sz, *reg, old_mem, None, next_off, reloc, ctx);
                }
                X86Instr::Cmpxchg { sz, dst, src, lock } => {
                    lower_cmpxchg(*sz, *dst, *src, *lock, next_off, reloc, ctx);
                }
                X86Instr::Xadd { sz, dst, src, lock } => {
                    lower_xadd(*sz, *dst, *src, *lock, next_off, reloc, ctx);
                }
                X86Instr::LockAlu { op, sz, addr, src } => {
                    lower_lock_alu(*op, *sz, *addr, *src, next_off, reloc, ctx);
                }
                X86Instr::LockIncDec { op, sz, addr } => {
                    lower_lock_inc_dec(*op, *sz, *addr, next_off, reloc, ctx);
                }
                X86Instr::SignExt(op) => match op {
                    SignExtOp::Cbw => {
                        let a8 = read_reg8(Reg8::Low(Reg64::Rax), ctx);
                        let a16 = ctx.emit_pure(
                            CorePureOp::Sext {
                                src: W::W8,
                                dst: W::W16,
                            },
                            vec![a8],
                        );
                        write_gpr_sized(Reg64::Rax, OpSize::W16, a16, ctx);
                    }
                    SignExtOp::Cwde => {
                        let a16 = trunc_from_64(ctx.read_loc(X86Loc::Rax), W::W16, ctx);
                        let a32 = ctx.emit_pure(
                            CorePureOp::Sext {
                                src: W::W16,
                                dst: W::W32,
                            },
                            vec![a16],
                        );
                        write_gpr_sized(Reg64::Rax, OpSize::D32, a32, ctx);
                    }
                    SignExtOp::Cdqe => {
                        let a32 = trunc_from_64(ctx.read_loc(X86Loc::Rax), W::W32, ctx);
                        let a64 = ctx.emit_pure(
                            CorePureOp::Sext {
                                src: W::W32,
                                dst: W::W64,
                            },
                            vec![a32],
                        );
                        ctx.write_loc(X86Loc::Rax, a64);
                    }
                    SignExtOp::Cwd | SignExtOp::Cdq | SignExtOp::Cqo => {
                        let sz = match op {
                            SignExtOp::Cwd => OpSize::W16,
                            SignExtOp::Cdq => OpSize::D32,
                            _ => OpSize::Q64,
                        };
                        let w = sz.to_w();
                        let a = trunc_from_64(ctx.read_loc(X86Loc::Rax), w, ctx);
                        let sh = ctx.emit_pure(CorePureOp::Const(w, (w.bits() - 1) as u64), vec![]);
                        let sign = ctx.emit_pure(CorePureOp::Bin(BinOp::AShr, w), vec![a, sh]);
                        write_gpr_sized(Reg64::Rdx, sz, sign, ctx);
                    }
                },
                X86Instr::Bswap { sz, dst } => {
                    let w = sz.to_w();
                    let v = trunc_from_64(ctx.read_loc(dst.to_loc()), w, ctx);
                    let swapped = ctx.emit_pure(CorePureOp::Un(UnOp::Bswap, w), vec![v]);
                    write_gpr_sized(*dst, *sz, swapped, ctx);
                }
                X86Instr::Movs { sz, rep } => {
                    let elem = sz.bytes() as u64;
                    let df = ctx.read_loc(X86Loc::Df);
                    let pos_step = ctx.emit_pure(CorePureOp::Const(W::W64, elem), vec![]);
                    let neg_step =
                        ctx.emit_pure(CorePureOp::Const(W::W64, (-(elem as i64)) as u64), vec![]);
                    let step = ctx.emit_pure(
                        CorePureOp::Select(Ty::Int(W::W64)),
                        vec![df, neg_step, pos_step],
                    );

                    if *rep != RepPrefix::None {
                        // Shape 4: 1-block self-loop (`if rcx == 0 exit else copy elem, step, loop`).
                        let exit_blk = blk
                            .succs
                            .iter()
                            .copied()
                            .find(|&s| s != blk.id)
                            .unwrap_or(blk.id);
                        let cnt = ctx.read_loc(X86Loc::Rcx);
                        let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
                        let is_done =
                            ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![cnt, zero]);
                        let exit_args = ctx.edge_args(exit_blk);

                        let src_p = ctx.read_loc(X86Loc::Rsi);
                        let dst_p = ctx.read_loc(X86Loc::Rdi);
                        let val = ctx.emit_op(
                            vec![Ty::Int(sz.to_w())],
                            Op::Load {
                                w: sz.to_mem_w(),
                                addr: src_p,
                            },
                        )[0];
                        ctx.emit_op(
                            vec![],
                            Op::Store {
                                w: sz.to_mem_w(),
                                addr: dst_p,
                                val,
                            },
                        );
                        let one = ctx.emit_pure(CorePureOp::Const(W::W64, 1), vec![]);
                        let next_src =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![src_p, step]);
                        let next_dst =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![dst_p, step]);
                        let next_cnt =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, W::W64), vec![cnt, one]);
                        ctx.write_loc(X86Loc::Rsi, next_src);
                        ctx.write_loc(X86Loc::Rdi, next_dst);
                        ctx.write_loc(X86Loc::Rcx, next_cnt);
                        let loop_args = ctx.edge_args(blk.id);
                        return Ok(Term::CondBr {
                            cond: is_done,
                            then_blk: exit_blk,
                            then_args: exit_args,
                            else_blk: blk.id,
                            else_args: loop_args,
                        });
                    } else {
                        let src_p = ctx.read_loc(X86Loc::Rsi);
                        let dst_p = ctx.read_loc(X86Loc::Rdi);
                        let val = ctx.emit_op(
                            vec![Ty::Int(sz.to_w())],
                            Op::Load {
                                w: sz.to_mem_w(),
                                addr: src_p,
                            },
                        )[0];
                        ctx.emit_op(
                            vec![],
                            Op::Store {
                                w: sz.to_mem_w(),
                                addr: dst_p,
                                val,
                            },
                        );
                        let next_src =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![src_p, step]);
                        let next_dst =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![dst_p, step]);
                        ctx.write_loc(X86Loc::Rsi, next_src);
                        ctx.write_loc(X86Loc::Rdi, next_dst);
                    }
                }
                X86Instr::Stos { sz, rep } => {
                    let elem = sz.bytes() as u64;
                    let df = ctx.read_loc(X86Loc::Df);
                    let pos_step = ctx.emit_pure(CorePureOp::Const(W::W64, elem), vec![]);
                    let neg_step =
                        ctx.emit_pure(CorePureOp::Const(W::W64, (-(elem as i64)) as u64), vec![]);
                    let step = ctx.emit_pure(
                        CorePureOp::Select(Ty::Int(W::W64)),
                        vec![df, neg_step, pos_step],
                    );

                    if *rep != RepPrefix::None {
                        let exit_blk = blk
                            .succs
                            .iter()
                            .copied()
                            .find(|&s| s != blk.id)
                            .unwrap_or(blk.id);
                        let cnt = ctx.read_loc(X86Loc::Rcx);
                        let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
                        let is_done =
                            ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![cnt, zero]);
                        let exit_args = ctx.edge_args(exit_blk);

                        let dst_p = ctx.read_loc(X86Loc::Rdi);
                        let val = trunc_from_64(ctx.read_loc(X86Loc::Rax), sz.to_w(), ctx);
                        ctx.emit_op(
                            vec![],
                            Op::Store {
                                w: sz.to_mem_w(),
                                addr: dst_p,
                                val,
                            },
                        );
                        let one = ctx.emit_pure(CorePureOp::Const(W::W64, 1), vec![]);
                        let next_dst =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![dst_p, step]);
                        let next_cnt =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, W::W64), vec![cnt, one]);
                        ctx.write_loc(X86Loc::Rdi, next_dst);
                        ctx.write_loc(X86Loc::Rcx, next_cnt);
                        let loop_args = ctx.edge_args(blk.id);
                        return Ok(Term::CondBr {
                            cond: is_done,
                            then_blk: exit_blk,
                            then_args: exit_args,
                            else_blk: blk.id,
                            else_args: loop_args,
                        });
                    } else {
                        let dst_p = ctx.read_loc(X86Loc::Rdi);
                        let val = trunc_from_64(ctx.read_loc(X86Loc::Rax), sz.to_w(), ctx);
                        ctx.emit_op(
                            vec![],
                            Op::Store {
                                w: sz.to_mem_w(),
                                addr: dst_p,
                                val,
                            },
                        );
                        let next_dst =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![dst_p, step]);
                        ctx.write_loc(X86Loc::Rdi, next_dst);
                    }
                }
                X86Instr::Scas { sz, rep } => {
                    let elem = sz.bytes() as u64;
                    let w = sz.to_w();
                    let df = ctx.read_loc(X86Loc::Df);
                    let pos_step = ctx.emit_pure(CorePureOp::Const(W::W64, elem), vec![]);
                    let neg_step =
                        ctx.emit_pure(CorePureOp::Const(W::W64, (-(elem as i64)) as u64), vec![]);
                    let step = ctx.emit_pure(
                        CorePureOp::Select(Ty::Int(W::W64)),
                        vec![df, neg_step, pos_step],
                    );
                    let dst_p = ctx.read_loc(X86Loc::Rdi);
                    let lhs = trunc_from_64(ctx.read_loc(X86Loc::Rax), w, ctx);

                    if *rep != RepPrefix::None {
                        let exit_blk = blk
                            .succs
                            .iter()
                            .copied()
                            .find(|&s| s != blk.id)
                            .unwrap_or(blk.id);
                        let cnt = ctx.read_loc(X86Loc::Rcx);
                        let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
                        let rcx_zero =
                            ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![cnt, zero]);
                        let old_zf = ctx.read_loc(X86Loc::Zf);
                        let old_sf = ctx.read_loc(X86Loc::Sf);
                        let old_pf = ctx.read_loc(X86Loc::Pf);
                        let old_cf = ctx.read_loc(X86Loc::Cf);
                        let old_of = ctx.read_loc(X86Loc::Of);
                        let old_af = ctx.read_loc(X86Loc::Af);

                        let rhs = ctx.emit_op(
                            vec![Ty::Int(w)],
                            Op::Load {
                                w: sz.to_mem_w(),
                                addr: dst_p,
                            },
                        )[0];
                        let (_, zf, sf, pf, cf, of, af) = emit_sub_flags(w, lhs, rhs, ctx);
                        let one = ctx.emit_pure(CorePureOp::Const(W::W64, 1), vec![]);
                        let next_dst =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![dst_p, step]);
                        let next_cnt =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, W::W64), vec![cnt, one]);
                        let cnt_done = ctx.emit_pure(
                            CorePureOp::Cmp(CmpPred::Eq, W::W64),
                            vec![next_cnt, zero],
                        );
                        let zf_stop = if *rep == RepPrefix::Rep {
                            ctx.emit_pure(CorePureOp::BoolNot, vec![zf])
                        } else {
                            zf
                        };
                        let step_done =
                            ctx.emit_pure(CorePureOp::BoolOr, vec![cnt_done, zf_stop]);
                        let exit_cond =
                            ctx.emit_pure(CorePureOp::BoolOr, vec![rcx_zero, step_done]);

                        let sel_dst = ctx.emit_pure(
                            CorePureOp::Select(Ty::Int(W::W64)),
                            vec![rcx_zero, dst_p, next_dst],
                        );
                        let sel_cnt = ctx.emit_pure(
                            CorePureOp::Select(Ty::Int(W::W64)),
                            vec![rcx_zero, cnt, next_cnt],
                        );
                        let sel_zf = ctx.emit_pure(
                            CorePureOp::Select(Ty::Bool),
                            vec![rcx_zero, old_zf, zf],
                        );
                        let sel_sf = ctx.emit_pure(
                            CorePureOp::Select(Ty::Bool),
                            vec![rcx_zero, old_sf, sf],
                        );
                        let sel_pf = ctx.emit_pure(
                            CorePureOp::Select(Ty::Bool),
                            vec![rcx_zero, old_pf, pf],
                        );
                        let sel_cf = ctx.emit_pure(
                            CorePureOp::Select(Ty::Bool),
                            vec![rcx_zero, old_cf, cf],
                        );
                        let sel_of = ctx.emit_pure(
                            CorePureOp::Select(Ty::Bool),
                            vec![rcx_zero, old_of, of],
                        );
                        let sel_af = ctx.emit_pure(
                            CorePureOp::Select(Ty::Bool),
                            vec![rcx_zero, old_af, af],
                        );
                        ctx.write_loc(X86Loc::Rdi, sel_dst);
                        ctx.write_loc(X86Loc::Rcx, sel_cnt);
                        ctx.write_loc(X86Loc::Zf, sel_zf);
                        ctx.write_loc(X86Loc::Sf, sel_sf);
                        ctx.write_loc(X86Loc::Pf, sel_pf);
                        ctx.write_loc(X86Loc::Cf, sel_cf);
                        ctx.write_loc(X86Loc::Of, sel_of);
                        ctx.write_loc(X86Loc::Af, sel_af);
                        let exit_args = ctx.edge_args(exit_blk);
                        let loop_args = ctx.edge_args(blk.id);
                        return Ok(Term::CondBr {
                            cond: exit_cond,
                            then_blk: exit_blk,
                            then_args: exit_args,
                            else_blk: blk.id,
                            else_args: loop_args,
                        });
                    } else {
                        let rhs = ctx.emit_op(
                            vec![Ty::Int(w)],
                            Op::Load {
                                w: sz.to_mem_w(),
                                addr: dst_p,
                            },
                        )[0];
                        let (_, zf, sf, pf, cf, of, af) = emit_sub_flags(w, lhs, rhs, ctx);
                        let next_dst =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![dst_p, step]);
                        ctx.write_loc(X86Loc::Rdi, next_dst);
                        ctx.write_loc(X86Loc::Zf, zf);
                        ctx.write_loc(X86Loc::Sf, sf);
                        ctx.write_loc(X86Loc::Pf, pf);
                        ctx.write_loc(X86Loc::Cf, cf);
                        ctx.write_loc(X86Loc::Of, of);
                        ctx.write_loc(X86Loc::Af, af);
                    }
                }
                X86Instr::Cmps { sz, rep } => {
                    let elem = sz.bytes() as u64;
                    let w = sz.to_w();
                    let df = ctx.read_loc(X86Loc::Df);
                    let pos_step = ctx.emit_pure(CorePureOp::Const(W::W64, elem), vec![]);
                    let neg_step =
                        ctx.emit_pure(CorePureOp::Const(W::W64, (-(elem as i64)) as u64), vec![]);
                    let step = ctx.emit_pure(
                        CorePureOp::Select(Ty::Int(W::W64)),
                        vec![df, neg_step, pos_step],
                    );
                    let src_p = ctx.read_loc(X86Loc::Rsi);
                    let dst_p = ctx.read_loc(X86Loc::Rdi);

                    if *rep != RepPrefix::None {
                        let exit_blk = blk
                            .succs
                            .iter()
                            .copied()
                            .find(|&s| s != blk.id)
                            .unwrap_or(blk.id);
                        let cnt = ctx.read_loc(X86Loc::Rcx);
                        let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
                        let rcx_zero =
                            ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![cnt, zero]);
                        let old_zf = ctx.read_loc(X86Loc::Zf);
                        let old_sf = ctx.read_loc(X86Loc::Sf);
                        let old_pf = ctx.read_loc(X86Loc::Pf);
                        let old_cf = ctx.read_loc(X86Loc::Cf);
                        let old_of = ctx.read_loc(X86Loc::Of);
                        let old_af = ctx.read_loc(X86Loc::Af);

                        let lhs = ctx.emit_op(
                            vec![Ty::Int(w)],
                            Op::Load {
                                w: sz.to_mem_w(),
                                addr: src_p,
                            },
                        )[0];
                        let rhs = ctx.emit_op(
                            vec![Ty::Int(w)],
                            Op::Load {
                                w: sz.to_mem_w(),
                                addr: dst_p,
                            },
                        )[0];
                        let (_, zf, sf, pf, cf, of, af) = emit_sub_flags(w, lhs, rhs, ctx);
                        let one = ctx.emit_pure(CorePureOp::Const(W::W64, 1), vec![]);
                        let next_src =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![src_p, step]);
                        let next_dst =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![dst_p, step]);
                        let next_cnt =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, W::W64), vec![cnt, one]);
                        let cnt_done = ctx.emit_pure(
                            CorePureOp::Cmp(CmpPred::Eq, W::W64),
                            vec![next_cnt, zero],
                        );
                        let zf_stop = if *rep == RepPrefix::Rep {
                            ctx.emit_pure(CorePureOp::BoolNot, vec![zf])
                        } else {
                            zf
                        };
                        let step_done =
                            ctx.emit_pure(CorePureOp::BoolOr, vec![cnt_done, zf_stop]);
                        let exit_cond =
                            ctx.emit_pure(CorePureOp::BoolOr, vec![rcx_zero, step_done]);

                        let sel_src = ctx.emit_pure(
                            CorePureOp::Select(Ty::Int(W::W64)),
                            vec![rcx_zero, src_p, next_src],
                        );
                        let sel_dst = ctx.emit_pure(
                            CorePureOp::Select(Ty::Int(W::W64)),
                            vec![rcx_zero, dst_p, next_dst],
                        );
                        let sel_cnt = ctx.emit_pure(
                            CorePureOp::Select(Ty::Int(W::W64)),
                            vec![rcx_zero, cnt, next_cnt],
                        );
                        let sel_zf = ctx.emit_pure(
                            CorePureOp::Select(Ty::Bool),
                            vec![rcx_zero, old_zf, zf],
                        );
                        let sel_sf = ctx.emit_pure(
                            CorePureOp::Select(Ty::Bool),
                            vec![rcx_zero, old_sf, sf],
                        );
                        let sel_pf = ctx.emit_pure(
                            CorePureOp::Select(Ty::Bool),
                            vec![rcx_zero, old_pf, pf],
                        );
                        let sel_cf = ctx.emit_pure(
                            CorePureOp::Select(Ty::Bool),
                            vec![rcx_zero, old_cf, cf],
                        );
                        let sel_of = ctx.emit_pure(
                            CorePureOp::Select(Ty::Bool),
                            vec![rcx_zero, old_of, of],
                        );
                        let sel_af = ctx.emit_pure(
                            CorePureOp::Select(Ty::Bool),
                            vec![rcx_zero, old_af, af],
                        );
                        ctx.write_loc(X86Loc::Rsi, sel_src);
                        ctx.write_loc(X86Loc::Rdi, sel_dst);
                        ctx.write_loc(X86Loc::Rcx, sel_cnt);
                        ctx.write_loc(X86Loc::Zf, sel_zf);
                        ctx.write_loc(X86Loc::Sf, sel_sf);
                        ctx.write_loc(X86Loc::Pf, sel_pf);
                        ctx.write_loc(X86Loc::Cf, sel_cf);
                        ctx.write_loc(X86Loc::Of, sel_of);
                        ctx.write_loc(X86Loc::Af, sel_af);
                        let exit_args = ctx.edge_args(exit_blk);
                        let loop_args = ctx.edge_args(blk.id);
                        return Ok(Term::CondBr {
                            cond: exit_cond,
                            then_blk: exit_blk,
                            then_args: exit_args,
                            else_blk: blk.id,
                            else_args: loop_args,
                        });
                    } else {
                        let lhs = ctx.emit_op(
                            vec![Ty::Int(w)],
                            Op::Load {
                                w: sz.to_mem_w(),
                                addr: src_p,
                            },
                        )[0];
                        let rhs = ctx.emit_op(
                            vec![Ty::Int(w)],
                            Op::Load {
                                w: sz.to_mem_w(),
                                addr: dst_p,
                            },
                        )[0];
                        let (_, zf, sf, pf, cf, of, af) = emit_sub_flags(w, lhs, rhs, ctx);
                        let next_src =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![src_p, step]);
                        let next_dst =
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![dst_p, step]);
                        ctx.write_loc(X86Loc::Rsi, next_src);
                        ctx.write_loc(X86Loc::Rdi, next_dst);
                        ctx.write_loc(X86Loc::Zf, zf);
                        ctx.write_loc(X86Loc::Sf, sf);
                        ctx.write_loc(X86Loc::Pf, pf);
                        ctx.write_loc(X86Loc::Cf, cf);
                        ctx.write_loc(X86Loc::Of, of);
                        ctx.write_loc(X86Loc::Af, af);
                    }
                }
                X86Instr::Push { sz, src } => {
                    let val = read_operand(*sz, *src, next_off, reloc, ctx);
                    let sp = ctx.read_loc(X86Loc::Rsp);
                    let delta = ctx.emit_pure(CorePureOp::Const(W::W64, sz.bytes() as u64), vec![]);
                    let new_sp = ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, W::W64), vec![sp, delta]);
                    ctx.emit_op(
                        vec![],
                        Op::Store {
                            w: sz.to_mem_w(),
                            addr: new_sp,
                            val,
                        },
                    );
                    ctx.write_loc(X86Loc::Rsp, new_sp);
                }
                X86Instr::Pop { sz, dst } => {
                    let sp = ctx.read_loc(X86Loc::Rsp);
                    let val = ctx.emit_op(
                        vec![Ty::Int(sz.to_w())],
                        Op::Load {
                            w: sz.to_mem_w(),
                            addr: sp,
                        },
                    )[0];
                    let delta = ctx.emit_pure(CorePureOp::Const(W::W64, sz.bytes() as u64), vec![]);
                    let new_sp = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![sp, delta]);
                    // Intel/AMD post-increment order: update `rsp` BEFORE evaluating `dst` address
                    // (critical for `pop [rsp+8]`, which stores at `old_rsp + 16`!).
                    ctx.write_loc(X86Loc::Rsp, new_sp);
                    write_rm(*sz, *dst, val, None, next_off, reloc, ctx);
                }
                X86Instr::CallRel { disp } => {
                    let (sym_name, is_local) = if let Some(r) = reloc {
                        (r.sym_name.clone(), r.is_local_atom)
                    } else {
                        let target = (next_off as i64).wrapping_add(*disp) as u64;
                        (format!("fn_0x{:x}", target), true)
                    };
                    if lower_call(
                        ins.off,
                        Ok((sym_name, is_local, reloc)),
                        next_off,
                        None,
                        cc_registry,
                        ctx,
                    ) {
                        return Ok(Term::Unreachable);
                    }
                }
                X86Instr::CallInd { target } => {
                    let (t_var, _) = read_rm(OpSize::Q64, *target, next_off, reloc, ctx);
                    let ind_cc = self.resolve_call_ind_call_conv(ins.off);
                    let _ = lower_call(
                        ins.off,
                        Err(t_var),
                        next_off,
                        Some(ind_cc),
                        cc_registry,
                        ctx,
                    );
                }
                X86Instr::Ret { imm16 } => {
                    // Implicit-stack pop of the 8-byte return-address slot `[rsp]`.
                    let sp = ctx.read_loc(X86Loc::Rsp);
                    let _ret_addr = ctx.emit_op(
                        vec![Ty::Int(W::W64)],
                        Op::Load {
                            w: MemW::W64,
                            addr: sp,
                        },
                    )[0];
                    let delta =
                        ctx.emit_pure(CorePureOp::Const(W::W64, 8 + (*imm16 as u64)), vec![]);
                    let new_sp = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![sp, delta]);
                    ctx.write_loc(X86Loc::Rsp, new_sp);
                    let vals = entry_cc
                        .ret_locs
                        .iter()
                        .map(|&l| ctx.read_loc(l))
                        .collect();
                    return Ok(Term::Ret { vals });
                }
                X86Instr::JmpRel { disp } => {
                    if let Some(r) = reloc {
                        let inferred =
                            resolve_x86_call_conv(&r.sym_name, entry_cc.clone(), cc_registry);
                        let cc_id = if inferred.cc.name == entry_cc.name {
                            0
                        } else {
                            let mut cc_spec =
                                inferred.cc.to_spec(0, |l| l.lean_name(), |l| l.ty());
                            cc_spec.caller_return_slot = true;
                            ctx.intern_call_conv(cc_spec)
                        };
                        let sym = ctx.intern_sym(r.sym_name.clone(), r.is_local_atom);
                        let sym_addend = r.kind.x86_sym_addend(r.offset, next_off, r.addend);
                        let args = inferred
                            .cc
                            .arg_locs
                            .iter()
                            .map(|&l| ctx.read_loc(l))
                            .collect();
                        ctx.record_callee_site(
                            sym,
                            r.sym_name.clone(),
                            r.offset,
                            sym_addend,
                            cc_id,
                            true,
                        );
                        return Ok(Term::TailCall {
                            sym,
                            cc: cc_id,
                            args,
                        });
                    }
                    let target = (next_off as i64).wrapping_add(*disp) as u64;
                    if let Some(&tb) = off_to_blk.get(&target) {
                        let args = ctx.edge_args(tb);
                        return Ok(Term::Br { target: tb, args });
                    }
                    let sym = ctx.intern_sym(format!("fn_0x{:x}", target), true);
                    let args = entry_cc.arg_locs.iter().map(|&l| ctx.read_loc(l)).collect();
                    return Ok(Term::TailCall { sym, cc: 0, args });
                }
                X86Instr::JmpInd { target } => {
                    if let Some(jt) = self.jump_tables.get(&ins.off) {
                        let idx = ctx.read_loc(jt.idx_loc);
                        let mut arms = Vec::with_capacity(jt.arms.len());
                        for &tgt_off in &jt.arms {
                            let tgt_blk = *off_to_blk.get(&tgt_off).ok_or_else(|| {
                                anyhow::anyhow!(
                                    "missing switch arm target block at 0x{:x}",
                                    tgt_off
                                )
                            })?;
                            let args = ctx.edge_args(tgt_blk);
                            arms.push((tgt_blk, args));
                        }
                        return Ok(Term::Switch { idx, arms });
                    }
                    let (t_var, _) = read_rm(OpSize::Q64, *target, next_off, reloc, ctx);
                    let callee_cc = self.resolve_tail_jmp_call_conv(ins.off, entry_cc);
                    let cc_id = if callee_cc.arg_locs == entry_cc.arg_locs
                        && callee_cc.ret_locs == entry_cc.ret_locs
                        && callee_cc.preserved_locs == entry_cc.preserved_locs
                        && callee_cc.sret_loc == entry_cc.sret_loc
                    {
                        0
                    } else {
                        let mut cc_spec = callee_cc.to_spec(0, |l| l.lean_name(), |l| l.ty());
                        cc_spec.caller_return_slot = true;
                        ctx.intern_call_conv(cc_spec)
                    };
                    let args = callee_cc
                        .arg_locs
                        .iter()
                        .map(|&l| ctx.read_loc(l))
                        .collect();
                    ctx.record_ind_call_site(ins.off, cc_id, true);
                    return Ok(Term::TailCallInd {
                        target: t_var,
                        cc: cc_id,
                        args,
                    });
                }
                X86Instr::JccRel { cc, disp } => {
                    let cond = lower_cond(*cc, ctx);
                    let target = (next_off as i64).wrapping_add(*disp) as u64;
                    let then_blk = *off_to_blk
                        .get(&target)
                        .ok_or_else(|| anyhow::anyhow!("unresolved jcc target 0x{:x}", target))?;
                    let else_blk = *off_to_blk.get(&next_off).ok_or_else(|| {
                        anyhow::anyhow!("unresolved jcc fallthrough 0x{:x}", next_off)
                    })?;
                    let then_args = ctx.edge_args(then_blk);
                    let else_args = ctx.edge_args(else_blk);
                    return Ok(Term::CondBr {
                        cond,
                        then_blk,
                        then_args,
                        else_blk,
                        else_args,
                    });
                }
                X86Instr::Cmovcc { cc, sz, dst, src } => {
                    // Always evaluate `src` unconditionally (memory faults occur even if cond=false).
                    let w = sz.to_w();
                    let (sv, _) = read_rm(*sz, *src, next_off, reloc, ctx);
                    let old_v = trunc_from_64(ctx.read_loc(dst.to_loc()), w, ctx);
                    let cond = lower_cond(*cc, ctx);
                    let chosen =
                        ctx.emit_pure(CorePureOp::Select(Ty::Int(w)), vec![cond, sv, old_v]);
                    write_gpr_sized(*dst, *sz, chosen, ctx);
                }
                X86Instr::Setcc { cc, dst } => {
                    let cond = lower_cond(*cc, ctx);
                    let one = ctx.emit_pure(CorePureOp::Const(W::W8, 1), vec![]);
                    let zero = ctx.emit_pure(CorePureOp::Const(W::W8, 0), vec![]);
                    let byte = ctx.emit_pure(
                        CorePureOp::Select(Ty::Int(W::W8)),
                        vec![cond, one, zero],
                    );
                    write_rm(OpSize::B8, *dst, byte, None, next_off, reloc, ctx);
                }
                X86Instr::SseMove128 { kind, dst, src } => {
                    let align16 = kind.requires_align16();
                    let val = read_xmm_rm128(*src, align16, next_off, reloc, ctx);
                    match dst {
                        XmmRm::Xmm(x) => ctx.write_loc(x.to_loc(), val),
                        XmmRm::Mem(addr) => {
                            let ea = lower_mem_addr(addr, next_off, reloc, false, ctx);
                            if align16 {
                                emit_align16_assert(ea, ctx);
                            }
                            ctx.emit_op(
                                vec![],
                                Op::Store {
                                    w: MemW::W128,
                                    addr: ea,
                                    val,
                                },
                            );
                        }
                    }
                }
                X86Instr::Movss { dst, src } | X86Instr::Movsd { dst, src } => {
                    let is_f64 = matches!(ins.instr, X86Instr::Movsd { .. });
                    match (*dst, *src) {
                        (XmmRm::Xmm(d), XmmRm::Xmm(s)) => {
                            let old = ctx.read_loc(d.to_loc());
                            let sv = ctx.read_loc(s.to_loc());
                            let res = ctx.emit_pure(
                                CorePureOp::InsertLane128 {
                                    lo: 0,
                                    width: if is_f64 { 64 } else { 32 },
                                },
                                vec![old, sv],
                            );
                            ctx.write_loc(d.to_loc(), res);
                        }
                        (XmmRm::Xmm(d), XmmRm::Mem(addr)) => {
                            let val = if is_f64 {
                                read_xmm_rm64_into_v128(XmmRm::Mem(addr), next_off, reloc, ctx)
                            } else {
                                read_xmm_rm32_into_v128(XmmRm::Mem(addr), next_off, reloc, ctx)
                            };
                            ctx.write_loc(d.to_loc(), val);
                        }
                        (XmmRm::Mem(addr), XmmRm::Xmm(s)) => {
                            let ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
                            let lo64 = trunc_v128_to_64(ctx.read_loc(s.to_loc()), ctx);
                            if is_f64 {
                                ctx.emit_op(
                                    vec![],
                                    Op::Store {
                                        w: MemW::W64,
                                        addr: ea,
                                        val: lo64,
                                    },
                                );
                            } else {
                                let lo32 = trunc_from_64(lo64, W::W32, ctx);
                                ctx.emit_op(
                                    vec![],
                                    Op::Store {
                                        w: MemW::W32,
                                        addr: ea,
                                        val: lo32,
                                    },
                                );
                            }
                        }
                        (XmmRm::Mem(_), XmmRm::Mem(_)) => {
                            bail!("invalid memory-to-memory movss/movsd at 0x{:x}", ins.off);
                        }
                    }
                }
                X86Instr::MovdToXmm { dst, src } => {
                    let (v32, _) = read_rm(OpSize::D32, *src, next_off, reloc, ctx);
                    let v64 = zext_to_64(v32, W::W32, ctx);
                    let v128 = zext_64_to_v128(v64, ctx);
                    ctx.write_loc(dst.to_loc(), v128);
                }
                X86Instr::MovdFromXmm { dst, src } => {
                    let lo64 = trunc_v128_to_64(ctx.read_loc(src.to_loc()), ctx);
                    let lo32 = trunc_from_64(lo64, W::W32, ctx);
                    write_rm(OpSize::D32, *dst, lo32, None, next_off, reloc, ctx);
                }
                X86Instr::MovqToXmm { dst, src } => {
                    let (v64, _) = read_rm(OpSize::Q64, *src, next_off, reloc, ctx);
                    let v128 = zext_64_to_v128(v64, ctx);
                    ctx.write_loc(dst.to_loc(), v128);
                }
                X86Instr::MovqFromXmm { dst, src } => {
                    let lo64 = trunc_v128_to_64(ctx.read_loc(src.to_loc()), ctx);
                    write_rm(OpSize::Q64, *dst, lo64, None, next_off, reloc, ctx);
                }
                X86Instr::MovqXmm { dst, src } => {
                    let lo64 = match *src {
                        XmmRm::Xmm(s) => trunc_v128_to_64(ctx.read_loc(s.to_loc()), ctx),
                        XmmRm::Mem(addr) => {
                            let ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
                            ctx.emit_op(
                                vec![Ty::Int(W::W64)],
                                Op::Load {
                                    w: MemW::W64,
                                    addr: ea,
                                },
                            )[0]
                        }
                    };
                    match *dst {
                        XmmRm::Xmm(d) => {
                            let v128 = zext_64_to_v128(lo64, ctx);
                            ctx.write_loc(d.to_loc(), v128);
                        }
                        XmmRm::Mem(addr) => {
                            let ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
                            ctx.emit_op(
                                vec![],
                                Op::Store {
                                    w: MemW::W64,
                                    addr: ea,
                                    val: lo64,
                                },
                            );
                        }
                    }
                }
                X86Instr::SseBitwise { op, dst, src } => {
                    let a = ctx.read_loc(dst.to_loc());
                    let b = read_xmm_rm128(*src, true, next_off, reloc, ctx);
                    let raw_id = sse_bitwise_raw_id(*op);
                    let res = ctx.emit_op(
                        vec![Ty::V128],
                        Op::IsaRaw {
                            id: raw_id,
                            args: vec![a, b],
                        },
                    )[0];
                    ctx.write_loc(dst.to_loc(), res);
                }
                X86Instr::SsePackedInt { op, dst, src } => {
                    let a = ctx.read_loc(dst.to_loc());
                    let b = read_xmm_rm128(*src, true, next_off, reloc, ctx);
                    let raw_id = sse_packed_raw_id(*op);
                    let res = ctx.emit_op(
                        vec![Ty::V128],
                        Op::IsaRaw {
                            id: raw_id,
                            args: vec![a, b],
                        },
                    )[0];
                    ctx.write_loc(dst.to_loc(), res);
                }
                X86Instr::Pmovmskb { dst, src } => {
                    let sv = ctx.read_loc(src.to_loc());
                    let mask64 = ctx.emit_op(
                        vec![Ty::Int(W::W64)],
                        Op::IsaRaw {
                            id: X86RawId::Pmovmskb.id(),
                            args: vec![sv],
                        },
                    )[0];
                    ctx.write_loc(dst.to_loc(), mask64);
                }
                X86Instr::SseShuffle { op, dst, src, imm } => {
                    let sv = read_xmm_rm128(*src, true, next_off, reloc, ctx);
                    let iv = ctx.emit_pure(CorePureOp::Const(W::W8, *imm as u64), vec![]);
                    let raw_id = match op {
                        SseShuffleOp::Pshufd => X86RawId::Pshufd,
                        SseShuffleOp::Pshufhw => X86RawId::Pshufhw,
                        SseShuffleOp::Pshuflw => X86RawId::Pshuflw,
                    }
                    .id();
                    let res = ctx.emit_op(
                        vec![Ty::V128],
                        Op::IsaRaw {
                            id: raw_id,
                            args: vec![sv, iv],
                        },
                    )[0];
                    ctx.write_loc(dst.to_loc(), res);
                }
                X86Instr::SseShiftImm { op, dst, imm } => {
                    let a = ctx.read_loc(dst.to_loc());
                    let cnt = ctx.emit_pure(CorePureOp::Const(W::W64, *imm as u64), vec![]);
                    let raw_id = sse_shift_imm_raw_id(*op);
                    let res = ctx.emit_op(
                        vec![Ty::V128],
                        Op::IsaRaw {
                            id: raw_id,
                            args: vec![a, cnt],
                        },
                    )[0];
                    ctx.write_loc(dst.to_loc(), res);
                }
                X86Instr::SseShiftReg { op, dst, src } => {
                    let a = ctx.read_loc(dst.to_loc());
                    let sv = read_xmm_rm128(*src, true, next_off, reloc, ctx);
                    let cnt = trunc_v128_to_64(sv, ctx);
                    let raw_id = match op {
                        SseShiftOp::Pslldq => X86RawId::PslldqReg,
                        SseShiftOp::Psrldq => X86RawId::PsrldqReg,
                        SseShiftOp::Psll(SseElemSize::W16) => X86RawId::PsllwReg,
                        SseShiftOp::Psll(SseElemSize::D32) => X86RawId::PslldReg,
                        SseShiftOp::Psll(SseElemSize::Q64 | SseElemSize::B8) => X86RawId::PsllqReg,
                        SseShiftOp::Psrl(SseElemSize::W16) => X86RawId::PsrlwReg,
                        SseShiftOp::Psrl(SseElemSize::D32) => X86RawId::PsrldReg,
                        SseShiftOp::Psrl(SseElemSize::Q64 | SseElemSize::B8) => X86RawId::PsrlqReg,
                        SseShiftOp::Psra(SseElemSize::W16) => X86RawId::PsrawReg,
                        SseShiftOp::Psra(SseElemSize::D32 | SseElemSize::Q64 | SseElemSize::B8) => {
                            X86RawId::PsradReg
                        }
                    }
                    .id();
                    let res = ctx.emit_op(
                        vec![Ty::V128],
                        Op::IsaRaw {
                            id: raw_id,
                            args: vec![a, cnt],
                        },
                    )[0];
                    ctx.write_loc(dst.to_loc(), res);
                }
                X86Instr::Pextrw { dst, src, imm } => {
                    let sv = ctx.read_loc(src.to_loc());
                    let iv = ctx.emit_pure(CorePureOp::Const(W::W8, *imm as u64), vec![]);
                    let res64 = ctx.emit_op(
                        vec![Ty::Int(W::W64)],
                        Op::IsaRaw {
                            id: X86RawId::Pextrw.id(),
                            args: vec![sv, iv],
                        },
                    )[0];
                    ctx.write_loc(dst.to_loc(), res64);
                }
                X86Instr::Pinsrw { dst, src, imm } => {
                    let old = ctx.read_loc(dst.to_loc());
                    let (v16, _) = read_rm(OpSize::W16, *src, next_off, reloc, ctx);
                    let iv = ctx.emit_pure(CorePureOp::Const(W::W8, *imm as u64), vec![]);
                    let res = ctx.emit_op(
                        vec![Ty::V128],
                        Op::IsaRaw {
                            id: X86RawId::Pinsrw.id(),
                            args: vec![old, v16, iv],
                        },
                    )[0];
                    ctx.write_loc(dst.to_loc(), res);
                }
                X86Instr::SseFpBin { op, w, dst, src } => {
                    let a = ctx.read_loc(dst.to_loc());
                    let b = read_xmm_rm_scalar_into_v128(*w, *src, next_off, reloc, ctx);
                    let raw_id = match (w, op) {
                        (SseScalarWidth::F32, SseFpBinOp::Add) => X86RawId::Addss,
                        (SseScalarWidth::F32, SseFpBinOp::Sub) => X86RawId::Subss,
                        (SseScalarWidth::F32, SseFpBinOp::Mul) => X86RawId::Mulss,
                        (SseScalarWidth::F32, SseFpBinOp::Div) => X86RawId::Divss,
                        (SseScalarWidth::F32, SseFpBinOp::Min) => X86RawId::Minss,
                        (SseScalarWidth::F32, SseFpBinOp::Max) => X86RawId::Maxss,
                        (SseScalarWidth::F64, SseFpBinOp::Add) => X86RawId::Addsd,
                        (SseScalarWidth::F64, SseFpBinOp::Sub) => X86RawId::Subsd,
                        (SseScalarWidth::F64, SseFpBinOp::Mul) => X86RawId::Mulsd,
                        (SseScalarWidth::F64, SseFpBinOp::Div) => X86RawId::Divsd,
                        (SseScalarWidth::F64, SseFpBinOp::Min) => X86RawId::Minsd,
                        (SseScalarWidth::F64, SseFpBinOp::Max) => X86RawId::Maxsd,
                    }
                    .id();
                    let res = ctx.emit_op(
                        vec![Ty::V128],
                        Op::IsaRaw {
                            id: raw_id,
                            args: vec![a, b],
                        },
                    )[0];
                    ctx.write_loc(dst.to_loc(), res);
                }
                X86Instr::SseFpSqrt { w, dst, src } => {
                    let a = ctx.read_loc(dst.to_loc());
                    let b = read_xmm_rm_scalar_into_v128(*w, *src, next_off, reloc, ctx);
                    let raw_id = match w {
                        SseScalarWidth::F32 => X86RawId::Sqrtss.id(),
                        SseScalarWidth::F64 => X86RawId::Sqrtsd.id(),
                    };
                    let res = ctx.emit_op(
                        vec![Ty::V128],
                        Op::IsaRaw {
                            id: raw_id,
                            args: vec![a, b],
                        },
                    )[0];
                    ctx.write_loc(dst.to_loc(), res);
                }
                X86Instr::SseFpCmp {
                    ordered,
                    w,
                    lhs,
                    rhs,
                } => {
                    let a = ctx.read_loc(lhs.to_loc());
                    let b = read_xmm_rm_scalar_into_v128(*w, *rhs, next_off, reloc, ctx);
                    let raw_id = match (*ordered, w) {
                        (false, SseScalarWidth::F32) => X86RawId::Ucomiss.id(),
                        (false, SseScalarWidth::F64) => X86RawId::Ucomisd.id(),
                        (true, SseScalarWidth::F32) => X86RawId::Comiss.id(),
                        (true, SseScalarWidth::F64) => X86RawId::Comisd.id(),
                    };
                    let flags = ctx.emit_op(
                        vec![Ty::Bool, Ty::Bool, Ty::Bool],
                        Op::IsaRaw {
                            id: raw_id,
                            args: vec![a, b],
                        },
                    );
                    let fls = ctx.emit_pure(CorePureOp::ConstBool(false), vec![]);
                    ctx.write_loc(X86Loc::Cf, flags[0]);
                    ctx.write_loc(X86Loc::Pf, flags[1]);
                    ctx.write_loc(X86Loc::Zf, flags[2]);
                    ctx.write_loc(X86Loc::Af, fls);
                    ctx.write_loc(X86Loc::Sf, fls);
                    ctx.write_loc(X86Loc::Of, fls);
                }
                X86Instr::SseFpCmpMask { w, dst, src, imm } => {
                    let a = ctx.read_loc(dst.to_loc());
                    let b = read_xmm_rm_scalar_into_v128(*w, *src, next_off, reloc, ctx);
                    let iv = ctx.emit_pure(CorePureOp::Const(W::W8, *imm as u64), vec![]);
                    let raw_id = match w {
                        SseScalarWidth::F32 => X86RawId::Cmpss.id(),
                        SseScalarWidth::F64 => X86RawId::Cmpsd.id(),
                    };
                    let res = ctx.emit_op(
                        vec![Ty::V128],
                        Op::IsaRaw {
                            id: raw_id,
                            args: vec![a, b, iv],
                        },
                    )[0];
                    ctx.write_loc(dst.to_loc(), res);
                }
                X86Instr::Cvtsi2s {
                    w,
                    src_sz,
                    dst,
                    src,
                } => {
                    let old = ctx.read_loc(dst.to_loc());
                    let (sv, _) = read_rm(*src_sz, *src, next_off, reloc, ctx);
                    let raw_id = match (w, src_sz) {
                        (SseScalarWidth::F32, OpSize::Q64) => X86RawId::Cvtsi2ss64.id(),
                        (SseScalarWidth::F32, _) => X86RawId::Cvtsi2ss32.id(),
                        (SseScalarWidth::F64, OpSize::Q64) => X86RawId::Cvtsi2sd64.id(),
                        (SseScalarWidth::F64, _) => X86RawId::Cvtsi2sd32.id(),
                    };
                    let res = ctx.emit_op(
                        vec![Ty::V128],
                        Op::IsaRaw {
                            id: raw_id,
                            args: vec![old, sv],
                        },
                    )[0];
                    ctx.write_loc(dst.to_loc(), res);
                }
                X86Instr::Cvtts2si {
                    w,
                    dst_sz,
                    dst,
                    src,
                } => {
                    let sv = read_xmm_rm_scalar_into_v128(*w, *src, next_off, reloc, ctx);
                    let raw_id = match (w, dst_sz) {
                        (SseScalarWidth::F32, OpSize::Q64) => X86RawId::Cvttss2si64.id(),
                        (SseScalarWidth::F32, _) => X86RawId::Cvttss2si32.id(),
                        (SseScalarWidth::F64, OpSize::Q64) => X86RawId::Cvttsd2si64.id(),
                        (SseScalarWidth::F64, _) => X86RawId::Cvttsd2si32.id(),
                    };
                    let out = ctx.emit_op(
                        vec![Ty::Int(dst_sz.to_w())],
                        Op::IsaRaw {
                            id: raw_id,
                            args: vec![sv],
                        },
                    )[0];
                    write_gpr_sized(*dst, *dst_sz, out, ctx);
                }
                X86Instr::Cvts2si {
                    w,
                    dst_sz,
                    dst,
                    src,
                } => {
                    let sv = read_xmm_rm_scalar_into_v128(*w, *src, next_off, reloc, ctx);
                    let raw_id = match (w, dst_sz) {
                        (SseScalarWidth::F32, OpSize::Q64) => X86RawId::Cvtss2si64.id(),
                        (SseScalarWidth::F32, _) => X86RawId::Cvtss2si32.id(),
                        (SseScalarWidth::F64, OpSize::Q64) => X86RawId::Cvtsd2si64.id(),
                        (SseScalarWidth::F64, _) => X86RawId::Cvtsd2si32.id(),
                    };
                    let out = ctx.emit_op(
                        vec![Ty::Int(dst_sz.to_w())],
                        Op::IsaRaw {
                            id: raw_id,
                            args: vec![sv],
                        },
                    )[0];
                    write_gpr_sized(*dst, *dst_sz, out, ctx);
                }
                X86Instr::Cvtss2sd { dst, src } => {
                    let old = ctx.read_loc(dst.to_loc());
                    let sv = read_xmm_rm32_into_v128(*src, next_off, reloc, ctx);
                    let res = ctx.emit_op(
                        vec![Ty::V128],
                        Op::IsaRaw {
                            id: X86RawId::Cvtss2sd.id(),
                            args: vec![old, sv],
                        },
                    )[0];
                    ctx.write_loc(dst.to_loc(), res);
                }
                X86Instr::Cvtsd2ss { dst, src } => {
                    let old = ctx.read_loc(dst.to_loc());
                    let sv = read_xmm_rm64_into_v128(*src, next_off, reloc, ctx);
                    let res = ctx.emit_op(
                        vec![Ty::V128],
                        Op::IsaRaw {
                            id: X86RawId::Cvtsd2ss.id(),
                            args: vec![old, sv],
                        },
                    )[0];
                    ctx.write_loc(dst.to_loc(), res);
                }
                X86Instr::Stmxcsr { dst } => {
                    let ea = lower_mem_addr(dst, next_off, reloc, false, ctx);
                    let mx = ctx.emit_op(
                        vec![Ty::Int(W::W32)],
                        Op::IsaRaw {
                            id: X86RawId::ReadMxcsr.id(),
                            args: vec![],
                        },
                    )[0];
                    ctx.emit_op(
                        vec![],
                        Op::Store {
                            w: MemW::W32,
                            addr: ea,
                            val: mx,
                        },
                    );
                }
                X86Instr::Ldmxcsr { src } => {
                    let ea = lower_mem_addr(src, next_off, reloc, false, ctx);
                    let mx = ctx.emit_op(
                        vec![Ty::Int(W::W32)],
                        Op::Load {
                            w: MemW::W32,
                            addr: ea,
                        },
                    )[0];
                    let ok = ctx.emit_op(
                        vec![Ty::Bool],
                        Op::IsaRaw {
                            id: X86RawId::ValidateMxcsr.id(),
                            args: vec![mx],
                        },
                    )[0];
                    ctx.emit_assert(ok);
                }
                X86Instr::CryptoIsland { op, dst, src } => {
                    let a = ctx.read_loc(dst.to_loc());
                    let b = read_xmm_rm128(*src, true, next_off, reloc, ctx);
                    let (raw_id, args) = match *op {
                        X86CryptoOp::Aesenc => (X86RawId::Aesenc.id(), vec![a, b]),
                        X86CryptoOp::Aesenclast => (X86RawId::Aesenclast.id(), vec![a, b]),
                        X86CryptoOp::Aesdec => (X86RawId::Aesdec.id(), vec![a, b]),
                        X86CryptoOp::Aesdeclast => (X86RawId::Aesdeclast.id(), vec![a, b]),
                        X86CryptoOp::Pshufb => (X86RawId::Pshufb.id(), vec![a, b]),
                        X86CryptoOp::Sha256msg1 => (X86RawId::Sha256msg1.id(), vec![a, b]),
                        X86CryptoOp::Sha256msg2 => (X86RawId::Sha256msg2.id(), vec![a, b]),
                        X86CryptoOp::Sha256rnds2 => {
                            let wk = ctx.read_loc(X86Loc::Xmm0);
                            (X86RawId::Sha256rnds2.id(), vec![a, b, wk])
                        }
                        X86CryptoOp::Pclmulqdq(imm) => {
                            let iv = ctx.emit_pure(CorePureOp::Const(W::W8, imm as u64), vec![]);
                            (X86RawId::Pclmulqdq.id(), vec![a, b, iv])
                        }
                    };
                    let res = ctx.emit_op(vec![Ty::V128], Op::IsaRaw { id: raw_id, args })[0];
                    ctx.write_loc(dst.to_loc(), res);
                }
                X86Instr::Vzeroupper => {
                    let z = ctx.emit_pure(CorePureOp::Const128(0), vec![]);
                    for loc in X86Loc::ALL_YMM_HIS {
                        ctx.write_loc(loc, z);
                    }
                }
                X86Instr::VexMoveLoad { w, kind, dst, src } => {
                    let aligned = kind.requires_align();
                    match w {
                        VexWidth::W128 => {
                            let lo = read_xmm_rm128(*src, aligned, next_off, reloc, ctx);
                            let z = ctx.emit_pure(CorePureOp::Const128(0), vec![]);
                            ctx.write_loc(dst.to_loc(), lo);
                            ctx.write_loc(dst.to_ymm_hi_loc(), z);
                        }
                        VexWidth::W256 => {
                            let (lo, hi) = read_ymm_rm256(*src, aligned, next_off, reloc, ctx);
                            ctx.write_loc(dst.to_loc(), lo);
                            ctx.write_loc(dst.to_ymm_hi_loc(), hi);
                        }
                    }
                }
                X86Instr::VexMoveStore { w, kind, addr, src } => {
                    let ea = lower_mem_addr(addr, next_off, reloc, false, ctx);
                    match w {
                        VexWidth::W128 => {
                            if kind.requires_align() {
                                emit_align16_assert(ea, ctx);
                            }
                            let lo = ctx.read_loc(src.to_loc());
                            ctx.emit_op(
                                vec![],
                                Op::Store {
                                    w: MemW::W128,
                                    addr: ea,
                                    val: lo,
                                },
                            );
                        }
                        VexWidth::W256 => {
                            if kind.requires_align() {
                                emit_align32_assert(ea, ctx);
                            }
                            let lo = ctx.read_loc(src.to_loc());
                            let hi = ctx.read_loc(src.to_ymm_hi_loc());
                            ctx.emit_op(
                                vec![],
                                Op::Store {
                                    w: MemW::W128,
                                    addr: ea,
                                    val: lo,
                                },
                            );
                            let sixteen = ctx.emit_pure(CorePureOp::Const(W::W64, 16), vec![]);
                            let ea_hi =
                                ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![ea, sixteen]);
                            ctx.emit_op(
                                vec![],
                                Op::Store {
                                    w: MemW::W128,
                                    addr: ea_hi,
                                    val: hi,
                                },
                            );
                        }
                    }
                }
                X86Instr::VexBitwise {
                    w,
                    op,
                    dst,
                    src1,
                    src2,
                } => {
                    let is_zero_idiom = matches!(
                        op,
                        SseBitwiseOp::Pxor | SseBitwiseOp::Xorps | SseBitwiseOp::Xorpd
                    ) && matches!(src2, XmmRm::Xmm(s2) if *src1 == *s2);
                    if is_zero_idiom {
                        let z = ctx.emit_pure(CorePureOp::Const128(0), vec![]);
                        ctx.write_loc(dst.to_loc(), z);
                        ctx.write_loc(dst.to_ymm_hi_loc(), z);
                    } else {
                        let raw_id = sse_bitwise_raw_id(*op);
                        match w {
                            VexWidth::W128 => {
                                let a = ctx.read_loc(src1.to_loc());
                                let b = read_xmm_rm128(*src2, false, next_off, reloc, ctx);
                                let res = ctx.emit_op(
                                    vec![Ty::V128],
                                    Op::IsaRaw {
                                        id: raw_id,
                                        args: vec![a, b],
                                    },
                                )[0];
                                let z = ctx.emit_pure(CorePureOp::Const128(0), vec![]);
                                ctx.write_loc(dst.to_loc(), res);
                                ctx.write_loc(dst.to_ymm_hi_loc(), z);
                            }
                            VexWidth::W256 => {
                                let a_lo = ctx.read_loc(src1.to_loc());
                                let a_hi = ctx.read_loc(src1.to_ymm_hi_loc());
                                let (b_lo, b_hi) =
                                    read_ymm_rm256(*src2, false, next_off, reloc, ctx);
                                let res_lo = ctx.emit_op(
                                    vec![Ty::V128],
                                    Op::IsaRaw {
                                        id: raw_id,
                                        args: vec![a_lo, b_lo],
                                    },
                                )[0];
                                let res_hi = ctx.emit_op(
                                    vec![Ty::V128],
                                    Op::IsaRaw {
                                        id: raw_id,
                                        args: vec![a_hi, b_hi],
                                    },
                                )[0];
                                ctx.write_loc(dst.to_loc(), res_lo);
                                ctx.write_loc(dst.to_ymm_hi_loc(), res_hi);
                            }
                        }
                    }
                }
                X86Instr::VexPackedInt {
                    w,
                    op,
                    dst,
                    src1,
                    src2,
                } => {
                    let raw_id = sse_packed_raw_id(*op);
                    match w {
                        VexWidth::W128 => {
                            let a = ctx.read_loc(src1.to_loc());
                            let b = read_xmm_rm128(*src2, false, next_off, reloc, ctx);
                            let res = ctx.emit_op(
                                vec![Ty::V128],
                                Op::IsaRaw {
                                    id: raw_id,
                                    args: vec![a, b],
                                },
                            )[0];
                            let z = ctx.emit_pure(CorePureOp::Const128(0), vec![]);
                            ctx.write_loc(dst.to_loc(), res);
                            ctx.write_loc(dst.to_ymm_hi_loc(), z);
                        }
                        VexWidth::W256 => {
                            let a_lo = ctx.read_loc(src1.to_loc());
                            let a_hi = ctx.read_loc(src1.to_ymm_hi_loc());
                            let (b_lo, b_hi) = read_ymm_rm256(*src2, false, next_off, reloc, ctx);
                            let res_lo = ctx.emit_op(
                                vec![Ty::V128],
                                Op::IsaRaw {
                                    id: raw_id,
                                    args: vec![a_lo, b_lo],
                                },
                            )[0];
                            let res_hi = ctx.emit_op(
                                vec![Ty::V128],
                                Op::IsaRaw {
                                    id: raw_id,
                                    args: vec![a_hi, b_hi],
                                },
                            )[0];
                            ctx.write_loc(dst.to_loc(), res_lo);
                            ctx.write_loc(dst.to_ymm_hi_loc(), res_hi);
                        }
                    }
                }
                X86Instr::VexShiftImm {
                    w,
                    op,
                    dst,
                    src,
                    imm,
                } => {
                    let raw_id = sse_shift_imm_raw_id(*op);
                    let cnt = ctx.emit_pure(CorePureOp::Const(W::W64, *imm as u64), vec![]);
                    match w {
                        VexWidth::W128 => {
                            let a = ctx.read_loc(src.to_loc());
                            let res = ctx.emit_op(
                                vec![Ty::V128],
                                Op::IsaRaw {
                                    id: raw_id,
                                    args: vec![a, cnt],
                                },
                            )[0];
                            let z = ctx.emit_pure(CorePureOp::Const128(0), vec![]);
                            ctx.write_loc(dst.to_loc(), res);
                            ctx.write_loc(dst.to_ymm_hi_loc(), z);
                        }
                        VexWidth::W256 => {
                            let a_lo = ctx.read_loc(src.to_loc());
                            let a_hi = ctx.read_loc(src.to_ymm_hi_loc());
                            let res_lo = ctx.emit_op(
                                vec![Ty::V128],
                                Op::IsaRaw {
                                    id: raw_id,
                                    args: vec![a_lo, cnt],
                                },
                            )[0];
                            let res_hi = ctx.emit_op(
                                vec![Ty::V128],
                                Op::IsaRaw {
                                    id: raw_id,
                                    args: vec![a_hi, cnt],
                                },
                            )[0];
                            ctx.write_loc(dst.to_loc(), res_lo);
                            ctx.write_loc(dst.to_ymm_hi_loc(), res_hi);
                        }
                    }
                }
                X86Instr::VexBlendImm {
                    w,
                    op,
                    dst,
                    src1,
                    src2,
                    imm,
                } => {
                    let (raw_id, imm_lo, imm_hi) = match op {
                        VexBlendImmOp::Vpblendw => {
                            (X86RawId::Pblendw.id(), *imm as u64, *imm as u64)
                        }
                        VexBlendImmOp::Vpblendd => (
                            X86RawId::Pblendd.id(),
                            (*imm & 0x0F) as u64,
                            ((*imm >> 4) & 0x0F) as u64,
                        ),
                    };
                    match w {
                        VexWidth::W128 => {
                            let a = ctx.read_loc(src1.to_loc());
                            let b = read_xmm_rm128(*src2, false, next_off, reloc, ctx);
                            let iv = ctx.emit_pure(CorePureOp::Const(W::W64, imm_lo), vec![]);
                            let res = ctx.emit_op(
                                vec![Ty::V128],
                                Op::IsaRaw {
                                    id: raw_id,
                                    args: vec![a, b, iv],
                                },
                            )[0];
                            let z = ctx.emit_pure(CorePureOp::Const128(0), vec![]);
                            ctx.write_loc(dst.to_loc(), res);
                            ctx.write_loc(dst.to_ymm_hi_loc(), z);
                        }
                        VexWidth::W256 => {
                            let a_lo = ctx.read_loc(src1.to_loc());
                            let a_hi = ctx.read_loc(src1.to_ymm_hi_loc());
                            let (b_lo, b_hi) = read_ymm_rm256(*src2, false, next_off, reloc, ctx);
                            let iv_lo = ctx.emit_pure(CorePureOp::Const(W::W64, imm_lo), vec![]);
                            let res_lo = ctx.emit_op(
                                vec![Ty::V128],
                                Op::IsaRaw {
                                    id: raw_id,
                                    args: vec![a_lo, b_lo, iv_lo],
                                },
                            )[0];
                            let iv_hi = ctx.emit_pure(CorePureOp::Const(W::W64, imm_hi), vec![]);
                            let res_hi = ctx.emit_op(
                                vec![Ty::V128],
                                Op::IsaRaw {
                                    id: raw_id,
                                    args: vec![a_hi, b_hi, iv_hi],
                                },
                            )[0];
                            ctx.write_loc(dst.to_loc(), res_lo);
                            ctx.write_loc(dst.to_ymm_hi_loc(), res_hi);
                        }
                    }
                }
                X86Instr::VexBroadcast { w, op, dst, src } => {
                    let (raw_id, src_w, mem_w) = match op {
                        VexBroadcastOp::Vpbroadcastb => {
                            (X86RawId::BroadcastB.id(), W::W8, MemW::W8)
                        }
                        VexBroadcastOp::Vpbroadcastw => {
                            (X86RawId::BroadcastW.id(), W::W16, MemW::W16)
                        }
                        VexBroadcastOp::Vpbroadcastd => {
                            (X86RawId::BroadcastD.id(), W::W32, MemW::W32)
                        }
                    };
                    let scalar64 = match *src {
                        XmmRm::Xmm(s) => trunc_v128_to_64(ctx.read_loc(s.to_loc()), ctx),
                        XmmRm::Mem(addr) => {
                            let ea = lower_mem_addr(&addr, next_off, reloc, false, ctx);
                            let loaded = ctx.emit_op(
                                vec![Ty::Int(src_w)],
                                Op::Load { w: mem_w, addr: ea },
                            )[0];
                            zext_to_64(loaded, src_w, ctx)
                        }
                    };
                    let lane = ctx.emit_op(
                        vec![Ty::V128],
                        Op::IsaRaw {
                            id: raw_id,
                            args: vec![scalar64],
                        },
                    )[0];
                    ctx.write_loc(dst.to_loc(), lane);
                    match w {
                        VexWidth::W128 => {
                            let z = ctx.emit_pure(CorePureOp::Const128(0), vec![]);
                            ctx.write_loc(dst.to_ymm_hi_loc(), z);
                        }
                        VexWidth::W256 => {
                            ctx.write_loc(dst.to_ymm_hi_loc(), lane);
                        }
                    }
                }
                X86Instr::VexPerm {
                    op,
                    dst,
                    src1,
                    src2,
                    imm,
                } => {
                    let (b_lo, b_hi) = read_ymm_rm256(*src2, false, next_off, reloc, ctx);
                    let outs = match op {
                        VexPermOp::Vpermd => {
                            let a_lo = ctx.read_loc(src1.to_loc());
                            let a_hi = ctx.read_loc(src1.to_ymm_hi_loc());
                            ctx.emit_op(
                                vec![Ty::V128, Ty::V128],
                                Op::IsaRaw {
                                    id: X86RawId::AvxVpermd.id(),
                                    args: vec![a_lo, a_hi, b_lo, b_hi],
                                },
                            )
                        }
                        VexPermOp::Vpermq => {
                            let iv = ctx.emit_pure(CorePureOp::Const(W::W64, *imm as u64), vec![]);
                            ctx.emit_op(
                                vec![Ty::V128, Ty::V128],
                                Op::IsaRaw {
                                    id: X86RawId::AvxVpermq.id(),
                                    args: vec![b_lo, b_hi, iv],
                                },
                            )
                        }
                    };
                    ctx.write_loc(dst.to_loc(), outs[0]);
                    ctx.write_loc(dst.to_ymm_hi_loc(), outs[1]);
                }
                X86Instr::VexTest { w, dst, src } => {
                    let (a_lo, a_hi, b_lo, b_hi) = match w {
                        VexWidth::W128 => {
                            let al = ctx.read_loc(dst.to_loc());
                            let bl = read_xmm_rm128(*src, false, next_off, reloc, ctx);
                            let z = ctx.emit_pure(CorePureOp::Const128(0), vec![]);
                            (al, z, bl, z)
                        }
                        VexWidth::W256 => {
                            let al = ctx.read_loc(dst.to_loc());
                            let ah = ctx.read_loc(dst.to_ymm_hi_loc());
                            let (bl, bh) = read_ymm_rm256(*src, false, next_off, reloc, ctx);
                            (al, ah, bl, bh)
                        }
                    };
                    let outs = ctx.emit_op(
                        vec![Ty::Bool, Ty::Bool],
                        Op::IsaRaw {
                            id: X86RawId::AvxVptest256.id(),
                            args: vec![a_lo, a_hi, b_lo, b_hi],
                        },
                    );
                    let fls = ctx.emit_pure(CorePureOp::ConstBool(false), vec![]);
                    ctx.write_loc(X86Loc::Zf, outs[0]);
                    ctx.write_loc(X86Loc::Cf, outs[1]);
                    ctx.write_loc(X86Loc::Pf, fls);
                    ctx.write_loc(X86Loc::Af, fls);
                    ctx.write_loc(X86Loc::Sf, fls);
                    ctx.write_loc(X86Loc::Of, fls);
                }
                X86Instr::Syscall => {
                    let nr = ctx.read_loc(X86Loc::Rax);
                    let args: Vec<VarId> = LINUX_SYSCALL_ARGS
                        .iter()
                        .map(|&loc| ctx.read_loc(loc))
                        .collect();
                    let res = ctx.emit_op(vec![Ty::Int(W::W64)], Op::Syscall { nr, args })[0];
                    ctx.write_loc(X86Loc::Rax, res);
                    // Explicit Linux x86-64 `syscall` clobbers: `rcx` (saved RIP) and `r11` (saved RFLAGS).
                    ctx.kill_loc(X86Loc::Rcx);
                    ctx.kill_loc(X86Loc::R11);
                }
                X86Instr::Cld => {
                    let fls = ctx.emit_pure(CorePureOp::ConstBool(false), vec![]);
                    ctx.write_loc(X86Loc::Df, fls);
                }
                X86Instr::Std => {
                    let tru = ctx.emit_pure(CorePureOp::ConstBool(true), vec![]);
                    ctx.write_loc(X86Loc::Df, tru);
                }
                X86Instr::Nop => {}
                X86Instr::Trap => {
                    return Ok(Term::Unreachable);
                }
            }
        }

        if let Some(&next) = blk.succs.first() {
            let args = ctx.edge_args(next);
            Ok(Term::Br { target: next, args })
        } else if blk.is_exit && !blk.is_cold {
            let vals = entry_cc
                .ret_locs
                .iter()
                .map(|&l| ctx.read_loc(l))
                .collect();
            Ok(Term::Ret { vals })
        } else {
            Ok(Term::Unreachable)
        }
    }

    fn compute_allocas(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
    ) -> Vec<AllocaSlot> {
        let plan = analyze_x86_frame_states(cfg, entry_cc);
        plan.alloca_regions
            .iter()
            .map(|r| AllocaSlot {
                id: r.slot,
                size: r.size,
                align: r.align,
                name: Some(format!("stack_{}", r.slot)),
            })
            .collect()
    }

    fn compute_block_frame_hints(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
    ) -> Vec<BlockCert1Hint> {
        let plan = analyze_x86_frame_states(cfg, entry_cc);
        let spills: Vec<SpillSlotDesc> = plan
            .alloca_regions
            .iter()
            .filter(|r| r.size > 0)
            .map(|r| SpillSlotDesc {
                slot: r.slot,
                offset_from_entry_sp: r.offset_from_entry_sp,
                size: r.size,
            })
            .collect();
        cfg.blocks
            .iter()
            .enumerate()
            .map(|(i, blk)| {
                let dead = blk.is_cold && blk.insns.is_empty();
                let st = plan.block_entry_states.get(i).and_then(|s| s.as_ref());
                match st {
                    Some(fs) => {
                        let saved_spills = entry_cc
                            .preserved_locs
                            .iter()
                            .filter(|&&l| l != X86Loc::Rsp)
                            .filter_map(|&l| fs.saved_spills.get(&l).map(|&off| (l.lean_name(), off)))
                            .collect();
                        let occupied: BTreeSet<i64> = fs.saved_spills.values().copied().collect();
                        let free_slots: Vec<i64> = plan
                            .init_free_slots
                            .iter()
                            .copied()
                            .filter(|off| !occupied.contains(off))
                            .collect();
                        BlockCert1Hint {
                            entry_locs: Vec::new(),
                            sp_offset: fs.sp_offset,
                            saved_spills,
                            ret_spilled: Some(0),
                            spills: spills.clone(),
                            free_slots,
                            dead,
                            ..BlockCert1Hint::default()
                        }
                    }
                    None => BlockCert1Hint {
                        ret_spilled: Some(0),
                        dead,
                        ..BlockCert1Hint::default()
                    },
                }
            })
            .collect()
    }

    fn compute_frame_layout(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
    ) -> (u64, Vec<FrameChunkSpec>) {
        let plan = analyze_x86_frame_states(cfg, entry_cc);
        (plan.frame_size, plan.frame_chunks)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct X86FrameState {
    sp_offset: i64,
    fp_offset: Option<i64>,
    saved_spills: BTreeMap<X86Loc, i64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct X86AllocaRegion {
    slot: AllocaId,
    offset_from_entry_sp: i64,
    size: u64,
    align: u64,
}

#[derive(Debug, Default)]
struct X86FramePlan {
    all_uniform: bool,
    min_sp_offset: i64,
    frame_size: u64,
    frame_chunks: Vec<FrameChunkSpec>,
    alloca_regions: Vec<X86AllocaRegion>,
    init_free_slots: Vec<i64>,
    block_entry_states: Vec<Option<X86FrameState>>,
}

fn stack_rel_ea(addr: &MemAddr, state: &X86FrameState) -> Option<i64> {
    if addr.rip_rel || addr.seg != SegReg::None || addr.index.is_some() || addr.addr32 {
        return None;
    }
    match addr.base {
        Some(Reg64::Rsp) => state.sp_offset.checked_add(addr.disp),
        Some(Reg64::Rbp) => state.fp_offset?.checked_add(addr.disp),
        _ => None,
    }
}

fn record_rm_stack_use(
    rm: RmOperand,
    bytes: i64,
    state: &X86FrameState,
    intervals: &mut Vec<(i64, i64)>,
) {
    if let RmOperand::Mem(addr) = rm
        && let Some(ea) = stack_rel_ea(&addr, state)
        && let Some(ea_end) = ea.checked_add(bytes)
    {
        intervals.push((ea, ea_end));
    }
}

fn record_op_stack_use(
    op: Operand,
    bytes: i64,
    state: &X86FrameState,
    intervals: &mut Vec<(i64, i64)>,
) {
    if let Operand::Rm(rm) = op {
        record_rm_stack_use(rm, bytes, state, intervals);
    }
}

fn record_xmm_rm_stack_use(
    rm: XmmRm,
    bytes: i64,
    state: &X86FrameState,
    intervals: &mut Vec<(i64, i64)>,
) {
    if let XmmRm::Mem(addr) = rm
        && let Some(ea) = stack_rel_ea(&addr, state)
        && let Some(ea_end) = ea.checked_add(bytes)
    {
        intervals.push((ea, ea_end));
    }
}

fn analyze_x86_frame_states(
    cfg: &MachCfg<DecodedX86Insn, X86Loc>,
    entry_cc: &CallConv<X86Loc>,
) -> X86FramePlan {
    let n = cfg.blocks.len();
    let mut plan = X86FramePlan {
        all_uniform: true,
        min_sp_offset: 0,
        block_entry_states: vec![None; n],
        ..X86FramePlan::default()
    };
    if n == 0 {
        return plan;
    }

    let preserved_non_sp: BTreeSet<X86Loc> = entry_cc
        .preserved_locs
        .iter()
        .copied()
        .filter(|&l| l != X86Loc::Rsp)
        .collect();
    let id_to_idx: BTreeMap<BlockId, usize> = cfg
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let Some(&entry_idx) = id_to_idx.get(&cfg.entry) else {
        return plan;
    };

    let init_state = X86FrameState {
        sp_offset: 0,
        fp_offset: None,
        saved_spills: BTreeMap::new(),
    };
    plan.block_entry_states[entry_idx] = Some(init_state);

    let mut all_saved_slot_offs: BTreeSet<i64> = BTreeSet::new();
    let mut sp_rel_mem_intervals: Vec<(i64, i64)> = Vec::new();
    let mut sp_rel_addr_eas: Vec<i64> = Vec::new();

    let mut work: VecDeque<usize> = VecDeque::from([entry_idx]);
    while let Some(bi) = work.pop_front() {
        let Some(mut state) = plan.block_entry_states[bi].clone() else {
            continue;
        };
        let blk = &cfg.blocks[bi];

        for ins in &blk.insns {
            match &ins.instr {
                X86Instr::Push { sz, src } => {
                    record_op_stack_use(*src, sz.bytes() as i64, &state, &mut sp_rel_mem_intervals);
                    let bytes = sz.bytes() as i64;
                    state.sp_offset = state.sp_offset.wrapping_sub(bytes);
                    plan.min_sp_offset = plan.min_sp_offset.min(state.sp_offset);
                    if *sz == OpSize::Q64
                        && let Operand::Rm(RmOperand::Reg64(r)) = *src
                        && preserved_non_sp.contains(&r.to_loc())
                        && !state.saved_spills.contains_key(&r.to_loc())
                        && state.sp_offset < 0
                        && state.sp_offset.saturating_add(8) <= 0
                    {
                        state.saved_spills.insert(r.to_loc(), state.sp_offset);
                        all_saved_slot_offs.insert(state.sp_offset);
                    } else if let Some(end) = state.sp_offset.checked_add(bytes) {
                        sp_rel_mem_intervals.push((state.sp_offset, end));
                    }
                }
                X86Instr::Pop { sz, dst } => {
                    let bytes = sz.bytes() as i64;
                    let mut restored_saved = false;
                    if *sz == OpSize::Q64
                        && let RmOperand::Reg64(r) = *dst
                        && state.saved_spills.get(&r.to_loc()) == Some(&state.sp_offset)
                    {
                        state.saved_spills.remove(&r.to_loc());
                        if r == Reg64::Rbp {
                            state.fp_offset = None;
                        }
                        restored_saved = true;
                    }
                    if !restored_saved && let Some(end) = state.sp_offset.checked_add(bytes) {
                        sp_rel_mem_intervals.push((state.sp_offset, end));
                    }
                    state.sp_offset = state.sp_offset.wrapping_add(bytes);
                    if let RmOperand::Reg64(Reg64::Rbp) = *dst {
                        state.fp_offset = None;
                    }
                    // Post-increment order for `pop [rsp + disp]`.
                    record_rm_stack_use(*dst, bytes, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::Mov { sz, dst, src } => {
                    if *sz == OpSize::Q64
                        && *dst == RmOperand::Reg64(Reg64::Rbp)
                        && *src == Operand::Rm(RmOperand::Reg64(Reg64::Rsp))
                    {
                        state.fp_offset = Some(state.sp_offset);
                    } else if *sz == OpSize::Q64
                        && *dst == RmOperand::Reg64(Reg64::Rsp)
                        && *src == Operand::Rm(RmOperand::Reg64(Reg64::Rbp))
                    {
                        if let Some(fp) = state.fp_offset {
                            state.sp_offset = fp;
                        }
                    } else if *sz == OpSize::Q64
                        && let RmOperand::Mem(addr) = *dst
                        && let Operand::Rm(RmOperand::Reg64(r)) = *src
                        && let Some(ea) = stack_rel_ea(&addr, &state)
                    {
                        if preserved_non_sp.contains(&r.to_loc())
                            && !state.saved_spills.contains_key(&r.to_loc())
                            && ea < 0
                            && ea.saturating_add(8) <= 0
                        {
                            state.saved_spills.insert(r.to_loc(), ea);
                            all_saved_slot_offs.insert(ea);
                        } else if let Some(end) = ea.checked_add(8) {
                            sp_rel_mem_intervals.push((ea, end));
                        }
                    } else if *sz == OpSize::Q64
                        && let RmOperand::Reg64(r) = *dst
                        && let Operand::Rm(RmOperand::Mem(addr)) = *src
                        && let Some(ea) = stack_rel_ea(&addr, &state)
                    {
                        if state.saved_spills.get(&r.to_loc()) == Some(&ea) {
                            state.saved_spills.remove(&r.to_loc());
                        } else if let Some(end) = ea.checked_add(8) {
                            sp_rel_mem_intervals.push((ea, end));
                        }
                        if r == Reg64::Rbp {
                            state.fp_offset = None;
                        }
                    } else {
                        let bytes = sz.bytes() as i64;
                        record_rm_stack_use(*dst, bytes, &state, &mut sp_rel_mem_intervals);
                        record_op_stack_use(*src, bytes, &state, &mut sp_rel_mem_intervals);
                        if matches!(dst, RmOperand::Reg64(Reg64::Rbp)) {
                            state.fp_offset = None;
                        }
                    }
                }
                X86Instr::Alu { op, sz, dst, src } => {
                    if *sz == OpSize::Q64
                        && *dst == RmOperand::Reg64(Reg64::Rsp)
                        && let Operand::Imm(imm) = *src
                    {
                        match op {
                            AluOp::Sub => {
                                state.sp_offset = state.sp_offset.wrapping_sub(imm as i64);
                                plan.min_sp_offset = plan.min_sp_offset.min(state.sp_offset);
                            }
                            AluOp::Add => {
                                state.sp_offset = state.sp_offset.wrapping_add(imm as i64);
                            }
                            _ => {}
                        }
                    } else {
                        let bytes = sz.bytes() as i64;
                        record_rm_stack_use(*dst, bytes, &state, &mut sp_rel_mem_intervals);
                        record_op_stack_use(*src, bytes, &state, &mut sp_rel_mem_intervals);
                        if *op != AluOp::Cmp && matches!(dst, RmOperand::Reg64(Reg64::Rbp)) {
                            state.fp_offset = None;
                        }
                    }
                }
                X86Instr::Lea { sz, dst, addr } => {
                    if *sz == OpSize::Q64
                        && *dst == Reg64::Rsp
                        && let Some(ea) = stack_rel_ea(addr, &state)
                    {
                        state.sp_offset = ea;
                        plan.min_sp_offset = plan.min_sp_offset.min(state.sp_offset);
                    } else {
                        if let Some(ea) = stack_rel_ea(addr, &state) {
                            sp_rel_addr_eas.push(ea);
                        }
                        if *dst == Reg64::Rbp {
                            state.fp_offset = None;
                        }
                    }
                }
                X86Instr::Test { sz, lhs, rhs } => {
                    let bytes = sz.bytes() as i64;
                    record_rm_stack_use(*lhs, bytes, &state, &mut sp_rel_mem_intervals);
                    record_op_stack_use(*rhs, bytes, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::Movzx {
                    src_sz, dst, src, ..
                }
                | X86Instr::Movsx {
                    src_sz, dst, src, ..
                } => {
                    record_rm_stack_use(*src, src_sz.bytes() as i64, &state, &mut sp_rel_mem_intervals);
                    if *dst == Reg64::Rbp {
                        state.fp_offset = None;
                    }
                }
                X86Instr::Unary { sz, dst, .. } | X86Instr::Shift { sz, dst, .. } => {
                    record_rm_stack_use(*dst, sz.bytes() as i64, &state, &mut sp_rel_mem_intervals);
                    if matches!(dst, RmOperand::Reg64(Reg64::Rbp)) {
                        state.fp_offset = None;
                    }
                }
                X86Instr::Imul2 { sz, dst, src }
                | X86Instr::Imul3 { sz, dst, src, .. }
                | X86Instr::Bsf { sz, dst, src }
                | X86Instr::Bsr { sz, dst, src }
                | X86Instr::Tzcnt { sz, dst, src }
                | X86Instr::Lzcnt { sz, dst, src }
                | X86Instr::Popcnt { sz, dst, src }
                | X86Instr::Cmovcc { sz, dst, src, .. } => {
                    record_rm_stack_use(*src, sz.bytes() as i64, &state, &mut sp_rel_mem_intervals);
                    if *dst == Reg64::Rbp {
                        state.fp_offset = None;
                    }
                }
                X86Instr::MulDiv { sz, src, .. } => {
                    record_rm_stack_use(*src, sz.bytes() as i64, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::Setcc { dst, .. } => {
                    record_rm_stack_use(*dst, 1, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::CallInd { target } | X86Instr::JmpInd { target } => {
                    record_rm_stack_use(*target, 8, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::SseMove128 { dst, src, .. } => {
                    record_xmm_rm_stack_use(*dst, 16, &state, &mut sp_rel_mem_intervals);
                    record_xmm_rm_stack_use(*src, 16, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::Movss { dst, src } => {
                    record_xmm_rm_stack_use(*dst, 4, &state, &mut sp_rel_mem_intervals);
                    record_xmm_rm_stack_use(*src, 4, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::Movsd { dst, src } | X86Instr::MovqXmm { dst, src } => {
                    record_xmm_rm_stack_use(*dst, 8, &state, &mut sp_rel_mem_intervals);
                    record_xmm_rm_stack_use(*src, 8, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::MovdToXmm { src, .. } => {
                    record_rm_stack_use(*src, 4, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::MovdFromXmm { dst, .. } => {
                    record_rm_stack_use(*dst, 4, &state, &mut sp_rel_mem_intervals);
                    if matches!(dst, RmOperand::Reg64(Reg64::Rbp)) {
                        state.fp_offset = None;
                    }
                }
                X86Instr::MovqToXmm { src, .. } => {
                    record_rm_stack_use(*src, 8, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::MovqFromXmm { dst, .. } => {
                    record_rm_stack_use(*dst, 8, &state, &mut sp_rel_mem_intervals);
                    if matches!(dst, RmOperand::Reg64(Reg64::Rbp)) {
                        state.fp_offset = None;
                    }
                }
                X86Instr::SseBitwise { src, .. }
                | X86Instr::SsePackedInt { src, .. }
                | X86Instr::SseShuffle { src, .. }
                | X86Instr::SseShiftReg { src, .. }
                | X86Instr::CryptoIsland { src, .. } => {
                    record_xmm_rm_stack_use(*src, 16, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::VexMoveLoad { w, src, .. }
                | X86Instr::VexTest { w, src, .. } => {
                    let bytes = if *w == VexWidth::W256 { 32 } else { 16 };
                    record_xmm_rm_stack_use(*src, bytes, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::VexMoveStore { w, addr, .. } => {
                    let bytes = if *w == VexWidth::W256 { 32 } else { 16 };
                    record_xmm_rm_stack_use(
                        XmmRm::Mem(*addr),
                        bytes,
                        &state,
                        &mut sp_rel_mem_intervals,
                    );
                }
                X86Instr::VexBitwise { w, src2, .. }
                | X86Instr::VexPackedInt { w, src2, .. }
                | X86Instr::VexBlendImm { w, src2, .. } => {
                    let bytes = if *w == VexWidth::W256 { 32 } else { 16 };
                    record_xmm_rm_stack_use(*src2, bytes, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::VexBroadcast { op, src, .. } => {
                    let bytes = match op {
                        VexBroadcastOp::Vpbroadcastb => 1,
                        VexBroadcastOp::Vpbroadcastw => 2,
                        VexBroadcastOp::Vpbroadcastd => 4,
                    };
                    record_xmm_rm_stack_use(*src, bytes, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::VexPerm { src2, .. } => {
                    record_xmm_rm_stack_use(*src2, 32, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::Pinsrw { src, .. } => {
                    record_rm_stack_use(*src, 2, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::SseFpBin { w, src, .. }
                | X86Instr::SseFpSqrt { w, src, .. }
                | X86Instr::SseFpCmpMask { w, src, .. } => {
                    record_xmm_rm_stack_use(*src, w.bytes() as i64, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::SseFpCmp { w, rhs, .. } => {
                    record_xmm_rm_stack_use(*rhs, w.bytes() as i64, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::Cvtsi2s { src_sz, src, .. } => {
                    record_rm_stack_use(*src, src_sz.bytes() as i64, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::Cvtts2si { w, dst, src, .. } | X86Instr::Cvts2si { w, dst, src, .. } => {
                    record_xmm_rm_stack_use(*src, w.bytes() as i64, &state, &mut sp_rel_mem_intervals);
                    if *dst == Reg64::Rbp {
                        state.fp_offset = None;
                    }
                }
                X86Instr::Cvtss2sd { src, .. } => {
                    record_xmm_rm_stack_use(*src, 4, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::Cvtsd2ss { src, .. } => {
                    record_xmm_rm_stack_use(*src, 8, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::Stmxcsr { dst } => {
                    record_rm_stack_use(RmOperand::Mem(*dst), 4, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::Ldmxcsr { src } => {
                    record_rm_stack_use(RmOperand::Mem(*src), 4, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::Shld { sz, dst, .. }
                | X86Instr::Shrd { sz, dst, .. }
                | X86Instr::BitTest { sz, dst, .. } => {
                    record_rm_stack_use(*dst, sz.bytes() as i64, &state, &mut sp_rel_mem_intervals);
                    if matches!(dst, RmOperand::Reg64(Reg64::Rbp)) {
                        state.fp_offset = None;
                    }
                }
                X86Instr::Xchg { sz, dst, src }
                | X86Instr::Cmpxchg { sz, dst, src, .. }
                | X86Instr::Xadd { sz, dst, src, .. } => {
                    let bytes = sz.bytes() as i64;
                    record_rm_stack_use(*dst, bytes, &state, &mut sp_rel_mem_intervals);
                    record_rm_stack_use(*src, bytes, &state, &mut sp_rel_mem_intervals);
                    if matches!(dst, RmOperand::Reg64(Reg64::Rbp))
                        || matches!(src, RmOperand::Reg64(Reg64::Rbp))
                    {
                        state.fp_offset = None;
                    }
                }
                X86Instr::XchgMem { sz, addr, reg } => {
                    record_rm_stack_use(
                        RmOperand::Mem(*addr),
                        sz.bytes() as i64,
                        &state,
                        &mut sp_rel_mem_intervals,
                    );
                    if matches!(reg, RmOperand::Reg64(Reg64::Rbp)) {
                        state.fp_offset = None;
                    }
                }
                X86Instr::LockAlu { sz, addr, src, .. } => {
                    let bytes = sz.bytes() as i64;
                    record_rm_stack_use(
                        RmOperand::Mem(*addr),
                        bytes,
                        &state,
                        &mut sp_rel_mem_intervals,
                    );
                    record_op_stack_use(*src, bytes, &state, &mut sp_rel_mem_intervals);
                }
                X86Instr::LockIncDec { sz, addr, .. } => {
                    record_rm_stack_use(
                        RmOperand::Mem(*addr),
                        sz.bytes() as i64,
                        &state,
                        &mut sp_rel_mem_intervals,
                    );
                }
                X86Instr::Pmovmskb { dst, .. } | X86Instr::Pextrw { dst, .. }
                    if *dst == Reg64::Rbp =>
                {
                    state.fp_offset = None;
                }
                X86Instr::Movabs { dst, .. } | X86Instr::Bswap { dst, .. }
                    if *dst == Reg64::Rbp =>
                {
                    state.fp_offset = None;
                }
                _ => {}
            }
        }

        for &succ_id in &blk.succs {
            if let Some(&succ_idx) = id_to_idx.get(&succ_id) {
                match &plan.block_entry_states[succ_idx] {
                    None => {
                        plan.block_entry_states[succ_idx] = Some(state.clone());
                        work.push_back(succ_idx);
                    }
                    Some(prev) => {
                        if prev != &state {
                            plan.all_uniform = false;
                        }
                    }
                }
            }
        }
    }

    let align_for = |off: i64| -> u64 {
        if off.rem_euclid(16) == 0 {
            16
        } else if off.rem_euclid(8) == 0 {
            8
        } else {
            1
        }
    };

    if plan.all_uniform && plan.min_sp_offset < 0 {
        let lo_bound = plan.min_sp_offset;
        plan.frame_size = (-lo_bound) as u64;
        let saved_slots: Vec<i64> = all_saved_slot_offs
            .iter()
            .copied()
            .filter(|&s| s >= lo_bound && s.saturating_add(8) <= 0)
            .collect();
        plan.init_free_slots = saved_slots.clone();

        let gap_is_used = |g_lo: i64, g_hi: i64| -> bool {
            sp_rel_mem_intervals
                .iter()
                .any(|&(ea, ea_end)| ea < g_hi && g_lo < ea_end)
                || sp_rel_addr_eas.iter().any(|&ea| g_lo <= ea && ea < g_hi)
        };

        let mut cursor = lo_bound;
        let emit_gap = |plan: &mut X86FramePlan, g_lo: i64, g_hi: i64| {
            let size = (g_hi - g_lo) as u64;
            if !gap_is_used(g_lo, g_hi) {
                plan.frame_chunks.push(FrameChunkSpec::Pad(size));
            } else {
                let slot = plan.alloca_regions.len() as AllocaId;
                plan.alloca_regions.push(X86AllocaRegion {
                    slot,
                    offset_from_entry_sp: g_lo,
                    size,
                    align: align_for(g_lo),
                });
                plan.frame_chunks
                    .push(FrameChunkSpec::LocalAlloca { slot, size });
            }
        };

        for s in saved_slots {
            if s > cursor {
                emit_gap(&mut plan, cursor, s);
            }
            if s >= cursor {
                plan.frame_chunks.push(FrameChunkSpec::Saved);
                cursor = s + 8;
            }
        }
        if cursor < 0 {
            emit_gap(&mut plan, cursor, 0);
        }
    } else if cfg.prologue.total_frame_size > 0 {
        plan.frame_size = cfg.prologue.total_frame_size;
        let lo_bound = -(cfg.prologue.total_frame_size as i64);
        let saved_slots: BTreeSet<i64> = cfg
            .prologue
            .saved_locs
            .iter()
            .filter(|(l, _)| preserved_non_sp.contains(l))
            .map(|&(_, off)| off)
            .filter(|&s| s >= lo_bound && s.saturating_add(8) <= 0)
            .collect();
        plan.init_free_slots = saved_slots.iter().copied().collect();
        let mut cursor = lo_bound;
        for s in saved_slots {
            if s > cursor {
                let size = (s - cursor) as u64;
                plan.frame_chunks.push(FrameChunkSpec::Pad(size));
            }
            if s >= cursor {
                plan.frame_chunks.push(FrameChunkSpec::Saved);
                cursor = s + 8;
            }
        }
        if cursor < 0 {
            let size = (-cursor) as u64;
            plan.frame_chunks.push(FrameChunkSpec::Pad(size));
        }
    }

    plan
}
