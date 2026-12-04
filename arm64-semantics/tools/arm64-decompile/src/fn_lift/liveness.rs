// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Forward symbolic dataflow fixpoint, backward unified-`Loc` liveness analysis, and
//! `FnBlockInHint` synthesis (`compute_fn_hints`).

use super::abs_state::{AbsState, AbsVal};
use super::mach_cfg::build_succs;
use super::{
    CalleeReg, FnBlockInHint, FnHints, FnMachCfg, FrameLayout, FrameRegion, Loc, RelocExpect,
    SymVal,
};
use crate::cfg::IrTy;
use crate::decode::{Instr, Reg};
use anyhow::{Result, bail};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Compute CFG-wide `(bfs_dist, bfs_visit_order)` from `start_bid`, independent of physical registers.
fn compute_block_bfs_ranks(succs: &[Vec<usize>], start_bid: usize) -> Vec<Option<(usize, usize)>> {
    let n = succs.len();
    let mut ranks: Vec<Option<(usize, usize)>> = vec![None; n];
    let mut queue = VecDeque::new();
    ranks[start_bid] = Some((0, 0));
    queue.push_back((start_bid, 0usize));
    let mut next_visit = 1usize;
    while let Some((u, dist)) = queue.pop_front() {
        for &s in &succs[u] {
            if ranks[s].is_none() {
                ranks[s] = Some((dist + 1, next_visit));
                next_visit += 1;
                queue.push_back((s, dist + 1));
            }
        }
    }
    ranks
}

/// Canonical CFG-order first-use key for a live-in SSA `loc` entering `start_bid`.
/// Completely independent of physical register numbers whenever two live values have distinct
/// earliest use positions along def-free paths from `start_bid`.
fn canonical_ssa_loc_key(
    start_bid: usize,
    loc: Loc,
    succs: &[Vec<usize>],
    bfs_ranks: &[Option<(usize, usize)>],
    first_use: &[BTreeMap<Loc, (usize, usize)>],
    blk_def: &[BTreeSet<Loc>],
    live_in: &[BTreeSet<Loc>],
) -> (u8, usize, usize, usize, usize, Loc) {
    let n = succs.len();
    let mut best: Option<(usize, usize, usize, usize)> = None;
    let mut visited = vec![false; n];
    let mut stack = vec![start_bid];
    visited[start_bid] = true;

    while let Some(u) = stack.pop() {
        if let Some(&(inst_idx, slot_idx)) = first_use[u].get(&loc) {
            if let Some((dist, visit)) = bfs_ranks[u] {
                let cand = (dist, visit, inst_idx, slot_idx);
                best = Some(match best {
                    Some(cur) => cur.min(cand),
                    None => cand,
                });
            }
        }
        if !blk_def[u].contains(&loc) {
            for &s in &succs[u] {
                if !visited[s] && live_in[s].contains(&loc) {
                    visited[s] = true;
                    stack.push(s);
                }
            }
        }
    }

    match best {
        Some((dist, visit, inst_idx, slot_idx)) => (0, dist, visit, inst_idx, slot_idx, loc),
        None => (1, usize::MAX, usize::MAX, usize::MAX, usize::MAX, loc),
    }
}

/// Promote conditionally-undefined private slots (and any non-callee-spill `stp`/`ldp` pair
/// partners) to escaped `Alloca` regions so path-sensitive stack locals use `LowIR` memory ops
/// instead of requiring unconditionally-initialized private slots at CFG joins.
fn promote_maybe_def_slots(
    cfg: &FnMachCfg,
    layout: &FrameLayout,
    abs_in: &[Option<AbsState>],
    maybe_def_slots: &BTreeSet<usize>,
) -> Option<FrameLayout> {
    if maybe_def_slots.is_empty() {
        return None;
    }
    let num_slots = layout.num_slots();
    let mut callee_slots = vec![false; num_slots];
    let mut pair_edges: Vec<(usize, usize)> = Vec::new();
    for (bid, blk) in cfg.blocks.iter().enumerate() {
        let Some(mut st) = abs_in[bid].clone() else {
            continue;
        };
        for (s, av) in st.slots.iter().enumerate() {
            if matches!(
                av,
                AbsVal::Sym(SymVal::SavedCallee(_) | SymVal::SavedD(_))
            ) {
                callee_slots[s] = true;
            }
        }
        for mi in &blk.insts {
            if matches!(mi.reloc, RelocExpect::None) {
                match mi.inst {
                    Instr::Stp {
                        w: crate::decode::RegWidth::W64,
                        addr: crate::decode::AddrMode::Offset(rn, imm),
                        ..
                    }
                    | Instr::Ldp {
                        w: crate::decode::RegWidth::W64,
                        signed: false,
                        addr: crate::decode::AddrMode::Offset(rn, imm),
                        ..
                    } => {
                        if let Some((s1, s2)) = st.resolve_direct_slot_pair(layout, rn, imm) {
                            pair_edges.push((s1, s2));
                        }
                    }
                    Instr::Stp {
                        w: crate::decode::RegWidth::W64,
                        addr: crate::decode::AddrMode::PreIndex(Reg::Sp, imm),
                        ..
                    } => {
                        let mut st_tmp = st.clone();
                        st_tmp.sp_off += imm as i64;
                        if let Some((s1, s2)) = st_tmp.resolve_direct_slot_pair(layout, Reg::Sp, 0)
                        {
                            pair_edges.push((s1, s2));
                        }
                    }
                    Instr::Ldp {
                        w: crate::decode::RegWidth::W64,
                        signed: false,
                        addr: crate::decode::AddrMode::PostIndex(Reg::Sp, _),
                        ..
                    } => {
                        if let Some((s1, s2)) = st.resolve_direct_slot_pair(layout, Reg::Sp, 0) {
                            pair_edges.push((s1, s2));
                        }
                    }
                    _ => {}
                }
            }
            if st.step_inst(layout, mi).is_err() {
                break;
            }
            for (s, av) in st.slots.iter().enumerate() {
                if matches!(
                    av,
                    AbsVal::Sym(SymVal::SavedCallee(_) | SymVal::SavedD(_))
                ) {
                    callee_slots[s] = true;
                }
            }
        }
    }

    let mut promote = maybe_def_slots.clone();
    loop {
        let before = promote.len();
        for &(s1, s2) in &pair_edges {
            if promote.contains(&s1) {
                promote.insert(s2);
            }
            if promote.contains(&s2) {
                promote.insert(s1);
            }
        }
        if promote.len() == before {
            break;
        }
    }
    if promote.iter().any(|&s| s >= num_slots || callee_slots[s]) {
        return None;
    }

    // Rewrite promoted `Slot` regions into `Alloca` regions, coalesce adjacent `Alloca`s so
    // promoted 16-byte pairs remain inside one `Alloca`, and renumber IDs sequentially.
    let mut raw: Vec<FrameRegion> = Vec::with_capacity(layout.regions.len());
    for reg in &layout.regions {
        match reg {
            &FrameRegion::Slot { id, off, width } if promote.contains(&id) => {
                if let Some(FrameRegion::Alloca {
                    off: prev_off,
                    sz: prev_sz,
                    ..
                }) = raw.last_mut()
                {
                    if *prev_off + *prev_sz == off {
                        *prev_sz += width;
                        continue;
                    }
                }
                raw.push(FrameRegion::Alloca {
                    id: 0,
                    off,
                    sz: width,
                });
            }
            &FrameRegion::Alloca { off, sz, .. } => {
                if let Some(FrameRegion::Alloca {
                    off: prev_off,
                    sz: prev_sz,
                    ..
                }) = raw.last_mut()
                {
                    if *prev_off + *prev_sz == off {
                        *prev_sz += sz;
                        continue;
                    }
                }
                raw.push(FrameRegion::Alloca { id: 0, off, sz });
            }
            other => raw.push(other.clone()),
        }
    }
    let mut next_alloca = 0usize;
    let mut next_slot = 0usize;
    for reg in &mut raw {
        match reg {
            FrameRegion::Alloca { id, .. } => {
                *id = next_alloca;
                next_alloca += 1;
            }
            FrameRegion::Slot { id, .. } => {
                *id = next_slot;
                next_slot += 1;
            }
            FrameRegion::Pad { .. } => {}
        }
    }
    Some(FrameLayout {
        frame_size: layout.frame_size,
        max_callee_stack: layout.max_callee_stack,
        regions: raw,
    })
}

fn is_call_reloc(reloc: &RelocExpect) -> bool {
    matches!(
        reloc,
        RelocExpect::Call26 { .. }
            | RelocExpect::Call26Sret { .. }
            | RelocExpect::Blr { .. }
            | RelocExpect::SelfCall { .. }
    )
}

fn apply_preserve_d_masks(cfg: &mut FnMachCfg, masks: &[(usize, usize, u8)]) {
    for blk in &mut cfg.blocks {
        for mi in &mut blk.insts {
            match &mut mi.reloc {
                RelocExpect::Call26 {
                    preserve_d_mask, ..
                }
                | RelocExpect::Call26Sret {
                    preserve_d_mask, ..
                }
                | RelocExpect::Blr {
                    preserve_d_mask, ..
                }
                | RelocExpect::SelfCall {
                    preserve_d_mask, ..
                } => *preserve_d_mask = 0,
                _ => {}
            }
        }
    }
    for &(bid, inst_idx, mask) in masks {
        match &mut cfg.blocks[bid].insts[inst_idx].reloc {
            RelocExpect::Call26 {
                preserve_d_mask, ..
            }
            | RelocExpect::Call26Sret {
                preserve_d_mask, ..
            }
            | RelocExpect::Blr {
                preserve_d_mask, ..
            }
            | RelocExpect::SelfCall {
                preserve_d_mask, ..
            } => *preserve_d_mask = mask,
            _ => {}
        }
    }
}

/// Compute `FnHints` via forward symbolic dataflow + backward unified-`Loc` liveness.
/// Automatically promotes conditionally-undefined non-callee-spill private slots to escaped
/// `Alloca` regions and re-runs liveness until convergence.
pub fn compute_fn_hints(
    cfg: &FnMachCfg,
    mut layout: FrameLayout,
    entry_args: &[u8],
    ret_regs: &[u8],
) -> Result<FnHints> {
    let max_rounds = layout.num_slots().min(16) + 1;
    for _ in 0..max_rounds {
        match compute_fn_hints_once(cfg, &layout, entry_args, ret_regs)? {
            HintsRound::Done(hints, _) => return Ok(hints),
            HintsRound::Promote(new_layout) => layout = new_layout,
        }
    }
    bail!("exceeded conditionally-undefined slot promotion rounds")
}

/// Compute `FnHints` and populate per-call `preserve_d_mask` bitmasks on `cfg` for
/// callee-saved SIMD registers (`d8..d15`) that remain live across calls.
pub fn compute_fn_hints_with_masks(
    cfg: &mut FnMachCfg,
    mut layout: FrameLayout,
    entry_args: &[u8],
    ret_regs: &[u8],
) -> Result<FnHints> {
    let max_rounds = layout.num_slots().min(16) + 1;
    for _ in 0..max_rounds {
        match compute_fn_hints_once(cfg, &layout, entry_args, ret_regs)? {
            HintsRound::Done(hints, call_masks) => {
                apply_preserve_d_masks(cfg, &call_masks);
                return Ok(hints);
            }
            HintsRound::Promote(new_layout) => layout = new_layout,
        }
    }
    bail!("exceeded conditionally-undefined slot promotion rounds")
}

enum HintsRound {
    Done(FnHints, Vec<(usize, usize, u8)>),
    Promote(FrameLayout),
}

fn compute_fn_hints_once(
    cfg: &FnMachCfg,
    layout: &FrameLayout,
    entry_args: &[u8],
    ret_regs: &[u8],
) -> Result<HintsRound> {
    let n = cfg.blocks.len();
    let succs = build_succs(cfg)?;
    let num_slots = layout.num_slots();

    // Entry abstract state: x19..x30 = SavedCallee, entry_args = Ssa.
    let mut entry_st = AbsState {
        sp_off: 0,
        gpr: std::array::from_fn(|_| AbsVal::Undef),
        vreg: std::array::from_fn(|_| AbsVal::Undef),
        d_saved: 0xff,
        slots: vec![AbsVal::Undef; num_slots],
        slot_tys: vec![None; num_slots],
        flags_def: false,
    };
    for c in CalleeReg::ALL {
        entry_st.gpr[c.to_idx() as usize] = AbsVal::Sym(SymVal::SavedCallee(c));
    }
    for &arg in entry_args {
        if arg > 8 {
            bail!("entry arg x{} must be in x0..x8", arg);
        }
        entry_st.gpr[arg as usize] = AbsVal::Ssa;
    }
    // AAPCS64 FP/SIMD argument registers `v0..v7` are available at function entry when live-in.
    for v in 0..8usize {
        entry_st.vreg[v] = AbsVal::Ssa;
    }

    let mut abs_in: Vec<Option<AbsState>> = vec![None; n];
    abs_in[cfg.entry] = Some(entry_st);

    // 1. Forward symbolic dataflow fixpoint.
    loop {
        let mut changed = false;
        for bid in 0..n {
            let Some(mut st) = abs_in[bid].clone() else {
                continue;
            };
            for mi in &cfg.blocks[bid].insts {
                st.step_inst(&layout, mi)?;
            }
            for &s in &succs[bid] {
                match &mut abs_in[s] {
                    None => {
                        abs_in[s] = Some(st.clone());
                        changed = true;
                    }
                    Some(prev) => {
                        if prev.join_with(&st, &layout)? {
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // 2. Per-block use/def summaries over unified Loc (GPRs + private slots) + flags,
    // plus earliest upward-exposed `(inst_idx, slot_idx)` use position per block.
    let mut blk_use: Vec<BTreeSet<Loc>> = vec![BTreeSet::new(); n];
    let mut blk_def: Vec<BTreeSet<Loc>> = vec![BTreeSet::new(); n];
    let mut first_use: Vec<BTreeMap<Loc, (usize, usize)>> = vec![BTreeMap::new(); n];
    let mut blk_use_fl = vec![false; n];
    let mut blk_def_fl = vec![false; n];
    let mut is_ret = vec![false; n];
    let mut is_tail_call = vec![false; n];

    for bid in 0..n {
        let Some(mut st) = abs_in[bid].clone() else {
            continue;
        };
        for (inst_idx, mi) in cfg.blocks[bid].insts.iter().enumerate() {
            let (u, d, uf, df) = st.step_inst(&layout, mi)?;
            for (slot_idx, loc) in u.into_iter().enumerate() {
                if !blk_def[bid].contains(&loc) {
                    blk_use[bid].insert(loc);
                    first_use[bid].entry(loc).or_insert((inst_idx, slot_idx));
                }
            }
            if uf && !blk_def_fl[bid] {
                blk_use_fl[bid] = true;
            }
            for loc in d {
                blk_def[bid].insert(loc);
            }
            if df {
                blk_def_fl[bid] = true;
            }
        }
        let term_inst_idx = cfg.blocks[bid].insts.len();
        if let Some(t) = &cfg.blocks[bid].term {
            if matches!(t.inst, Instr::Ret(_)) {
                is_ret[bid] = true;
            } else if matches!(
                t.reloc,
                RelocExpect::TailBr { .. }
                    | RelocExpect::Jump26 { .. }
                    | RelocExpect::Jump26Sret { .. }
                    | RelocExpect::SelfTailCall { .. }
            ) {
                is_tail_call[bid] = true;
            }
            let (u, d, uf, df) = st.step_inst(&layout, t)?;
            for (slot_idx, loc) in u.into_iter().enumerate() {
                if !blk_def[bid].contains(&loc) {
                    blk_use[bid].insert(loc);
                    first_use[bid].entry(loc).or_insert((term_inst_idx, slot_idx));
                }
            }
            if uf && !blk_def_fl[bid] {
                blk_use_fl[bid] = true;
            }
            for loc in d {
                blk_def[bid].insert(loc);
            }
            if df {
                blk_def_fl[bid] = true;
            }
        }
        if is_ret[bid] {
            let ret_inst_idx = term_inst_idx + 1;
            for (slot_idx, &r) in ret_regs.iter().enumerate() {
                let loc = Loc::Gpr(r);
                if !blk_def[bid].contains(&loc) {
                    first_use[bid].entry(loc).or_insert((ret_inst_idx, slot_idx));
                }
            }
        }
    }

    // 3. Backward liveness fixpoint.
    let mut live_in: Vec<BTreeSet<Loc>> = vec![BTreeSet::new(); n];
    let mut live_in_fl = vec![false; n];

    loop {
        let mut changed = false;
        for bid in (0..n).rev() {
            let mut out: BTreeSet<Loc> = BTreeSet::new();
            let mut out_fl = false;
            if is_ret[bid] {
                for &r in ret_regs {
                    out.insert(Loc::Gpr(r));
                }
                // `checkAllCalleeRestored` requires x19..x30 live at every `ret`.
                for c in CalleeReg::ALL {
                    out.insert(Loc::Gpr(c.to_idx()));
                }
            } else if is_tail_call[bid] {
                // `checkAllCalleeRestored` requires x19..x30 live at every tail call.
                for c in CalleeReg::ALL {
                    out.insert(Loc::Gpr(c.to_idx()));
                }
            }
            for &s in &succs[bid] {
                out.extend(&live_in[s]);
                out_fl |= live_in_fl[s];
            }
            let mut new_in = blk_use[bid].clone();
            for loc in out {
                if !blk_def[bid].contains(&loc) {
                    new_in.insert(loc);
                }
            }
            let new_in_fl = blk_use_fl[bid] || (out_fl && !blk_def_fl[bid]);
            if new_in != live_in[bid] || new_in_fl != live_in_fl[bid] {
                live_in[bid] = new_in;
                live_in_fl[bid] = new_in_fl;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    if live_in_fl[cfg.entry] {
        bail!("entry block requires live-in CPU flags");
    }

    // 4. Build FnBlockInHint per block.
    let mut maybe_def_slots: BTreeSet<usize> = BTreeSet::new();
    let mut block_ins = Vec::with_capacity(n);
    for bid in 0..n {
        if bid == cfg.entry {
            let sym_locs: Vec<(Loc, SymVal)> = CalleeReg::ALL
                .iter()
                .map(|&c| (Loc::Gpr(c.to_idx()), SymVal::SavedCallee(c)))
                .collect();
            let mut ordered_args: Vec<u8> = Vec::new();
            for &r in entry_args {
                if !ordered_args.contains(&r) {
                    ordered_args.push(r);
                }
            }
            for &loc in &live_in[bid] {
                if let Loc::Gpr(g) = loc {
                    if g < 8 && !ordered_args.contains(&g) {
                        ordered_args.push(g);
                    }
                }
            }
            if let Some(pos) = ordered_args.iter().position(|&r| r == 8) {
                if pos != 0 {
                    ordered_args.remove(pos);
                    ordered_args.insert(0, 8);
                }
            }
            let mut ssa_locs: Vec<(Loc, IrTy)> = ordered_args
                .into_iter()
                .map(|g| (Loc::Gpr(g), IrTy::I64))
                .collect();
            for v in 0..8u8 {
                if live_in[bid].contains(&Loc::Vreg(v)) {
                    ssa_locs.push((Loc::Vreg(v), IrTy::V128));
                }
            }
            block_ins.push(FnBlockInHint {
                sp_off: 0,
                sym_locs,
                ssa_locs,
                has_flags: false,
                d_saved: 0xff,
            });
        } else {
            let Some(st) = &abs_in[bid] else {
                bail!("unreachable block {} (+{:#x})", bid, cfg.blocks[bid].start_off);
            };
            let mut sym_locs = Vec::new();
            let mut ssa_locs = Vec::new();
            for &loc in &live_in[bid] {
                let av = match loc {
                    Loc::Gpr(g) => &st.gpr[g as usize],
                    Loc::Vreg(v) => &st.vreg[v as usize],
                    Loc::Slot(s) => &st.slots[s],
                };
                match av {
                    AbsVal::Sym(sv) => sym_locs.push((loc, sv.clone())),
                    AbsVal::Ssa => {
                        let ty = match loc {
                            Loc::Vreg(_) => IrTy::V128,
                            Loc::Gpr(_) => IrTy::I64,
                            Loc::Slot(s) => st.slot_tys[s].unwrap_or(IrTy::I64),
                        };
                        ssa_locs.push((loc, ty));
                    }
                    AbsVal::MaybeDef => match loc {
                        Loc::Gpr(_) => ssa_locs.push((loc, IrTy::I64)),
                        Loc::Vreg(_) => ssa_locs.push((loc, IrTy::V128)),
                        Loc::Slot(s) => {
                            maybe_def_slots.insert(s);
                        }
                    },
                    AbsVal::Undef => {
                        // Never defined on any incoming path to this block; omit from block params
                        // (downstream conditionally-defined phis materialize `.undef64` on demand).
                    }
                }
            }
            let bfs_ranks = compute_block_bfs_ranks(&succs, bid);
            ssa_locs.sort_by_key(|&(loc, _)| {
                canonical_ssa_loc_key(bid, loc, &succs, &bfs_ranks, &first_use, &blk_def, &live_in)
            });
            block_ins.push(FnBlockInHint {
                sp_off: st.sp_off,
                sym_locs,
                ssa_locs,
                has_flags: live_in_fl[bid],
                d_saved: st.d_saved,
            });
        }
    }

    if !maybe_def_slots.is_empty() {
        if let Some(promoted) = promote_maybe_def_slots(cfg, layout, &abs_in, &maybe_def_slots) {
            return Ok(HintsRound::Promote(promoted));
        }
        let first_slot = *maybe_def_slots.iter().next().unwrap();
        bail!(
            "live-in Slot({}) is conditionally undefined across predecessors and cannot be promoted",
            first_slot
        );
    }

    // 5. Intra-block backward pass to compute per-call `preserve_d_mask` for `d8..d15`.
    let mut call_masks: Vec<(usize, usize, u8)> = Vec::new();
    for bid in 0..n {
        if cfg.blocks[bid].is_unreachable
            || !cfg.blocks[bid]
                .insts
                .iter()
                .any(|mi| is_call_reloc(&mi.reloc))
        {
            continue;
        }
        let Some(mut st) = abs_in[bid].clone() else {
            continue;
        };
        let inst_len = cfg.blocks[bid].insts.len();
        let mut inst_uses: Vec<Vec<Loc>> = Vec::with_capacity(inst_len);
        let mut inst_defs: Vec<BTreeSet<Loc>> = Vec::with_capacity(inst_len);
        let mut def_d_before: Vec<u8> = Vec::with_capacity(inst_len);
        for mi in &cfg.blocks[bid].insts {
            let mut d_mask = 0u8;
            for bit_idx in 0..8u8 {
                if st.vreg[(8 + bit_idx) as usize] != AbsVal::Undef {
                    d_mask |= 1u8 << bit_idx;
                }
            }
            def_d_before.push(d_mask);
            let (u, d, _, _) = st.step_inst(layout, mi)?;
            inst_uses.push(u);
            inst_defs.push(d);
        }
        let term_ud = if let Some(t) = &cfg.blocks[bid].term {
            let (u, d, _, _) = st.step_inst(layout, t)?;
            Some((u, d))
        } else {
            None
        };

        let mut live: BTreeSet<Loc> = BTreeSet::new();
        if is_ret[bid] {
            for &r in ret_regs {
                live.insert(Loc::Gpr(r));
            }
            for c in CalleeReg::ALL {
                live.insert(Loc::Gpr(c.to_idx()));
            }
        } else if is_tail_call[bid] {
            for c in CalleeReg::ALL {
                live.insert(Loc::Gpr(c.to_idx()));
            }
        }
        for &s in &succs[bid] {
            live.extend(&live_in[s]);
        }
        if let Some((u, d)) = term_ud {
            for loc in d {
                live.remove(&loc);
            }
            for loc in u {
                live.insert(loc);
            }
        }
        for inst_idx in (0..inst_len).rev() {
            if is_call_reloc(&cfg.blocks[bid].insts[inst_idx].reloc) {
                let mut mask = 0u8;
                for bit_idx in 0..8u8 {
                    if live.contains(&Loc::Vreg(8 + bit_idx))
                        && ((def_d_before[inst_idx] >> bit_idx) & 1) != 0
                    {
                        mask |= 1u8 << bit_idx;
                    }
                }
                call_masks.push((bid, inst_idx, mask));
            }
            for loc in &inst_defs[inst_idx] {
                live.remove(loc);
            }
            for &loc in &inst_uses[inst_idx] {
                live.insert(loc);
            }
        }
    }

    Ok(HintsRound::Done(
        FnHints {
            layout: layout.clone(),
            block_ins,
            ret_regs: ret_regs.iter().map(|&r| (Reg::Gpr(r), IrTy::I64)).collect(),
        },
        call_masks,
    ))
}
