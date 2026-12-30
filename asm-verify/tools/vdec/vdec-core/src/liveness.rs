// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` ISA-neutral backward location liveness (with first-class location kills)
//! and canonical SSA block-argument parameter construction.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Debug;
use std::hash::Hash;

/// Compact bitset over dense location indices `0..num_locs`.
///
/// Uses a single inline `u128` (zero heap allocations) whenever `num_locs <= 128`
/// (covering AArch64's 68 and x86-64's ~45 tracked locations), falling back to a
/// heap `Vec<u64>` for larger location universes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum DenseBitSet {
    Small(u128),
    Large(Vec<u64>),
}

impl DenseBitSet {
    #[inline]
    pub(crate) fn empty(num_locs: usize) -> Self {
        if num_locs <= 128 {
            DenseBitSet::Small(0)
        } else {
            DenseBitSet::Large(vec![0; num_locs.div_ceil(64)])
        }
    }

    #[inline]
    pub(crate) fn insert(&mut self, idx: usize) {
        match self {
            DenseBitSet::Small(bits) => *bits |= 1u128 << idx,
            DenseBitSet::Large(words) => words[idx / 64] |= 1u64 << (idx % 64),
        }
    }

    #[inline]
    pub(crate) fn remove(&mut self, idx: usize) {
        match self {
            DenseBitSet::Small(bits) => *bits &= !(1u128 << idx),
            DenseBitSet::Large(words) => words[idx / 64] &= !(1u64 << (idx % 64)),
        }
    }

    #[inline]
    pub(crate) fn contains(&self, idx: usize) -> bool {
        match self {
            DenseBitSet::Small(bits) => ((*bits >> idx) & 1) != 0,
            DenseBitSet::Large(words) => ((words[idx / 64] >> (idx % 64)) & 1) != 0,
        }
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        match self {
            DenseBitSet::Small(bits) => *bits == 0,
            DenseBitSet::Large(words) => words.iter().all(|&w| w == 0),
        }
    }

    #[inline]
    pub(crate) fn intersects(&self, other: &Self) -> bool {
        match (self, other) {
            (DenseBitSet::Small(a), DenseBitSet::Small(b)) => (*a & *b) != 0,
            (DenseBitSet::Large(a), DenseBitSet::Large(b)) => {
                a.iter().zip(b.iter()).any(|(&aw, &bw)| (aw & bw) != 0)
            }
            _ => unreachable!("mismatched DenseBitSet representations"),
        }
    }

    #[inline]
    pub(crate) fn union_with(&mut self, other: &Self) {
        match (self, other) {
            (DenseBitSet::Small(a), DenseBitSet::Small(b)) => *a |= *b,
            (DenseBitSet::Large(a), DenseBitSet::Large(b)) => {
                for (aw, &bw) in a.iter_mut().zip(b.iter()) {
                    *aw |= bw;
                }
            }
            _ => unreachable!("mismatched DenseBitSet representations"),
        }
    }

    #[inline]
    pub(crate) fn intersect_with(&mut self, other: &Self) {
        match (self, other) {
            (DenseBitSet::Small(a), DenseBitSet::Small(b)) => *a &= *b,
            (DenseBitSet::Large(a), DenseBitSet::Large(b)) => {
                for (aw, &bw) in a.iter_mut().zip(b.iter()) {
                    *aw &= bw;
                }
            }
            _ => unreachable!("mismatched DenseBitSet representations"),
        }
    }

    #[inline]
    pub(crate) fn difference_with(&mut self, other: &Self) {
        match (self, other) {
            (DenseBitSet::Small(a), DenseBitSet::Small(b)) => *a &= !*b,
            (DenseBitSet::Large(a), DenseBitSet::Large(b)) => {
                for (aw, &bw) in a.iter_mut().zip(b.iter()) {
                    *aw &= !bw;
                }
            }
            _ => unreachable!("mismatched DenseBitSet representations"),
        }
    }

    #[inline]
    pub(crate) fn for_each_one(&self, mut f: impl FnMut(usize)) {
        match self {
            DenseBitSet::Small(bits) => {
                let mut rem = *bits;
                while rem != 0 {
                    let tz = rem.trailing_zeros() as usize;
                    f(tz);
                    rem &= rem - 1;
                }
            }
            DenseBitSet::Large(words) => {
                for (wi, &word) in words.iter().enumerate() {
                    let mut rem = word;
                    let base = wi * 64;
                    while rem != 0 {
                        let tz = rem.trailing_zeros() as usize;
                        f(base + tz);
                        rem &= rem - 1;
                    }
                }
            }
        }
    }
}

/// Worklist-based backward liveness over dense bitsets.
///
/// Reaches the unique least fixed point of
/// `live_out[b] = exit_live_out[b] ∪ ⋃_{s ∈ succs[b]} live_in[s]` and
/// `live_in[b]  = use_before_def[b] ∪ (live_out[b] \ def_or_kill[b])`.
pub(crate) fn solve_backward_liveness_dense(
    num_blocks: usize,
    num_locs: usize,
    succs: &[Vec<usize>],
    preds: &[Vec<usize>],
    init_order: &[usize],
    use_before_def: &[DenseBitSet],
    def_or_kill: &[DenseBitSet],
    exit_live_out: &[DenseBitSet],
) -> Vec<DenseBitSet> {
    let mut live_in = vec![DenseBitSet::empty(num_locs); num_blocks];
    let mut in_queue = vec![false; num_blocks];
    let mut queue = VecDeque::with_capacity(num_blocks);
    for &b in init_order {
        if b < num_blocks && !in_queue[b] {
            in_queue[b] = true;
            queue.push_back(b);
        }
    }
    for b in (0..num_blocks).rev() {
        if !in_queue[b] {
            in_queue[b] = true;
            queue.push_back(b);
        }
    }

    while let Some(b) = queue.pop_front() {
        in_queue[b] = false;
        let mut new_in = exit_live_out[b].clone();
        if let Some(bs) = succs.get(b) {
            for &s in bs {
                if s < num_blocks {
                    new_in.union_with(&live_in[s]);
                }
            }
        }
        new_in.difference_with(&def_or_kill[b]);
        new_in.union_with(&use_before_def[b]);
        if new_in != live_in[b] {
            live_in[b] = new_in;
            for &p in &preds[b] {
                if !in_queue[p] {
                    in_queue[p] = true;
                    queue.push_back(p);
                }
            }
        }
    }

    live_in
}

/// Per-block summary of upward-exposed reads (`use_before_def`) and definite overwrites/kills (`def_or_kill`).
///
/// First-class location-kill moves (e.g., undefined flag bits on `imul`/`bsf` or x86 `syscall`
/// clobbering `rcx`/`r11`) belong in `def_or_kill`, stopping backward liveness propagation and
/// ensuring any subsequent untracked read lowers to demonic `Op::Undef`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockLivenessSummary<L: Ord> {
    pub use_before_def: BTreeSet<L>,
    pub def_or_kill: BTreeSet<L>,
}

impl<L: Ord> Default for BlockLivenessSummary<L> {
    fn default() -> Self {
        Self {
            use_before_def: BTreeSet::new(),
            def_or_kill: BTreeSet::new(),
        }
    }
}

impl<L: Ord + Copy> BlockLivenessSummary<L> {
    /// Accumulate a single step with ordered `(reads, writes, kills)` into the block summary.
    pub fn record_step(&mut self, reads: &[L], writes: &[L], kills: &[L]) {
        for &r in reads {
            if !self.def_or_kill.contains(&r) {
                self.use_before_def.insert(r);
            }
        }
        for &w in writes {
            self.def_or_kill.insert(w);
        }
        for &k in kills {
            self.def_or_kill.insert(k);
        }
    }
}

/// Fixed-point backward liveness sets per block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LivenessResult<L: Ord> {
    pub live_in: Vec<BTreeSet<L>>,
    pub live_out: Vec<BTreeSet<L>>,
}

/// Compute standard backward dataflow liveness over arbitrary ISA location type `L`.
///
/// `exit_live_out[b]` supplies the locations required live on normal exit from block `b`
/// (e.g., return registers + callee-saved locations if modeled in the register map).
pub fn compute_backward_liveness<L: Ord + Copy>(
    num_blocks: usize,
    succs: &[Vec<usize>],
    summaries: &[BlockLivenessSummary<L>],
    exit_live_out: &[BTreeSet<L>],
) -> LivenessResult<L> {
    if num_blocks == 0 {
        return LivenessResult {
            live_in: Vec::new(),
            live_out: Vec::new(),
        };
    }

    let mut universe_set: BTreeSet<L> = BTreeSet::new();
    for s in summaries.iter().take(num_blocks) {
        universe_set.extend(s.use_before_def.iter().copied());
        universe_set.extend(s.def_or_kill.iter().copied());
    }
    for s in exit_live_out.iter().take(num_blocks) {
        universe_set.extend(s.iter().copied());
    }
    let locs: Vec<L> = universe_set.into_iter().collect();
    let num_locs = locs.len();
    let loc_to_idx: BTreeMap<L, usize> = locs.iter().enumerate().map(|(i, &l)| (l, i)).collect();

    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); num_blocks];
    for (u, bs) in succs.iter().enumerate().take(num_blocks) {
        for &s in bs {
            if s < num_blocks && !preds[s].contains(&u) {
                preds[s].push(u);
            }
        }
    }

    let mut use_masks = Vec::with_capacity(num_blocks);
    let mut def_masks = Vec::with_capacity(num_blocks);
    let mut exit_masks = Vec::with_capacity(num_blocks);
    for b in 0..num_blocks {
        let mut u = DenseBitSet::empty(num_locs);
        let mut d = DenseBitSet::empty(num_locs);
        if let Some(summary) = summaries.get(b) {
            for &loc in &summary.use_before_def {
                u.insert(loc_to_idx[&loc]);
            }
            for &loc in &summary.def_or_kill {
                d.insert(loc_to_idx[&loc]);
            }
        }
        let mut e = DenseBitSet::empty(num_locs);
        if let Some(ex) = exit_live_out.get(b) {
            for &loc in ex {
                e.insert(loc_to_idx[&loc]);
            }
        }
        use_masks.push(u);
        def_masks.push(d);
        exit_masks.push(e);
    }

    let live_in_masks = solve_backward_liveness_dense(
        num_blocks,
        num_locs,
        succs,
        &preds,
        &[],
        &use_masks,
        &def_masks,
        &exit_masks,
    );

    let mut live_in = Vec::with_capacity(num_blocks);
    let mut live_out = Vec::with_capacity(num_blocks);
    for b in 0..num_blocks {
        let mut in_set = BTreeSet::new();
        live_in_masks[b].for_each_one(|idx| {
            in_set.insert(locs[idx]);
        });
        let mut out_mask = exit_masks[b].clone();
        if let Some(bs) = succs.get(b) {
            for &s in bs {
                if s < num_blocks {
                    out_mask.union_with(&live_in_masks[s]);
                }
            }
        }
        let mut out_set = BTreeSet::new();
        out_mask.for_each_one(|idx| {
            out_set.insert(locs[idx]);
        });
        live_in.push(in_set);
        live_out.push(out_set);
    }

    LivenessResult { live_in, live_out }
}

/// Ordering policy for SSA block parameters at each block header.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SsaParamOrder {
    /// Deterministic ascending `Ord` order on `L`.
    Sorted,
    /// Canonical BFS-first-use order (register-number-independent across optimization levels).
    #[default]
    BfsFirstUse,
}

/// Order each block's live-in locations into canonical SSA block-parameter lists.
///
/// The entry block's parameter list is pinned to `entry_params` (in caller ABI order),
/// while all non-entry blocks follow `order`.
pub fn compute_canonical_block_params<L: Ord + Copy + Hash + Debug>(
    entry: usize,
    succs: &[Vec<usize>],
    liveness: &LivenessResult<L>,
    entry_params: &[L],
    order: SsaParamOrder,
) -> Vec<Vec<L>> {
    let n = liveness.live_in.len();
    let mut rank: BTreeMap<L, usize> = BTreeMap::new();
    let mut next_rank = 0usize;

    for &loc in entry_params {
        rank.entry(loc).or_insert_with(|| {
            let r = next_rank;
            next_rank += 1;
            r
        });
    }

    if order == SsaParamOrder::BfsFirstUse && entry < n {
        let mut seen = vec![false; n];
        let mut q = VecDeque::new();
        seen[entry] = true;
        q.push_back(entry);
        while let Some(u) = q.pop_front() {
            for &loc in &liveness.live_in[u] {
                rank.entry(loc).or_insert_with(|| {
                    let r = next_rank;
                    next_rank += 1;
                    r
                });
            }
            if let Some(bs) = succs.get(u) {
                for &v in bs {
                    if v < n && !seen[v] {
                        seen[v] = true;
                        q.push_back(v);
                    }
                }
            }
        }
    }

    let mut params = Vec::with_capacity(n);
    for b in 0..n {
        if b == entry {
            params.push(entry_params.to_vec());
            continue;
        }
        let mut list: Vec<L> = liveness.live_in[b].iter().copied().collect();
        match order {
            SsaParamOrder::Sorted => list.sort(),
            SsaParamOrder::BfsFirstUse => {
                list.sort_by_key(|loc| (rank.get(loc).copied().unwrap_or(usize::MAX), *loc));
            }
        }
        params.push(list);
    }
    params
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dense_bitset_small_and_large_ops() {
        for (num_locs, sample_a, sample_b) in [
            (68usize, vec![0usize, 1, 31, 63, 64, 67], vec![1, 32, 64, 66]),
            (
                200usize,
                vec![0, 63, 64, 127, 128, 199],
                vec![1, 64, 128, 198, 199],
            ),
        ] {
            let mut a = DenseBitSet::empty(num_locs);
            let mut b = DenseBitSet::empty(num_locs);
            assert!(a.is_empty());
            for &i in &sample_a {
                a.insert(i);
            }
            for &i in &sample_b {
                b.insert(i);
            }
            assert!(!a.is_empty());
            assert!(a.intersects(&b));
            for &i in &sample_a {
                assert!(a.contains(i));
            }

            let mut union = a.clone();
            union.union_with(&b);
            let mut got_union = Vec::new();
            union.for_each_one(|i| got_union.push(i));
            let expected_union: Vec<usize> = sample_a
                .iter()
                .chain(sample_b.iter())
                .copied()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            assert_eq!(got_union, expected_union);

            let mut inter = a.clone();
            inter.intersect_with(&b);
            let mut got_inter = Vec::new();
            inter.for_each_one(|i| got_inter.push(i));
            let expected_inter: Vec<usize> = sample_a
                .iter()
                .copied()
                .filter(|i| sample_b.contains(i))
                .collect();
            assert_eq!(got_inter, expected_inter);

            let mut diff = a.clone();
            diff.difference_with(&b);
            assert!(!diff.intersects(&b));
            let mut got_diff = Vec::new();
            diff.for_each_one(|i| got_diff.push(i));
            let expected_diff: Vec<usize> = sample_a
                .iter()
                .copied()
                .filter(|i| !sample_b.contains(i))
                .collect();
            assert_eq!(got_diff, expected_diff);

            for i in &expected_diff {
                diff.remove(*i);
            }
            assert!(diff.is_empty());
        }
    }

    #[test]
    fn compute_backward_liveness_cyclic_large_universe_matches_reference() {
        // Out-of-order cyclic CFG with 150 distinct locations (>128, exercising Large bitsets).
        let n = 5usize;
        let succs = vec![vec![3], vec![2, 4], vec![1, 3], vec![1], vec![]];
        let mut summaries = vec![BlockLivenessSummary::<u16>::default(); n];
        for loc in 0u16..150 {
            match loc % 5 {
                0 => summaries[0].record_step(&[loc], &[], &[]),
                1 => summaries[1].record_step(&[loc], &[loc + 1], &[]),
                2 => summaries[2].record_step(&[], &[loc], &[]),
                3 => summaries[3].record_step(&[loc], &[], &[loc]),
                _ => summaries[4].record_step(&[loc], &[], &[]),
            }
        }
        let mut exit_live_out = vec![BTreeSet::new(); n];
        for loc in [0u16, 63, 64, 127, 128, 149] {
            exit_live_out[4].insert(loc);
        }

        let got = compute_backward_liveness(n, &succs, &summaries, &exit_live_out);

        // Reference textbook fixed point.
        let mut ref_in = vec![BTreeSet::new(); n];
        let mut ref_out = vec![BTreeSet::new(); n];
        let mut changed = true;
        while changed {
            changed = false;
            for b in (0..n).rev() {
                let mut out = exit_live_out[b].clone();
                for &s in &succs[b] {
                    out.extend(ref_in[s].iter().copied());
                }
                let mut inp = summaries[b].use_before_def.clone();
                for &loc in &out {
                    if !summaries[b].def_or_kill.contains(&loc) {
                        inp.insert(loc);
                    }
                }
                if out != ref_out[b] || inp != ref_in[b] {
                    ref_out[b] = out;
                    ref_in[b] = inp;
                    changed = true;
                }
            }
        }

        assert_eq!(got.live_in, ref_in);
        assert_eq!(got.live_out, ref_out);
    }
}
