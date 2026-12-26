// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` ISA-neutral instruction-weighted balanced block sharding and proof-tree folding.
//!
//! Used by both legacy `arm64-decompile` sharded emitters and V4 Cert 1 (`L0+L1` sharded)
//! Lean emitters so large functions stay cleanly below the `< 1.2 GiB` RSS budget.

/// Partition `weights.len()` blocks into `num_shards.min(weights.len())` contiguous shards
/// minimizing the maximum cumulative shard weight (exact 1D minimax painter's partition).
/// Every shard is non-empty and the union covers `0..weights.len()` in order.
pub fn partition_blocks_balanced(weights: &[usize], num_shards: usize) -> Vec<Vec<usize>> {
    let n = weights.len();
    if n == 0 || num_shards <= 1 {
        return vec![(0..n).collect()];
    }
    let k = num_shards.min(n);
    let mut lo: usize = *weights.iter().max().unwrap_or(&0);
    let mut hi: usize = weights.iter().copied().fold(0usize, usize::saturating_add);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let mut needed = 1usize;
        let mut cur_w = 0usize;
        for &w in weights {
            if cur_w > 0 && cur_w.saturating_add(w) > mid {
                needed += 1;
                cur_w = w;
            } else {
                cur_w = cur_w.saturating_add(w);
            }
        }
        if needed <= k {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let cap = lo;
    let mut shards: Vec<Vec<usize>> = Vec::with_capacity(k);
    let mut cur = Vec::new();
    let mut cur_w = 0usize;
    for (bi, &w) in weights.iter().enumerate() {
        if !cur.is_empty() && cur_w.saturating_add(w) > cap {
            shards.push(cur);
            cur = Vec::new();
            cur_w = 0;
        }
        cur.push(bi);
        cur_w = cur_w.saturating_add(w);
    }
    if !cur.is_empty() {
        shards.push(cur);
    }
    // If a single heavy block forced `cap` large enough that greedy packing produced fewer
    // than `k` shards, split the heaviest multi-block shard until we have `k` shards
    // (never increasing the maximum shard weight).
    while shards.len() < k {
        let Some((best_idx, _)) = shards
            .iter()
            .enumerate()
            .filter(|(_, s)| s.len() > 1)
            .max_by_key(|(_, s)| s.iter().map(|&i| weights[i]).sum::<usize>())
        else {
            break;
        };
        let shard = &shards[best_idx];
        let total_w: usize = shard.iter().map(|&i| weights[i]).sum();
        let half = total_w / 2;
        let mut acc = 0usize;
        let mut split_at = 1usize;
        for (pos, &bi) in shard.iter().enumerate() {
            acc = acc.saturating_add(weights[bi]);
            if pos + 1 < shard.len() && acc >= half {
                split_at = pos + 1;
                break;
            }
            split_at = pos + 1;
        }
        split_at = split_at.clamp(1, shard.len() - 1);
        let right = shards[best_idx].split_off(split_at);
        shards.insert(best_idx + 1, right);
    }
    shards
}

/// Fold per-shard `(start_block_idx, shard_thm)` pairs into a balanced
/// `ListForall2.append_zipIdx` tree so top-level modules avoid `O(N)` linear list unfolding.
pub fn fold_forall2_zipidx_shards(items: &[(usize, String)]) -> String {
    match items.len() {
        0 => ".nil".to_string(),
        1 => items[0].1.clone(),
        n => {
            let mid = n / 2;
            let k2 = items[mid].0;
            format!(
                "(ListForall2.append_zipIdx {} {} {})",
                k2,
                fold_forall2_zipidx_shards(&items[..mid]),
                fold_forall2_zipidx_shards(&items[mid..])
            )
        }
    }
}

/// Auto-emit module-level `set_option maxRecDepth` when a function exceeds 256 blocks.
pub fn auto_max_rec_depth_line(block_count: usize) -> String {
    if block_count > 256 {
        let depth = (block_count * 16).max(4096);
        format!("set_option maxRecDepth {}\n", depth)
    } else {
        String::new()
    }
}

/// Compute a generous `set_option maxRecDepth` budget for a V4 IR module whose `V4Fn`
/// literal has `block_count` blocks, at most `max_block_ops` ops in a single block, and
/// `total_ops` ops across all blocks.
///
/// Lean 4's elaborator and LCNF compiler traverse the full `V4Fn` term (`blocks` × `ops`,
/// including dependent `BitVec` literals and argument lists), so recursion depth scales with
/// `total_ops`, not only `max_block_ops`.
pub fn v4_max_rec_depth(block_count: usize, max_block_ops: usize, total_ops: usize) -> usize {
    block_count
        .saturating_mul(16)
        .max(max_block_ops.saturating_mul(32))
        .max(total_ops.saturating_mul(16))
        .max(16384)
}

/// Auto-emit module-level `set_option maxRecDepth` when a function has many blocks, a long
/// single block, or high total op count (e.g. unrolled compression kernels) whose `V4Fn`
/// elaboration/LCNF compilation or `checkOpsWf` recursion exceeds Lean's default 512 depth.
pub fn auto_max_rec_depth_for_fn_ops(
    block_count: usize,
    max_block_ops: usize,
    total_ops: usize,
) -> String {
    if block_count > 64 || max_block_ops > 80 || total_ops > 80 {
        let depth = v4_max_rec_depth(block_count, max_block_ops, total_ops);
        format!("set_option maxRecDepth {}\n", depth)
    } else {
        String::new()
    }
}

/// Auto-emit module-level `set_option maxRecDepth` when only `(block_count, max_block_ops)`
/// are provided.
pub fn auto_max_rec_depth_for_fn(block_count: usize, max_block_ops: usize) -> String {
    auto_max_rec_depth_for_fn_ops(block_count, max_block_ops, max_block_ops)
}

/// Auto-emit module-level `set_option maxHeartbeats` for large `V4Fn` data modules (e.g. sharded
/// `Meta.lean`) whose `*_l1` literal exceeds Lean's default 200,000-heartbeat LCNF compiler budget.
///
/// Functions with fewer than 200 blocks stay at Lean's default heartbeat budget (empty string);
/// functions with 200+ blocks receive at least `4000000` heartbeats, scaling linearly above 400
/// blocks (`10000` per block).
pub fn auto_max_heartbeats_for_blocks(block_count: usize) -> String {
    if block_count >= 200 {
        let hb = block_count.saturating_mul(10_000).max(4_000_000);
        format!("set_option maxHeartbeats {hb}\n")
    } else {
        String::new()
    }
}

/// Multi-file sharded Lean emission bundle (`Meta` + `Shard0..Shard(k-1)` + `Top`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShardedLeanBundle {
    pub meta: String,
    pub shards: Vec<String>,
    pub top: String,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn v4_max_rec_depth_scales_with_total_ops_for_large_functions() {
        // Floor of 16384 for moderate functions.
        assert_eq!(v4_max_rec_depth(10, 50, 200), 16384);
        // Large multi-block functions (e.g., 46 blocks / 4,376 total ops and
        // 38 blocks / 8,604 total ops) scale generously with `total_ops`.
        assert_eq!(v4_max_rec_depth(46, 157, 4376), 70016);
        assert_eq!(v4_max_rec_depth(38, 299, 8604), 137664);
        assert_eq!(v4_max_rec_depth(40, 250, 9000), 144000);
        // Very long single block still respects `max_block_ops * 32`.
        assert_eq!(v4_max_rec_depth(1, 2000, 2000), 64000);
    }

    #[test]
    fn auto_max_rec_depth_for_fn_ops_triggers_on_total_ops_and_stays_empty_for_tiny_fns() {
        assert_eq!(auto_max_rec_depth_for_fn_ops(4, 15, 50), "");
        // Many moderate blocks (under both block_count and max_block_ops thresholds) still emit.
        assert_eq!(
            auto_max_rec_depth_for_fn_ops(30, 40, 1200),
            "set_option maxRecDepth 19200\n"
        );
        assert_eq!(
            auto_max_rec_depth_for_fn_ops(46, 157, 4376),
            "set_option maxRecDepth 70016\n"
        );
        assert_eq!(
            auto_max_rec_depth_for_fn_ops(38, 299, 8604),
            "set_option maxRecDepth 137664\n"
        );
    }

    #[test]
    fn auto_max_heartbeats_for_blocks_only_triggers_for_large_cfgs() {
        assert_eq!(auto_max_heartbeats_for_blocks(0), "");
        assert_eq!(auto_max_heartbeats_for_blocks(199), "");
        assert_eq!(
            auto_max_heartbeats_for_blocks(200),
            "set_option maxHeartbeats 4000000\n"
        );
        assert_eq!(
            auto_max_heartbeats_for_blocks(399),
            "set_option maxHeartbeats 4000000\n"
        );
        assert_eq!(
            auto_max_heartbeats_for_blocks(500),
            "set_option maxHeartbeats 5000000\n"
        );
    }
}
