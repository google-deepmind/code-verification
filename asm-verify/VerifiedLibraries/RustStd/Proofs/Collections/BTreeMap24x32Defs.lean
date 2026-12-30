/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMapZipperAt
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
public import ProofLib.Arm64.ABI.V2

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Focus
import ProofLib.Core.Pure.Bytes

/-!
# Layout, Raw-Slot Specs, & KV Contracts for Rust 1.98.1 `BTreeMap<K, V>` (`kSize = 24, vSize = 32, align = 8`)

V5-free specification and separation-logic building blocks for Rust 1.98.1 `BTreeMap<K, V>`
rebalancing and leaf removal when `size_of::<K>() = 24`, `size_of::<V>() = 32`, `align = 8`:

1. **Canonical `(24, 32, 8)` node layout**: `btreeLayout24x32` (`632` B leaf / `728` B internal),
   validity/partition proofs, `@[simp]` field-pointer lemmas, and raw-node reclaim helpers.
2. **SIMD `128 + 64` & `128 + 128` byte-slot helpers**: deterministic split/join equalities
   between `ptsTo p .full bs` (`24` B / `32` B) and `ptsToU128` / `ptsToU64`, plus uninit splits.
3. **Raw-slot machine contracts** (`AbiSpec` + V2 `CallSpec`): layout-only specifications for
   `bulk_steal_left`, `bulk_steal_right`, and `merge_tracking_child_edge`, independent of
   `(K, V, keyHeap, valHeap)` so they compose both standalone and inside `remove_leaf_kv`.
4. **High-level KV-node contracts & Raw → KV lifting**: `BTreeInternalBodyKV`,
   `BTreeMap24x32BalancingCtxKVAt`, `BTreeMap24x32RemoveOutAt`, `BTreeMap24x32RemoveCtxAt`,
   `BTreeMapRemovePostWf`, `BTreeMap24x32RemovePostKV`, `btreeMap24x32*Spec` / `*CallSpec`, and
   zero-reproof Raw → KV lifting lemmas (`btreeMap24x32BulkStealLeft_kv_of_raw`,
   `btreeMap24x32BulkStealRight_kv_of_raw`, `btreeMap24x32MergeTracking_kv_of_raw`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree VerifiedLibraries.RustStd.Collections

/-! ## 1. Canonical `(kSize = 24, vSize = 32, align = 8)` Node Layout -/

/-- Exact Rust 1.98.1 `LeafNode<K, V>` (`632` B) / `InternalNode<K, V>` (`728` B) layout for
    `size_of::<K>() = 24`, `size_of::<V>() = 32`, `align = 8`:
    - `+0x000`: `vals : [MaybeUninit<V>; 11]` (`352` B)
    - `+0x160`: `parent : Option<NonNull<InternalNode>>` (`8` B)
    - `+0x168`: `keys : [MaybeUninit<K>; 11]` (`264` B)
    - `+0x270`: `parent_idx : MaybeUninit<u16>` (`2` B)
    - `+0x272`: `len : u16` (`2` B)
    - `+0x274`: trailing leaf padding (`4` B)
    - `+0x278`: `edges : [MaybeUninit<BoxedNode>; 12]` (`96` B, internal nodes only). -/
@[expose] def btreeLayout24x32 : BTreeNodeLayout where
  keySize := 24
  valSize := 32
  nodeAlign := 8
  valsOff := 0x000
  parentOff := 0x160
  keysOff := 0x168
  parentIdxOff := 0x270
  lenOff := 0x272
  padSegs := [(0x274, 4)]
  leafBytes := 0x278
  edgesOff := 0x278
  internalBytes := 0x2d8

theorem btreeLayout24x32_valid : btreeLayout24x32.Valid := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide⟩

theorem btreeLayout24x32_leafPartitionOk : btreeLayout24x32.leafPartitionOk = true := by
  decide

/-- Exact allocator byte size for a height-`h` node under `btreeLayout24x32`. -/
@[expose] def nodeAllocBytes24x32 (h : Nat) : Nat :=
  if h = 0 then 632 else 728

@[simp] theorem nodeAllocBytes24x32_zero : nodeAllocBytes24x32 0 = 632 := rfl

@[simp] theorem nodeAllocBytes24x32_succ (h : Nat) : nodeAllocBytes24x32 (h + 1) = 728 := rfl

theorem nodeAllocBytes24x32_ge_8 (h : Nat) : 8 ≤ nodeAllocBytes24x32 h := by
  unfold nodeAllocBytes24x32; split <;> omega

@[simp] theorem btreeLayout24x32_valPtr (p : BitVec 64) (i : Nat) :
    btreeLayout24x32.valPtr p i = p + BitVec.ofNat 64 (32 * i) := by
  simp [BTreeNodeLayout.valPtr, btreeLayout24x32]

@[simp] theorem btreeLayout24x32_parentPtr (p : BitVec 64) :
    btreeLayout24x32.parentPtr p = p + 0x160#64 := rfl

@[simp] theorem btreeLayout24x32_keyPtr (p : BitVec 64) (i : Nat) :
    btreeLayout24x32.keyPtr p i = p + BitVec.ofNat 64 (0x168 + 24 * i) := rfl

@[simp] theorem btreeLayout24x32_parentIdxPtr (p : BitVec 64) :
    btreeLayout24x32.parentIdxPtr p = p + 0x270#64 := rfl

@[simp] theorem btreeLayout24x32_lenPtr (p : BitVec 64) :
    btreeLayout24x32.lenPtr p = p + 0x272#64 := rfl

@[simp] theorem btreeLayout24x32_edgePtr (p : BitVec 64) (i : Nat) :
    btreeLayout24x32.edgePtr p i = p + BitVec.ofNat 64 (0x278 + 8 * i) := rfl

@[simp] theorem btreeLayout24x32_leafPadOwn (p : BitVec 64) :
    btreeLayout24x32.leafPadOwn p = ptsToUninit (p + 0x274#64) 4 := by
  simp [BTreeNodeLayout.leafPadOwn, BTreeNodeLayout.padSegsOwn, btreeLayout24x32, sepConj_emp]

@[simp] theorem btreeLayout24x32_internalPadOwn (p : BitVec 64) :
    btreeLayout24x32.internalPadOwn p = emp := by
  simp [BTreeNodeLayout.internalPadOwn, btreeLayout24x32, ptsToUninit_zero]

private theorem ptsTo_bupd_uninit_len {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
  spatial_ptsTo_bupd_uninit_0 Entails.rfl h rfl

private theorem ptsToU16_bupd_uninit (p : BitVec 64) (v : BitVec 16) :
    ptsToU16 p .full v ⊢ |==> ptsToUninit p 2 :=
  ptsTo_bupd_uninit_len (by simp)

/-! ## 2. 24-Byte (`16 + 8`) & 32-Byte (`16 + 16`) SIMD `ptsToU128` / `ptsToU64` Split/Join Helpers -/

theorem leBytes128_append_leBytes64_of_len24 {bs : List (BitVec 8)} (h : bs.length = 24) :
    AsmCore.leBytes128 (AsmCore.word128OfBytesLE bs 0) ++
      AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (l := bs.drop 16) (by simp [h]),
      List.take_append_drop]

theorem leBytes128_append_leBytes128_of_len32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    AsmCore.leBytes128 (AsmCore.word128OfBytesLE bs 0) ++
      AsmCore.leBytes128 (AsmCore.word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (l := bs.drop 16) (by simp [h]),
      List.take_append_drop]

/-- Split a `24`-byte `ptsTo` cell into a `16`-byte `ptsToU128` (`q` register) and an `8`-byte
    `ptsToU64` (`x` register) at `p + 16`. -/
theorem ptsTo_24_split_v128_u64 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU128 p .full (AsmCore.word128OfBytesLE bs 0) ∗
        ptsToU64 (p + 16#64) .full (AsmCore.word64OfBytesLE bs 16)) := by
  conv => lhs; rw [← leBytes128_append_leBytes64_of_len24 h]
  rw [ptsTo_append (by simp)]; rfl

/-- Join a `16`-byte `ptsToU128` at `p` and an `8`-byte `ptsToU64` at `p + 16` into a `24`-byte `ptsTo`. -/
theorem ptsTo_24_join_v128_u64 (p : BitVec 64) (lo : BitVec 128) (hi : BitVec 64) :
    (ptsToU128 p .full lo ∗ ptsToU64 (p + 16#64) .full hi) =
      ptsTo p .full (AsmCore.leBytes128 lo ++ AsmCore.leBytes64 hi) := by
  rw [ptsTo_append (by simp)]; rfl

/-- Split a `32`-byte `ptsTo` cell into two `16`-byte `ptsToU128` cells (`ldp q0, q1`). -/
theorem ptsTo_32_split_v128_v128 {p : BitVec 64} {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU128 p .full (AsmCore.word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) .full (AsmCore.word128OfBytesLE bs 16)) := by
  conv => lhs; rw [← leBytes128_append_leBytes128_of_len32 h]
  rw [ptsTo_append (by simp)]; rfl

/-- Join two `16`-byte `ptsToU128` cells at `p` and `p + 16` into a `32`-byte `ptsTo` (`stp q0, q1`). -/
theorem ptsTo_32_join_v128_v128 (p : BitVec 64) (lo hi : BitVec 128) :
    (ptsToU128 p .full lo ∗ ptsToU128 (p + 16#64) .full hi) =
      ptsTo p .full (AsmCore.leBytes128 lo ++ AsmCore.leBytes128 hi) := by
  rw [ptsTo_append (by simp)]; rfl

theorem ptsToUninit_24_split_v128_u64 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8) :=
  ptsToUninit_split p 16 8 (by decide)

theorem ptsToUninit_32_split_v128_v128 (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) :=
  ptsToUninit_split p 16 16 (by decide)

theorem ptsToU128_to_uninit (p : BitVec 64) (v : BitVec 128) :
    ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 :=
  ptsTo_bupd_uninit_len (by simp)

theorem ptsToU64_to_uninit (p : BitVec 64) (v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 :=
  ptsTo_bupd_uninit_len (by simp)

/-- Reclaim raw leaf slots plus parent header of a `btreeLayout24x32` node into `632` uninit bytes. -/
theorem btreeRawNodeSlotsAt_24x32_reclaim (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (valsBs keysBs : List (List (BitVec 8))) (len : Nat) :
    (BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr parentIdx? ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 nodePtr valsBs keysBs len) ⊢
      |==> ptsToUninit nodePtr 632 := by
  unfold BTreeParentHdrAt BTreeParentIdxAt BTreeRawNodeSlotsAt
  simp only [btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr,
    btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
  rw [sepConj_comm, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, _, hle, hklen, hallk, hvlen, hallv⟩ => ?_
  have hpidx : (match parentIdx? with
      | none => ptsToUninit (nodePtr + 0x270#64) 2
      | some idx => ptsToU16 (nodePtr + 0x270#64) .full (BitVec.ofNat 16 idx)) ⊢
      |==> ptsToUninit (nodePtr + 0x270#64) 2 := by
    cases parentIdx? with
    | none => exact bupd_intro _
    | some idx => exact ptsToU16_bupd_uninit (nodePtr + 0x270#64) (BitVec.ofNat 16 idx)
  have hkeys : ptsTo (nodePtr + BitVec.ofNat 64 0x168) .full keysBs.flatten ⊢
      |==> ptsToUninit (nodePtr + BitVec.ofNat 64 0x168) (24 * len) := by
    rw [← hklen]; exact ptsTo_allLen_to_uninit hallk
  have hvals : ptsTo (nodePtr + BitVec.ofNat 64 0x000) .full valsBs.flatten ⊢
      |==> ptsToUninit (nodePtr + BitVec.ofNat 64 0x000) (32 * len) := by
    rw [← hvlen]; exact ptsTo_allLen_to_uninit hallv
  have hstep := bupd_pair hkeys
    (bupd_pair (bupd_intro (ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * len)) (24 * (BTREE_CAPACITY - len))))
      (bupd_pair hvals
        (bupd_pair (bupd_intro (ptsToUninit (nodePtr + BitVec.ofNat 64 (0x000 + 32 * len)) (32 * (BTREE_CAPACITY - len))))
          (bupd_pair (ptsToU16_bupd_uninit (nodePtr + 0x272#64) (BitVec.ofNat 16 len))
            (bupd_pair (bupd_intro (ptsToUninit (nodePtr + 0x274#64) 4))
              (bupd_pair (ptsToU64_to_uninit (nodePtr + 0x160#64) parentPtr) hpidx))))))
  have hcap : len ≤ 11 := hle
  refine Entails.trans (Entails.of_eq (by
    simp only [btreeLayout24x32, sepConj_assoc]; rfl))
    (Entails.trans hstep (bupd_mono ?_))
  have h1 := ptsToUninit_remerge_eq (base := nodePtr)
    (addr2 := nodePtr + BitVec.ofNat 64 (32 * len))
    (m := 32 * len) (n := 32 * (BTREE_CAPACITY - len)) (outCap := 352)
    (by decide) rfl (by change 32 * len + 32 * (11 - len) = 352; omega)
  have h2 := ptsToUninit_remerge_eq (base := nodePtr + 0x168#64)
    (addr2 := nodePtr + BitVec.ofNat 64 (0x168 + 24 * len))
    (m := 24 * len) (n := 24 * (BTREE_CAPACITY - len)) (outCap := 264)
    (by decide) (by rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp)
    (by change 24 * len + 24 * (11 - len) = 264; omega)
  have ha := ptsToUninit_split nodePtr 0x160 8 (by decide)
  have hb := ptsToUninit_split nodePtr 0x168 264 (by decide)
  have hc := ptsToUninit_split nodePtr 0x270 2 (by decide)
  have hd := ptsToUninit_split nodePtr 0x272 2 (by decide)
  have he := ptsToUninit_split nodePtr 0x274 4 (by decide)
  change _ ⊢ ptsToUninit nodePtr (0x274 + 4)
  rw [he, hd, hc, hb, ha, ← h1, ← h2]
  simp only [BitVec.add_zero, Nat.zero_add]
  sep_perm

/-- Reclaim raw internal-node slots (`parent` hdr + leaf body + edge slots) into `728` uninit bytes. -/
theorem btreeRawInternalSlotsAt_24x32_reclaim (nodePtr parentPtr : BitVec 64)
    (parentIdx? : Option Nat) (valsBs keysBs : List (List (BitVec 8))) (len : Nat)
    (edgePtrs : List (BitVec 64)) :
    (BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr parentIdx? ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 nodePtr valsBs keysBs len ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 nodePtr edgePtrs) ⊢
      |==> ptsToUninit nodePtr 728 := by
  have hleaf := btreeRawNodeSlotsAt_24x32_reclaim nodePtr parentPtr parentIdx? valsBs keysBs len
  have hedges : BTreeRawEdgesSlotsAt btreeLayout24x32 nodePtr edgePtrs ⊢
      |==> ptsToUninit (nodePtr + 0x278#64) 96 := by
    unfold BTreeRawEdgesSlotsAt
    simp only [btreeLayout24x32_internalPadOwn, emp_sepConj]
    refine pure_sepConj_elim_left fun ⟨_, hle⟩ => ?_
    have h1 : ptsTo (nodePtr + BitVec.ofNat 64 0x278) .full
        (edgePtrs.map AsmCore.leBytes64).flatten ⊢
        |==> ptsToUninit (nodePtr + BitVec.ofNat 64 0x278) (8 * edgePtrs.length) := by
      simpa [List.length_map] using ptsTo_allLen_to_uninit (allLen_map_leBytes64 edgePtrs)
    refine Entails.trans (bupd_pair h1 (bupd_intro _)) (bupd_mono ?_)
    have hcap : edgePtrs.length ≤ 12 := hle
    have hm := ptsToUninit_remerge_eq (base := nodePtr + 0x278#64)
      (addr2 := nodePtr + BitVec.ofNat 64 (0x278 + 8 * edgePtrs.length))
      (m := 8 * edgePtrs.length) (n := 8 * (BTREE_MAX_EDGES - edgePtrs.length)) (outCap := 96)
      (by decide) (by rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp)
      (by change 8 * edgePtrs.length + 8 * (12 - edgePtrs.length) = 96; omega)
    exact Entails.of_eq hm
  refine Entails.trans (Entails.of_eq (by sep_perm))
    (Entails.trans (bupd_pair hleaf hedges) (bupd_mono ?_))
  exact Entails.of_eq (ptsToUninit_split nodePtr 632 96 (by decide)).symm

/-! ## 3. Raw-Slot Machine Contracts (`bulk_steal_left`, `bulk_steal_right`, `merge_tracking_child_edge`) -/

/-- Raw-slot `AbiSpec` for `BalancingContext<K, V>::bulk_steal_left(&mut self, count)` (`24x32`,
    `x0 = ctxPtr`, `x1 = count`, `stackNeed = 288`), independent of `(K, V, keyHeap, valHeap)`. -/
@[expose] def btreeMap24x32BulkStealLeftRawSpec
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) : AbiSpec where
  stackNeed := 288
  pre := fun rb =>
    ⌜rb.x0 = ctxPtr ∧ rb.x1 = BitVec.ofNat 64 count ∧
      1 ≤ count ∧ count ≤ lKeys.length ∧
      rKeys.length + count ≤ BTREE_CAPACITY ∧ lKeys.length ≤ BTREE_CAPACITY ∧
      leftEdgeIdx < BTREE_CAPACITY ∧ childH + 1 < 2 ^ 64 ∧
      sepK.length = 24 ∧ sepV.length = 32⌝ ∗
    BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
    ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sepK ∗
    ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sepV ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lVals lKeys lKeys.length ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗
    (if childH = 0 then emp else
      ⌜lEdges.length = lKeys.length + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
      BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length - count + 1)
        (lEdges.drop (lKeys.length - count + 1)) ∗
      BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges)
  post := fun _ _ =>
    BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
    ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full
      (lKeys.getD (lKeys.length - count) []) ∗
    ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full
      (lVals.getD (lKeys.length - count) []) ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
      (bslNewLeft lVals count) (bslNewLeft lKeys count) (lKeys.length - count) ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr
      (bslNewRight lVals sepV rVals count) (bslNewRight lKeys sepK rKeys count)
      (rKeys.length + count) ∗
    (if childH = 0 then emp else
      BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bslNewLeftEdges lEdges count) ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bslNewRightEdges lEdges rEdges count) ∗
      BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (bslNewRightEdges lEdges rEdges count))

/-- V2 `CallSpec` counterpart of `btreeMap24x32BulkStealLeftRawSpec`. -/
@[expose] def btreeMap24x32BulkStealLeftRawCallSpec
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) : CallSpec :=
  CallSpec.ofAbiSpec (.c 2 0 288)
    (btreeMap24x32BulkStealLeftRawSpec ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
      sepK sepV lVals lKeys rVals rKeys lEdges rEdges count)

/-- Raw-slot `AbiSpec` for `BalancingContext<K, V>::bulk_steal_right(&mut self, count)` (`24x32`,
    `x0 = ctxPtr`, `x1 = count`, `stackNeed = 256`), independent of `(K, V, keyHeap, valHeap)`.
    Requires `childH = 0 ∨ count ≤ 5` matching LLVM's 5-way unrolled stolen-child parent fixup. -/
@[expose] def btreeMap24x32BulkStealRightRawSpec
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = ctxPtr ∧ rb.x1 = BitVec.ofNat 64 count ∧
      1 ≤ count ∧ count ≤ rKeys.length ∧
      lKeys.length + count ≤ BTREE_CAPACITY ∧ rKeys.length ≤ BTREE_CAPACITY ∧
      (childH = 0 ∨ count ≤ 5) ∧
      leftEdgeIdx < BTREE_CAPACITY ∧ childH + 1 < 2 ^ 64 ∧
      sepK.length = 24 ∧ sepV.length = 32⌝ ∗
    BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
    ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sepK ∗
    ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sepV ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lVals lKeys lKeys.length ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗
    (if childH = 0 then emp else
      ⌜lEdges.length = lKeys.length + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
      BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges)
  post := fun _ _ =>
    BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
    ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full (rKeys.getD (count - 1) []) ∗
    ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full (rVals.getD (count - 1) []) ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
      (bsrNewLeft lVals sepV rVals count) (bsrNewLeft lKeys sepK rKeys count)
      (lKeys.length + count) ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr
      (bsrNewRight rVals count) (bsrNewRight rKeys count) (rKeys.length - count) ∗
    (if childH = 0 then emp else
      BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bsrNewLeftEdges lEdges rEdges count) ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bsrNewRightEdges rEdges count) ∗
      BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length + 1) (rEdges.take count) ∗
      BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (rEdges.drop count))

/-- V2 `CallSpec` counterpart of `btreeMap24x32BulkStealRightRawSpec`. -/
@[expose] def btreeMap24x32BulkStealRightRawCallSpec
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) : CallSpec :=
  CallSpec.ofAbiSpec (.c 2 0 256)
    (btreeMap24x32BulkStealRightRawSpec ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
      sepK sepV lVals lKeys rVals rKeys lEdges rEdges count)

/-- Raw-slot `AbiSpec` for `BalancingContext<K, V>::merge_tracking_child_edge` (`24x32`,
    `x0 = ctxPtr`, `x1 = isRight`, `x2 = trackedIdx`, `x8 = sretPtr`,
    `stackNeed = 176 + deallocOps.deallocStackNeed`), independent of `(K, V, keyHeap, valHeap)`. -/
@[expose] def btreeMap24x32MergeTrackingRawSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (ctxPtr sretPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (isRight : Bool) (trackedIdx : Nat)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (pEdges lEdges rEdges : List (BitVec 64)) (b0 : B) : AbiSpec where
  stackNeed := 176 + deallocOps.deallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = ctxPtr ∧
      rb.x1 = (if isRight then 1#64 else 0#64) ∧
      rb.x2 = BitVec.ofNat 64 trackedIdx ∧
      rb.x8 = sretPtr ∧
      leftEdgeIdx < pKeys.length ∧ pKeys.length ≤ BTREE_CAPACITY ∧
      lKeys.length + 1 + rKeys.length ≤ BTREE_CAPACITY ∧
      trackedIdx ≤ (if isRight then rKeys.length else lKeys.length) ∧
      childH + 1 < 2 ^ 64 ∧
      pEdges.length = pKeys.length + 1 ∧
      pEdges[leftEdgeIdx]? = some leftPtr ∧
      pEdges[leftEdgeIdx + 1]? = some rightPtr ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
    ptsToUninit sretPtr 24 ∗
    deallocOps.pool b0 ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr pVals pKeys pKeys.length ∗
    BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr pEdges ∗
    BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 2) (pEdges.drop (leftEdgeIdx + 2)) ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lVals lKeys lKeys.length ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗
    BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (leftEdgeIdx + 1)) ∗
    deallocOps.block rightPtr (nodeAllocBytes24x32 childH) ∗
    (if childH = 0 then emp else
      ⌜lEdges.length = lKeys.length + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
      BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges)
  post := fun _ _ =>
    ∃ₛ b1 : B,
      ⌜deallocOps.deallocStep b0 (nodeAllocBytes24x32 childH) b1⌝ ∗
      deallocOps.pool b1 ∗
      BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
      BTreeMergeTrackingSretAt sretPtr leftPtr childH
        ((if isRight then lKeys.length + 1 else 0) + trackedIdx) ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr
        (mtNewParent pVals leftEdgeIdx) (mtNewParent pKeys leftEdgeIdx) (pKeys.length - 1) ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr (mtNewParentEdges pEdges leftEdgeIdx) ∗
      BTreeParentHdrsAt btreeLayout24x32 parentPtr (leftEdgeIdx + 1) (pEdges.drop (leftEdgeIdx + 2)) ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
        (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals)
        (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys)
        (lKeys.length + 1 + rKeys.length) ∗
      (if childH = 0 then emp else
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lEdges rEdges) ∗
        BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length + 1) rEdges)

/-- V2 `CallSpec` counterpart of `btreeMap24x32MergeTrackingRawSpec`. -/
@[expose] def btreeMap24x32MergeTrackingRawCallSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (ctxPtr sretPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (isRight : Bool) (trackedIdx : Nat)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (pEdges lEdges rEdges : List (BitVec 64)) (b0 : B) : CallSpec :=
  CallSpec.ofAbiSpec (.sret 3 (176 + deallocOps.deallocStackNeed))
    (btreeMap24x32MergeTrackingRawSpec deallocOps ctxPtr sretPtr parentPtr leftEdgeIdx childH
      leftPtr rightPtr isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0)

/-! ## 4. High-Level KV-Node Ownership & Contracts (`*Spec` / `*CallSpec`) -/

/-- Body ownership of an internal KV node with explicit child pointer list `edgePtrs`
    (matching `BTreeNodeBodyKV ... (.internal entries children)` without hiding `edgePtrs`). -/
@[expose] def BTreeInternalBodyKV {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (nodePtr : BitVec 64) (entries : List (K × V))
    (edgePtrs : List (BitVec 64)) (children : List (BTreeNode K V)) : SepProp :=
  ∃ₛ (valsBs keysBs : List (List (BitVec 8))),
    ⌜edgePtrs.length = children.length ∧ children.length = entries.length + 1⌝ ∗
    block nodePtr L.internalBytes ∗
    BTreeRawNodeSlotsAt L nodePtr valsBs keysBs entries.length ∗
    BTreeRawEdgesSlotsAt L nodePtr edgePtrs ∗
    HeapElemsOwn keyHeap keysBs (entries.map Prod.fst) ∗
    HeapElemsOwn valHeap valsBs (entries.map Prod.snd) ∗
    BTreeChildrenOwnKV block L keyHeap valHeap nodePtr 0 edgePtrs children

theorem btreeInternalBodyKV_to_nodeBodyKV {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (nodePtr : BitVec 64) (entries : List (K × V))
    (edgePtrs : List (BitVec 64)) (children : List (BTreeNode K V)) :
    BTreeInternalBodyKV block L keyHeap valHeap nodePtr entries edgePtrs children ⊢
      BTreeNodeBodyKV block L keyHeap valHeap nodePtr (.internal entries children) := by
  rw [btreeNodeBodyKV_internal_eq]; unfold BTreeInternalBodyKV
  refine sepExists_elim fun valsBs => sepExists_elim fun keysBs => ?_
  refine Entails.trans ?_ (sepExists_intro _ valsBs)
  refine Entails.trans ?_ (sepExists_intro _ keysBs)
  refine Entails.trans ?_ (sepExists_intro _ edgePtrs)
  exact Entails.rfl

/-- Complete KV spatial context for `bulk_steal_left` / `bulk_steal_right` (`24x32`):
    holds the `56`-byte `BalancingContext` header, the parent separator key (`24` B) and value
    (`32` B) via `relocRep`, and `BTreeNodeBodyKV` for both sibling subtrees at height `childH`. -/
@[expose] def BTreeMap24x32BalancingCtxKVAt {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : K × V)
    (left right : BTreeNode K V) : SepProp :=
  ⌜leftEdgeIdx < BTREE_CAPACITY ∧ childH + 1 < 2 ^ 64 ∧
    (childH = 0 → left.isLeaf = true ∧ right.isLeaf = true) ∧
    (0 < childH → left.isLeaf = false ∧ right.isLeaf = false) ∧
    BTreeHeightWf childH left ∧ BTreeHeightWf childH right⌝ ∗
  BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
  relocRep 24 keyHeap (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) sep.1 ∗
  relocRep 32 valHeap (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) sep.2 ∗
  BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap leftPtr left ∗
  BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap rightPtr right

/-- High-level KV `AbiSpec` for `BalancingContext<K, V>::bulk_steal_left(&mut self, count)` (`24x32`). -/
@[expose] def btreeMap24x32BulkStealLeftSpec {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : K × V)
    (left right : BTreeNode K V) (count : Nat) : AbiSpec where
  stackNeed := 288
  pre := fun rb =>
    ⌜rb.x0 = ctxPtr ∧ rb.x1 = BitVec.ofNat 64 count ∧
      1 ≤ count ∧ count ≤ left.entries.length ∧
      right.entries.length + count ≤ BTREE_CAPACITY⌝ ∗
    BTreeMap24x32BalancingCtxKVAt block keyHeap valHeap
      ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right
  post := fun _ _ =>
    match stealFromLeft count left sep right with
    | some (left', sep', right') =>
        BTreeMap24x32BalancingCtxKVAt block keyHeap valHeap
          ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep' left' right'
    | none => ⌜False⌝

/-- V2 `CallSpec` counterpart of `btreeMap24x32BulkStealLeftSpec`. -/
@[expose] def btreeMap24x32BulkStealLeftCallSpec {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : K × V)
    (left right : BTreeNode K V) (count : Nat) : CallSpec :=
  CallSpec.ofAbiSpec (.c 2 0 288)
    (btreeMap24x32BulkStealLeftSpec block keyHeap valHeap
      ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right count)

/-- High-level KV `AbiSpec` for `BalancingContext<K, V>::bulk_steal_right(&mut self, count)` (`24x32`). -/
@[expose] def btreeMap24x32BulkStealRightSpec {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : K × V)
    (left right : BTreeNode K V) (count : Nat) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = ctxPtr ∧ rb.x1 = BitVec.ofNat 64 count ∧
      1 ≤ count ∧ (childH = 0 ∨ count ≤ 5) ∧
      count ≤ right.entries.length ∧
      left.entries.length + count ≤ BTREE_CAPACITY⌝ ∗
    BTreeMap24x32BalancingCtxKVAt block keyHeap valHeap
      ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right
  post := fun _ _ =>
    match stealFromRight count left sep right with
    | some (left', sep', right') =>
        BTreeMap24x32BalancingCtxKVAt block keyHeap valHeap
          ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep' left' right'
    | none => ⌜False⌝

/-- V2 `CallSpec` counterpart of `btreeMap24x32BulkStealRightSpec`. -/
@[expose] def btreeMap24x32BulkStealRightCallSpec {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : K × V)
    (left right : BTreeNode K V) (count : Nat) : CallSpec :=
  CallSpec.ofAbiSpec (.c 2 0 256)
    (btreeMap24x32BulkStealRightSpec block keyHeap valHeap
      ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right count)

/-- High-level KV `AbiSpec` for `BalancingContext<K, V>::merge_tracking_child_edge` (`24x32`),
    merging `left ++ sep :: right` into `leftPtr` inside `parentPtr`'s `BTreeInternalBodyKV`
    and deallocating `rightPtr`. -/
@[expose] def btreeMap24x32MergeTrackingSpec {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr sretPtr parentPtr : BitVec 64)
    (pLks pRks : List (K × V)) (pLps pRps : List (BitVec 64)) (pLcs pRcs : List (BTreeNode K V))
    (leftPtr rightPtr : BitVec 64) (left : BTreeNode K V) (sep : K × V) (right : BTreeNode K V)
    (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (b0 : B) : AbiSpec where
  stackNeed := 176 + deallocOps.deallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = ctxPtr ∧
      rb.x1 = (if isRight then 1#64 else 0#64) ∧
      rb.x2 = BitVec.ofNat 64 edgeIdx ∧
      rb.x8 = sretPtr ∧
      edgeIdx ≤ (if isRight then right.entries.length else left.entries.length) ∧
      left.entries.length + 1 + right.entries.length ≤ BTREE_CAPACITY ∧
      pLps.length = pLks.length ∧ pLcs.length = pLks.length ∧
      pRps.length = pRks.length ∧ pRcs.length = pRks.length ∧
      (childH = 0 → left.isLeaf = true ∧ right.isLeaf = true) ∧
      (0 < childH → left.isLeaf = false ∧ right.isLeaf = false) ∧
      childH + 1 < 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
    ptsToUninit sretPtr 24 ∗
    BTreeInternalBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr
      (pLks ++ sep :: pRks) (pLps ++ leftPtr :: rightPtr :: pRps)
      (pLcs ++ left :: right :: pRcs) ∗
    deallocOps.pool b0
  post := fun _ _ =>
    ∃ₛ (merged : BTreeNode K V) (newEdgeIdx : Nat) (b1 : B),
      ⌜mergeTrackingChildEdge left sep right isRight edgeIdx = some (merged, newEdgeIdx) ∧
        deallocOps.deallocStep b0 (nodeAllocBytes24x32 childH) b1⌝ ∗
      BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
      BTreeMergeTrackingSretAt sretPtr leftPtr childH newEdgeIdx ∗
      BTreeInternalBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr
        (pLks ++ pRks) (pLps ++ leftPtr :: pRps) (pLcs ++ merged :: pRcs) ∗
      deallocOps.pool b1

/-- V2 `CallSpec` counterpart of `btreeMap24x32MergeTrackingSpec`. -/
@[expose] def btreeMap24x32MergeTrackingCallSpec {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr sretPtr parentPtr : BitVec 64)
    (pLks pRks : List (K × V)) (pLps pRps : List (BitVec 64)) (pLcs pRcs : List (BTreeNode K V))
    (leftPtr rightPtr : BitVec 64) (left : BTreeNode K V) (sep : K × V) (right : BTreeNode K V)
    (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (b0 : B) : CallSpec :=
  CallSpec.ofAbiSpec (.sret 3 (176 + deallocOps.deallocStackNeed))
    (btreeMap24x32MergeTrackingSpec deallocOps keyHeap valHeap ctxPtr sretPtr parentPtr
      pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx b0)

/-- Exact `80`-byte `sret` output `((K, V), Handle<NodeRef<Mut, K, V, Leaf>, Edge>)` written to
    `x8` by `remove_leaf_kv<K, V>` (`24x32`):
    - `+0x00`: `remK` (`24` B via `relocRep 24 keyHeap`)
    - `+0x18`: `remV` (`32` B via `relocRep 32 valHeap`)
    - `+0x38`: `RustBTreeLeafHandleAt` (`24` B: `newLeafPtr`, `height = 0`, `newEdgeIdx`). -/
@[expose] def BTreeMap24x32RemoveOutAt {K V : Type}
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (sretPtr : BitVec 64) (remK : K) (remV : V)
    (newLeafPtr : BitVec 64) (height newEdgeIdx : Nat) : SepProp :=
  relocRep 24 keyHeap sretPtr remK ∗
  relocRep 32 valHeap (sretPtr + 0x18#64) remV ∗
  RustBTreeLeafHandleAt (sretPtr + 0x38#64) newLeafPtr height newEdgeIdx

/-- Reclaim raw `80`-byte `remove_leaf_kv` `sret` slots (`24` B key + `32` B val + `24` B handle)
    into `ptsToUninit sretPtr 80`. -/
theorem btreeMap24x32RemoveOutRaw_to_uninit (sretPtr newLeafPtr : BitVec 64)
    (kbs vbs : List (BitVec 8)) (hk : kbs.length = 24) (hv : vbs.length = 32)
    (height newEdgeIdx : Nat) :
    (ptsTo sretPtr .full kbs ∗ ptsTo (sretPtr + 0x18#64) .full vbs ∗
      RustBTreeLeafHandleAt (sretPtr + 0x38#64) newLeafPtr height newEdgeIdx) ⊢
      |==> ptsToUninit sretPtr 80 := by
  refine Entails.trans
    (bupd_pair (ptsTo_bupd_uninit_len hk)
      (bupd_pair (ptsTo_bupd_uninit_len hv)
        (rustBTreeLeafHandleAt_to_uninit (sretPtr + 0x38#64) newLeafPtr height newEdgeIdx)))
    (bupd_mono ?_)
  have h1 := ptsToUninit_split sretPtr 24 32 (by decide)
  have h2 := ptsToUninit_split sretPtr 56 24 (by decide)
  change _ ⊢ ptsToUninit sretPtr (56 + 24)
  rw [h2, h1]; sep_perm

/-- Reclaim `BTreeMap24x32RemoveOutAt`'s `80`-byte inline `sret` buffer into `ptsToUninit sretPtr 80`,
    retaining the detached out-of-line heap ownership `keyHeap` and `valHeap`. -/
theorem btreeMap24x32RemoveOutAt_to_uninit {K V : Type}
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (sretPtr : BitVec 64) (remK : K) (remV : V)
    (newLeafPtr : BitVec 64) (height newEdgeIdx : Nat) :
    BTreeMap24x32RemoveOutAt keyHeap valHeap sretPtr remK remV newLeafPtr height newEdgeIdx ⊢
      |==> (ptsToUninit sretPtr 80 ∗
        ∃ₛ (kbs vbs : List (BitVec 8)), ⌜kbs.length = 24 ∧ vbs.length = 32⌝ ∗
          keyHeap kbs remK ∗ valHeap vbs remV) := by
  unfold BTreeMap24x32RemoveOutAt relocRep
  rw [sepExists_sepConj_left]; refine sepExists_elim fun kbs => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hk => ?_
  refine Entails.trans (Entails.of_eq (by sep_perm : _ =
    ((∃ₛ vbs, ⌜vbs.length = 32⌝ ∗ ptsTo (sretPtr + 0x18#64) .full vbs ∗ valHeap vbs remV) ∗
      ptsTo sretPtr .full kbs ∗ keyHeap kbs remK ∗
      RustBTreeLeafHandleAt (sretPtr + 0x38#64) newLeafPtr height newEdgeIdx))) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun vbs => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hv => ?_
  refine Entails.trans (Entails.of_eq (by sep_perm : _ =
    ((ptsTo sretPtr .full kbs ∗ ptsTo (sretPtr + 0x18#64) .full vbs ∗
      RustBTreeLeafHandleAt (sretPtr + 0x38#64) newLeafPtr height newEdgeIdx) ∗
      (keyHeap kbs remK ∗ valHeap vbs remV)))) ?_
  refine Entails.trans
    (bupd_pair (btreeMap24x32RemoveOutRaw_to_uninit sretPtr newLeafPtr kbs vbs hk hv height newEdgeIdx)
      (bupd_intro _)) (bupd_mono ?_)
  refine sepConj_mono Entails.rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ kbs)
  refine Entails.trans ?_ (sepExists_intro _ vbs)
  exact pure_sepConj_intro_left ⟨hk, hv⟩ Entails.rfl

/-- Complete KV spatial context for `remove_leaf_kv<K, V>` (`24x32`): owns the `24`-byte input
    leaf KV handle (`x0`), the `1`-byte emptied-internal-root flag (`x1`), the `80`-byte `sret`
    slot (`x8`), the focused leaf node, and the innermost-first upward zipper `z` up to `rootPtr`. -/
@[expose] def BTreeMap24x32RemoveCtxAt {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V))
    (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) : SepProp :=
  ⌜idx < leafEntries.length ∧
    z.length + 1 < 2 ^ 64 ∧
    sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 80 ≤ 2 ^ 64⌝ ∗
  RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
  ptsToU8 flagPtr .full flagByte ∗
  ptsToUninit sretPtr 80 ∗
  BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap
    leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf leafEntries) ∗
  BTreeZipSegOwnKV block btreeLayout24x32 keyHeap valHeap
    leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z

/-- Post-`remove_leaf_kv` well-formedness of the root node `t'` at height `h`:
    when `rootEmpty = false`, `t'` is a valid root of height `h`; when `rootEmpty = true`,
    `h > 0` and `t' = .internal [] [soleChild]` is an emptied internal root ready for caller
    `collapseRoot`. Definitionally identical to `Collections.BTreeRemovePostWf`. -/
@[expose] def BTreeMapRemovePostWf {K V : Type} (h : Nat) (rootEmpty : Bool)
    (t' : BTreeNode K V) : Prop :=
  if rootEmpty then
    ∃ soleChild : BTreeNode K V,
      t' = .internal [] [soleChild] ∧
      0 < h ∧
      BTreeLenWf false soleChild ∧
      BTreeHeightWf (h - 1) soleChild
  else
    BTreeLenWf true t' ∧ BTreeHeightWf h t'

/-- Collapsing a post-removal tree `t'` satisfying `BTreeMapRemovePostWf` and `BTreeSorted`
    yields a valid `BTreeRootInv` root. -/
theorem BTreeMapRemovePostWf.collapseRoot_inv {K V : Type} (ord : StrictOrder K)
    {h : Nat} {rootEmpty : Bool} {t' : BTreeNode K V}
    (hwf : BTreeMapRemovePostWf h rootEmpty t') (hsort : BTreeSorted ord t') :
    BTreeRootInv ord (collapseRoot (.root h t')) := by
  unfold BTreeMapRemovePostWf at hwf
  cases rootEmpty with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hwf
    rcases hwf with ⟨hlen, hht⟩
    cases h with
    | zero => exact ⟨hlen, hht, hsort⟩
    | succ h' =>
      cases t' with
      | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hht)
      | internal es cs =>
        rw [btreeLenWf_internal_iff] at hlen
        cases es with
        | nil => simp [List.length] at hlen
        | cons _ _ => exact ⟨by rw [btreeLenWf_internal_iff]; exact hlen, hht, hsort⟩
  | true =>
    simp only [↓reduceIte] at hwf
    rcases hwf with ⟨sole, rfl, hpos, hlen, hht⟩
    cases h with
    | zero => omega
    | succ h' =>
      simp only [collapseRoot, BTreeRootInv, BTreeInv, Nat.add_sub_cancel] at hht ⊢
      have hsortSole : BTreeSorted ord sole := by
        simpa [BTreeSorted, BTreeNode.toList_internal, interleaveEntries] using hsort
      have hlenRoot : BTreeLenWf true sole := by
        cases sole with
        | leaf es =>
          rw [btreeLenWf_leaf_iff] at hlen ⊢
          exact ⟨trivial, hlen.2⟩
        | internal es cs =>
          rw [btreeLenWf_internal_iff] at hlen ⊢
          rcases hlen with ⟨h1, h2, h3, h4⟩
          refine ⟨?_, h2, h3, h4⟩
          simp only [BTREE_MIN_LEN, BTREE_B, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          omega
      exact ⟨hlenRoot, hht, hsortSole⟩

/-- Postcondition for `remove_leaf_kv<K, V>` (`24x32`): writes `((remK, remV), newLeafEdge)` into
    `sretPtr`, sets `*flagPtr := 1#8` iff an internal root dropped to `0` keys (`rootEmpty = true`,
    leaving `BTreeMapRemovePostWf z.length true t'`), preserves both the exact plugged `toList` / `size`
    and the tracked leaf-edge prefix/suffix split across the rebalanced zipper `(newLeafEntries, newZ)`,
    and threads node deallocations via `BTreeFreeReach`. -/
@[expose] def BTreeMap24x32RemovePostKV {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V))
    (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B) : SepProp :=
  ∃ₛ (remK : K) (remV : V) (newLeafPtr : BitVec 64) (newLeafEntries : List (K × V))
     (newEdgeIdx : Nat) (newZ : List (BTreeZipPtrFrame K V))
     (rootEmpty : Bool) (b' : B),
    let t' := BTreeZipper.plug (newZ.map BTreeZipPtrFrame.toPure) (.leaf newLeafEntries)
    ⌜leafEntries[idx]? = some (remK, remV) ∧
      t'.toList =
        (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf (leafEntries.eraseIdx idx))).toList ∧
      t'.size + 1 =
        (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size ∧
      BTreeMapRemovePostWf z.length rootEmpty t' ∧
      newZ.length = z.length ∧
      newLeafPtr ≠ 0#64 ∧
      newEdgeIdx ≤ newLeafEntries.length ∧
      BTreeZipper.leftToList (newZ.map BTreeZipPtrFrame.toPure) ++ newLeafEntries.take newEdgeIdx =
        BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++ leafEntries.take idx ∧
      newLeafEntries.drop newEdgeIdx ++ BTreeZipper.rightToList (newZ.map BTreeZipPtrFrame.toPure) =
        leafEntries.drop (idx + 1) ++ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure) ∧
      BTreeFreeReach deallocOps.deallocStep b0 b'⌝ ∗
    RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
    ptsToU8 flagPtr .full (if rootEmpty then 1#8 else flagByte) ∗
    BTreeMap24x32RemoveOutAt keyHeap valHeap sretPtr remK remV newLeafPtr 0 newEdgeIdx ∗
    BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
      newLeafPtr (zipHoleParent 0#64 newZ) (zipHoleParentIdx none newZ) (.leaf newLeafEntries) ∗
    BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
      newLeafPtr (zipHoleParent 0#64 newZ) (zipHoleParentIdx none newZ) rootPtr 0#64 none newZ ∗
    deallocOps.pool b'

/-- Plug the post-removal leaf and upward zipper in `BTreeMap24x32RemovePostKV` back into whole-root
    `BTreeNodeOwnKV` ownership at `rootPtr`. -/
theorem btreeMap24x32RemovePostKV_plug {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V))
    (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B) :
    BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
      handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0 ⊢
      ∃ₛ (remK : K) (remV : V) (t' : BTreeNode K V) (newLeafPtr : BitVec 64)
         (newEdgeIdx : Nat) (rootEmpty : Bool) (b' : B),
        ⌜leafEntries[idx]? = some (remK, remV) ∧
          t'.toList =
            (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf (leafEntries.eraseIdx idx))).toList ∧
          t'.size + 1 =
            (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)).size ∧
          BTreeMapRemovePostWf z.length rootEmpty t' ∧
          newLeafPtr ≠ 0#64 ∧
          BTreeFreeReach deallocOps.deallocStep b0 b'⌝ ∗
        RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
        ptsToU8 flagPtr .full (if rootEmpty then 1#8 else flagByte) ∗
        BTreeMap24x32RemoveOutAt keyHeap valHeap sretPtr remK remV newLeafPtr 0 newEdgeIdx ∗
        BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap rootPtr 0#64 none t' ∗
        deallocOps.pool b' := by
  unfold BTreeMap24x32RemovePostKV
  refine sepExists_elim fun remK => sepExists_elim fun remV =>
    sepExists_elim fun newLeafPtr => sepExists_elim fun newLeafEntries =>
    sepExists_elim fun newEdgeIdx => sepExists_elim fun newZ =>
    sepExists_elim fun rootEmpty => sepExists_elim fun b' => ?_
  refine pure_sepConj_elim_left fun ⟨hget, htoList, hsize, hwf, _, hne, _, _, _, hfree⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ remK)
  refine Entails.trans ?_ (sepExists_intro _ remV)
  refine Entails.trans ?_ (sepExists_intro _ (BTreeZipper.plug (newZ.map BTreeZipPtrFrame.toPure) (.leaf newLeafEntries)))
  refine Entails.trans ?_ (sepExists_intro _ newLeafPtr)
  refine Entails.trans ?_ (sepExists_intro _ newEdgeIdx)
  refine Entails.trans ?_ (sepExists_intro _ rootEmpty)
  refine Entails.trans ?_ (sepExists_intro _ b')
  refine pure_sepConj_intro_left ⟨hget, htoList, hsize, hwf, hne, hfree⟩ ?_
  have hplug := btreeZipSegOwnKV_plug deallocOps.block btreeLayout24x32 keyHeap valHeap
    rootPtr 0#64 none newZ newLeafPtr (zipHoleParent 0#64 newZ) (zipHoleParentIdx none newZ)
    (.leaf newLeafEntries)
  refine Entails.trans (Entails.of_eq (by sep_perm : _ =
    (RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
      ptsToU8 flagPtr .full (if rootEmpty then 1#8 else flagByte) ∗
      BTreeMap24x32RemoveOutAt keyHeap valHeap sretPtr remK remV newLeafPtr 0 newEdgeIdx ∗
      (BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        newLeafPtr (zipHoleParent 0#64 newZ) (zipHoleParentIdx none newZ) (.leaf newLeafEntries) ∗
       BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        newLeafPtr (zipHoleParent 0#64 newZ) (zipHoleParentIdx none newZ) rootPtr 0#64 none newZ) ∗
      deallocOps.pool b'))) ?_
  exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono hplug Entails.rfl)))

/-- High-level KV `AbiSpec` for `Handle<NodeRef<Mut, K, V, Leaf>, KV>::remove_leaf_kv` (`24x32`,
    `x0 = handlePtr`, `x1 = flagPtr`, `x8 = sretPtr`,
    `stackNeed = Nat.max 704 (592 + deallocOps.deallocStackNeed)`). -/
@[expose] def btreeMap24x32RemoveLeafKvSpec {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V))
    (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B) : AbiSpec where
  stackNeed := Nat.max 704 (592 + deallocOps.deallocStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = handlePtr ∧ rb.x1 = flagPtr ∧ rb.x8 = sretPtr ∧
      BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) ∧
      BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure) ∧
      (if z.isEmpty then BTreeLenWf true (.leaf leafEntries)
       else BTreeLenWf false (.leaf leafEntries))⌝ ∗
    BTreeMap24x32RemoveCtxAt deallocOps.block keyHeap valHeap
      handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte ∗
    deallocOps.pool b0
  post := fun _ _ =>
    BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
      handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0

/-- V2 `CallSpec` counterpart of `btreeMap24x32RemoveLeafKvSpec`. -/
@[expose] def btreeMap24x32RemoveLeafKvCallSpec {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V))
    (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B) : CallSpec :=
  CallSpec.ofAbiSpec (.sret 2 (Nat.max 704 (592 + deallocOps.deallocStackNeed)))
    (btreeMap24x32RemoveLeafKvSpec deallocOps keyHeap valHeap
      handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0)

/-! ## 5. Raw → KV Lifting Lemmas -/

private theorem abiCallOk_exists_frame {α : Type} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    {kvSpec : AbiSpec} {rawSpec : α → AbiSpec} {P : α → Prop} {F : α → SepProp}
    (hneed : ∀ a, (rawSpec a).stackNeed ≤ kvSpec.stackNeed)
    (hpre : ∀ rb, kvSpec.pre rb ⊢ ∃ₛ a : α, ⌜P a⌝ ∗ (rawSpec a).pre rb ∗ F a)
    (hpost : ∀ a rb rb', P a → ((rawSpec a).post rb rb' ∗ F a) ⊢ kvSpec.post rb rb')
    (hraw : ∀ a, P a → AbiCallOk onExit entry ctx (rawSpec a)) :
    AbiCallOk onExit entry ctx kvSpec := by
  intro rb cap hsp hcap
  refine Reaches.conseq
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hpre rb))))
    (fun _ => Entails.rfl) ?_
  refine Reaches.conseq (Entails.of_eq (by sep_perm : _ =
    ((∃ₛ a : α, ⌜P a⌝ ∗ (rawSpec a).pre rb ∗ F a) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)))) (fun _ => Entails.rfl) ?_
  refine Reaches.exists_left_sep fun a => ?_
  refine Reaches.conseq (Entails.of_eq (by sep_perm : _ =
    (⌜P a⌝ ∗ ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (rawSpec a).pre rb) ∗ F a))))
    (fun _ => Entails.rfl) ?_
  refine Reaches.pure_left fun hPa => ?_
  refine Reaches.conseq Entails.rfl (fun pc' => ?_)
    ((hraw a hPa rb cap hsp (Nat.le_trans (hneed a) hcap)).frame (F a))
  refine Entails.trans (Entails.of_eq (by sep_perm : _ =
    (⌜pc' = rb.x30⌝ ∗ (∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp cap ∗ (rawSpec a).post rb rb') ∗ F a))) ?_
  refine sepConj_mono Entails.rfl ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rb' => ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine Entails.trans (Entails.of_eq (by sep_perm : _ =
    (⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ ((rawSpec a).post rb rb' ∗ F a)))) ?_
  exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (hpost a rb rb' hPa)))

private theorem rawSlots_extract_pure (nodePtr : BitVec 64)
    (valsBs keysBs : List (List (BitVec 8))) (len : Nat) :
    BTreeRawNodeSlotsAt btreeLayout24x32 nodePtr valsBs keysBs len ⊢
      ⌜len ≤ BTREE_CAPACITY ∧ keysBs.length = len ∧ AllLen 24 keysBs ∧
        valsBs.length = len ∧ AllLen 32 valsBs⌝ ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 nodePtr valsBs keysBs len := by
  unfold BTreeRawNodeSlotsAt
  refine pure_sepConj_elim_left fun h =>
    pure_sepConj_intro_left
      ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
      (pure_sepConj_intro_left h Entails.rfl)

private theorem btreeChildrenBodyKV_split_at {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    {cps : List (BitVec 64)} {cs : List (BTreeNode K V)} (hlen : cps.length = cs.length)
    {i : Nat} (hi : i ≤ cs.length) :
    BTreeChildrenBodyKV block L keyHeap valHeap cps cs =
      (BTreeChildrenBodyKV block L keyHeap valHeap (cps.take i) (cs.take i) ∗
        BTreeChildrenBodyKV block L keyHeap valHeap (cps.drop i) (cs.drop i)) := by
  conv => lhs; rw [← List.take_append_drop i cps, ← List.take_append_drop i cs]
  exact btreeChildrenBodyKV_append block L keyHeap valHeap _ _ _ _
    (by rw [List.length_take_of_le (by omega), List.length_take_of_le hi])

private theorem btreeHeightWf_internal_bsl {K V : Type} {h : Nat}
    {lEs rEs : List (K × V)} {lCs rCs : List (BTreeNode K V)} {sep : K × V} {count : Nat}
    (hpos : 0 < h)
    (hwl : BTreeHeightWf h (.internal lEs lCs))
    (hwr : BTreeHeightWf h (.internal rEs rCs)) :
    BTreeHeightWf h (.internal (bslNewLeft lEs count) (bslNewLeftEdges lCs count)) ∧
    BTreeHeightWf h (.internal (bslNewRight lEs sep rEs count) (bslNewRightEdges lCs rCs count)) := by
  cases h with
  | zero => omega
  | succ h' =>
    rw [btreeHeightWf_internal_iff] at hwl hwr ⊢
    rw [btreeHeightWf_internal_iff]
    simp only [bslNewLeftEdges, bslNewRightEdges]
    refine ⟨fun c hc => hwl c (List.mem_of_mem_take hc), fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hcL | hcR
    · exact hwl c (List.mem_of_mem_drop hcL)
    · exact hwr c hcR

private theorem btreeHeightWf_internal_bsr {K V : Type} {h : Nat}
    {lEs rEs : List (K × V)} {lCs rCs : List (BTreeNode K V)} {sep : K × V} {count : Nat}
    (hpos : 0 < h)
    (hwl : BTreeHeightWf h (.internal lEs lCs))
    (hwr : BTreeHeightWf h (.internal rEs rCs)) :
    BTreeHeightWf h (.internal (bsrNewLeft lEs sep rEs count) (bsrNewLeftEdges lCs rCs count)) ∧
    BTreeHeightWf h (.internal (bsrNewRight rEs count) (bsrNewRightEdges rCs count)) := by
  cases h with
  | zero => omega
  | succ h' =>
    rw [btreeHeightWf_internal_iff] at hwl hwr ⊢
    rw [btreeHeightWf_internal_iff]
    simp only [bsrNewLeftEdges, bsrNewRightEdges]
    refine ⟨fun c hc => ?_, fun c hc => hwr c (List.mem_of_mem_drop hc)⟩
    rcases List.mem_append.mp hc with hcL | hcR
    · exact hwl c hcL
    · exact hwr c (List.mem_of_mem_take hcR)

private theorem unpack_reloc_sep {K V : Type}
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (parentPtr : BitVec 64) (leftEdgeIdx : Nat) (sep : K × V) :
    (relocRep 24 keyHeap (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) sep.1 ∗
      relocRep 32 valHeap (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) sep.2) ⊢
      ∃ₛ (sK sV : List (BitVec 8)), ⌜sK.length = 24 ∧ sV.length = 32⌝ ∗
        ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sK ∗
        ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sV ∗
        keyHeap sK sep.1 ∗ valHeap sV sep.2 := by
  unfold relocRep
  rw [sepExists_sepConj_left]; refine sepExists_elim fun sK => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hsK => ?_
  rw [sepConj_comm, sepExists_sepConj_left]; refine sepExists_elim fun sV => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hsV => ?_
  refine Entails.trans ?_ (sepExists_intro _ sK)
  refine Entails.trans ?_ (sepExists_intro _ sV)
  exact pure_sepConj_intro_left ⟨hsK, hsV⟩ (Entails.of_eq (by sep_perm))

private theorem pack_reloc_sep {K V : Type}
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (parentPtr : BitVec 64) (leftEdgeIdx : Nat) (k : K) (v : V)
    {sK sV : List (BitVec 8)} (hsK : sK.length = 24) (hsV : sV.length = 32) :
    (ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sK ∗ keyHeap sK k ∗
      ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sV ∗ valHeap sV v) ⊢
      (relocRep 24 keyHeap (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) k ∗
        relocRep 32 valHeap (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) v) := by
  unfold relocRep
  refine Entails.trans (Entails.of_eq (by sep_perm : _ =
    ((ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sK ∗ keyHeap sK k) ∗
     (ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sV ∗ valHeap sV v)))) ?_
  refine sepConj_mono ?_ ?_
  · refine Entails.trans ?_ (sepExists_intro _ sK)
    exact pure_sepConj_intro_left hsK Entails.rfl
  · refine Entails.trans ?_ (sepExists_intro _ sV)
    exact pure_sepConj_intro_left hsV Entails.rfl

private theorem unpack_leaf_body {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (p : BitVec 64) (es : List (K × V)) :
    BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap p (.leaf es) ⊢
      ∃ₛ (vB kB : List (List (BitVec 8))),
        ⌜es.length ≤ BTREE_CAPACITY ∧ kB.length = es.length ∧ AllLen 24 kB ∧
          vB.length = es.length ∧ AllLen 32 vB⌝ ∗
        block p 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 p vB kB es.length ∗
        HeapElemsOwn keyHeap kB (es.map Prod.fst) ∗ HeapElemsOwn valHeap vB (es.map Prod.snd) := by
  rw [btreeNodeBodyKV_leaf_eq]
  refine sepExists_elim fun vB => sepExists_elim fun kB => ?_
  refine Entails.trans (Entails.of_eq (by sep_perm : _ =
    (BTreeRawNodeSlotsAt btreeLayout24x32 p vB kB es.length ∗
      block p 632 ∗ HeapElemsOwn keyHeap kB (es.map Prod.fst) ∗
      HeapElemsOwn valHeap vB (es.map Prod.snd)))) ?_
  refine Entails.trans (sepConj_mono (rawSlots_extract_pure p vB kB es.length) Entails.rfl) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans ?_ (sepExists_intro _ vB)
  refine Entails.trans ?_ (sepExists_intro _ kB)
  exact pure_sepConj_intro_left hp (Entails.of_eq (by sep_perm))

private theorem unpack_internal_body {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (p : BitVec 64) (es : List (K × V)) (cs : List (BTreeNode K V)) :
    BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap p (.internal es cs) ⊢
      ∃ₛ (vB kB : List (List (BitVec 8))) (eP : List (BitVec 64)),
        ⌜es.length ≤ BTREE_CAPACITY ∧ kB.length = es.length ∧ AllLen 24 kB ∧
          vB.length = es.length ∧ AllLen 32 vB ∧
          eP.length = cs.length ∧ cs.length = es.length + 1⌝ ∗
        block p 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 p vB kB es.length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 p eP ∗
        HeapElemsOwn keyHeap kB (es.map Prod.fst) ∗ HeapElemsOwn valHeap vB (es.map Prod.snd) ∗
        BTreeChildrenOwnKV block btreeLayout24x32 keyHeap valHeap p 0 eP cs := by
  rw [btreeNodeBodyKV_internal_eq]
  refine sepExists_elim fun vB => sepExists_elim fun kB => sepExists_elim fun eP => ?_
  refine pure_sepConj_elim_left fun ⟨he, hc⟩ => ?_
  refine Entails.trans (Entails.of_eq (by sep_perm : _ =
    (BTreeRawNodeSlotsAt btreeLayout24x32 p vB kB es.length ∗
      block p 728 ∗ BTreeRawEdgesSlotsAt btreeLayout24x32 p eP ∗
      HeapElemsOwn keyHeap kB (es.map Prod.fst) ∗ HeapElemsOwn valHeap vB (es.map Prod.snd) ∗
      BTreeChildrenOwnKV block btreeLayout24x32 keyHeap valHeap p 0 eP cs))) ?_
  refine Entails.trans (sepConj_mono (rawSlots_extract_pure p vB kB es.length) Entails.rfl) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ vB)
  refine Entails.trans ?_ (sepExists_intro _ kB)
  refine Entails.trans ?_ (sepExists_intro _ eP)
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, he, hc⟩ (Entails.of_eq (by sep_perm))

private theorem pack_leaf_body {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (p : BitVec 64) (es : List (K × V)) (vB kB : List (List (BitVec 8))) :
    (block p 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 p vB kB es.length ∗
      HeapElemsOwn keyHeap kB (es.map Prod.fst) ∗ HeapElemsOwn valHeap vB (es.map Prod.snd)) ⊢
      BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap p (.leaf es) := by
  rw [btreeNodeBodyKV_leaf_eq]
  refine Entails.trans ?_ (sepExists_intro _ vB)
  refine Entails.trans ?_ (sepExists_intro _ kB)
  exact Entails.rfl

private theorem pack_internal_body {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (p : BitVec 64) (es : List (K × V)) (cs : List (BTreeNode K V))
    (vB kB : List (List (BitVec 8))) (eP : List (BitVec 64))
    (he : eP.length = cs.length) (hc : cs.length = es.length + 1) :
    (block p 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 p vB kB es.length ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 p eP ∗
      HeapElemsOwn keyHeap kB (es.map Prod.fst) ∗ HeapElemsOwn valHeap vB (es.map Prod.snd) ∗
      BTreeChildrenOwnKV block btreeLayout24x32 keyHeap valHeap p 0 eP cs) ⊢
      BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap p (.internal es cs) := by
  rw [btreeNodeBodyKV_internal_eq]
  refine Entails.trans ?_ (sepExists_intro _ vB)
  refine Entails.trans ?_ (sepExists_intro _ kB)
  refine Entails.trans ?_ (sepExists_intro _ eP)
  exact pure_sepConj_intro_left ⟨he, hc⟩ Entails.rfl

/-- Lift a raw-slot `bulk_steal_left` proof to the high-level KV-node contract for arbitrary
    `(K, V, keyHeap, valHeap, block)`. -/
theorem btreeMap24x32BulkStealLeft_kv_of_raw {K V : Type} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : K × V)
    (left right : BTreeNode K V) (count : Nat)
    (hraw : ∀ sepK sepV lVals lKeys rVals rKeys lEdges rEdges,
      AbiCallOk onExit entry ctx
        (btreeMap24x32BulkStealLeftRawSpec ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
          sepK sepV lVals lKeys rVals rKeys lEdges rEdges count)) :
    AbiCallOk onExit entry ctx
      (btreeMap24x32BulkStealLeftSpec block keyHeap valHeap
        ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right count) := by
  let α := List (BitVec 8) × List (BitVec 8) ×
    List (List (BitVec 8)) × List (List (BitVec 8)) ×
    List (List (BitVec 8)) × List (List (BitVec 8)) ×
    List (BitVec 64) × List (BitVec 64)
  let rawSpec : α → AbiSpec := fun ⟨sK, sV, lV, lK, rV, rK, lE, rE⟩ =>
    btreeMap24x32BulkStealLeftRawSpec ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
      sK sV lV lK rV rK lE rE count
  let P : α → Prop := fun ⟨sK, sV, lV, lK, rV, rK, lE, rE⟩ =>
    1 ≤ count ∧ count ≤ left.entries.length ∧ right.entries.length + count ≤ BTREE_CAPACITY ∧
    leftEdgeIdx < BTREE_CAPACITY ∧ childH + 1 < 2 ^ 64 ∧
    (childH = 0 → left.isLeaf = true ∧ right.isLeaf = true) ∧
    (0 < childH → left.isLeaf = false ∧ right.isLeaf = false) ∧
    BTreeHeightWf childH left ∧ BTreeHeightWf childH right ∧
    sK.length = 24 ∧ sV.length = 32 ∧
    lK.length = left.entries.length ∧ AllLen 24 lK ∧
    lV.length = left.entries.length ∧ AllLen 32 lV ∧
    rK.length = right.entries.length ∧ rV.length = right.entries.length ∧
    match left, right with
    | .leaf _, .leaf _ => childH = 0
    | .internal _ lCs, .internal _ rCs =>
        0 < childH ∧ lE.length = lCs.length ∧ lCs.length = left.entries.length + 1 ∧
        rE.length = rCs.length ∧ rCs.length = right.entries.length + 1
    | _, _ => False
  let F : α → SepProp := fun ⟨sK, sV, lV, lK, rV, rK, lE, rE⟩ =>
    keyHeap sK sep.1 ∗ valHeap sV sep.2 ∗
    HeapElemsOwn keyHeap lK (left.entries.map Prod.fst) ∗
    HeapElemsOwn valHeap lV (left.entries.map Prod.snd) ∗
    HeapElemsOwn keyHeap rK (right.entries.map Prod.fst) ∗
    HeapElemsOwn valHeap rV (right.entries.map Prod.snd) ∗
    match left, right with
    | .leaf _, .leaf _ => block leftPtr 632 ∗ block rightPtr 632
    | .internal _ lCs, .internal _ rCs =>
        block leftPtr 728 ∗ block rightPtr 728 ∗
        BTreeParentHdrsAt btreeLayout24x32 leftPtr 0 (lE.take (left.entries.length - count + 1)) ∗
        BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap lE lCs ∗
        BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap rE rCs
    | _, _ => ⌜False⌝
  refine abiCallOk_exists_frame (α := α) (rawSpec := rawSpec) (P := P) (F := F)
    (fun _ => Nat.le_refl _) ?_ ?_
    (fun a _ => hraw a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2)
  · intro rb
    simp only [btreeMap24x32BulkStealLeftSpec, BTreeMap24x32BalancingCtxKVAt]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hc1, hc2, hrcap⟩ =>
      pure_sepConj_elim_left fun ⟨hidx, hch, hz, hp, hwl, hwr⟩ => ?_
    refine Entails.trans (Entails.of_eq (by sep_perm : _ =
      ((relocRep 24 keyHeap (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) sep.1 ∗
        relocRep 32 valHeap (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) sep.2) ∗
       BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
       BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap leftPtr left ∗
       BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap rightPtr right))) ?_
    refine Entails.trans (sepConj_mono (unpack_reloc_sep keyHeap valHeap parentPtr leftEdgeIdx sep) Entails.rfl) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun sK => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun sV => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hsK, hsV⟩ => ?_
    cases hL : left with
    | leaf lEs =>
      cases hR : right with
      | internal _ _ =>
        exfalso; by_cases h0 : childH = 0
        · exact absurd (hz h0).2 (by simp [hR, BTreeNode.isLeaf])
        · exact absurd (hp (by omega)).1 (by simp [hL, BTreeNode.isLeaf])
      | leaf rEs =>
        have h0 : childH = 0 :=
          Classical.byContradiction fun hne => absurd (hp (by omega)).1 (by simp [hL, BTreeNode.isLeaf])
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap leftPtr (.leaf lEs) ∗
           BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap rightPtr (.leaf rEs) ∗
           BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
           ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sK ∗
           ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sV ∗
           keyHeap sK sep.1 ∗ valHeap sV sep.2))) ?_
        refine Entails.trans (sepConj_mono (unpack_leaf_body block keyHeap valHeap leftPtr lEs)
          (sepConj_mono (unpack_leaf_body block keyHeap valHeap rightPtr rEs) Entails.rfl)) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lV => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lK => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hlcap, hlK, hallLK, hlV, hallLV⟩ => ?_
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          ((∃ₛ rV rK, ⌜rEs.length ≤ BTREE_CAPACITY ∧ rK.length = rEs.length ∧ AllLen 24 rK ∧
              rV.length = rEs.length ∧ AllLen 32 rV⌝ ∗
              block rightPtr 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rV rK rEs.length ∗
              HeapElemsOwn keyHeap rK (rEs.map Prod.fst) ∗ HeapElemsOwn valHeap rV (rEs.map Prod.snd)) ∗
           block leftPtr 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lV lK lEs.length ∗
           HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗
           BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
           ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sK ∗
           ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sV ∗
           keyHeap sK sep.1 ∗ valHeap sV sep.2))) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun rV => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun rK => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hrK, _, hrV, _⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ (sK, sV, lV, lK, rV, rK, [], []))
        refine pure_sepConj_intro_left ?_ ?_
        · simp only [P, BTreeNode.entries, hL, hR] at hc2 hrcap hwl hwr ⊢
          exact ⟨hc1, hc2, hrcap, hidx, hch, fun h => by simpa [hL, hR] using hz h,
            fun h => by simpa [hL, hR] using hp h, hwl, hwr, hsK, hsV,
            hlK, hallLK, hlV, hallLV, hrK, hrV, h0⟩
        · simp only [rawSpec, F, btreeMap24x32BulkStealLeftRawSpec, BTreeNode.entries, h0, ↓reduceIte,
            hL, hR, sepConj_assoc] at hc2 hrcap ⊢
          refine pure_sepConj_intro_left ⟨hx0, hx1, hc1, by omega, by omega, by omega, hidx, by omega, hsK, hsV⟩ ?_
          rw [hlK, hrK]; sep_perm
    | internal lEs lCs =>
      cases hR : right with
      | leaf _ =>
        exfalso; by_cases h0 : childH = 0
        · exact absurd (hz h0).1 (by simp [hL, BTreeNode.isLeaf])
        · exact absurd (hp (by omega)).2 (by simp [hR, BTreeNode.isLeaf])
      | internal rEs rCs =>
        have hpos : 0 < childH :=
          Classical.byContradiction fun h0 => absurd (hz (by omega)).1 (by simp [hL, BTreeNode.isLeaf])
        have hne0 : childH ≠ 0 := by omega
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap leftPtr (.internal lEs lCs) ∗
           BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap rightPtr (.internal rEs rCs) ∗
           BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
           ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sK ∗
           ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sV ∗
           keyHeap sK sep.1 ∗ valHeap sV sep.2))) ?_
        refine Entails.trans (sepConj_mono (unpack_internal_body block keyHeap valHeap leftPtr lEs lCs)
          (sepConj_mono (unpack_internal_body block keyHeap valHeap rightPtr rEs rCs) Entails.rfl)) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lV => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lK => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lE => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hlcap, hlK, hallLK, hlV, hallLV, hlElen, hlClen⟩ => ?_
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          ((∃ₛ rV rK rE, ⌜rEs.length ≤ BTREE_CAPACITY ∧ rK.length = rEs.length ∧ AllLen 24 rK ∧
              rV.length = rEs.length ∧ AllLen 32 rV ∧ rE.length = rCs.length ∧ rCs.length = rEs.length + 1⌝ ∗
              block rightPtr 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rV rK rEs.length ∗
              BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rE ∗
              HeapElemsOwn keyHeap rK (rEs.map Prod.fst) ∗ HeapElemsOwn valHeap rV (rEs.map Prod.snd) ∗
              BTreeChildrenOwnKV block btreeLayout24x32 keyHeap valHeap rightPtr 0 rE rCs) ∗
           block leftPtr 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lV lK lEs.length ∗
           BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lE ∗
           HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗
           BTreeChildrenOwnKV block btreeLayout24x32 keyHeap valHeap leftPtr 0 lE lCs ∗
           BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
           ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sK ∗
           ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sV ∗
           keyHeap sK sep.1 ∗ valHeap sV sep.2))) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun rV => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun rK => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun rE => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨_, hrK, _, hrV, _, hrElen, hrClen⟩ => ?_
        rw [btreeChildrenOwnKV_split_hdrs block btreeLayout24x32 keyHeap valHeap leftPtr 0 lE lCs hlElen,
            btreeChildrenOwnKV_split_hdrs block btreeLayout24x32 keyHeap valHeap rightPtr 0 rE rCs hrElen,
            BTreeParentHdrsAt_split_at btreeLayout24x32 leftPtr 0 lE (i := lEs.length - count + 1) (by omega),
            Nat.zero_add]
        refine Entails.trans ?_ (sepExists_intro _ (sK, sV, lV, lK, rV, rK, lE, rE))
        refine pure_sepConj_intro_left ?_ ?_
        · simp only [P, BTreeNode.entries, hL, hR] at hc2 hrcap hwl hwr ⊢
          exact ⟨hc1, hc2, hrcap, hidx, hch, fun h => by simpa [hL, hR] using hz h,
            fun h => by simpa [hL, hR] using hp h, hwl, hwr, hsK, hsV,
            hlK, hallLK, hlV, hallLV, hrK, hrV, hpos, hlElen, hlClen, hrElen, hrClen⟩
        · simp only [rawSpec, F, btreeMap24x32BulkStealLeftRawSpec, BTreeNode.entries, hne0, ↓reduceIte,
            hL, hR, sepConj_assoc] at hc2 hrcap ⊢
          refine pure_sepConj_intro_left ⟨hx0, hx1, hc1, by omega, by omega, by omega, hidx, hch, hsK, hsV⟩ ?_
          rw [hlK, hrK]
          refine Entails.trans (Entails.of_eq (by sep_perm : _ =
            (BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
             ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sK ∗
             ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sV ∗
             BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lV lK lEs.length ∗
             BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rV rK rEs.length ∗
             BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lE ∗
             BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rE ∗
             BTreeParentHdrsAt btreeLayout24x32 leftPtr (lEs.length - count + 1) (lE.drop (lEs.length - count + 1)) ∗
             BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rE ∗
             keyHeap sK sep.1 ∗ valHeap sV sep.2 ∗
             HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗
             HeapElemsOwn keyHeap rK (rEs.map Prod.fst) ∗ HeapElemsOwn valHeap rV (rEs.map Prod.snd) ∗
             block leftPtr 728 ∗ block rightPtr 728 ∗
             BTreeParentHdrsAt btreeLayout24x32 leftPtr 0 (lE.take (lEs.length - count + 1)) ∗
             BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap lE lCs ∗
             BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap rE rCs))) ?_
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))))
          exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl
  · rintro ⟨sK, sV, lV, lK, rV, rK, lE, rE⟩ rb rb'
      ⟨hc1, hc2, hrcap, hidx, hch, hz, hp, hwl, hwr, hsK, hsV,
       hlK, hallLK, hlV, hallLV, hrK, hrV, hmatch⟩
    simp only [rawSpec, F, btreeMap24x32BulkStealLeftRawSpec, btreeMap24x32BulkStealLeftSpec,
      BTreeMap24x32BalancingCtxKVAt]
    cases hL : left with
    | leaf lEs =>
      cases hR : right with
      | internal _ _ => simp [hL, hR] at hmatch
      | leaf rEs =>
        simp only [hL, hR, BTreeNode.entries] at hc2 hrcap hwl hwr hlK hlV hrK hrV hmatch ⊢
        rw [hmatch, stealFromLeft_leaf_eq_bsl hc1 hc2]
        simp only [↓reduceIte, BTreeNode.isLeaf]
        have hlenL : (bslNewLeft lEs count).length = lK.length - count := by rw [bslNewLeft_length, hlK]
        have hlenR : (bslNewRight lEs sep rEs count).length = rK.length + count := by
          rw [bslNewRight_length _ _ _ hc1 hc2, hrK]
        have hgetK : lK.getD (lK.length - count) [] = lK[lK.length - count]'(by omega) := by
          simp [List.getD, List.getElem?_eq_getElem (by omega : lK.length - count < lK.length)]
        have hgetV : lV.getD (lK.length - count) [] = lV[lV.length - count]'(by omega) := by
          rw [show lK.length - count = lV.length - count by omega]
          simp [List.getD, List.getElem?_eq_getElem (by omega : lV.length - count < lV.length)]
        have hk24 : (lK[lK.length - count]'(by omega)).length = 24 := allLen_getElem hallLK (by omega)
        have hv32 : (lV[lV.length - count]'(by omega)).length = 32 := allLen_getElem hallLV (by omega)
        have hKbsl := HeapElemsOwn_bsl (elemHeap := keyHeap) (lb := lK) (rb := rK)
          (l := lEs.map Prod.fst) (r := rEs.map Prod.fst) (sepB := sK) (sep := sep.1)
          hc1 (by simp; omega) (by simp [hlK])
        have hVbsl := HeapElemsOwn_bsl (elemHeap := valHeap) (lb := lV) (rb := rV)
          (l := lEs.map Prod.snd) (r := rEs.map Prod.snd) (sepB := sV) (sep := sep.2)
          hc1 (by simp; omega) (by simp [hlV])
        rw [hgetK, hgetV]
        refine pure_sepConj_intro_left ⟨hidx, by omega, fun _ => ⟨by simp [], by simp []⟩,
          fun h => by omega, btreeHeightWf_leaf _, btreeHeightWf_leaf _⟩ ?_
        have hslotL : BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (bslNewLeft lV count)
            (bslNewLeft lK count) (lK.length - count) =
            BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (bslNewLeft lV count)
              (bslNewLeft lK count) (bslNewLeft lEs count).length := by rw [hlenL]
        have hslotR : BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr (bslNewRight lV sV rV count)
            (bslNewRight lK sK rK count) (rK.length + count) =
            BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr (bslNewRight lV sV rV count)
              (bslNewRight lK sK rK count) (bslNewRight lEs sep rEs count).length := by rw [hlenR]
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeBalancingCtxHdrAt ctxPtr parentPtr 1 leftEdgeIdx leftPtr 0 rightPtr 0 ∗
           ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full (lK[lK.length - count]'(by omega)) ∗
           ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full (lV[lV.length - count]'(by omega)) ∗
           block leftPtr 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (bslNewLeft lV count) (bslNewLeft lK count) (lK.length - count) ∗
           block rightPtr 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr (bslNewRight lV sV rV count) (bslNewRight lK sK rK count) (rK.length + count) ∗
           (HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ keyHeap sK sep.1 ∗ HeapElemsOwn keyHeap rK (rEs.map Prod.fst)) ∗
           (HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗ valHeap sV sep.2 ∗ HeapElemsOwn valHeap rV (rEs.map Prod.snd))))) ?_
        rw [hslotL, hslotR, hKbsl, hVbsl, ← bslNewLeft_map_fst, ← bslNewLeft_map_snd,
            ← bslNewRight_map_fst, ← bslNewRight_map_snd]
        simp only [List.length_map, List.getElem_map]
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeBalancingCtxHdrAt ctxPtr parentPtr 1 leftEdgeIdx leftPtr 0 rightPtr 0 ∗
           (ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full (lK[lK.length - count]'(by omega)) ∗
            keyHeap (lK[lK.length - count]'(by omega)) (lEs[lEs.length - count]'(by omega)).1 ∗
            ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full (lV[lV.length - count]'(by omega)) ∗
            valHeap (lV[lV.length - count]'(by omega)) (lEs[lEs.length - count]'(by omega)).2) ∗
           (block leftPtr 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (bslNewLeft lV count) (bslNewLeft lK count) (bslNewLeft lEs count).length ∗
            HeapElemsOwn keyHeap (bslNewLeft lK count) ((bslNewLeft lEs count).map Prod.fst) ∗
            HeapElemsOwn valHeap (bslNewLeft lV count) ((bslNewLeft lEs count).map Prod.snd)) ∗
           (block rightPtr 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr (bslNewRight lV sV rV count) (bslNewRight lK sK rK count) (bslNewRight lEs sep rEs count).length ∗
            HeapElemsOwn keyHeap (bslNewRight lK sK rK count) ((bslNewRight lEs sep rEs count).map Prod.fst) ∗
            HeapElemsOwn valHeap (bslNewRight lV sV rV count) ((bslNewRight lEs sep rEs count).map Prod.snd))))) ?_
        refine Entails.trans (sepConj_mono Entails.rfl
          (sepConj_mono (pack_reloc_sep keyHeap valHeap parentPtr leftEdgeIdx _ _ hk24 hv32)
            (sepConj_mono (pack_leaf_body block keyHeap valHeap leftPtr _ _ _)
              (pack_leaf_body block keyHeap valHeap rightPtr _ _ _)))) ?_
        exact Entails.of_eq (by sep_perm)
    | internal lEs lCs =>
      cases hR : right with
      | leaf _ => simp [hL, hR] at hmatch
      | internal rEs rCs =>
        simp only [hL, hR, BTreeNode.entries] at hc2 hrcap hwl hwr hlK hlV hrK hrV hmatch ⊢
        rcases hmatch with ⟨hpos, hlElen, hlClen, hrElen, hrClen⟩
        have hne0 : childH ≠ 0 := by omega
        rw [stealFromLeft_internal_eq_bsl hc1 hc2 hlClen]
        simp only [hne0, ↓reduceIte, BTreeNode.isLeaf]
        have ⟨hwl', hwr'⟩ := btreeHeightWf_internal_bsl (sep := sep) (count := count) hpos hwl hwr
        have hlenL : (bslNewLeft lEs count).length = lK.length - count := by rw [bslNewLeft_length, hlK]
        have hlenR : (bslNewRight lEs sep rEs count).length = rK.length + count := by
          rw [bslNewRight_length _ _ _ hc1 hc2, hrK]
        have hgetK : lK.getD (lK.length - count) [] = lK[lK.length - count]'(by omega) := by
          simp [List.getD, List.getElem?_eq_getElem (by omega : lK.length - count < lK.length)]
        have hgetV : lV.getD (lK.length - count) [] = lV[lV.length - count]'(by omega) := by
          rw [show lK.length - count = lV.length - count by omega]
          simp [List.getD, List.getElem?_eq_getElem (by omega : lV.length - count < lV.length)]
        have hk24 : (lK[lK.length - count]'(by omega)).length = 24 := allLen_getElem hallLK (by omega)
        have hv32 : (lV[lV.length - count]'(by omega)).length = 32 := allLen_getElem hallLV (by omega)
        have hKbsl := HeapElemsOwn_bsl (elemHeap := keyHeap) (lb := lK) (rb := rK)
          (l := lEs.map Prod.fst) (r := rEs.map Prod.fst) (sepB := sK) (sep := sep.1)
          hc1 (by simp; omega) (by simp [hlK])
        have hVbsl := HeapElemsOwn_bsl (elemHeap := valHeap) (lb := lV) (rb := rV)
          (l := lEs.map Prod.snd) (r := rEs.map Prod.snd) (sepB := sV) (sep := sep.2)
          hc1 (by simp; omega) (by simp [hlV])
        have hlenEL : (bslNewLeftEdges lE count).length = (bslNewLeftEdges lCs count).length := by
          simp [bslNewLeftEdges_length, hlElen]
        have hlenER : (bslNewRightEdges lE rE count).length = (bslNewRightEdges lCs rCs count).length := by
          rw [bslNewRightEdges_length _ _ (by omega), bslNewRightEdges_length _ _ (by omega), hrElen]
        have htakeEq : lE.take (lEs.length - count + 1) = bslNewLeftEdges lE count := by
          simp [bslNewLeftEdges]; congr 1; omega
        have hbodySplit : (BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap lE lCs ∗
            BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap rE rCs) =
            (BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap
              (bslNewLeftEdges lE count) (bslNewLeftEdges lCs count) ∗
             BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap
              (bslNewRightEdges lE rE count) (bslNewRightEdges lCs rCs count)) := by
          rw [btreeChildrenBodyKV_split_at block btreeLayout24x32 keyHeap valHeap hlElen
                (i := lCs.length - count) (by omega)]
          simp only [bslNewLeftEdges, bslNewRightEdges, hlElen]
          rw [btreeChildrenBodyKV_append block btreeLayout24x32 keyHeap valHeap _ _ _ _ (by simp [hlElen])]
          sep_perm
        rw [hgetK, hgetV, htakeEq]
        refine pure_sepConj_intro_left ⟨hidx, hch, False.elim,
          fun _ => ⟨by simp [], by simp []⟩, hwl', hwr'⟩ ?_
        have hslotL : BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (bslNewLeft lV count)
            (bslNewLeft lK count) (lK.length - count) =
            BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (bslNewLeft lV count)
              (bslNewLeft lK count) (bslNewLeft lEs count).length := by rw [hlenL]
        have hslotR : BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr (bslNewRight lV sV rV count)
            (bslNewRight lK sK rK count) (rK.length + count) =
            BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr (bslNewRight lV sV rV count)
              (bslNewRight lK sK rK count) (bslNewRight lEs sep rEs count).length := by rw [hlenR]
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
           ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full (lK[lK.length - count]'(by omega)) ∗
           ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full (lV[lV.length - count]'(by omega)) ∗
           block leftPtr 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (bslNewLeft lV count) (bslNewLeft lK count) (lK.length - count) ∗
           BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bslNewLeftEdges lE count) ∗
           block rightPtr 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr (bslNewRight lV sV rV count) (bslNewRight lK sK rK count) (rK.length + count) ∗
           BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bslNewRightEdges lE rE count) ∗
           BTreeParentHdrsAt btreeLayout24x32 leftPtr 0 (bslNewLeftEdges lE count) ∗
           BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (bslNewRightEdges lE rE count) ∗
           (BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap lE lCs ∗
            BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap rE rCs) ∗
           (HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ keyHeap sK sep.1 ∗ HeapElemsOwn keyHeap rK (rEs.map Prod.fst)) ∗
           (HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗ valHeap sV sep.2 ∗ HeapElemsOwn valHeap rV (rEs.map Prod.snd))))) ?_
        rw [hslotL, hslotR, hbodySplit, hKbsl, hVbsl, ← bslNewLeft_map_fst, ← bslNewLeft_map_snd,
            ← bslNewRight_map_fst, ← bslNewRight_map_snd]
        simp only [List.length_map, List.getElem_map]
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
           (ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full (lK[lK.length - count]'(by omega)) ∗
            keyHeap (lK[lK.length - count]'(by omega)) (lEs[lEs.length - count]'(by omega)).1 ∗
            ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full (lV[lV.length - count]'(by omega)) ∗
            valHeap (lV[lV.length - count]'(by omega)) (lEs[lEs.length - count]'(by omega)).2) ∗
           (block leftPtr 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (bslNewLeft lV count) (bslNewLeft lK count) (bslNewLeft lEs count).length ∗
            BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bslNewLeftEdges lE count) ∗
            HeapElemsOwn keyHeap (bslNewLeft lK count) ((bslNewLeft lEs count).map Prod.fst) ∗
            HeapElemsOwn valHeap (bslNewLeft lV count) ((bslNewLeft lEs count).map Prod.snd) ∗
            (BTreeParentHdrsAt btreeLayout24x32 leftPtr 0 (bslNewLeftEdges lE count) ∗
             BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap (bslNewLeftEdges lE count) (bslNewLeftEdges lCs count))) ∗
           (block rightPtr 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr (bslNewRight lV sV rV count) (bslNewRight lK sK rK count) (bslNewRight lEs sep rEs count).length ∗
            BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bslNewRightEdges lE rE count) ∗
            HeapElemsOwn keyHeap (bslNewRight lK sK rK count) ((bslNewRight lEs sep rEs count).map Prod.fst) ∗
            HeapElemsOwn valHeap (bslNewRight lV sV rV count) ((bslNewRight lEs sep rEs count).map Prod.snd) ∗
            (BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (bslNewRightEdges lE rE count) ∗
             BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap (bslNewRightEdges lE rE count) (bslNewRightEdges lCs rCs count)))))) ?_
        rw [← btreeChildrenOwnKV_split_hdrs block btreeLayout24x32 keyHeap valHeap leftPtr 0 _ _ hlenEL,
            ← btreeChildrenOwnKV_split_hdrs block btreeLayout24x32 keyHeap valHeap rightPtr 0 _ _ hlenER]
        refine Entails.trans (sepConj_mono Entails.rfl
          (sepConj_mono (pack_reloc_sep keyHeap valHeap parentPtr leftEdgeIdx _ _ hk24 hv32)
            (sepConj_mono
              (pack_internal_body block keyHeap valHeap leftPtr _ _ _ _ _ hlenEL
                (by rw [bslNewLeftEdges_length, hlClen, hlenL, hlK]; omega))
              (pack_internal_body block keyHeap valHeap rightPtr _ _ _ _ _ hlenER
                (by rw [bslNewRightEdges_length _ _ (by omega), hrClen, hlenR, hrK]; omega))))) ?_
        exact Entails.of_eq (by sep_perm)

/-- Lift a raw-slot `bulk_steal_right` proof to the high-level KV-node contract for arbitrary
    `(K, V, keyHeap, valHeap, block)`. -/
theorem btreeMap24x32BulkStealRight_kv_of_raw {K V : Type} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : K × V)
    (left right : BTreeNode K V) (count : Nat)
    (hraw : ∀ sepK sepV lVals lKeys rVals rKeys lEdges rEdges,
      AbiCallOk onExit entry ctx
        (btreeMap24x32BulkStealRightRawSpec ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
          sepK sepV lVals lKeys rVals rKeys lEdges rEdges count)) :
    AbiCallOk onExit entry ctx
      (btreeMap24x32BulkStealRightSpec block keyHeap valHeap
        ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right count) := by
  let α := List (BitVec 8) × List (BitVec 8) ×
    List (List (BitVec 8)) × List (List (BitVec 8)) ×
    List (List (BitVec 8)) × List (List (BitVec 8)) ×
    List (BitVec 64) × List (BitVec 64)
  let rawSpec : α → AbiSpec := fun ⟨sK, sV, lV, lK, rV, rK, lE, rE⟩ =>
    btreeMap24x32BulkStealRightRawSpec ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
      sK sV lV lK rV rK lE rE count
  let P : α → Prop := fun ⟨sK, sV, lV, lK, rV, rK, lE, rE⟩ =>
    1 ≤ count ∧ (childH = 0 ∨ count ≤ 5) ∧ count ≤ right.entries.length ∧
    left.entries.length + count ≤ BTREE_CAPACITY ∧
    leftEdgeIdx < BTREE_CAPACITY ∧ childH + 1 < 2 ^ 64 ∧
    (childH = 0 → left.isLeaf = true ∧ right.isLeaf = true) ∧
    (0 < childH → left.isLeaf = false ∧ right.isLeaf = false) ∧
    BTreeHeightWf childH left ∧ BTreeHeightWf childH right ∧
    sK.length = 24 ∧ sV.length = 32 ∧
    lK.length = left.entries.length ∧ lV.length = left.entries.length ∧
    rK.length = right.entries.length ∧ AllLen 24 rK ∧
    rV.length = right.entries.length ∧ AllLen 32 rV ∧
    match left, right with
    | .leaf _, .leaf _ => childH = 0
    | .internal _ lCs, .internal _ rCs =>
        0 < childH ∧ lE.length = lCs.length ∧ lCs.length = left.entries.length + 1 ∧
        rE.length = rCs.length ∧ rCs.length = right.entries.length + 1
    | _, _ => False
  let F : α → SepProp := fun ⟨sK, sV, lV, lK, rV, rK, lE, rE⟩ =>
    keyHeap sK sep.1 ∗ valHeap sV sep.2 ∗
    HeapElemsOwn keyHeap lK (left.entries.map Prod.fst) ∗
    HeapElemsOwn valHeap lV (left.entries.map Prod.snd) ∗
    HeapElemsOwn keyHeap rK (right.entries.map Prod.fst) ∗
    HeapElemsOwn valHeap rV (right.entries.map Prod.snd) ∗
    match left, right with
    | .leaf _, .leaf _ => block leftPtr 632 ∗ block rightPtr 632
    | .internal _ lCs, .internal _ rCs =>
        block leftPtr 728 ∗ block rightPtr 728 ∗
        BTreeParentHdrsAt btreeLayout24x32 leftPtr 0 lE ∗
        BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap lE lCs ∗
        BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap rE rCs
    | _, _ => ⌜False⌝
  refine abiCallOk_exists_frame (α := α) (rawSpec := rawSpec) (P := P) (F := F)
    (fun _ => Nat.le_refl _) ?_ ?_
    (fun a _ => hraw a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2)
  · intro rb
    simp only [btreeMap24x32BulkStealRightSpec, BTreeMap24x32BalancingCtxKVAt]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hc1, hc5, hc2, hlcap⟩ =>
      pure_sepConj_elim_left fun ⟨hidx, hch, hz, hp, hwl, hwr⟩ => ?_
    refine Entails.trans (Entails.of_eq (by sep_perm : _ =
      ((relocRep 24 keyHeap (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) sep.1 ∗
        relocRep 32 valHeap (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) sep.2) ∗
       BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
       BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap leftPtr left ∗
       BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap rightPtr right))) ?_
    refine Entails.trans (sepConj_mono (unpack_reloc_sep keyHeap valHeap parentPtr leftEdgeIdx sep) Entails.rfl) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun sK => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun sV => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hsK, hsV⟩ => ?_
    cases hL : left with
    | leaf lEs =>
      cases hR : right with
      | internal _ _ =>
        exfalso; by_cases h0 : childH = 0
        · exact absurd (hz h0).2 (by simp [hR, BTreeNode.isLeaf])
        · exact absurd (hp (by omega)).1 (by simp [hL, BTreeNode.isLeaf])
      | leaf rEs =>
        have h0 : childH = 0 :=
          Classical.byContradiction fun hne => absurd (hp (by omega)).1 (by simp [hL, BTreeNode.isLeaf])
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap leftPtr (.leaf lEs) ∗
           BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap rightPtr (.leaf rEs) ∗
           BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
           ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sK ∗
           ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sV ∗
           keyHeap sK sep.1 ∗ valHeap sV sep.2))) ?_
        refine Entails.trans (sepConj_mono (unpack_leaf_body block keyHeap valHeap leftPtr lEs)
          (sepConj_mono (unpack_leaf_body block keyHeap valHeap rightPtr rEs) Entails.rfl)) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lV => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lK => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hlK, _, hlV, _⟩ => ?_
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          ((∃ₛ rV rK, ⌜rEs.length ≤ BTREE_CAPACITY ∧ rK.length = rEs.length ∧ AllLen 24 rK ∧
              rV.length = rEs.length ∧ AllLen 32 rV⌝ ∗
              block rightPtr 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rV rK rEs.length ∗
              HeapElemsOwn keyHeap rK (rEs.map Prod.fst) ∗ HeapElemsOwn valHeap rV (rEs.map Prod.snd)) ∗
           block leftPtr 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lV lK lEs.length ∗
           HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗
           BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
           ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sK ∗
           ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sV ∗
           keyHeap sK sep.1 ∗ valHeap sV sep.2))) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun rV => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun rK => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hrcap, hrK, hallRK, hrV, hallRV⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ (sK, sV, lV, lK, rV, rK, [], []))
        refine pure_sepConj_intro_left ?_ ?_
        · simp only [P, BTreeNode.entries, hL, hR] at hc2 hlcap hwl hwr ⊢
          exact ⟨hc1, hc5, hc2, hlcap, hidx, hch, fun h => by simpa [hL, hR] using hz h,
            fun h => by simpa [hL, hR] using hp h, hwl, hwr, hsK, hsV,
            hlK, hlV, hrK, hallRK, hrV, hallRV, h0⟩
        · simp only [rawSpec, F, btreeMap24x32BulkStealRightRawSpec, BTreeNode.entries, h0, ↓reduceIte,
            hL, hR, sepConj_assoc] at hc2 hlcap ⊢
          refine pure_sepConj_intro_left ⟨hx0, hx1, hc1, by omega, by omega, by omega, Or.inl trivial, hidx, by omega, hsK, hsV⟩ ?_
          rw [hlK, hrK]; sep_perm
    | internal lEs lCs =>
      cases hR : right with
      | leaf _ =>
        exfalso; by_cases h0 : childH = 0
        · exact absurd (hz h0).1 (by simp [hL, BTreeNode.isLeaf])
        · exact absurd (hp (by omega)).2 (by simp [hR, BTreeNode.isLeaf])
      | internal rEs rCs =>
        have hpos : 0 < childH :=
          Classical.byContradiction fun h0 => absurd (hz (by omega)).1 (by simp [hL, BTreeNode.isLeaf])
        have hne0 : childH ≠ 0 := by omega
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap leftPtr (.internal lEs lCs) ∗
           BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap rightPtr (.internal rEs rCs) ∗
           BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
           ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sK ∗
           ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sV ∗
           keyHeap sK sep.1 ∗ valHeap sV sep.2))) ?_
        refine Entails.trans (sepConj_mono (unpack_internal_body block keyHeap valHeap leftPtr lEs lCs)
          (sepConj_mono (unpack_internal_body block keyHeap valHeap rightPtr rEs rCs) Entails.rfl)) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lV => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lK => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lE => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨_, hlK, _, hlV, _, hlElen, hlClen⟩ => ?_
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          ((∃ₛ rV rK rE, ⌜rEs.length ≤ BTREE_CAPACITY ∧ rK.length = rEs.length ∧ AllLen 24 rK ∧
              rV.length = rEs.length ∧ AllLen 32 rV ∧ rE.length = rCs.length ∧ rCs.length = rEs.length + 1⌝ ∗
              block rightPtr 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rV rK rEs.length ∗
              BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rE ∗
              HeapElemsOwn keyHeap rK (rEs.map Prod.fst) ∗ HeapElemsOwn valHeap rV (rEs.map Prod.snd) ∗
              BTreeChildrenOwnKV block btreeLayout24x32 keyHeap valHeap rightPtr 0 rE rCs) ∗
           block leftPtr 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lV lK lEs.length ∗
           BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lE ∗
           HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗
           BTreeChildrenOwnKV block btreeLayout24x32 keyHeap valHeap leftPtr 0 lE lCs ∗
           BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
           ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sK ∗
           ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sV ∗
           keyHeap sK sep.1 ∗ valHeap sV sep.2))) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun rV => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun rK => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun rE => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hrcap, hrK, hallRK, hrV, hallRV, hrElen, hrClen⟩ => ?_
        rw [btreeChildrenOwnKV_split_hdrs block btreeLayout24x32 keyHeap valHeap leftPtr 0 lE lCs hlElen,
            btreeChildrenOwnKV_split_hdrs block btreeLayout24x32 keyHeap valHeap rightPtr 0 rE rCs hrElen]
        refine Entails.trans ?_ (sepExists_intro _ (sK, sV, lV, lK, rV, rK, lE, rE))
        refine pure_sepConj_intro_left ?_ ?_
        · simp only [P, BTreeNode.entries, hL, hR] at hc2 hlcap hwl hwr ⊢
          exact ⟨hc1, hc5, hc2, hlcap, hidx, hch, fun h => by simpa [hL, hR] using hz h,
            fun h => by simpa [hL, hR] using hp h, hwl, hwr, hsK, hsV,
            hlK, hlV, hrK, hallRK, hrV, hallRV, hpos, hlElen, hlClen, hrElen, hrClen⟩
        · simp only [rawSpec, F, btreeMap24x32BulkStealRightRawSpec, BTreeNode.entries, hne0, ↓reduceIte,
            hL, hR, sepConj_assoc] at hc2 hlcap ⊢
          refine pure_sepConj_intro_left ⟨hx0, hx1, hc1, by omega, by omega, by omega, Or.inr (hc5.resolve_left hne0), hidx, hch, hsK, hsV⟩ ?_
          rw [hlK, hrK]
          refine Entails.trans (Entails.of_eq (by sep_perm : _ =
            (BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
             ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sK ∗
             ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sV ∗
             BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lV lK lEs.length ∗
             BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rV rK rEs.length ∗
             BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lE ∗
             BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rE ∗
             BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rE ∗
             keyHeap sK sep.1 ∗ valHeap sV sep.2 ∗
             HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗
             HeapElemsOwn keyHeap rK (rEs.map Prod.fst) ∗ HeapElemsOwn valHeap rV (rEs.map Prod.snd) ∗
             block leftPtr 728 ∗ block rightPtr 728 ∗
             BTreeParentHdrsAt btreeLayout24x32 leftPtr 0 lE ∗
             BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap lE lCs ∗
             BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap rE rCs))) ?_
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))))
          exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl
  · rintro ⟨sK, sV, lV, lK, rV, rK, lE, rE⟩ rb rb'
      ⟨hc1, _, hc2, hlcap, hidx, hch, hz, hp, hwl, hwr, hsK, hsV,
       hlK, hlV, hrK, hallRK, hrV, hallRV, hmatch⟩
    simp only [rawSpec, F, btreeMap24x32BulkStealRightRawSpec, btreeMap24x32BulkStealRightSpec,
      BTreeMap24x32BalancingCtxKVAt]
    cases hL : left with
    | leaf lEs =>
      cases hR : right with
      | internal _ _ => simp [hL, hR] at hmatch
      | leaf rEs =>
        simp only [hL, hR, BTreeNode.entries] at hc2 hlcap hwl hwr hlK hlV hrK hrV hmatch ⊢
        rw [hmatch, stealFromRight_leaf_eq_bsr hc1 hc2]
        simp only [↓reduceIte, BTreeNode.isLeaf]
        have hlenL : (bsrNewLeft lEs sep rEs count).length = lK.length + count := by
          rw [bsrNewLeft_length _ _ _ hc1 hc2, hlK]
        have hlenR : (bsrNewRight rEs count).length = rK.length - count := by rw [bsrNewRight_length, hrK]
        have hgetK : rK.getD (count - 1) [] = rK[count - 1]'(by omega) := by
          simp [List.getD, List.getElem?_eq_getElem (by omega : count - 1 < rK.length)]
        have hgetV : rV.getD (count - 1) [] = rV[count - 1]'(by omega) := by
          simp [List.getD, List.getElem?_eq_getElem (by omega : count - 1 < rV.length)]
        have hk24 : (rK[count - 1]'(by omega)).length = 24 := allLen_getElem hallRK (by omega)
        have hv32 : (rV[count - 1]'(by omega)).length = 32 := allLen_getElem hallRV (by omega)
        have hKbsr := HeapElemsOwn_bsr (elemHeap := keyHeap) (lb := lK) (rb := rK)
          (l := lEs.map Prod.fst) (r := rEs.map Prod.fst) (sepB := sK) (sep := sep.1)
          hc1 (by simp; omega) (by simp [hlK]) (by simp [hrK])
        have hVbsr := HeapElemsOwn_bsr (elemHeap := valHeap) (lb := lV) (rb := rV)
          (l := lEs.map Prod.snd) (r := rEs.map Prod.snd) (sepB := sV) (sep := sep.2)
          hc1 (by simp; omega) (by simp [hlV]) (by simp [hrV])
        rw [hgetK, hgetV]
        refine pure_sepConj_intro_left ⟨hidx, by omega, fun _ => ⟨by simp [], by simp []⟩,
          fun h => by omega, btreeHeightWf_leaf _, btreeHeightWf_leaf _⟩ ?_
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeBalancingCtxHdrAt ctxPtr parentPtr 1 leftEdgeIdx leftPtr 0 rightPtr 0 ∗
           ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full (rK[count - 1]'(by omega)) ∗
           ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full (rV[count - 1]'(by omega)) ∗
           block leftPtr 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (bsrNewLeft lV sV rV count) (bsrNewLeft lK sK rK count) (lK.length + count) ∗
           block rightPtr 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr (bsrNewRight rV count) (bsrNewRight rK count) (rK.length - count) ∗
           (HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ keyHeap sK sep.1 ∗ HeapElemsOwn keyHeap rK (rEs.map Prod.fst)) ∗
           (HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗ valHeap sV sep.2 ∗ HeapElemsOwn valHeap rV (rEs.map Prod.snd))))) ?_
        rw [hKbsr, hVbsr, ← bsrNewLeft_map_fst, ← bsrNewLeft_map_snd,
            ← bsrNewRight_map_fst, ← bsrNewRight_map_snd, ← hlenL, ← hlenR]
        simp only [List.getElem_map]
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeBalancingCtxHdrAt ctxPtr parentPtr 1 leftEdgeIdx leftPtr 0 rightPtr 0 ∗
           (ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full (rK[count - 1]'(by omega)) ∗
            keyHeap (rK[count - 1]'(by omega)) (rEs[count - 1]'(by omega)).1 ∗
            ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full (rV[count - 1]'(by omega)) ∗
            valHeap (rV[count - 1]'(by omega)) (rEs[count - 1]'(by omega)).2) ∗
           (block leftPtr 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (bsrNewLeft lV sV rV count) (bsrNewLeft lK sK rK count) (bsrNewLeft lEs sep rEs count).length ∗
            HeapElemsOwn keyHeap (bsrNewLeft lK sK rK count) ((bsrNewLeft lEs sep rEs count).map Prod.fst) ∗
            HeapElemsOwn valHeap (bsrNewLeft lV sV rV count) ((bsrNewLeft lEs sep rEs count).map Prod.snd)) ∗
           (block rightPtr 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr (bsrNewRight rV count) (bsrNewRight rK count) (bsrNewRight rEs count).length ∗
            HeapElemsOwn keyHeap (bsrNewRight rK count) ((bsrNewRight rEs count).map Prod.fst) ∗
            HeapElemsOwn valHeap (bsrNewRight rV count) ((bsrNewRight rEs count).map Prod.snd))))) ?_
        refine Entails.trans (sepConj_mono Entails.rfl
          (sepConj_mono (pack_reloc_sep keyHeap valHeap parentPtr leftEdgeIdx _ _ hk24 hv32)
            (sepConj_mono (pack_leaf_body block keyHeap valHeap leftPtr _ _ _)
              (pack_leaf_body block keyHeap valHeap rightPtr _ _ _)))) ?_
        exact Entails.of_eq (by sep_perm)
    | internal lEs lCs =>
      cases hR : right with
      | leaf _ => simp [hL, hR] at hmatch
      | internal rEs rCs =>
        simp only [hL, hR, BTreeNode.entries] at hc2 hlcap hwl hwr hlK hlV hrK hrV hmatch ⊢
        rcases hmatch with ⟨hpos, hlElen, hlClen, hrElen, hrClen⟩
        have hne0 : childH ≠ 0 := by omega
        rw [stealFromRight_internal_eq_bsr hc1 hc2]
        simp only [hne0, ↓reduceIte, BTreeNode.isLeaf]
        have ⟨hwl', hwr'⟩ := btreeHeightWf_internal_bsr (sep := sep) (count := count) hpos hwl hwr
        have hlenL : (bsrNewLeft lEs sep rEs count).length = lK.length + count := by
          rw [bsrNewLeft_length _ _ _ hc1 hc2, hlK]
        have hlenR : (bsrNewRight rEs count).length = rK.length - count := by rw [bsrNewRight_length, hrK]
        have hgetK : rK.getD (count - 1) [] = rK[count - 1]'(by omega) := by
          simp [List.getD, List.getElem?_eq_getElem (by omega : count - 1 < rK.length)]
        have hgetV : rV.getD (count - 1) [] = rV[count - 1]'(by omega) := by
          simp [List.getD, List.getElem?_eq_getElem (by omega : count - 1 < rV.length)]
        have hk24 : (rK[count - 1]'(by omega)).length = 24 := allLen_getElem hallRK (by omega)
        have hv32 : (rV[count - 1]'(by omega)).length = 32 := allLen_getElem hallRV (by omega)
        have hKbsr := HeapElemsOwn_bsr (elemHeap := keyHeap) (lb := lK) (rb := rK)
          (l := lEs.map Prod.fst) (r := rEs.map Prod.fst) (sepB := sK) (sep := sep.1)
          hc1 (by simp; omega) (by simp [hlK]) (by simp [hrK])
        have hVbsr := HeapElemsOwn_bsr (elemHeap := valHeap) (lb := lV) (rb := rV)
          (l := lEs.map Prod.snd) (r := rEs.map Prod.snd) (sepB := sV) (sep := sep.2)
          hc1 (by simp; omega) (by simp [hlV]) (by simp [hrV])
        have hlenEL : (bsrNewLeftEdges lE rE count).length = (bsrNewLeftEdges lCs rCs count).length := by
          rw [bsrNewLeftEdges_length _ _ (by omega), bsrNewLeftEdges_length _ _ (by omega), hlElen]
        have hlenER : (bsrNewRightEdges rE count).length = (bsrNewRightEdges rCs count).length := by
          simp [bsrNewRightEdges_length, hrElen]
        have hhdrJoin : (BTreeParentHdrsAt btreeLayout24x32 leftPtr 0 lE ∗
            BTreeParentHdrsAt btreeLayout24x32 leftPtr (lK.length + 1) (rE.take count)) =
            BTreeParentHdrsAt btreeLayout24x32 leftPtr 0 (bsrNewLeftEdges lE rE count) := by
          simp only [bsrNewLeftEdges]
          rw [BTreeParentHdrsAt_append, Nat.zero_add, show lE.length = lK.length + 1 by omega]
        have hbodySplit : (BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap lE lCs ∗
            BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap rE rCs) =
            (BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap
              (bsrNewLeftEdges lE rE count) (bsrNewLeftEdges lCs rCs count) ∗
             BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap
              (bsrNewRightEdges rE count) (bsrNewRightEdges rCs count)) := by
          rw [btreeChildrenBodyKV_split_at block btreeLayout24x32 keyHeap valHeap hrElen
                (i := count) (by omega)]
          simp only [bsrNewLeftEdges, bsrNewRightEdges]
          rw [btreeChildrenBodyKV_append block btreeLayout24x32 keyHeap valHeap _ _ _ _ hlElen]
          sep_perm
        rw [hgetK, hgetV]
        refine pure_sepConj_intro_left ⟨hidx, hch, False.elim,
          fun _ => ⟨by simp [], by simp []⟩, hwl', hwr'⟩ ?_
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
           ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full (rK[count - 1]'(by omega)) ∗
           ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full (rV[count - 1]'(by omega)) ∗
           block leftPtr 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (bsrNewLeft lV sV rV count) (bsrNewLeft lK sK rK count) (lK.length + count) ∗
           BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bsrNewLeftEdges lE rE count) ∗
           block rightPtr 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr (bsrNewRight rV count) (bsrNewRight rK count) (rK.length - count) ∗
           BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bsrNewRightEdges rE count) ∗
           (BTreeParentHdrsAt btreeLayout24x32 leftPtr 0 lE ∗
            BTreeParentHdrsAt btreeLayout24x32 leftPtr (lK.length + 1) (rE.take count)) ∗
           BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (bsrNewRightEdges rE count) ∗
           (BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap lE lCs ∗
            BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap rE rCs) ∗
           (HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ keyHeap sK sep.1 ∗ HeapElemsOwn keyHeap rK (rEs.map Prod.fst)) ∗
           (HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗ valHeap sV sep.2 ∗ HeapElemsOwn valHeap rV (rEs.map Prod.snd))))) ?_
        rw [hhdrJoin, hbodySplit, hKbsr, hVbsr, ← bsrNewLeft_map_fst, ← bsrNewLeft_map_snd,
            ← bsrNewRight_map_fst, ← bsrNewRight_map_snd, ← hlenL, ← hlenR]
        simp only [List.getElem_map]
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
           (ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full (rK[count - 1]'(by omega)) ∗
            keyHeap (rK[count - 1]'(by omega)) (rEs[count - 1]'(by omega)).1 ∗
            ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full (rV[count - 1]'(by omega)) ∗
            valHeap (rV[count - 1]'(by omega)) (rEs[count - 1]'(by omega)).2) ∗
           (block leftPtr 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (bsrNewLeft lV sV rV count) (bsrNewLeft lK sK rK count) (bsrNewLeft lEs sep rEs count).length ∗
            BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bsrNewLeftEdges lE rE count) ∗
            HeapElemsOwn keyHeap (bsrNewLeft lK sK rK count) ((bsrNewLeft lEs sep rEs count).map Prod.fst) ∗
            HeapElemsOwn valHeap (bsrNewLeft lV sV rV count) ((bsrNewLeft lEs sep rEs count).map Prod.snd) ∗
            (BTreeParentHdrsAt btreeLayout24x32 leftPtr 0 (bsrNewLeftEdges lE rE count) ∗
             BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap (bsrNewLeftEdges lE rE count) (bsrNewLeftEdges lCs rCs count))) ∗
           (block rightPtr 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr (bsrNewRight rV count) (bsrNewRight rK count) (bsrNewRight rEs count).length ∗
            BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bsrNewRightEdges rE count) ∗
            HeapElemsOwn keyHeap (bsrNewRight rK count) ((bsrNewRight rEs count).map Prod.fst) ∗
            HeapElemsOwn valHeap (bsrNewRight rV count) ((bsrNewRight rEs count).map Prod.snd) ∗
            (BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (bsrNewRightEdges rE count) ∗
             BTreeChildrenBodyKV block btreeLayout24x32 keyHeap valHeap (bsrNewRightEdges rE count) (bsrNewRightEdges rCs count)))))) ?_
        rw [← btreeChildrenOwnKV_split_hdrs block btreeLayout24x32 keyHeap valHeap leftPtr 0 _ _ hlenEL,
            ← btreeChildrenOwnKV_split_hdrs block btreeLayout24x32 keyHeap valHeap rightPtr 0 _ _ hlenER]
        refine Entails.trans (sepConj_mono Entails.rfl
          (sepConj_mono (pack_reloc_sep keyHeap valHeap parentPtr leftEdgeIdx _ _ hk24 hv32)
            (sepConj_mono
              (pack_internal_body block keyHeap valHeap leftPtr _ _ _ _ _ hlenEL
                (by rw [bsrNewLeftEdges_length _ _ (by omega), hlClen, hlenL, hlK]; omega))
              (pack_internal_body block keyHeap valHeap rightPtr _ _ _ _ _ hlenER
                (by rw [bsrNewRightEdges_length, hrClen, hlenR, hrK]; omega))))) ?_
        exact Entails.of_eq (by sep_perm)

/-- Lift a raw-slot `merge_tracking_child_edge` proof to the high-level KV-node contract for
    arbitrary `(K, V, keyHeap, valHeap, deallocOps)`. -/
theorem btreeMap24x32MergeTracking_kv_of_raw {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entry : BitVec 64} {ctx : SepProp}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr sretPtr parentPtr : BitVec 64)
    (pLks pRks : List (K × V)) (pLps pRps : List (BitVec 64)) (pLcs pRcs : List (BTreeNode K V))
    (leftPtr rightPtr : BitVec 64) (left : BTreeNode K V) (sep : K × V) (right : BTreeNode K V)
    (childH : Nat) (isRight : Bool) (edgeIdx : Nat) (b0 : B)
    (hraw : ∀ pVals pKeys lVals lKeys rVals rKeys lEdges rEdges,
      AbiCallOk onExit entry ctx
        (btreeMap24x32MergeTrackingRawSpec deallocOps ctxPtr sretPtr parentPtr
          pLks.length childH leftPtr rightPtr isRight edgeIdx
          pVals pKeys lVals lKeys rVals rKeys (pLps ++ leftPtr :: rightPtr :: pRps) lEdges rEdges b0)) :
    AbiCallOk onExit entry ctx
      (btreeMap24x32MergeTrackingSpec deallocOps keyHeap valHeap ctxPtr sretPtr parentPtr
        pLks pRks pLps pRps pLcs pRcs leftPtr rightPtr left sep right childH isRight edgeIdx b0) := by
  let pEdges := pLps ++ leftPtr :: rightPtr :: pRps
  let α := List (List (BitVec 8)) × List (List (BitVec 8)) ×
    List (List (BitVec 8)) × List (List (BitVec 8)) ×
    List (List (BitVec 8)) × List (List (BitVec 8)) ×
    List (BitVec 64) × List (BitVec 64)
  let rawSpec : α → AbiSpec := fun ⟨pV, pK, lV, lK, rV, rK, lE, rE⟩ =>
    btreeMap24x32MergeTrackingRawSpec deallocOps ctxPtr sretPtr parentPtr
      pLks.length childH leftPtr rightPtr isRight edgeIdx
      pV pK lV lK rV rK pEdges lE rE b0
  let P : α → Prop := fun ⟨pV, pK, lV, lK, rV, rK, lE, rE⟩ =>
    pLps.length = pLks.length ∧ pLcs.length = pLks.length ∧
    pRps.length = pRks.length ∧ pRcs.length = pRks.length ∧
    pK.length = (pLks ++ sep :: pRks).length ∧ pV.length = (pLks ++ sep :: pRks).length ∧
    lK.length = left.entries.length ∧ lV.length = left.entries.length ∧
    rK.length = right.entries.length ∧ rV.length = right.entries.length ∧
    match left, right with
    | .leaf _, .leaf _ => childH = 0
    | .internal _ lCs, .internal _ rCs =>
        0 < childH ∧ lE.length = lCs.length ∧ lCs.length = left.entries.length + 1 ∧
        rE.length = rCs.length ∧ rCs.length = right.entries.length + 1
    | _, _ => False
  let F : α → SepProp := fun ⟨pV, pK, lV, lK, rV, rK, lE, rE⟩ =>
    deallocOps.block parentPtr 728 ∗
    BTreeParentHdrAt btreeLayout24x32 leftPtr parentPtr (some pLks.length) ∗
    HeapElemsOwn keyHeap pK ((pLks ++ sep :: pRks).map Prod.fst) ∗
    HeapElemsOwn valHeap pV ((pLks ++ sep :: pRks).map Prod.snd) ∗
    HeapElemsOwn keyHeap lK (left.entries.map Prod.fst) ∗
    HeapElemsOwn valHeap lV (left.entries.map Prod.snd) ∗
    HeapElemsOwn keyHeap rK (right.entries.map Prod.fst) ∗
    HeapElemsOwn valHeap rV (right.entries.map Prod.snd) ∗
    BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 pLps pLcs ∗
    BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
    match left, right with
    | .leaf _, .leaf _ => deallocOps.block leftPtr 632
    | .internal _ lCs, .internal _ rCs =>
        deallocOps.block leftPtr 728 ∗
        BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr 0 lE lCs ∗
        BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rE rCs
    | _, _ => ⌜False⌝
  refine abiCallOk_exists_frame (α := α) (rawSpec := rawSpec) (P := P) (F := F)
    (fun _ => Nat.le_refl _) ?_ ?_
    (fun a _ => hraw a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2)
  · intro rb
    simp only [btreeMap24x32MergeTrackingSpec, BTreeInternalBodyKV]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx8, hedge, hcap, hLp, hLc, hRp, hRc, hz, hp, hch, hsret1, hsret2, hsret3⟩ => ?_
    refine Entails.trans (Entails.of_eq (by sep_perm : _ =
      ((∃ₛ pV pK, ⌜pEdges.length = (pLcs ++ left :: right :: pRcs).length ∧
          (pLcs ++ left :: right :: pRcs).length = (pLks ++ sep :: pRks).length + 1⌝ ∗
          deallocOps.block parentPtr 728 ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr pV pK (pLks ++ sep :: pRks).length ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr pEdges ∗
          HeapElemsOwn keyHeap pK ((pLks ++ sep :: pRks).map Prod.fst) ∗
          HeapElemsOwn valHeap pV ((pLks ++ sep :: pRks).map Prod.snd) ∗
          BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0
            pEdges (pLcs ++ left :: right :: pRcs)) ∗
       BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
       ptsToUninit sretPtr 24 ∗ deallocOps.pool b0))) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pV => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pK => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, _⟩ => ?_
    have hchSplit : BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0
        pEdges (pLcs ++ left :: right :: pRcs) =
        (BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 pLps pLcs ∗
         BTreeParentHdrAt btreeLayout24x32 leftPtr parentPtr (some pLks.length) ∗
         BTreeNodeBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr left ∗
         BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (pLks.length + 1)) ∗
         BTreeNodeBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rightPtr right ∗
         BTreeParentHdrsAt btreeLayout24x32 parentPtr (pLks.length + 2) pRps ∗
         BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs) := by
      simp only [pEdges]
      rw [btreeChildrenOwnKV_append deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 _ _ _ _ (by omega),
          Nat.zero_add, hLp, btreeChildrenOwnKV_cons, btreeChildrenOwnKV_cons,
          btreeNodeOwnKV_eq_hdr_body, btreeNodeOwnKV_eq_hdr_body,
          btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr
            (pLks.length + 1 + 1) pRps pRcs (by omega)]
      simp only [show pLks.length + 1 + 1 = pLks.length + 2 by omega]; sep_perm
    rw [hchSplit]
    have hdropR : pEdges.drop (pLks.length + 2) = pRps := by
      simp only [pEdges, List.drop_append, hLp, show pLks.length + 2 - pLks.length = 2 by omega]
      rw [List.drop_of_length_le (by omega)]; rfl
    have hgetL : pEdges[pLks.length]? = some leftPtr := by
      simp only [pEdges]; rw [List.getElem?_append_right (by omega), show pLks.length - pLps.length = 0 by omega]; rfl
    have hgetR : pEdges[pLks.length + 1]? = some rightPtr := by
      simp only [pEdges]; rw [List.getElem?_append_right (by omega), show pLks.length + 1 - pLps.length = 1 by omega]; rfl
    refine Entails.trans (Entails.of_eq (by sep_perm : _ =
      (BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr pV pK (pLks ++ sep :: pRks).length ∗
       BTreeNodeBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr left ∗
       BTreeNodeBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rightPtr right ∗
       deallocOps.block parentPtr 728 ∗ BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr pEdges ∗
       HeapElemsOwn keyHeap pK ((pLks ++ sep :: pRks).map Prod.fst) ∗
       HeapElemsOwn valHeap pV ((pLks ++ sep :: pRks).map Prod.snd) ∗
       BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 pLps pLcs ∗
       BTreeParentHdrAt btreeLayout24x32 leftPtr parentPtr (some pLks.length) ∗
       BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (pLks.length + 1)) ∗
       BTreeParentHdrsAt btreeLayout24x32 parentPtr (pLks.length + 2) pRps ∗
       BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
       BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
       ptsToUninit sretPtr 24 ∗ deallocOps.pool b0))) ?_
    refine Entails.trans (sepConj_mono (rawSlots_extract_pure _ _ _ _) Entails.rfl) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpcap, hpK, _, hpV, _⟩ => ?_
    cases hL : left with
    | leaf lEs =>
      cases hR : right with
      | internal _ _ =>
        exfalso; by_cases h0 : childH = 0
        · exact absurd (hz h0).2 (by simp [hR, BTreeNode.isLeaf])
        · exact absurd (hp (by omega)).1 (by simp [hL, BTreeNode.isLeaf])
      | leaf rEs =>
        have h0 : childH = 0 :=
          Classical.byContradiction fun hne => absurd (hp (by omega)).1 (by simp [hL, BTreeNode.isLeaf])
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeNodeBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr (.leaf lEs) ∗
           BTreeNodeBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rightPtr (.leaf rEs) ∗
           BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr pV pK (pLks ++ sep :: pRks).length ∗
           deallocOps.block parentPtr 728 ∗ BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr pEdges ∗
           HeapElemsOwn keyHeap pK ((pLks ++ sep :: pRks).map Prod.fst) ∗
           HeapElemsOwn valHeap pV ((pLks ++ sep :: pRks).map Prod.snd) ∗
           BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 pLps pLcs ∗
           BTreeParentHdrAt btreeLayout24x32 leftPtr parentPtr (some pLks.length) ∗
           BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (pLks.length + 1)) ∗
           BTreeParentHdrsAt btreeLayout24x32 parentPtr (pLks.length + 2) pRps ∗
           BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
           BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
           ptsToUninit sretPtr 24 ∗ deallocOps.pool b0))) ?_
        refine Entails.trans (sepConj_mono (unpack_leaf_body deallocOps.block keyHeap valHeap leftPtr lEs)
          (sepConj_mono (unpack_leaf_body deallocOps.block keyHeap valHeap rightPtr rEs) Entails.rfl)) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lV => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lK => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hlK, _, hlV, _⟩ => ?_
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          ((∃ₛ rV rK, ⌜rEs.length ≤ BTREE_CAPACITY ∧ rK.length = rEs.length ∧ AllLen 24 rK ∧
              rV.length = rEs.length ∧ AllLen 32 rV⌝ ∗
              deallocOps.block rightPtr 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rV rK rEs.length ∗
              HeapElemsOwn keyHeap rK (rEs.map Prod.fst) ∗ HeapElemsOwn valHeap rV (rEs.map Prod.snd)) ∗
           deallocOps.block leftPtr 632 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lV lK lEs.length ∗
           HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗
           BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr pV pK (pLks ++ sep :: pRks).length ∗
           deallocOps.block parentPtr 728 ∗ BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr pEdges ∗
           HeapElemsOwn keyHeap pK ((pLks ++ sep :: pRks).map Prod.fst) ∗
           HeapElemsOwn valHeap pV ((pLks ++ sep :: pRks).map Prod.snd) ∗
           BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 pLps pLcs ∗
           BTreeParentHdrAt btreeLayout24x32 leftPtr parentPtr (some pLks.length) ∗
           BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (pLks.length + 1)) ∗
           BTreeParentHdrsAt btreeLayout24x32 parentPtr (pLks.length + 2) pRps ∗
           BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
           BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
           ptsToUninit sretPtr 24 ∗ deallocOps.pool b0))) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun rV => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun rK => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hrK, _, hrV, _⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ (pV, pK, lV, lK, rV, rK, [], []))
        refine pure_sepConj_intro_left ?_ ?_
        · simp only [P, BTreeNode.entries, hL, hR]; exact ⟨hLp, hLc, hRp, hRc, hpK, hpV, hlK, hlV, hrK, hrV, h0⟩
        · simp only [rawSpec, F, btreeMap24x32MergeTrackingRawSpec, BTreeNode.entries, h0, ↓reduceIte,
            nodeAllocBytes24x32_zero, hL, hR, sepConj_assoc] at hedge hcap ⊢
          refine pure_sepConj_intro_left
            ⟨hx0, hx1, hx2, hx8, by simp [hpK], by omega, by omega,
              by cases isRight <;> simp at hedge ⊢ <;> omega, by omega,
              by simp [pEdges, hpK]; omega, hgetL, hgetR, hsret1, hsret2, hsret3⟩ ?_
          rw [hpK, hlK, hrK, hdropR]; sep_perm
    | internal lEs lCs =>
      cases hR : right with
      | leaf _ =>
        exfalso; by_cases h0 : childH = 0
        · exact absurd (hz h0).1 (by simp [hL, BTreeNode.isLeaf])
        · exact absurd (hp (by omega)).2 (by simp [hR, BTreeNode.isLeaf])
      | internal rEs rCs =>
        have hpos : 0 < childH :=
          Classical.byContradiction fun h0 => absurd (hz (by omega)).1 (by simp [hL, BTreeNode.isLeaf])
        have hne0 : childH ≠ 0 := by omega
        have halloc : nodeAllocBytes24x32 childH = 728 := by unfold nodeAllocBytes24x32; simp [hne0]
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeNodeBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr (.internal lEs lCs) ∗
           BTreeNodeBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rightPtr (.internal rEs rCs) ∗
           BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr pV pK (pLks ++ sep :: pRks).length ∗
           deallocOps.block parentPtr 728 ∗ BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr pEdges ∗
           HeapElemsOwn keyHeap pK ((pLks ++ sep :: pRks).map Prod.fst) ∗
           HeapElemsOwn valHeap pV ((pLks ++ sep :: pRks).map Prod.snd) ∗
           BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 pLps pLcs ∗
           BTreeParentHdrAt btreeLayout24x32 leftPtr parentPtr (some pLks.length) ∗
           BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (pLks.length + 1)) ∗
           BTreeParentHdrsAt btreeLayout24x32 parentPtr (pLks.length + 2) pRps ∗
           BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
           BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
           ptsToUninit sretPtr 24 ∗ deallocOps.pool b0))) ?_
        refine Entails.trans (sepConj_mono (unpack_internal_body deallocOps.block keyHeap valHeap leftPtr lEs lCs)
          (sepConj_mono (unpack_internal_body deallocOps.block keyHeap valHeap rightPtr rEs rCs) Entails.rfl)) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lV => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lK => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun lE => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hlK, _, hlV, _, hlElen, hlClen⟩ => ?_
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          ((∃ₛ rV rK rE, ⌜rEs.length ≤ BTREE_CAPACITY ∧ rK.length = rEs.length ∧ AllLen 24 rK ∧
              rV.length = rEs.length ∧ AllLen 32 rV ∧ rE.length = rCs.length ∧ rCs.length = rEs.length + 1⌝ ∗
              deallocOps.block rightPtr 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rV rK rEs.length ∗
              BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rE ∗
              HeapElemsOwn keyHeap rK (rEs.map Prod.fst) ∗ HeapElemsOwn valHeap rV (rEs.map Prod.snd) ∗
              BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap rightPtr 0 rE rCs) ∗
           deallocOps.block leftPtr 728 ∗ BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lV lK lEs.length ∗
           BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lE ∗
           HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗
           BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr 0 lE lCs ∗
           BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr pV pK (pLks ++ sep :: pRks).length ∗
           deallocOps.block parentPtr 728 ∗ BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr pEdges ∗
           HeapElemsOwn keyHeap pK ((pLks ++ sep :: pRks).map Prod.fst) ∗
           HeapElemsOwn valHeap pV ((pLks ++ sep :: pRks).map Prod.snd) ∗
           BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 pLps pLcs ∗
           BTreeParentHdrAt btreeLayout24x32 leftPtr parentPtr (some pLks.length) ∗
           BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (pLks.length + 1)) ∗
           BTreeParentHdrsAt btreeLayout24x32 parentPtr (pLks.length + 2) pRps ∗
           BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
           BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
           ptsToUninit sretPtr 24 ∗ deallocOps.pool b0))) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun rV => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun rK => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun rE => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hrK, _, hrV, _, hrElen, hrClen⟩ => ?_
        rw [btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap rightPtr 0 rE rCs hrElen]
        refine Entails.trans ?_ (sepExists_intro _ (pV, pK, lV, lK, rV, rK, lE, rE))
        refine pure_sepConj_intro_left ?_ ?_
        · simp only [P, BTreeNode.entries, hL, hR]
          exact ⟨hLp, hLc, hRp, hRc, hpK, hpV, hlK, hlV, hrK, hrV, hpos, hlElen, hlClen, hrElen, hrClen⟩
        · simp only [rawSpec, F, btreeMap24x32MergeTrackingRawSpec, BTreeNode.entries, hne0, ↓reduceIte,
            halloc, hL, hR, sepConj_assoc] at hedge hcap ⊢
          refine pure_sepConj_intro_left
            ⟨hx0, hx1, hx2, hx8, by simp [hpK], by omega, by omega,
              by cases isRight <;> simp at hedge ⊢ <;> omega, hch,
              by simp [pEdges, hpK]; omega, hgetL, hgetR, hsret1, hsret2, hsret3⟩ ?_
          rw [hpK, hlK, hrK, hdropR]
          refine Entails.trans (Entails.of_eq (by sep_perm : _ =
            (BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
             ptsToUninit sretPtr 24 ∗ deallocOps.pool b0 ∗
             BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr pV pK (pLks ++ sep :: pRks).length ∗
             BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr pEdges ∗
             BTreeParentHdrsAt btreeLayout24x32 parentPtr (pLks.length + 2) pRps ∗
             BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lV lK lEs.length ∗
             BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rV rK rEs.length ∗
             BTreeParentHdrAt btreeLayout24x32 rightPtr parentPtr (some (pLks.length + 1)) ∗
             deallocOps.block rightPtr 728 ∗
             BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lE ∗
             BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rE ∗
             BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rE ∗
             deallocOps.block parentPtr 728 ∗
             BTreeParentHdrAt btreeLayout24x32 leftPtr parentPtr (some pLks.length) ∗
             HeapElemsOwn keyHeap pK ((pLks ++ sep :: pRks).map Prod.fst) ∗
             HeapElemsOwn valHeap pV ((pLks ++ sep :: pRks).map Prod.snd) ∗
             HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗
             HeapElemsOwn keyHeap rK (rEs.map Prod.fst) ∗ HeapElemsOwn valHeap rV (rEs.map Prod.snd) ∗
             BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 pLps pLcs ∗
             BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
             deallocOps.block leftPtr 728 ∗
             BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr 0 lE lCs ∗
             BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rE rCs))) ?_
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                (sepConj_mono Entails.rfl ?_)))))))))
          exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl
  · rintro ⟨pV, pK, lV, lK, rV, rK, lE, rE⟩ rb rb'
      ⟨hLp, hLc, hRp, hRc, hpK, hpV, hlK, hlV, hrK, hrV, hmatch⟩
    simp only [rawSpec, F, btreeMap24x32MergeTrackingRawSpec, btreeMap24x32MergeTrackingSpec,
      BTreeInternalBodyKV]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun b1 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hstep => ?_
    have hdropR : pEdges.drop (pLks.length + 2) = pRps := by
      simp only [pEdges, List.drop_append, hLp, show pLks.length + 2 - pLks.length = 2 by omega]
      rw [List.drop_of_length_le (by omega)]; rfl
    have hnewPE : mtNewParentEdges pEdges pLks.length = pLps ++ leftPtr :: pRps := by
      simp only [mtNewParentEdges, pEdges, List.take_append, List.drop_append, hLp,
        show pLks.length + 1 - pLks.length = 1 by omega,
        show pLks.length + 2 - pLks.length = 2 by omega]
      rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]; simp
    have hlenP : (pLks ++ pRks).length = pK.length - 1 := by simp [hpK]
    have hgetPK : pK.getD pLks.length [] = pK[pLks.length]'(by simp [hpK]) := by
      simp [List.getD, List.getElem?_eq_getElem (by simp [hpK] : pLks.length < pK.length)]
    have hgetPV : pV.getD pLks.length [] = pV[pLks.length]'(by simp [hpV]) := by
      simp [List.getD, List.getElem?_eq_getElem (by simp [hpV] : pLks.length < pV.length)]
    have hPKsplit := HeapElemsOwn_mt_parent (elemHeap := keyHeap) (pb := pK)
      (p := (pLks ++ sep :: pRks).map Prod.fst) (by simp [hpK]) (idx := pLks.length) (by simp)
    have hPVsplit := HeapElemsOwn_mt_parent (elemHeap := valHeap) (pb := pV)
      (p := (pLks ++ sep :: pRks).map Prod.snd) (by simp [hpV]) (idx := pLks.length) (by simp)
    have hgetSepK : ((pLks ++ sep :: pRks).map Prod.fst)[pLks.length]'(by simp) = sep.1 := by
      simp [List.map_append]
    have hgetSepV : ((pLks ++ sep :: pRks).map Prod.snd)[pLks.length]'(by simp) = sep.2 := by
      simp [List.map_append]
    have hmtPK : mtNewParent ((pLks ++ sep :: pRks).map Prod.fst) pLks.length =
        (pLks ++ pRks).map Prod.fst := by
      rw [← mtNewParent_map_fst, mtNewParent_split]
    have hmtPV : mtNewParent ((pLks ++ sep :: pRks).map Prod.snd) pLks.length =
        (pLks ++ pRks).map Prod.snd := by
      rw [← mtNewParent_map_snd, mtNewParent_split]
    rw [hdropR, hnewPE, hgetPK, hgetPV]
    cases hL : left with
    | leaf lEs =>
      cases hR : right with
      | internal _ _ => simp [hL, hR] at hmatch
      | leaf rEs =>
        simp only [hL, hR, BTreeNode.entries] at hlK hlV hrK hrV hmatch ⊢
        rw [hmatch]; simp only [↓reduceIte]
        let merged := BTreeNode.leaf (mtNewLeft lEs sep rEs)
        let newEdgeIdx := (if isRight then lEs.length + 1 else 0) + edgeIdx
        have hmt : mergeTrackingChildEdge (.leaf lEs) sep (.leaf rEs) isRight edgeIdx =
            some (merged, newEdgeIdx) := by
          rw [mergeTrackingChildEdge_leaf_eq_mt]; cases isRight <;> simp [merged, newEdgeIdx]
        have hlenM : (mtNewLeft lEs sep rEs).length = lK.length + 1 + rK.length := by
          rw [mtNewLeft_length, hlK, hrK]
        refine Entails.trans ?_ (sepExists_intro _ merged)
        refine Entails.trans ?_ (sepExists_intro _ newEdgeIdx)
        refine Entails.trans ?_ (sepExists_intro _ b1)
        refine pure_sepConj_intro_left ⟨hmt, by simpa [hmatch] using hstep⟩ ?_
        rw [show ((if isRight then lK.length + 1 else 0) + edgeIdx) = newEdgeIdx by
          simp [newEdgeIdx, hlK]]
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeBalancingCtxHdrAt ctxPtr parentPtr 1 pLks.length leftPtr 0 rightPtr 0 ∗
           BTreeMergeTrackingSretAt sretPtr leftPtr 0 newEdgeIdx ∗
           (deallocOps.block parentPtr 728 ∗
            BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr (mtNewParent pV pLks.length) (mtNewParent pK pLks.length) (pK.length - 1) ∗
            BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr (pLps ++ leftPtr :: pRps) ∗
            HeapElemsOwn keyHeap pK ((pLks ++ sep :: pRks).map Prod.fst) ∗
            HeapElemsOwn valHeap pV ((pLks ++ sep :: pRks).map Prod.snd) ∗
            HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗
            HeapElemsOwn keyHeap rK (rEs.map Prod.fst) ∗ HeapElemsOwn valHeap rV (rEs.map Prod.snd) ∗
            BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 pLps pLcs ∗
            BTreeParentHdrAt btreeLayout24x32 leftPtr parentPtr (some pLks.length) ∗
            deallocOps.block leftPtr 632 ∗
            BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (mtNewLeft lV (pV[pLks.length]'(by simp [hpV])) rV)
              (mtNewLeft lK (pK[pLks.length]'(by simp [hpK])) rK) (lK.length + 1 + rK.length) ∗
            (BTreeParentHdrsAt btreeLayout24x32 parentPtr (pLks.length + 1) pRps ∗
             BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs)) ∗
           deallocOps.pool b1))) ?_
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono ?_ Entails.rfl))
        rw [hPKsplit, hPVsplit, hgetSepK, hgetSepV, hmtPK, hmtPV,
            ← btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr _ _ _ (by omega)]
        have hKmt := HeapElemsOwn_mt (elemHeap := keyHeap) (lb := lK) (rb := rK)
          (l := lEs.map Prod.fst) (r := rEs.map Prod.fst)
          (sepB := pK[pLks.length]'(by simp [hpK])) (sep := sep.1) (by simp [hlK])
        have hVmt := HeapElemsOwn_mt (elemHeap := valHeap) (lb := lV) (rb := rV)
          (l := lEs.map Prod.snd) (r := rEs.map Prod.snd)
          (sepB := pV[pLks.length]'(by simp [hpV])) (sep := sep.2) (by simp [hlV])
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (deallocOps.block parentPtr 728 ∗
           BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr (mtNewParent pV pLks.length) (mtNewParent pK pLks.length) (pK.length - 1) ∗
           BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr (pLps ++ leftPtr :: pRps) ∗
           HeapElemsOwn keyHeap (mtNewParent pK pLks.length) ((pLks ++ pRks).map Prod.fst) ∗
           HeapElemsOwn valHeap (mtNewParent pV pLks.length) ((pLks ++ pRks).map Prod.snd) ∗
           BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 pLps pLcs ∗
           BTreeParentHdrAt btreeLayout24x32 leftPtr parentPtr (some pLks.length) ∗
           (deallocOps.block leftPtr 632 ∗
            BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (mtNewLeft lV (pV[pLks.length]'(by simp [hpV])) rV)
              (mtNewLeft lK (pK[pLks.length]'(by simp [hpK])) rK) (lK.length + 1 + rK.length) ∗
            (HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ keyHeap (pK[pLks.length]'(by simp [hpK])) sep.1 ∗
             HeapElemsOwn keyHeap rK (rEs.map Prod.fst)) ∗
            (HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗ valHeap (pV[pLks.length]'(by simp [hpV])) sep.2 ∗
             HeapElemsOwn valHeap rV (rEs.map Prod.snd))) ∗
           BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr (pLks.length + 1) pRps pRcs))) ?_
        rw [hKmt, hVmt, ← mtNewLeft_map_fst, ← mtNewLeft_map_snd, ← hlenM]
        refine Entails.trans ?_ (sepExists_intro _ (mtNewParent pV pLks.length))
        refine Entails.trans ?_ (sepExists_intro _ (mtNewParent pK pLks.length))
        refine pure_sepConj_intro_left ⟨by simp [hLp, hLc, hRp, hRc], by simp [hLc, hRc]; omega⟩ ?_
        rw [hlenP,
            btreeChildrenOwnKV_append deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 _ _ _ _ (by omega),
            Nat.zero_add, hLp, btreeChildrenOwnKV_cons, btreeNodeOwnKV_eq_hdr_body]
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))))
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 pLps pLcs ∗
           (BTreeParentHdrAt btreeLayout24x32 leftPtr parentPtr (some pLks.length) ∗
            (deallocOps.block leftPtr 632 ∗
             BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (mtNewLeft lV (pV[pLks.length]'(by simp [hpV])) rV)
               (mtNewLeft lK (pK[pLks.length]'(by simp [hpK])) rK) (mtNewLeft lEs sep rEs).length ∗
             HeapElemsOwn keyHeap (mtNewLeft lK (pK[pLks.length]'(by simp [hpK])) rK) ((mtNewLeft lEs sep rEs).map Prod.fst) ∗
             HeapElemsOwn valHeap (mtNewLeft lV (pV[pLks.length]'(by simp [hpV])) rV) ((mtNewLeft lEs sep rEs).map Prod.snd))) ∗
           BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr (pLks.length + 1) pRps pRcs))) ?_
        exact sepConj_mono Entails.rfl (sepConj_mono (sepConj_mono Entails.rfl
          (pack_leaf_body deallocOps.block keyHeap valHeap leftPtr _ _ _)) Entails.rfl)
    | internal lEs lCs =>
      cases hR : right with
      | leaf _ => simp [hL, hR] at hmatch
      | internal rEs rCs =>
        simp only [hL, hR, BTreeNode.entries] at hlK hlV hrK hrV hmatch ⊢
        rcases hmatch with ⟨hpos, hlElen, hlClen, hrElen, hrClen⟩
        have hne0 : childH ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        let merged := BTreeNode.internal (mtNewLeft lEs sep rEs) (mtNewLeftEdges lCs rCs)
        let newEdgeIdx := (if isRight then lEs.length + 1 else 0) + edgeIdx
        have hmt : mergeTrackingChildEdge (.internal lEs lCs) sep (.internal rEs rCs) isRight edgeIdx =
            some (merged, newEdgeIdx) := by
          rw [mergeTrackingChildEdge_internal_eq_mt]; cases isRight <;> simp [merged, newEdgeIdx]
        have hlenM : (mtNewLeft lEs sep rEs).length = lK.length + 1 + rK.length := by
          rw [mtNewLeft_length, hlK, hrK]
        refine Entails.trans ?_ (sepExists_intro _ merged)
        refine Entails.trans ?_ (sepExists_intro _ newEdgeIdx)
        refine Entails.trans ?_ (sepExists_intro _ b1)
        refine pure_sepConj_intro_left ⟨hmt, hstep⟩ ?_
        rw [show ((if isRight then lK.length + 1 else 0) + edgeIdx) = newEdgeIdx by
          simp [newEdgeIdx, hlK]]
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) pLks.length leftPtr childH rightPtr childH ∗
           BTreeMergeTrackingSretAt sretPtr leftPtr childH newEdgeIdx ∗
           (deallocOps.block parentPtr 728 ∗
            BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr (mtNewParent pV pLks.length) (mtNewParent pK pLks.length) (pK.length - 1) ∗
            BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr (pLps ++ leftPtr :: pRps) ∗
            HeapElemsOwn keyHeap pK ((pLks ++ sep :: pRks).map Prod.fst) ∗
            HeapElemsOwn valHeap pV ((pLks ++ sep :: pRks).map Prod.snd) ∗
            HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗
            HeapElemsOwn keyHeap rK (rEs.map Prod.fst) ∗ HeapElemsOwn valHeap rV (rEs.map Prod.snd) ∗
            BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 pLps pLcs ∗
            BTreeParentHdrAt btreeLayout24x32 leftPtr parentPtr (some pLks.length) ∗
            deallocOps.block leftPtr 728 ∗
            BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (mtNewLeft lV (pV[pLks.length]'(by simp [hpV])) rV)
              (mtNewLeft lK (pK[pLks.length]'(by simp [hpK])) rK) (lK.length + 1 + rK.length) ∗
            BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lE rE) ∗
            BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr 0 lE lCs ∗
            (BTreeParentHdrsAt btreeLayout24x32 leftPtr (lK.length + 1) rE ∗
             BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rE rCs) ∗
            (BTreeParentHdrsAt btreeLayout24x32 parentPtr (pLks.length + 1) pRps ∗
             BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs)) ∗
           deallocOps.pool b1))) ?_
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono ?_ Entails.rfl))
        rw [hPKsplit, hPVsplit, hgetSepK, hgetSepV, hmtPK, hmtPV,
            ← btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr _ _ _ hrElen,
            ← btreeChildrenOwnKV_split_hdrs deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr _ _ _ (by omega)]
        have hKmt := HeapElemsOwn_mt (elemHeap := keyHeap) (lb := lK) (rb := rK)
          (l := lEs.map Prod.fst) (r := rEs.map Prod.fst)
          (sepB := pK[pLks.length]'(by simp [hpK])) (sep := sep.1) (by simp [hlK])
        have hVmt := HeapElemsOwn_mt (elemHeap := valHeap) (lb := lV) (rb := rV)
          (l := lEs.map Prod.snd) (r := rEs.map Prod.snd)
          (sepB := pV[pLks.length]'(by simp [hpV])) (sep := sep.2) (by simp [hlV])
        have hChJoin : (BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr 0 lE lCs ∗
            BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr (lK.length + 1) rE rCs) =
            BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr 0
              (mtNewLeftEdges lE rE) (mtNewLeftEdges lCs rCs) := by
          simp only [mtNewLeftEdges]
          rw [btreeChildrenOwnKV_append deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr 0 _ _ _ _ hlElen,
              Nat.zero_add, show lE.length = lK.length + 1 by omega]
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (deallocOps.block parentPtr 728 ∗
           BTreeRawNodeSlotsAt btreeLayout24x32 parentPtr (mtNewParent pV pLks.length) (mtNewParent pK pLks.length) (pK.length - 1) ∗
           BTreeRawEdgesSlotsAt btreeLayout24x32 parentPtr (pLps ++ leftPtr :: pRps) ∗
           HeapElemsOwn keyHeap (mtNewParent pK pLks.length) ((pLks ++ pRks).map Prod.fst) ∗
           HeapElemsOwn valHeap (mtNewParent pV pLks.length) ((pLks ++ pRks).map Prod.snd) ∗
           BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 pLps pLcs ∗
           BTreeParentHdrAt btreeLayout24x32 leftPtr parentPtr (some pLks.length) ∗
           (deallocOps.block leftPtr 728 ∗
            BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (mtNewLeft lV (pV[pLks.length]'(by simp [hpV])) rV)
              (mtNewLeft lK (pK[pLks.length]'(by simp [hpK])) rK) (lK.length + 1 + rK.length) ∗
            BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lE rE) ∗
            (HeapElemsOwn keyHeap lK (lEs.map Prod.fst) ∗ keyHeap (pK[pLks.length]'(by simp [hpK])) sep.1 ∗
             HeapElemsOwn keyHeap rK (rEs.map Prod.fst)) ∗
            (HeapElemsOwn valHeap lV (lEs.map Prod.snd) ∗ valHeap (pV[pLks.length]'(by simp [hpV])) sep.2 ∗
             HeapElemsOwn valHeap rV (rEs.map Prod.snd)) ∗
            (BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr 0 lE lCs ∗
             BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr (lK.length + 1) rE rCs)) ∗
           BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr (pLks.length + 1) pRps pRcs))) ?_
        rw [hKmt, hVmt, hChJoin, ← mtNewLeft_map_fst, ← mtNewLeft_map_snd, ← hlenM]
        refine Entails.trans ?_ (sepExists_intro _ (mtNewParent pV pLks.length))
        refine Entails.trans ?_ (sepExists_intro _ (mtNewParent pK pLks.length))
        refine pure_sepConj_intro_left ⟨by simp [hLp, hLc, hRp, hRc], by simp [hLc, hRc]; omega⟩ ?_
        rw [hlenP,
            btreeChildrenOwnKV_append deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 _ _ _ _ (by omega),
            Nat.zero_add, hLp, btreeChildrenOwnKV_cons, btreeNodeOwnKV_eq_hdr_body]
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))))
        refine Entails.trans (Entails.of_eq (by sep_perm : _ =
          (BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr 0 pLps pLcs ∗
           (BTreeParentHdrAt btreeLayout24x32 leftPtr parentPtr (some pLks.length) ∗
            (deallocOps.block leftPtr 728 ∗
             BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr (mtNewLeft lV (pV[pLks.length]'(by simp [hpV])) rV)
               (mtNewLeft lK (pK[pLks.length]'(by simp [hpK])) rK) (mtNewLeft lEs sep rEs).length ∗
             BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lE rE) ∗
             HeapElemsOwn keyHeap (mtNewLeft lK (pK[pLks.length]'(by simp [hpK])) rK) ((mtNewLeft lEs sep rEs).map Prod.fst) ∗
             HeapElemsOwn valHeap (mtNewLeft lV (pV[pLks.length]'(by simp [hpV])) rV) ((mtNewLeft lEs sep rEs).map Prod.snd) ∗
             BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leftPtr 0
               (mtNewLeftEdges lE rE) (mtNewLeftEdges lCs rCs))) ∗
           BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap parentPtr (pLks.length + 1) pRps pRcs))) ?_
        exact sepConj_mono Entails.rfl (sepConj_mono (sepConj_mono Entails.rfl
          (pack_internal_body deallocOps.block keyHeap valHeap leftPtr _ _ _ _ _
            (by simp [mtNewLeftEdges_length, hlElen, hrElen])
            (by rw [mtNewLeftEdges_length, hlClen, hrClen, hlenM, hlK, hrK]; omega))) Entails.rfl)

end VerifiedLibraries.RustStd.BTreeMap

end
