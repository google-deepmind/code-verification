/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Collections.RawTableReserveRehash16FxDecomp
public import VerifiedLibraries.RustStd.Proofs.Collections.RawTableReserveRehash16FxBase

/-!
# ProofLib V5 `resize` Branch (`RawTableReserveRehash16FxResize`)

Verifies the table-allocation, migration, and deallocation branch (Blocks `30..44`, `46..47`, `26`,
`49`) of `rawTableReserveRehash16FxCanonAtom` on ProofLib V5 Tier 0 `MidProg`, exporting
`resize_entry_wp`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections.ReserveRehash16Fx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure.SwissTable
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.RawTableReserveRehash16FxDecomp

/-! ## 1. Pure Helpers for Resize Scan, Probing, and Deallocation -/

private theorem cmge_mirror_eq {k pos : Nat}
    {entries : List (BucketEntry (BitVec 64) (BitVec 64))}
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k) (hpos : pos < 2 ^ k) :
    let ctrlBs := mirrorCtrlBytes (2 ^ k) (entries.map (BucketEntry.ctrlByte fxHash64))
    BitVec.truncate 64
        (mapSimdLanes false 8 ((leWord64 ctrlBs pos).zeroExtend 128)
          fun a => if !a.getLsbD 7 then 255#128 else 0#128) &&&
      0x8080808080808080#64 =
      expandHighBitMask (groupFullMask fxHash64 entries pos) := by
  intro ctrlBs
  rw [mapSimdLanes_cmgeZero8b_eq_pure,
      show (0x8080808080808080#64 : BitVec 64) = BITMASK_MASK from rfl]
  exact cmgeZero8b_mirrorCtrlBytes_and_bitmask hk2 hlen hpos

private theorem cmlt_mirror_eq {k pos : Nat}
    {entries : List (BucketEntry (BitVec 64) (BitVec 64))}
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k) (hpos : pos < 2 ^ k) :
    let ctrlBs := mirrorCtrlBytes (2 ^ k) (entries.map (BucketEntry.ctrlByte fxHash64))
    BitVec.truncate 64
      (mapSimdLanes false 8 ((leWord64 ctrlBs pos).zeroExtend 128)
        fun a => if a.getLsbD 7 = true then 255#128 else 0#128) =
      expandByteMask (groupSpecialMask fxHash64 entries pos) := by
  intro ctrlBs
  rw [mapSimdLanes_cmltZero8b_eq_pure]
  exact cmltZero8b_mirrorCtrlBytes hk2 hlen hpos

private theorem bvClz_bvRbit_expandHighBitMask_shr3 (m8 : BitVec 8) :
    BitVec.ofNat 64 (bvClz (bvRbit (expandHighBitMask m8))) >>> 3 =
      BitVec.ofNat 64 (lowestSetBit8 m8) := by
  rw [bvRbit64_eq_rbit64, bvClz64_eq_clz64]
  exact clz64_rbit64_expandHighBitMask_shr3 m8

private theorem bvClz_bvRbit_expandByteMask_shr3 (m8 : BitVec 8) :
    BitVec.ofNat 64 (bvClz (bvRbit (expandByteMask m8))) >>> 3 =
      BitVec.ofNat 64 (lowestSetBit8 m8) := by
  rw [bvRbit64_eq_rbit64, bvClz64_eq_clz64]
  exact clz64_rbit64_expandByteMask_shr3 m8

private theorem pos_add_lowest_and_mask {k pos : Nat} {m8 : BitVec 8}
    (hk30 : k ≤ 30) (hpos : pos < 2 ^ k) :
    (BitVec.ofNat 64 pos + BitVec.ofNat 64 (lowestSetBit8 m8)) &&& BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 ((pos + lowestSetBit8 m8) % 2 ^ k) := by
  have h2k : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hle8 : lowestSetBit8 m8 ≤ 8 := lowestSetBit8_le_eight m8
  apply BitVec.eq_of_toNat_eq
  rw [and_bucketMask_toNat _ (by omega : k ≤ 63), BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show pos < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show lowestSetBit8 m8 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show pos + lowestSetBit8 m8 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (pos + lowestSetBit8 m8) % 2 ^ k < 2 ^ 64 by
        have := Nat.mod_lt (pos + lowestSetBit8 m8) (Nat.two_pow_pos k); omega)]

private theorem mirrorCtrlBytes_getElem_primary {k idx : Nat}
    {entries : List (BucketEntry (BitVec 64) (BitVec 64))}
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    let ctrlBs := mirrorCtrlBytes (2 ^ k) (entries.map (BucketEntry.ctrlByte fxHash64))
    ctrlBs[idx]'(by rw [mirrorCtrlBytes_length (by simp [hlen]) (rr_pow2_ge4_cases hk2)]; omega) =
      (entries[idx]'(by omega)).ctrlByte fxHash64 := by
  intro ctrlBs
  have h1 := mirrorCtrlBytes_getElem_groupLaneByte
    (primary := entries.map (BucketEntry.ctrlByte fxHash64)) (pos := idx) (lane := 0)
    (by simp [hlen]; exact rr_pow2_ge4_cases hk2) (by simp [hlen]; exact hidx) (by omega)
  simp only [List.length_map, hlen, Nat.add_zero] at h1
  dsimp only [ctrlBs]; rw [h1]
  rcases rr_pow2_ge4_cases hk2 with h4 | h8
  · rw [groupLaneByte_of_four_bucket (by simp [hlen, h4]) (by omega)]
    simp only [Nat.add_zero, Nat.mod_eq_of_lt (by omega : idx < 4), List.getElem_map]
  · rw [groupLaneByte_of_ge_eight (by simp [hlen]; omega)]
    simp only [List.length_map, hlen, Nat.add_zero, Nat.mod_eq_of_lt hidx, List.getElem_map]

private theorem rr_mirror_write_addr_eq (ctrl : BitVec 64) {k idx : Nat} (hk30 : k ≤ 30) :
    ctrl + ((BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (2 ^ k - 1)) + 8#64 =
      ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) idx) := by
  have hlt : groupBeforeOffset (2 ^ k) idx < 2 ^ k := groupBeforeOffset_lt hk30
  have h2k : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hgb : (BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 (groupBeforeOffset (2 ^ k) idx) := by
    apply BitVec.eq_of_toNat_eq
    unfold groupBeforeOffset
    rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : ((BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat < 2 ^ 64)]
  rw [hgb]
  unfold mirrorWriteOffset
  rw [BitVec.ofNat_add]
  bv_omega

private theorem setCtrl_entry_eq {k idx : Nat} {key val : BitVec 64}
    {entries : List (BucketEntry (BitVec 64) (BitVec 64))}
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    let ctrlBs := mirrorCtrlBytes (2 ^ k) (entries.map (BucketEntry.ctrlByte fxHash64))
    (ctrlBs.set idx (h2Tag (fxHash64 key))).set (mirrorWriteOffset (2 ^ k) idx) (h2Tag (fxHash64 key)) =
      mirrorCtrlBytes (2 ^ k)
        ((entries.set idx (.full key val)).map (BucketEntry.ctrlByte fxHash64)) := by
  intro ctrlBs
  have h := setCtrl_mirrorCtrlBytes (h2Tag (fxHash64 key)) hk2 hk30
    (primary := entries.map (BucketEntry.ctrlByte fxHash64)) (by simp [hlen]) hidx
  simpa [ctrlBs, setCtrl, List.map_set, BucketEntry.ctrlByte] using h

private theorem countP_take_lt_of_rem {α : Type} (p : α → Bool) {xs : List α} {n : Nat}
    (hle : n ≤ xs.length) (hrem : (xs.take n).countP p < xs.countP p) :
    ∃ i : Nat, n ≤ i ∧ ∃ hi : i < xs.length, p (xs[i]'hi) = true := by
  apply Classical.byContradiction; intro hno
  have hdrop0 : (xs.drop n).countP p = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop]
    intro ht
    exact hno ⟨n + j, by omega, by simp at hj; omega, ht⟩
  have hsp : xs = xs.take n ++ xs.drop n := (List.take_append_drop n xs).symm
  have hcnt : xs.countP p = (xs.take n).countP p + (xs.drop n).countP p := by
    conv => lhs; rw [hsp]; rw [List.countP_append]
  omega

private theorem all_nonfull_drop_of_countP_eq {α : Type} (p : α → Bool) {xs : List α} {n : Nat}
    (hle : n ≤ xs.length) (heq : (xs.take n).countP p = xs.countP p) :
    ∀ i : Nat, n ≤ i → i < xs.length → (xs[i]?.map p).getD false = false := by
  have hsp : xs = xs.take n ++ xs.drop n := (List.take_append_drop n xs).symm
  have hcnt : xs.countP p = (xs.take n).countP p + (xs.drop n).countP p := by
    conv => lhs; rw [hsp]; rw [List.countP_append]
  have hdrop0 : (xs.drop n).countP p = 0 := by omega
  intro i hi1 hi2
  rw [List.getElem?_eq_getElem hi2, Option.map_some, Option.getD_some]
  cases hp : p (xs[i]'hi2)
  · rfl
  · exfalso
    have hmem : xs[i]'hi2 ∈ xs.drop n := by
      have hj : i - n < (xs.drop n).length := by simp; omega
      have hget : (xs.drop n)[i - n]'hj = xs[i]'hi2 := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hget]; exact List.getElem_mem hj
    exact List.countP_eq_zero.mp hdrop0 _ hmem hp

private theorem group_zero_advance_bounds {entries : List (BucketEntry (BitVec 64) (BitVec 64))}
    {k0 base scanned : Nat}
    (hk0_2 : 2 ≤ k0) (hlen : entries.length = 2 ^ k0)
    (hbase_div : base % 8 = 0)
    (hal : GroupMaskAligned entries base scanned 0#8)
    (hrem : (entries.take scanned).countP BucketEntry.isFull < entries.countP BucketEntry.isFull) :
    3 ≤ k0 ∧ base + 16 ≤ 2 ^ k0 ∧
    (∀ i : Nat, scanned ≤ i → i < base + 8 →
      (entries[i]?.map BucketEntry.isFull).getD false = false) := by
  have hfin := hal.finish_group
  have hscan_le : scanned ≤ entries.length := by have := hal.2.1; omega
  obtain ⟨i, hi1, hi2, hifull⟩ := countP_take_lt_of_rem BucketEntry.isFull hscan_le hrem
  have hge_min : min (base + 8) entries.length ≤ i := by
    apply Classical.byContradiction; intro hlt
    have hf := hfin i hi1 (by omega)
    rw [List.getElem?_eq_getElem hi2, Option.map_some, Option.getD_some, hifull] at hf
    exact Bool.noConfusion hf
  have hbase8_lt : base + 8 < entries.length := by omega
  have hk3 : 3 ≤ k0 := by
    by_cases h2 : k0 = 2
    · subst h2; simp at hlen; omega
    · omega
  have hpow8 : 2 ^ k0 % 8 = 0 := by
    obtain ⟨d, rfl⟩ : ∃ d, k0 = d + 3 := ⟨k0 - 3, by omega⟩
    rw [Nat.pow_add]; omega
  refine ⟨hk3, by omega, fun j hj1 hj2 => hfin j hj1 (by omega)⟩

private theorem fullCapacity_eq_bucketToGrowthLeft {k : Nat} (_hk2 : 2 ≤ k) :
    fullCapacity (2 ^ k) = bucketToGrowthLeft (2 ^ k) := rfl

/-! ## 2. Finish & Old-Table Deallocation (Blocks 46, 47, 26, 49) -/

private theorem resize_finish_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : RawTableAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (tablePtr additional newPtr : BitVec 64) (h : RawTableHdr)
    (st : SwissTableState (BitVec 64) (BitVec 64))
    (newSt : SwissTableState (BitVec 64) (BitVec 64))
    (b : B) (newK : Nat)
    (hnewK_2 : 2 ≤ newK) (hnewK_30 : newK ≤ 30)
    (hlen_new : newSt.entries.length = 2 ^ newK)
    (hdel0_new : newSt.entries.countP BucketEntry.isDeleted = 0)
    (hitems_new : newSt.items = st.items)
    (hgl_new : newSt.growthLeft = bucketToGrowthLeft (2 ^ newK) - st.items)
    (hadd_fit : additional.toNat ≤ newSt.growthLeft)
    (htbl_ne : tablePtr ≠ 0#64) (htbl_al : tablePtr.toNat % 8 = 0)
    (htbl_bnd : tablePtr.toNat + 32 ≤ 2 ^ 64)
    (hnew_valid : allocOps.ValidAlloc newPtr (tableAllocBytes 16 8 (2 ^ newK)))
    (hit_eq : h.items.toNat = st.items)
    (hinv_old : st.Inv fxHash64)
    (hinv_new : newSt.Inv fxHash64)
    (hlk_eq : ∀ k : BitVec 64, lookupKey k newSt.entries = lookupKey k st.entries)
    (hkv_eq : ∀ (k v : BitVec 64),
      (∃ i : Nat, newSt.entries[i]? = some (.full k v)) ↔
        (∃ i : Nat, st.entries[i]? = some (.full k v)))
    (hcanDealloc : st.entries ≠ [] →
      allocOps.CanDealloc (allocOps.afterAlloc b (tableAllocBytes 16 8 (2 ^ newK)))
        (tableAllocBytes 16 8 st.buckets))
    (hpost :
      let newReq := tableAllocBytes 16 8 (2 ^ newK)
      let b1 := allocOps.afterAlloc b newReq
      let bOut := if st.entries.isEmpty then b1
                  else allocOps.afterDealloc b1 (tableAllocBytes 16 8 st.buckets)
      (∃ₛ st' : SwissTableState (BitVec 64) (BitVec 64),
        ⌜st'.entries ≠ [] ∧ additional.toNat ≤ st'.growthLeft ∧
          st'.entries.countP BucketEntry.isDeleted = 0 ∧ st'.items = st.items ∧
          st'.growthLeft = bucketToGrowthLeft st'.buckets - st.items ∧
          (∀ k : BitVec 64, lookupKey k st'.entries = lookupKey k st.entries) ∧
          (∀ (k v : BitVec 64),
            (∃ i : Nat, st'.entries[i]? = some (.full k v)) ↔
              (∃ i : Nat, st.entries[i]? = some (.full k v)))⌝ ∗
        RawTableAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block tablePtr st' ∗
        allocOps.Pool bOut) ⊢ post [.int .w64 0xffffffffffffffff#64]) :
    let newReq := tableAllocBytes 16 8 (2 ^ newK)
    let newCtrl := newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)
    let newMask := BitVec.ofNat 64 (2 ^ newK - 1)
    let newFc := BitVec.ofNat 64 (fullCapacity (2 ^ newK))
    let oldBuckets := if st.entries = [] then 1#64 else BitVec.ofNat 64 st.entries.length
    (ptsToU64 tablePtr .full h.ctrl ∗
      ptsToU64 (tablePtr + 8#64) .full h.bucketMask ∗
      ptsToU64 (tablePtr + 16#64) .full h.growthLeft ∗
      ptsToU64 (tablePtr + 24#64) .full h.items ∗
      RawTableBackingAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block h st.entries ∗
      allocOps.Block newPtr newReq ∗
      SwissBucketsBelowAt 16 rrEntryRep newCtrl newSt.entries ∗
      ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte fxHash64))) ∗
      allocOps.Pool (allocOps.afterAlloc b newReq)) ⊢
    (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 46
      [.int .w64 tablePtr, .int .w64 (BitVec.ofNat 64 st.items), .int .w64 h.ctrl,
       .int .w64 h.bucketMask, .int .w64 oldBuckets,
       .int .w64 newCtrl, .int .w64 newFc, .int .w64 newMask] := by
  intro newReq newCtrl newMask newFc oldBuckets
  have ⟨hnb4, hnb30⟩ := rr_pow2_bounds hnewK_2 hnewK_30
  have hne_new : newSt.entries ≠ [] := fun hn => by rw [hn] at hlen_new; simp at hlen_new; omega
  have hisEmpty_new : newSt.entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne_new
  have hfc_le : fullCapacity (2 ^ newK) ≤ 2 ^ newK := rr_fullCapacity_le (2 ^ newK)
  have hitems_le : st.items ≤ fullCapacity (2 ^ newK) := by
    have := SwissTableState.Inv_items_eq_countP_full hinv_new
    rcases hinv_new with ⟨hnil, _, _⟩ | ⟨nk, _, _, hln, _, hsum, _, _⟩
    · exact False.elim (hne_new hnil)
    · have : nk = newK := pow2_inj (by omega)
      subst this
      rw [fullCapacity_eq_bucketToGrowthLeft hnewK_2]; omega
  have hfc_sub :
      newFc - BitVec.ofNat 64 st.items = BitVec.ofNat 64 (fullCapacity (2 ^ newK) - st.items) := by
    apply BitVec.eq_of_toNat_eq
    have hle : BitVec.ofNat 64 st.items ≤ newFc := by
      dsimp only [newFc]
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    dsimp only [newFc]
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hnew_base : newCtrl - BitVec.ofNat 64 (16 * 2 ^ newK) = newPtr := by
    dsimp only [newCtrl]; bv_omega
  have hgl_eq_new : (BitVec.ofNat 64 (fullCapacity (2 ^ newK) - st.items)).toNat = newSt.growthLeft := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hgl_new,
        fullCapacity_eq_bucketToGrowthLeft hnewK_2]
  have hpack_post :
      let b1 := allocOps.afterAlloc b newReq
      let bOut := if st.entries.isEmpty then b1
                  else allocOps.afterDealloc b1 (tableAllocBytes 16 8 st.buckets)
      (ptsTo tablePtr .full (leBytes64 newCtrl) ∗
        ptsTo (tablePtr + 8#64) .full (leBytes64 newMask) ∗
        ptsTo (tablePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (fullCapacity (2 ^ newK) - st.items))) ∗
        ptsToU64 (tablePtr + 24#64) .full h.items ∗
        allocOps.Block newPtr newReq ∗
        SwissBucketsBelowAt 16 rrEntryRep newCtrl newSt.entries ∗
        ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte fxHash64))) ∗
        allocOps.Pool bOut) ⊢
      post [.int .w64 0xffffffffffffffff#64] := by
    intro b1 bOut
    ipm enter as [hp0, [hp1, [hp2, [hp3, [hpBlk, [hpB, [hpC, hpPool]]]]]]]
    ipm goal apply by hpost
    ipm goal exists newSt
    ipm goal split
    · exact ⟨hne_new, hadd_fit, hdel0_new, hitems_new,
        by change newSt.growthLeft = bucketToGrowthLeft newSt.entries.length - st.items
           rw [hlen_new]; exact hgl_new,
        hlk_eq, hkv_eq⟩
    · ipm goal split right [hpPool]
      · unfold RawTableAt
        let h1 : RawTableHdr :=
          { ctrl := newCtrl
            bucketMask := newMask
            growthLeft := BitVec.ofNat 64 (fullCapacity (2 ^ newK) - st.items)
            items := h.items }
        ipm goal exists h1
        ipm goal split
        · exact ⟨htbl_ne, htbl_al, htbl_bnd, hgl_eq_new, by rw [hit_eq, hitems_new], hinv_new⟩
        · ipm goal split left [hp0, hp1, hp2, hp3]
          · unfold rawTableHdrOwn ptsToU64; dsimp only [h1]; ipm frame [hp0, hp1, hp2, hp3]
          · unfold RawTableBackingAt
            simp only [hisEmpty_new, Bool.false_eq_true, ↓reduceIte, h1, hlen_new, hnew_base]
            ipm goal split
            · exact ⟨rfl, hnew_valid, rfl⟩
            · ipm frame [hpBlk, hpB, hpC]
      · ipm goal exact hpPool
  prog_steps_block
  simp only [Val.encodeLE]
  rw [hfc_sub]
  by_cases hent_nil : st.entries = []
  · ipm enter as [hh2, [hh1, [hh0, [hh3, [hOldBack, [hNewBlk, [hNewB, [hNewC, hpool]]]]]]]]
    have hback_nil :
        RawTableBackingAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block h st.entries =
          (⌜st.entries = [] ∧ h.bucketMask = 0#64 ∧ h.growthLeft = 0#64 ∧ h.items = 0#64 ∧
              h.ctrl ≠ 0#64 ∧ h.ctrl.toNat % 8 = 0 ∧ h.ctrl.toNat + 8 ≤ 2 ^ 64⌝ ∗
            ptsTo h.ctrl .discarded (List.replicate 8 TAG_EMPTY)) := by
      unfold RawTableBackingAt; simp [hent_nil]
    ipm have [pure hnil_p, _hEC] consuming hOldBack by Entails.of_eq hback_nil
    have hmask_eq0 : h.bucketMask = 0#64 := hnil_p.2.1
    ipm ctx clear [_hEC]
    rw [hmask_eq0, beq_self_eq_true, ite_eq_left rfl]
    ipm exit
    refine rr_block26_exit allocOps cfg ab post _ ?_
    ipm enter as [_, [[[[[[[hh2', hh1'], hh0'], hh3'], hNewBlk'], hNewB'], hNewC'], hpool']]
    have hpack' := hpack_post
    simp only [hent_nil, List.isEmpty_nil, ↓reduceIte] at hpack'
    ipm goal apply by hpack'
    ipm frame [hh0', hh1', hh2', hh3', hNewBlk', hNewB', hNewC', hpool']
  · rcases hinv_old with ⟨hnil, _, _⟩ | ⟨k0, hk0_2, hk0_30, hlen0, _, _, _, _⟩
    · exact False.elim (hent_nil hnil)
    have ⟨hob4, hob30⟩ := rr_pow2_bounds hk0_2 hk0_30
    have hisE_old : st.entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hent_nil
    ipm enter as [hh2, [hh1, [hh0, [hh3, [hOldBack, [hNewBlk, [hNewB, [hNewC, hpool]]]]]]]]
    have hback_ne :
        RawTableBackingAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block h st.entries =
          (⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
              allocOps.ValidAlloc (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (tableAllocBytes 16 8 (2 ^ k0)) ∧
              h.ctrl = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) + BitVec.ofNat 64 (16 * 2 ^ k0)⌝ ∗
            allocOps.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (tableAllocBytes 16 8 (2 ^ k0)) ∗
            SwissBucketsBelowAt 16 rrEntryRep h.ctrl st.entries ∗
            ptsTo h.ctrl .full (mirrorCtrlBytes (2 ^ k0) (st.entries.map (BucketEntry.ctrlByte fxHash64)))) := by
      unfold RawTableBackingAt; simp only [hisE_old, Bool.false_eq_true, ↓reduceIte, hlen0]
    ipm have [pure hbp, [hOldBlk, [hOldB, hOldC]]] consuming hOldBack by Entails.of_eq hback_ne
    rcases hbp with ⟨hmask_eq, hvalid_old, _⟩
    have hmask_ne : (h.bucketMask == 0#64) = false := by
      rw [hmask_eq, beq_eq_false_iff_ne]; intro hz
      have h' := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h'
      change 2 ^ k0 - 1 = 0 at h'; omega
    simp only [hmask_ne, Bool.false_eq_true, ↓reduceIte]
    have hcb_old_len :
        (mirrorCtrlBytes (2 ^ k0) (st.entries.map (BucketEntry.ctrlByte fxHash64))).length = 2 ^ k0 + 8 :=
      mirrorCtrlBytes_length (by simp [hlen0]) (rr_pow2_ge4_cases hk0_2)
    have hreclaim_b :
        SwissBucketsBelowAt 16 rrEntryRep h.ctrl st.entries ⊢
          |==> ptsToUninit (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (16 * 2 ^ k0) := by
      have h' := SwissBucketsBelowAt_reclaim_uninit 16 rrEntryRep h.ctrl st.entries rrEntryRep_reclaim_uninit
      rwa [hlen0] at h'
    have hreclaim_c :
        ptsTo h.ctrl .full (mirrorCtrlBytes (2 ^ k0) (st.entries.map (BucketEntry.ctrlByte fxHash64))) ⊢
          |==> ptsToUninit h.ctrl (2 ^ k0 + 8) := by
      have h' := ptsTo_to_uninit h.ctrl
        (mirrorCtrlBytes (2 ^ k0) (st.entries.map (BucketEntry.ctrlByte fxHash64)))
      rwa [hcb_old_len] at h'
    ipm update hOldBU consuming hOldB by hreclaim_b
    ipm update hOldCU consuming hOldC by hreclaim_c
    ipm have hOldU consuming [hOldBU, hOldCU] by
      ptsToUninit_merge_tableBacking 16 h.ctrl (2 ^ k0) (rr_dvd8_16_mul _)
    let oldPtr := h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)
    let oldReq := tableAllocBytes 16 8 (2 ^ k0)
    have hcanD : allocOps.CanDealloc (allocOps.afterAlloc b newReq) oldReq := by
      have hc := hcanDealloc hent_nil
      change allocOps.CanDealloc (allocOps.afterAlloc b newReq)
        (tableAllocBytes 16 8 st.entries.length) at hc
      rwa [hlen0] at hc
    have hob_eq : oldBuckets = BitVec.ofNat 64 (2 ^ k0) := by
      dsimp only [oldBuckets]; simp only [hent_nil, ↓reduceIte, hlen0]
    have hshl4 : BitVec.ofNat 64 (2 ^ k0) <<< 4 = BitVec.ofNat 64 (16 * 2 ^ k0) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show 2 ^ k0 < 2 ^ 64 by omega), Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (show 2 ^ k0 * 2 ^ 4 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 16 * 2 ^ k0 < 2 ^ 64 by omega)]; omega
    have hreq_eq :
        h.bucketMask + BitVec.ofNat 64 (16 * 2 ^ k0) + 9#64 = BitVec.ofNat 64 oldReq := by
      rw [hmask_eq]
      dsimp only [oldReq]; rw [rr_tableAllocBytes_16]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show 2 ^ k0 - 1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 16 * 2 ^ k0 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 2 ^ k0 - 1 + 16 * 2 ^ k0 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 9 < 2 ^ 64 by decide),
          Nat.mod_eq_of_lt (show 2 ^ k0 - 1 + 16 * 2 ^ k0 + 9 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 17 * 2 ^ k0 + 8 < 2 ^ 64 by omega)]; omega
    rw [hob_eq]
    ipm exit
    prog_steps_block
    prog_ext_call! (rrExt_dealloc allocOps (allocOps.afterAlloc b newReq) oldPtr oldReq hvalid_old hcanD) => _
    · simp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, hshl4, hreq_eq]
      trivial
    prog_steps_block
    prog_steps_block
    ipm enter as [hpool', [_, [[[[[[[hh2', hh1'], hh0'], hh3'], hNewBlk'], hNewB'], hNewC']]]]
    have hpack' := hpack_post
    simp only [hisE_old, Bool.false_eq_true, ↓reduceIte] at hpack'
    change (ptsTo tablePtr .full (leBytes64 newCtrl) ∗
      ptsTo (tablePtr + 8#64) .full (leBytes64 newMask) ∗
      ptsTo (tablePtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (fullCapacity (2 ^ newK) - st.items))) ∗
      ptsToU64 (tablePtr + 24#64) .full h.items ∗
      allocOps.Block newPtr newReq ∗
      SwissBucketsBelowAt 16 rrEntryRep newCtrl newSt.entries ∗
      ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte fxHash64))) ∗
      allocOps.Pool (allocOps.afterDealloc (allocOps.afterAlloc b newReq)
        (tableAllocBytes 16 8 st.entries.length))) ⊢ _ at hpack'
    rw [hlen0] at hpack'
    ipm goal apply by hpack'
    ipm frame [hh0', hh1', hh2', hh3', hNewBlk', hNewB', hNewC', hpool']

/-! ## 3. Group Advance Loop (Block 36) & Destination Probe Loop (Blocks 42–43) -/

private theorem resize_advance_loop_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : RawTableAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    {Frame : SepProp}
    (tablePtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv : BitVec 64)
    (k0 newK remItems : Nat) (entries : List (BucketEntry (BitVec 64) (BitVec 64)))
    (newSt : SwissTableState (BitVec 64) (BitVec 64))
    (hk0_2 : 2 ≤ k0) (hk0_30 : k0 ≤ 30) (hlen : entries.length = 2 ^ k0)
    (hrem_eq : newSt.items + remItems = entries.countP BucketEntry.isFull)
    (hrem_pos : 0 < remItems)
    (hcont : ∀ (base' : Nat) (m8' : BitVec 8),
      m8' ≠ 0#8 →
      base' % 8 = 0 →
      base' < 2 ^ k0 →
      ResizeScanInv fxHash64 entries base' newSt →
      GroupMaskAligned entries base' base' m8' →
      (ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ k0) (entries.map (BucketEntry.ctrlByte fxHash64))) ∗ Frame) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 37
        [.int .w64 tablePtr, .int .w64 itemsBv, .int .w64 oldCtrl, .int .w64 oldMaskBv,
         .int .w64 oldBucketsBv, .int .w64 newCtrl, .int .w64 newFcBv,
         .int .w64 (BitVec.ofNat 64 base'), .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)),
         .int .w64 FX_SEED64, .int .w64 (BitVec.ofNat 64 remItems),
         .int .w64 (oldCtrl + BitVec.ofNat 64 base'),
         .int .w64 (expandHighBitMask m8')]) :
    ∀ (groupsLeft base scanned : Nat),
      base % 8 = 0 →
      base + 8 * groupsLeft = 2 ^ k0 →
      ResizeScanInv fxHash64 entries scanned newSt →
      GroupMaskAligned entries base scanned 0#8 →
      (ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ k0) (entries.map (BucketEntry.ctrlByte fxHash64))) ∗ Frame) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 36
        [.int .w64 tablePtr, .int .w64 itemsBv, .int .w64 oldCtrl, .int .w64 oldMaskBv,
         .int .w64 oldBucketsBv, .int .w64 newCtrl, .int .w64 newFcBv,
         .int .w64 (BitVec.ofNat 64 base), .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)),
         .int .w64 FX_SEED64, .int .w64 (BitVec.ofNat 64 remItems),
         .int .w64 (oldCtrl + BitVec.ofNat 64 base)]
  | 0, base, scanned, hdiv, hsum, hinv, hal => by
    have ⟨_, hlt16, _⟩ := group_zero_advance_bounds hk0_2 hlen hdiv hal
      (by have := hinv.2.2.2.2.2.1; omega)
    omega
  | groupsLeft' + 1, base, scanned, hdiv, hsum, hinv, hal => by
    have ⟨hk3, hlt16, hskip⟩ := group_zero_advance_bounds hk0_2 hlen hdiv hal
      (by have := hinv.2.2.2.2.2.1; omega)
    have ⟨hb4, hb30⟩ := rr_pow2_bounds hk0_2 hk0_30
    let ctrlBs := mirrorCtrlBytes (2 ^ k0) (entries.map (BucketEntry.ctrlByte fxHash64))
    have hcb_len : ctrlBs.length = 2 ^ k0 + 8 :=
      mirrorCtrlBytes_length (by simp [hlen]) (rr_pow2_ge4_cases hk0_2)
    have hinv' : ResizeScanInv fxHash64 entries (base + 8) newSt :=
      hinv.step_skip_range (by have := hal.2.1; omega) (by omega) hskip
    have hal' : GroupMaskAligned entries (base + 8) (base + 8) (groupFullMask fxHash64 entries (base + 8)) :=
      GroupMaskAligned.of_groupFullMask fxHash64 (by rw [hlen]; exact rr_pow2_ge4_cases hk0_2)
        (fun h4 => by rw [hlen] at h4; omega) (fun _ => by omega)
    have hbase_add : BitVec.ofNat 64 base + 8#64 = BitVec.ofNat 64 (base + 8) := by
      rw [BitVec.ofNat_add]
    have hptr_add : oldCtrl + BitVec.ofNat 64 base + 8#64 = oldCtrl + BitVec.ofNat 64 (base + 8) := by
      rw [BitVec.add_assoc, hbase_add]
    ipm enter as [hOldC, hF]
    ipm have [hgrp, hback] consuming hOldC by
      ptsTo_slice_u64_ro oldCtrl ctrlBs (base + 8) (by rw [hcb_len]; omega)
    ipm exit
    prog_enter
    prog_pure_n 2
    rw [hptr_add]
    prog_steps_block
    ipm enter as [_, [[hF, hgrp], hback]]
    ipm have hOldC from hyp hback with [hyp hgrp]
    rw [cmge_mirror_eq hk0_2 hlen (by omega), hbase_add]
    let m8' := groupFullMask fxHash64 entries (base + 8)
    by_cases hm8_0 : m8' = 0#8
    · have heq_t : (expandHighBitMask (groupFullMask fxHash64 entries (base + 8)) == 0#64) = true := by
        change (expandHighBitMask m8' == 0#64) = true; rw [hm8_0]; rfl
      simp only [heq_t, ↓reduceIte]
      have hal0 : GroupMaskAligned entries (base + 8) (base + 8) 0#8 := by rwa [← hm8_0]
      ipm goal apply by resize_advance_loop_wp (Frame := Frame) allocOps cfg ab post
        tablePtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv
        k0 newK remItems entries newSt hk0_2 hk0_30 hlen hrem_eq hrem_pos hcont
        groupsLeft' (base + 8) (base + 8) (by omega) (by omega) hinv' hal0
      ipm frame [hOldC, hF]
    · have heq_f : (expandHighBitMask (groupFullMask fxHash64 entries (base + 8)) == 0#64) = false := by
        change (expandHighBitMask m8' == 0#64) = false
        rw [beq_eq_false_iff_ne]; intro hz
        exact hm8_0 ((expandHighBitMask_eq_zero_iff m8').mp hz)
      simp only [heq_f, Bool.false_eq_true, ↓reduceIte]
      ipm goal apply by hcont (base + 8) m8' hm8_0 (by omega) (by omega) hinv' hal'
      ipm frame [hOldC, hF]

private theorem resize_dst_probe_loop_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : RawTableAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    {Frame : SepProp}
    (tablePtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv baseBv remItemsBv
      groupPtr mask64 srcSlotBase key : BitVec 64)
    (newK tgtStep : Nat) (accEntries : List (BucketEntry (BitVec 64) (BitVec 64)))
    (hnewK_3 : 3 ≤ newK) (hnewK_30 : newK ≤ 30)
    (hlen_acc : accEntries.length = 2 ^ newK)
    (htgt_lt : tgtStep < 2 ^ newK)
    (htgt_some : ∃ lane < 8,
      isSpecialTag (groupLaneByte (accEntries.map (BucketEntry.ctrlByte fxHash64))
        (probeGroupPos (fxHash64 key) (2 ^ newK) tgtStep) lane) = true)
    (htgt_prev : ∀ s l : Nat, s < tgtStep → l < 8 →
      isSpecialTag (groupLaneByte (accEntries.map (BucketEntry.ctrlByte fxHash64))
        (probeGroupPos (fxHash64 key) (2 ^ newK) s) l) = false)
    (hcont :
      let tgtPos := probeGroupPos (fxHash64 key) (2 ^ newK) tgtStep
      let tgtM8 := groupSpecialMask fxHash64 accEntries tgtPos
      (ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (accEntries.map (BucketEntry.ctrlByte fxHash64))) ∗ Frame) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 38
        [.int .w64 (expandByteMask tgtM8), .int .w64 tablePtr, .int .w64 itemsBv,
         .int .w64 oldCtrl, .int .w64 oldMaskBv, .int .w64 oldBucketsBv, .int .w64 newCtrl,
         .int .w64 newFcBv, .int .w64 baseBv, .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)),
         .int .w64 FX_SEED64, .int .w64 remItemsBv, .int .w64 groupPtr, .int .w64 mask64,
         .int .w64 (BitVec.ofNat 64 tgtPos), .int .w64 srcSlotBase,
         .int .w64 (key * FX_SEED64)]) :
    ∀ (rem step : Nat),
      step + rem + 1 = tgtStep →
      let pos := probeGroupPos (fxHash64 key) (2 ^ newK) step
      (ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (accEntries.map (BucketEntry.ctrlByte fxHash64))) ∗ Frame) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 42
        [.int .w64 tablePtr, .int .w64 itemsBv, .int .w64 oldCtrl, .int .w64 oldMaskBv,
         .int .w64 oldBucketsBv, .int .w64 newCtrl, .int .w64 newFcBv, .int .w64 baseBv,
         .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 FX_SEED64, .int .w64 remItemsBv,
         .int .w64 groupPtr, .int .w64 mask64, .int .w64 (BitVec.ofNat 64 pos),
         .int .w64 srcSlotBase, .int .w64 (key * FX_SEED64),
         .int .w64 (BitVec.ofNat 64 (8 * (step + 1)))]
  | rem, step, hrem => by
    have hk2 : 2 ≤ newK := by omega
    have ⟨hb4, hb30⟩ := rr_pow2_bounds hk2 hnewK_30
    let step' := step + 1
    let pos' := probeGroupPos (fxHash64 key) (2 ^ newK) step'
    have hpos'_lt : pos' < 2 ^ newK := by
      dsimp only [pos', probeGroupPos]; exact Nat.mod_lt _ (Nat.two_pow_pos newK)
    have hpos'_bv := rr_probeGroupPos_succ_bv (fxHash64 key) hnewK_30 (by omega : step < 2 ^ newK)
    let ctrlBs := mirrorCtrlBytes (2 ^ newK) (accEntries.map (BucketEntry.ctrlByte fxHash64))
    have hcb_len : ctrlBs.length = 2 ^ newK + 8 :=
      mirrorCtrlBytes_length (by simp [hlen_acc]) (rr_pow2_ge4_cases hk2)
    ipm enter as [hNewC, hF]
    ipm have [hgrp, hback] consuming hNewC by
      ptsTo_slice_u64_ro newCtrl ctrlBs pos' (by rw [hcb_len]; omega)
    ipm exit
    prog_enter
    prog_pure_n 4
    rw [hpos'_bv]
    prog_steps_block
    ipm enter as [_, [[hF, hgrp], hback]]
    ipm have hNewC from hyp hback with [hyp hgrp]
    rw [cmlt_mirror_eq hk2 hlen_acc hpos'_lt]
    cases rem with
    | zero =>
      have hst_eq : step' = tgtStep := by omega
      have hm8_ne : groupSpecialMask fxHash64 accEntries pos' ≠ 0#8 := by
        obtain ⟨l, hl, hbit⟩ := htgt_some
        intro hz
        have hget := congrArg (fun x : BitVec 8 => x.getLsbD l) hz
        unfold groupSpecialMask at hget
        rw [packMask8_getLsbD _ hl] at hget
        dsimp only [pos'] at hget
        rw [hst_eq] at hget
        unfold isSpecialTag at hbit
        rw [hbit] at hget; simp at hget
      have hne_t : (expandByteMask (groupSpecialMask fxHash64 accEntries pos') != 0#64) = true := by
        rw [bne_iff_ne]; intro hz; exact hm8_ne ((expandByteMask_eq_zero_iff _).mp hz)
      simp only [hne_t, ↓reduceIte]
      have hst_eq' : step + 1 = tgtStep := hst_eq
      rw [show pos' = probeGroupPos (fxHash64 key) (2 ^ newK) tgtStep from by dsimp only [pos', step']; rw [hst_eq'],
          hst_eq']
      ipm goal apply by hcont
      ipm frame [hNewC, hF]
    | succ rem' =>
      have hst_lt : step' < tgtStep := by omega
      have hm8_0 : groupSpecialMask fxHash64 accEntries pos' = 0#8 := by
        apply BitVec.eq_of_getLsbD_eq; intro l hl
        unfold groupSpecialMask
        rw [packMask8_getLsbD _ hl, BitVec.getLsbD_zero]
        have hf := htgt_prev step' l hst_lt hl
        unfold isSpecialTag at hf; exact hf
      have hne_f : (expandByteMask (groupSpecialMask fxHash64 accEntries pos') != 0#64) = false := by
        rw [hm8_0]; rfl
      simp only [hne_f, Bool.false_eq_true, ↓reduceIte]
      have hstr_eq :
          BitVec.ofNat 64 (8 * (step + 1)) + 8#64 = BitVec.ofNat 64 (8 * (step' + 1)) := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; rfl
      ipm exit
      prog_steps_block
      rw [hstr_eq]
      ipm enter as [_, [hF, hNewC]]
      ipm goal apply by resize_dst_probe_loop_wp (Frame := Frame) allocOps cfg ab post
        tablePtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv baseBv remItemsBv
        groupPtr mask64 srcSlotBase key newK tgtStep accEntries
        hnewK_3 hnewK_30 hlen_acc htgt_lt htgt_some htgt_prev hcont rem' step' (by omega)
      ipm frame [hNewC, hF]

/-! ## 4. Insert Step (Blocks 38, 39, 40) & Main Resize Migration Loop (Blocks 35, 37, 41) -/

private theorem resize_blk38_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : RawTableAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    {Frame : SepProp}
    (tablePtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv key val : BitVec 64)
    (k0 newK remItems' base' srcIdx tgtStep : Nat) (m8' : BitVec 8)
    (entries : List (BucketEntry (BitVec 64) (BitVec 64)))
    (newSt : SwissTableState (BitVec 64) (BitVec 64))
    (hk0_2 : 2 ≤ k0) (hk0_30 : k0 ≤ 30) (hnewK_3 : 3 ≤ newK) (hnewK_30 : newK ≤ 30)
    (hlen0 : entries.length = 2 ^ k0) (hlen_new : newSt.entries.length = 2 ^ newK)
    (hrem_eq : newSt.items + (remItems' + 1) = entries.countP BucketEntry.isFull)
    (hsrc_lt : srcIdx < 2 ^ k0) (hsrc_ent : entries[srcIdx]'(by omega) = .full key val)
    (hinv_at_src : ResizeScanInv fxHash64 entries srcIdx newSt)
    (htgt_lt : tgtStep < 2 ^ newK)
    (htgt_some : ∃ l < 8,
      isSpecialTag (groupLaneByte (newSt.entries.map (BucketEntry.ctrlByte fxHash64))
        (probeGroupPos (fxHash64 key) (2 ^ newK) tgtStep) l) = true)
    (htgt_prev : ∀ s l : Nat, s < tgtStep → l < 8 →
      isSpecialTag (groupLaneByte (newSt.entries.map (BucketEntry.ctrlByte fxHash64))
        (probeGroupPos (fxHash64 key) (2 ^ newK) s) l) = false)
    (hdone : ∀ (finalSt : SwissTableState (BitVec 64) (BitVec 64)),
      finalSt.entries.length = 2 ^ newK →
      ResizeScanInv fxHash64 entries entries.length finalSt →
      (SwissBucketsBelowAt 16 rrEntryRep oldCtrl entries ∗
        ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ k0) (entries.map (BucketEntry.ctrlByte fxHash64))) ∗
        SwissBucketsBelowAt 16 rrEntryRep newCtrl finalSt.entries ∗
        ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (finalSt.entries.map (BucketEntry.ctrlByte fxHash64))) ∗
        Frame) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 46
        [.int .w64 tablePtr, .int .w64 itemsBv, .int .w64 oldCtrl, .int .w64 oldMaskBv,
         .int .w64 oldBucketsBv, .int .w64 newCtrl, .int .w64 newFcBv,
         .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1))])
    (hnext : ∀ (remItems'' : Nat) (newSt' : SwissTableState (BitVec 64) (BitVec 64)),
      remItems' = remItems'' + 1 →
      newSt'.entries.length = 2 ^ newK →
      newSt'.items + (remItems'' + 1) = entries.countP BucketEntry.isFull →
      ResizeScanInv fxHash64 entries (srcIdx + 1) newSt' →
      (SwissBucketsBelowAt 16 rrEntryRep oldCtrl entries ∗
        ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ k0) (entries.map (BucketEntry.ctrlByte fxHash64))) ∗
        SwissBucketsBelowAt 16 rrEntryRep newCtrl newSt'.entries ∗
        ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt'.entries.map (BucketEntry.ctrlByte fxHash64))) ∗
        Frame) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 35
        [.int .w64 tablePtr, .int .w64 itemsBv, .int .w64 oldCtrl, .int .w64 oldMaskBv,
         .int .w64 oldBucketsBv, .int .w64 newCtrl, .int .w64 newFcBv,
         .int .w64 (BitVec.ofNat 64 base'), .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)),
         .int .w64 FX_SEED64, .int .w64 (BitVec.ofNat 64 (remItems'' + 1)),
         .int .w64 (oldCtrl + BitVec.ofNat 64 base'),
         .int .w64 (expandHighBitMask ((m8' - 1#8) &&& m8'))]) :
    let tgtPos := probeGroupPos (fxHash64 key) (2 ^ newK) tgtStep
    let tgtM8 := groupSpecialMask fxHash64 newSt.entries tgtPos
    let newCtrlBs := mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte fxHash64))
    (SwissBucketsBelowAt 16 rrEntryRep oldCtrl entries ∗
      ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ k0) (entries.map (BucketEntry.ctrlByte fxHash64))) ∗
      SwissBucketsBelowAt 16 rrEntryRep newCtrl newSt.entries ∗
      ptsTo newCtrl .full newCtrlBs ∗ Frame) ⊢
    (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 38
      [.int .w64 (expandByteMask tgtM8), .int .w64 tablePtr, .int .w64 itemsBv,
       .int .w64 oldCtrl, .int .w64 oldMaskBv, .int .w64 oldBucketsBv, .int .w64 newCtrl,
       .int .w64 newFcBv, .int .w64 (BitVec.ofNat 64 base'),
       .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)), .int .w64 FX_SEED64,
       .int .w64 (BitVec.ofNat 64 (remItems' + 1)),
       .int .w64 (oldCtrl + BitVec.ofNat 64 base'),
       .int .w64 (expandHighBitMask m8'), .int .w64 (BitVec.ofNat 64 tgtPos),
       .int .w64 (oldCtrl - (BitVec.ofNat 64 srcIdx <<< 4)),
       .int .w64 (key * FX_SEED64)] := by
  intro tgtPos tgtM8 newCtrlBs
  have hnewK_2 : 2 ≤ newK := by omega
  have ⟨hb4, hb30⟩ := rr_pow2_bounds hk0_2 hk0_30
  have ⟨hnb4, hnb30⟩ := rr_pow2_bounds hnewK_2 hnewK_30
  have hnc_len : newCtrlBs.length = 2 ^ newK + 8 :=
    mirrorCtrlBytes_length (by simp [hlen_new]) (rr_pow2_ge4_cases hnewK_2)
  have htgtPos_lt : tgtPos < 2 ^ newK := Nat.mod_lt _ (Nat.two_pow_pos newK)
  have htgtM8_ne : tgtM8 ≠ 0#8 := by
    obtain ⟨l, hl, hbit⟩ := htgt_some
    intro hz
    have hget := congrArg (fun x : BitVec 8 => x.getLsbD l) hz
    unfold tgtM8 groupSpecialMask at hget
    rw [packMask8_getLsbD _ hl] at hget
    unfold isSpecialTag at hbit
    rw [hbit] at hget; simp at hget
  obtain ⟨hdst_lane_lt, hdst_lane_bit, _⟩ := lowestSetBit8_spec htgtM8_ne
  let dstLane := lowestSetBit8 tgtM8
  let dstIdx := (tgtPos + dstLane) % 2 ^ newK
  have hdst_lt : dstIdx < 2 ^ newK := Nat.mod_lt _ (Nat.two_pow_pos newK)
  have hdst_spec : (newSt.entries[dstIdx]'(by omega)).isSpecial = true := by
    have hbit' : (groupSpecialMask fxHash64 newSt.entries tgtPos).getLsbD dstLane = true := hdst_lane_bit
    have hge8 : 8 ≤ 2 ^ newK := Nat.pow_le_pow_right (by decide : 0 < 2) hnewK_3
    rw [groupSpecialMask, packMask8_getLsbD _ hdst_lane_lt,
        groupLaneByte_of_ge_eight (by simp [hlen_new]; omega)] at hbit'
    simp only [List.length_map, hlen_new, List.getElem_map] at hbit'
    cases hce : newSt.entries[dstIdx]'(by omega) with
    | empty | deleted => rfl
    | full _ _ => rw [hce] at hbit'; simp [BucketEntry.ctrlByte] at hbit'
  have hreach :
      newSt.buckets = 4 ∨
      ∃ step l : Nat, step < newSt.buckets ∧ l < 8 ∧
        (probeGroupPos (fxHash64 key) newSt.buckets step + l) % newSt.buckets = dstIdx ∧
        (∀ s l' : Nat, s < step → l' < 8 →
          newSt.laneByte fxHash64 (probeGroupPos (fxHash64 key) newSt.buckets s) l' ≠ TAG_EMPTY) := by
    right
    refine ⟨tgtStep, dstLane, by change tgtStep < newSt.entries.length; omega,
      hdst_lane_lt, by change (probeGroupPos (fxHash64 key) newSt.entries.length tgtStep + dstLane) % newSt.entries.length = dstIdx; rw [hlen_new],
      fun s l' hs hl' he => ?_⟩
    have hf := htgt_prev s l' hs hl'
    change groupLaneByte (newSt.entries.map (BucketEntry.ctrlByte fxHash64))
      (probeGroupPos (fxHash64 key) newSt.entries.length s) l' = TAG_EMPTY at he
    rw [hlen_new] at he
    rw [he] at hf; exact Bool.noConfusion hf
  have ⟨_, hdst_empty, _, hinv_next⟩ :=
    hinv_at_src.step_insert (by omega) hsrc_ent (by change dstIdx < newSt.entries.length; omega)
      hdst_spec hreach
  let newSt' : SwissTableState (BitVec 64) (BitVec 64) :=
    { entries := newSt.entries.set dstIdx (.full key val)
      growthLeft := newSt.growthLeft - 1
      items := newSt.items + 1 }
  have hlen_next : newSt'.entries.length = 2 ^ newK := by simp [newSt', hlen_new]
  ipm enter as [hOldB, [hOldC, [hNewB, [hNewC, hF]]]]
  ipm have [hbd, hbackd] consuming hNewC by
    ptsTo_slice_u8_ro newCtrl newCtrlBs dstIdx (by rw [hnc_len]; omega)
  ipm exit
  prog_enter
  prog_pure_n 6
  rw [bvClz_bvRbit_expandByteMask_shr3, pos_add_lowest_and_mask hnewK_30 htgtPos_lt]
  prog_steps_block
  ipm enter as [_, [[[[hOldB, hOldC], hNewB], hF], hbd], hbackd]
  ipm have hNewC from hyp hbackd with [hyp hbd]
  rw [mirrorCtrlBytes_getElem_primary hnewK_2 hlen_new hdst_lt,
      show newSt.entries[dstIdx]'(by omega) = .empty from hdst_empty]
  have hsign_f :
      ((((BucketEntry.empty : BucketEntry (BitVec 64) (BitVec 64)).ctrlByte fxHash64).signExtend 32).zeroExtend 64 &&&
          2147483648#64 == 0#64) = false := by decide
  simp only [hsign_f, Bool.false_eq_true, ↓reduceIte]
  have hmir_lt : mirrorWriteOffset (2 ^ newK) dstIdx < 2 ^ newK + 8 :=
    mirrorWriteOffset_lt hnewK_30
  have htag_eq : ((key * FX_SEED64) >>> 57).truncate 8 = h2Tag (fxHash64 key) :=
    (h2Tag_fxHash64 key).symm
  ipm have [hb1, hback1] consuming hNewC by
    ptsTo_slice_u8 newCtrl newCtrlBs dstIdx (by rw [hnc_len]; omega)
  ipm exit
  prog_enter
  prog_pure_n 9
  prog_store
  ipm enter as [hb1', [_, [[[[hOldB, hOldC], hNewB], hF], hback1]]]
  rw [show Val.encodeLE .w8 (.int .w8 (((key * FX_SEED64) >>> 57).truncate 8)) = [h2Tag (fxHash64 key)] by
    rw [htag_eq]; rfl]
  ipm have hNewC from hyp hback1 with [val (h2Tag (fxHash64 key)), hyp hb1']
  have hset1_len : (newCtrlBs.set dstIdx (h2Tag (fxHash64 key))).length = 2 ^ newK + 8 := by
    rw [List.length_set, hnc_len]
  ipm have [hb2, hback2] consuming hNewC by
    ptsTo_slice_u8 newCtrl (newCtrlBs.set dstIdx (h2Tag (fxHash64 key)))
      (mirrorWriteOffset (2 ^ newK) dstIdx) (by omega)
  ipm exit
  prog_pure_n 4
  rw [rr_mirror_write_addr_eq newCtrl hnewK_30]
  prog_store
  ipm enter as [hb2', [_, [[[[hOldB, hOldC], hNewB], hF], hback2]]]
  rw [show Val.encodeLE .w8 (.int .w8 (((key * FX_SEED64) >>> 57).truncate 8)) = [h2Tag (fxHash64 key)] by
    rw [htag_eq]; rfl]
  ipm have hNewC0 from hyp hback2 with [val (h2Tag (fxHash64 key)), hyp hb2']
  ipm have hNewC consuming hNewC0 by
    Entails.of_eq (congrArg (ptsTo newCtrl .full)
      (setCtrl_entry_eq (key := key) (val := val) hnewK_2 hnewK_30 hlen_new hdst_lt))
  ipm have [hSrcS, hOldH] consuming hOldB by
    swissBucketsBelowAt_focus 16 rrEntryRep oldCtrl entries (idx := srcIdx) (by omega)
  rw [hsrc_ent, SwissBucketAt_full]
  ipm have hSrc128 consuming hSrcS by rrEntryRep_to_ptsToV128 _ key val
  ipm have [hDstS, hNewH] consuming hNewB by
    swissBucketsBelowAt_focus 16 rrEntryRep newCtrl newSt.entries (idx := dstIdx) (by omega)
  rw [show newSt.entries[dstIdx]'(by omega) = .empty from hdst_empty, SwissBucketAt_empty]
  ipm exit
  prog_pure_n 5
  have hsrc_sub16 :
      oldCtrl - (BitVec.ofNat 64 srcIdx <<< 4) + 18446744073709551600#64 =
        swissBucketAddr 16 oldCtrl srcIdx := by
    rw [← rr_slot_addr_sub oldCtrl (by omega : srcIdx < 2 ^ 30)]; bv_omega
  rw [hsrc_sub16]
  prog_load
  prog_pure_n 5
  have hdst_sub16 :
      newCtrl - (BitVec.ofNat 64 dstIdx <<< 4) + 18446744073709551600#64 =
        swissBucketAddr 16 newCtrl dstIdx := by
    rw [← rr_slot_addr_sub newCtrl (by omega : dstIdx < 2 ^ 30)]; bv_omega
  rw [hdst_sub16]
  prog_steps_block
  ipm enter as [hDst128, [_, [[[[[hOldC, hF], hNewC], hOldH], hSrc128], hNewH]]]
  rw [show Val.encodeLE .w128 (.v128 (val ++ key)) = AsmCore.leBytes128 (val ++ key) from rfl]
  ipm have hSrcS' consuming hSrc128 by rrEntryRep_of_ptsToV128 _ key val
  have hOldB_rest :
      (SwissBucketAt 16 rrEntryRep (swissBucketAddr 16 oldCtrl srcIdx) (.full key val) ∗
        SwissBucketsHoleAt 16 rrEntryRep oldCtrl entries srcIdx) ⊢
        SwissBucketsBelowAt 16 rrEntryRep oldCtrl entries := by
    have h := swissBucketsBelowAt_unfocus 16 rrEntryRep oldCtrl entries (idx := srcIdx)
      (by omega) (entries[srcIdx]'(by omega))
    rw [List.set_getElem_self, hsrc_ent] at h; exact h
  ipm have hOldB consuming [hSrcS', hOldH] by hOldB_rest
  ipm have hDstS' consuming hDst128 by rrEntryRep_of_ptsToV128 _ key val
  ipm have hNewB consuming [hDstS', hNewH] by
    swissBucketsBelowAt_unfocus 16 rrEntryRep newCtrl newSt.entries (idx := dstIdx)
      (by omega) (.full key val)
  have hrem_ub : remItems' + 1 ≤ 2 ^ 30 := by
    have := List.countP_le_length (p := BucketEntry.isFull) (l := entries)
    omega
  have hsub1 : BitVec.ofNat 64 (remItems' + 1) - 1#64 = BitVec.ofNat 64 remItems' := by
    apply BitVec.eq_of_toNat_eq
    have hle1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 (remItems' + 1) := by
      rw [BitVec.le_def, BitVec.toNat_ofNat]; change 1 ≤ (remItems' + 1) % 2 ^ 64; omega
    rw [BitVec.toNat_sub_of_le hle1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  cases remItems' with
  | zero =>
    simp only [Nat.zero_add, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    ipm exit
    prog_steps_block
    ipm enter as [_, [[[[hOldC, hF], hNewC], hOldB], hNewB]]
    have hskip_tail :
        ∀ i : Nat, srcIdx + 1 ≤ i → i < entries.length →
          (entries[i]?.map BucketEntry.isFull).getD false = false :=
      all_nonfull_drop_of_countP_eq BucketEntry.isFull (by omega)
        (by have := hinv_next.2.2.2.2.2.1; change newSt.items + 1 = _ at this; omega)
    have hinv_fin : ResizeScanInv fxHash64 entries entries.length newSt' :=
      hinv_next.step_skip_range (by omega) (Nat.le_refl _) hskip_tail
    ipm goal apply by hdone newSt' hlen_next hinv_fin
    ipm frame [hOldB, hOldC, hNewB, hNewC, hF]
  | succ remItems'' =>
    have hne1 : (BitVec.ofNat 64 (remItems'' + 2) != 1#64) = true := by
      rw [bne_iff_ne]; intro heq
      have h := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
      change remItems'' + 2 = 1 at h; omega
    simp only [hne1, ↓reduceIte, hsub1, clearLowest_expandHighBitMask]
    ipm goal apply by hnext remItems'' newSt' rfl hlen_next
      (by change newSt.items + 1 + (remItems'' + 1) = _; omega) hinv_next
    ipm frame [hOldB, hOldC, hNewB, hNewC, hF]

private theorem resize_copy_loop_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : RawTableAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    {Frame : SepProp}
    (tablePtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv : BitVec 64)
    (k0 newK : Nat) (entries : List (BucketEntry (BitVec 64) (BitVec 64)))
    (hk0_2 : 2 ≤ k0) (hk0_30 : k0 ≤ 30) (hnewK_3 : 3 ≤ newK) (hnewK_30 : newK ≤ 30)
    (hlen0 : entries.length = 2 ^ k0)
    (hdone : ∀ (finalSt : SwissTableState (BitVec 64) (BitVec 64)),
      finalSt.entries.length = 2 ^ newK →
      ResizeScanInv fxHash64 entries entries.length finalSt →
      (SwissBucketsBelowAt 16 rrEntryRep oldCtrl entries ∗
        ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ k0) (entries.map (BucketEntry.ctrlByte fxHash64))) ∗
        SwissBucketsBelowAt 16 rrEntryRep newCtrl finalSt.entries ∗
        ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (finalSt.entries.map (BucketEntry.ctrlByte fxHash64))) ∗
        Frame) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 46
        [.int .w64 tablePtr, .int .w64 itemsBv, .int .w64 oldCtrl, .int .w64 oldMaskBv,
         .int .w64 oldBucketsBv, .int .w64 newCtrl, .int .w64 newFcBv,
         .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1))]) :
    ∀ (remItems base scanned : Nat) (m8 : BitVec 8)
      (newSt : SwissTableState (BitVec 64) (BitVec 64)),
      0 < remItems →
      newSt.entries.length = 2 ^ newK →
      newSt.items + remItems = entries.countP BucketEntry.isFull →
      base % 8 = 0 →
      base < 2 ^ k0 →
      ResizeScanInv fxHash64 entries scanned newSt →
      GroupMaskAligned entries base scanned m8 →
      (SwissBucketsBelowAt 16 rrEntryRep oldCtrl entries ∗
        ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ k0) (entries.map (BucketEntry.ctrlByte fxHash64))) ∗
        SwissBucketsBelowAt 16 rrEntryRep newCtrl newSt.entries ∗
        ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte fxHash64))) ∗
        Frame) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 35
        [.int .w64 tablePtr, .int .w64 itemsBv, .int .w64 oldCtrl, .int .w64 oldMaskBv,
         .int .w64 oldBucketsBv, .int .w64 newCtrl, .int .w64 newFcBv,
         .int .w64 (BitVec.ofNat 64 base), .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)),
         .int .w64 FX_SEED64, .int .w64 (BitVec.ofNat 64 remItems),
         .int .w64 (oldCtrl + BitVec.ofNat 64 base),
         .int .w64 (expandHighBitMask m8)]
  | 0, _, _, _, _, hrem_pos, _, _, _, _, _, _ => by omega
  | remItems' + 1, base, scanned, m8, newSt, _, hlen_new, hrem_eq, hbase_div, hbase_lt, hinv, hal => by
    have hnewK_2 : 2 ≤ newK := by omega
    have ⟨hb4, hb30⟩ := rr_pow2_bounds hk0_2 hk0_30
    have ⟨hnb4, hnb30⟩ := rr_pow2_bounds hnewK_2 hnewK_30
    -- Shared continuation from Block 37 (non-zero `m8'`)
    have hblk37 :
        ∀ (base' scanned' : Nat) (m8' : BitVec 8),
          m8' ≠ 0#8 →
          base' % 8 = 0 →
          base' < 2 ^ k0 →
          ResizeScanInv fxHash64 entries scanned' newSt →
          GroupMaskAligned entries base' scanned' m8' →
          (SwissBucketsBelowAt 16 rrEntryRep oldCtrl entries ∗
            ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ k0) (entries.map (BucketEntry.ctrlByte fxHash64))) ∗
            SwissBucketsBelowAt 16 rrEntryRep newCtrl newSt.entries ∗
            ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte fxHash64))) ∗
            Frame) ⊢
          (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 37
            [.int .w64 tablePtr, .int .w64 itemsBv, .int .w64 oldCtrl, .int .w64 oldMaskBv,
             .int .w64 oldBucketsBv, .int .w64 newCtrl, .int .w64 newFcBv,
             .int .w64 (BitVec.ofNat 64 base'), .int .w64 (BitVec.ofNat 64 (2 ^ newK - 1)),
             .int .w64 FX_SEED64, .int .w64 (BitVec.ofNat 64 (remItems' + 1)),
             .int .w64 (oldCtrl + BitVec.ofNat 64 base'),
             .int .w64 (expandHighBitMask m8')] := by
      intro base' scanned' m8' hm8_ne hbase'_div hbase'_lt hinv' hal'
      obtain ⟨hlane_lt, hge_lane, ⟨hlt_src, hfull_src⟩, hskip_lane, hal_next⟩ :=
        hal'.step_lowest hm8_ne
      let lane := lowestSetBit8 m8'
      let srcIdx := base' + lane
      have hsrc_lt : srcIdx < 2 ^ k0 := by dsimp only [srcIdx, lane]; omega
      cases hsrc_ent : entries[srcIdx]'(by omega) with
      | empty => exfalso; rw [hsrc_ent] at hfull_src; simp [BucketEntry.isFull] at hfull_src
      | deleted => exfalso; rw [hsrc_ent] at hfull_src; simp [BucketEntry.isFull] at hfull_src
      | full key val =>
        have hinv_at_src : ResizeScanInv fxHash64 entries srcIdx newSt :=
          hinv'.step_skip_range hge_lane (by omega) hskip_lane
        let newCtrlBs := mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte fxHash64))
        have hnc_len : newCtrlBs.length = 2 ^ newK + 8 :=
          mirrorCtrlBytes_length (by simp [hlen_new]) (rr_pow2_ge4_cases hnewK_2)
        let hash := fxHash64 key
        let h1Pos := hash.toNat % 2 ^ newK
        have hh1_lt : h1Pos < 2 ^ newK := Nat.mod_lt _ (Nat.two_pow_pos newK)
        have hh1_bv :
            (key * FX_SEED64 ^^^ (key * FX_SEED64) >>> 32) &&& BitVec.ofNat 64 (2 ^ newK - 1) =
              BitVec.ofNat 64 h1Pos := by
          have hfx : key * FX_SEED64 ^^^ (key * FX_SEED64) >>> 32 = hash := by
            rw [BitVec.xor_comm]; exact fxHash64_comm key
          rw [hfx]
          apply BitVec.eq_of_toNat_eq
          rw [and_bucketMask_toNat _ (by omega : newK ≤ 63), BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (show h1Pos < 2 ^ 64 by omega)]
        obtain ⟨tgtStep, _, htgt_lt_len, htgt_some_len, htgt_prev_len⟩ :=
          SwissTableState.Inv_first_special_group hinv'.1 hinv'.2.1 (hash := fxHash64) hash
        have htgt_lt : tgtStep < 2 ^ newK := by rwa [hlen_new] at htgt_lt_len
        have htgt_some : ∃ l < 8,
            isSpecialTag (groupLaneByte (newSt.entries.map (BucketEntry.ctrlByte fxHash64))
              (probeGroupPos hash (2 ^ newK) tgtStep) l) = true := by
          rwa [hlen_new] at htgt_some_len
        have htgt_prev : ∀ s l : Nat, s < tgtStep → l < 8 →
            isSpecialTag (groupLaneByte (newSt.entries.map (BucketEntry.ctrlByte fxHash64))
              (probeGroupPos hash (2 ^ newK) s) l) = false := by
          rwa [hlen_new] at htgt_prev_len
        let tgtPos := probeGroupPos hash (2 ^ newK) tgtStep
        have htgtPos_lt : tgtPos < 2 ^ newK := Nat.mod_lt _ (Nat.two_pow_pos newK)
        let tgtM8 := groupSpecialMask fxHash64 newSt.entries tgtPos
        have htgtM8_ne : tgtM8 ≠ 0#8 := by
          obtain ⟨l, hl, hbit⟩ := htgt_some
          intro hz
          have hget := congrArg (fun x : BitVec 8 => x.getLsbD l) hz
          unfold tgtM8 groupSpecialMask at hget
          rw [packMask8_getLsbD _ hl] at hget
          unfold isSpecialTag at hbit
          rw [hbit] at hget; simp at hget
        have hsrc_bv :
            BitVec.ofNat 64 base' + (BitVec.ofNat 64 (bvClz (bvRbit (expandHighBitMask m8'))) >>> 3) =
              BitVec.ofNat 64 srcIdx := by
          rw [bvClz_bvRbit_expandHighBitMask_shr3, BitVec.ofNat_add]
        -- Continuation from Block 38 via `resize_blk38_wp`
        have hblk38 := resize_blk38_wp (Frame := Frame) allocOps cfg ab post
          tablePtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv key val
          k0 newK remItems' base' srcIdx tgtStep m8' entries newSt
          hk0_2 hk0_30 hnewK_3 hnewK_30 hlen0 hlen_new hrem_eq hsrc_lt hsrc_ent hinv_at_src
          htgt_lt htgt_some htgt_prev hdone
          (fun remItems'' newSt' hrem'' hlen' hcnt' hinv' =>
            resize_copy_loop_wp (Frame := Frame) allocOps cfg ab post
              tablePtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv
              k0 newK entries hk0_2 hk0_30 hnewK_3 hnewK_30 hlen0 hdone
              (remItems'' + 1) base' (srcIdx + 1) ((m8' - 1#8) &&& m8') newSt'
              (by omega) hlen' hcnt' hbase'_div hbase'_lt hinv' hal_next)
        -- Step Block 37: read `key` at `srcIdx`, hash, load `newCtrl + h1Pos`, branch B41 vs B38
        ipm enter as [hOldB, [hOldC, [hNewB, [hNewC, hF]]]]
        ipm have [hSrcS, hOldH] consuming hOldB by
          swissBucketsBelowAt_focus 16 rrEntryRep oldCtrl entries (idx := srcIdx) (by omega)
        rw [hsrc_ent, SwissBucketAt_full]
        ipm have [hsk, hsv] consuming hSrcS by rrEntryRep_to_ptsToU64_pair _ key val
        ipm have [hgrp, hbackg] consuming hNewC by
          ptsTo_slice_u64_ro newCtrl newCtrlBs h1Pos (by rw [hnc_len]; omega)
        ipm exit
        prog_enter
        prog_pure_n 10
        rw [hsrc_bv]
        have hsrc_sub16 :
            oldCtrl - (BitVec.ofNat 64 srcIdx <<< 4) + 18446744073709551600#64 =
              swissBucketAddr 16 oldCtrl srcIdx := by
          rw [← rr_slot_addr_sub oldCtrl (by omega : srcIdx < 2 ^ 30)]; bv_omega
        rw [hsrc_sub16]
        prog_load
        prog_pure_n 7
        rw [hh1_bv]
        prog_steps_block
        ipm enter as [_, [[[[[[hOldC, hNewB], hF], hOldH], hsk], hsv], hgrp], hbackg]
        ipm have hNewC from hyp hbackg with [hyp hgrp]
        ipm have hSrcS' consuming [hsk, hsv] by rrEntryRep_of_ptsToU64_pair _ key val
        have hOldB_rest :
            (SwissBucketAt 16 rrEntryRep (swissBucketAddr 16 oldCtrl srcIdx) (.full key val) ∗
              SwissBucketsHoleAt 16 rrEntryRep oldCtrl entries srcIdx) ⊢
              SwissBucketsBelowAt 16 rrEntryRep oldCtrl entries := by
          have h := swissBucketsBelowAt_unfocus 16 rrEntryRep oldCtrl entries (idx := srcIdx)
            (by omega) (entries[srcIdx]'(by omega))
          rw [List.set_getElem_self, hsrc_ent] at h; exact h
        ipm have hOldB consuming [hSrcS', hOldH] by hOldB_rest
        rw [cmlt_mirror_eq hnewK_2 hlen_new hh1_lt]
        cases htgt0 : tgtStep with
        | zero =>
          have hpos0 : tgtPos = h1Pos := by
            dsimp only [tgtPos, h1Pos]; rw [htgt0, probeGroupPos_zero]
          have hm8_0_ne : groupSpecialMask fxHash64 newSt.entries h1Pos ≠ 0#8 := by
            rwa [← hpos0]
          have hexp_f : (expandByteMask (groupSpecialMask fxHash64 newSt.entries h1Pos) == 0#64) = false := by
            rw [beq_eq_false_iff_ne]; intro hz
            exact hm8_0_ne ((expandByteMask_eq_zero_iff _).mp hz)
          simp only [hexp_f, Bool.false_eq_true, ↓reduceIte]
          have hblk38' := hblk38
          dsimp only at hblk38'
          rw [show probeGroupPos (fxHash64 key) (2 ^ newK) tgtStep = h1Pos from hpos0] at hblk38'
          ipm goal apply by hblk38'
          ipm frame [hOldB, hOldC, hNewB, hNewC, hF]
        | succ tgtStep' =>
          have hm8_0_eq : groupSpecialMask fxHash64 newSt.entries h1Pos = 0#8 := by
            apply BitVec.eq_of_getLsbD_eq; intro l hl
            unfold groupSpecialMask
            rw [packMask8_getLsbD _ hl, BitVec.getLsbD_zero]
            have hf := htgt_prev 0 l (by omega) hl
            rw [probeGroupPos_zero] at hf
            simpa [isSpecialTag] using hf
          have hexp_t : (expandByteMask (groupSpecialMask fxHash64 newSt.entries h1Pos) == 0#64) = true := by
            rw [hm8_0_eq]; rfl
          simp only [hexp_t, ↓reduceIte]
          ipm exit
          prog_steps_block
          have hpos0_eq : h1Pos = probeGroupPos (fxHash64 key) (2 ^ newK) 0 := by
            dsimp only [h1Pos, hash]; rw [probeGroupPos_zero]
          rw [hpos0_eq]
          ipm enter as [_, [[[[hOldC, hNewB], hF], hNewC], hOldB]]
          ipm goal apply by resize_dst_probe_loop_wp
            (Frame := SwissBucketsBelowAt 16 rrEntryRep oldCtrl entries ∗
              ptsTo oldCtrl .full (mirrorCtrlBytes (2 ^ k0) (entries.map (BucketEntry.ctrlByte fxHash64))) ∗
              SwissBucketsBelowAt 16 rrEntryRep newCtrl newSt.entries ∗ Frame)
            allocOps cfg ab post tablePtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv
            (BitVec.ofNat 64 base') (BitVec.ofNat 64 (remItems' + 1))
            (oldCtrl + BitVec.ofNat 64 base') (expandHighBitMask m8')
            (oldCtrl - (BitVec.ofNat 64 srcIdx <<< 4)) key newK tgtStep newSt.entries
            hnewK_3 hnewK_30 hlen_new htgt_lt htgt_some htgt_prev
            (by
              ipm enter as [hNC, [hOB, [hOC, [hNB, hFr]]]]
              ipm goal apply by hblk38
              ipm frame [hOB, hOC, hNB, hNC, hFr])
            tgtStep' 0 (by omega)
          ipm frame [hNewC, hOldB, hOldC, hNewB, hF]
    -- Block 35: if `mask64 != 0` -> Block 37, else -> Block 36 (`resize_advance_loop_wp`)
    prog_steps_block
    by_cases hm8_0 : m8 = 0#8
    · subst hm8_0
      rw [show expandHighBitMask 0#8 = 0#64 from rfl]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have ⟨hk3, hlt16, _⟩ := group_zero_advance_bounds hk0_2 hlen0 hbase_div hal
        (by have := hinv.2.2.2.2.2.1; omega)
      have hdiv_pow : 2 ^ k0 % 8 = 0 := by
        obtain ⟨d, rfl⟩ : ∃ d, k0 = d + 3 := ⟨k0 - 3, by omega⟩
        rw [Nat.pow_add]; omega
      ipm enter as [hOldB, [hOldC, [hNewB, [hNewC, hF]]]]
      ipm goal apply by resize_advance_loop_wp
        (Frame := SwissBucketsBelowAt 16 rrEntryRep oldCtrl entries ∗
          SwissBucketsBelowAt 16 rrEntryRep newCtrl newSt.entries ∗
          ptsTo newCtrl .full (mirrorCtrlBytes (2 ^ newK) (newSt.entries.map (BucketEntry.ctrlByte fxHash64))) ∗ Frame)
        allocOps cfg ab post tablePtr itemsBv oldCtrl oldMaskBv oldBucketsBv newCtrl newFcBv
        k0 newK (remItems' + 1) entries newSt hk0_2 hk0_30 hlen0 hrem_eq (by omega)
        (fun base' m8' hm8_ne hdiv' hlt' hinv' hal' => by
          ipm enter as [hOC, [hOB, [hNB, [hNC, hFr]]]]
          ipm goal apply by hblk37 base' base' m8' hm8_ne hdiv' hlt' hinv' hal'
          ipm frame [hOB, hOC, hNB, hNC, hFr])
        ((2 ^ k0 - base) / 8) base scanned hbase_div (by omega) hinv hal
      ipm frame [hOldC, hOldB, hNewB, hNewC, hF]
    · have hne_t : (expandHighBitMask m8 != 0#64) = true := by
        rw [bne_iff_ne]; intro hz; exact hm8_0 ((expandHighBitMask_eq_zero_iff m8).mp hz)
      simp only [hne_t, ↓reduceIte]
      exact hblk37 base scanned m8 hm8_0 hbase_div hbase_lt hinv hal

/-! ## 5. Public Entry for `resize` Branch (Block 30 → Return) -/

/-- Proves the complete `resize` branch starting at Block 30 for any `RawTableAt 16 rrEntryRep fxHash64`
    (empty or non-empty) resizing to `2 ^ newK` buckets (`2 ≤ newK ≤ 30`). -/
theorem resize_entry_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : RawTableAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (tablePtr additional x3Bv : BitVec 64) (h : RawTableHdr)
    (st : SwissTableState (BitVec 64) (BitVec 64)) (b : B) (newK : Nat)
    (hnewK_2 : 2 ≤ newK) (hnewK_30 : newK ≤ 30)
    (hnewK_grow : st.entries ≠ [] → 3 ≤ newK)
    (hfit_new : st.items + additional.toNat ≤ bucketToGrowthLeft (2 ^ newK))
    (htbl_ne : tablePtr ≠ 0#64) (htbl_al : tablePtr.toNat % 8 = 0)
    (htbl_bnd : tablePtr.toNat + 32 ≤ 2 ^ 64)
    (hit_eq : h.items.toNat = st.items)
    (hinv_old : st.Inv fxHash64)
    (hcanAlloc : allocOps.CanAlloc b (tableAllocBytes 16 8 (2 ^ newK)))
    (hcanDealloc : st.entries ≠ [] →
      allocOps.CanDealloc (allocOps.afterAlloc b (tableAllocBytes 16 8 (2 ^ newK)))
        (tableAllocBytes 16 8 st.buckets))
    (hpost :
      let newReq := tableAllocBytes 16 8 (2 ^ newK)
      let b1 := allocOps.afterAlloc b newReq
      let bOut := if st.entries.isEmpty then b1
                  else allocOps.afterDealloc b1 (tableAllocBytes 16 8 st.buckets)
      (∃ₛ st' : SwissTableState (BitVec 64) (BitVec 64),
        ⌜st'.entries ≠ [] ∧ additional.toNat ≤ st'.growthLeft ∧
          st'.entries.countP BucketEntry.isDeleted = 0 ∧ st'.items = st.items ∧
          st'.growthLeft = bucketToGrowthLeft st'.buckets - st.items ∧
          (∀ k : BitVec 64, lookupKey k st'.entries = lookupKey k st.entries) ∧
          (∀ (k v : BitVec 64),
            (∃ i : Nat, st'.entries[i]? = some (.full k v)) ↔
              (∃ i : Nat, st.entries[i]? = some (.full k v)))⌝ ∗
        RawTableAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block tablePtr st' ∗
        allocOps.Pool bOut) ⊢ post [.int .w64 0xffffffffffffffff#64]) :
    let oldBuckets := if st.entries = [] then 1#64 else BitVec.ofNat 64 st.entries.length
    (rawTableHdrOwn tablePtr .full h ∗
      RawTableBackingAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block h st.entries ∗
      allocOps.Pool b) ⊢
    (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 30
      [.int .w64 tablePtr, .int .w64 x3Bv, .int .w64 (BitVec.ofNat 64 st.items),
       .int .w64 h.bucketMask, .int .w64 oldBuckets, .int .w64 (BitVec.ofNat 64 (2 ^ newK))] := by
  intro oldBuckets
  have ⟨hnb4, hnb30⟩ := rr_pow2_bounds hnewK_2 hnewK_30
  let buckets := 2 ^ newK
  let newReq := tableAllocBytes 16 8 buckets
  have hreq_eq : newReq = 17 * buckets + 8 := rr_tableAllocBytes_16 buckets
  have hshl4 : BitVec.ofNat 64 buckets <<< 4 = BitVec.ofNat 64 (16 * buckets) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show buckets < 2 ^ 64 by omega), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (show buckets * 2 ^ 4 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 16 * buckets < 2 ^ 64 by omega)]; omega
  have hadd8 : BitVec.ofNat 64 buckets + 8#64 = BitVec.ofNat 64 (buckets + 8) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  have hreq_bv :
      (BitVec.ofNat 64 buckets + 8#64) + (BitVec.ofNat 64 buckets <<< 4) =
        BitVec.ofNat 64 newReq := by
    rw [hadd8, hshl4, hreq_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show buckets + 8 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 16 * buckets < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show buckets + 8 + 16 * buckets < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 17 * buckets + 8 < 2 ^ 64 by omega)]; omega
  have hovf_f :
      decide (2 ^ W.w64.bits ≤ (BitVec.ofNat 64 buckets + 8#64).toNat + (BitVec.ofNat 64 buckets <<< 4).toNat) = false := by
    rw [hadd8, hshl4, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show buckets + 8 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 16 * buckets < 2 ^ 64 by omega), decide_eq_false_iff_not]
    change ¬ (2 ^ 64 ≤ buckets + 8 + 16 * buckets); omega
  have hugt_f : (BitVec.ult 0x7ffffffffffffff8#64 (BitVec.ofNat 64 newReq)) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64), decide_eq_false_iff_not]
    change ¬ (0x7ffffffffffffff8 < newReq); omega
  ipm enter as [hhdr, [hOldBack, hpool]]
  ipm have [hh0, [hh1, [hh2, hh3]]] consuming hhdr by Entails.rfl
  ipm exit
  -- Block 30 -> 31 -> 32
  dsimp only [buckets] at hovf_f hreq_bv
  prog_steps_block
  simp only [evalOvfPred, hovf_f, Bool.false_eq_true, ↓reduceIte, hreq_bv]
  prog_steps_block
  simp only [hugt_f, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  -- Block 32: call `__rust_no_alloc_shim_is_unstable_v2` then `__rust_alloc(newReq, 8)`
  prog_ext_call! (rrExt_noAllocShim allocOps) => _
  prog_steps_block
  prog_ext_call! (rrExt_alloc allocOps b newReq hcanAlloc) => newPtr
  prog_steps_block
  simp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
  ipm enter as [[pure hnew_valid, [hNewBlk, [hNewU, hpool1]]],
    [_, [_, [[[[hOldBack, hh0], hh1], hh2], hh3]]]]
  have ⟨hnew_ne, hnew_al, hnew_lt63⟩ := allocOps.validAlloc_basic newPtr newReq hnew_valid
  have hne0 : (newPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hnew_ne
  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  -- Block 33: split `hNewU` into empty buckets + ctrl bytes, call `memset(newCtrl, 0xff, buckets + 8)`
  let newCtrl := newPtr + BitVec.ofNat 64 (16 * buckets)
  let newMask := BitVec.ofNat 64 (buckets - 1)
  let newFc := BitVec.ofNat 64 (fullCapacity buckets)
  ipm have [hNewB, hNewCU] consuming hNewU by
    ptsToUninit_split_tableBacking 16 rrEntryRep newPtr buckets (rr_dvd8_16_mul _)
  have hnew_ctrl_nat : newCtrl.toNat = newPtr.toNat + 16 * buckets := by
    dsimp only [newCtrl]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 16 * buckets < 2 ^ W.w64.bits by change 16 * buckets < 2 ^ 64; omega),
        Nat.mod_eq_of_lt (show newPtr.toNat + 16 * buckets < 2 ^ W.w64.bits by
          change newPtr.toNat + 16 * buckets < 2 ^ 64; omega)]
  have hsub1 : BitVec.ofNat 64 (2 ^ newK) - 1#64 = newMask := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 (2 ^ newK) := by
      rw [BitVec.le_def, BitVec.toNat_ofNat]; change 1 ≤ 2 ^ newK % 2 ^ 64; omega
    dsimp only [newMask, buckets]
    simp only [BitVec.toNat_sub_of_le h1, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 2 ^ newK < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (show 2 ^ newK - 1 < 2 ^ 64 by omega)]
  have hfc_hw := rr_fullCapacity_hw hnewK_2 hnewK_30
  have hlen_m_toNat : (BitVec.ofNat 64 (2 ^ newK + 8)).toNat = buckets + 8 := by
    dsimp only [buckets]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  ipm have hNewCU' consuming hNewCU by
    Entails.of_eq (show ptsToUninit (newPtr + BitVec.ofNat 64 (16 * buckets)) (buckets + 8) =
      ptsToUninit (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) (BitVec.ofNat 64 (2 ^ newK + 8)).toNat by
      rw [hlen_m_toNat])
  dsimp only [buckets] at hshl4 hadd8
  ipm exit
  prog_steps_block
  rw [hshl4, hadd8]
  prog_ext_call (rrExt_memset allocOps) with
    (□ emp ∗
      ((((((allocOps.Block newPtr newReq ∗ allocOps.Pool (allocOps.afterAlloc b newReq)) ∗
            RawTableBackingAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block h st.entries) ∗
          ptsToU64 tablePtr .full h.ctrl) ∗
        ptsToU64 (tablePtr + 8#64) .full h.bucketMask) ∗
      ptsToU64 (tablePtr + 16#64) .full h.growthLeft) ∗
    ptsToU64 (tablePtr + 24#64) .full h.items) ∗
    SwissBucketsBelowAt 16 rrEntryRep (newPtr + BitVec.ofNat 64 (16 * buckets))
      (List.replicate buckets BucketEntry.empty))
  · ipm enter as [_, [[[[[[[hNB, hP], hOB], h0], h1], h2], h3], hB], hU]
    simp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList,
      rrMemsetUninitCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
      AbiVal.as64, List.map]
    ipm goal split right [hNB, hP, hOB, h0, h1, h2, h3, hB]
    · ipm goal split
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ newK + 8 < 2 ^ 64 by omega)]
        change newCtrl.toNat + (2 ^ newK + 8) ≤ 2 ^ 64; omega
      · ipm goal exact hU
    · ipm frame!
  intro rets
  cases rets with
  | cons _ _ =>
    simp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList]
    exact pure_sepConj_elim_left fun h => False.elim h
  | nil => ?_
  simp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, Bridges.matchGprList,
    rrMemsetUninitCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
    List.map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ newK + 8 < 2 ^ 64 by omega)]
  prog_steps_block
  ipm enter as [hNewC, [_, [[[[[[[hNewBlk, hpool1], hOldBack], hh0], hh1], hh2], hh3], hNewB]]]
  ipm have hNewC' consuming hNewC by
    Entails.trans (Entails.of_eq (show ptsTo (newPtr + BitVec.ofNat 64 (16 * 2 ^ newK)) .full
      (List.replicate (2 ^ newK + 8) (BitVec.truncate 8 255#64)) =
      ptsTo newCtrl .full (List.replicate (2 ^ newK + 8) TAG_EMPTY) from rfl))
      (ptsTo_ctrl_from_memset (K := BitVec 64) (V := BitVec 64) fxHash64 newCtrl hnewK_2)
  have hfc_eq9 :
      (if (BitVec.ofNat 64 (2 ^ newK)).ult 9#64 = true then BitVec.ofNat 64 (2 ^ newK) - 1#64
       else (BitVec.ofNat 64 (2 ^ newK) >>> 3) <<< 3 - BitVec.ofNat 64 (2 ^ newK) >>> 3) = newFc := by
    have hult_eq : (BitVec.ofNat 64 (2 ^ newK)).ult 9#64 = (BitVec.ofNat 64 (2 ^ newK - 1)).ult 8#64 := by
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 2 ^ newK < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 2 ^ newK - 1 < 2 ^ 64 by omega)]
      change decide (2 ^ newK < 9) = decide (2 ^ newK - 1 < 8)
      by_cases hlt : 2 ^ newK < 9 <;> simp [hlt] <;> omega
    rw [hult_eq, hsub1]; exact hfc_hw
  rw [hfc_eq9, hsub1]
  have hitems_lt : st.items < 2 ^ 64 := (swissTableState_bounds_of_inv hinv_old).2.2
  have hitems_cnt := SwissTableState.Inv_items_eq_countP_full hinv_old
  by_cases hit0 : st.items = 0
  · rw [hit0, beq_self_eq_true, ite_eq_left rfl]
    let empSt : SwissTableState (BitVec 64) (BitVec 64) := SwissTableState.replicateEmpty buckets
    have hemp_len : empSt.entries.length = buckets := by simp [empSt, SwissTableState.replicateEmpty]
    have hemp_del0 : empSt.entries.countP BucketEntry.isDeleted = 0 := by
      simp [empSt, SwissTableState.replicateEmpty, BucketEntry.isDeleted]
    have hemp_inv : empSt.Inv fxHash64 := SwissTableState.Inv_replicateEmpty fxHash64 hnewK_2 hnewK_30
    have hno_full_old : ∀ (k v : BitVec 64) (i : Nat), st.entries[i]? ≠ some (.full k v) := by
      intro k v i hi
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
      have hc0 : st.entries.countP BucketEntry.isFull = 0 := by omega
      exact List.countP_eq_zero.mp hc0 _ (hget ▸ List.getElem_mem hlt) rfl
    have hkv_emp : ∀ (k v : BitVec 64),
        (∃ i : Nat, empSt.entries[i]? = some (.full k v)) ↔
          (∃ i : Nat, st.entries[i]? = some (.full k v)) := by
      intro k v; constructor
      · rintro ⟨i, hi⟩
        simp only [empSt, SwissTableState.replicateEmpty, List.getElem?_replicate] at hi
        split at hi <;> simp at hi
      · rintro ⟨i, hi⟩; exact False.elim (hno_full_old k v i hi)
    have hlk_emp : ∀ k : BitVec 64, lookupKey k empSt.entries = lookupKey k st.entries := by
      intro k
      have h1 : lookupKey k empSt.entries = none := by
        rw [lookupKey_eq_none_iff]; intro i v hi
        simp only [empSt, SwissTableState.replicateEmpty, List.getElem?_replicate] at hi
        split at hi <;> simp at hi
      have h2 : lookupKey k st.entries = none := by
        rw [lookupKey_eq_none_iff]; intro i v; exact hno_full_old k v i
      rw [h1, h2]
    have hfin0 := resize_finish_wp (plCanon := plCanon) allocOps cfg ab post tablePtr additional newPtr
      h st empSt b newK hnewK_2 hnewK_30 hemp_len hemp_del0
      (by simp [empSt, SwissTableState.replicateEmpty, hit0])
      (by simp [empSt, SwissTableState.replicateEmpty, hit0, buckets])
      (by simp only [empSt, SwissTableState.replicateEmpty, buckets]; omega)
      htbl_ne htbl_al htbl_bnd hnew_valid hit_eq hinv_old hemp_inv hlk_emp hkv_emp hcanDealloc hpost
    rw [hit0] at hfin0
    ipm goal apply by hfin0
    simp only [empSt, SwissTableState.replicateEmpty]
    ipm frame [hh0, hh1, hh2, hh3, hOldBack, hNewBlk, hNewB, hNewC', hpool1]
  · have hit_ne : (BitVec.ofNat 64 st.items == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro hz
      have h' := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hitems_lt] at h'
      exact hit0 h'
    simp only [hit_ne, Bool.false_eq_true, ↓reduceIte]
    -- `st.items > 0` forces `st.entries ≠ []` and `3 ≤ newK`
    have hne_old : st.entries ≠ [] := by
      intro hnil
      rcases hinv_old with ⟨_, _, hi0⟩ | ⟨k, _, _, hln, _⟩
      · exact hit0 hi0
      · rw [hnil] at hln; simp at hln; have := Nat.two_pow_pos k; omega
    have hnewK_3 : 3 ≤ newK := hnewK_grow hne_old
    obtain ⟨k0, hk0_2, hk0_30, hlen0⟩ :
        ∃ k0, 2 ≤ k0 ∧ k0 ≤ 30 ∧ st.entries.length = 2 ^ k0 := by
      rcases hinv_old with ⟨hnil, _, _⟩ | ⟨k0, hk0_2, hk0_30, hlen0, _⟩
      · exact False.elim (hne_old hnil)
      · exact ⟨k0, hk0_2, hk0_30, hlen0⟩
    have ⟨hob4, hob30⟩ := rr_pow2_bounds hk0_2 hk0_30
    have hisE_old : st.entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne_old
    have hback_open :
        RawTableBackingAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block h st.entries =
          (⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
              allocOps.ValidAlloc (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (tableAllocBytes 16 8 (2 ^ k0)) ∧
              h.ctrl = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) + BitVec.ofNat 64 (16 * 2 ^ k0)⌝ ∗
            allocOps.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (tableAllocBytes 16 8 (2 ^ k0)) ∗
            SwissBucketsBelowAt 16 rrEntryRep h.ctrl st.entries ∗
            ptsTo h.ctrl .full (mirrorCtrlBytes (2 ^ k0) (st.entries.map (BucketEntry.ctrlByte fxHash64)))) := by
      unfold RawTableBackingAt; simp only [hisE_old, Bool.false_eq_true, ↓reduceIte, hlen0]
    ipm have [pure hbp, [hOldBlk, [hOldB, hOldC]]] consuming hOldBack by Entails.of_eq hback_open
    let oldCtrlBs := mirrorCtrlBytes (2 ^ k0) (st.entries.map (BucketEntry.ctrlByte fxHash64))
    have hoc_len : oldCtrlBs.length = 2 ^ k0 + 8 :=
      mirrorCtrlBytes_length (by simp [hlen0]) (rr_pow2_ge4_cases hk0_2)
    -- Block 34: load `*(oldCtrl)`, compute initial `cmgeZero8b &&& 0x8080...`, jump Block 35
    ipm have [hgrp0, hback0] consuming hOldC by
      ptsTo_slice_u64_ro h.ctrl oldCtrlBs 0 (by rw [hoc_len]; omega)
    rw [BitVec.add_zero]
    ipm exit
    prog_steps_block
    ipm enter as [_, [[[[[[[[[[[hNewBlk, hpool1], hh0], hh1], hh2], hh3], hNewB], hNewC'], hOldBlk], hOldB], hgrp0], hback0]]
    ipm have hOldC from hyp hback0 with [hyp hgrp0]
    rw [cmge_mirror_eq hk0_2 hlen0 (by omega),
        show (5871781006564002453#64 : BitVec 64) = FX_SEED64 from rfl]
    have hscan0 : ResizeScanInv fxHash64 st.entries 0 (SwissTableState.replicateEmpty buckets) :=
      ResizeScanInv.init_of_tableInv hinv_old hnewK_2 hnewK_30 (by omega)
    have hal0 : GroupMaskAligned st.entries 0 0 (groupFullMask fxHash64 st.entries 0) :=
      GroupMaskAligned.of_groupFullMask fxHash64 (by rw [hlen0]; exact rr_pow2_ge4_cases hk0_2)
        (fun _ => rfl) (fun h8 => by omega)
    have hcopy := resize_copy_loop_wp (plCanon := plCanon)
      (Frame := ptsToU64 tablePtr .full h.ctrl ∗ ptsToU64 (tablePtr + 8#64) .full h.bucketMask ∗
        ptsToU64 (tablePtr + 16#64) .full h.growthLeft ∗ ptsToU64 (tablePtr + 24#64) .full h.items ∗
        allocOps.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (tableAllocBytes 16 8 (2 ^ k0)) ∗
        allocOps.Block newPtr newReq ∗ allocOps.Pool (allocOps.afterAlloc b newReq))
      allocOps cfg ab post tablePtr (BitVec.ofNat 64 st.items) h.ctrl h.bucketMask oldBuckets
      newCtrl newFc k0 newK st.entries hk0_2 hk0_30 hnewK_3 hnewK_30 hlen0
      (fun finalSt hlenF hinvF => by
        obtain ⟨hinv_fin, hit_fin, hdel_fin, hgl_fin, hkv_fin⟩ := hinvF.finish
        have hlk_fin := hinvF.finish_lookupKey
        ipm enter as [hOB, [hOC, [hNB, [hNC, [hh0', [hh1', [hh2', [hh3', [hOBlk', [hNBlk', hpoolF]]]]]]]]]]
        ipm goal apply by resize_finish_wp (plCanon := plCanon) allocOps cfg ab post tablePtr additional newPtr h st finalSt b
          newK hnewK_2 hnewK_30 hlenF hdel_fin (by omega)
          (by rw [hgl_fin]; change bucketToGrowthLeft finalSt.entries.length - finalSt.items = _
              rw [hlenF, hit_fin, ← hitems_cnt])
          (by rw [hgl_fin]; change additional.toNat ≤ bucketToGrowthLeft finalSt.entries.length - finalSt.items
              rw [hlenF, hit_fin, ← hitems_cnt]; omega)
          htbl_ne htbl_al htbl_bnd hnew_valid hit_eq hinv_old hinv_fin hlk_fin hkv_fin hcanDealloc hpost
        ipm frame [hh0', hh1', hh2', hh3', hNBlk', hNB, hNC, hpoolF]
        rw [hback_open]
        ipm goal split
        · exact hbp
        · ipm frame [hOBlk', hOB, hOC])
      st.items 0 0 (groupFullMask fxHash64 st.entries 0) (SwissTableState.replicateEmpty buckets)
      (by omega) (by simp [SwissTableState.replicateEmpty, buckets])
      (by simp only [SwissTableState.replicateEmpty]; omega)
      (by decide) (by omega) hscan0 hal0
    rw [BitVec.add_zero] at hcopy
    ipm goal apply by hcopy
    simp only [SwissTableState.replicateEmpty]
    ipm frame [hOldB, hOldC, hNewB, hNewC', hh0, hh1, hh2, hh3, hOldBlk, hNewBlk, hpool1]

end VerifiedLibraries.RustStd.Collections.ReserveRehash16Fx

end
