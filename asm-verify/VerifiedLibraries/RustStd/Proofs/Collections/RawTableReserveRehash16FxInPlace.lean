/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Collections.RawTableReserveRehash16FxBase

/-!
# ProofLib V5 `rehash_in_place` Branch (`RawTableReserveRehash16FxInPlace`)

Verifies the tombstone-stripping `rehash_in_place` branch (Blocks `4..25`, `50`, `26`, `49`)
of `rawTableReserveRehash16Fx_l2` on ProofLib V5 Tier 0 (`MidProg`), exporting
`rehash_in_place_branch_wp`.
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

/-! ## 1. Bucket Array Congruence & Control-Byte Helpers -/

private theorem swissBucketsBelowFrom_congr_finish {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64) :
    ∀ (start : Nat) (xs ys : List (BucketEntry K V)),
      xs.length = ys.length →
      (∀ j (hx : j < xs.length) (hy : j < ys.length),
        (xs[j]'hx = .empty ∧ (ys[j]'hy).isFull = false) ∨
        (∃ k v, xs[j]'hx = .full k v ∧ ys[j]'hy = .full k v)) →
      SwissBucketsBelowFrom elemSize entryRep ctrl start ys =
        SwissBucketsBelowFrom elemSize entryRep ctrl start xs
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, hlen, _ => by simp at hlen
  | _, _ :: _, [], hlen, _ => by simp at hlen
  | start, x :: xs, y :: ys, hlen, hpt => by
    simp only [SwissBucketsBelowFrom_cons]
    have h0 := hpt 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    have hhead : SwissBucketAt elemSize entryRep
        (ctrl - BitVec.ofNat 64 (elemSize * (start + 1))) y =
      SwissBucketAt elemSize entryRep
        (ctrl - BitVec.ofNat 64 (elemSize * (start + 1))) x := by
      rcases h0 with ⟨hx, hy⟩ | ⟨k, v, hx, hy⟩
      · rw [hx, SwissBucketAt_empty, SwissBucketAt_of_isFull_false _ _ _ hy]
      · rw [hx, hy]
    have htail := swissBucketsBelowFrom_congr_finish elemSize entryRep ctrl (start + 1) xs ys
      (by simp at hlen; exact hlen)
      (fun j hx hy => by simpa using hpt (j + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy))
    rw [hhead, htail]

private theorem swissBucketsBelowAt_congr_finish {K V : Type} (elemSize : Nat)
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64)
    {xs ys : List (BucketEntry K V)} (hlen : xs.length = ys.length)
    (hpt : ∀ j (hx : j < xs.length) (hy : j < ys.length),
      (xs[j]'hx = .empty ∧ (ys[j]'hy).isFull = false) ∨
      (∃ k v, xs[j]'hx = .full k v ∧ ys[j]'hy = .full k v)) :
    SwissBucketsBelowAt elemSize entryRep ctrl ys ⊢
      SwissBucketsBelowAt elemSize entryRep ctrl xs :=
  Entails.of_eq (swissBucketsBelowFrom_congr_finish elemSize entryRep ctrl 0 xs ys hlen hpt)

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

private theorem rehash_conv_word_eq (w : BitVec 64) :
    (((((mapSimdLanes false 8 (w.zeroExtend 128) (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)) |||
        0x8080808080808080#128).truncate 64).zeroExtend 128).truncate 64) =
      ((pureCmltZero8b (w.zeroExtend 128)).truncate 64) ||| BITMASK_MASK := by
  rw [mapSimdLanes_cmltZero8b_eq_pure, Pure.SwissTable.truncate64_zeroExtend128]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BITMASK_MASK, hi]

private theorem mirrorCtrlBytes_getElem_primary {k idx : Nat}
    {ctrlEntries : List (BucketEntry (BitVec 64) (BitVec 64))}
    (hk2 : 2 ≤ k) (hlc : ctrlEntries.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte fxHash64)))[idx]'(by
      rw [mirrorCtrlBytes_length (by simp [hlc]) (rr_pow2_ge4_cases hk2)]; omega) =
      (ctrlEntries[idx]'(by omega)).ctrlByte fxHash64 := by
  have h1 := mirrorCtrlBytes_getElem_groupLaneByte
    (primary := ctrlEntries.map (BucketEntry.ctrlByte fxHash64)) (pos := idx) (lane := 0)
    (by simp [hlc]; exact rr_pow2_ge4_cases hk2) (by simp [hlc]; exact hidx) (by omega)
  simp only [List.length_map, hlc, Nat.add_zero] at h1
  rw [h1]
  rcases rr_pow2_ge4_cases hk2 with h4 | h8
  · rw [groupLaneByte_of_four_bucket (by simp [hlc, h4]) (by omega)]
    simp only [Nat.add_zero, Nat.mod_eq_of_lt (by omega : idx < 4), List.getElem_map]
  · rw [groupLaneByte_of_ge_eight (by simp [hlc]; omega)]
    simp only [List.length_map, hlc, Nat.add_zero, Nat.mod_eq_of_lt hidx, List.getElem_map]

private theorem setCtrl_entry_eq {k idx : Nat}
    {ctrlEntries : List (BucketEntry (BitVec 64) (BitVec 64))}
    (e' : BucketEntry (BitVec 64) (BitVec 64))
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlc : ctrlEntries.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    ((mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte fxHash64))).set idx
        (e'.ctrlByte fxHash64)).set (mirrorWriteOffset (2 ^ k) idx) (e'.ctrlByte fxHash64) =
      mirrorCtrlBytes (2 ^ k) ((ctrlEntries.set idx e').map (BucketEntry.ctrlByte fxHash64)) := by
  have h := setCtrl_mirrorCtrlBytes (e'.ctrlByte fxHash64) hk2 hk30
    (primary := ctrlEntries.map (BucketEntry.ctrlByte fxHash64)) (by simp [hlc]) hidx
  simpa [setCtrl, List.map_set] using h

private theorem cmlt_mirror_eq {k pos : Nat}
    {ctrlEntries : List (BucketEntry (BitVec 64) (BitVec 64))}
    (hk2 : 2 ≤ k) (hlc : ctrlEntries.length = 2 ^ k) (hpos : pos < 2 ^ k) :
    (mapSimdLanes false 8
      ((leWord64 (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte fxHash64))) pos).zeroExtend 128)
      (fun a => if a.getLsbD 7 = true then 255#128 else 0#128)).truncate 64 =
      expandByteMask (groupSpecialMask fxHash64 ctrlEntries pos) := by
  rw [mapSimdLanes_cmltZero8b_eq_pure]
  exact cmltZero8b_mirrorCtrlBytes hk2 hlc hpos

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

/-! ## 2. Block 6 Control-Byte Conversion Loop (`rehash_convert_loop_wp`) -/

private theorem rehash_convert_loop_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : RawTableAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (tablePtr ctrl bucketsBv maskBv fcBv itemsBv : BitVec 64)
    (bs : List (BitVec 8)) :
    ∀ (rem done : Nat) (curBs : List (BitVec 8)),
      1 ≤ rem →
      done + 8 * rem ≤ bs.length →
      bs.length < 2 ^ 64 →
      curBs = (bs.take done).map rehashCtrlByte ++ bs.drop done →
      (ptsTo ctrl .full curBs ∗
        (ptsTo ctrl .full
          ((bs.take (done + 8 * rem)).map rehashCtrlByte ++ bs.drop (done + 8 * rem)) -∗
          (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 7
            [.int .w64 tablePtr, .int .w64 itemsBv, .int .w64 fcBv,
             .int .w64 maskBv, .int .w64 bucketsBv, .int .w64 ctrl])) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 6
        [.int .w64 tablePtr, .int .w64 (ctrl + BitVec.ofNat 64 done),
         .int .w64 itemsBv, .int .w64 (BitVec.ofNat 64 rem),
         .int .w64 fcBv, .int .w64 maskBv, .int .w64 bucketsBv,
         .int .w64 ctrl, .v128 0x8080808080808080#128]
  | 0, _, _, hrem1, _, _, _ => by omega
  | rem' + 1, done, curBs, _, hlen_bnd, hbs64, hcur => by
    have hcur_len : curBs.length = bs.length := by
      rw [hcur, List.length_append, List.length_map, List.length_take, List.length_drop]; omega
    ipm enter as [hctrl, hcont]
    ipm have [hgrp, hback] consuming hctrl by ptsTo_slice_u64 ctrl curBs done (by omega)
    ipm exit
    prog_steps_block
    ipm enter as [hgrp, _, [hcont, hback]]
    have hword_eq : leWord64 curBs done = leWord64 bs done := by
      rw [hcur]; exact leWord64_rehashConvPrefix_self bs (by omega)
    let w' : BitVec 64 := ((pureCmltZero8b ((leWord64 bs done).zeroExtend 128)).truncate 64) ||| BITMASK_MASK
    have hw'_eq :
        Val.encodeLE .w64 (.int .w64
          ((((mapSimdLanes false 8 ((leWord64 curBs done).zeroExtend 128)
              (fun a => if a.getLsbD 7 = true then 255#128 else 0#128) |||
            9259542123273814144#128).truncate 64).zeroExtend 128).truncate 64)) = leBytes64 w' := by
      change leBytes64 _ = leBytes64 w'
      rw [hword_eq, rehash_conv_word_eq]
    rw [hw'_eq]
    ipm have hctrl' from hyp hback with [val w', hyp hgrp]
    have hcur'_eq :
        curBs.take done ++ leBytes64 w' ++ curBs.drop (done + 8) =
          (bs.take (done + 8)).map rehashCtrlByte ++ bs.drop (done + 8) := by
      have hbytes : leBytes64 w' = ((bs.drop done).take 8).map rehashCtrlByte := by
        dsimp only [w']
        rw [rehashCtrlWord64_leBytes64, AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
      rw [hbytes, hcur]
      have hlen_t : ((bs.take done).map rehashCtrlByte).length = done := by
        rw [List.length_map, List.length_take]; omega
      have htk :
          ((bs.take done).map rehashCtrlByte ++ bs.drop done).take done =
            (bs.take done).map rehashCtrlByte := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hdr :
          ((bs.take done).map rehashCtrlByte ++ bs.drop done).drop (done + 8) =
            bs.drop (done + 8) := by
        rw [List.drop_append, hlen_t, List.drop_of_length_le (by rw [hlen_t]; omega),
            List.nil_append, show done + 8 - done = 8 by omega, List.drop_drop]
      have htake8 : bs.take (done + 8) = bs.take done ++ (bs.drop done).take 8 := by
        rw [← List.take_append_drop done (bs.take (done + 8)), List.take_take,
            Nat.min_eq_left (by omega), List.drop_take, show done + 8 - done = 8 by omega]
      rw [htk, hdr, htake8, List.map_append, List.append_assoc]
    rw [hcur'_eq]
    cases rem' with
    | zero =>
      simp only [Nat.zero_add, beq_self_eq_true, ↓reduceIte, Nat.mul_one]
      ipm goal apply hyp hcont
      ipm goal exact hctrl'
    | succ rem'' =>
      have hne1 : (BitVec.ofNat 64 (rem'' + 1 + 1) == 1#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have h := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
        change rem'' + 1 + 1 = 1 at h; omega
      simp only [hne1, Bool.false_eq_true, ↓reduceIte]
      have hsub1 : BitVec.ofNat 64 (rem'' + 1 + 1) - 1#64 = BitVec.ofNat 64 (rem'' + 1) := by
        rw [BitVec.ofNat_add]; bv_omega
      have hadd8 : ctrl + BitVec.ofNat 64 done + 8#64 = ctrl + BitVec.ofNat 64 (done + 8) := by
        rw [BitVec.ofNat_add]; bv_omega
      rw [hsub1, hadd8]
      have hstep_eq : done + 8 + 8 * (rem'' + 1) = done + 8 * (rem'' + 1 + 1) := by omega
      ipm goal apply by rehash_convert_loop_wp allocOps cfg ab post tablePtr ctrl bucketsBv maskBv
        fcBv itemsBv bs (rem'' + 1) (done + 8)
        ((bs.take (done + 8)).map rehashCtrlByte ++ bs.drop (done + 8))
        (by omega) (by omega) hbs64 rfl
      ipm frame [hctrl']
      rw [hstep_eq]
      ipm goal exact hcont

/-! ## 3. Triangular Probe Loop (`rehash_probe_loop_wp`, Blocks 17–18 → Block 12) -/

private theorem rehash_probe_loop_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : RawTableAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    {Frame : SepProp}
    (tablePtr ctrl fcBv itemsBv slotPtr slotBase key : BitVec 64)
    (k scanIdx targetStep : Nat) (ctrlEntries : List (BucketEntry (BitVec 64) (BitVec 64)))
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlc : ctrlEntries.length = 2 ^ k)
    (htgt_lt : targetStep < 2 ^ k)
    (htgt_some : ∃ lane < 8,
      isSpecialTag (groupLaneByte (ctrlEntries.map (BucketEntry.ctrlByte fxHash64))
        (probeGroupPos (fxHash64 key) (2 ^ k) targetStep) lane) = true)
    (htgt_prev : ∀ s l : Nat, s < targetStep → l < 8 →
      isSpecialTag (groupLaneByte (ctrlEntries.map (BucketEntry.ctrlByte fxHash64))
        (probeGroupPos (fxHash64 key) (2 ^ k) s) l) = false) :
    ∀ (rem step : Nat),
      step + rem + 1 = targetStep →
      let pos := probeGroupPos (fxHash64 key) (2 ^ k) step
      let h1Pos := (fxHash64 key).toNat % 2 ^ k
      let maskBv := BitVec.ofNat 64 (2 ^ k - 1)
      let ctrlBs := mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte fxHash64))
      let tgtPos := probeGroupPos (fxHash64 key) (2 ^ k) targetStep
      let tgtM8 := groupSpecialMask fxHash64 ctrlEntries tgtPos
      (ptsTo ctrl .full ctrlBs ∗ Frame ∗
        (ptsTo ctrl .full ctrlBs ∗ Frame -∗
          (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 12
            [.int .w64 tablePtr, .int .w64 FX_SEED64, .int .w64 itemsBv,
             .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv, .int .w64 maskBv,
             .int .w64 ctrl, .int .w64 0xff#64, .int .w64 slotPtr, .int .w64 slotBase,
             .int .w64 (key * FX_SEED64), .int .w64 (BitVec.ofNat 64 h1Pos),
             .int .w64 (expandByteMask tgtM8), .int .w64 (BitVec.ofNat 64 tgtPos)])) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 17
        [.int .w64 tablePtr, .int .w64 FX_SEED64, .int .w64 itemsBv,
         .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv, .int .w64 maskBv,
         .int .w64 ctrl, .int .w64 0xff#64, .int .w64 slotPtr, .int .w64 slotBase,
         .int .w64 (key * FX_SEED64), .int .w64 (BitVec.ofNat 64 h1Pos),
         .int .w64 (BitVec.ofNat 64 pos), .int .w64 (BitVec.ofNat 64 (8 * (step + 1)))]
  | rem, step, hrem => by
    have ⟨hb4, hb30⟩ := rr_pow2_bounds hk2 hk30
    have hstep_lt : step < 2 ^ k := by omega
    let step' := step + 1
    let pos' := probeGroupPos (fxHash64 key) (2 ^ k) step'
    have hpos'_lt : pos' < 2 ^ k := by
      dsimp only [pos', probeGroupPos]; exact Nat.mod_lt _ (Nat.two_pow_pos k)
    have hpos'_bv := rr_probeGroupPos_succ_bv (fxHash64 key) hk30 hstep_lt
    let ctrlBs := mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte fxHash64))
    have hcb_len : ctrlBs.length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by simp [hlc]) (rr_pow2_ge4_cases hk2)
    ipm enter as [hctrl, [hF, hcont]]
    ipm have [hgrp, hback] consuming hctrl by ptsTo_slice_u64_ro ctrl ctrlBs pos' (by omega)
    ipm exit
    prog_enter
    prog_pure_n 4
    rw [hpos'_bv]
    prog_steps_block
    ipm enter as [_, [[[hF, hcont], hgrp], hback]]
    ipm have hctrl from hyp hback with [hyp hgrp]
    rw [cmlt_mirror_eq hk2 hlc hpos'_lt]
    cases rem with
    | zero =>
      have hst_eq : step' = targetStep := by omega
      have hm8_ne : groupSpecialMask fxHash64 ctrlEntries pos' ≠ 0#8 := by
        obtain ⟨l, hl, hbit⟩ := htgt_some
        intro hz
        have hget := congrArg (fun x : BitVec 8 => x.getLsbD l) hz
        unfold groupSpecialMask at hget
        rw [packMask8_getLsbD _ hl] at hget
        dsimp only [pos'] at hget
        rw [hst_eq] at hget
        simp only [isSpecialTag, BitVec.getLsbD, BitVec.toNat_ofNat, Nat.zero_mod] at hbit hget
        rw [hbit] at hget
        simp at hget
      have hexp_ne : expandByteMask (groupSpecialMask fxHash64 ctrlEntries pos') ≠ 0#64 := fun hz =>
        hm8_ne ((expandByteMask_eq_zero_iff _).mp hz)
      have hcond : (expandByteMask (groupSpecialMask fxHash64 ctrlEntries pos') != 0#64) = true :=
        bne_iff_ne.mpr hexp_ne
      simp only [hcond, ↓reduceIte]
      dsimp only [pos', step']
      rw [show step + 1 = targetStep from hst_eq]
      ipm goal apply hyp hcont
      ipm frame [hctrl, hF]
    | succ rem' =>
      have hst_lt : step' < targetStep := by omega
      have hm8_eq0 : groupSpecialMask fxHash64 ctrlEntries pos' = 0#8 := by
        apply BitVec.eq_of_getLsbD_eq; intro l hl
        unfold groupSpecialMask
        rw [packMask8_getLsbD _ hl, BitVec.getLsbD_zero]
        have hf := htgt_prev step' l hst_lt hl
        simpa [isSpecialTag] using hf
      have hexp0 : expandByteMask (groupSpecialMask fxHash64 ctrlEntries pos') = 0#64 := by
        rw [hm8_eq0]; rfl
      simp only [hexp0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      ipm exit
      prog_steps_block
      have hstr_eq :
          BitVec.ofNat 64 (8 * (step + 1)) + 8#64 = BitVec.ofNat 64 (8 * (step' + 1)) := by
        have hnat : 8 * (step' + 1) = 8 * (step + 1) + 8 := by dsimp only [step']; omega
        rw [hnat, BitVec.ofNat_add]
      rw [hstr_eq]
      ipm enter as [_, [[hF, hcont], hctrl]]
      ipm goal apply by rehash_probe_loop_wp (Frame := Frame) allocOps cfg ab post tablePtr ctrl
        fcBv itemsBv slotPtr slotBase key k scanIdx targetStep ctrlEntries hk2 hk30 hlc htgt_lt
        htgt_some htgt_prev rem' step' (by omega)
      ipm frame [hctrl, hF, hcont]

/-! ## 4. Same-Group / Move-to-Empty / Swap-with-Deleted Dispatch (Blocks 13, 20, 14, 24, 15) -/

private theorem rehash_blk13_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : RawTableAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    {Frame : SepProp}
    (tablePtr ctrl fcBv itemsBv key val : BitVec 64)
    (k scanIdx newIdx tgtStep : Nat)
    (ctrlEntries physEntries origEntries : List (BucketEntry (BitVec 64) (BitVec 64)))
    (hinv : RehashInPlaceInv fxHash64 k ctrlEntries physEntries origEntries scanIdx)
    (hscan : scanIdx < 2 ^ k) (hnew_lt : newIdx < 2 ^ k)
    (hdel_scan : ctrlEntries[scanIdx]'(by have := hinv.2.2.1; omega) = .deleted)
    (hphys_kv : physEntries[scanIdx]'(by have := hinv.2.2.2.1; omega) = .full key val)
    (hnew_spec : (ctrlEntries[newIdx]'(by have := hinv.2.2.1; omega)).isSpecial = true)
    (htgt_lt : tgtStep < 2 ^ k)
    (htgt_prev : ∀ s l : Nat, s < tgtStep → l < 8 →
      isSpecialTag (groupLaneByte (ctrlEntries.map (BucketEntry.ctrlByte fxHash64))
        (probeGroupPos (fxHash64 key) (2 ^ k) s) l) = false)
    (hreach_or :
      k = 2 ∨
      ∃ lane < 8,
        (probeGroupPos (fxHash64 key) (2 ^ k) tgtStep + lane) % 2 ^ k = newIdx)
    (hdone : ∀ (ctrlEntries' physEntries' : List (BucketEntry (BitVec 64) (BitVec 64))),
      RehashInPlaceInv fxHash64 k ctrlEntries' physEntries' origEntries (scanIdx + 1) →
      (ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map (BucketEntry.ctrlByte fxHash64))) ∗
        SwissBucketsBelowAt 16 rrEntryRep ctrl physEntries' ∗ Frame) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 21
        [.int .w64 tablePtr, .int .w64 FX_SEED64, .int .w64 itemsBv,
         .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv,
         .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl, .int .w64 0xff#64])
    (hswap : ∀ (ctrlEntries' physEntries' : List (BucketEntry (BitVec 64) (BitVec 64))),
      RehashInPlaceInv fxHash64 k ctrlEntries' physEntries' origEntries scanIdx →
      ctrlEntries'[scanIdx]?.getD .empty = .deleted →
      ctrlEntries'.countP BucketEntry.isDeleted + 1 = ctrlEntries.countP BucketEntry.isDeleted →
      (ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map (BucketEntry.ctrlByte fxHash64))) ∗
        SwissBucketsBelowAt 16 rrEntryRep ctrl physEntries' ∗ Frame) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 10
        [.int .w64 tablePtr, .int .w64 FX_SEED64, .int .w64 itemsBv,
         .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv,
         .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl, .int .w64 0xff#64,
         .int .w64 (swissBucketAddr 16 ctrl scanIdx),
         .int .w64 (ctrl - (BitVec.ofNat 64 scanIdx <<< 4))]) :
    let h1Pos := (fxHash64 key).toNat % 2 ^ k
    let maskBv := BitVec.ofNat 64 (2 ^ k - 1)
    let ctrlBs := mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte fxHash64))
    (ptsTo ctrl .full ctrlBs ∗ SwissBucketsBelowAt 16 rrEntryRep ctrl physEntries ∗ Frame) ⊢
    (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 13
      [.int .w64 tablePtr, .int .w64 FX_SEED64, .int .w64 itemsBv,
       .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv, .int .w64 maskBv,
       .int .w64 ctrl, .int .w64 0xff#64,
       .int .w64 (swissBucketAddr 16 ctrl scanIdx),
       .int .w64 (ctrl - (BitVec.ofNat 64 scanIdx <<< 4)),
       .int .w64 (key * FX_SEED64), .int .w64 (BitVec.ofNat 64 h1Pos),
       .int .w64 (BitVec.ofNat 64 newIdx)] := by
  intro h1Pos maskBv ctrlBs
  have hk2 : 2 ≤ k := hinv.1
  have hk30 : k ≤ 30 := hinv.2.1
  have hlc : ctrlEntries.length = 2 ^ k := hinv.2.2.1
  have hlp : physEntries.length = 2 ^ k := hinv.2.2.2.1
  have ⟨hb4, hb30⟩ := rr_pow2_bounds hk2 hk30
  have hcb_len : ctrlBs.length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by simp [hlc]) (rr_pow2_ge4_cases hk2)
  have htag_b : ((key * FX_SEED64) >>> 57).truncate 8 = h2Tag (fxHash64 key) :=
    (h2Tag_fxHash64 key).symm
  prog_steps_block
  have hsame_eq :
      BitVec.ult
        (((BitVec.ofNat 64 newIdx - BitVec.ofNat 64 h1Pos) ^^^
            (BitVec.ofNat 64 scanIdx - BitVec.ofNat 64 h1Pos)) &&&
          BitVec.ofNat 64 (2 ^ k - 1)) 8#64 =
        rehashSameGroupTest (2 ^ k) scanIdx h1Pos newIdx := by
    rw [← decide_lt8_eq_rehashSameGroupTest (2 ^ k) scanIdx h1Pos newIdx]; rfl
  rw [hsame_eq]
  cases hsame : rehashSameGroupTest (2 ^ k) scanIdx h1Pos newIdx with
  | true =>
    simp only [↓reduceIte]
    have hreach :
        k = 2 ∨
        ∃ step lane : Nat, step < 2 ^ k ∧ lane < 8 ∧
          (probeGroupPos (fxHash64 key) (2 ^ k) step + lane) % 2 ^ k = newIdx ∧
          (∀ s l : Nat, s < step → l < 8 →
            isSpecialTag (groupLaneByte (ctrlEntries.map (BucketEntry.ctrlByte fxHash64))
              (probeGroupPos (fxHash64 key) (2 ^ k) s) l) = false) := by
      rcases hreach_or with hk2_eq | ⟨lane, hlane, hmod⟩
      · exact Or.inl hk2_eq
      · exact Or.inr ⟨tgtStep, lane, htgt_lt, hlane, hmod, htgt_prev⟩
    have hinv' := RehashInPlaceInv_step_sameGroup hinv hscan hnew_lt hdel_scan hphys_kv hsame hreach
    ipm enter as [hctrl, [hbuck, hF]]
    ipm have [hb1, hback1] consuming hctrl by ptsTo_slice_u8 ctrl ctrlBs scanIdx (by omega)
    ipm exit
    prog_steps_block
    ipm enter as [hb1, _, [[hbuck, hF], hback1]]
    rw [show Val.encodeLE .w8 (.int .w8 (((key * FX_SEED64) >>> 57).truncate 8)) =
        [h2Tag (fxHash64 key)] by rw [htag_b]; rfl]
    ipm have hctrl from hyp hback1 with [val (h2Tag (fxHash64 key)), hyp hb1]
    have hmir_lt : mirrorWriteOffset (2 ^ k) scanIdx < 2 ^ k + 8 := mirrorWriteOffset_lt hk30
    have hset1_len : (ctrlBs.set scanIdx (h2Tag (fxHash64 key))).length = 2 ^ k + 8 := by
      rw [List.length_set, hcb_len]
    ipm have [hb2, hback2] consuming hctrl by
      ptsTo_slice_u8 ctrl (ctrlBs.set scanIdx (h2Tag (fxHash64 key)))
        (mirrorWriteOffset (2 ^ k) scanIdx) (by omega)
    ipm exit
    rw [rr_mirror_write_addr_eq ctrl hk30]
    prog_steps_block
    ipm enter as [hb2, _, [[hbuck, hF], hback2]]
    rw [show Val.encodeLE .w8 (.int .w8 (((key * FX_SEED64) >>> 57).truncate 8)) =
        [h2Tag (fxHash64 key)] by rw [htag_b]; rfl]
    ipm have hctrl from hyp hback2 with [val (h2Tag (fxHash64 key)), hyp hb2]
    rw [show (ctrlBs.set scanIdx (h2Tag (fxHash64 key))).set (mirrorWriteOffset (2 ^ k) scanIdx)
        (h2Tag (fxHash64 key)) =
        mirrorCtrlBytes (2 ^ k) ((ctrlEntries.set scanIdx (.full key val)).map (BucketEntry.ctrlByte fxHash64)) from
        setCtrl_entry_eq (.full key val) hk2 hk30 hlc hscan]
    ipm goal apply by hdone (ctrlEntries.set scanIdx (.full key val)) physEntries hinv'.1
    ipm frame [hctrl, hbuck, hF]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ⟨hk3, hne_ns⟩ := rehashSameGroupTest_false_ne hk2 hsame
    obtain ⟨lane, hlane, hmod⟩ :
        ∃ lane < 8, (probeGroupPos (fxHash64 key) (2 ^ k) tgtStep + lane) % 2 ^ k = newIdx := by
      rcases hreach_or with hk2_eq | h
      · omega
      · exact h
    ipm enter as [hctrl, [hbuck, hF]]
    ipm have [hbn, hbackn] consuming hctrl by ptsTo_slice_u8 ctrl ctrlBs newIdx (by omega)
    ipm exit
    prog_steps_block
    ipm enter as [hbn, _, [[hbuck, hF], hbackn]]
    rw [show Val.encodeLE .w8 (.int .w8 (((key * FX_SEED64) >>> 57).truncate 8)) =
        [h2Tag (fxHash64 key)] by rw [htag_b]; rfl]
    ipm have hctrl from hyp hbackn with [val (h2Tag (fxHash64 key)), hyp hbn]
    have hmir_n_lt : mirrorWriteOffset (2 ^ k) newIdx < 2 ^ k + 8 := mirrorWriteOffset_lt hk30
    have hsetn1_len : (ctrlBs.set newIdx (h2Tag (fxHash64 key))).length = 2 ^ k + 8 := by
      rw [List.length_set, hcb_len]
    ipm have [hbn2, hbackn2] consuming hctrl by
      ptsTo_slice_u8 ctrl (ctrlBs.set newIdx (h2Tag (fxHash64 key)))
        (mirrorWriteOffset (2 ^ k) newIdx) (by omega)
    ipm exit
    rw [rr_mirror_write_addr_eq ctrl hk30]
    prog_steps_block
    ipm enter as [hbn2, _, [[hbuck, hF], hbackn2]]
    rw [show Val.encodeLE .w8 (.int .w8 (((key * FX_SEED64) >>> 57).truncate 8)) =
        [h2Tag (fxHash64 key)] by rw [htag_b]; rfl]
    ipm have hctrl from hyp hbackn2 with [val (h2Tag (fxHash64 key)), hyp hbn2]
    let ctrlEntries1 := ctrlEntries.set newIdx (.full key val)
    have hlc1 : ctrlEntries1.length = 2 ^ k := by dsimp only [ctrlEntries1]; rw [List.length_set, hlc]
    let ctrlBs1 := mirrorCtrlBytes (2 ^ k) (ctrlEntries1.map (BucketEntry.ctrlByte fxHash64))
    have hcb1_len : ctrlBs1.length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by simp [hlc1]) (rr_pow2_ge4_cases hk2)
    rw [show (ctrlBs.set newIdx (h2Tag (fxHash64 key))).set (mirrorWriteOffset (2 ^ k) newIdx)
        (h2Tag (fxHash64 key)) = ctrlBs1 from
        setCtrl_entry_eq (.full key val) hk2 hk30 hlc hnew_lt]
    have hold_byte : ctrlBs[newIdx]'(by omega) = (ctrlEntries[newIdx]'(by omega)).ctrlByte fxHash64 :=
      mirrorCtrlBytes_getElem_primary hk2 hlc hnew_lt
    rw [hold_byte]
    cases hce_new : ctrlEntries[newIdx]'(by omega) with
    | full _ _ =>
      rw [hce_new] at hnew_spec; exact Bool.noConfusion hnew_spec
    | empty =>
      have hff : (((BucketEntry.empty : BucketEntry (BitVec 64) (BitVec 64)).ctrlByte fxHash64).zeroExtend 32 == 255#32) = true := by decide
      simp only [hff, ↓reduceIte]
      have hinv_move := RehashInPlaceInv_step_moveEmpty hinv hscan hnew_lt hdel_scan hphys_kv
        hsame hce_new htgt_lt hlane hmod htgt_prev
      ipm have [hbs1, hbacks1] consuming hctrl by ptsTo_slice_u8 ctrl ctrlBs1 scanIdx (by omega)
      ipm exit
      prog_steps_block
      ipm enter as [hbs1, _, [[hbuck, hF], hbacks1]]
      rw [show Val.encodeLE .w8 (.int .w8 255#8) = [TAG_EMPTY] from rfl]
      ipm have hctrl from hyp hbacks1 with [val TAG_EMPTY, hyp hbs1]
      have hmir_s_lt : mirrorWriteOffset (2 ^ k) scanIdx < 2 ^ k + 8 := mirrorWriteOffset_lt hk30
      have hsets1_len : (ctrlBs1.set scanIdx TAG_EMPTY).length = 2 ^ k + 8 := by
        rw [List.length_set, hcb1_len]
      ipm have [hbs2, hbacks2] consuming hctrl by
        ptsTo_slice_u8 ctrl (ctrlBs1.set scanIdx TAG_EMPTY)
          (mirrorWriteOffset (2 ^ k) scanIdx) (by omega)
      ipm exit
      rw [rr_mirror_write_addr_eq ctrl hk30]
      prog_steps_block
      ipm enter as [hbs2, _, [[hbuck, hF], hbacks2]]
      rw [show Val.encodeLE .w8 (.int .w8 255#8) = [TAG_EMPTY] from rfl]
      ipm have hctrl from hyp hbacks2 with [val TAG_EMPTY, hyp hbs2]
      let ctrlEntries2 := ctrlEntries1.set scanIdx .empty
      rw [show (ctrlBs1.set scanIdx TAG_EMPTY).set (mirrorWriteOffset (2 ^ k) scanIdx) TAG_EMPTY =
          mirrorCtrlBytes (2 ^ k) (ctrlEntries2.map (BucketEntry.ctrlByte fxHash64)) from
          setCtrl_entry_eq .empty hk2 hk30 hlc1 hscan]
      have hphys_new_nf : (physEntries[newIdx]'(by omega)).isFull = false :=
        RehashInPlaceInv_phys_not_full_of_empty hinv hnew_lt hce_new
      ipm have [hsScan, [hsNew, hhole2]] consuming hbuck by
        swissBucketsBelowAt_hole2_focus 16 rrEntryRep ctrl physEntries (by omega) (by omega)
          (fun h => hne_ns h.symm)
      rw [hphys_kv, SwissBucketAt_full, SwissBucketAt_of_isFull_false _ _ _ hphys_new_nf]
      ipm have hsScan128 consuming hsScan by rrEntryRep_to_ptsToV128 _ key val
      ipm exit
      rw [rr_slot_addr_sub ctrl (by omega : newIdx < 2 ^ 30)]
      prog_load
      ipm enter as [_, [[[[hF, hctrl], hhole2], hsNew], hsScan128]]
      ipm have hsScan' consuming hsScan128 by rrEntryRep_of_ptsToV128 _ key val
      ipm update hsScanU consuming hsScan' by rrEntryRep_reclaim_uninit _ key val
      ipm exit
      prog_steps_block
      ipm enter as [hsNew128, _, [[[[hF, hctrl], hhole2], hsScanU]]]
      rw [show Val.encodeLE .w128 (.v128 (val ++ key)) = AsmCore.leBytes128 (val ++ key) from rfl]
      ipm have hsNew' consuming hsNew128 by rrEntryRep_of_ptsToV128 _ key val
      ipm have hbuck' consuming [hsScanU, hsNew', hhole2] by
        swissBucketsBelowAt_unfocus2 16 rrEntryRep ctrl physEntries (by omega) (by omega)
          (fun h => hne_ns h.symm) .empty (.full key val)
      ipm goal apply by hdone ctrlEntries2 ((physEntries.set scanIdx .empty).set newIdx (.full key val)) hinv_move
      ipm frame [hctrl, hbuck', hF]
    | deleted =>
      have hff : (((BucketEntry.deleted : BucketEntry (BitVec 64) (BitVec 64)).ctrlByte fxHash64).zeroExtend 32 == 255#32) = false := by decide
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k2, v2, hphys_kv2⟩ := RehashInPlaceInv_phys_of_deleted hinv hnew_lt hce_new
      have ⟨hinv_swap, hdel_dec⟩ := RehashInPlaceInv_step_swapDeleted hinv hscan hnew_lt
        hdel_scan hphys_kv hsame hce_new hphys_kv2 htgt_lt hlane hmod htgt_prev
      ipm have [hsScan, [hsNew, hhole2]] consuming hbuck by
        swissBucketsBelowAt_hole2_focus 16 rrEntryRep ctrl physEntries (by omega) (by omega)
          (fun h => hne_ns h.symm)
      rw [hphys_kv, hphys_kv2, SwissBucketAt_full, SwissBucketAt_full]
      ipm have [hsk, hsv] consuming hsScan by rrEntryRep_to_ptsToU64_pair _ key val
      ipm have [hnk, hnv] consuming hsNew by rrEntryRep_to_ptsToU64_pair _ k2 v2
      ipm exit
      rw [rr_slot_addr_sub ctrl (by omega : newIdx < 2 ^ 30)]
      prog_steps_block
      simp only [Val.encodeLE]
      ipm enter as [hnv', [hsv', [hnk', [hsk', [_, [[hctrl, hF], hhole2]]]]]]
      ipm have hsScan' consuming [hsk', hsv'] by rrEntryRep_of_ptsToU64_pair _ k2 v2
      ipm have hsNew' consuming [hnk', hnv'] by rrEntryRep_of_ptsToU64_pair _ key val
      ipm have hbuck' consuming [hsScan', hsNew', hhole2] by
        swissBucketsBelowAt_unfocus2 16 rrEntryRep ctrl physEntries (by omega) (by omega)
          (fun h => hne_ns h.symm) (.full k2 v2) (.full key val)
      have hdel_scan' : ctrlEntries1[scanIdx]?.getD .empty = .deleted := by
        dsimp only [ctrlEntries1]
        rw [List.getElem?_eq_getElem (by rw [List.length_set]; omega),
            List.getElem_set_ne hne_ns, hdel_scan]; rfl
      ipm goal apply by hswap ctrlEntries1
        ((physEntries.set scanIdx (.full k2 v2)).set newIdx (.full key val))
        hinv_swap hdel_scan' hdel_dec
      ipm frame [hctrl, hbuck', hF]

/-! ## 5. Inner Swap Loop (Block 10) & Outer Scan Loop (Blocks 22, 21, 23, 25) -/

private theorem rehash_inner_blk10_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : RawTableAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    {Frame : SepProp}
    (tablePtr ctrl fcBv itemsBv : BitVec 64) (k scanIdx : Nat)
    (origEntries : List (BucketEntry (BitVec 64) (BitVec 64)))
    (hscan : scanIdx < 2 ^ k)
    (hdone : ∀ (ctrlEntries' physEntries' : List (BucketEntry (BitVec 64) (BitVec 64))),
      RehashInPlaceInv fxHash64 k ctrlEntries' physEntries' origEntries (scanIdx + 1) →
      (ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map (BucketEntry.ctrlByte fxHash64))) ∗
        SwissBucketsBelowAt 16 rrEntryRep ctrl physEntries' ∗ Frame) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 21
        [.int .w64 tablePtr, .int .w64 FX_SEED64, .int .w64 itemsBv,
         .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv,
         .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl, .int .w64 0xff#64]) :
    ∀ (remDel : Nat) (ctrlEntries physEntries : List (BucketEntry (BitVec 64) (BitVec 64))),
      ctrlEntries.countP BucketEntry.isDeleted = remDel →
      RehashInPlaceInv fxHash64 k ctrlEntries physEntries origEntries scanIdx →
      ctrlEntries[scanIdx]?.getD .empty = .deleted →
      (ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte fxHash64))) ∗
        SwissBucketsBelowAt 16 rrEntryRep ctrl physEntries ∗ Frame) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 10
        [.int .w64 tablePtr, .int .w64 FX_SEED64, .int .w64 itemsBv,
         .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv,
         .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl, .int .w64 0xff#64,
         .int .w64 (swissBucketAddr 16 ctrl scanIdx),
         .int .w64 (ctrl - (BitVec.ofNat 64 scanIdx <<< 4))]
  | remDel, ctrlEntries, physEntries, hremDel, hinv, hdel_opt => by
    have hk2 : 2 ≤ k := hinv.1
    have hk30 : k ≤ 30 := hinv.2.1
    have hlc : ctrlEntries.length = 2 ^ k := hinv.2.2.1
    have hlp : physEntries.length = 2 ^ k := hinv.2.2.2.1
    have ⟨hb4, hb30⟩ := rr_pow2_bounds hk2 hk30
    have hdel_scan : ctrlEntries[scanIdx]'(by omega) = .deleted := by
      rw [List.getElem?_eq_getElem (by omega)] at hdel_opt; simpa using hdel_opt
    obtain ⟨key, val, hphys_kv⟩ := RehashInPlaceInv_phys_of_deleted hinv hscan hdel_scan
    let ctrlBs := mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte fxHash64))
    have hcb_len : ctrlBs.length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by simp [hlc]) (rr_pow2_ge4_cases hk2)
    let h1Pos := (fxHash64 key).toNat % 2 ^ k
    have hh1_lt : h1Pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hh1_bv :
        ((key * FX_SEED64 ^^^ (key * FX_SEED64) >>> 32) &&& BitVec.ofNat 64 (2 ^ k - 1)) =
          BitVec.ofNat 64 h1Pos := by
      have hcomm : key * FX_SEED64 ^^^ (key * FX_SEED64) >>> 32 = fxHash64 key := by
        rw [BitVec.xor_comm]; exact fxHash64_comm key
      rw [hcomm]
      apply BitVec.eq_of_toNat_eq
      rw [and_bucketMask_toNat _ (by omega : k ≤ 63), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : h1Pos < 2 ^ 64)]
    obtain ⟨tgtStep, _, htgt_lt, htgt_some, htgt_prev⟩ :=
      RehashInPlaceInv_first_special_group hinv (fxHash64 key)
    let tgtPos := probeGroupPos (fxHash64 key) (2 ^ k) tgtStep
    have htgtPos_lt : tgtPos < 2 ^ k := by dsimp only [tgtPos, probeGroupPos]; exact Nat.mod_lt _ (Nat.two_pow_pos k)
    let tgtM8 := groupSpecialMask fxHash64 ctrlEntries tgtPos
    have htgtM8_ne : tgtM8 ≠ 0#8 := by
      obtain ⟨l, hl, hbit⟩ := htgt_some
      intro hz
      have hget := congrArg (fun x : BitVec 8 => x.getLsbD l) hz
      unfold tgtM8 groupSpecialMask at hget
      rw [packMask8_getLsbD _ hl] at hget
      simp only [isSpecialTag, BitVec.getLsbD, BitVec.toNat_ofNat, Nat.zero_mod] at hbit hget
      rw [hbit] at hget; simp at hget
    -- Continuation from Block 12 with `(tgtM8, tgtPos)`
    have hblk12 :
        (ptsTo ctrl .full ctrlBs ∗ SwissBucketsBelowAt 16 rrEntryRep ctrl physEntries ∗ Frame) ⊢
        (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 12
          [.int .w64 tablePtr, .int .w64 FX_SEED64, .int .w64 itemsBv,
           .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv,
           .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl, .int .w64 0xff#64,
           .int .w64 (swissBucketAddr 16 ctrl scanIdx),
           .int .w64 (ctrl - (BitVec.ofNat 64 scanIdx <<< 4)),
           .int .w64 (key * FX_SEED64), .int .w64 (BitVec.ofNat 64 h1Pos),
           .int .w64 (expandByteMask tgtM8), .int .w64 (BitVec.ofNat 64 tgtPos)] := by
      obtain ⟨hlane_lt, hlane_bit, _⟩ := lowestSetBit8_spec htgtM8_ne
      let candIdx := (tgtPos + lowestSetBit8 tgtM8) % 2 ^ k
      have hcand_lt : candIdx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      ipm enter as [hctrl, [hbuck, hF]]
      ipm have [hbc, hbackc] consuming hctrl by ptsTo_slice_u8_ro ctrl ctrlBs candIdx (by omega)
      ipm exit
      prog_enter
      prog_pure_n 4
      rw [bvClz_bvRbit_expandByteMask_shr3 tgtM8]
      prog_pure_n 2
      rw [pos_add_lowest_and_mask hk30 htgtPos_lt]
      prog_steps_block
      ipm enter as [_, [[[hbuck, hF], hbc], hbackc]]
      ipm have hctrl from hyp hbackc with [hyp hbc]
      rw [mirrorCtrlBytes_getElem_primary hk2 hlc hcand_lt]
      have hsign_eq :
          ((((ctrlEntries[candIdx]'(by omega)).ctrlByte fxHash64).signExtend 32).zeroExtend 64 &&&
              2147483648#64 == 0#64) =
            !(ctrlEntries[candIdx]'(by omega)).isSpecial := by
        have hlsb := signExtend32_zeroExtend64_getLsbD_31 ((ctrlEntries[candIdx]'(by omega)).ctrlByte fxHash64)
        have h31 : ∀ w : BitVec 64, (w &&& 2147483648#64 == 0#64) = !w.getLsbD 31 := by
          have hmask31 : ∀ i : Fin 64, (2147483648#64 : BitVec 64).getLsbD i.val = decide (i.val = 31) := by
            decide
          intro w; cases hw : w.getLsbD 31 with
          | false =>
            rw [Bool.not_false, beq_iff_eq]
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmask31 ⟨i, hi⟩]
            by_cases h31 : i = 31
            · subst h31; rw [hw]; rfl
            · simp [h31]
          | true =>
            rw [Bool.not_true, beq_eq_false_iff_ne]; intro hz
            have h := congrArg (fun x : BitVec 64 => x.getLsbD 31) hz
            rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hw, hmask31 ⟨31, by decide⟩] at h
            simp at h
        rw [h31, hlsb]
        generalize ctrlEntries[candIdx]'(by omega) = e
        cases e <;> simp [BucketEntry.ctrlByte, BucketEntry.isSpecial, TAG_EMPTY, TAG_DELETED]
      rw [hsign_eq]
      have hswap_cont : ∀ (ctrlEntries' physEntries' : List (BucketEntry (BitVec 64) (BitVec 64))),
          RehashInPlaceInv fxHash64 k ctrlEntries' physEntries' origEntries scanIdx →
          ctrlEntries'[scanIdx]?.getD .empty = .deleted →
          ctrlEntries'.countP BucketEntry.isDeleted + 1 = ctrlEntries.countP BucketEntry.isDeleted →
          (ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map (BucketEntry.ctrlByte fxHash64))) ∗
            SwissBucketsBelowAt 16 rrEntryRep ctrl physEntries' ∗ Frame) ⊢
          (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 10
            [.int .w64 tablePtr, .int .w64 FX_SEED64, .int .w64 itemsBv,
             .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv,
             .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl, .int .w64 0xff#64,
             .int .w64 (swissBucketAddr 16 ctrl scanIdx),
             .int .w64 (ctrl - (BitVec.ofNat 64 scanIdx <<< 4))] := by
        intro c' p' hinv' hdel' hdec
        cases remDel with
        | zero => omega
        | succ remDel' =>
          exact rehash_inner_blk10_wp allocOps cfg ab post tablePtr ctrl fcBv itemsBv
            k scanIdx origEntries hscan hdone remDel' c' p' (by omega) hinv' hdel'
      cases hcspec : (ctrlEntries[candIdx]'(by omega)).isSpecial with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        ipm goal apply by rehash_blk13_wp allocOps cfg ab post (Frame := Frame)
          tablePtr ctrl fcBv itemsBv key val k scanIdx candIdx tgtStep ctrlEntries physEntries
          origEntries hinv hscan hcand_lt hdel_scan hphys_kv hcspec htgt_lt htgt_prev
          (Or.inr ⟨lowestSetBit8 tgtM8, hlane_lt, rfl⟩) hdone hswap_cont
        ipm frame [hctrl, hbuck, hF]
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        -- Must be `k = 2` (padding byte hit in group of width 8 over 4 buckets)
        have hk2_eq : k = 2 := by
          apply Classical.byContradiction; intro hne2
          have hge8 : 8 ≤ 2 ^ k := by
            rcases rr_pow2_ge4_cases hk2 with h4 | h8
            · exfalso; exact hne2 (pow2_inj h4)
            · exact h8
          have hbit' : (groupSpecialMask fxHash64 ctrlEntries tgtPos).getLsbD (lowestSetBit8 tgtM8) = true := hlane_bit
          rw [groupSpecialMask, packMask8_getLsbD _ hlane_lt,
              groupLaneByte_of_ge_eight (by simp [hlc]; omega)] at hbit'
          simp only [List.length_map, hlc, List.getElem_map] at hbit'
          have : (ctrlEntries[candIdx]'(by omega)).isSpecial = true := by
            cases hce : ctrlEntries[candIdx]'(by omega) with
            | empty | deleted => rfl
            | full k' v' => rw [hce] at hbit'; simp [BucketEntry.ctrlByte] at hbit'
          rw [this] at hcspec; exact Bool.noConfusion hcspec
        subst hk2_eq
        let m8_0 := groupSpecialMask fxHash64 ctrlEntries 0
        have hlen4 : ctrlEntries.length = 4 := hlc
        have hm8_0_ne : m8_0 ≠ 0#8 := by
          obtain ⟨idx0, hlt0, he0⟩ := RehashInPlaceInv_exists_empty hinv
          have hidx0_4 : idx0 < 4 := by omega
          intro hz
          have hget : (groupSpecialMask fxHash64 ctrlEntries 0).getLsbD idx0 = (0#8).getLsbD idx0 :=
            congrArg (fun x : BitVec 8 => x.getLsbD idx0) hz
          rw [groupSpecialMask, packMask8_getLsbD _ (by omega : idx0 < 8),
              groupLaneByte_of_four_bucket (by simp [hlen4]) (by omega)] at hget
          simp only [Nat.zero_add, Nat.mod_eq_of_lt hidx0_4, List.getElem_map] at hget
          rw [he0] at hget
          simp [BucketEntry.ctrlByte, TAG_EMPTY] at hget
        have hfb_lt : lowestSetBit8 m8_0 < 4 := by
          obtain ⟨_, _, hmin⟩ := lowestSetBit8_spec hm8_0_ne
          obtain ⟨idx0, hlt0, he0⟩ := RehashInPlaceInv_exists_empty hinv
          have hidx0_4 : idx0 < 4 := by omega
          have h0 : m8_0.getLsbD idx0 = true := by
            change (groupSpecialMask fxHash64 ctrlEntries 0).getLsbD idx0 = true
            rw [groupSpecialMask, packMask8_getLsbD _ (by omega : idx0 < 8),
                groupLaneByte_of_four_bucket (by simp [hlen4]) (by omega)]
            simp only [Nat.zero_add, Nat.mod_eq_of_lt hidx0_4, List.getElem_map]
            rw [he0]; simp [BucketEntry.ctrlByte, TAG_EMPTY]
          apply Classical.byContradiction; intro hge4
          have h1 := hmin idx0 (by omega)
          rw [h0] at h1; exact Bool.noConfusion h1
        have hfb_spec : (ctrlEntries[lowestSetBit8 m8_0]'(by omega)).isSpecial = true := by
          obtain ⟨hlt8, hbit, _⟩ := lowestSetBit8_spec hm8_0_ne
          have hbit' : (groupSpecialMask fxHash64 ctrlEntries 0).getLsbD (lowestSetBit8 m8_0) = true := hbit
          rw [groupSpecialMask, packMask8_getLsbD _ hlt8,
              groupLaneByte_of_four_bucket (by simp [hlen4]) (by omega)] at hbit'
          simp only [Nat.zero_add, Nat.mod_eq_of_lt hfb_lt, List.getElem_map] at hbit'
          cases hce : ctrlEntries[lowestSetBit8 m8_0]'(by omega) with
          | empty | deleted => rfl
          | full k' v' => rw [hce] at hbit'; simp [BucketEntry.ctrlByte] at hbit'
        ipm have [hgrp0, hback0] consuming hctrl by
          ptsTo_slice_u64_ro ctrl ctrlBs 0 (by rw [hcb_len]; omega)
        rw [BitVec.add_zero]
        ipm exit
        prog_steps_block
        ipm enter as [_, [[[hbuck, hF], hgrp0], hback0]]
        ipm have hctrl from hyp hback0 with [hyp hgrp0]
        rw [cmlt_mirror_eq (k := 2) (by decide) hlc (by decide : 0 < 2 ^ 2),
            bvClz_bvRbit_expandByteMask_shr3 m8_0]
        ipm goal apply by rehash_blk13_wp allocOps cfg ab post (Frame := Frame)
          tablePtr ctrl fcBv itemsBv key val 2 scanIdx (lowestSetBit8 m8_0) tgtStep ctrlEntries
          physEntries origEntries hinv hscan hfb_lt hdel_scan hphys_kv hfb_spec htgt_lt htgt_prev
          (Or.inl rfl) hdone hswap_cont
        ipm frame [hctrl, hbuck, hF]
    -- Now step Block 10: load key, compute h1Pos, load group at h1Pos, dispatch B11 vs B16
    ipm enter as [hctrl, [hbuck, hF]]
    ipm have [hslot, hhole] consuming hbuck by
      swissBucketsBelowAt_focus 16 rrEntryRep ctrl physEntries (idx := scanIdx) (by omega)
    rw [hphys_kv, SwissBucketAt_full]
    ipm have [hsk, hsv] consuming hslot by rrEntryRep_to_ptsToU64_pair _ key val
    ipm have [hgrp, hbackg] consuming hctrl by ptsTo_slice_u64_ro ctrl ctrlBs h1Pos (by rw [hcb_len]; omega)
    ipm exit
    prog_enter
    prog_pure_n 2
    have hslot_sub16 :
        ctrl - (BitVec.ofNat 64 scanIdx <<< 4) + 18446744073709551600#64 =
          swissBucketAddr 16 ctrl scanIdx := by
      rw [← rr_slot_addr_sub ctrl (by omega : scanIdx < 2 ^ 30)]; bv_omega
    rw [hslot_sub16]
    prog_load
    prog_pure_n 7
    rw [hh1_bv]
    prog_steps_block
    ipm enter as [_, [[[[[hF, hhole], hsk], hsv], hgrp], hbackg]]
    ipm have hctrl from hyp hbackg with [hyp hgrp]
    ipm have hslot consuming [hsk, hsv] by rrEntryRep_of_ptsToU64_pair _ key val
    have hbuck_restore :
        (SwissBucketAt 16 rrEntryRep (swissBucketAddr 16 ctrl scanIdx) (.full key val) ∗
          SwissBucketsHoleAt 16 rrEntryRep ctrl physEntries scanIdx) ⊢
          SwissBucketsBelowAt 16 rrEntryRep ctrl physEntries := by
      have h := swissBucketsBelowAt_unfocus 16 rrEntryRep ctrl physEntries (idx := scanIdx) (by omega)
        (physEntries[scanIdx]'(by omega))
      rw [List.set_getElem_self, hphys_kv] at h
      exact h
    ipm have hbuck consuming [hslot, hhole] by hbuck_restore
    rw [cmlt_mirror_eq hk2 hlc hh1_lt]
    cases htgt0 : tgtStep with
    | zero =>
      have hpos0 : tgtPos = h1Pos := by
        dsimp only [tgtPos, h1Pos]; rw [htgt0, probeGroupPos_zero]
      have hm8_0_ne : groupSpecialMask fxHash64 ctrlEntries h1Pos ≠ 0#8 := by
        rwa [← hpos0]
      have hexp_ne : (expandByteMask (groupSpecialMask fxHash64 ctrlEntries h1Pos) == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro hz
        exact hm8_0_ne ((expandByteMask_eq_zero_iff _).mp hz)
      simp only [hexp_ne, Bool.false_eq_true, ↓reduceIte]
      ipm exit
      prog_steps_block
      ipm enter as [_, [[hF, hctrl], hbuck]]
      have hblk12' := hblk12
      dsimp only [tgtM8] at hblk12'
      rw [hpos0] at hblk12'
      ipm goal apply by hblk12'
      ipm frame [hctrl, hbuck, hF]
    | succ tgtStep' =>
      have hm8_0_eq : groupSpecialMask fxHash64 ctrlEntries h1Pos = 0#8 := by
        apply BitVec.eq_of_getLsbD_eq; intro l hl
        unfold groupSpecialMask
        rw [packMask8_getLsbD _ hl, BitVec.getLsbD_zero]
        have hf := htgt_prev 0 l (by omega) hl
        rw [probeGroupPos_zero] at hf
        simpa [isSpecialTag] using hf
      have hexp0 : (expandByteMask (groupSpecialMask fxHash64 ctrlEntries h1Pos) == 0#64) = true := by
        rw [hm8_0_eq]; rfl
      simp only [hexp0, ↓reduceIte]
      ipm exit
      prog_steps_block
      have hpos0_eq : h1Pos = probeGroupPos (fxHash64 key) (2 ^ k) 0 := by
        dsimp only [h1Pos]; rw [probeGroupPos_zero]
      -- Rewrite only arg 13 (`pos`), keeping arg 12 as `h1Pos` so the kernel never
      -- checks `probeGroupPos (fxHash64 key) (2 ^ k) 0 =?= (fxHash64 key).toNat % 2 ^ k`
      -- definitionally (which unfolds `fxHash64`/`FX_SEED64` in `reduce_nat`).
      rw (occs := .pos [2]) [hpos0_eq]
      ipm enter as [_, [[hF, hctrl], hbuck]]
      ipm goal apply by rehash_probe_loop_wp (Frame := SwissBucketsBelowAt 16 rrEntryRep ctrl physEntries ∗ Frame)
        allocOps cfg ab post tablePtr ctrl fcBv itemsBv
        (swissBucketAddr 16 ctrl scanIdx) (ctrl - (BitVec.ofNat 64 scanIdx <<< 4)) key
        k scanIdx tgtStep ctrlEntries hk2 hk30 hlc htgt_lt htgt_some htgt_prev
        tgtStep' 0 (by omega)
      ipm frame [hctrl, hbuck, hF]
      ipm intro [hctrl', [hbuck', hF']]
      ipm goal apply by hblk12
      ipm frame [hctrl', hbuck', hF']

private theorem rehash_outer_loop_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : RawTableAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    {Frame : SepProp}
    (tablePtr ctrl fcBv itemsBv glOld : BitVec 64) (k : Nat)
    (origEntries : List (BucketEntry (BitVec 64) (BitVec 64))) :
    ∀ (remScan scanIdx : Nat)
      (ctrlEntries physEntries : List (BucketEntry (BitVec 64) (BitVec 64))),
      1 ≤ remScan →
      scanIdx + remScan = 2 ^ k →
      RehashInPlaceInv fxHash64 k ctrlEntries physEntries origEntries scanIdx →
      (ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte fxHash64))) ∗
        SwissBucketsBelowAt 16 rrEntryRep ctrl physEntries ∗
        ptsToU64 (tablePtr + 16#64) .full glOld ∗ Frame ∗
        (∀ₛ (ctrlEntriesF physEntriesF : List (BucketEntry (BitVec 64) (BitVec 64))),
          ⌜RehashInPlaceInv fxHash64 k ctrlEntriesF physEntriesF origEntries (2 ^ k)⌝ -∗
          ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntriesF.map (BucketEntry.ctrlByte fxHash64))) -∗
          SwissBucketsBelowAt 16 rrEntryRep ctrl physEntriesF -∗
          ptsToU64 (tablePtr + 16#64) .full (fcBv - itemsBv) -∗
          Frame -∗
          post [.int .w64 0xffffffffffffffff#64])) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 22
        [.int .w64 tablePtr, .int .w64 FX_SEED64, .int .w64 itemsBv,
         .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv,
         .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl, .int .w64 0xff#64]
  | 0, _, _, _, hrem1, _, _ => by omega
  | remScan' + 1, scanIdx, ctrlEntries, physEntries, _, hsum, hinv => by
    have hk2 : 2 ≤ k := hinv.1
    have hk30 : k ≤ 30 := hinv.2.1
    have hlc : ctrlEntries.length = 2 ^ k := hinv.2.2.1
    have ⟨hb4, hb30⟩ := rr_pow2_bounds hk2 hk30
    have hscan : scanIdx < 2 ^ k := by omega
    let ctrlBs := mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte fxHash64))
    have hcb_len : ctrlBs.length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by simp [hlc]) (rr_pow2_ge4_cases hk2)
    -- Continuation from Block 21 after finishing `scanIdx`
    have hblk21 :
        ∀ (ctrlEntries' physEntries' : List (BucketEntry (BitVec 64) (BitVec 64))),
          RehashInPlaceInv fxHash64 k ctrlEntries' physEntries' origEntries (scanIdx + 1) →
          (ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map (BucketEntry.ctrlByte fxHash64))) ∗
            SwissBucketsBelowAt 16 rrEntryRep ctrl physEntries' ∗
            (ptsToU64 (tablePtr + 16#64) .full glOld ∗ Frame ∗
              (∀ₛ (ctrlEntriesF physEntriesF : List (BucketEntry (BitVec 64) (BitVec 64))),
                ⌜RehashInPlaceInv fxHash64 k ctrlEntriesF physEntriesF origEntries (2 ^ k)⌝ -∗
                ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntriesF.map (BucketEntry.ctrlByte fxHash64))) -∗
                SwissBucketsBelowAt 16 rrEntryRep ctrl physEntriesF -∗
                ptsToU64 (tablePtr + 16#64) .full (fcBv - itemsBv) -∗
                Frame -∗
                post [.int .w64 0xffffffffffffffff#64]))) ⊢
          (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 21
            [.int .w64 tablePtr, .int .w64 FX_SEED64, .int .w64 itemsBv,
             .int .w64 (BitVec.ofNat 64 scanIdx), .int .w64 fcBv,
             .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 ctrl, .int .w64 0xff#64] := by
      intro c' p' hinv'
      prog_steps_block
      cases remScan' with
      | zero =>
        have hlast : scanIdx = 2 ^ k - 1 := by omega
        rw [hlast, beq_self_eq_true, ite_eq_left rfl]
        ipm enter as [hc', [hp', [hgl, [hF, hcont]]]]
        ipm exit
        prog_steps_block
        refine rr_block26_exit allocOps cfg ab post _ ?_
        ipm enter as [hgl', _, [[[hc', hp'], hF], hcont]]
        rw [show scanIdx + 1 = 2 ^ k by omega] at hinv'
        ipm have hres from hyp hcont with [val c', val p', proof hinv', hyp hc', hyp hp', hyp hgl', hyp hF]
        ipm goal exact hres
      | succ remScan'' =>
        have hne_last : (BitVec.ofNat 64 scanIdx == BitVec.ofNat 64 (2 ^ k - 1)) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have h := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
          omega
        simp only [hne_last, Bool.false_eq_true, ↓reduceIte]
        have hadd1 : BitVec.ofNat 64 scanIdx + 1#64 = BitVec.ofNat 64 (scanIdx + 1) := by
          rw [BitVec.ofNat_add]
        rw [hadd1]
        exact rehash_outer_loop_wp (Frame := Frame) allocOps cfg ab post
          tablePtr ctrl fcBv itemsBv glOld k origEntries (remScan'' + 1) (scanIdx + 1) c' p'
          (by omega) (by omega) hinv'
    -- Step Block 22: load byte at `ctrl + scanIdx`, compare with `TAG_DELETED` (`128`)
    ipm enter as [hctrl, [hbuck, [hgl, [hF, hcont]]]]
    ipm have [hb, hback] consuming hctrl by ptsTo_slice_u8_ro ctrl ctrlBs scanIdx (by omega)
    ipm exit
    prog_steps_block
    ipm enter as [_, [[[[[hbuck, hgl], hF], hcont], hb], hback]]
    ipm have hctrl from hyp hback with [hyp hb]
    rw [mirrorCtrlBytes_getElem_primary hk2 hlc hscan]
    cases hce : ctrlEntries[scanIdx]'(by omega) with
    | deleted =>
      have hne_del : (((BucketEntry.deleted : BucketEntry (BitVec 64) (BitVec 64)).ctrlByte fxHash64).zeroExtend 32 != 128#32) = false := by decide
      simp only [hne_del, Bool.false_eq_true, ↓reduceIte]
      ipm exit
      prog_steps_block
      rw [rr_slot_addr_not ctrl (by omega : scanIdx < 2 ^ 30)]
      ipm enter as [_, [[[[hbuck, hgl], hF], hcont], hctrl]]
      have hdel_opt : ctrlEntries[scanIdx]?.getD .empty = .deleted := by
        rw [List.getElem?_eq_getElem (by omega), hce]; rfl
      ipm goal apply by rehash_inner_blk10_wp
        (Frame := ptsToU64 (tablePtr + 16#64) .full glOld ∗ Frame ∗
          (∀ₛ (ctrlEntriesF physEntriesF : List (BucketEntry (BitVec 64) (BitVec 64))),
            ⌜RehashInPlaceInv fxHash64 k ctrlEntriesF physEntriesF origEntries (2 ^ k)⌝ -∗
            ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntriesF.map (BucketEntry.ctrlByte fxHash64))) -∗
            SwissBucketsBelowAt 16 rrEntryRep ctrl physEntriesF -∗
            ptsToU64 (tablePtr + 16#64) .full (fcBv - itemsBv) -∗
            Frame -∗
            post [.int .w64 0xffffffffffffffff#64]))
        allocOps cfg ab post tablePtr ctrl fcBv itemsBv k scanIdx origEntries hscan
        hblk21 (ctrlEntries.countP BucketEntry.isDeleted) ctrlEntries physEntries rfl hinv hdel_opt
      ipm frame [hctrl, hbuck, hgl, hF, hcont]
    | empty =>
      have hne_del : (((BucketEntry.empty : BucketEntry (BitVec 64) (BitVec 64)).ctrlByte fxHash64).zeroExtend 32 != 128#32) = true := by decide
      simp only [hne_del, ↓reduceIte]
      have hinv' := RehashInPlaceInv_step_skip hinv hscan (by rw [hce]; simp)
      ipm goal apply by hblk21 ctrlEntries physEntries hinv'
      ipm frame [hctrl, hbuck, hgl, hF, hcont]
    | full key val =>
      have hne_del : (((BucketEntry.full key val).ctrlByte fxHash64).zeroExtend 32 != 128#32) = true := by
        simp only [BucketEntry.ctrlByte, bne_iff_ne]
        intro heq
        have h := congrArg (fun x : BitVec 32 => x.getLsbD 7) heq
        simp at h
      simp only [hne_del, ↓reduceIte]
      have hinv' := RehashInPlaceInv_step_skip hinv hscan (by rw [hce]; simp)
      ipm goal apply by hblk21 ctrlEntries physEntries hinv'
      ipm frame [hctrl, hbuck, hgl, hF, hcont]

/-! ## 6. Public Entry for `rehash_in_place` Branch (Block 4 → Return) -/

/-- Proves the complete `rehash_in_place` branch starting at Block 4 for any non-empty
    `RawTableAt 16 rrEntryRep fxHash64` with `st.items + additional ≤ fullCapacity st.buckets / 2`. -/
theorem rehash_in_place_branch_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement} (allocOps : RawTableAllocOps B onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (tablePtr additional : BitVec 64) (h : RawTableHdr)
    (st : SwissTableState (BitVec 64) (BitVec 64)) (b : B) (k0 : Nat)
    (hk0_2 : 2 ≤ k0) (hk0_30 : k0 ≤ 30) (hlen0 : st.entries.length = 2 ^ k0)
    (htbl_ne : tablePtr ≠ 0#64) (htbl_al : tablePtr.toNat % 8 = 0)
    (htbl_bnd : tablePtr.toNat + 32 ≤ 2 ^ 64)
    (hit_eq : h.items.toNat = st.items)
    (hinv_old : st.Inv fxHash64)
    (hfit : st.items + additional.toNat ≤ fullCapacity (2 ^ k0) / 2)
    (hpost :
      (∃ₛ st' : SwissTableState (BitVec 64) (BitVec 64),
        ⌜st'.entries ≠ [] ∧ additional.toNat ≤ st'.growthLeft ∧
          st'.entries.countP BucketEntry.isDeleted = 0 ∧ st'.items = st.items ∧
          st'.growthLeft = bucketToGrowthLeft st'.buckets - st.items ∧
          (∀ k : BitVec 64, lookupKey k st'.entries = lookupKey k st.entries) ∧
          (∀ (k v : BitVec 64),
            (∃ i : Nat, st'.entries[i]? = some (.full k v)) ↔
              (∃ i : Nat, st.entries[i]? = some (.full k v)))⌝ ∗
        RawTableAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block tablePtr st' ∗
        allocOps.Pool b) ⊢
      post [.int .w64 0xffffffffffffffff#64]) :
    (rawTableHdrOwn tablePtr .full h ∗
      RawTableBackingAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block h st.entries ∗
      allocOps.Pool b) ⊢
    (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 4
      [.int .w64 tablePtr, .int .w64 (BitVec.ofNat 64 st.items),
       .int .w64 (BitVec.ofNat 64 (2 ^ k0) >>> 3),
       .int .w64 (BitVec.ofNat 64 (fullCapacity (2 ^ k0))),
       .int .w64 (BitVec.ofNat 64 (2 ^ k0 - 1)),
       .int .w64 (BitVec.ofNat 64 (2 ^ k0))] := by
  have ⟨hb4, hb30⟩ := rr_pow2_bounds hk0_2 hk0_30
  have hne_ent : st.entries ≠ [] := fun hn => by rw [hn] at hlen0; simp at hlen0; omega
  have hisEmpty : st.entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne_ent
  obtain ⟨k0', hk0'_2, hk0'_30, hlen0', hitems_cnt, hrip0⟩ :=
    RehashInPlaceInv_of_tableInv hinv_old hne_ent
  have hk_eq : k0' = k0 := pow2_inj (hlen0'.symm.trans hlen0)
  rw [hk_eq] at hrip0
  have hfc_le : fullCapacity (2 ^ k0) ≤ 2 ^ k0 := rr_fullCapacity_le (2 ^ k0)
  have hdisp := dispatch_rehash_in_place_arith hk0_2 hk0_30 hfit
  have hitems_le_fc : st.items ≤ fullCapacity (2 ^ k0) := by omega
  let initCtrlEntries := st.entries.map rehashInitEntry
  have hinit_mir_eq :
      mirrorCtrlBytes (2 ^ k0) (initCtrlEntries.map (BucketEntry.ctrlByte fxHash64)) =
        mirrorCtrlBytes (2 ^ k0) ((st.entries.map (BucketEntry.ctrlByte fxHash64)).map rehashCtrlByte) := by
    dsimp only [initCtrlEntries]; rw [map_ctrlByte_rehashInitEntry]
  have hback_unfold :
      RawTableBackingAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block h st.entries =
        (⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k0 - 1) ∧
            allocOps.ValidAlloc (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (tableAllocBytes 16 8 (2 ^ k0)) ∧
            h.ctrl = h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0) + BitVec.ofNat 64 (16 * 2 ^ k0)⌝ ∗
          allocOps.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (tableAllocBytes 16 8 (2 ^ k0)) ∗
          SwissBucketsBelowAt 16 rrEntryRep h.ctrl st.entries ∗
          ptsTo h.ctrl .full (mirrorCtrlBytes (2 ^ k0) (st.entries.map (BucketEntry.ctrlByte fxHash64)))) := by
    simp only [RawTableBackingAt, hisEmpty, Bool.false_eq_true, ↓reduceIte, hlen0]
  ipm enter as [hhdr, [hback, hpool]]
  ipm have [pure hbp, [hblk, [hbuck, hctrl]]] consuming hback by Entails.of_eq hback_unfold
  rcases hbp with ⟨hmask_eq, hva, hctrl_eq⟩
  obtain ⟨_, _, _, _, hctrl_lt63⟩ := rawTableBackingAt_nonempty_geom allocOps.validAlloc_basic hva
  have hcb_orig_len :
      (mirrorCtrlBytes (2 ^ k0) (st.entries.map (BucketEntry.ctrlByte fxHash64))).length = 2 ^ k0 + 8 :=
    mirrorCtrlBytes_length (by simp [hlen0]) (rr_pow2_ge4_cases hk0_2)
  have hne0 : (BitVec.ofNat 64 (2 ^ k0) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro hz
    have h := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    change 2 ^ k0 = 0 at h; omega
  ipm have [hh0, [hh1, [hh2, hh3]]] consuming hhdr by Entails.rfl
  ipm exit
  prog_steps_block
  simp only [hne0, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  ipm enter as [_, [[[[[[[hpool, hblk], hbuck], hctrl], hh0], hh1], hh2], hh3]]
  -- Shared continuation from Block 9 (all control bytes converted & mirrored)
  have hblk9 :
      (ptsTo h.ctrl .full (mirrorCtrlBytes (2 ^ k0) (initCtrlEntries.map (BucketEntry.ctrlByte fxHash64))) ∗
        SwissBucketsBelowAt 16 rrEntryRep h.ctrl st.entries ∗
        ptsToU64 (tablePtr + 16#64) .full h.growthLeft ∗
        (ptsToU64 tablePtr .full h.ctrl ∗ ptsToU64 (tablePtr + 8#64) .full h.bucketMask ∗
          ptsToU64 (tablePtr + 24#64) .full h.items ∗
          allocOps.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (tableAllocBytes 16 8 (2 ^ k0)) ∗
          allocOps.Pool b)) ⊢
      (rrCtx onExit allocOps plCanon cfg ab post).wpBlk 9
        [.int .w64 tablePtr, .int .w64 (BitVec.ofNat 64 st.items),
         .int .w64 (BitVec.ofNat 64 (fullCapacity (2 ^ k0))),
         .int .w64 (BitVec.ofNat 64 (2 ^ k0 - 1)), .int .w64 h.ctrl] := by
    prog_steps_block
    have hseed : (5871781006564002453#64 : BitVec 64) = FX_SEED64 := rfl
    rw [hseed]
    ipm enter as [hctrl9, [hbuck9, [hgl9, [hh0', [hh1', [hh3', [hblk9, hpool9]]]]]]]
    ipm goal apply by rehash_outer_loop_wp
      (Frame := ptsToU64 tablePtr .full h.ctrl ∗ ptsToU64 (tablePtr + 8#64) .full h.bucketMask ∗
        ptsToU64 (tablePtr + 24#64) .full h.items ∗
        allocOps.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (tableAllocBytes 16 8 (2 ^ k0)) ∗
        allocOps.Pool b)
      allocOps cfg ab post tablePtr h.ctrl
      (BitVec.ofNat 64 (fullCapacity (2 ^ k0))) (BitVec.ofNat 64 st.items) h.growthLeft
      k0 st.entries (2 ^ k0) 0 initCtrlEntries st.entries (by omega) (by omega) hrip0
    ipm frame [hctrl9, hbuck9, hgl9, hh0', hh1', hh3', hblk9, hpool9]
    ipm intro ctrlEntriesF, physEntriesF, pure hinvF, hctrlF, hbuckF, hglF,
      [hh0'', [hh1'', [hh3'', [hblk'', hpool'']]]]
    obtain ⟨hdel0, hpoint, hswissF, hkvF⟩ := RehashInPlaceInv_finish hinvF
    have hlkF := RehashInPlaceInv_finish_lookupKey hinvF
    have hlcF : ctrlEntriesF.length = 2 ^ k0 := hinvF.2.2.1
    have hlpF : physEntriesF.length = 2 ^ k0 := hinvF.2.2.2.1
    have hneF : ctrlEntriesF ≠ [] := fun hn => by rw [hn] at hlcF; simp at hlcF; omega
    have hisEmptyF : ctrlEntriesF.isEmpty = false := List.isEmpty_eq_false_iff.mpr hneF
    have hfc_sub :
        BitVec.ofNat 64 (fullCapacity (2 ^ k0)) - BitVec.ofNat 64 st.items =
          BitVec.ofNat 64 (fullCapacity (2 ^ k0) - st.items) := by
      apply BitVec.eq_of_toNat_eq
      have hle : BitVec.ofNat 64 st.items ≤ BitVec.ofNat 64 (fullCapacity (2 ^ k0)) := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hfc_sub]
    let st' : SwissTableState (BitVec 64) (BitVec 64) :=
      { entries := ctrlEntriesF
        growthLeft := bucketToGrowthLeft (2 ^ k0) - st.items
        items := st.items }
    let h1 : RawTableHdr :=
      { ctrl := h.ctrl
        bucketMask := h.bucketMask
        growthLeft := BitVec.ofNat 64 (fullCapacity (2 ^ k0) - st.items)
        items := h.items }
    have hgl1_nat : h1.growthLeft.toNat = st'.growthLeft := by
      dsimp only [h1, st', fullCapacity]
      have hfc_lt64 : bucketToGrowthLeft (2 ^ k0) - st.items < 2 ^ 64 := by
        change fullCapacity (2 ^ k0) - st.items < 2 ^ 64; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfc_lt64]
    ipm have hbuckF' consuming hbuckF by
      swissBucketsBelowAt_congr_finish 16 rrEntryRep h.ctrl (by omega) hpoint
    have hpack_rt :
        (ptsToU64 tablePtr .full h.ctrl ∗ ptsToU64 (tablePtr + 8#64) .full h.bucketMask ∗
          ptsToU64 (tablePtr + 16#64) .full (BitVec.ofNat 64 (fullCapacity (2 ^ k0) - st.items)) ∗
          ptsToU64 (tablePtr + 24#64) .full h.items ∗
          allocOps.Block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k0)) (tableAllocBytes 16 8 (2 ^ k0)) ∗
          SwissBucketsBelowAt 16 rrEntryRep h.ctrl ctrlEntriesF ∗
          ptsTo h.ctrl .full (mirrorCtrlBytes (2 ^ k0) (ctrlEntriesF.map (BucketEntry.ctrlByte fxHash64)))) ⊢
        RawTableAt 16 rrEntryRep fxHash64 allocOps.ValidAlloc allocOps.Block tablePtr st' := by
      refine Entails.trans ?_ (sepExists_intro _ h1)
      refine pure_sepConj_intro_left ⟨htbl_ne, htbl_al, htbl_bnd, hgl1_nat, hit_eq, by
          dsimp only [st']; rwa [hitems_cnt]⟩ ?_
      simp only [rawTableHdrOwn, RawTableBackingAt, st', hisEmptyF, Bool.false_eq_true,
        ↓reduceIte, hlcF, h1]
      refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hmask_eq, hva, hctrl_eq⟩ Entails.rfl))
      sep_perm
    ipm goal apply by hpost
    ipm goal exists st'
    ipm goal split
    · exact ⟨hneF, by dsimp only [st']; exact hdisp.2.2, hdel0, rfl,
        by simp [st', SwissTableState.buckets, hlcF], hlkF, hkvF⟩
    · ipm goal split left [hh0'', hh1'', hglF, hh3'', hblk'', hbuckF', hctrlF]
      · ipm goal apply by hpack_rt
        ipm frame [hh0'', hh1'', hglF, hh3'', hblk'', hbuckF', hctrlF]
      · ipm goal exact hpool''
  -- Dispatch `k0 = 2` (`memmove`) vs `k0 ≥ 3` (8-byte mirror copy)
  let origBs := mirrorCtrlBytes (2 ^ k0) (st.entries.map (BucketEntry.ctrlByte fxHash64))
  have horig_len : origBs.length = 2 ^ k0 + 8 := hcb_orig_len
  rcases rr_pow2_ge4_cases hk0_2 with h4 | h8
  · have hk2_eq : k0 = 2 := pow2_inj h4
    subst hk2_eq
    have hcnt4 :
        (if (BitVec.ofNat 64 (2 ^ 2) &&& 7#64 == 0#64) = true
         then BitVec.ofNat 64 (2 ^ 2) >>> 3
         else (BitVec.ofNat 64 (2 ^ 2) >>> 3) + 1#64) = BitVec.ofNat 64 1 := by decide
    rw [hcnt4]
    have hconv4 := rehash_convert_loop_wp (plCanon := plCanon) allocOps cfg ab post tablePtr h.ctrl
      (BitVec.ofNat 64 (2 ^ 2)) (BitVec.ofNat 64 (2 ^ 2 - 1))
      (BitVec.ofNat 64 (fullCapacity (2 ^ 2))) (BitVec.ofNat 64 st.items)
      origBs 1 0 origBs (by decide) (by rw [horig_len]; omega) (by rw [horig_len]; omega) (by simp)
    rw [BitVec.add_zero] at hconv4
    ipm goal apply by hconv4
    ipm frame [hctrl]
    ipm intro hctrl1
    ipm exit
    prog_steps_block
    prog_steps_block
    let step1 := (origBs.take 8).map rehashCtrlByte ++ origBs.drop 8
    have hstep1_len : step1.length = 12 := by
      dsimp only [step1]; rw [List.length_append, List.length_map, List.length_take, List.length_drop]; omega
    have hsp1 : step1 = step1.take 8 ++ step1.drop 8 := (List.take_append_drop 8 step1).symm
    have hsp2 : step1.take 8 = step1.take 4 ++ (step1.take 8).drop 4 := by
      have h := (List.take_append_drop 4 (step1.take 8)).symm; rwa [List.take_take] at h
    have hpts_split :
        ptsTo h.ctrl .full step1 =
          (ptsTo h.ctrl .full (step1.take 4) ∗
           ptsTo (h.ctrl + 4#64) .full ((step1.take 8).drop 4) ∗
           ptsTo (h.ctrl + 8#64) .full (step1.drop 8)) := by
      conv => lhs; rw [hsp1]
      rw [ptsTo_append (by simp [hstep1_len]), show (step1.take 8).length = 8 by simp [hstep1_len]]
      conv => lhs; arg 1; rw [hsp2]
      rw [ptsTo_append (by simp [hstep1_len]), show (step1.take 4).length = 4 by simp [hstep1_len],
          sepConj_assoc]
    ipm enter as [_, [[[[[[[hpool, hblk], hbuck], hh0], hh1], hh2], hh3], hctrl1]]
    ipm have [hsrc4, [hmid4, hdst4]] consuming hctrl1 by Entails.of_eq hpts_split
    ipm exit
    prog_ext_call! (rrExt_memmove allocOps (step1.drop 8) (step1.take 4)) => _
    · simp only [CallSpec.a64, List.map]
      exact ⟨by simp [hstep1_len], by simp [hstep1_len],
        by rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
               Nat.mod_eq_of_lt (by omega)]; change h.ctrl.toNat + 8 + 4 ≤ 2 ^ 64; omega,
        by change h.ctrl.toNat + 4 ≤ 2 ^ 64; omega⟩
    prog_steps_block
    simp only [CallSpec.a64, List.map]
    ipm enter as [[hdst4', hsrc4'], [_, [[[[[[[hpool, hblk], hbuck], hh0], hh1], hh2], hh3], hmid4]]]
    have hpts_join :
        (ptsTo h.ctrl .full (step1.take 4) ∗
         ptsTo (h.ctrl + 4#64) .full ((step1.take 8).drop 4) ∗
         ptsTo (h.ctrl + 8#64) .full (step1.take 4)) =
          ptsTo h.ctrl .full (step1.take 8 ++ step1.take 4) := by
      rw [ptsTo_append (by simp [hstep1_len]), show (step1.take 8).length = 8 by simp [hstep1_len]]
      conv => rhs; arg 1; rw [hsp2]
      rw [ptsTo_append (by simp [hstep1_len]), show (step1.take 4).length = 4 by simp [hstep1_len],
          sepConj_assoc]
    ipm have hctrl_fin consuming [hsrc4', hmid4, hdst4'] by Entails.of_eq hpts_join
    have hmir4 := mirrorCtrlBytes_four_rehash (primary := st.entries.map (BucketEntry.ctrlByte fxHash64))
      (by simp [hlen0])
    rw [show step1.take 8 ++ step1.take 4 =
        mirrorCtrlBytes (2 ^ 2) (initCtrlEntries.map (BucketEntry.ctrlByte fxHash64)) from
        hmir4.trans hinit_mir_eq.symm]
    ipm goal apply by hblk9
    ipm frame [hctrl_fin, hbuck, hh2, hh0, hh1, hh3, hblk, hpool]
  · have hk3 : 3 ≤ k0 := by
      by_cases hlt : k0 < 3
      · have : k0 = 2 := by omega
        subst this; omega
      · omega
    have hdiv8 : 8 * (2 ^ k0 / 8) = 2 ^ k0 := by
      obtain ⟨d, rfl⟩ : ∃ d, k0 = d + 3 := ⟨k0 - 3, by omega⟩
      rw [Nat.pow_add, Nat.mul_div_cancel _ (by decide : 0 < 8), Nat.mul_comm]
    have hand0 : (BitVec.ofNat 64 (2 ^ k0) &&& 7#64 == 0#64) = true := by
      rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change (2 ^ k0 &&& 7) = 0
      rw [← hdiv8, Nat.and_two_pow_sub_one_eq_mod _ 3]; omega
    have hshr3 : BitVec.ofNat 64 (2 ^ k0) >>> 3 = BitVec.ofNat 64 (2 ^ k0 / 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
    rw [hand0, ite_eq_left rfl, hshr3]
    have hconv8 := rehash_convert_loop_wp (plCanon := plCanon) allocOps cfg ab post tablePtr h.ctrl
      (BitVec.ofNat 64 (2 ^ k0)) (BitVec.ofNat 64 (2 ^ k0 - 1))
      (BitVec.ofNat 64 (fullCapacity (2 ^ k0))) (BitVec.ofNat 64 st.items)
      origBs (2 ^ k0 / 8) 0 origBs (by omega) (by rw [horig_len]; omega) (by rw [horig_len]; omega) (by simp)
    rw [BitVec.add_zero] at hconv8
    ipm goal apply by hconv8
    ipm frame [hctrl]
    ipm intro hctrl1
    ipm exit
    prog_steps_block
    have hult_f : BitVec.ult (BitVec.ofNat 64 (2 ^ k0)) 8#64 = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
      change ¬ (2 ^ k0 % 2 ^ 64 < 8); omega
    simp only [hult_f, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.zero_add, hdiv8]
    let prim := st.entries.map (BucketEntry.ctrlByte fxHash64)
    have hprim_len : prim.length = 2 ^ k0 := by simp [prim, hlen0]
    have hne4 : 2 ^ k0 ≠ 4 := by omega
    have htake_orig : origBs.take (2 ^ k0) = prim := by
      dsimp only [origBs, mirrorCtrlBytes]; simp only [hne4, ↓reduceIte]
      have ht := List.take_append_length (l₁ := prim) (l₂ := prim.take 8); rwa [hprim_len] at ht
    have hdrop_orig : origBs.drop (2 ^ k0) = prim.take 8 := by
      dsimp only [origBs, mirrorCtrlBytes]; simp only [hne4, ↓reduceIte]
      have hd := List.drop_append_length (l₁ := prim) (l₂ := prim.take 8); rwa [hprim_len] at hd
    rw [htake_orig, hdrop_orig]
    let mapped := prim.map rehashCtrlByte
    have hmap_len : mapped.length = 2 ^ k0 := by simp [mapped, hprim_len]
    have hpts_sp :
        ptsTo h.ctrl .full (mapped ++ prim.take 8) =
          (ptsTo h.ctrl .full mapped ∗
           ptsTo (h.ctrl + BitVec.ofNat 64 (2 ^ k0)) .full (prim.take 8)) := by
      rw [ptsTo_append (by rw [hmap_len, List.length_take, hprim_len]; omega), hmap_len]
    ipm enter as [_, [[[[[[[hpool, hblk], hbuck], hh0], hh1], hh2], hh3], hctrl1]]
    ipm have [hctrl_prim, hctrl_mir] consuming hctrl1 by Entails.of_eq hpts_sp
    ipm have [hfirst8, hback8] consuming hctrl_prim by ptsTo_slice_u64_ro h.ctrl mapped 0 (by omega)
    rw [BitVec.add_zero]
    have hmir_u64 : ptsTo (h.ctrl + BitVec.ofNat 64 (2 ^ k0)) .full (prim.take 8) =
        ptsTo (h.ctrl + BitVec.ofNat 64 (2 ^ k0)) .full (leBytes64 (leWord64 prim 0)) := by
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
    rw [hmir_u64]
    ipm exit
    prog_steps_block
    ipm enter as [hctrl_mir', _, [[[[[[[[hpool, hblk], hbuck], hh0], hh1], hh2], hh3], hfirst8], hback8]]
    ipm have hctrl_prim from hyp hback8 with [hyp hfirst8]
    rw [show Val.encodeLE .w64 (.int .w64 (leWord64 mapped 0)) = mapped.take 8 by
      change leBytes64 (leWord64 mapped 0) = mapped.take 8
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]]
    have hpts_jn :
        (ptsTo h.ctrl .full mapped ∗
         ptsTo (h.ctrl + BitVec.ofNat 64 (2 ^ k0)) .full (mapped.take 8)) =
          ptsTo h.ctrl .full (mapped ++ mapped.take 8) := by
      rw [ptsTo_append (by rw [hmap_len, List.length_take, hmap_len]; omega), hmap_len]
    ipm have hctrl_fin consuming [hctrl_prim, hctrl_mir'] by Entails.of_eq hpts_jn
    have hmir8 := mirrorCtrlBytes_ge_eight_rehash h8 hprim_len
    rw [show mapped ++ mapped.take 8 =
        mirrorCtrlBytes (2 ^ k0) (initCtrlEntries.map (BucketEntry.ctrlByte fxHash64)) from
        hmir8.trans hinit_mir_eq.symm]
    ipm goal apply by hblk9
    ipm frame [hctrl_fin, hbuck, hh2, hh0, hh1, hh3, hblk, hpool]

end VerifiedLibraries.RustStd.Collections.ReserveRehash16Fx

end

