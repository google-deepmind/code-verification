/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.RawTableReserveRehash24CallBase

/-!
# ProofLib V5 In-Place Rehash Branch (`B4 → B25 → B26 → B50`) for `reserve_rehash` (`24 B`)

Proves the in-place rehash branch of `rawTableReserveRehash24Call_l2` (`elemSize = 24`,
`ctrlAlign = 8`, out-of-line `bl hash_one`), layered on `RehashInPlaceInv` and `RawTableGrowthDefs`:
1. `rt24_b25_finish`: header `growthLeft := fullCap - items` update and exit through `B26 → B50`.
2. `rt24_b6_ctrl_conv` & `rt24_b7_mirror`: 8-byte NEON `cmlt + orr #0x80` control-byte conversion
   loop (`B6`) plus `k = 2` `memmove` (`B51`) / `k ≥ 3` mirror copy (`B8`).
3. `rt24_b17_probe` & `rt24_b12_resolve`: triangular group probing (`B17/B18`) and `k = 2`
   group-0 fallback (`B19`).
4. `rt24_b10_inner_loop` & `rt24_b22_outer_loop`: outer scan loop (`B22`) and inner
   `bl hash_one` / same-group (`B20`) / move-to-empty (`B24`) / 3-word swap (`B15`) loop (`B10`).
5. `rt24_b4_in_place`: top-level in-place branch lemma entering at `B4`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections.Rehash24CallV5

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure.SwissTable
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.RawTableReserveRehash24CallDecomp

/-! ## 1. Pure Helpers for In-Place Rehash -/

private theorem bv64_add_stride_mod (pos stride k : Nat) (hk : k ≤ 30) :
    (BitVec.ofNat 64 pos + BitVec.ofNat 64 stride) &&& BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 ((pos + stride) % 2 ^ k) := by
  have h1 : BitVec.ofNat 64 pos + BitVec.ofNat 64 stride = BitVec.ofNat 64 (pos + stride) := by
    rw [BitVec.ofNat_add]
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [and_bucketMask_toNat _ (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h2k : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos k)) h2k)]
  have hdvd : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  exact Nat.mod_mod_of_dvd (pos + stride) hdvd

private theorem probeGroupPos_step_eq (h : BitVec 64) {k step : Nat} :
    (probeGroupPos h (2 ^ k) step + 8 * (step + 1)) % 2 ^ k =
      probeGroupPos h (2 ^ k) (step + 1) := by
  unfold probeGroupPos
  rw [Nat.mod_add_mod]
  congr 1
  have h1 : 4 * (step + 1) * (step + 2) = 4 * step * (step + 1) + 8 * (step + 1) := by
    have hmul : 4 * (step + 1) * (step + 2) = 4 * (step + 1) * step + 4 * (step + 1) * 2 :=
      Nat.mul_add _ _ _
    have hcomm : 4 * (step + 1) * step = 4 * step * (step + 1) := by
      rw [Nat.mul_assoc, Nat.mul_comm (step + 1) step, ← Nat.mul_assoc]
    omega
  rw [show step + 1 + 1 = step + 2 by omega, h1, Nat.add_assoc]

private theorem probeGroupPos_zero_eq (h : BitVec 64) {k : Nat} (hk : k ≤ 30) :
    h &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (probeGroupPos h (2 ^ k) 0) := by
  unfold probeGroupPos
  apply BitVec.eq_of_toNat_eq
  rw [and_bucketMask_toNat h (by omega), BitVec.toNat_ofNat]
  have h2k : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  simp [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos k)) h2k)]

private theorem h2Tag_eq_ushiftRight57 (h : BitVec 64) :
    BitVec.truncate 8 (h >>> 57) = h2Tag h := by
  rw [← h2Tag_eq_lshr57_trunc8]; rfl

private theorem sepExists_elim_l {α : Type} {Φ : α → SepProp} {Q R : SepProp}
    (h : ∀ x, Φ x ∗ Q ⊢ R) : (∃ₛ x, Φ x) ∗ Q ⊢ R :=
  sepImp_elim (sepExists_elim fun x => sepImp_intro (h x))

/-- `tbz w_reg, #31` after `ldrsb` checks whether a control byte is non-special (`!isSpecialTag b`). -/
theorem sext8_zext64_msb31_eq_not_isSpecial (b : BitVec 8) :
    (((b.signExtend 32).zeroExtend 64 &&& 0x80000000#64) == 0#64) = !isSpecialTag b := by
  unfold isSpecialTag
  have h : ((b.signExtend 32).zeroExtend 64).getLsbD 31 = b.getLsbD 7 := by
    rw [BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    simp [BitVec.getElem_signExtend, BitVec.msb_eq_getLsbD_last]
  have hiff : ((b.signExtend 32).zeroExtend 64 &&& 0x80000000#64 = 0#64) ↔
      ((b.signExtend 32).zeroExtend 64).getLsbD 31 = false := by
    constructor
    · intro heq
      have h31 := congrArg (fun v : BitVec 64 => v.getLsbD 31) heq
      simpa using h31
    · intro h31
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hi31 : i = 31
      · subst hi31
        rw [h31]; rfl
      · have hzero : (0x80000000#64 : BitVec 64).getLsbD i = false := by
          have hpow : (0x80000000#64 : BitVec 64) = 1#64 <<< 31 := by decide
          rw [hpow, BitVec.getLsbD_shiftLeft]
          by_cases hlt31 : i < 31
          · simp [hlt31]
          · simp only [hlt31, decide_false, Bool.not_false, Bool.true_and, hi, decide_true]
            rw [BitVec.getLsbD_one]; simp [show i - 31 ≠ 0 by omega]
        simp [hzero]
  cases hb : b.getLsbD 7
  · rw [hb] at h
    have h0 : (b.signExtend 32).zeroExtend 64 &&& 0x80000000#64 = 0#64 := hiff.mpr h
    simp [h0]
  · rw [hb] at h
    have hne : (b.signExtend 32).zeroExtend 64 &&& 0x80000000#64 ≠ 0#64 := by
      intro h0
      have hfalse := hiff.mp h0
      rw [h] at hfalse
      exact Bool.noConfusion hfalse
    simp [hne]

private theorem h2Tag_getLsbD7_false (h : BitVec 64) : (h2Tag h).getLsbD 7 = false := by
  unfold h2Tag
  simp [BitVec.truncate]

private theorem ctrl_get_eq_deleted_iff {K V : Type} {hash : K → BitVec 64}
    {entries : List (BucketEntry K V)} {idx : Nat} (hidx : idx < entries.length) :
    ((entries[idx]'hidx).ctrlByte hash).zeroExtend 32 = 0x80#32 ↔ entries[idx]'hidx = .deleted := by
  cases he : entries[idx]'hidx with
  | empty => simp [BucketEntry.ctrlByte, TAG_EMPTY]
  | deleted => simp [BucketEntry.ctrlByte, TAG_DELETED]
  | full k v =>
    simp only [BucketEntry.ctrlByte, reduceCtorEq, iff_false]
    intro h
    have h8 : h2Tag (hash k) = 0x80#8 := by
      have := congrArg (BitVec.truncate 8) h
      simpa using this
    have h7 : (h2Tag (hash k)).getLsbD 7 = false := h2Tag_getLsbD7_false (hash k)
    rw [h8] at h7
    exact absurd h7 (by decide)

private theorem ctrl_get_eq_empty_iff {K V : Type} {hash : K → BitVec 64}
    {entries : List (BucketEntry K V)} {idx : Nat} (hidx : idx < entries.length) :
    ((entries[idx]'hidx).ctrlByte hash).zeroExtend 32 = 0xff#32 ↔ entries[idx]'hidx = .empty := by
  cases he : entries[idx]'hidx with
  | empty => simp [BucketEntry.ctrlByte, TAG_EMPTY]
  | deleted => simp [BucketEntry.ctrlByte, TAG_DELETED]
  | full k v =>
    simp only [BucketEntry.ctrlByte, reduceCtorEq, iff_false]
    intro h
    have h8 : h2Tag (hash k) = 0xff#8 := by
      have := congrArg (BitVec.truncate 8) h
      simpa using this
    have h7 : (h2Tag (hash k)).getLsbD 7 = false := h2Tag_getLsbD7_false (hash k)
    rw [h8] at h7
    exact absurd h7 (by decide)

private theorem mirrorCtrlBytes_getElem_primary {buckets idx : Nat} {primary : List (BitVec 8)}
    (hp : primary.length = buckets) (hb : buckets = 4 ∨ 8 ≤ buckets) (hidx : idx < buckets) :
    (mirrorCtrlBytes buckets primary)[idx]'(by rw [mirrorCtrlBytes_length hp hb]; omega) =
      primary[idx]'(by omega) := by
  subst hp
  have h : (mirrorCtrlBytes primary.length primary)[idx + 0]'(by
      rw [mirrorCtrlBytes_length rfl hb]; omega) = groupLaneByte primary idx 0 :=
    mirrorCtrlBytes_getElem_groupLaneByte hb (by omega) (by omega)
  simp only [Nat.add_zero] at h
  rw [h]
  rcases hb with h4 | h8
  · rw [groupLaneByte_of_four_bucket h4 (by omega)]
    simp [Nat.mod_eq_of_lt (show idx < 4 by omega)]
  · rw [groupLaneByte_of_ge_eight h8]
    simp [Nat.mod_eq_of_lt (show idx < primary.length by omega)]

private theorem word64OfBytesLE_take8_drop (bs : List (BitVec 8)) (off : Nat) :
    AsmCore.word64OfBytesLE ((bs.drop off).take 8) 0 = leWord64 bs off := by
  unfold leWord64
  unfold AsmCore.word64OfBytesLE AsmCore.word32OfBytesLE
  simp only [Nat.zero_add, List.getD, List.getElem?_take, List.getElem?_drop]
  simp only [show (0 : Nat) < 8 by decide, show (1 : Nat) < 8 by decide,
    show (2 : Nat) < 8 by decide, show (3 : Nat) < 8 by decide,
    show (4 : Nat) < 8 by decide, show (5 : Nat) < 8 by decide,
    show (6 : Nat) < 8 by decide, show (7 : Nat) < 8 by decide,
    ↓reduceIte, Nat.add_zero]

private theorem truncate64_zext128_trunc64_or_v80 (v : BitVec 128) :
    BitVec.truncate 64 (BitVec.zeroExtend 128 (BitVec.truncate 64 (v ||| 0x00000000000000008080808080808080#128))) =
      v.truncate 64 ||| BITMASK_MASK := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.zeroExtend, show i < 128 by omega, BitVec.getLsbD_or]
  rfl

private theorem list_take_drop_eq_rehashConv_step (bs : List (BitVec 8)) {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    (rehashConvPrefix bs off).take off ++
      leBytes64 ((pureCmltZero8b ((leWord64 (rehashConvPrefix bs off) off).zeroExtend 128)).truncate 64 |||
        BITMASK_MASK) ++
      (rehashConvPrefix bs off).drop (off + 8) =
    rehashConvPrefix bs (off + 8) := by
  rw [leWord64_rehashConvPrefix_self bs hbnd, rehashCtrlWord64_leBytes64]
  have hlen : ((leBytes64 (leWord64 bs off)).map rehashCtrlByte).length = 8 := by simp [leBytes64]
  have hw := rehashConvPrefix_step_eight bs hbnd
  unfold AtomSep.Pure.writeSlice at hw
  simpa [hlen] using hw

private theorem pow2_div8_eq {k : Nat} (hk3 : 3 ≤ k) : 8 * (2 ^ k / 8) = 2 ^ k := by
  have hdvd : 8 ∣ 2 ^ k := by
    have : 2 ^ 3 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk3
    simpa using this
  exact Nat.mul_div_cancel' hdvd

private theorem pow2_four_or_ge8 {k : Nat} (hk2 : 2 ≤ k) : 2 ^ k = 4 ∨ 8 ≤ 2 ^ k := by
  by_cases h2 : k = 2
  · left; subst h2; rfl
  · right
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this

/-! ## 2. In-Place Exit Block (`B25 → B26 → B50`) -/

/-- `B25` reloads `items` from `[ab 0 + 16]`, stores `fullCap - items` into `[tablePtr + 16]`,
    and returns through `B26 → B50`. -/
theorem rt24_b25_finish {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {tablePtr fullCap items oldGrowthLeft hasherPtr : BitVec 64} {R : SepProp}
    (hpost : (ptsToU64 (tablePtr + 16#64) .full (fullCap - items) ∗ R) ⊢
      post [.int .w64 0xffffffffffffffff#64]) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
     ptsToU64 (ab 0 + 16#64) .full items ∗ ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗
     ptsToU64 (tablePtr + 16#64) .full oldGrowthLeft ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab
        (fun vs => |==> (midAllocaRes arm64V4Arch.logic rawTableReserveRehash24Call_l2.allocas ab ∗
          post vs))).wpBlk 25 [.int .w64 fullCap, .int .w64 tablePtr] := by
  prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
    ptsToU64 (ab 0 + 16#64) .full items ∗ ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗
    (ptsToU64 (tablePtr + 16#64) .full (fullCap - items) ∗ R)) ?_
  refine rt24_b26_exit _ _ _ _ (bupd_intro _) (bupd_intro _)
    (by unfold ptsToU64; rw [← leBytes64_len items]; exact ptsTo_uninit_of_full _ _)
    (by unfold ptsToU64; rw [← leBytes64_len hasherPtr]; exact ptsTo_uninit_of_full _ _)
    hpost

/-! ## 3. Control-Byte Conversion Loop (`B6`) & Mirror (`B7 → B51 / B8 → B9`) -/

/-- `B6` loop: converts `rem` consecutive 8-byte control chunks starting at `ctrl + 8 * done`. -/
theorem rt24_b6_ctrl_conv {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {ctrl tablePtr fullCap : BitVec 64} {k total : Nat} (hk30 : k ≤ 30)
    (htotal : 8 * total ≤ 2 ^ k + 8)
    (bs0 : List (BitVec 8)) (hbsLen : bs0.length = 2 ^ k + 8)
    {R : SepProp}
    (hCont : (ptsTo ctrl .full (rehashConvPrefix bs0 (8 * total)) ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab post).wpBlk 7
        [.int .w64 (ab 0 + 32#64), .int .w64 (BitVec.ofNat 64 (2 ^ k)),
         .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
         .int .w64 tablePtr, .int .w64 ctrl]) :
    ∀ (rem done : Nat), 1 ≤ rem → done + rem = total →
      (ptsTo ctrl .full (rehashConvPrefix bs0 (8 * done)) ∗ R) ⊢
        (mkRt24Ctx ext cfg onExit ab post).wpBlk 6
          [.int .w64 (ctrl + BitVec.ofNat 64 (8 * done)),
           .int .w64 (ab 0 + 32#64),
           .int .w64 (BitVec.ofNat 64 rem),
           .int .w64 (BitVec.ofNat 64 (2 ^ k)),
           .int .w64 fullCap,
           .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
           .int .w64 tablePtr,
           .int .w64 ctrl,
           .v128 0x00000000000000008080808080808080#128] := by
  have h2k_lt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  let Inv : Nat → List Val → SepProp := fun rem args =>
    ∃ₛ done : Nat,
      ⌜1 ≤ rem ∧ done + rem = total ∧
        args = [.int .w64 (ctrl + BitVec.ofNat 64 (8 * done)),
                .int .w64 (ab 0 + 32#64),
                .int .w64 (BitVec.ofNat 64 rem),
                .int .w64 (BitVec.ofNat 64 (2 ^ k)),
                .int .w64 fullCap,
                .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
                .int .w64 tablePtr,
                .int .w64 ctrl,
                .v128 0x00000000000000008080808080808080#128]⌝ ∗
      ptsTo ctrl .full (rehashConvPrefix bs0 (8 * done)) ∗ R
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased rt24Prog ext cfg onExit)
    (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := rawTableReserveRehash24Call_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := onExit) 6 Inv
    (fun rem args ih => by
      refine sepExists_elim fun done => pure_sepConj_elim_left fun ⟨hrem, hle, hargs⟩ => ?_
      subst hargs
      have hbnd : 8 * done + 8 ≤ bs0.length := by omega
      have hlenConv : (rehashConvPrefix bs0 (8 * done)).length = 2 ^ k + 8 := by
        rw [rehashConvPrefix_length, hbsLen]
      prog_enter
      prog_steps_block
      rw [word64OfBytesLE_take8_drop, simd_cmlt8b_eq_pure, truncate64_zext128_trunc64_or_v80,
        list_take_drop_eq_rehashConv_step bs0 hbnd]
      by_cases hrem1 : rem = 1
      · subst hrem1
        rw [ite_eq_left (by decide : (BitVec.ofNat 64 1 == 1#64) = true),
          show 8 * done + 8 = 8 * total by omega]
        exact hCont
      · have hne : (BitVec.ofNat 64 rem == 1#64) ≠ true := by
          intro hEq
          have := congrArg BitVec.toNat (by simpa using hEq : BitVec.ofNat 64 rem = 1#64)
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rem < 2 ^ 64 by omega)] at this
          exact hrem1 this
        rw [ite_eq_right hne]
        have hsub : BitVec.ofNat 64 rem - 1#64 = BitVec.ofNat 64 (rem - 1) := by
          have : rem = (rem - 1) + 1 := by omega
          conv => lhs; rw [this, BitVec.ofNat_add]
          bv_omega
        have hptr : ctrl + BitVec.ofNat 64 (8 * done) + 8#64 =
            ctrl + BitVec.ofNat 64 (8 * (done + 1)) := by
          rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]; bv_omega
        rw [hsub, hptr, show 8 * done + 8 = 8 * (done + 1) by omega]
        refine Entails.trans ?_ (ih (rem - 1) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ (done + 1))
        exact pure_sepConj_intro_left ⟨by omega, by omega, rfl⟩ Entails.rfl)
  intro rem done hrem hle
  refine Entails.trans ?_ (hLoop rem _)
  refine Entails.trans ?_ (sepExists_intro _ done)
  exact pure_sepConj_intro_left ⟨hrem, hle, rfl⟩ Entails.rfl

/-- `B7 → B51 / (B8 → B9) → B22`: mirrors the converted control bytes for both `k = 2` (`memmove`)
    and `k ≥ 3` (8-byte `ldr`/`str`), and enters the outer scan loop `B22`. -/
theorem rt24_b7_mirror {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {ctrl tablePtr fullCap : BitVec 64} {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hctrlBound : ctrl.toNat + 2 ^ k + 8 < 2 ^ 63)
    (primary : List (BitVec 8)) (hpLen : primary.length = 2 ^ k)
    (hMemmove : ∀ dstBs srcBs : List (BitVec 8), ext.calls 5 3 (rt24MemmoveV4Spec dstBs srcBs))
    {R : SepProp}
    (hB22 : (ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (primary.map rehashCtrlByte)) ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab post).wpBlk 22
        [.int .w64 0#64, .int .w64 (ab 0 + 32#64), .int .w64 fullCap,
         .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)), .int .w64 tablePtr, .int .w64 ctrl,
         .int .w64 0xffffffffffffffe8#64, .int .w64 24#64]) :
    let nChunks := if k = 2 then 1 else 2 ^ k / 8
    (ptsTo ctrl .full (rehashConvPrefix (mirrorCtrlBytes (2 ^ k) primary) (8 * nChunks)) ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab post).wpBlk 7
        [.int .w64 (ab 0 + 32#64), .int .w64 (BitVec.ofNat 64 (2 ^ k)),
         .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
         .int .w64 tablePtr, .int .w64 ctrl] := by
  intro nChunks
  dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk] at hB22 ⊢
  prog_enter
  prog_steps_block
  by_cases hkEq2 : k = 2
  · subst hkEq2
    rw [ite_eq_left (by decide : (BitVec.ofNat 64 (2 ^ 2)).ult 8#64 = true)]
    have hn1 : nChunks = 1 := rfl
    rw [hn1]
    have hlen : (rehashConvPrefix (mirrorCtrlBytes 4 primary) 8).length = 12 := by
      rw [rehashConvPrefix_length, mirrorCtrlBytes_length hpLen (Or.inl rfl)]
    let bs := rehashConvPrefix (mirrorCtrlBytes 4 primary) 8
    have hbs4 : (bs.take 4).length = 4 := by simp [bs, List.length_take, hlen]
    have hbsMid : ((bs.drop 4).take 4).length = 4 := by
      simp [bs, List.length_take, List.length_drop, hlen]
    have hbsDst : (bs.drop 8).length = 4 := by simp [bs, List.length_drop, hlen]
    have hsplit : bs = bs.take 4 ++ ((bs.drop 4).take 4 ++ bs.drop 8) := by
      have hdrop8 : (bs.drop 4).drop 4 = bs.drop 8 := by rw [List.drop_drop]
      rw [← hdrop8, List.take_append_drop, List.take_append_drop]
    have hptsSplit : ptsTo ctrl .full bs ⊢
        ptsTo ctrl .full (bs.take 4) ∗
        ptsTo (ctrl + 4#64) .full ((bs.drop 4).take 4) ∗
        ptsTo (ctrl + 8#64) .full (bs.drop 8) := by
      conv => lhs; rw [hsplit]
      rw [ptsTo_append (by simp [hbs4, hbsMid, hbsDst]), hbs4,
        ptsTo_append (by omega), hbsMid, show ctrl + 4#64 + 4#64 = ctrl + 8#64 by bv_omega]
      exact Entails.rfl
    refine Entails.trans (sepConj_mono_left R hptsSplit) ?_
    prog_steps_block
    prog_ext_call! (hMemmove (bs.drop 8) (bs.take 4)) => _
    · have h8lt : ctrl.toNat + 8 < 2 ^ 64 := by omega
      have h8nat : (ctrl + 8#64).toNat = ctrl.toNat + 8 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h8lt
      have h4nat : (4#64).toNat = 4 := rfl
      rw [h4nat, h8nat]
      exact ⟨hbsDst, hbs4, by omega, by omega⟩
    prog_steps_block
    have hres : bs.take 4 ++ ((bs.drop 4).take 4 ++ bs.take 4) =
        mirrorCtrlBytes 4 (primary.map rehashCtrlByte) := by
      have htake8 : bs.take 8 = ((mirrorCtrlBytes 4 primary).take 8).map rehashCtrlByte :=
        rehashConvPrefix_take_self _ 8
      have hm4eq : mirrorCtrlBytes 4 primary = primary ++ List.replicate 4 TAG_EMPTY ++ primary := by
        unfold mirrorCtrlBytes; simp [List.append_assoc]
      have htake4 : bs.take 4 = primary.map rehashCtrlByte := by
        have h4 : bs.take 4 = (bs.take 8).take 4 := by rw [List.take_take]; rfl
        rw [h4, htake8, ← List.map_take]
        congr 1
        rw [hm4eq, List.take_take, show min 4 8 = 4 by decide, List.append_assoc,
          List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hmid4 : (bs.drop 4).take 4 = List.replicate 4 TAG_EMPTY := by
        have h8 : (bs.drop 4).take 4 = (bs.take 8).drop 4 := by
          rw [List.drop_take]
        rw [h8, htake8, ← List.map_drop]
        have hraw : ((mirrorCtrlBytes 4 primary).take 8).drop 4 = List.replicate 4 TAG_EMPTY := by
          have hlen8 : (primary ++ List.replicate 4 TAG_EMPTY).length = 8 := by simp [hpLen]
          rw [hm4eq, List.take_append_of_le_length (by omega),
            List.take_of_length_le (by omega), List.drop_left' hpLen]
        rw [hraw, List.map_replicate, rehashCtrlByte_tagEmpty]
      rw [htake4, hmid4, ← List.append_assoc]
      unfold mirrorCtrlBytes
      simp [List.append_assoc]
    have hjoin : (ptsTo (ctrl + 8#64) .full (bs.take 4) ∗
        ptsTo ctrl .full (bs.take 4) ∗
        ptsTo (ctrl + 4#64) .full ((bs.drop 4).take 4)) ⊢
        ptsTo ctrl .full (mirrorCtrlBytes 4 (primary.map rehashCtrlByte)) := by
      rw [← hres, ptsTo_append (by simp [hbs4, hbsMid]), hbs4,
        ptsTo_append (by omega), hbsMid, show ctrl + 4#64 + 4#64 = ctrl + 8#64 by bv_omega]
      sep_perm
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ctrl + 8#64) .full (bs.take 4) ∗ ptsTo ctrl .full (bs.take 4) ∗
       ptsTo (ctrl + 4#64) .full ((bs.drop 4).take 4)) ∗ R) ?_
    exact Entails.trans (sepConj_mono_left R hjoin) hB22
  · have hk3 : 3 ≤ k := by omega
    have hpow8 : 8 ≤ 2 ^ k := by
      have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk3
      simpa using this
    have h2k_lt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hnotLt : (BitVec.ofNat 64 (2 ^ k)).ult 8#64 ≠ true := by
      simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2k_lt]
      omega
    rw [ite_eq_right hnotLt]
    have hn : 8 * nChunks = 2 ^ k := by
      simp only [nChunks, hkEq2, ↓reduceIte]
      exact pow2_div8_eq hk3
    rw [hn]
    have hlen : (rehashConvPrefix (mirrorCtrlBytes (2 ^ k) primary) (2 ^ k)).length = 2 ^ k + 8 := by
      rw [rehashConvPrefix_length, mirrorCtrlBytes_length hpLen (Or.inr hpow8)]
    prog_steps_block
    have hres : (rehashConvPrefix (mirrorCtrlBytes (2 ^ k) primary) (2 ^ k)).take (2 ^ k) ++
          leBytes64 (AsmCore.word64OfBytesLE
            ((rehashConvPrefix (mirrorCtrlBytes (2 ^ k) primary) (2 ^ k)).take 8) 0) ++
          (rehashConvPrefix (mirrorCtrlBytes (2 ^ k) primary) (2 ^ k)).drop (2 ^ k + 8) =
        mirrorCtrlBytes (2 ^ k) (primary.map rehashCtrlByte) := by
      have hdrop0 : (rehashConvPrefix (mirrorCtrlBytes (2 ^ k) primary) (2 ^ k)).drop (2 ^ k + 8) = [] := by
        rw [List.drop_eq_nil_iff, hlen]; exact Nat.le_refl _
      have htake2k : (rehashConvPrefix (mirrorCtrlBytes (2 ^ k) primary) (2 ^ k)).take (2 ^ k) =
          primary.map rehashCtrlByte := by
        rw [rehashConvPrefix_take_self, mirrorCtrlBytes_take_buckets hk3 hpLen]
      have hle8 : leBytes64 (AsmCore.word64OfBytesLE
            ((rehashConvPrefix (mirrorCtrlBytes (2 ^ k) primary) (2 ^ k)).take 8) 0) =
          (primary.map rehashCtrlByte).take 8 := by
        have hlen8 : ((rehashConvPrefix (mirrorCtrlBytes (2 ^ k) primary) (2 ^ k)).take 8).length = 8 := by
          rw [List.length_take, hlen]; omega
        have h := AtomSep.Pure.leBytes64_word64OfBytesLE
          (xs := (rehashConvPrefix (mirrorCtrlBytes (2 ^ k) primary) (2 ^ k)).take 8) (off := 0) (by omega)
        simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hlen8)] at h
        rw [h, show ((rehashConvPrefix (mirrorCtrlBytes (2 ^ k) primary) (2 ^ k)).take 8) =
          ((rehashConvPrefix (mirrorCtrlBytes (2 ^ k) primary) (2 ^ k)).take (2 ^ k)).take 8 by
            rw [List.take_take, Nat.min_eq_left hpow8], htake2k]
      rw [hdrop0, List.append_nil, htake2k, hle8]
      unfold mirrorCtrlBytes
      simp [show ¬ (2 ^ k = 4) by omega]
    dsimp only [Val.encodeLE, Val.decodeLE, Val.as64]
    rw [List.drop_zero, hres]
    prog_steps_block
    exact hB22

/-! ## 4. Triangular Probe Loop (`B17/B18`) & Special-Slot Resolution (`B12/B19`) -/

/-- `B17 → B12 | B18 → B17`: triangular probing from step `s` until hitting `targetStep`. -/
theorem rt24_b17_probe {K V : Type} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {hash : K → BitVec 64} {k : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    {ctrlEntries : List (BucketEntry K V)} (hlc : ctrlEntries.length = 2 ^ k)
    {h scanIdx fullCap tablePtr ctrl bp1 bp2 nextIdx : BitVec 64} {R : SepProp}
    {targetStep : Nat} (htargetPos : 1 ≤ targetStep) (htargetLt : targetStep < 2 ^ k)
    (hFound : groupSpecialMask hash ctrlEntries (probeGroupPos h (2 ^ k) targetStep) ≠ 0#8)
    (hMiss : ∀ s : Nat, s < targetStep →
      groupSpecialMask hash ctrlEntries (probeGroupPos h (2 ^ k) s) = 0#8)
    (hB12 : (ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab post).wpBlk 12
        [.int .w64 h,
         .int .w64 (BitVec.ofNat 64 (probeGroupPos h (2 ^ k) targetStep)),
         .int .w64 scanIdx, .int .w64 (ab 0 + 32#64),
         .int .w64 (BitVec.ofNat 64 (probeGroupPos h (2 ^ k) 0)),
         .int .w64 (expandByteMask (groupSpecialMask hash ctrlEntries (probeGroupPos h (2 ^ k) targetStep))),
         .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
         .int .w64 tablePtr, .int .w64 ctrl, .int .w64 bp1, .int .w64 bp2,
         .int .w64 0xffffffffffffffe8#64, .int .w64 24#64, .int .w64 nextIdx]) :
    ∀ (s : Nat), s < targetStep →
      (ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
        (mkRt24Ctx ext cfg onExit ab post).wpBlk 17
          [.int .w64 h,
           .int .w64 (BitVec.ofNat 64 (probeGroupPos h (2 ^ k) s)),
           .int .w64 scanIdx, .int .w64 (ab 0 + 32#64),
           .int .w64 (BitVec.ofNat 64 (probeGroupPos h (2 ^ k) 0)),
           .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
           .int .w64 tablePtr, .int .w64 ctrl, .int .w64 bp1, .int .w64 bp2,
           .int .w64 0xffffffffffffffe8#64, .int .w64 24#64, .int .w64 nextIdx,
           .int .w64 (BitVec.ofNat 64 (8 * (s + 1)))] := by
  let ctrlBs := mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))
  have hctrlLen : ctrlBs.length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by simp [hlc]) (pow2_four_or_ge8 hk2)
  let Inv : Nat → List Val → SepProp := fun rem args =>
    ∃ₛ s : Nat,
      ⌜s < targetStep ∧ rem = targetStep - s ∧
        args = [.int .w64 h,
                .int .w64 (BitVec.ofNat 64 (probeGroupPos h (2 ^ k) s)),
                .int .w64 scanIdx, .int .w64 (ab 0 + 32#64),
                .int .w64 (BitVec.ofNat 64 (probeGroupPos h (2 ^ k) 0)),
                .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
                .int .w64 tablePtr, .int .w64 ctrl, .int .w64 bp1, .int .w64 bp2,
                .int .w64 0xffffffffffffffe8#64, .int .w64 24#64, .int .w64 nextIdx,
                .int .w64 (BitVec.ofNat 64 (8 * (s + 1)))]⌝ ∗
      ptsTo ctrl .full ctrlBs ∗ R
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased rt24Prog ext cfg onExit)
    (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := rawTableReserveRehash24Call_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := onExit) 17 Inv
    (fun rem args ih => by
      refine sepExists_elim fun s => pure_sepConj_elim_left fun ⟨hsLt, hrem, hargs⟩ => ?_
      subst hargs
      have hposNext : (probeGroupPos h (2 ^ k) s + 8 * (s + 1)) % 2 ^ k =
          probeGroupPos h (2 ^ k) (s + 1) := probeGroupPos_step_eq h
      have hposNextLt : probeGroupPos h (2 ^ k) (s + 1) < 2 ^ k :=
        Nat.mod_lt _ (Nat.two_pow_pos k)
      prog_enter
      prog_steps_block
      have haddr : (BitVec.ofNat 64 (probeGroupPos h (2 ^ k) s) + BitVec.ofNat 64 (8 * (s + 1))) &&&
          BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (probeGroupPos h (2 ^ k) (s + 1)) := by
        rw [bv64_add_stride_mod _ _ k hk30, hposNext]
      rw [haddr]
      prog_steps_block
      rw [word64OfBytesLE_take8_drop, simd_cmlt8b_eq_pure,
        cmltZero8b_mirrorCtrlBytes hk2 hlc hposNextLt]
      by_cases hEq : s + 1 = targetStep
      · subst hEq
        have hne : (expandByteMask (groupSpecialMask hash ctrlEntries
            (probeGroupPos h (2 ^ k) (s + 1))) != 0#64) = true := by
          simp [expandByteMask_eq_zero_iff, hFound]
        simp only [hne, ↓reduceIte]
        exact hB12
      · have hzero : (expandByteMask (groupSpecialMask hash ctrlEntries
            (probeGroupPos h (2 ^ k) (s + 1))) != 0#64) = false := by
          simp [expandByteMask_eq_zero_iff, hMiss (s + 1) (by omega)]
        simp only [hzero, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hstride : BitVec.ofNat 64 (8 * (s + 1)) + 8#64 = BitVec.ofNat 64 (8 * (s + 1 + 1)) := by
          rw [show 8 * (s + 1 + 1) = 8 * (s + 1) + 8 by omega, BitVec.ofNat_add]
        rw [hstride]
        refine Entails.trans ?_ (ih (targetStep - (s + 1)) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ (s + 1))
        exact pure_sepConj_intro_left ⟨by omega, rfl, rfl⟩ Entails.rfl)
  intro s hsLt
  refine Entails.trans ?_ (hLoop (targetStep - s) _)
  refine Entails.trans ?_ (sepExists_intro _ s)
  exact pure_sepConj_intro_left ⟨hsLt, rfl, rfl⟩ Entails.rfl

/-- `B12 → B13 | B19 → B13`: resolves `newIdx < 2^k` with `ctrlEntries[newIdx].isSpecial = true`
    and full probe-reachability witness (handling the `k = 2` group-0 fallback in `B19`). -/
theorem rt24_b12_resolve {K V : Type} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {hash : K → BitVec 64} {k scanIdxN : Nat}
    {ctrlEntries physEntries origEntries : List (BucketEntry K V)}
    (hinv : RehashInPlaceInv hash k ctrlEntries physEntries origEntries scanIdxN)
    {h fullCap tablePtr ctrl bp1 bp2 nextIdx : BitVec 64} {R : SepProp}
    {step : Nat} (hstepLt : step < 2 ^ k)
    (hFound : groupSpecialMask hash ctrlEntries (probeGroupPos h (2 ^ k) step) ≠ 0#8)
    (hPrev : ∀ s l : Nat, s < step → l < 8 →
      isSpecialTag (groupLaneByte (ctrlEntries.map (BucketEntry.ctrlByte hash))
        (probeGroupPos h (2 ^ k) s) l) = false)
    (hB13 : ∀ (newIdx : Nat) (hnewLt : newIdx < 2 ^ k),
      (ctrlEntries[newIdx]'(by have := hinv.2.2.1; omega)).isSpecial = true →
      (k = 2 ∨ ∃ lane : Nat, lane < 8 ∧ (probeGroupPos h (2 ^ k) step + lane) % 2 ^ k = newIdx) →
      (ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
        (mkRt24Ctx ext cfg onExit ab post).wpBlk 13
          [.int .w64 h, .int .w64 (BitVec.ofNat 64 newIdx),
           .int .w64 (BitVec.ofNat 64 scanIdxN), .int .w64 (ab 0 + 32#64),
           .int .w64 (BitVec.ofNat 64 (probeGroupPos h (2 ^ k) 0)),
           .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
           .int .w64 tablePtr, .int .w64 ctrl, .int .w64 bp1, .int .w64 bp2,
           .int .w64 0xffffffffffffffe8#64, .int .w64 24#64, .int .w64 nextIdx]) :
    (ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab post).wpBlk 12
        [.int .w64 h,
         .int .w64 (BitVec.ofNat 64 (probeGroupPos h (2 ^ k) step)),
         .int .w64 (BitVec.ofNat 64 scanIdxN), .int .w64 (ab 0 + 32#64),
         .int .w64 (BitVec.ofNat 64 (probeGroupPos h (2 ^ k) 0)),
         .int .w64 (expandByteMask (groupSpecialMask hash ctrlEntries (probeGroupPos h (2 ^ k) step))),
         .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
         .int .w64 tablePtr, .int .w64 ctrl, .int .w64 bp1, .int .w64 bp2,
         .int .w64 0xffffffffffffffe8#64, .int .w64 24#64, .int .w64 nextIdx] := by
  have hk2 := hinv.1
  have hk30 := hinv.2.1
  have hlc := hinv.2.2.1
  let pos := probeGroupPos h (2 ^ k) step
  let m8 := groupSpecialMask hash ctrlEntries pos
  obtain ⟨hlaneLt, hlaneTrue, _⟩ := lowestSetBit8_spec hFound
  let newIdx := (pos + lowestSetBit8 m8) % 2 ^ k
  have hnewLt : newIdx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hctrlLen : (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by simp [hlc]) (pow2_four_or_ge8 hk2)
  dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk] at hB13 ⊢
  prog_enter
  prog_steps_block
  rw [bvRbit_eq_rbit64, bvClz_eq_clz64, clz64_rbit64_expandByteMask_shr3,
    bv64_add_stride_mod pos (lowestSetBit8 m8) k hk30]
  prog_steps_block
  have hget : (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash)))[newIdx]'(by omega) =
      (ctrlEntries[newIdx]'(by omega)).ctrlByte hash := by
    rw [mirrorCtrlBytes_getElem_primary (by simp [hlc]) (pow2_four_or_ge8 hk2) hnewLt, List.getElem_map]
  rw [hget, sext8_zext64_msb31_eq_not_isSpecial]
  cases hsp : isSpecialTag ((ctrlEntries[newIdx]'(by omega)).ctrlByte hash)
  · rw [ite_eq_left (by simp)]
    -- Non-special at `newIdx` is only possible when `k = 2` (padding lane 4..7 wrapped onto full slot).
    have hkEq2 : k = 2 := Classical.byContradiction fun hne2 => by
      have hk3 : 3 ≤ k := by omega
      have hpow8 : 8 ≤ 2 ^ k := by
        have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk3
        simpa using this
      have hlaneSpec : isSpecialTag (groupLaneByte (ctrlEntries.map (BucketEntry.ctrlByte hash)) pos (lowestSetBit8 m8)) = true := by
        have hgm : m8.getLsbD (lowestSetBit8 m8) =
            isSpecialTag (groupLaneByte (ctrlEntries.map (BucketEntry.ctrlByte hash)) pos (lowestSetBit8 m8)) := by
          unfold m8 groupSpecialMask
          exact packMask8_getLsbD _ hlaneLt
        rw [← hgm]; exact hlaneTrue
      rw [groupLaneByte_of_ge_eight (by simp [hlc]; exact hpow8)] at hlaneSpec
      simp only [List.length_map, hlc, List.getElem_map] at hlaneSpec
      exact Bool.noConfusion (hsp.symm.trans hlaneSpec)
    subst hkEq2
    prog_steps_block
    rw [word64OfBytesLE_take8_drop, simd_cmlt8b_eq_pure,
      cmltZero8b_mirrorCtrlBytes (by decide) hlc (by decide : 0 < 2 ^ 2),
      bvRbit_eq_rbit64, bvClz_eq_clz64, clz64_rbit64_expandByteMask_shr3]
    obtain ⟨hfbLt, hfbSpec⟩ := RehashInPlaceInv_four_fallback hinv
    exact hB13 (lowestSetBit8 (groupSpecialMask hash ctrlEntries 0)) hfbLt hfbSpec (Or.inl rfl)
  · rw [ite_eq_right (by simp)]
    have hspec : (ctrlEntries[newIdx]'(by omega)).isSpecial = true := by
      cases he : ctrlEntries[newIdx]'(by omega) <;>
        simp [he, BucketEntry.ctrlByte, BucketEntry.isSpecial, isSpecialTag, TAG_EMPTY, TAG_DELETED,
          ] at hsp ⊢
    exact hB13 newIdx hnewLt hspec (Or.inr ⟨lowestSetBit8 m8, hlaneLt, rfl⟩)

/-! ## 5. 24-Byte Move (`B24`), Swap (`B15`), & Inner Placement Loop (`B10`) -/

/-- `B24 → B21`: stores `TAG_EMPTY` at `scanIdxN` & mirror, moves 24 bytes from `scanIdxN` to
    `newIdx` (reclaiming `scanIdxN` to `ptsToUninit 24`), and jumps to `B21`. -/
private theorem rt24_b24_move_empty {K V : Type}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {entryRep : BitVec 64 → K → V → SepProp} {hash : K → BitVec 64}
    (hmove : ∀ (src : BitVec 64) (k : K) (v : V),
      entryRep src k v ⊢ ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = 24⌝ ∗ ptsTo src .full bs ∗
        (∀ₛ dst : BitVec 64, ptsTo dst .full bs -∗ entryRep dst k v))
    {k scanIdxN newIdx : Nat} (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hscan : scanIdxN < 2 ^ k) (hnewLt : newIdx < 2 ^ k) (hneNS : newIdx ≠ scanIdxN)
    {ctrlEntries1 physEntries : List (BucketEntry K V)}
    (hlc1 : ctrlEntries1.length = 2 ^ k) (hlp : physEntries.length = 2 ^ k)
    {key : K} {val : V}
    (hphysScan : physEntries[scanIdxN]'(by omega) = .full key val)
    (hnewNF : (physEntries[newIdx]'(by omega)).isFull = false)
    {fullCap tablePtr ctrl : BitVec 64} {R : SepProp}
    (hB21 : (SwissBucketsBelowAt 24 entryRep ctrl ((physEntries.set scanIdxN .empty).set newIdx (.full key val)) ∗
       ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) ((ctrlEntries1.set scanIdxN .empty).map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab post).wpBlk 21
        [.int .w64 (BitVec.ofNat 64 scanIdxN), .int .w64 (ab 0 + 32#64),
         .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
         .int .w64 tablePtr, .int .w64 ctrl,
         .int .w64 0xffffffffffffffe8#64, .int .w64 24#64,
         .int .w64 (BitVec.ofNat 64 (scanIdxN + 1))]) :
    (ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries1.map (BucketEntry.ctrlByte hash))) ∗
     SwissBucketsBelowAt 24 entryRep ctrl physEntries ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab post).wpBlk 24
        [.int .w64 (BitVec.ofNat 64 scanIdxN), .int .w64 (ab 0 + 32#64),
         .int .w64 (ctrl + BitVec.ofNat 64 newIdx * 0xffffffffffffffe8#64),
         .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
         .int .w64 tablePtr, .int .w64 ctrl,
         .int .w64 (swissBucketAddr 24 ctrl scanIdxN),
         .int .w64 0xffffffffffffffe8#64, .int .w64 24#64,
         .int .w64 (BitVec.ofNat 64 (scanIdxN + 1)),
         .int .w64 (TAG_EMPTY.zeroExtend 64)] := by
  have h2k_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hlenM1 : (mirrorCtrlBytes (2 ^ k) (ctrlEntries1.map (BucketEntry.ctrlByte hash))).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by simp [hlc1]) (pow2_four_or_ge8 hk2)
  have hmidxScanLt : mirrorWriteOffset (2 ^ k) scanIdxN < 2 ^ k + 8 := mirrorWriteOffset_lt hk30
  dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk] at hB21 ⊢
  prog_enter
  prog_steps_block
  rw [mirror_write_addr24_eq, take_append_singleton_drop_eq_set _ (by omega)]
  have hlenSet2 : ((mirrorCtrlBytes (2 ^ k) (ctrlEntries1.map (BucketEntry.ctrlByte hash))).set
      scanIdxN TAG_EMPTY).length = 2 ^ k + 8 := by
    rw [List.length_set, hlenM1]
  prog_steps_block
  rw [take_append_singleton_drop_eq_set _ (by omega)]
  have hsetCtrl2 : ((mirrorCtrlBytes (2 ^ k) (ctrlEntries1.map (BucketEntry.ctrlByte hash))).set
      scanIdxN TAG_EMPTY).set (mirrorWriteOffset (2 ^ k) scanIdxN) TAG_EMPTY =
      mirrorCtrlBytes (2 ^ k) ((ctrlEntries1.set scanIdxN .empty).map (BucketEntry.ctrlByte hash)) := by
    change setCtrl (2 ^ k) _ scanIdxN TAG_EMPTY = _
    rw [setCtrl_mirrorCtrlBytes _ hk2 hk30 (by simp [hlc1]) hscan]
    simp [List.map_set, BucketEntry.ctrlByte]
  rw [hsetCtrl2]
  have hfoc2 := swissBucketsBelowAt_hole2_focus 24 entryRep ctrl physEntries (by omega : scanIdxN < physEntries.length)
    (by omega : newIdx < physEntries.length) hneNS.symm
  rw [hphysScan, SwissBucketAt_full, SwissBucketAt_of_isFull_false _ _ _ hnewNF] at hfoc2
  have hunfoc2 := swissBucketsBelowAt_unfocus2 24 entryRep ctrl physEntries (by omega) (by omega) hneNS.symm
    .empty (.full key val)
  rw [SwissBucketAt_empty, SwissBucketAt_full] at hunfoc2
  let mc2 := mirrorCtrlBytes (2 ^ k) ((ctrlEntries1.set scanIdxN .empty).map (BucketEntry.ctrlByte hash))
  refine Entails.trans (by sep_perm : _ ⊢
    SwissBucketsBelowAt 24 entryRep ctrl physEntries ∗ (ptsTo ctrl .full mc2 ∗ R)) ?_
  refine Entails.trans (sepConj_mono_left _ hfoc2) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (hmove (swissBucketAddr 24 ctrl scanIdxN) key val))) ?_
  rw [sepConj_assoc, sepConj_assoc]
  refine sepExists_elim_l fun bs => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hbsLen => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (swissBucketAddr 24 ctrl scanIdxN) .full bs ∗
    ptsToUninit (swissBucketAddr 24 ctrl newIdx) 24 ∗
    ((∀ₛ dst, ptsTo dst .full bs -∗ entryRep dst key val) ∗
     SwissBucketsHole2At 24 entryRep ctrl physEntries scanIdxN newIdx ∗
     ptsTo ctrl .full mc2 ∗ R)) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo24_split_16_8 _ bs hbsLen)) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (ptsToUninit24_split_16_8 _))) ?_
  rw [show (ctrl + BitVec.ofNat 64 newIdx * 0xffffffffffffffe8#64) - 24#64 =
      swissBucketAddr 24 ctrl newIdx by
    unfold swissBucketAddr; rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.ofNat_mul]; bv_omega]
  -- Step the two loads and pure address ops right up to `Op.store`, then reclaim `src`!
  prog_steps 3
  have hsrc := ptsTo24_16_8_to_uninit (swissBucketAddr 24 ctrl scanIdxN)
    (AsmCore.word128OfBytesLE bs 0) (AsmCore.word64OfBytesLE bs 16)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (swissBucketAddr 24 ctrl scanIdxN) .full (leBytes128 (AsmCore.word128OfBytesLE bs 0)) ∗
     ptsToU64 (swissBucketAddr 24 ctrl scanIdxN + 16#64) .full (AsmCore.word64OfBytesLE bs 16)) ∗
    (ptsToUninit (swissBucketAddr 24 ctrl newIdx) 16 ∗
     ptsToUninit (swissBucketAddr 24 ctrl newIdx + 16#64) 8 ∗
     (∀ₛ dst, ptsTo dst .full bs -∗ entryRep dst key val) ∗
     SwissBucketsHole2At 24 entryRep ctrl physEntries scanIdxN newIdx ∗
     ptsTo ctrl .full mc2 ∗ R)) ?_
  refine Entails.trans (sepConj_mono_left _ hsrc) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono ?_)
    ((ProofLib.Core.V5.instElimBupdWpOpsStore
      (progArch arm64V4Arch .erased rt24Prog ext cfg onExit) ext cfg ab onExit
      .w64 0 3 _ _ _).elim_bupd)
  prog_steps_block
  dsimp only [Val.encodeLE, Val.as64, Val.as128]
  have hdst : (ptsTo (swissBucketAddr 24 ctrl newIdx) .full (leBytes128 (AsmCore.word128OfBytesLE bs 0)) ∗
      ptsToU64 (swissBucketAddr 24 ctrl newIdx + 16#64) .full (AsmCore.word64OfBytesLE bs 16) ∗
      (∀ₛ dst, ptsTo dst .full bs -∗ entryRep dst key val)) ⊢
      entryRep (swissBucketAddr 24 ctrl newIdx) key val := by
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (swissBucketAddr 24 ctrl newIdx) .full (leBytes128 (AsmCore.word128OfBytesLE bs 0)) ∗
       ptsToU64 (swissBucketAddr 24 ctrl newIdx + 16#64) .full (AsmCore.word64OfBytesLE bs 16)) ∗
      (∀ₛ dst, ptsTo dst .full bs -∗ entryRep dst key val)) ?_
    refine Entails.trans (sepConj_mono (ptsTo24_join_16_8 _ bs hbsLen)
      (sepForall_elim _ (swissBucketAddr 24 ctrl newIdx))) ?_
    rw [sepConj_comm]
    exact sepImp_elim Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (swissBucketAddr 24 ctrl scanIdxN) 24 ∗
     (ptsTo (swissBucketAddr 24 ctrl newIdx) .full (leBytes128 (AsmCore.word128OfBytesLE bs 0)) ∗
      ptsToU64 (swissBucketAddr 24 ctrl newIdx + 16#64) .full (AsmCore.word64OfBytesLE bs 16) ∗
      (∀ₛ dst, ptsTo dst .full bs -∗ entryRep dst key val)) ∗
     SwissBucketsHole2At 24 entryRep ctrl physEntries scanIdxN newIdx) ∗
    (ptsTo ctrl .full mc2 ∗ R)) ?_
  refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hdst)) hunfoc2)) ?_
  exact hB21

set_option maxHeartbeats 400000 in
/-- `B15 → B10`: performs the 3-word (`24`-byte) in-place swap between `scanIdxN` and `newIdx`
    and loops back to `B10`. -/
private theorem rt24_b15_swap_deleted {K V : Type}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {entryRep : BitVec 64 → K → V → SepProp}
    (hmove : ∀ (src : BitVec 64) (k : K) (v : V),
      entryRep src k v ⊢ ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = 24⌝ ∗ ptsTo src .full bs ∗
        (∀ₛ dst : BitVec 64, ptsTo dst .full bs -∗ entryRep dst k v))
    {k scanIdxN newIdx : Nat} (hneNS : newIdx ≠ scanIdxN)
    {physEntries : List (BucketEntry K V)}
    (hscanP : scanIdxN < physEntries.length) (hnewP : newIdx < physEntries.length)
    {key k2 : K} {val v2 : V}
    (hphysScan : physEntries[scanIdxN]'hscanP = .full key val)
    (hphysNew : physEntries[newIdx]'hnewP = .full k2 v2)
    {fullCap tablePtr ctrl : BitVec 64} {R : SepProp}
    (hB10 : (SwissBucketsBelowAt 24 entryRep ctrl ((physEntries.set scanIdxN (.full k2 v2)).set newIdx (.full key val)) ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab post).wpBlk 10
        [.int .w64 (BitVec.ofNat 64 scanIdxN), .int .w64 (ab 0 + 32#64),
         .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
         .int .w64 tablePtr, .int .w64 ctrl,
         .int .w64 (swissBucketAddr 24 ctrl scanIdxN),
         .int .w64 (swissBucketAddr 24 ctrl scanIdxN),
         .int .w64 0xffffffffffffffe8#64, .int .w64 24#64,
         .int .w64 (BitVec.ofNat 64 (scanIdxN + 1))]) :
    (SwissBucketsBelowAt 24 entryRep ctrl physEntries ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab post).wpBlk 15
        [.int .w64 (BitVec.ofNat 64 scanIdxN), .int .w64 (ab 0 + 32#64),
         .int .w64 (ctrl + BitVec.ofNat 64 newIdx * 0xffffffffffffffe8#64),
         .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
         .int .w64 tablePtr, .int .w64 ctrl,
         .int .w64 (swissBucketAddr 24 ctrl scanIdxN),
         .int .w64 (swissBucketAddr 24 ctrl scanIdxN),
         .int .w64 0xffffffffffffffe8#64, .int .w64 24#64,
         .int .w64 (BitVec.ofNat 64 (scanIdxN + 1))] := by
  have hfoc2 := swissBucketsBelowAt_hole2_focus 24 entryRep ctrl physEntries hscanP hnewP hneNS.symm
  rw [hphysScan, hphysNew, SwissBucketAt_full, SwissBucketAt_full] at hfoc2
  have hunfoc2 := swissBucketsBelowAt_unfocus2 24 entryRep ctrl physEntries hscanP hnewP hneNS.symm
    (.full k2 v2) (.full key val)
  rw [SwissBucketAt_full, SwissBucketAt_full] at hunfoc2
  dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk] at hB10 ⊢
  refine Entails.trans (sepConj_mono_left _ hfoc2) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono (hmove _ key val) (sepConj_mono_left _ (hmove _ k2 v2)))) ?_
  rw [sepConj_assoc, sepConj_assoc]
  refine sepExists_elim_l fun bs1 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hbs1Len => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ bs2, ⌜bs2.length = 24⌝ ∗ ptsTo (swissBucketAddr 24 ctrl newIdx) .full bs2 ∗
      (∀ₛ dst, ptsTo dst .full bs2 -∗ entryRep dst k2 v2)) ∗
    ptsTo (swissBucketAddr 24 ctrl scanIdxN) .full bs1 ∗
    (∀ₛ dst, ptsTo dst .full bs1 -∗ entryRep dst key val) ∗
    SwissBucketsHole2At 24 entryRep ctrl physEntries scanIdxN newIdx ∗ R) ?_
  refine sepExists_elim_l fun bs2 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hbs2Len => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (swissBucketAddr 24 ctrl newIdx) .full bs2 ∗
    ptsTo (swissBucketAddr 24 ctrl scanIdxN) .full bs1 ∗
    ((∀ₛ dst, ptsTo dst .full bs2 -∗ entryRep dst k2 v2) ∗
     (∀ₛ dst, ptsTo dst .full bs1 -∗ entryRep dst key val) ∗
     SwissBucketsHole2At 24 entryRep ctrl physEntries scanIdxN newIdx ∗ R)) ?_
  refine Entails.trans (sepConj_mono (ptsTo24_split_8_8_8 _ bs2 hbs2Len)
    (sepConj_mono_left _ (ptsTo24_split_8_8_8 _ bs1 hbs1Len))) ?_
  prog_enter
  prog_steps_block
  rw [bucketAddr24_madd_sub]
  prog_steps_block
  rw [bucketAddr24_madd_sub]
  prog_steps_block
  dsimp only [Val.encodeLE]
  rw [bucketAddr24_madd_sub16]
  prog_steps_block
  rw [bucketAddr24_madd_sub16]
  prog_steps_block
  dsimp only [Val.encodeLE]
  rw [bucketAddr24_madd_sub8]
  prog_steps_block
  rw [bucketAddr24_madd_sub8]
  prog_steps_block
  dsimp only [Val.encodeLE]
  let w1_0 := AsmCore.word64OfBytesLE bs1 0
  let w1_8 := AsmCore.word64OfBytesLE bs1 8
  let w1_16 := AsmCore.word64OfBytesLE bs1 16
  let w2_0 := AsmCore.word64OfBytesLE bs2 0
  let w2_8 := AsmCore.word64OfBytesLE bs2 8
  let w2_16 := AsmCore.word64OfBytesLE bs2 16
  have h1 : (ptsToU64 (swissBucketAddr 24 ctrl newIdx) .full w1_0 ∗
      ptsToU64 (swissBucketAddr 24 ctrl newIdx + 8#64) .full w1_8 ∗
      ptsToU64 (swissBucketAddr 24 ctrl newIdx + 16#64) .full w1_16 ∗
      (∀ₛ dst, ptsTo dst .full bs1 -∗ entryRep dst key val)) ⊢
      entryRep (swissBucketAddr 24 ctrl newIdx) key val := by
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (swissBucketAddr 24 ctrl newIdx) .full w1_0 ∗
       ptsToU64 (swissBucketAddr 24 ctrl newIdx + 8#64) .full w1_8 ∗
       ptsToU64 (swissBucketAddr 24 ctrl newIdx + 16#64) .full w1_16) ∗
      (∀ₛ dst, ptsTo dst .full bs1 -∗ entryRep dst key val)) ?_
    refine Entails.trans (sepConj_mono (ptsTo24_join_8_8_8 _ bs1 hbs1Len)
      (sepForall_elim _ (swissBucketAddr 24 ctrl newIdx))) ?_
    rw [sepConj_comm]; exact sepImp_elim Entails.rfl
  have h2 : (ptsToU64 (swissBucketAddr 24 ctrl scanIdxN) .full w2_0 ∗
      ptsToU64 (swissBucketAddr 24 ctrl scanIdxN + 8#64) .full w2_8 ∗
      ptsToU64 (swissBucketAddr 24 ctrl scanIdxN + 16#64) .full w2_16 ∗
      (∀ₛ dst, ptsTo dst .full bs2 -∗ entryRep dst k2 v2)) ⊢
      entryRep (swissBucketAddr 24 ctrl scanIdxN) k2 v2 := by
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (swissBucketAddr 24 ctrl scanIdxN) .full w2_0 ∗
       ptsToU64 (swissBucketAddr 24 ctrl scanIdxN + 8#64) .full w2_8 ∗
       ptsToU64 (swissBucketAddr 24 ctrl scanIdxN + 16#64) .full w2_16) ∗
      (∀ₛ dst, ptsTo dst .full bs2 -∗ entryRep dst k2 v2)) ?_
    refine Entails.trans (sepConj_mono (ptsTo24_join_8_8_8 _ bs2 hbs2Len)
      (sepForall_elim _ (swissBucketAddr 24 ctrl scanIdxN))) ?_
    rw [sepConj_comm]; exact sepImp_elim Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU64 (swissBucketAddr 24 ctrl scanIdxN) .full w2_0 ∗
      ptsToU64 (swissBucketAddr 24 ctrl scanIdxN + 8#64) .full w2_8 ∗
      ptsToU64 (swissBucketAddr 24 ctrl scanIdxN + 16#64) .full w2_16 ∗
      (∀ₛ dst, ptsTo dst .full bs2 -∗ entryRep dst k2 v2)) ∗
     (ptsToU64 (swissBucketAddr 24 ctrl newIdx) .full w1_0 ∗
      ptsToU64 (swissBucketAddr 24 ctrl newIdx + 8#64) .full w1_8 ∗
      ptsToU64 (swissBucketAddr 24 ctrl newIdx + 16#64) .full w1_16 ∗
      (∀ₛ dst, ptsTo dst .full bs1 -∗ entryRep dst key val)) ∗
     SwissBucketsHole2At 24 entryRep ctrl physEntries scanIdxN newIdx) ∗ R) ?_
  refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono h2 (sepConj_mono_left _ h1)) hunfoc2)) ?_
  exact hB10

/-- `B10` inner loop: given `ctrlEntries[scanIdx] = .deleted`, repeatedly hashes
    `physEntries[scanIdx]` via `bl hash_one`, probes for a special slot `newIdx`, and either
    marks same-group (`B20 → B21`), moves to empty (`B24 → B21`), or swaps with a deleted slot
    (`B15 → B10`, strictly decreasing `ctrlEntries.countP BucketEntry.isDeleted`). -/
theorem rt24_b10_inner_loop {K V B : Type} {onExitP : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {entryRep : BitVec 64 → K → V → SepProp} {hash : K → BitVec 64}
    {hasherPtr : BitVec 64} {HasherEnv : SepProp}
    {allocOps : RawTableAllocOps B onExitP pl}
    (hExt : Rt24ExtCalls entryRep hash hasherPtr HasherEnv allocOps ext)
    (hmove : ∀ (src : BitVec 64) (k : K) (v : V),
      entryRep src k v ⊢
        ∃ₛ bs : List (BitVec 8),
          ⌜bs.length = 24⌝ ∗ ptsTo src .full bs ∗ (∀ₛ dst, ptsTo dst .full bs -∗ entryRep dst k v))
    {k scanIdxN : Nat} {origEntries : List (BucketEntry K V)}
    {fullCap tablePtr ctrl : BitVec 64} {R : SepProp}
    (hB21 : ∀ (ctrlEntries' physEntries' : List (BucketEntry K V)),
      RehashInPlaceInv hash k ctrlEntries' physEntries' origEntries (scanIdxN + 1) →
      (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
       SwissBucketsBelowAt 24 entryRep ctrl physEntries' ∗
       ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
        (mkRt24Ctx ext cfg onExit ab post).wpBlk 21
          [.int .w64 (BitVec.ofNat 64 scanIdxN), .int .w64 (ab 0 + 32#64),
           .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
           .int .w64 tablePtr, .int .w64 ctrl,
           .int .w64 0xffffffffffffffe8#64, .int .w64 24#64,
           .int .w64 (BitVec.ofNat 64 (scanIdxN + 1))]) :
    ∀ (ctrlEntries physEntries : List (BucketEntry K V))
      (hinv : RehashInPlaceInv hash k ctrlEntries physEntries origEntries scanIdxN)
      (hscan : scanIdxN < 2 ^ k),
      ctrlEntries[scanIdxN]'(by have := hinv.2.2.1; omega) = .deleted →
      (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
       SwissBucketsBelowAt 24 entryRep ctrl physEntries ∗
       ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
        (mkRt24Ctx ext cfg onExit ab post).wpBlk 10
          [.int .w64 (BitVec.ofNat 64 scanIdxN), .int .w64 (ab 0 + 32#64),
           .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
           .int .w64 tablePtr, .int .w64 ctrl,
           .int .w64 (swissBucketAddr 24 ctrl scanIdxN),
           .int .w64 (swissBucketAddr 24 ctrl scanIdxN),
           .int .w64 0xffffffffffffffe8#64, .int .w64 24#64,
           .int .w64 (BitVec.ofNat 64 (scanIdxN + 1))] := by
  let Inv : Nat → List Val → SepProp := fun delCnt args =>
    ∃ₛ ctrlEntries : List (BucketEntry K V), ∃ₛ physEntries : List (BucketEntry K V),
      ⌜RehashInPlaceInv hash k ctrlEntries physEntries origEntries scanIdxN ∧
        scanIdxN < 2 ^ k ∧
        ctrlEntries.countP BucketEntry.isDeleted = delCnt ∧
        (∃ hlt : scanIdxN < ctrlEntries.length, ctrlEntries[scanIdxN]'hlt = .deleted) ∧
        args = [.int .w64 (BitVec.ofNat 64 scanIdxN), .int .w64 (ab 0 + 32#64),
                .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
                .int .w64 tablePtr, .int .w64 ctrl,
                .int .w64 (swissBucketAddr 24 ctrl scanIdxN),
                .int .w64 (swissBucketAddr 24 ctrl scanIdxN),
                .int .w64 0xffffffffffffffe8#64, .int .w64 24#64,
                .int .w64 (BitVec.ofNat 64 (scanIdxN + 1))]⌝ ∗
      ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
      SwissBucketsBelowAt 24 entryRep ctrl physEntries ∗
      ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))) ∗ R
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased rt24Prog ext cfg onExit)
    (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := rawTableReserveRehash24Call_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := onExit) 10 Inv
    (fun delCnt args ih => by
      refine sepExists_elim fun ctrlEntries => sepExists_elim fun physEntries =>
        pure_sepConj_elim_left fun ⟨hinv, hscan, hdelCnt, ⟨hscanC, hdelScan⟩, hargs⟩ => ?_
      subst hargs
      have hk2 := hinv.1
      have hk30 := hinv.2.1
      have hlc := hinv.2.2.1
      have hlp := hinv.2.2.2.1
      have hscanP : scanIdxN < physEntries.length := by omega
      obtain ⟨key, val, hphysScan⟩ := RehashInPlaceInv_phys_of_deleted hinv hscan hdelScan
      -- Focus `physEntries[scanIdxN]` for `bl hash_one`.
      have hfocus := swissBucketsBelowAt_focus 24 entryRep ctrl physEntries hscanP
      rw [hphysScan, SwissBucketAt_full] at hfocus
      have hunfocus := swissBucketsBelowAt_unfocus 24 entryRep ctrl physEntries hscanP (.full key val)
      rw [SwissBucketAt_full, show physEntries.set scanIdxN (.full key val) = physEntries by
        rw [← hphysScan, List.set_getElem_self]] at hunfocus
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hfocus))) ?_
      prog_enter
      prog_steps_block
      prog_ext_call! (hExt.hashOne key val (swissBucketAddr 24 ctrl scanIdxN)) => h
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hHashEq => ?_
      subst hHashEq
      -- Restore `SwissBucketsBelowAt` immediately after `hash_one`.
      refine Entails.trans (by sep_perm : _ ⊢
        (entryRep (swissBucketAddr 24 ctrl scanIdxN) key val ∗
          SwissBucketsHoleAt 24 entryRep ctrl physEntries scanIdxN) ∗
        (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
          ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))) ∗ R)) ?_
      refine Entails.trans (sepConj_mono_left _ hunfocus) ?_
      -- Probe initial group `probeGroupPos (hash key) (2^k) 0`.
      obtain ⟨tStep, _, htStepLt, ⟨tLane, htLaneLt, htLaneSpec⟩, htPrev⟩ :=
        RehashInPlaceInv_first_special_group hinv (hash key)
      have htFound : groupSpecialMask hash ctrlEntries (probeGroupPos (hash key) (2 ^ k) tStep) ≠ 0#8 :=
        (packMask8_ne_zero_iff _).mpr ⟨tLane, htLaneLt, htLaneSpec⟩
      have htMiss : ∀ s : Nat, s < tStep →
          groupSpecialMask hash ctrlEntries (probeGroupPos (hash key) (2 ^ k) s) = 0#8 := fun s hs =>
        (packMask8_eq_zero_iff _).mpr fun l hl => htPrev s l hs hl
      have hpos0Lt : probeGroupPos (hash key) (2 ^ k) 0 < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hctrlLen : (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))).length = 2 ^ k + 8 :=
        mirrorCtrlBytes_length (by simp [hlc]) (pow2_four_or_ge8 hk2)
      prog_steps_block
      rw [probeGroupPos_zero_eq (hash key) hk30]
      prog_steps_block
      rw [word64OfBytesLE_take8_drop, simd_cmlt8b_eq_pure,
        cmltZero8b_mirrorCtrlBytes hk2 hlc hpos0Lt]
      -- Define shared B13 continuation after `rt24_b12_resolve`.
      have hB13Cont : ∀ (newIdx : Nat) (hnewLt : newIdx < 2 ^ k),
          (ctrlEntries[newIdx]'(by omega)).isSpecial = true →
          (k = 2 ∨ ∃ lane : Nat, lane < 8 ∧ (probeGroupPos (hash key) (2 ^ k) tStep + lane) % 2 ^ k = newIdx) →
          (ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))) ∗
            (SwissBucketsBelowAt 24 entryRep ctrl physEntries ∗
             ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗ R)) ⊢
          (mkRt24Ctx ext cfg onExit ab post).wpBlk 13
            [.int .w64 (hash key), .int .w64 (BitVec.ofNat 64 newIdx),
             .int .w64 (BitVec.ofNat 64 scanIdxN), .int .w64 (ab 0 + 32#64),
             .int .w64 (BitVec.ofNat 64 (probeGroupPos (hash key) (2 ^ k) 0)),
             .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
             .int .w64 tablePtr, .int .w64 ctrl,
             .int .w64 (swissBucketAddr 24 ctrl scanIdxN),
             .int .w64 (swissBucketAddr 24 ctrl scanIdxN),
             .int .w64 0xffffffffffffffe8#64, .int .w64 24#64,
             .int .w64 (BitVec.ofNat 64 (scanIdxN + 1))] := by
        intro newIdx hnewLt hnewSpec hnewReach
        dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk]
        prog_enter
        prog_steps_block
        have hpos0Eq : probeGroupPos (hash key) (2 ^ k) 0 = (hash key).toNat % 2 ^ k := by
          simp [probeGroupPos]
        rw [hpos0Eq]
        have hsgTest : (BitVec.ult (((BitVec.ofNat 64 newIdx - BitVec.ofNat 64 ((hash key).toNat % 2 ^ k)) ^^^
            (BitVec.ofNat 64 scanIdxN - BitVec.ofNat 64 ((hash key).toNat % 2 ^ k))) &&&
            BitVec.ofNat 64 (2 ^ k - 1)) 8#64) =
            rehashSameGroupTest (2 ^ k) scanIdxN ((hash key).toNat % 2 ^ k) newIdx := by
          rw [← decide_lt8_eq_rehashSameGroupTest]; rfl
        rw [hsgTest]
        cases hsg : rehashSameGroupTest (2 ^ k) scanIdxN ((hash key).toNat % 2 ^ k) newIdx
        · -- `B14`: different group (`3 ≤ k ∧ newIdx ≠ scanIdxN`).
          rw [ite_eq_right (by decide)]
          obtain ⟨hk3, hneNS⟩ := rehashSameGroupTest_false_ne hk2 hsg
          rcases hnewReach with hkEq2 | ⟨lane, hlaneLt, hmod⟩
          · omega
          prog_steps_block
          have hgetNew : (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash)))[newIdx]'(by
              rw [mirrorCtrlBytes_length (by simp [hlc]) (pow2_four_or_ge8 hk2)]; omega) =
              (ctrlEntries[newIdx]'(by omega)).ctrlByte hash := by
            rw [mirrorCtrlBytes_getElem_primary (by simp [hlc]) (pow2_four_or_ge8 hk2) hnewLt, List.getElem_map]
          have hlenM : (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))).length = 2 ^ k + 8 :=
            mirrorCtrlBytes_length (by simp [hlc]) (pow2_four_or_ge8 hk2)
          have hmidxLt : mirrorWriteOffset (2 ^ k) newIdx < 2 ^ k + 8 := mirrorWriteOffset_lt hk30
          have h2k_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
          rw [hgetNew, h2Tag_eq_ushiftRight57, mirror_write_addr24_eq,
            take_append_singleton_drop_eq_set _ (by omega)]
          have hlenSet1 : ((mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))).set
              newIdx (h2Tag (hash key))).length = 2 ^ k + 8 := by simp [hlenM]
          prog_steps_block
          rw [take_append_singleton_drop_eq_set _ (by omega)]
          have hsetCtrl1 : ((mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))).set newIdx (h2Tag (hash key))).set
              (mirrorWriteOffset (2 ^ k) newIdx) (h2Tag (hash key)) =
              mirrorCtrlBytes (2 ^ k) ((ctrlEntries.set newIdx (.full key val)).map (BucketEntry.ctrlByte hash)) := by
            change setCtrl (2 ^ k) (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))) newIdx (h2Tag (hash key)) = _
            rw [setCtrl_mirrorCtrlBytes _ hk2 hk30 (by simp [hlc]) hnewLt, List.map_set]
            rfl
          rw [hsetCtrl1]
          by_cases hEmptyEq : ((ctrlEntries[newIdx]'(by omega)).ctrlByte hash).zeroExtend 32 = 0xff#32
          · -- `B24`: `ctrlEntries[newIdx] = .empty` -> move 24 bytes from `scanIdxN` to `newIdx`!
            rw [ite_eq_left (by simp [hEmptyEq])]
            have hempNew : ctrlEntries[newIdx]'(by omega) = .empty :=
              (ctrl_get_eq_empty_iff (by omega)).mp hEmptyEq
            have hnewNF : (physEntries[newIdx]'(by omega)).isFull = false :=
              RehashInPlaceInv_phys_not_full_of_empty hinv hnewLt hempNew
            have hinv' := RehashInPlaceInv_step_moveEmpty hinv hscan hnewLt hdelScan hphysScan
              hsg hempNew htStepLt hlaneLt hmod htPrev
            dsimp only at hinv'
            have hbyteFF : ((ctrlEntries[newIdx]'(by omega)).ctrlByte hash) = TAG_EMPTY := by
              rw [hempNew]; rfl
            rw [hbyteFF]
            have hlc1 : (ctrlEntries.set newIdx (.full key val)).length = 2 ^ k := by
              rw [List.length_set, hlc]
            exact rt24_b24_move_empty hmove hk2 hk30 hscan hnewLt hneNS hlc1 hlp
              hphysScan hnewNF
              (ctrlEntries1 := ctrlEntries.set newIdx (.full key val))
              (R := ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗ R)
              (Entails.trans (by sep_perm) (hB21 _ _ hinv'))
          · -- `B15`: `ctrlEntries[newIdx] = .deleted` -> 3-word swap and loop back to `B10`!
            rw [ite_eq_right (by simp [hEmptyEq])]
            have hdelNew : ctrlEntries[newIdx]'(by omega) = .deleted := by
              cases he : ctrlEntries[newIdx]'(by omega) with
              | empty => exact absurd ((ctrl_get_eq_empty_iff (by omega)).mpr he) hEmptyEq
              | deleted => rfl
              | full _ _ => simp [he, BucketEntry.isSpecial] at hnewSpec
            obtain ⟨k2, v2, hphysNew⟩ := RehashInPlaceInv_phys_of_deleted hinv hnewLt hdelNew
            obtain ⟨hinv', hdelDec⟩ := RehashInPlaceInv_step_swapDeleted hinv hscan hnewLt hdelScan
              hphysScan hsg hdelNew hphysNew htStepLt hlaneLt hmod htPrev
            have hdelScan' : (ctrlEntries.set newIdx (.full key val))[scanIdxN]'(by simp [hlc]; omega) = .deleted := by
              rw [List.getElem_set_ne hneNS]; exact hdelScan
            refine Entails.trans (by sep_perm)
              (rt24_b15_swap_deleted hmove hneNS hscanP (by omega) hphysScan hphysNew ?_)
            refine Entails.trans ?_ (ih ((ctrlEntries.set newIdx (.full key val)).countP BucketEntry.isDeleted) _ (by omega))
            refine Entails.trans ?_ (sepExists_intro _ (ctrlEntries.set newIdx (.full key val)))
            refine Entails.trans ?_ (sepExists_intro _ ((physEntries.set scanIdxN (.full k2 v2)).set newIdx (.full key val)))
            exact pure_sepConj_intro_left ⟨hinv', hscan, rfl, ⟨by simp [hlc]; omega, hdelScan'⟩, rfl⟩ (by sep_perm)
        · -- `B20`: same group -> write `h2Tag (hash key)` at `scanIdxN` & mirror -> `B21`.
          rw [ite_eq_left rfl]
          have hreachFull : k = 2 ∨ ∃ step lane : Nat, step < 2 ^ k ∧ lane < 8 ∧
              (probeGroupPos (hash key) (2 ^ k) step + lane) % 2 ^ k = newIdx ∧
              (∀ s l : Nat, s < step → l < 8 →
                isSpecialTag (groupLaneByte (ctrlEntries.map (BucketEntry.ctrlByte hash))
                  (probeGroupPos (hash key) (2 ^ k) s) l) = false) := by
            rcases hnewReach with hkEq2 | ⟨lane, hlaneLt, hmod⟩
            · exact Or.inl hkEq2
            · exact Or.inr ⟨tStep, lane, htStepLt, hlaneLt, hmod, htPrev⟩
          obtain ⟨hinv', hmirrorEq⟩ :=
            RehashInPlaceInv_step_sameGroup hinv hscan hnewLt hdelScan hphysScan hsg hreachFull
          prog_steps_block
          have h2k_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
          have hmidxLt : mirrorWriteOffset (2 ^ k) scanIdxN < 2 ^ k + 8 := mirrorWriteOffset_lt hk30
          rw [h2Tag_eq_ushiftRight57, mirror_write_addr24_eq,
            take_append_singleton_drop_eq_set _ (by omega)]
          have hlenSetS : ((mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))).set
              scanIdxN (h2Tag (hash key))).length = 2 ^ k + 8 := by simp [hctrlLen]
          prog_steps_block
          rw [take_append_singleton_drop_eq_set _ (by omega)]
          have hsetEq : ((mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))).set
              scanIdxN (h2Tag (hash key))).set (mirrorWriteOffset (2 ^ k) scanIdxN) (h2Tag (hash key)) =
              mirrorCtrlBytes (2 ^ k) ((ctrlEntries.set scanIdxN (.full key val)).map (BucketEntry.ctrlByte hash)) := by
            change setCtrl (2 ^ k) _ scanIdxN (h2Tag (hash key)) = _
            exact hmirrorEq.symm
          rw [hsetEq]
          exact Entails.trans (by sep_perm) (hB21 _ _ hinv')
      -- Dispatch on whether initial group `step = 0` already has a special slot.
      by_cases ht0 : tStep = 0
      · subst ht0
        have hne : (expandByteMask (groupSpecialMask hash ctrlEntries
            (probeGroupPos (hash key) (2 ^ k) 0)) == 0#64) ≠ true := by
          intro h; exact htFound ((expandByteMask_eq_zero_iff _).mp (beq_iff_eq.mp h))
        rw [ite_eq_right hne]
        prog_steps_block
        rw [probeGroupPos_zero_eq (hash key) hk30]
        refine Entails.trans (by sep_perm) (rt24_b12_resolve hinv htStepLt htFound htPrev hB13Cont)
      · have hzero : (expandByteMask (groupSpecialMask hash ctrlEntries
            (probeGroupPos (hash key) (2 ^ k) 0)) == 0#64) = true := by
          rw [beq_iff_eq]; exact (expandByteMask_eq_zero_iff _).mpr (htMiss 0 (by omega))
        rw [ite_eq_left hzero]
        prog_steps_block
        rw [probeGroupPos_zero_eq (hash key) hk30]
        have hB12 := rt24_b12_resolve hinv htStepLt htFound htPrev hB13Cont
        refine Entails.trans (by sep_perm)
          (rt24_b17_probe hk2 hk30 hlc (by omega) htStepLt htFound htMiss hB12 0 (by omega))
    )
  intro ctrlEntries physEntries hinv hscan hdel
  refine Entails.trans ?_ (hLoop (ctrlEntries.countP BucketEntry.isDeleted) _)
  refine Entails.trans ?_ (sepExists_intro _ ctrlEntries)
  refine Entails.trans ?_ (sepExists_intro _ physEntries)
  exact pure_sepConj_intro_left ⟨hinv, hscan, rfl, ⟨by have := hinv.2.2.1; omega, hdel⟩, rfl⟩ Entails.rfl

/-! ## 6. Outer Scan Loop (`B22/B21/B23`) & Full In-Place Entry (`B4 → B5 → B6 → B7 → B22 → B25`) -/

private theorem swissBucketsBelowFrom_congr_finish {K V : Type}
    (entryRep : BitVec 64 → K → V → SepProp) (ctrl : BitVec 64) :
    ∀ (startIdx : Nat) (cs ps : List (BucketEntry K V)),
      cs.length = ps.length →
      (∀ j (hc : j < cs.length) (hp : j < ps.length),
        (cs[j]'hc = .empty ∧ (ps[j]'hp).isFull = false) ∨
        (∃ key val, cs[j]'hc = .full key val ∧ ps[j]'hp = .full key val)) →
      SwissBucketsBelowFrom 24 entryRep ctrl startIdx ps =
        SwissBucketsBelowFrom 24 entryRep ctrl startIdx cs
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, hlen, _ => by simp at hlen
  | _, _ :: _, [], hlen, _ => by simp at hlen
  | startIdx, c :: cs, p :: ps, hlen, hpt => by
      simp only [SwissBucketsBelowFrom_cons]
      have h0 := hpt 0 (by simp) (by simp)
      have hhd : SwissBucketAt 24 entryRep (ctrl - BitVec.ofNat 64 (24 * (startIdx + 1))) p =
          SwissBucketAt 24 entryRep (ctrl - BitVec.ofNat 64 (24 * (startIdx + 1))) c := by
        rcases h0 with ⟨hc, hpnf⟩ | ⟨key, val, hc, hp⟩
        · simp only [List.getElem_cons_zero] at hc hpnf
          rw [hc, SwissBucketAt_empty, SwissBucketAt_of_isFull_false _ _ _ hpnf]
        · simp only [List.getElem_cons_zero] at hc hp
          rw [hc, hp]
      have htl := swissBucketsBelowFrom_congr_finish entryRep ctrl (startIdx + 1) cs ps
        (by simpa using hlen) (fun j hc hp => hpt (j + 1) (by simp; omega) (by simp; omega))
      rw [hhd, htl]

/-- `B22 → B21 | (B23 → B10 → B21) → B25`: scans all `2 ^ k` slots `scanIdxN = 0 .. 2 ^ k - 1`,
    re-hashing every `.deleted` slot via `rt24_b10_inner_loop` until `scanIdx = 2 ^ k`. -/
theorem rt24_b22_outer_loop {K V B : Type} {onExitP : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {entryRep : BitVec 64 → K → V → SepProp} {hash : K → BitVec 64}
    {hasherPtr : BitVec 64} {HasherEnv : SepProp}
    {allocOps : RawTableAllocOps B onExitP pl}
    (hExt : Rt24ExtCalls entryRep hash hasherPtr HasherEnv allocOps ext)
    (hmove : ∀ (src : BitVec 64) (k : K) (v : V),
      entryRep src k v ⊢ ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = 24⌝ ∗ ptsTo src .full bs ∗
        (∀ₛ dst : BitVec 64, ptsTo dst .full bs -∗ entryRep dst k v))
    {k : Nat} {origEntries : List (BucketEntry K V)}
    {fullCap tablePtr ctrl : BitVec 64} {R : SepProp}
    (hB25 : ∀ (ctrlEntries' physEntries' : List (BucketEntry K V)),
      RehashInPlaceInv hash k ctrlEntries' physEntries' origEntries (2 ^ k) →
      (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
       SwissBucketsBelowAt 24 entryRep ctrl physEntries' ∗
       ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
        (mkRt24Ctx ext cfg onExit ab post).wpBlk 25
          [.int .w64 fullCap, .int .w64 tablePtr]) :
    ∀ (scanIdxN : Nat) (ctrlEntries physEntries : List (BucketEntry K V)),
      RehashInPlaceInv hash k ctrlEntries physEntries origEntries scanIdxN →
      scanIdxN < 2 ^ k →
      (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
       SwissBucketsBelowAt 24 entryRep ctrl physEntries ∗
       ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
        (mkRt24Ctx ext cfg onExit ab post).wpBlk 22
          [.int .w64 (BitVec.ofNat 64 scanIdxN), .int .w64 (ab 0 + 32#64),
           .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
           .int .w64 tablePtr, .int .w64 ctrl,
           .int .w64 0xffffffffffffffe8#64, .int .w64 24#64] := by
  let Inv : Nat → List Val → SepProp := fun rem args =>
    ∃ₛ scanIdxN : Nat, ∃ₛ ctrlEntries : List (BucketEntry K V),
      ∃ₛ physEntries : List (BucketEntry K V),
      ⌜RehashInPlaceInv hash k ctrlEntries physEntries origEntries scanIdxN ∧
        scanIdxN < 2 ^ k ∧ 2 ^ k - scanIdxN = rem ∧
        args = [.int .w64 (BitVec.ofNat 64 scanIdxN), .int .w64 (ab 0 + 32#64),
                .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
                .int .w64 tablePtr, .int .w64 ctrl,
                .int .w64 0xffffffffffffffe8#64, .int .w64 24#64]⌝ ∗
      ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
      SwissBucketsBelowAt 24 entryRep ctrl physEntries ∗
      ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))) ∗ R
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased rt24Prog ext cfg onExit)
    (lm := .erased) (envCtx := ext) (cfg := cfg) (fn := rawTableReserveRehash24Call_l2)
    (ab := ab) (post := post) (tailPost := post) (onExit := onExit) 22 Inv
    (fun rem _ ih => by
    refine sepExists_elim fun scanIdxN => sepExists_elim fun ctrlEntries =>
      sepExists_elim fun physEntries =>
      pure_sepConj_elim_left fun ⟨hinv, hscan, hrem, hargs⟩ => ?_
    subst hargs
    have hk2 : 2 ≤ k := hinv.1
    have hk30 : k ≤ 30 := hinv.2.1
    have hlc : ctrlEntries.length = 2 ^ k := hinv.2.2.1
    have h2k_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
    have hctrlLen : (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash))).length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by simp [hlc]) (pow2_four_or_ge8 hk2)
    -- Continuation at `B21`: check whether `scanIdxN == 2^k - 1` -> `B25` or loop back to `B22`.
    have hB21 : ∀ (ctrlEntries' physEntries' : List (BucketEntry K V)),
        RehashInPlaceInv hash k ctrlEntries' physEntries' origEntries (scanIdxN + 1) →
        (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
         SwissBucketsBelowAt 24 entryRep ctrl physEntries' ∗
         ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map (BucketEntry.ctrlByte hash))) ∗ R) ⊢
          (mkRt24Ctx ext cfg onExit ab post).wpBlk 21
            [.int .w64 (BitVec.ofNat 64 scanIdxN), .int .w64 (ab 0 + 32#64),
             .int .w64 fullCap, .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
             .int .w64 tablePtr, .int .w64 ctrl,
             .int .w64 0xffffffffffffffe8#64, .int .w64 24#64,
             .int .w64 (BitVec.ofNat 64 (scanIdxN + 1))] := by
      intro ctrlEntries' physEntries' hinv'
      dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk]
      prog_enter
      prog_steps_block
      by_cases hlast : scanIdxN + 1 = 2 ^ k
      · have heqMask : (BitVec.ofNat 64 scanIdxN == BitVec.ofNat 64 (2 ^ k - 1)) = true := by
          rw [beq_iff_eq]; congr 1; omega
        rw [ite_eq_left heqMask]
        have hinvEnd : RehashInPlaceInv hash k ctrlEntries' physEntries' origEntries (2 ^ k) := by
          simpa [hlast] using hinv'
        exact hB25 ctrlEntries' physEntries' hinvEnd
      · have hneMask : (BitVec.ofNat 64 scanIdxN == BitVec.ofNat 64 (2 ^ k - 1)) ≠ true := by
          intro h
          have hto := congrArg BitVec.toNat (beq_iff_eq.mp h)
          simp only [BitVec.toNat_ofNat] at hto
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
          omega
        rw [ite_eq_right hneMask]
        refine Entails.trans ?_ (ih (2 ^ k - (scanIdxN + 1)) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ (scanIdxN + 1))
        refine Entails.trans ?_ (sepExists_intro _ ctrlEntries')
        refine Entails.trans ?_ (sepExists_intro _ physEntries')
        exact pure_sepConj_intro_left ⟨hinv', by omega, rfl, rfl⟩ Entails.rfl
    -- Step `B22`: load `ctrl[scanIdxN]`, check `== 0x80` (`TAG_DELETED`).
    prog_enter
    prog_steps_block
    have hgetScan : (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash)))[scanIdxN]'(by omega) =
        (ctrlEntries[scanIdxN]'(by omega)).ctrlByte hash := by
      rw [mirrorCtrlBytes_getElem_primary (by simp [hlc]) (pow2_four_or_ge8 hk2) hscan, List.getElem_map]
    rw [hgetScan]
    by_cases hdel : ctrlEntries[scanIdxN]'(by omega) = .deleted
    · have hdelTag : ((ctrlEntries[scanIdxN]'(by omega)).ctrlByte hash).zeroExtend 32 = 128#32 := by
        rw [hdel]; simp [BucketEntry.ctrlByte, TAG_DELETED]
      have hcond : (BitVec.zeroExtend 32 ((ctrlEntries[scanIdxN]'(by omega)).ctrlByte hash) != 128#32) ≠ true := by
        rw [hdelTag]; decide
      rw [ite_eq_right hcond]
      prog_steps_block
      rw [show BitVec.ofNat 64 scanIdxN + 1#64 = BitVec.ofNat 64 (scanIdxN + 1) by
            rw [BitVec.ofNat_add],
          bucketAddr24_succ_madd, bucketAddr24_mneg_sub]
      exact rt24_b10_inner_loop hExt hmove hB21 ctrlEntries physEntries hinv hscan hdel
    · have hne128 : ((ctrlEntries[scanIdxN]'(by omega)).ctrlByte hash).zeroExtend 32 ≠ 128#32 := by
        intro heq
        have h8 : (ctrlEntries[scanIdxN]'(by omega)).ctrlByte hash = 0x80#8 := by
          have := congrArg (BitVec.truncate 8) heq
          simpa using this
        exact hdel ((ctrl_get_eq_deleted_iff (by omega)).mp (by rw [h8]; decide))
      have hcond : (BitVec.zeroExtend 32 ((ctrlEntries[scanIdxN]'(by omega)).ctrlByte hash) != 128#32) = true := by
        simp [bne_iff_ne, hne128]
      rw [ite_eq_left hcond]
      have hinv' := RehashInPlaceInv_step_skip hinv hscan hdel
      rw [show BitVec.ofNat 64 scanIdxN + 1#64 = BitVec.ofNat 64 (scanIdxN + 1) by
            rw [BitVec.ofNat_add]]
      exact hB21 ctrlEntries physEntries hinv'
    )
  intro scanIdxN ctrlEntries physEntries hinv hscan
  refine Entails.trans ?_ (hLoop (2 ^ k - scanIdxN) _)
  refine Entails.trans ?_ (sepExists_intro _ scanIdxN)
  refine Entails.trans ?_ (sepExists_intro _ ctrlEntries)
  refine Entails.trans ?_ (sepExists_intro _ physEntries)
  exact pure_sepConj_intro_left ⟨hinv, hscan, rfl, rfl⟩ Entails.rfl

/-- `B4 → B5 → B6 → B7 → B22 → B25 → B26 → B50`: complete in-place rehash branch starting from
    a non-empty `RawTableAt` when `reserveRehashInPlace st additional.toNat` holds. -/
theorem rt24_b4_in_place {K V B : Type} {onExitP : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {entryRep : BitVec 64 → K → V → SepProp} {hash : K → BitVec 64}
    {hasherPtr : BitVec 64} {HasherEnv : SepProp}
    {allocOps : RawTableAllocOps B onExitP pl}
    (hExt : Rt24ExtCalls entryRep hash hasherPtr HasherEnv allocOps ext)
    (hmove : ∀ (src : BitVec 64) (k : K) (v : V),
      entryRep src k v ⊢ ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = 24⌝ ∗ ptsTo src .full bs ∗
        (∀ₛ dst : BitVec 64, ptsTo dst .full bs -∗ entryRep dst k v))
    {tablePtr : BitVec 64} {hdr : RawTableHdr}
    {st : SwissTableState K V} {additional : BitVec 64} {k : Nat}
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hlenSt : st.entries.length = 2 ^ k)
    (hinvSt : st.Inv hash)
    (htbl_ne0 : tablePtr ≠ 0#64) (htbl_align : tablePtr.toNat % 8 = 0)
    (htbl_bound : tablePtr.toNat + 32 ≤ 2 ^ 64)
    (hmask_eq : hdr.bucketMask = BitVec.ofNat 64 (2 ^ k - 1))
    (_hgl_eq : hdr.growthLeft.toNat = st.growthLeft)
    (hit_eq : hdr.items.toNat = st.items)
    (hinPlace : reserveRehashInPlace st additional.toNat)
    {R : SepProp}
    (hPost : ∀ (st' : SwissTableState K V),
      st'.Inv hash →
      st'.entries ≠ [] →
      st'.entries.countP BucketEntry.isDeleted = 0 →
      st'.buckets = st.buckets →
      st'.items = st.items →
      st'.growthLeft = bucketToGrowthLeft st.buckets - st.items →
      additional.toNat ≤ st'.growthLeft →
      (∀ (key : K) (val : V),
        (∃ i : Nat, st'.entries[i]? = some (.full key val)) ↔
          (∃ i : Nat, st.entries[i]? = some (.full key val))) →
      (RawTableAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr st' ∗
       HasherEnv ∗ R) ⊢
        post [.int .w64 0xffffffffffffffff#64]) :
    (rawTableHdrOwn tablePtr .full hdr ∗
     RawTableBackingAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block hdr st.entries ∗
     ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗ R) ⊢
      (mkRt24Ctx ext cfg onExit ab
        (fun vs => |==> (midAllocaRes arm64V4Arch.logic rawTableReserveRehash24Call_l2.allocas ab ∗
          post vs))).wpBlk 4
        [.int .w64 tablePtr, .int .w64 (BitVec.ofNat 64 st.items),
         .int .w64 (ab 0 + 32#64),
         .int .w64 (BitVec.ofNat 64 (2 ^ k) >>> 3),
         .int .w64 (BitVec.ofNat 64 (2 ^ k)),
         .int .w64 (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ k))),
         .int .w64 (BitVec.ofNat 64 (2 ^ k - 1))] := by
  have hne : st.entries ≠ [] := by intro h; rw [h] at hlenSt; simp at hlenSt; have := Nat.two_pow_pos k; omega
  obtain ⟨k0, hk02, hk030, hlen0, hitemsCnt, hrehashInit⟩ := RehashInPlaceInv_of_tableInv hinvSt hne
  have hkEq : k0 = k := by
    apply Classical.byContradiction; intro hneK
    rcases Nat.lt_or_gt_of_ne hneK with hlt | hgt
    · have := Nat.pow_lt_pow_right (by omega : 1 < 2) hlt; omega
    · have := Nat.pow_lt_pow_right (by omega : 1 < 2) hgt; omega
  subst k0
  -- Unpack `RawTableBackingAt` (non-empty branch).
  unfold RawTableBackingAt
  rw [ite_eq_right (by simp [hne])]
  dsimp only
  refine Entails.trans (by sep_perm : _ ⊢
    (⌜hdr.bucketMask = BitVec.ofNat 64 (st.entries.length - 1) ∧
        allocOps.ValidAlloc (hdr.ctrl - BitVec.ofNat 64 (24 * st.entries.length)) (tableAllocBytes 24 8 st.entries.length) ∧
        hdr.ctrl = (hdr.ctrl - BitVec.ofNat 64 (24 * st.entries.length)) + BitVec.ofNat 64 (24 * st.entries.length)⌝ ∗
      allocOps.Block (hdr.ctrl - BitVec.ofNat 64 (24 * st.entries.length)) (tableAllocBytes 24 8 st.entries.length) ∗
      SwissBucketsBelowAt 24 entryRep hdr.ctrl st.entries ∗
      ptsTo hdr.ctrl .full (mirrorCtrlBytes st.entries.length (st.entries.map (BucketEntry.ctrlByte hash)))) ∗
    (rawTableHdrOwn tablePtr .full hdr ∗
     ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗ R)) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, hva, hctrlEqBase⟩ => ?_
  have hgeom := rawTableBackingAt_nonempty_geom allocOps.validAlloc_basic hva
  have hctrlBound : hdr.ctrl.toNat + 2 ^ k + 8 < 2 ^ 63 := by
    simpa [hlenSt, GROUP_WIDTH] using hgeom.2.2.2.2
  have h2k_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hitems_lt : st.items < 2 ^ 64 := (swissTableState_bounds_of_inv hinvSt).2.2
  have hitems_bv : hdr.items = BitVec.ofNat 64 st.items := by
    apply BitVec.eq_of_toNat_eq; rw [hit_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hitems_lt]
  have hfullCap_lt : bucketToGrowthLeft (2 ^ k) < 2 ^ 64 := by
    have := bucketToGrowthLeft_lt_pow2 hk2; omega
  -- Step `B4 → B5 → B6` (stores `items` at `[ab 0 + 16]`, checks `buckets != 0`, computes `nChunks`, loads `ctrl`).
  dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk]
  unfold rawTableHdrOwn
  prog_enter
  prog_steps_block
  dsimp only [Val.encodeLE, Val.as64]
  have h2k_ne0 : (BitVec.ofNat 64 (2 ^ k) == 0#64) ≠ true := by
    intro h
    have hto := congrArg BitVec.toNat (beq_iff_eq.mp h)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 64)] at hto
    have := Nat.two_pow_pos k; omega
  rw [ite_eq_right h2k_ne0]
  prog_steps_block
  -- Normalize `nChunks` in `B5 -> B6`.
  let nChunks := if k = 2 then 1 else 2 ^ k / 8
  have hnChunksPos : 1 ≤ nChunks := by
    dsimp only [nChunks]; split
    · omega
    · have hk3 : 3 ≤ k := by omega
      have h8 : 8 ≤ 2 ^ k := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk3; simpa using this
      omega
  have hnChunksLe : nChunks ≤ 2 ^ k := by
    have := Nat.two_pow_pos k
    dsimp only [nChunks]; split <;> omega
  have hcsinc : (if (BitVec.ofNat 64 (2 ^ k) &&& 7#64 == 0#64) = true then
      BitVec.ofNat 64 (2 ^ k) >>> 3 else BitVec.ofNat 64 (2 ^ k) >>> 3 + 1#64) =
      BitVec.ofNat 64 nChunks := by
    have hshr : (BitVec.ofNat 64 (2 ^ k) >>> 3).toNat = 2 ^ k / 8 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    by_cases hkEq2 : k = 2
    · subst hkEq2; decide
    · have hk3 : 3 ≤ k := by omega
      have h8dvd : 8 ∣ 2 ^ k := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
        rw [Nat.pow_add]; exact ⟨2 ^ m, by rw [Nat.mul_comm]⟩
      have hand0 : (BitVec.ofNat 64 (2 ^ k) &&& 7#64 == 0#64) = true := by
        rw [beq_iff_eq]
        apply BitVec.eq_of_toNat_eq
        rw [show (7#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 3 - 1) by decide,
          and_bucketMask_toNat _ (by omega)]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 64)]
        exact Nat.mod_eq_zero_of_dvd h8dvd
      rw [ite_eq_left hand0]
      apply BitVec.eq_of_toNat_eq
      rw [hshr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [nChunks, hkEq2]
  rw [hcsinc]
  -- Build continuation `B25` (writes `fullCap - items` into `[tablePtr + 16]`, exits via `B26 -> B50`).
  let postWrap : List Val → SepProp := fun vs =>
    |==> (midAllocaRes arm64V4Arch.logic rawTableReserveRehash24Call_l2.allocas ab ∗ post vs)
  have hB25 : ∀ (ctrlEntries' physEntries' : List (BucketEntry K V)),
      RehashInPlaceInv hash k ctrlEntries' physEntries' st.entries (2 ^ k) →
      (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
       SwissBucketsBelowAt 24 entryRep hdr.ctrl physEntries' ∗
       ptsTo hdr.ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map (BucketEntry.ctrlByte hash))) ∗
       (allocOps.Block (hdr.ctrl - BitVec.ofNat 64 (24 * st.entries.length)) (tableAllocBytes 24 8 st.entries.length) ∗
        ptsToU64 tablePtr .full hdr.ctrl ∗
        ptsToU64 (tablePtr + 8#64) .full hdr.bucketMask ∗
        ptsToU64 (tablePtr + 16#64) .full hdr.growthLeft ∗
        ptsToU64 (tablePtr + 24#64) .full hdr.items ∗
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 st.items) ∗ R)) ⊢
        (mkRt24Ctx ext cfg onExit ab postWrap).wpBlk 25
          [.int .w64 (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ k))), .int .w64 tablePtr] := by
    intro ctrlEntries' physEntries' hinvEnd
    obtain ⟨hdel0, hpt, hstInv', hkvEquiv⟩ := RehashInPlaceInv_finish hinvEnd
    have hlc' : ctrlEntries'.length = 2 ^ k := hinvEnd.2.2.1
    have hlp' : physEntries'.length = 2 ^ k := hinvEnd.2.2.2.1
    have hitemsLe : st.items ≤ bucketToGrowthLeft (2 ^ k) := by
      have h1 := hinvEnd.2.2.2.2.2.1; omega
    let st' : SwissTableState K V :=
      { entries := ctrlEntries'
        growthLeft := bucketToGrowthLeft (2 ^ k) - st.items
        items := st.items }
    have hst'Inv : st'.Inv hash := by simpa [st', hitemsCnt] using hstInv'
    have haddLe : additional.toNat ≤ st'.growthLeft := by
      have hfc := hinPlace.2
      simp only [SwissTableState.buckets, hlenSt, fullCapacity] at hfc
      dsimp only [st']; omega
    have hglBv : BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ k)) - BitVec.ofNat 64 st.items =
        BitVec.ofNat 64 st'.growthLeft := by
      dsimp only [st']
      have hsum : bucketToGrowthLeft (2 ^ k) - st.items + st.items = bucketToGrowthLeft (2 ^ k) := by omega
      rw [← hsum, BitVec.ofNat_add]; bv_omega
    have hbuckEq : SwissBucketsBelowAt 24 entryRep hdr.ctrl physEntries' =
        SwissBucketsBelowAt 24 entryRep hdr.ctrl ctrlEntries' :=
      swissBucketsBelowFrom_congr_finish entryRep hdr.ctrl 0 ctrlEntries' physEntries' (by omega) hpt
    let hdr' : RawTableHdr :=
      { ctrl := hdr.ctrl
        bucketMask := hdr.bucketMask
        growthLeft := BitVec.ofNat 64 st'.growthLeft
        items := hdr.items }
    have hne' : st'.entries ≠ [] := by intro h; dsimp [st'] at h; rw [h] at hlc'; simp at hlc'; have := Nat.two_pow_pos k; omega
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 st.items) ∗
      ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗
      ptsToU64 (tablePtr + 16#64) .full hdr.growthLeft ∗
      (ptsToU64 tablePtr .full hdr.ctrl ∗
       ptsToU64 (tablePtr + 8#64) .full hdr.bucketMask ∗
       ptsToU64 (tablePtr + 24#64) .full hdr.items ∗
       allocOps.Block (hdr.ctrl - BitVec.ofNat 64 (24 * st.entries.length)) (tableAllocBytes 24 8 st.entries.length) ∗
       SwissBucketsBelowAt 24 entryRep hdr.ctrl physEntries' ∗
       ptsTo hdr.ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map (BucketEntry.ctrlByte hash))) ∗
       HasherEnv ∗ R)) ?_
    refine rt24_b25_finish ?_
    rw [hglBv, hbuckEq]
    have hpackTable :
        (ptsToU64 (tablePtr + 16#64) .full (BitVec.ofNat 64 st'.growthLeft) ∗
         ptsToU64 tablePtr .full hdr.ctrl ∗
         ptsToU64 (tablePtr + 8#64) .full hdr.bucketMask ∗
         ptsToU64 (tablePtr + 24#64) .full hdr.items ∗
         allocOps.Block (hdr.ctrl - BitVec.ofNat 64 (24 * st.entries.length)) (tableAllocBytes 24 8 st.entries.length) ∗
         SwissBucketsBelowAt 24 entryRep hdr.ctrl ctrlEntries' ∗
         ptsTo hdr.ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map (BucketEntry.ctrlByte hash)))) ⊢
        RawTableAt 24 entryRep hash allocOps.ValidAlloc allocOps.Block tablePtr st' := by
      unfold RawTableAt RawTableBackingAt rawTableHdrOwn
      have hisEmpty : st'.entries.isEmpty = false := by
        cases he : st'.entries <;> simp [he] at hne' ⊢
      rw [hisEmpty]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlenEq : st'.entries.length = st.entries.length := by dsimp [st']; omega
      refine Entails.trans ?_ (sepExists_intro _ hdr')
      have hgl'_toNat : hdr'.growthLeft.toNat = st'.growthLeft := by
        dsimp only [hdr', st']; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine pure_sepConj_intro_left ⟨htbl_ne0, htbl_align, htbl_bound, hgl'_toNat, hit_eq, hst'Inv⟩ ?_
      rw [hlenEq, hlenSt]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 tablePtr .full hdr'.ctrl ∗ ptsToU64 (tablePtr + 8#64) .full hdr'.bucketMask ∗
         ptsToU64 (tablePtr + 16#64) .full hdr'.growthLeft ∗ ptsToU64 (tablePtr + 24#64) .full hdr'.items) ∗
        (allocOps.Block (hdr'.ctrl - BitVec.ofNat 64 (24 * 2 ^ k)) (tableAllocBytes 24 8 (2 ^ k)) ∗
         SwissBucketsBelowAt 24 entryRep hdr'.ctrl st'.entries ∗
         ptsTo hdr'.ctrl .full (mirrorCtrlBytes (2 ^ k) (st'.entries.map (BucketEntry.ctrlByte hash))))) ?_
      refine sepConj_mono_right _ ?_
      refine pure_sepConj_intro_left ?_ Entails.rfl
      rw [← hlenSt]
      exact ⟨hmask_eq.trans (by rw [hlenSt]), hva, hctrlEqBase⟩
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (tablePtr + 16#64) .full (BitVec.ofNat 64 st'.growthLeft) ∗
       ptsToU64 tablePtr .full hdr.ctrl ∗
       ptsToU64 (tablePtr + 8#64) .full hdr.bucketMask ∗
       ptsToU64 (tablePtr + 24#64) .full hdr.items ∗
       allocOps.Block (hdr.ctrl - BitVec.ofNat 64 (24 * st.entries.length)) (tableAllocBytes 24 8 st.entries.length) ∗
       SwissBucketsBelowAt 24 entryRep hdr.ctrl ctrlEntries' ∗
       ptsTo hdr.ctrl .full (mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map (BucketEntry.ctrlByte hash)))) ∗
      (HasherEnv ∗ R)) ?_
    refine Entails.trans (sepConj_mono_left _ hpackTable) ?_
    exact hPost st' hst'Inv hne' hdel0 (by dsimp [st', SwissTableState.buckets]; omega) rfl
      (by dsimp [st', SwissTableState.buckets]; rw [hlenSt]) haddLe hkvEquiv
  -- Chain `B6` -> `B7` -> `B22` -> `B25`!
  have hB22 : (ptsTo hdr.ctrl .full (mirrorCtrlBytes (2 ^ k) ((st.entries.map (BucketEntry.ctrlByte hash)).map rehashCtrlByte)) ∗
      (ptsToU64 (ab 0 + 24#64) .full hasherPtr ∗ HasherEnv ∗
       SwissBucketsBelowAt 24 entryRep hdr.ctrl st.entries ∗
       allocOps.Block (hdr.ctrl - BitVec.ofNat 64 (24 * st.entries.length)) (tableAllocBytes 24 8 st.entries.length) ∗
       ptsToU64 tablePtr .full hdr.ctrl ∗ ptsToU64 (tablePtr + 8#64) .full hdr.bucketMask ∗
       ptsToU64 (tablePtr + 16#64) .full hdr.growthLeft ∗ ptsToU64 (tablePtr + 24#64) .full hdr.items ∗
       ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
       ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 st.items) ∗ R)) ⊢
      (mkRt24Ctx ext cfg onExit ab postWrap).wpBlk 22
        [.int .w64 0#64, .int .w64 (ab 0 + 32#64),
         .int .w64 (BitVec.ofNat 64 (bucketToGrowthLeft (2 ^ k))),
         .int .w64 (BitVec.ofNat 64 (2 ^ k - 1)),
         .int .w64 tablePtr, .int .w64 hdr.ctrl,
         .int .w64 0xffffffffffffffe8#64, .int .w64 24#64] := by
    rw [← map_ctrlByte_rehashInitEntry hash st.entries]
    exact Entails.trans (by sep_perm)
      (rt24_b22_outer_loop hExt hmove hB25 0 (st.entries.map rehashInitEntry) st.entries hrehashInit (Nat.two_pow_pos k))
  have hB7 := rt24_b7_mirror hk2 hk30 hctrlBound (st.entries.map (BucketEntry.ctrlByte hash))
    (by simp [hlenSt]) hExt.memmove hB22
  have hn8 : 8 * nChunks ≤ 2 ^ k + 8 := by
    dsimp only [nChunks]; split <;> omega
  have hB6 := rt24_b6_ctrl_conv hk30 hn8
    (mirrorCtrlBytes (2 ^ k) (st.entries.map (BucketEntry.ctrlByte hash)))
    (mirrorCtrlBytes_length (by simp [hlenSt]) (pow2_four_or_ge8 hk2))
    hB7 nChunks 0 hnChunksPos (by omega)
  rw [rehashConvPrefix_zero, show BitVec.ofNat 64 0 = 0#64 by rfl,
      show hdr.ctrl + 0#64 = hdr.ctrl by bv_omega] at hB6
  dsimp only [mkRt24Ctx, MidBlockCtx.wpBlk, postWrap] at hB6
  have h16 : ptsTo (ab 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 st.items)) =
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 st.items) := rfl
  rw [h16]
  have hmEq : mirrorCtrlBytes st.entries.length (st.entries.map (BucketEntry.ctrlByte hash)) =
      mirrorCtrlBytes (2 ^ k) (st.entries.map (BucketEntry.ctrlByte hash)) := by rw [hlenSt]
  rw [hmEq]
  exact Entails.trans (by sep_perm) hB6

end VerifiedLibraries.RustStd.Collections.Rehash24CallV5

end
